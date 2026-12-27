import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2221899 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123159664394326) (lf 155653) (lf 155653)) (lf 7181131819) (lf 46734814781461) (lf 572024230268092478)) (node (lf 10805715081) (lf 3959840787) (lf 139103053766813) (lf 3211601)) (node (lf 119859250970779) (lf 140200686117023) (lf 557092) (lf 10201194520)) (node (lf 3422904355) (lf 876621) (lf 140203773485231) (lf 16107618416))) (node (node (lf 4630814725) (lf 4228259887) (lf 531472590289027094) (lf 3326211)) (node (lf 46732801122323) (lf 12752183446) (lf 69825498701911) (lf 3285391)) (node (lf 4228112407) (lf 4362469408) (lf 1925227) (lf 1278031)) (node (lf 2751766533) (lf 7315497029) (lf 132507191877809) (lf 109964048269376))) (node (node (lf 79791760533807327459983364) (lf 16040452263) (lf 123709622395033) (lf 3227925)) (node (lf 10256777031044682629126) (lf 104466155389082) (lf 9371954918371161129118) (lf 12482723847)) (node (lf 53330676293663) (lf 5704818693) (lf 893035) (lf 13892911144)) (node (lf 10847144907794660253702) (lf 778319) (lf 974935) (lf 16107044931))) (node (node (lf 1433745) (lf 62125695639569) (lf 53332555817045) (lf 3244351)) (node (lf 88520954929289) (lf 35738356244511) (lf 123709890896033) (lf 15435874311)) (node (lf 106113677893777) (lf 44535120453641) (lf 62129856929895) (lf 117659824472116)) (node (lf 26391030841352) (lf 123709085556937) (lf 8389607532) (lf 15033172047)))) (node (node (node (node (lf 9518817198302440767492) (lf 139652339056726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128654538793122) (lf 46734747664404) (lf 17114710206)) (node (lf 14027071633) (lf 3557179412) (lf 139103322218701) (lf 3293523)) (node (lf 121506572181645) (lf 140200551866543) (lf 64878568857670) (lf 123155503644696)) (node (lf 1351843) (lf 1695949) (lf 1974385) (lf 12482797626))) (node (node (lf 581639) (lf 4228243495) (lf 122060287959190) (lf 3227913)) (node (lf 46732801122309) (lf 1531963) (lf 52232909938719) (lf 3187075)) (node (lf 10805829783) (lf 106115624304800) (lf 549499634927362090) (lf 15033663584)) (node (lf 2751766533) (lf 14027432133) (lf 1085498367919390896) (lf 117660629778496))) (node (node (lf 110512261177481) (lf 3288719401) (lf 6376104027) (lf 3326231)) (node (lf 963857191877664902) (lf 103916399665309) (lf 53332690051105) (lf 548871)) (node (lf 53330676293649) (lf 14228750533) (lf 925805) (lf 126455112319016)) (node (lf 127005875314855) (lf 1827023) (lf 8523849851) (lf 13893173320))) (node (node (lf 927837191354318982) (lf 132504104607919) (lf 68725987057749) (lf 3195205)) (node (lf 720660063086346376) (lf 69823216705583) (lf 1013431976714764448) (lf 16912449543)) (node (lf 123705863905425) (lf 43985364631560) (lf 69826572574767) (lf 138550545711156)) (node (lf 97318121808009) (lf 132505178546321) (lf 16980476124) (lf 16107044943)))) (node (node (node (node (lf 1409359877) (lf 139653010145376) (lf 1409359877) (lf 1409359877)) (lf 26391097933836) (lf 120960776315076) (lf 3162371)) (node (lf 1812111379) (lf 103366241058964) (lf 121510330736797) (lf 3277149)) (node (lf 8117414157133615939724) (lf 7084410014100092207262) (lf 1071984270166769830) (lf 139648178307096)) (node (lf 1351717) (lf 1925339) (lf 62129722499121) (lf 116560715481146))) (node (node (lf 1630343) (lf 11879702699) (lf 119311441764553) (lf 3326221)) (node (lf 117110136316053) (lf 549473243359428634) (lf 123710025195735) (lf 1277959)) (node (lf 12819095707) (lf 565315) (lf 1958123) (lf 17046929534)) (node (lf 3557072901) (lf 15906480325) (lf 974931) (lf 138551351017536))) (node (node (lf 1155085) (lf 4362477609) (lf 6376087635) (lf 3211559)) (node (lf 18143619751945) (lf 139101174472885) (lf 53332622934048) (lf 1695751)) (node (lf 106113677910173) (lf 98531217785703672605851654) (lf 1024109) (lf 12215287860)) (node (lf 8486285992611741450374) (lf 62128917192781) (lf 8523833451) (lf 126457259802696))) (node (node (lf 3288473609) (lf 132504104607889) (lf 12839492374438441861196) (lf 3260743)) (node (lf 972865490711134344) (lf 106115691405495) (lf 1925351) (lf 10470227992)) (node (lf 8265006124671624773776) (lf 8560262142083443769540) (lf 110621361578709332567638062) (lf 1491011)) (node (lf 8560081976655523119240) (lf 6107603027) (lf 139104060407996) (lf 17046683727)))) (node (node (node (node (lf 2483134469) (lf 138554572243056) (lf 2483134469) (lf 2483134469)) (lf 59376446767116) (lf 120960574849172) (lf 3252619)) (node (lf 5570224147) (lf 103366241058964) (lf 1826911) (lf 3342687)) (node (lf 2214846487) (lf 4362584112) (lf 132506789159081) (lf 12483526714)) (node (lf 3557072931) (lf 6241787981) (lf 62129789599792) (lf 131953878499386))) (node (node (lf 22541666230281) (lf 11745452199) (lf 119311441666201) (lf 3260687)) (node (lf 1237015) (lf 855787295844155546) (lf 140202833862815) (lf 12080021511)) (node (lf 14966841503) (lf 5167980613) (lf 7584194667) (lf 105564391079976)) (node (lf 1368103) (lf 15906480269) (lf 679987) (lf 14227767363))) (node (node (lf 13691486349) (lf 7583834161) (lf 14832853147) (lf 3326247)) (node (lf 17593863929864) (lf 1135012671898730676) (lf 123710025212113) (lf 14362001415)) (node (lf 123708011454623) (lf 1035945575865442438) (lf 139104396091597) (lf 109963242962996)) (node (lf 26940786647049) (lf 62128917192721) (lf 8255135803) (lf 14227767375))) (node (node (lf 5436219409) (lf 3959857203) (lf 139103322218715) (lf 3244363)) (node (lf 102815008792731) (lf 106115691372719) (lf 7315431461) (lf 102264782405656)) (node (lf 2885984291) (lf 8560262142083443769480) (lf 132507192090799) (lf 14228570196)) (node (lf 1400875) (lf 6107586579) (lf 69826438225983) (lf 126458065109076))))) (node (node (node (node (node (lf 548869) (lf 126458199326806) (lf 548869) (lf 548869)) (lf 10994736881380318601250) (lf 51132995510293) (lf 572022031244836926)) (node (lf 11879456905) (lf 11289668610479358230546) (lf 123709890928845) (lf 3244369)) (node (lf 121506572230805) (lf 105015911309487) (lf 7248314404) (lf 13892780056)) (node (lf 225203073663139875) (lf 745539) (lf 8855513644349823500462) (lf 16912924796))) (node (node (lf 73735) (lf 7449485359) (lf 531476438915268630) (lf 3350935)) (node (lf 29138736029701) (lf 12282282134) (lf 53332690001951) (lf 3309935)) (node (lf 6375596055) (lf 106115691421873) (lf 7449976939) (lf 1695900)) (node (lf 335909) (lf 5167947789) (lf 1085498367919587536) (lf 12885549120))) (node (node (lf 79791760605864921497911300) (lf 16040583343) (lf 1008925627905638600) (lf 3211543)) (node (lf 100615985504407) (lf 106115557187765) (lf 9371950412022486253726) (lf 12483354682)) (node (lf 35736342700049) (lf 97926090784102505085681668) (lf 8389501035) (lf 116559507521576)) (node (lf 10847144907794593103878) (lf 909391) (lf 8523800679) (lf 16912449603))) (node (node (lf 1433759) (lf 62126769446929) (lf 68725987057755) (lf 3277119)) (node (lf 119307817394327) (lf 69823350956091) (lf 123709622460577) (lf 15436144742)) (node (lf 123705863938193) (lf 44535120437257) (lf 69826572574827) (lf 123157382692916)) (node (lf 26391030824968) (lf 132506252353741) (lf 8389607516) (lf 15034081376)))) (node (node (node (node (lf 1335431) (lf 126458870415456) (lf 1335431) (lf 1335431)) (lf 3288686629) (lf 50583239688212) (lf 17114579134)) (node (lf 14027202705) (lf 29140413874196) (lf 123709890863261) (lf 3178845)) (node (lf 6936696433977169445004) (lf 140200551866527) (lf 64878568857638) (lf 126454038577176)) (node (lf 11476983971) (lf 1794253) (lf 62129856946257) (lf 109963645616186))) (node (node (lf 1122439) (lf 7449468967) (lf 118761685827734) (lf 3178765)) (node (lf 10182981044251920580612) (lf 34638576115755) (lf 69825364418591) (lf 3219847)) (node (lf 12819112095) (lf 869299194305052832) (lf 16040960235) (lf 15436316774)) (node (lf 3557072901) (lf 14832771277) (lf 1085498367650955440) (lf 123158187999296))) (node (node (lf 110512261243017) (lf 4362477615) (lf 6241869907) (lf 3195163)) (node (lf 1253401) (lf 139100906021045) (lf 53332689952801) (lf 1105987)) (node (lf 10625612834976808763408) (lf 1630279) (lf 68727060930637) (lf 131952670539816)) (node (lf 100617059360931) (lf 1958095) (lf 8389615723) (lf 116561655005256))) (node (node (lf 1187857) (lf 106114751733905) (lf 68725987057741) (lf 3227973)) (node (lf 7969714099905612644488) (lf 69823216705567) (lf 1013431976714698912) (lf 16912539772)) (node (lf 123708011454617) (lf 43985364615176) (lf 69826438324327) (lf 139650057355316)) (node (lf 128104447385737) (lf 132506252353681) (lf 16980476092) (lf 16107823216)))) (node (node (node (node (lf 2483101701) (lf 131956831289446) (lf 2483101701) (lf 2483101701)) (lf 59376849469476) (lf 990910679573102740) (lf 3187075)) (node (lf 3422724115) (lf 12617949348) (lf 139103053717661) (lf 3211615)) (node (lf 8117414155484147122316) (lf 9371810785588751483038) (lf 132506789404873) (lf 11275567144)) (node (lf 2751766563) (lf 128657491869900) (lf 62129789829200) (lf 117660227125306))) (node (node (lf 1122313) (lf 11879702695) (lf 119311441764505) (lf 3162383)) (node (lf 117110136348821) (lf 549471593488007194) (lf 140202833862875) (lf 1278087)) (node (lf 14966579355) (lf 581699) (lf 16040943787) (lf 98967321215016)) (node (lf 99517145063587) (lf 13758931085) (lf 974899) (lf 139650862661696))) (node (node (lf 1207006482650996740) (lf 3288670225) (lf 8255168603) (lf 3227943)) (node (lf 17593863946260) (lf 139101174472861) (lf 53332622835744) (lf 1695879)) (node (lf 123705863954589) (lf 127008023060679) (lf 893005) (lf 102266661453876)) (node (lf 8486322024707295297670) (lf 62128917192777) (lf 8523833435) (lf 131954818023496))) (node (node (lf 5435957257) (lf 1080969475564880040) (lf 12839492372788973043788) (lf 3342663)) (node (lf 972865490711117960) (lf 106115691405487) (lf 1892515) (lf 92369177608216)) (node (lf 8265006124671490523280) (lf 7969930299079227113608) (lf 110621361574202983892762670) (lf 13423263816)) (node (lf 1044928033423917192) (lf 5704933395) (lf 2089087) (lf 17047347326)))) (node (node (node (node (lf 4630618117) (lf 139654083887216) (lf 4630618117) (lf 4630618117)) (lf 59376849420300) (lf 1761367) (lf 3260675)) (node (lf 1220629) (lf 105015642742935) (lf 53332690034775) (lf 3162479)) (node (lf 4228128799) (lf 4362584096) (lf 131957033582792) (lf 12886179904)) (node (lf 303139) (lf 7315529805) (lf 62129655382064) (lf 138550948364346))) (node (node (lf 40134926016521) (lf 12819226795) (lf 123709622493385) (lf 3293455)) (node (lf 47830433718291) (lf 104466222637226) (lf 140202699612375) (lf 12080701492)) (node (lf 1318945) (lf 5704851525) (lf 68727060930667) (lf 11274838056)) (node (lf 56627600613411) (lf 1695823) (lf 67078128812082) (lf 14362001475))) (node (node (lf 253969) (lf 7583703057) (lf 14967070875) (lf 3195179)) (node (lf 88520954929301) (lf 1135012671898730652) (lf 123710025212065) (lf 14362402902)) (node (lf 88521223381137) (lf 1646665) (lf 131957302051020) (lf 12080242740)) (node (lf 216195324652584968) (lf 101553310987325458780586000) (lf 2072701) (lf 14228774996))) (node (node (lf 9731940489) (lf 3557187619) (lf 123709890977949) (lf 3260747)) (node (lf 120409073885339) (lf 106115691372703) (lf 884804) (lf 105563317338136)) (node (lf 3422855203) (lf 8560262142083443753096) (lf 140203907735783) (lf 14362787926)) (node (lf 3959808043) (lf 102157552558725185994768402) (lf 572024230805094494) (lf 131955623329876))))) (node (node (node (node (node (lf 286739) (lf 131955757547606) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 50583239802948) (lf 140203773386943)) (node (lf 14026940553) (lf 1482805) (lf 139103322218709) (lf 3342673)) (node (lf 121506840682645) (lf 105015911309471) (lf 1892455) (lf 116558433779736)) (node (lf 11208532131) (lf 876635) (lf 9372026984762365821102) (lf 17047142526))) (node (node (lf 188423) (lf 4228243499) (lf 122060287959238) (lf 3178761)) (node (lf 46730922074117) (lf 104465886920854) (lf 69825498701855) (lf 3342703)) (node (lf 6375858207) (lf 869299194305052832) (lf 7315742763) (lf 14228357204)) (node (lf 29139809902597) (lf 7315628109) (lf 1085498367919587504) (lf 13893107776))) (node (node (lf 92919001391241) (lf 8781505959783715651750) (lf 977398781112287384) (lf 3227927)) (node (lf 118209782161559) (lf 106115557187741) (lf 1843297) (lf 12885426183)) (node (lf 53328528744465) (lf 117111747322053) (lf 8389533805) (lf 117659019165736)) (node (lf 100616656707747) (lf 1712335) (lf 8523800663) (lf 17046683715))) (node (node (lf 1695903) (lf 106114751783081) (lf 68725718605909) (lf 3350935)) (node (lf 119307280507017) (lf 69823350956079) (lf 1013431976714764496) (lf 16107044871)) (node (lf 123708011454621) (lf 43985364631620) (lf 69826572574823) (lf 126455917625396)) (node (lf 128104447402149) (lf 132506252353737) (lf 68727664902236) (lf 15435874383)))) (node (node (node (node (lf 1327238) (lf 131956428636256) (lf 1327238) (lf 1327238)) (lf 7315218469) (lf 121510599237829) (lf 140203706269886)) (node (lf 7674638256168252833928) (lf 29140413874196) (lf 139103322218653) (lf 3195229)) (node (lf 8117288054694580748428) (lf 140200551833775) (lf 64878098825254) (lf 131951596797976)) (node (lf 1368227) (lf 1794255) (lf 62129856946225) (lf 12482895930))) (node (node (lf 1237127) (lf 7449600047) (lf 122060220711062) (lf 3195149)) (node (lf 99516339658901) (lf 549473243359494186) (lf 105784551419033653416149022) (lf 10200743943)) (node (lf 14966595743) (lf 106115624206496) (lf 1941739) (lf 16107405424)) (node (lf 434213) (lf 15906513101) (lf 1085497268139327664) (lf 126456722931776))) (node (node (lf 900803498022609030) (lf 35737416622121) (lf 8255152219) (lf 3178785)) (node (lf 18143619768341) (lf 139100906021021) (lf 53332555735073) (lf 13422362631)) (node (lf 10625756950164884619280) (lf 56630687899719) (lf 8389533805) (lf 138549740404776)) (node (lf 127005875298467) (lf 1712209) (lf 8389615707) (lf 117661166649416))) (node (node (lf 1140957193) (lf 132504104607913) (lf 68725718556749) (lf 3211591)) (node (lf 972865490711134356) (lf 11732417495893935505438) (lf 1013431976446263456) (lf 17046683655)) (node (lf 123708011454609) (lf 114912455614661) (lf 69826438291503) (lf 12483739706)) (node (lf 792726454291169416) (lf 8855378520966094717072) (lf 16980345020) (lf 16912449615)))) (node (node (node (node (lf 4630585349) (lf 138553901154406) (lf 4630585349) (lf 4630585349)) (lf 486415150853947404) (lf 120960776315028) (lf 3195139)) (node (lf 5570207763) (lf 12617949332) (lf 139103053652125) (lf 3277151)) (node (lf 8117414157133615890572) (lf 1581121) (lf 132506789404841) (lf 12080873524)) (node (lf 29139809902627) (lf 1679437) (lf 62129789829168) (lf 123157785346106))) (node (node (lf 22541666164741) (lf 12819243183) (lf 123709622509769) (lf 3211535)) (node (lf 116558702772373) (lf 4501284809600976371738) (lf 140202833862871) (lf 11274616839)) (node (lf 12819095703) (lf 680003) (lf 1925291) (lf 12215189544)) (node (lf 11275640994) (lf 15906611405) (lf 1007699) (lf 13422362691))) (node (node (lf 112710479126669) (lf 7583703081) (lf 6376087579) (lf 3260711)) (node (lf 13745371906056) (lf 139100905971869) (lf 53332488618016) (lf 14227767303)) (node (lf 106113677910169) (lf 963883583378350214) (lf 8389501005) (lf 105565196386356)) (node (lf 1384489) (lf 53331750363153) (lf 8523833403) (lf 138551887888456))) (node (node (lf 3288604689) (lf 1080961229026295952) (lf 12839492374438441812044) (lf 3162443)) (node (lf 1269787) (lf 106115691405471) (lf 1925283) (lf 98966247473176)) (node (lf 1335331) (lf 8560226109437932765320) (lf 132507192090855) (lf 1491023)) (node (lf 1044931881915957384) (lf 6107619411) (lf 69827243663455) (lf 117661971955796)))) (node (node (node (node (lf 2483200005) (lf 139654889193596) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 531476438915366982) (lf 3285391)) (node (lf 29138736029715) (lf 104465886920854) (lf 69825498701915) (lf 3211631)) (node (lf 6375612447) (lf 35738289045536) (lf 131957033582760) (lf 1278019)) (node (lf 3557072931) (lf 5436448781) (lf 132507192107241) (lf 139650460008506))) (node (node (lf 40134926082057) (lf 16040452267) (lf 123709622493337) (lf 3326223)) (node (lf 47830836387863) (lf 104466222637210) (lf 140202699579551) (lf 1490951)) (node (lf 35736342749209) (lf 4899512325) (lf 7584194667) (lf 109962437656616)) (node (lf 56628003282983) (lf 663631) (lf 1040503) (lf 15033172035))) (node (node (lf 9961593105864873607174) (lf 35737416572945) (lf 122060556427418) (lf 3309875)) (node (lf 84122774184073) (lf 1564735) (lf 123710025113761) (lf 15033171975)) (node (lf 106113677893785) (lf 44535120453701) (lf 138554371817676) (lf 13893009460)) (node (lf 26391030841380) (lf 101553901283135817486237712) (lf 68727732019293) (lf 14362001487))) (node (node (lf 10805715085) (lf 3557187603) (lf 139103053766869) (lf 3342667)) (node (lf 102265185861787) (lf 140200686117047) (lf 884772) (lf 10201096216)) (node (lf 2886000675) (lf 630851) (lf 140203907735727) (lf 15033876576)) (node (lf 3959775267) (lf 1744981) (lf 572024230805094462) (lf 138552693194836))))) (node (node (node (node (node (lf 548883) (lf 138552827412566) (lf 548883) (lf 548883)) (lf 129205167022243) (lf 50583239802900) (lf 17114710238)) (node (lf 11879587985) (lf 3557179428) (lf 123709890928797) (lf 3195219)) (node (lf 103914386137229) (lf 140200551866551) (lf 61029808136231) (lf 117657945423896)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 9372022478413690945710) (lf 105565599039546))) (node (node (lf 319495) (lf 7449468971) (lf 999917878962077846) (lf 3211529)) (node (lf 46732801155093) (lf 104465886920854) (lf 69825364451415) (lf 3252619)) (node (lf 10805829787) (lf 106115624304816) (lf 8255299691) (lf 14362574934)) (node (lf 3557105701) (lf 7315496973) (lf 8892402629997261095088) (lf 116561118134336))) (node (node (lf 110511187435657) (lf 1450033) (lf 1794139) (lf 3277079)) (node (lf 118209782210711) (lf 139101174472891) (lf 53332690051153) (lf 12886007872)) (node (lf 53330676293657) (lf 13691846853) (lf 7584194637) (lf 123156577386536)) (node (lf 100617059377319) (lf 1695943) (lf 7986798679) (lf 13422420040))) (node (node (lf 1695919) (lf 132503030849705) (lf 53332555767885) (lf 3178821)) (node (lf 88520954912905) (lf 69823350956063) (lf 8302034753247350751392) (lf 16107233392)) (node (lf 106113677861009) (lf 40136872591368) (lf 62129856897071) (lf 131953475846196)) (node (lf 97318121824393) (lf 123709085524113) (lf 8389492828) (lf 15436734566)))) (node (node (node (node (lf 872488965) (lf 138553498501216) (lf 872488965) (lf 872488965)) (lf 7315267621) (lf 121510330671253) (lf 140203706269886)) (node (lf 1543675923) (lf 3557064724) (lf 139103053717709) (lf 3244381)) (node (lf 8117414157133615939732) (lf 140200551833759) (lf 531485236082032678) (lf 138548666662936)) (node (lf 1400995) (lf 1925327) (lf 62129856716849) (lf 13893058618))) (node (node (lf 1368199) (lf 4058562945784431853606) (lf 123709622509781) (lf 3244301)) (node (lf 117108525703317) (lf 549473243359494170) (lf 105785658223678075989245982) (lf 10201653272)) (node (lf 10671579287) (lf 106115489988768) (lf 15906726059) (lf 16912711804)) (node (lf 303109) (lf 14832738501) (lf 1007735) (lf 131954281152576))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 6241869851) (lf 3244321)) (node (lf 13745439023113) (lf 106115557138589) (lf 53332622934096) (lf 13422878792)) (node (lf 88521357631641) (lf 98530627489893313900199942) (lf 8389501005) (lf 139649252048936)) (node (lf 127005875364007) (lf 53331750395977) (lf 8389615675) (lf 123158724870216))) (node (node (lf 2214731785) (lf 132503030800529) (lf 12839366271999406669900) (lf 3227975)) (node (lf 972861642219094152) (lf 11732696719070832476190) (lf 1013430876934635680) (lf 17046757502)) (node (lf 8265006124671624773784) (lf 110514274869385) (lf 110620845065368920025317422) (lf 12886392896)) (node (lf 1044931881915957412) (lf 5839167571) (lf 139104060407996) (lf 16913129596)))) (node (node (node (node (lf 1409392645) (lf 139653412798566) (lf 1409392645) (lf 1409392645)) (lf 59376849469452) (lf 118761551593620) (lf 3227907)) (node (lf 3422740499) (lf 12148048020) (lf 8265136760400524181660) (lf 3318163)) (node (lf 1302559) (lf 35738356162593) (lf 128108608430249) (lf 1491100)) (node (lf 2751766563) (lf 5436448837) (lf 508967238280806448) (lf 126456320278586))) (node (node (lf 40134925950981) (lf 16040468655) (lf 123709622509721) (lf 3244303)) (node (lf 116560313417877) (lf 105016045559963) (lf 123710025162911) (lf 11275395112)) (node (lf 14966579351) (lf 1613893) (lf 1941613) (lf 102265856147496)) (node (lf 12080947362) (lf 14832738445) (lf 1007667) (lf 1695811))) (node (node (lf 13691388045) (lf 4362477585) (lf 14967087323) (lf 3309863)) (node (lf 17593863946248) (lf 864795044787683484) (lf 123710025212121) (lf 14228185172)) (node (lf 123705863954585) (lf 1035941177416278150) (lf 139104396091627) (lf 12080144436)) (node (lf 26940786663433) (lf 62127843385361) (lf 8255266875) (lf 139651399532616))) (node (node (lf 5436088337) (lf 1080969475564830864) (lf 123709890978005) (lf 3195211)) (node (lf 1270064574955216914) (lf 140200686117051) (lf 15705358498) (lf 12215058456)) (node (lf 2617548835) (lf 8560262138234951729288) (lf 140203907735787) (lf 1695926)) (node (lf 1044931881915941000) (lf 5839151123) (lf 69827243663423) (lf 123159530176596)))) (node (node (node (lf 4630683653) (lf 3288719403) (lf 531476438915366934) (lf 3293443)) (node (lf 46730922074131) (lf 12752183462) (lf 53332690034719) (lf 3244399)) (node (lf 2080595991) (lf 35738289045536) (lf 128108541313192) (lf 13423050824)) (node (lf 3557105701) (lf 6241755205) (lf 132507192107217) (lf 12885450816))) (node (node (lf 79790579942186610048679940) (lf 12819226791) (lf 119311307448473) (lf 3178773)) (node (lf 10256524826167014998022) (lf 103366643761306) (lf 8265145767599913156766) (lf 1491079)) (node (lf 53328528793625) (lf 5704884293) (lf 8389501035) (lf 11274936360)) (node (lf 10846892702916925472774) (lf 647239) (lf 974951) (lf 15435874371))) (node (node (lf 1302673) (lf 62126769446953) (lf 1810525) (lf 3211583)) (node (lf 119307280507029) (lf 35738356244527) (lf 123709890961617) (lf 15033491552)) (node (lf 123705863938201) (lf 40136939708425) (lf 1957999) (lf 116560312827956)) (node (lf 22542538801160) (lf 101553901350691461298487312) (lf 68727664902236) (lf 14362992726))) (node (node (lf 11879456909) (lf 3959840803) (lf 121510733455517) (lf 3178833)) (node (lf 119857371906203) (lf 140200686117039) (lf 7248314404) (lf 109961363914776)) (node (lf 3422871587) (lf 745549) (lf 140203773485287) (lf 15436529766)) (node (lf 7181000739) (lf 51132995624981) (lf 572024230804963390) (lf 139652204838996))))))
set_option maxRecDepth 524288 in
private def p2221899 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a72063c0c70541282e22b860a93971b1c4e54427818a109a4acc95901e52826016802f0539281e02580f2940b173c4954a038aee1822500c1a70de527fe053828893fb15ec2884977814e25da4fdc19109f927e625584a710dd27de200840493eb15ec2d2464d8c9a01724f9c05d0296193631986a90c9927c62b2850a93df00cc07546398d4218e24f6c459057927ae2e0877a93d31e543ce84a10f25217642e871893cf144c2bd85aa93cb00cc1bc49e387de10124f0c5450bcd277e27c82868803100428049dd88be179a4edc6e30019276619d89be90af215c4e349d78092274c14f49d58b5616b41da852b07250ebe05c841e87570ebc1d5837093a70bec17c806893a30b1438b49cf85ee0b1415e832b01f224724e6c26b1119272e44d829e93930c341878068938f011404649c5861e26c24e1c3cb078a16aa4e0c1ad09f926de0d689b6937f178c2da8404936f117c4db49bd87de10824ddc2a1005a00324dcc3d30b3526de47e8286936b23f442349b3853e071c03489b181860a824d7c1c9054526b62e485e2935700b4018842c935323f414449a7860e182a4d2c0b91347126421449a18a6608224cfc26f009207d24cec3f5093610724cdc5c90bfd18463548611001119ae353866a933302e421046298d4e18a2073c5590bd1013604080e7009925d64ba82888cfb19f41c3499783720a9a4cac1a703c5264e21888bc932321243ce498f88fa11724c6c3d506d1225615182a1047e22522d3c5330b4d262e37788a89313071c14f498785ba0a9a4c2c3d309a9260e05380d8930302e4069497f867610224bec469080d25ee2da840692f30cec27d4977851625d62dc840692e71264216497183761432436c1c510d90ae607c82b892df0d3428646358c6a01724b6c34d0a1125ae128832092d302c414a496781660a524b2c3dd00ba19fc354863292c7072414f496187de101a4afc0b911a519e633c838692bb0314215495b8676140a4acc03303c5255e0a380d292ab152427e495384be0c824a8c33b1111253e19d840a929b0964190494b85ba0a7a4a4c03d01b1251e06282a0928b029c20440e181c207b24a1c5190b5925060e2829e834306840f1467b8d2218761c3861d0cf524fe0978100927b00f406a485982ae216249dc0c5054524e623e8418926f029c147493585e20af2499c45901fd24c60b3826b065924be1618292925b017417786390d42198a495c5450bc124a604380688c7f002405586110d5218fa493c5770aae168a492c13b0635248e133806892431acc48fc4f300192476138826900d1246e1a984248ceb021c11b80688c27184c33a8386923315942508600922f1aac30a491584c6244e1ec859a92230d6428b8354921f17242f041738a561614121823d057505be0b7805f02e52436038806f063d242e29184fa921304cc22d84c0920f0fbc20f490586ce01cc1b24603851216e420446018c0616bc30049038baa0ab2480c5b30b6e17fa47fc57d04ce16aa47ec5b70bc523ee07c8305057923e611f81f491ef15942c948f58a6e17c205ac0b5052923ce33b838691e314dc2f448ef85aa0a52146c27905190c2e184830b00d123b625a860a91d702bc45e48e9860a0a82311c649070e188c33e489985e62262473c4a10bfd08ee15e82bf025608ea472c0ad0529238e24988e1859a17b246fc1c711bb0c0c14e45258aa2179a101c2110436149410148db891a236616a85ec90cb1abc43248d785ba0c7246ac8b30691234e16e82a091a3124c467c2d30bd92336246815f11970f9422084ee9193146446248c785fe0c0403448c583ea06140fb48c385e20a82460c2cd057922fe18382a0917b124c20a48bb8882057c078423b847601a245cc3af069122de29b88b588be17a2459c3b1075e17a2458c1c903e522be2bd8608915b191c338c6a10ce122ae279851a9153209c14b48a786a610aa452c5c9114715442f048a18b9e178a44fc5b50bc521c60fa887103ed227617e860891370714006489985ea01a2447c1c7111d225e0e2829c912b04ac0344893801a22460e282a2911f0be414e488d84ca01a20dbc1f703ea06140db488b83660a4a1d4c2d105250dde1bc837707520d22444c3ef0811192e355864a8dcf1b9c00648878d8e209a442c45f0829220e35d800c8cb71aac32d488187ca0de243fc6d70fb601a243ec6c7001921ee36788268d871b0c006487985a217b232ac6a10ca921de09980fe90eb0ebc1a3487383120a4a438c185001921be02e83870c6a1aac33b486d853e0a8c09a80c890d70cdc20b4869892617b2433c4990c152196413829290c703ec22e48618942134242fc5370bd52176245847b0725216e17e860a90b305a40344857876e016242ac05d008618cc354862490a70b2414c48518ce618f602e86230c79213e0d68286909b0cdc204484b81360a52424c279108f069c14348458aa213f2421c279051121060a3831a907f0fac27540fd81fa117241ec18909ed20ee004805d0c2a1aac31a461984f21e2c18387728c2f002430c8616907309e4143483788fa123c1c9483580be01841884833867e20c600483870c2e1a9c33c482f85a217aa416c5cf0bc1188600486230c4120ae0b1815300d120a62be8608904f06cc00648258a2a07240fa4823830e0032410c481092a0e4a40fc2590631) (q (ReplayFast.packedGroup 6 0xf942758499096a201c1f78ad3120d2b56577814712ae252406c803515aa093455a46958dd61fbc2d885bd0b8216fc567881d100e1e0c40a857b0d2a25240a3880f163f12d441f89c90c191a5640e857b100e2bbc2c487ed0dd2181c25a880f028e2a4c34a4b1d94d620620d0c03503412c6e2da85d70bb22b3c33e4b19859e1cba56fc1e302ee078215ac33f0676100c56f42458dd61fbc2d985af0b7a16fc15a881d0f0620540fc89c90afa073c12242eb8b7a0baa58bc2e1027a0c7a559c25d049a2aca56ccb030e1d2ad60a38ad8956718f430f8617032e2ad428085d70bb20cfc33e4281832e0a045594b15942e1da2589c2fd053d0a061408616962313d43654b0f8fde0e4a586c7db0725094e12981e296172a242ac87ae96130f8c2754a1d886a2872583c5c1120d2c1605c82a09607051c1904b0185ba28da57fc2dd0c112a1654285f095fb23cc33c4afb832e13f209fc13f15f304840694af784f609f40d28af295eb07744cbc2dd132d2bce30b8a7c95e305d43614aef8072050c06c4aed830a0a7a575c25f06312b065608407159b2b3c5664ae985c628da0efc03d03bd2b9e23084d095cb009401180d695c7064414c4ae185a20b5438d4adf87ba135256dc3bd0786166234acadb0c6618e433f869507ba12bc2694add84fe16ea56dc24d15b30b7c18f4ad7877a0f042694ad5828e2a4c56586330c6a18e430f867f0d2a191c56b8acf15aa175c3434ad787de0fcc0604ad595262b2c56783dd09a612bc569c5bb017609fc30b4ad187a2119c2674acf880e0e7c2044acd8c3a1a44238468b958218cc31c868b0d2a12b41f78889080e0e7c2384acb866a0cc42044ac9827a0b8418d4ac7849a0b7c18c42eb8baa2aec17580d2958b210c3a84ac3827a048c0694ac187e211242034ab185022ac255fc4a101812af61f783f3122f245c06042eb8baa048c1754abb823604742ff4ab987860f042fd4ab584fe2ad255bc5d5094a0baa55ac197080216ea557c5d505d215a42fe4a95952a2abc2804ab3832e06a430a8ab187e616ea557c33f0d0d2ab646c871295571d041c94aa984b20c72553c2e30bfd2a961718a62836306c42804aa385f62472550c1a303b92a7e0dc829e953b0b8c18c4a9b8aca170c2fd4a99879a134a54bc4d30b1e180254ac53909f92a4e1f88461080d2a462cc84cb0c012a3e2b185390b290bae17585fe951b02e41514a8b8436084c02982010c2618aa544c7a507252a1e2f48a858a6e2a02541c02500460352540c1a709f926964d280d294ff067c1474a7d85ca0b9c30f4a7b87ba184c33f4a798baa0b8c4734a778eba0e4a53ac5e914e714dc51a4a71853e0a8c09a80c886d70cec1b54a6f828e1ca2536c777072529ae0d1895494d323d427e4a67847e0742532c5d511cd298e2ea8a5a94c30cdc2804a5f88c2119c33e4a0f829206540d28a0e94bb0f541e78a4a91cf17144734a5b8b8615942fe4a598c3e19bc1a84a5794a61f5252ac1a714a70cec2804a51834e0a2a527c2cf05292936028811494971274252886e9493132c2cd4a47807a078a522c1fd030511561f9840681ef115407b4a438a92256a520c4f30d95268e4d185fe947f1c2c27986ae947b04040884a3b83220a4a51cc3d30a6e166a51bc251063126964d284d0946b068c27e4a3384aa166a518c2590b3528be29b84fc945b15242cd4a2b80be09d2514c1a303c5289e39f873b107528961f584ee9447093c29d886e93ab17244cd831b0632178c08e8449095a01d431e869892230c1c16048f384f609f430b46d7876a0ec420c42b991320ae403446d3834e1c4a367c6df00191b2e375800c8d5f1abc00646b78d7e0032359c6d700191aae36d800c8d531acc00646a78dde0032350c6b700191a6e367800c8d2f0f1c488468d80620032344c6cb00190d661e3835886ab0f1c1aa4357878e0d5a332c6d300190d461df8350869f0efc1a7435186660d421a7c333069d196633286588c93199432446318cca18c21fdc69707f5017634b805c80131a5c004461b8d42186a329c6a70ca5191635386448c831a9c320466f8d4e19ba31bc6ab0c6d1a1e35588f28c2b1aac30a46698d561a3232ec6ab0cd118b6355862c8c671aa4319463b8d521a6a1fdc68907f518de34383fa85071974141405d8c760172319c63300b9187e31b805c8013187c004461b8c3600224e1c9c313a90e1e1e1838682e70f2c0b94855804621524cfc519133d21763c7885c8387009c0e141bf804e06fa05fc025017d070601381c087f70cd41fd4571878615c21eec3bd07b915be1e1856e8ae70f0c2b944af878212ba256c3c109590d0e19883428087008c02140418046010201fc023007d0d460148350869f00a41a743db877a0f6a1efc3bd07bd030601280c094430c1c3074675879619d2027c02b009d0fb61e283ec819300b406441d1805e07422c1c3cb0b05074e01781d289830f24260458587961612261c3c9098512fe1e484be8b0f0f2c2c349a1847a2682026c02b009924ce081893292130f244844a1f85fa0cb250ec4b509d118e631c805c922f002448b8642943711a42f14a1985fa183a50bc0a71085185630a8008942b0cec1b345e588d21792509c4b30c15284625a83e5086a1392507c0a1107528363638189001919de19b8404870f0e1c2b786770d56) (ReplayFast.packedGroup 6 0xc9a618c1b30d9530be17f8828985b170c4f84c2b838a1aaa614c1c50d9d309e0e286ca984b071444145878a56161a1b8c34906e120ee02581f6843f052418b82ad02f2087c41d4c23825e0322610c1cd0545307e02780f0983b07bc04181f28e471c8c1c94929869a17142844127824e24a260dc51706a6144260cc19f0e69305e1e583c90c0d30564bd85de98270f4c2674c11971e1042152c0c30549303e0628433085530362a489c0981706b42a88bc7978e0a1a604c45f0bdd301e2bb889c90d721ac2804c058c22199c1a14a6194c2104a601c35308722572600c07112592ffe06180f097fb04ec1904bfb81e604a40774bf9839207d407980ef0252248a5fbca6108212fd60ce861697e712542ac85f097e315ec5f04bed82c22fb25f7c26d03dd2fb60a8806897d710c42124be987ca16aa5f3c5570bd501ce03880730b352f960ae832e97c70bf41948327175e19d25f0c4b50c0d2f7e2bd8607027218225eec07300de134a5edc177050d2c562e58b14913f11a444f897c97b306741434bd7869a108a5eac46308d61a1a5d4c45f17512f4e2a284fa97a3051c5e7c46909a12f361a689bc9797027c052861497930b7418c4bc78b6e17825e2c4630bcd152e2a585e69787178c2f083a508c619e25e0c4c913352efe0a4886e977b09745bd4bbb8946126c4374b3989322ce25dcc191052d2ede1478287176b028c4794bb38c6a187c30a88f3013a0a225d8c0c905412ebe09482a0975b11a447e89fe97570b94173886e97530cdc20c45678ace16625d3c34d0b8e143229dc53b174d288e1278a2310de2e9e2e585e0974b15142ca4ba38ad2158c4374ba187a623da5c4cb8905452e7e0dc850e879f0f3c4374b9d811e02fa5cdc645017d2e6621482a3047e04e41894b978992178a5cac01f0c7d149e29385ba972715144874b9181620a5a5c7c33709f5235e09d88d6971b07341534b8b87a6134a5c4c1c50d852e1e14f82dd0c012e16319862b00a52e0e058841496ef17445bb4b8187de10725bfc2e5049e0c7a5bec097017d2dee0a4832096f3159452d86010ba2292a5bbc5d310dd2d2e280803316952dd6479828a96e7174c2fd4a9f953e142a5b8c5b9083d2dbe20f85b511cd2db62a4859496d70ed42f64b698942133a5b3c147063d2c8e22f85ec90bf217c27e488d96ca2c8c4e98151111a0c9a5b2c16116c709ac1974b5796ae0a4a5b0c1a70a012d7e52a878a96bb029c5adc1ad051d2d66296855a906f17ac2ab85ed0f1e20da5abc1b30d8521d643a841496ab22cc1a34b399672181a5a9c141063502de07880ef02b602da5a8c09b027603ca120c23f048218225a7c66d069d2d3611c818b0411248e137892296970cdc1b94137826e03225a4c34f168f19bc33c48518a1614240de8851069d2d1605784149687150451a4b4187ea0fdc4184b3f8cf212a430f40bb817a02ec41d465d868619743134a03860e280a59ec5810c112cee16e8a9e9673157c2844b378b8a12842fd4b358aa228d2599c46907de1714250897d083e03342684b2393a60ca2578c63d0aaa150c232867c848b2c8c3c886f9048a2c843a942459646047c578824516630b3c38c42458aa2243c3ce82450ed92bc659186c10f22047c37c8b310b6a2ccc2ee8407137e007c3c687890b9a172c1d0867d013e2bc2599cb23023e2cc42e685cb0df21e443c38ad90f1a1e2436085e708da184c315825106420c640d0813d00a621bc11282169663228c08f483395f620ca597c5790b512cb608c812309a12cae2e788a2965308ac11181dc964f15dc3034b23823e15445914b258d621c744374b23905a047a590c0a714fd2c7e1288b0296370934172831895e32bc431041a9868206a42804b1988d226b258bc2e313352c5629f85e095ff1b943e0886e95b3097455ac143064119ee33d846e95670ef41e084ce955b0cd419884048b270ef41e18592954727ec14c484d95062b2c437436b8136213208fc11f06d61cda4a4c2e306350dae3a186f30e9a285c556873285d7098c190411f94ea1c3c3fe879b023e2c7458a87b10dd61fbc3c18b1905030cbc5518328848b0bf4194411f94ea1c3c3fe879b163a047c564824515d22072122c70f014a027c3f687c30dd20914559870f014a027c3f687c30dd22b64407828109d60f943ea803d03c607840bb8617158e0c8415ac1430c3d0a0624c84b5100e241c05c80cf019a1e0c0f08997063d091638780a5013e162437587ef0fda1f0c37485c10b7e201c3c188150af62c7c4078147048a097412686330c3e19fc30b8197056a1402122caff063d047e53a87fd163a1c3c3cd8aef0502045c56182e1027a2c5c175894901a60364123881d0faa02f408f81d903ae091440389490a020cfc55a84d3101e0dac25a84ea956b1f542c483cd07ba279c34188150cde1a561a7850c848b1bac3f785bf102a279c1f4824500d10a0653a87fd163a1c3c3cd87ed0dd21a5414085d505c617fc2fe8499163609341158ab503c2203c01e84eb07ca1f5258dc5d505c617fc57786390d16191c4ab8a7915620302140ca750ffa1c3c1408b1c95ab084c569c211074e014a140c6e90fda1e6c2c4869515aa203c40e8aef06d613ac25a880711120d04563828086d70f341f287d5007a0daa140c7ed0f861ba431e861f0c6a2c6c1408a530faa))) (q (ReplayFast.packedGroup 6 0xf2c3d280350e8209b42d440358eee1e9466b8cd90fc60f1c38187df0f921d7466f87eb071a0e3c1e28389079616a46708035109226d465587ef0fb70b1c2f547c994321fcc66f838d071e0e2439182cf0f921f6c5998ced0fde30244b047c98166293a1e3c7a519ae1c0c66c87e3078e1f2466d875c99db0e341c783890136293c3914cdb8fb633b43f78ce714351f261e38b210fb50f1e3d28cdf0fd60f1c1c6838f078a0f241c483cb084a10b421880b90f9200f466d49b58f6e1b441dd89b5108e2c54231846b15f93386123899499b716a4123893d03c6026c0cf8723149e1d7266cc3c5071a0e3c1e4838919b61fbc66c8722816b0b4405a4cdb943222943f94cd7878a0f2466d816b143213ac3f9845f19ae26b43f74cdb99ae1fbc66d8ce10fbd335e3f583c519be0f2c2d48247071a0e3c1c48ced0eba067c42481dd19ae32aa66dca190fe61f8c1c6838f071232fc16e8cdb19e20ca4391875d058a21243c74ce1878e0f246704cf1871a0e3c1c4872319df02b45274ced905e337e5398cde99d716f46464a1987920f2c50c4ce9831a0742673c38d071e0f241c483cb0b9e17246558a210fe533963f384f30cc9337e66f874099c7095c4374ce1818a10b266fccdf0eee07143324cdf99be0e3c1c4855c99bf337c6708ce300ce01943bb8c1706260a7a671c78f19c60b44562875c99c71e3c5628c710eb9338629b8ce313821d7415f8ce103661992671c537059627043ae4ce180ca0a6449985ec99bf019c1c7818f04113376128819f0425336e1c6838f071205743914cd982ca12342754cd783723262431c48110c532361e583c90c0e1fca5b2c2c516ca22646464cd598fa325c0344cd388d2179a668c74f0e921d2c2b28594999f073414f45858b8a1d8211bc2370b09333655680a10c292a46548831e99970c1c3a84cc98ece097c3994cbf8b92239a5b5cb6b0bd5263601d898c88ab029c20342b3813e1152134cccb0525015e35f877700ae05841598899199232fc134878299931ddc02b81610d7e0acc44c876d0ea22b1613c884e957b2af428442b380ae1ddc35f8151123a0c9a134c05702ba1afc3bb81650efa1db4134878505661d443bb86bf04d2015c0b28ac505290ace2ea86f70eea1af43b882790512028c04e8287162a066430b8bc2841b16ac1d685a4820b09e41598287041a178202bc10500ad04460d588f2820703ec0884057865e1ddc35f8103048e09b448e8735065204c4088805100ae0ee464987830aa2068c10d4ac58f0a1df42ea809b14361de40598ac4997b155c2f7426998de09a40a8891c857317fc11685fa828b051401c80d6851b01743514269865e0ca413888c6820b09c41974103820a1d440818294820b26dc65e41038206063c35b41038206117c0828cbf0f06228466441058d7e1ddc082826d04d209c415c828d0ed932f665e8782851b1d4460c809b05190416082832e9997062435b4cc9857e1db2663c1870d6d331607d82bc998714bc15d4cc1811e035a65fc879197b17ac5f984811977155c53640cf87de25844838405019e13e40f14cb98c72191c0604bb5851e0a1c5da8c82996f31a448f4c55815a3152326c1a5032a185a0a6c64d029932d624c8a20996709041534cb18a5e0b02657c47d0bd12d2629b89c095832b2c5604abd86662d2213bc335157909ce139806104ed288e1318a228d170f043454ac187822b025fcc51517f129761e08a5c98ff171463f4ba387862e8a5ddc3c1177502ee01280ba967f0f0459f49f9878227e2525c3c1149530162e3850896930f045a44b4186623012592c33516812af60128abc95ff1fa457f4a278e422c9215cc2c50571225635a8a2690db31a444a400b801621b2522c27f148932b605686ae99571e3c1c9469780621a5a1acc03106b10d5e018835699530c6419082df0292187a653c18b03a1329604d80ee9947004431f4ca1859617b20d8c33d0361327e3f98392815700740554c9d91161a9a179c2f3057e061c10449d793ae09ac1328c9a9693128424e8b4893af072428b89d686ab00c41aa4c9b93a6031c0344c9985e20a7a64bc1c706060a7a64ac2cd0be1324e16984950bdd32462858b3b1231323e169888c991b0c9c194826517d9322e634800c991306cc4ed4c8787aa052426a4c8587aa134a641cb15178532064a086ae98ff128447385b5083931f61518135053d31ee09c842c98f317242fd4c778aa213ea63ac0b9137931ce18386088ac31584100c2010a5131c6445866498df0cbc19382ff17d9226e44d82a2826f0a8409b860a9887106c6214c6d91161b2a635c47b08b921d643a841698d300b401782a298cf0b744a04c65838e0c3414f4c639282220a61ccc25054530d614f889b805e226a4ebcc3513ad04be17882c505420a7c0e38c3904d601a4097893498c3170c172856d0bf9317e23484a10b92177c267858b166d31760d986ae98b7221c1494c5991161b3a62bc1b30d553156164829498a706cc3534c5185960af2627c71705aa31361498c4b83661ada624c45f11b21c5a623cc2313422442622c1b30dcd310e375886d0d95309e613829e988306cc3674c3f86ea30f61d88348986f09643d44b87894230dc2b281b9170d30ee12c87a698730b145f68324986f15942e2850a93af275c0fa4c35805600bc0fa4c3385e2) (q (ReplayFast.packedGroup 6 0xebe0e483ae9aa313cc44143af929616d41d782a2951b12845468b06929707244a588e6995f007465745178392012c28b81f5048e252c18c4d4f9a8a190c32386690c720ae42e485d308e506962dc83f705120a1c0d281950c7d353612e8a7c950b0b345424d4b89a21244230868696fb174447382e716fa16ea456cd47115a1c9a68ac46308d6148c68a83869a932124128819f108e0c64147827b04fa24b405486110452189402081da915b12846a18b0706a222b46a24d4785ce2d4a6a2cb9d017e025c1444d4389422e0252cc3bf14b135061998c7f0f7534fe0128029137a1b625a3c4a111ce31fc4f184cf0ba2174c1a88397168d34f613e80be9a77174433c4d3996321cba69bc72714f21c6269ac25103b92f061718bc1129134ce4038a790f3534be6998742932326444248251033e1e2c01b8d2e950b124c5424d338fb21ee436a879104f2175417189491072210c1578319034a02421e4c8690e85005e58d8251033e211c1908319051e16dc09d814102920b7404d8ab9057607e466e821100a20e9c00b811507922e1268fc83910860c640d28d1e9a632ba43a94d2f8f121b043c68d229a5b29543eb4b5f829213240d28195199a18d2361c88310861b0a507ca0f108527de423827916bd253e19d89f7129d34ae0a084d09a532c64365404f80be04ac02780e89a4f07241518c7d01ca209211bc51109e208da692cb350e8d087e4a48319108620e405080a9043d038e0718d1c9a47067c1288b1b06320c8417381490c3e3486479828695e7024c13d80a915e5347e050821e91bb073c47d8068839f073c46e4d1d82b621b268dc19104a2078a2c2c5b30b0a1daa68cc2fd1262341a68bc68d181d0246048821e9a2b0bac437467788be19da689c15b01d5279e1f489e69a23059c0aa8068918703144614d0f8976181a686c43311d5342e0ad8068995f024431f448f8bd232bc247482592462092684c5a301161692063c0691392031a683cc69139226ca10fc141043d341602380689a0712fc3074d018632265c0ed4cff8f5a13cc43e4cfd86ae25725f4c51917d127f628a89fc99f70c1c476412f89021254536402f825e00bc64c4cf98b7e17044014cf780660d9a67ac92b1019123e24783928b6716cc427438f87fa0e241c74cf3868a0e4a678c1c700d133b62bb83928aff15fc44e4ce587ca339248dc435123533ae40184f30d55339e22f85e299cb15ec28985a299c31d2427986a096171ebc2ab8b0a99bf27243058609097a336e2be806897c722746348be299b31fdc246872499af048406b4cd585ba0c6a64dcc230579323e24083929517111c5454c8d828e035a638cb490bd131be34c84ae90432c544374035806a20825b2c03516c92fe601a8cd493af00d44eb49cd806a27325f6c03518dd049e01a812697b300d4647412f806a04ba5e4c0351935223601a888c96ab00d45fc49d3806a2fb2491c03512450a0601a8280872700d41c949cf806a274a4e4c03513910c2e01a830a918f00d446349b5806a273a4d9c035136521b601a886c923b00d448e4859806a216211dc0350475226601a889880d300d4034482b806a20aa3f7c4f30d4d0406085811508b204023f3c0a712ad1e965aa84108f1f13cc3594085810a022c0fa4777813a18823aec4f30d9d1c0e27888148ccb1e0c3bc84930e2d1246268839909a50f2624986d4871f1ff4397849108fe2c3a1c4c49308fa123c39143138676251201acceb0069073616685ea80cf0d34602403587922f643ae8067006a1dda032c01510a900d64da87ef006a16241c7838900ca1e3c165866480cb0aa4032406797b21d741e487030eee0196646878f0f4a00d403380650be62a9418981cd0fcd1c0e3d2803504b226d43f782cb17921c0a60bc14712992f666068034977324dc2dc817b081200845d98a2184c62ad23f9c8f317b10bae0a482ea879332341e482dd006a1fcc3c78a6319c91fce51083c98eee00d41e487f3039a1f9c54fc565153d2dee025887496672ee427e4a9d869a1072527c33f09f5140e19b8502839b073414f4a2185e21dda179c2f3057919962ad85f0842b14dc10a43cb8942241a1e4c3c90796183a0e6c1cd0cc91936326867891cb0b5447247eb8276047a3f1c0b908450f160c88a5287772f2c31a4035806a337c3f583c50796168a1c6c1bd03c100d601a89b50fde0eec1e28cdf07961fac2d48247071a0e3c1c48c170fe62a7465587230f6f123464a474188061402381c06700ca0e3c15d82bd041224cc0c3829887771f8c01a89b50fde33ac3db875d0e82051c3818389071a0e3c39180ad05aa0a440c883ba8e83337c3f583c507961d0419043bb806a1fac4da87ef19be0f141e580cb14420eec3a0c2470b511b46165829487770e341c7838906320c840a481410e460b541dd8c710e810eee16e86d107760e34033838f071207540ee851f04521414457805d0fe6195c57481c3195605d410482ba94431b441dd835b0a2614643f387410a0209440ee81e3064206f400a806f02820104314861e8f6f1f8c3db86d107760e341c783c907120f2c3bb81ad050e0a3c41c85b709fa32ac28085530a82288400f87f311e619e424e85ff143329f44ecc25716f500de01b81e2936b1ddc67388a28fbf02cc42947c9829218f21e3c46913b100d666f87eb078a) (ReplayFast.packedGroup 6 0x10cc404843f0fae0d3405888110fe21bb40658a3718aa34d43ce81bd0b9e0b841e78b9712d5243665b864f0f66204401b83fd1252202422183ef06b6355c40e846912fa278c04d801f0e6220743a787f10f8a032c2f185e70b9e172c2e683a10f3a184c1648ca70c4a0a4468d82dd121a01026abc8e50e6124a6327874f1b2e1eca327ccb70c9e1eb43d58739006e355c3d38433087e02c43d487a1052a24a43c3898d85921c6a494c9290ada12841a686c50f46032c55b83cf883a108c4c683f7079d355e32787ab006e355c58c87b09aaf239438d464f8c9e1d1c01b8d570e51193e32780371b321d0c21980b11b471d1414a8a790e6e0b243894d998c9e36646cecb190e993666327803716eb2394389464f806e32dc6cc8d9d16ea128420d8d8d1b0e2c6c6a3864f087e02c414a8da509421cbc39587210e3e31e44d6834d0ad611ac6d14da594f20b243cd878d0f2e1e2c2e489ad0bc20d3458a85551b47118c4c6886e8c9f1fe43fe87d918f226b42b5846b08c6193a5baccb7006e36646ce8da3100e1b643ee87bb100617246308b751359368e062843305421ff416e89ad13363686264831a9b3b367420d8d9f91ca1c9469b80b10da13676472872711ca366e21987249b3332dc6cc8d9b0942106c0658d431a7e2c1c05c88d3197e0e1c40a4d9b9b322c646cb88069b3300dc65b88e51b32106c2508d431a7e2c1c4c382cb1a6d261e05c88e501960a4c39586a9070e06144c34d9991ca1c9c6cbc0c516020a82645c2cb052a0a4c06f82a3030a322a647c557191d364658c876894cf0a8c53382a09b072c6440a4d77867634c60d68500994f0aec5cdc29f0472329a0a5c9730bfd00de65b80cb029600dc3aa879f0d8a1ecc39c87ab0f5a1ec458c87a7086610fc3d48d830f4127ce15c84d1099e2aec03b89f2806f00dc69847c786320c6c12e814c806f052c65b80cb006e1ae43ad876b0eca1ccc3b487c70ec2128465f82e71a461d7c21f8759069a10744c6842307ee2e6c53e4d2388d235b23e3c76908662c643af4037829632dc06580370e9e1d2439f873b0e9a351c2e48b190e8610cc21f87450e7a128459b834d0ad6108c326cbc3079319146a24037829632dc06583c90c9a00dc37687c50fe2205c40487ff034a10fc3eb834d083a10844c684a31a8a191c31c824d037a0c64116850e806f0f2401b86d90942361a01bccb702960f2432680cb1b0210fc01b83c30fca1f7449487c6806f032c65b864d1b0210fc6c68d770fa209440cf80371a4535de6a38b1b1b1a2bd46bb4d8d86660cd43dd84a108392bd657a89ac9b0712846c64d77900e1f0c25081a51aee107a6c0c7f90ffa1fd43ec87b90b9226b425081a51a8e2cdc2358463083e15ac3438d6f8c863512326cd3f1ade1f143f8881d1012286c23489a90b6e172c2e689e30bce028414383a10c9935be69f83fd01962c6440a88070fda0f2c2508d76977f26b458d8b759a8e2bd62358463162a193e5df896a843f17541718279043d0f260628251146e067c57a414b8792052c38d43cf8c72191c05f414b87921eac3d987390eaa32dc3d686c50f3e1e8c0658d6f0f5212840a587a7087e02bc24987a1069a24a4211899d083a26342b5856d0b6a1064473833702420f3c1b2414b8f561ecc2508739160e193c0a54b2d8baa09e42dd464f8f56118423386c50f3e1e8c0cf8b430a0219e41a0840316e9052e4b084d1099e2cb45ce80770c8a193c0a54d6f8e721d5421984390f4e29543d04d6b86ae10b21e4c3c91a631d8c408874713231b743f080cb1b290f261e4873107921c4c65b8d6b018a0f240658d3107fa360a1e4ccb707921dac37687f11b221d3a1e4cd6b018a02e44c887451b0a12841668b07079126466b580c5017232dc4c887650ec212842118b07069a1d7c21f8758932335ac0628cb7019626446c080171a7e0b3400b8a3705ba0b9c17282bb03f235ba6cac251146e067c4b58b1b05ce078c6c9c06f029907461668d7d03a136466c88816993f125464f4d9184a2212451b819f12d607740a08149037a24b26c7cd6903a136361a681a50839362e3958d89869a1c7a6c1c7270942361c6c187149b0f009401484229b0709440cf8847051e078c13d827d0e3a328a1c3c3bf06660fbc250891911ce18042e885d30ada360c1c34d318e4a1c9c2508d3f1a862c1c1df87151aee1caa4c8c43f11c626446984387877e0c7c2488d73049a0d341c34d858e6e29e43a24d83828205246bd4b5f8ec21b643ee87f510061e4c2ea8839156e252442185ff18c22d7a6c0cae90ea61e5c3c689e90f261b043c88d7f9aee2c1a6bec2cd1ad135ee5bb8639159e191c5ce4017859a005c3af4d779a8e35143238645143235da6bcc257064135de6a38601063615b40a486389aeb0c0c14e8239057535ce18f849109a6097453d4d05805634126b8c55914ed35be0cf825112d6211c66e828f042205242db80a9074e2ae45c24d6d95660b9c2508961160e13445ce81490c8a29f26b5c2a3196e0a8411f8ce89ad30a9c0c582ba9acf1c543928a550e3d3596240810e82030404098810a83a30a9c15d823903a1358e63488a89ac3128458343cb900e0f2c3fe4d5f9a721c9269ac297032234d26aec0b9160d356e2e48cbf14361fd26acc8a51a65355e62a8ae90f2935563d48d538942)))) (q (q (ReplayFast.packedGroup 6 0x26c53f4d1b84f2347c18d4d138baa268a507c305060601a46828d12885b252458d8d47141e20e21e4cd43077e12845838d87083636341f7838705ce0b946b683c908ce11844ca8bdd1af610b443743c985ce09741e48a7c96bf2d7c171879299d325243a94ae7879a135246fc49d15cd076e09d896a81cb33a415340e384a2067c0ed403781c603943b58037015a1cc201bc03701c603944c5876a91931a742b840e581c61ecc65b80371a36202440b88c90ffe10fc3eb80e5125202bc39840e5902e1ffc21f87d7069a02e406180e5084216e428681b911be1bbc0f681f31246146a494c731069a1ffc37787c50dda032c6d2892900661e741b38839108600846d583f7011e10826d5c63f02ee1432464c0e3006e346c1fe88c9088536a628c8da7981a206a464c7b300961a9c4a082dd103e0c6440d82471191369663d80e90276053c66a8b969a37031444886a6995f27e454d40e3806e038c6578da501be346a6d2c0e3074a00da68dcc41052d32be0718cb7101600dc1d280b9018a030c0728801195e10fc3fb8b0718cf12ac3d586dd0fc2032c3678c671a170c6c18c807504960532657c8010ec61b7c3e7834d084230142dc85650a1a20340dc892303da237e0c88286912f237c36f81c5112e0b741828069103e267c4064b9f98f6346a4b9c2dd0bf22e7c14e48a98c2a19440df417987fa1b7c36e87bd019624a43ca85d505c609e441c82af10860ab40bc8cae874b224436740e3806e0e9445480e301be221e443829681c722a465b87ad074a00dc07187a90942342c4b94d9b815a1c6a685c71b0096342a4b9c7a90f420d344cb40e3996e00dc21c835701c61c6a454c3a5006e25cc01680df115134d66428d61052e34760d986b2994f31543cd4c8598ae0a5a4b9c3a5190a00dc0258973194e12846858726994f012c21f8ca69a1702b468e80e8994f329c69b80ad11ca31ec0748d33029e266c16e8b96994f31546af82cb1917222c3544c85874a25cc01b8cb7088602c414a82970366322c64284a10d55322e4018a79114a1e5c1658814990b0e944b98c851a160b74171829d0f26365c3c54c85874a25cc22180b1052a0b2c469899b0faa329c4034973806e32dc21c82a106ae038c4b982dd0bfe17545eb8c8b0e312f5e4cd872e81c702b407143a5996e0e945eb849909421ea406284391ad52f5e1d28cb70f5a321405c80c50f5234d43d3843f17ae1e8269acb070f51265e20e85b50bfe265c2864c85874a321248cc04b0d8e299448c87870f5e14644748923036d346e0a78068990b00dc54cc89110f924a60578c7b11be0a84182806890ff06640d58616885b15ac59b43a5925200dc65b80cb085a2a6443f80b9005a031405584a1100e200c36c87bb0b9217844d683a509920c6c63082dd190a345603589b2990b2c5452540ab81561d943ac8bd70ec102ae6c680ab0dc21f9440a86418b9226b463c890f1a8e0ae468a40ab9b1a321420f84230b7216d41fb83bf069a17ec3ea856b17860a1c1448641015532163ee88070db21f342e489ad18f231846a3846b08c615ac4378c378292321254cc439087e1fd43fc87d90daa1ee43fe84a10b9226b4235846318f22a6c6308d47121e157c2b587fb0a6e21bc28c81491532168a43fc42d125200dc65b8c370886188c2508807135a132469a46238196188c6cd8d990e56032c38a8d8d1a8e1c9c6a286451a36026c14485b70b722cdc55c841d0ad60d345e187d48c4721fc3278cf11b1a34cc6a3890f135a172463c8d45074a118c55c856b0c45366e0578c7b11be0a8416e830500d2266c375442d925200dc65b842d017200b406280c301ca366c21f87f50ff2128420f85b515361fec28c8923118a1aca6cdc4431126238c6cc84a10e4d36663938d8b0845224e43f89e9078212843b086d90f76024243fc64f10fe17fc171878b17ae1e4a43fc5b50baa107c3c9442d925200dc65b842d087210fc3fa87f914f21e4446f88e910fe1acc0e28897133e0b7448c87fa885b24a4449842d0942366c393442d912612841e08499196e0d5c21684430ec21b643dd88e313d2024613c8289050e007413c82e30baa0abc4a480910631224e4948cb711261fe432788e30e5534d6469831a912724a401b88931b3634dc38a8d1b013634d416e8897053a1a6c3558d97837225ba69ac9010511346e4698d1b124a03a268dc8df005601140348305112e1a6c65386aa912724a401b8c370886238c4494d0b8bfe17543c58ca70f2533c63a98a790ec1224e0578c7b112603a409d814f12922e5c3c5879305ba329e1a68c7e912700ac4494c7b808a056c0744c37886622443594ad19632201a548c14f1a1524a601b892918f600b40618cb7087202e410f850f9ac2200a10fcd8d1a7e2b441e084a10ec2143c10f87928a1f12841e0835b192e01a40358ca7100a159454882dd14fa0a7c33781b9069e143a548c565094230dc5484ad195a201a45838c97079e1e4a568c06b1b1a34fc58387dd194e20142b28a9b15a218042e885d31755329e0258519124623143554c7b913600da5cbca0919e20a720a5c5b5029525f62fe8c610ad6292a494c03707fa110c486c0c51135193e3cb83cf8baa2a9a071c0c518d20a8415180e3047e03a40228c7b00d100de65b864f102e1d3c3d98037121a1ffc6ab881d0e62) (q (ReplayFast.packedGroup 6 0x1ee03d8764806302dc01882ed0e5500c60628037085635ec3464017806e005c0188daf1b4500c600b86b50e761cfc05b80310e8a128407586410e9903ae00b803703b6005c01887451b0a1ccc250873b0e7e02dc3a4803701961d0c3898d4307de241c16680b911f6073c085873d06a23414336867301d6192409d84288217128448386b50e760cec44480a1015214040ce86151a8e35ba018c0170e661ad439d873f006e024439b80310e9a2c644d688850e8500c601b80310e25005e00b8037021636bc4c38d33163226b422f84151ab60b8c3c8410b802e032c1b7810b19e21e3c6998d47085a17244d6846b15722f04360878913d21e4c0d28bbd1a9e107a3c7c017021633c401b80cb11d619360e88d3f1b1a351c58d8bbd0c9a17541718ab91a35193669f878d13d21e4c31c89070c8e3512214cb7d1a95042e00b8037018a042c21681d1085212643268753162e1da2326c885156626b43cd87c30dd20242216cb190f361fb43e186e9085a1da2085c03711d6042a1b7c7150e321c7435887210121042e00b810b03a334bc3af410b802e031401b810b0ea6175417189a28217005c01b80c5016e01ec45389f680f71b843df87e5085a1e5a00bc0170da2351c58d8c550e5e26b44b58b1508c611ac0a48a26802f02dc01b80cb0216106c2508d871b1a005c38a872103a234e403d872e83a31c54395841b03a21c946b3835b1159005e085841b1b1a12846c38037002e0dbc3b485c9197e0ae417387690eb62bd21b7c4a1141e211c05c8b7080f717244878c791a8e0694291864d083d005e20d84a11b0e02dc01b80cb059a238c1b780170f1e241c05c82510d7623740ad80eb063201ec08a845f1ad91e3e47184a11b0e032c00b8d43120e0efc6a38b1b1a8a191c5de863886df1d943fc850f017227ba085c0b7006e042c395872706de34e43978725071322144d6436f83a20bb66018d6683a30ff427883890829072e6a88764821702dc01b810b006e072c5208b19135a117c20a878e83971b843df87e5177e2052085cceb00630b3447d80c503a210ac0e7803100d2056c075807b0216242421440b7806e02dc3d581cb0e8e26443b180ad0e51072e3a38daf1002072c3ca80cb0fc21b7417185d518c217fc25587c683971d1c4c8876318aa1ca205bc0b70e72072c6cd8d1f0ea9072e05b87390f3e1e8c01b81cb0f0e36bc3d482ed0f4e0dbc14b8457832221aa1b7c78710921d52176c4a10baa032c55b8b07166e02e42b58ab101da02fc09d8d4b0c85072e05b81cb18aa1c6a0e5c0b7006e36bc3d484a103961e9c17680b70e7200dc6d787a90eaa12840e58a850f4d072e6d787a9160e02e44f940b7839602dc01b836f015e34dc0628b9905410dbe0e580b70a0a00dc22b836f1b0a22f453c878d0d821e246d5879a917b2ba43c94457839602dc1fe8505006e0dbc4c3845719e1072e05b81cb015e1c4c0e580b7016202bc68f8714839700dc6d780b7039622f43a2874d0d6a1cec39f8daa917b00dc6d788bd18aa363439384a11b0e1cbc3908daa917b00dc6d78d8d117a12846c38a670ed21d6c6d54a67806e36bc45e84a11b0e36341fe80cb13de02e468048bd9b1a0ff40658ca30ec1072e01b80b70396076e45e871283971b4401b80b707fa238c38a8daf1b1a032c65140b7816e076c0e58db483b702dc0e58db70196076c4c3c8e51a6d076e2828d8516be0f2453c8752839700dc062842b018a1a340c682a2816f02dc0ed80370196072c67e8db30196348c0568d388397031421582a3069606e428640b7806e141405b81db0396261c6cf875e930f1d0c6c08724839700dc28280b703962394165871311ca141469f87270942241c4c38d42839700dc28280b703b6032c69f81cb0ec21ccc25089071a8602e41c3871505ba35f444141cb9a7e032c68f873f0e8a12846bf40b7818a10ac6348a6705460a841ab81cb030a0c140348d05016e36c6165829283b700dc0ed8db1006e36bc6dacdb51b6f1fd453c87909b6b2c646994db1819636bc67e8daf1b6236ce3ec86d50f721fd46d587fc9b6336bc0658d2318aa34e2691c6b90ec21da46918cbe99fb14146d88cfd0e8536c658c8ad107921d320edc03703b636c401b8db311ca36bc69b4db3806e1d4c53c8daf0ec136c6368875f1b5e1d84250890701721c5407780ed059a00ac0a78db083b7076c69782850a0a00dc0658daf1b0a0f245af41db850a076c3a180170e49076e01b81da9b6303bc0768d75010201a20edcdaf03b61c4c3a282cd11f612846a18b07069a02e439e80ef1aea34120edc1db01e600cc12889949b5f03144f9c0ef01da020443642ed8f62172415486c50f3e1e8c282803701960dbc3d484a1197e2cdc15c8a9b13e615ac23584630c26187433f866305da016c55d812109a6108c1a683dc950b2a1438d4dad84f613061d08b4086df03141b744579a5e23ac69b436f88560d5c2148415082e115c1b784c1025a03aa6d5c5c9094226b4235846318c231e46a3856b10de0524190807980f2134a6c0c0cb015e1ee46514d01834a107a651c251033e211c0f1828f04f609f40118ca287130e2439249ef806e27ba67ec6d51b0127be128819f12d627bc0f14a0f84a2067c4b58d0113df04ec4f741d199fa10ac0e88031141d29464d185b714a135ee5808d7c9a3f) (ReplayFast.packedGroup 6 0x107c1c38778834b1dcc21c877a806f1de4016cb190f050076171876c802f005c39880170f6600dc01681a50fde02bc015876b07fa1bbc40b81d1101200743eb804b01e62fec09d82ed0642096440d401d8f8a1bb4065834d125202e421085b907ee0a24143850d003a05dc31f41a5802e1ecc3a781a510221cc43f887c50dda239462a881d0f3a173c1288bbd0642050456383a5962a178c5ea8634834b005c3b580170e9e005c01683fd0dda06941ad81a7043f0a1c147850109fa09ec13e801f0981069600b802d07fa1f1437680cb0fae069c143828f0362056e13d827d0c7d02de13d827d172900b600b87ff002e02dc01687310ed602b44c540b7805a005c408803703a2202405b804b0fae0cec4f1845f08d231c440e40b7802e00dc01680b703a220243d9815b0136254428b87d682b700dc00b87b30dde2d54079881b0276253205bc01710221cc401686ef0fe21bb401b80cb102e074440483ef016e00cc02587d7069a10744de8369094602e426383d5080e026c5ce80ed0c8e2e7c10e8638816f005c01b802d0f661cc40e8880907de205c0a786ef1b4a03cc5fd80b90276056c2108069069a071c3eb8da903ea091c190402d802e2044016876b1aae207403dc4690a4900b600b87b310221d3c3f887c50dda032c696835b12d62ef40a08d488057087c016401780f6005c01b80b70056087c48f81a4843f012c08541a5806e005c05b804b06ae2574019807b034a202c3fb87cf10020d3450a41a580960114015821f13660b740d289db038a2fe45328796834b12841b7869b074a0694448421f8d56224406e8c84816f01ec00b8037005a32dc05b417981362542016c0b101de0a5c0168826816f087c01b801700f607441ac842d016e20344058c410aca142c0dc81ed048e2db205bc179016e1fe41e58812816f143c05b87fa8a1f128458380b9113510b628c83768797317c21643a5815a1c7a10fc357006e005c4ae821f10161fdc3e78801069a26f405c83a4843f00dc00b835712ba31a403d821f02f212841e587f90fa2204c1e984cf08d210b639588e510290f2e2168b870fa5087e10f88030ff21f44250833b160e222405c8ca4843f05e410f871f0a1e030c1e5450f9b2e0a8a1e5c92312de06e40f6819114a6347210fc0ad01de069605c8d3482f31c9c0568c848157241c10f407b80f61d7403d8763034a203c3d58017006e02ac3fb8729135a117c2e4880b0dbe074405781791002104c061833707961f3c1768cf487970d3467b83ca8157202c3d58017006e07440558800834b01ec0d2872887970dbc1a683cb0172108460285b90bf20a245a8831a879725cc49280f0875f03144488d16834b00dc4758037002e074403d880110161d8c3d587f70157319c055414f81362d6a055c36f120e1f3c05c804b01de026c3678843112e1e5203dc017006e069403d864f0f621c6c3d685c90d8e005c01b81d10f5212840a7836f01861e84176864080f7069400b803700f6074405583af0e4d02ae05580af079602e42878389100d02ae6a9868c80f7069400b80370c9a01ec6af8d3901961c9c250858f0096188c05c80aa8b1f1c9c25087151b0e2f5c17282e70d8602e40618d99083e108c1ad85b90b6a0efc1448b37013603cc09d81710642134c248806b0b1e2592361c8d317ad01ee0d2864d002e00dc634807b079602e406186c3008a012c0348c9711251b0e1e580c3015e03cc0ad8069192e35621e5c0af01da31ec436407b8d1a128403d8d8d1b0e1b0c05c83cb08460efc6d546c3912234a4359468d95a21fd2326c017006e07420d2c017006e0694326864f83a23552326c0170f5a24343d484a106de1e843638a990172030c20f82ed0b6a190654d87ae829f12841b787a1009603c40ad814f172e0b7448c450f8942107c2da894a875f12841d78016834b32dc0d242ed8096143a10fc423069a1f2a0edc5190ecd069601b8017043e06940ed8c690e56012c39380b705da1cb4061850f8a32248c43842ed81e20a8409d8cd483b706940628037054606e44ae834b0a1a1caa0d2c017043e31a401b81d111d606943b0875f184a2a320d2c359034a128453c81db0f222c1c05c8b8883b7012c64b82cd11f601a40ad80f106ee02e428c8b07181a1fea0d2c04b10061fd40d28c97059a23ec034815b03b603c210fc03706ae2574176821f0e4d0bb600b803706ae257463488eb05da1d943ac8761085b0d3425080ea85db0bb40d284a114f2193c3c5836f869a03aa176cc97059a23ec034804502b603c405c800d12820b7417684a116dd0bb63e68d770fe9087e2508d9901720a8416e8d8b18fd076e05c821e83a303144ae81cf91221a320d2c7dd0db21eec0488792833b2cd4389410b816221d2075c7e3132d02de2b28c90802f02dc00b8cb7101500c6090841e802f005c05b8cfe802f005c05b8ce0802f005c05b8031015a32dc3954031802e02dc01880eb015e1cbc39586a9135a333c16e8da117ad03ae68f8d910ebd01ee6c187f8806301ec0188017019633c432680af1a6d01ee00b80b700f602bc39580af124101ee0188017013602dc03d8a7f0e2901ee03d8d1f1aa101ee3fc850f13b602e46bd4031802e02dc01b80c5006202bc215868d09e61caa018c0c5002e026c05b803700620744361807b171a0b745288d130ea5))) (q (q (ReplayFast.packedGroup 6 0x18fc2fe487183c61d1a435c5ff0b6a17442e981e301a2212e566897a8c7f078c59480d10d15060e26381830c7e0742322cc7d124607b231fc2d505960d860a389490e3108561498c691045060e31f81d1028e131c572818308ce117c17282e705c60b740a38ad71606095c128884b01b207fc10a82bb0be207e429b8218842b2d5c39b41ff801e2e120e0c2bb0be207e410a418383a218fc0a38ae51af2051c26885f90942135456b82b3155a0b941738a7d0c6a191432980c112ae035c0528bcb1606094442a836314ba0d8420281ff0a1216e40e0818290cb100c1a0885501b11bbe1288a288c7f21040e844c783a200b43b18147098e0c6c17185298ea60b3438a44c7805a1d8c0e8814711be131c3ad87570d7221943b38b7f0dde18fc16e82e305ce1d4c15d81f90022117c2f88537122a14a2008c2e7028e2dfc26884d50566261425083d914fa191406080d701a6004442a463f863e098c31f4865805a1c54016876303a2131c399814714a61d6418d82dd05c61d443a982bb118224242d3845f197a218a2d3c6bb11f6248c28c84d5079a218c2ab85a690c7218c332cbf314ed131e0e8802d163e1d8a22cc2d50cc9074600b802d0dea1c2422c86f3098e074417186f9059621920e8c6f31006074422f8a6883a3026c35686fd080e16d41f785ff0bfa1c1c4a781d10abe1bfc3858c1b03921bda263c0170dea131c401c2d50de1131e37986f518ba1f8a22cc017005a1bd422c886b002e1c2401686f50d5a1bf438086f1195a294c263880290d7005c01686f510d60b7417186f905960a6415d81870d5d21ae00b87090d5a1bf43808a53147e131e0e884c6904f0b544008294900713cc385480185aa222c656445985ba0b8c37c82cb18a217ac2f68b6b08b2330c1c947e385321bd2189c2290a1500b63f18313005a069c39c876f05ba272a3f1c017005a1bec49b87a6862700b400b87ab0fc61e9c37d80a70d8a1e7c4008289120213240d383129003005c37d80a712e91fbe24a848115110c4e069831301b11f8e01680170df61eac3f187a68fcf0d0447947e3814e1b143cf8977051616dc2dc827b04fa24044738945094a13244c180d3002a245a3e8cb1519c51f2658a87c88f9f309c3a647c993520a242328afc8c470b34311478f8cd60d0a3aecb4d053d04464ff8111126d040e24081028ddf119c1e884d48c7f2dfc18f863f094a2a5a332cbf30bda323c2f5464f97e61922294cb7710de2e8c294464d96321c3a016c017005a1c245ae87f68c8316d42e88ac0805b005c01683351a8e190438287d9028e210419081ad028e0a1c1478bb704f609f40518a7d0c2a01c403c8643157e035a320c641028e260c4ff89370fce0c840ec83128c8306b400b8701050e0a3c13d827d0152185c50c864c862716e413d827d062625141a086150c4e190c021805b157e2f72260c5d3093a17fa19ac33506621ee44a286fc805b009436a87e70d59005e00b802d0f090e2618d807504462aec0a640378ab21922016c4c1002e1dbc00b8351071200b401b864100550e2600b83890ea119061c4802d006e005c2198640885b10b453b46418ea21dec3368a790ed90e2601680170c82005c3ba87710d7a00b4219877b012212843b6864f07122c8c2684389802e00b421f877308661dec3b887750d7a02443b6864f02760e2405787168c9f0b3438b43898ee21dd435e80910eda193c3c085ed08be0e22327c3fd0bb61c5c332842d17e632ec2f8402d805a005c3bc402d8c9e005c01646df98620a42363c7670d8715241e98a308d67129469546a191161aca346c3c307821802216c2cd0859193e00b8779006e193c339cc4f0ea1193e00b864e8cdb0b2c626464f8ede1dd43b886bd1a8e193417281ad050e0a3c13d827d015218544ec86348c9b351c18c831b0496095c30f86350c9a119c2648b770bfd19364ba80a90fe6333201bc017006e1df2324c55707250e262508c12834b06243504037802e00dc0d286490f061c5c05783888c93005c01b81a50c8323ac38b463f97462ddc2fe46238bda2dac2f584810aae2c32287cbf30bda17ac240855714ed00de00b80370edd0746280833b067e07444be814904ae0c7a0e8c5d10bea2af201bc017006e005c38b850f05ba007416681d1015a0a6466382ba8b1f01b45c241d1802e1de439a87750ee21af43a881a703a1143e00b8a370e69131e2ff86010b6a17442e9856d0aca35cc0a086228797026c36843c982821f220d2c1a5002e1c5a0d2c0170efa005c3b78017034a0d464528782834b005c0d284330ef629e4471876c834b005c0d2877c83a325ac143828f02922bca0d2c1a5002e1cd20d2c1a5002e1dba0d2c017034a00740e88c550ea1074600b87790eea1dc435e82e505ce032c263835b08721dec25083ef0792350c1a88b06834b005c0d280ad11de00da0d2c0170ede005c0d2850f0ef210e41ad8505002e0f2c3bd41a5802e032c287835b087206942c781d10ff1188e0a4863d16ee297c26783970809163e3a8877b07921dfa287c0170ea2131e3bc8a550ee5130600b877c885b03ec6b2442980ee053203cc07500f110760d1850086a30d4452c866d0ce6052432484288797106c6a08d4311ce0efc1a885d10ba62d1c33684670d0d0e1e1a0850085db068c52941d18942361c4738c7f0b6a) (ReplayFast.packedGroup 6 0x22b438a82cd05ba1d4415d829f0316220a0e0c5b71571019603288ad0382096418c820585c61c6416a8b56838301942de814d001229ac45685db01960ff43898737091a0b8c08f813b155101964568065079605ce0a68a83159605342de88fb0d1a002426288ad0bb6237a032c4f7115a0b2c2de814d001229ac2c485f305ba0b9c1728c51057607044b186bf0eea1c5c3b8848d01f223d42f88c4b02e6330c14c8b4d01361adc27d897900ca05d410283410ee601a460d806b01761dea0e0c2cb05761cfc35a87130e6a123466285f10a6e330c12c8aab169a0e541dc82a70172019404d80a5053204540c8813b0382163c06b406581a6035427d89790286019227bc8ad059616f400484c514d613dc3468535052a222c04d89db0d12191452d4535859616242f9896489ef0b7416582bb0a6a063c27b4973859625be44589ba92cb1c4c24685f10a6e0964668495d8a92084a456c5890b7a22b20a6c5bd0299255e2388aac8cdb19b43a848638eae1ae43b08a4f13f1212e18d831900ea218a0a6c58902990dde0258376820b173c082406d804601b22b0c53d0ac119162e4884a8b632b5c6a5437780560dda0ffcc690c89052e2d8814a80db01b40ff40ab8b8e02aa027c135009d25466348bf88ac3175c2b0424583aa0912311c8e30c45040e1668102805b171c016494580522962134c2cf04d124a6168888a91d70ecc1a3414d829a207a214c04503d905364568009098a0b8c17282e7029a1db43ba86bd0e2e123416682591289053649482dd11d60b7417382e500120964262842914122b6c1908d15029910a63808259064210a4516492985c622b400484c512521be43c686c10e321cdc4728d950ea52526102888292530024456892905ce0b944a484c512a21c4c24682590e260b3439f8945928a0c824a8c25f15b60c8445e8994814302844a5c27d0511252617382e505ba22b400484c503a2332438a8321091a1d6c38a82cd128b10a447a859a9253008c01386b504be078248cc19112a9237e42585ff1586237a484c0a717720a22256c3f1095922b645688a51032207c16e878312c62a7c40a4119914a206445687830dd21fb44848919102a1c3c00484c506320c6c131824f1252201c0a6811d0232241a494c0c518421b2a48cc009098a1594300831906360474131824f029914a6220852892130b743c18963102a1f462b283c4895717242fe8009098a12ac18c822313a912ae4d6846508da17244cd85fd063212ac11187d091f7050c131831e8a53012c29448eb8d5a251c69f48e7941226ca425c5d10ba6212a46fc5fd0bfe15a4345484b8b6a212a3e3c7c70bfd237602180d691a72b7c5e548bd8046364a456c8ad163a1d32456c5c91256226e59a874a830704f40c1489791b61c5a449c8710e2d221616585eb0bda2dac2ab888188f20e4a43ac4790e4521c624688e090c704740a642b5827a0ad242cc33109f5200601088f28fc72b644ff8af7126d1f1e58d831b023a1f1a32ac0b9018a2f3440345f586b20dd22d3c1c503dd07c624485e881df110402581f101de03141ac452982be02b4079440986b207c21e2c25916d9099e1a683ef0b760f142868c6104f6191c32a81be81d7099c07543c587de03ac2dd89bd095634f21b0c44110b203b407980c31a090a0e0d18212839f03140e78277886e257211cc1790471099e2fa850882f30f140bc82968473201c472872683e31464440402d87de2a72009c4650bc5004616d80ad052d002600480110be60c541fe802d0ec607c440780170e120b54009818483e3002418a85f3002e1c241fe802d0ec6004400987bd0dba1f8439482c90f2a26b4236846506322b240ecc24b0fa1004e17180130f290616537831a8023002400887470be60c541fe802d18b21d8a008c011146d060e0a18634802317cc18a83fd005a00243b182e30f2a1df416e801100270b24394401185260a7c0c286ce801317cc18a83fd005a005c58c81d90ed21bd442082e30a5207642f9831507fa00b41b08733002e1bd40a3875b0d76060c0c882dd05c60b9417387530ea20aec38a88fb0012034c06c80330026066c13b897f08121d6442a84f900d62454034876704ce08e428c81f0801307642f9831507fa00b40c18b190ed20d8416e82e30ea6005c37a86b90eb60af438a8909028e237c3ab809f014a004423383ff0336185c00482831a7616ea008c73305ba0b8c3a9875105760b940a3875b0eae1ae400884d109aa1d9c2d3875914ba148443141d983b2210458c8183032217cc18a83fd005a005c38788030fc60c542f9801716321c3c1b086f310021bc20eccb19030617cc18a801703b10d860d1818283b30b8c16e819103b221c437c879b05260b541b048719b6221ac3a641d985c60b740ec8b1f0df107660c88db10e1e0764582878283b3051c06b81d90641193616e886a898f009465c41838be60c541fe80170306131c32682dd163221ae61387828c9b210432644c7802e060c3268b1f1b39085657385a883a30b2c10a82ba8307060c26381d10c830b54394463f98b21d1a0e8c18303a2131c36e87e118b21d1c31f825115d20b7417382e50f2a0aec0fc864115de084c1088537074e17c45c2845f0036102a320c09b0532061c367463f8dba1ef43f085db0e8e094418f8143027a21ac43880d10c82)) (q (ReplayFast.packedGroup 6 0x2a0c14143058d1a176c26286b90eae1c54141848d059a1edc04d8cbd0ab210b2088c0650f821b943b381110496187a11cc1cf0b7a002403282dd16ba0d820e7c5db0b7a002426280650596073c39687c10dca1fa424688df04720c6418d824b00ea04f41e582838b7a191434585fe84730b2c16e82bb19861d743c041c18b7a00241fe81c10bb6032c11c87130e6e12341718925023d08e657485db0e3212343f5896a8383070411c8b5d0e6508e651b85bd0012070443887210e3a1ac43f18714839f17ac2f68b6b10e20c120e0c5bd0012019444282cb0e961cb4128848d0632237c16e8537057607e414141b7809202320c5c6c90d0d03be27a839280a30144054c0a903560a3a028c7f30c2d0076028872501de1d0c0c587c70ebe1b543ec801d12ce13142de81b68317014449040ef803a28da037c4791385014600e806f146e1bdc03289670f021cd438b8051119a1dcc6bb867281d71c0c58740518d1a1af43b880510f0501be0c5806f003a259c07581c1146e35dc2de8319063601d4050868d098a06b4125828f050e026c05485b704f6240455d884b112a1b3428b80ee838328dc0e08715119a0d443ac41c18bb6239438981cf06ee0d6411c81c10e3d0dde472871306ee358a1a8c11906310c162ab887484ef0a4c133c19110bd03ae00e806500de062c2ed82670ece28dc3a580eb1026145c6bb86ae81d7259c032872d02be1d2c3e0868d098a16f40758441009622ec07980b9018a026c40283ef160e19144568ac081d7141403289670d5e0d5c07582771009099e03281d191ca1cb20c5c06f0b7a00744b384c50d5a1c040c586f5036f06b4685831b050e16dc55d418b80ca1c342de88850df217542fe831915d2157c12386f302322fa437f41798a3216aa08cc979041e294a037c5bd003a259c262806f0d1a0c6445286e90f3617541c485fc80df05e400e896700de28dc4528319048e1d3437582850b7a04640c58303060a01a402281b70a3225c20c5c74d0b7a04644a3826712c6201c4bd87d480df16f400e806f0ed21d6c35c8757095501be0bc806f095a16f408c818b114a1bac3978815015a13da0c5c8a50e9905e638787010dfa1ab42de801d095501462de84aa803b259c262831505ba0b8c1a8801d0f221de40e8875f19b21c9416682bb198a07e40d680510ff632f42aa87b680a330ec4ae401d86a2259c028889300390146032835105c60b744b3897702f201443cc87530e3223346bb878a80a3259c16e82e306a225dc0bc80650af20d840288267035a16f4262828f050e140405485b7066213f455c85370f6e1c4c358818b11e63532028c06505ba1cb43e086e50fd2057c24682cd057607e40d68287051e028413d809b0152185c08a8a7d00a2095c108457980ca0b744b3836112ce06b428084fd067614dc3db871e86c31d9c38a848d059a1edc6628cbd1ae105e60e8896502f2074403287991412251c2f983e50882232c22f848908f22584655809b0aae0d840318579098616a4276824717f9232e220806503a21e641f285bd1196139409d849912d62e0439b834b038105e60bc878a92ef01941a882e305ba259c37c870d0de20b343db8cc50ab20e4c2468cbc86a30d444b3c5bd0be60c5400b80090e090d464b3897702e60b741a886d50f721de43fe875f0b9217842a287fb04ce1d0c05bc1a716c20a3c05b828686a30d442de8119098a0b7445287ed0ed206b4133874d04a2062a4bbc96712ed25ee075881492ef24844b8c8a50faa35dc3b4496792420d4416e806f095a229440a89630e99259637c89470f25248645287fc92371e4c164872691f7134c24883dc91bf0b2c2f8434f869e25c20d2c1a5052522f60c489da915b15ac2fe4863903e1fea36bc6d7068d1f1e16a86a08d6f34746d842bf8a5e0afa1d8c3b10bdd1abe3e580650fa51a9605982d5053115562ac8b0c854f2d3415345438aaa150c33e468991d6106232ac6330cfe0f7a2c6cc690b19163e4a086ce8b1b002c00645698592259a2b1c24f0569102628c89231189062e17282e703160c82133c4410096251c4b1840881d70d342d980eb04cd14d64a086e68a53002c35744f79a4e07245aa804512a112b60d183b984a228dc59d81dc86ef02b4490406f8b7a00240b9806f114a1d3439781cf015a057c29488070faa0d3432a80e9006628520e0c4410a320dda0c5c8bd03c501be03785d50b92329c397406f8b7a0024262806f157200a43e382e3166a1e6a037c5bd1572075400484c500521f1c0c5806f18aa1cba037c2930322140419f89ad162a1194037418b8592062c39740298052009c286406f8b7a2c6c16e82e7128e0a4c0c8850106621a1c69f863504ba0c8403781e283170b240ce4173914a1c3a0a6c6590d4901960a681c100ca029c0b940658382062c032814d0eae1d6c35c87530baa16f400484c5155e17fc47d8173077204f40c1863d17961a6456e83ef09590ee60a68065031607042de80090ea617542fe856311f617fc5578a5b0eca0c7c2c689790eb2126448d88628383062c03282e705ca0b8c0e0875283170194456814d0b7a00240c581730d1a029c04f80a50e2a123416686b90eae23ec12c88f5063e04f41e285690c3e185c0cd84fc83170b9c172818b038305342de80a71506032c1fe833513fe0704484418b80ca) (ReplayFast.packedGroup 6 0x182c30485ed16d60e021c4c8070ec21e4c16585ed16d617ac4f6864887070b7400180190eda000c16e83fd0f061d44165860b0c1217b45b584bb0aee04bc24b4381897615dc01a849686fb203c1bbc2cb00eb182c3048b6b097633b200cc8ed100e1d8440288850f25000e000807500061dac00080a70f8a1fc4376801886c304cc22d84be869f11a44f040c9847224b203ac0c9069e2eb436e87bd0fc201d21a7c00301921d8c16e860b09322f42182c2890b6e24dc30184f90bc10ad61e0834e855f106c69f427f824a00c211cc11b15f1032616e82390c1612e447680c9054104860908125160d098e05c88be8473000c3a887750ee21af403ac0a7003326a423689370c0600843e440079056122c41f400380320b7400080030f3a0b7c17087850002032c3ce85cf0bc6117c1fe8075064204ec12280070e9d01d63e287f10dda001c182874e800f2504353400380320b7413f807505be0b8400185cf07fa032c2f1845f08d2001c190813b048a163c3a340078dba1ef43f0858f060a1d1a001c00302760ad42e780cb12560ff42f1845f048a14d43a5400386420ad42e78003000e34fc49587e906c1001e2e08cf9100a258c4a9874480070ad42e784b50c1e157c2f08ae500060ef411c87e88007106c1b08263055e254c2c886330666000c00383310c4a131c1b288dc86c31f0429a874b060b097407b42b58b9e28241fe80cb050623b43058609142612642bd857719f234fc2f185e108be11b429b834f056a0c8409d8245144a1114182872706a32c145834305827600241f58a0906a20864199830486a3017c1c9874500aa06da1a7c3bf17021f7215ac3eb048e16b4004806b07fa0ad40b1871d01ed0ad61228a25088a076428c873a80eb00643c682b50f2a051c581822100ea04945e7407588d2000403a42b584fe0b7400c834f056a08b41108a0906a22e943cc435187fa032c14188ed0c161824509805f07d61e4c24c857b0aee08643cb885d19560c8438c834d00aa04ec3c58245036e1cda1a7c01905ba04840928b0711da1e4a15ac0190f1a1b0413f82dd00022824496806b05060ad43cc433f8c16126425c8b0700d202e465942b58f121e3436082ae8507182c30484b919b509fe15a827f05050ad615a89eb1a7e0a0c2e782df05c200242f187710eea11b4182cb1503b22ad443742b585ba23b2157c0090a76004c4378a2315690a0e00c876c8193032c064427f8b9e286c3be41b7924606da10bc48b00aa28f200cc2dd003200043f882170e4108e612c854d0b2d08662e08b8083170af4305809f88b621da00cc09f062e050c09e82a905ba00040c5841b0b8234fc0048b1500e224b4112821905921c7400c421980e22c540048143000208143e280198cfa18c42a88018831f28246b4800c8317027c0a382dd0002062c16e8001057608640c786a68433027c0a382dd057a032c10c877b184635a4355421985ba0aec0fe818f0d9d07f615d84b503fa183a10bc2c9040b182415d81fd831e268200cc2170426006402941f98a662d320e7c22d0b290706476877a82f72684304409f813e04461108320813f0c8400082570a4a2c5400482a905ba11b40888121024a2c1c069846d08d2002404d80a5162a062c04f88a30bba05ea04fc7bd013e1f120bdc6130c56014c0bd418b85520b2448d873111da1ca20bdc2bb03f22b8c10c411185de24b40c5865e80eb0bbc03a866281ef002458a807110dd027e47687ba80eb00242f185e7137e2ab42e583a10c3901c6236801b867e26fa009c46d0a9500262e68012800322942de8071063604f418c80750002044400d8009098a1ba43cd87c30baa17f42ff8223039e0ad40c1809f014a185c325827f01ee0aba038c11100020b8c3cd89ad08da11943c486c105ca0b9c2de801b00e207040a1882080e3000417181110f3626b423684650b921e2436085bd0036027c052840307fe2c5433e85bb0c4205ec280400180020c6418d813d03fa08141258070840b07f42de8001063604f418c80750222006c2e489ad121e17f4232846d0446148c42680a70d721d5c0ec41fd80020c6408888a503fa09443a641fd822216f4000831b114a1cbc16486e9027a0c6403a8009098a092c0e7809b0dbd01c62de811100361ba43b487c3014e24dc4ff860304f6008406a8bb3056a0c84038898281ab200449b400185ba16f4088801b00022294435401b957217243f64001914a07f418b814305ca0b9c15485bd0222002426280650dd21f0c3a682b5030619bc00080d111a5000602e86a30cb618b42de86450d1617ec0008381159e15bc1f983ef098e068449e834f0c290006102805300da000400d80d51112131a102c1a3042207740be820283fb0b94173811106422b944b582570e9a1cfc39d89ad15e2243a0e0c9ad08da16f419080d900e22b2c17282e7001213143228013162a2132088c5bd001213142ed81110382081417185d5142e2b243468319063617f435c875700ea088c14181fd077508165ae87528383070454186b1013623ba0e0c5bd02220704102831900120c6c03a813d098a092c34685db030619a40e7823906fa0e0c4ab423981362f2c0fe88ef0e3107f613f81fd1205073e3468acb050504462ed85bd001213141fe80cb039e08e43468319063601d409d813d0222092c18280a7066a))))) (q (q (q (ReplayFast.packedGroup 6 0xc59581f082632cac16482170f2a246c25a82390c1503263c18717000604c420d80c882630b2410081fd02621dea100c2170ef907f6001822883e3207c3cc413191da12d418a8be10aee15f435f8311105604c40f88c6b14d9004e0098003146e03da080c841101d03de636874c8027004c001821701ee106c2e08d3f06360c6409e81010f7a1f8403c41018006170418d8143027a0c6420d8d3f03fa040410041fd8e3a1c8403c410198d2000c18c8247063604ec080830f060e08e44e481fd096618141f583930a5a16a2080c0cb083631a419f805f176103de10b81010c7e1b743f087bd00060c6c18c8ad9027a03da10bc003108104060018101040b1c74358872103830c6c18c813d00f103de12680f68203000c0658101038223b463484b50c0e0c34298891f0b0507f61c58216839f222c37341c1839e2014575874482030ff40658101061a07f410286db038108164d58204847331a4102c30d038307044e441fd860e0c3425a86db0f2620ac2e781cf0e8a339c12241cf80161aaa080c60b1426282425c82050c120a0c2bb8163042e0e4a03fc07f0201004e0098782838320ac08bc83f08f607f2009c0130836000c064c5c11a7e0c6c18c813d0ee21dd403c40138f06000c420877d0192173c1548003062a07043bd87710d7a1dd435f8717096a181c12183111056045c09a83190bc6004c22f8781143a2fc46b540c98eda032418480030d7e0c2c0e788410ef9073e3bd87170d7e12d430381cf0453207c3c04201801209640388b1504962bfa0fec6070aee0e4c0f8c48b1611073e415883f08f6001c67640c980061dec42081fd0ef9004e0098009144501e6038800903b1006616a8c9c8007006400080c90ed61fc43768003028e01e2001c019000203243b58001003220440538003027f207439888710243210c3ce40c980020064090881105ba000c40e8147019225ac3a7896f05aa1cc2090c0190002000c06ac81d11b61cc2064c00100321e1203ac5590e45006600c80a70b66000c16e83fd019604841f782af027e051c03a828912ea0cd43018acf01aa1a3c238844906a101d609f8317028e050c00c80a7024216cc1f7827f055e0324000828904f21dd438b877d0eda24b43db80750a6e073a09fc121027e00620dbc559072501d63be80c905ba18245098074827f16cc1578079077e0f0410c4137813e2442090c0c90032029c16e80cb024223b439382890ef609e43c98609059a0aec15e853318460a9a090c2dd019200040908317028e050c09e8019014e16cc53786dd0fc20a244ba827908be1e5449682cd045a08a4285880b115e203447a81ce824304dc3ee86d9024104de09b801915ca2b5c03c413785ba23b43f086dd0243006403cc0a7000201e2064c13f0192006405380030b660fbc13f87c30dd20004144897504f21e6c3018acf01aa198434782ef04420c840a384710892047e1318b0680f30a241908279044208e460089828033000400c8137023e06dc3b181470642088409087570d721d6c16e860b0c1212642af807909a224b431a845f0b62175c2f48537040106de00c8137023e0b7438a8609142612342af85e90a5629dc2ac83c50ecd04be2ac84950bd1047e08f812e832f18242f68a0b16d617ac2958392825f0b74304812f0e2d060e299823d0b0505be5b58cbb0bd501d63c0857700ea29b2097c2d511b217ac295812e826f006409f811f85ba257c072c867160d034640c86eb08360ff4141806100be058c1f5860b0c12284c24c85770af62c3c2458055144a11140db8b070172039200cc2dd00321dec065813680eb15640f840198002032400c82e105be0b7447680750eb61ae43ab8763028e03444a982eb0c7a1a6408f846114be12bc5c5853910ca13ea08fc98509a20acc25784c706ee2a4a068c2dd11da1d8c0a387510d721d6c35d82e105be1d9c66f860b0c1201ac24c84bb0aee18f453b8685072a0c84269811907b901d616e88ed05be0aa400183fd019601d40b7894d0276051c18b8a6f0f7a1b743f082d5030625bc3a3811f08be0acc0d08615032e2b7c54a80d107e2101a1bbc0d7014a21520b7c8ed182e1df203ac2dd11da05bc0a38a6f05aa01d20b7c2dd06ee30d447682a900060ff418a80cb06fa05bc08f845f0c161264268896b0e8d0df616a837d12d61d2a1becbf30bda18245058cec80eb23b403a880c86ef23b43be81470c16312424c84d08327064c0dd8a4482231cbc245880e819303240a380030f060b74613896b0e990326001880705ba23b44074019803203243b082dd11da305c3b140c980320b74064879311da305c3ca40c98032000c16e80cb06ee03244038c5118460a82064c0c905ba04440018c17101d0dde3bd813f05ba044209fc0030f05032600182dd11da201c1658b6b0bd617b415d852f1101006616e800300320e0c06488190ece20143cc811185960aec305860916d612ec29983928193000c16e838901921e6c3a9860b0c1212ec2bb8cab16d60b5438c40c980060b74064809b02221da438a82cd198a0eec304411186ee1cbc16482bb0532061c36540c985ba000450481110eb61ae43b1814719be01ac19082210191044600182dd07fa0df41c082dd0002000c3e787ed0dd2051c577813f022224b21c1c78105ba000c1c18388877715dc33243818596) (q (ReplayFast.packedGroup 6 0x144406744298af6033a206c5051079101e27880ce86b314141ac44038a0a14721ffc5050a350d5e28283568797155c2f443c18d1204521dec4fd004213ea1ddcc690d7d063616382af065209ac44c414d829a15ca067c18d0eca033c2db884e819f033c40a8551019e178440a40cf819e202c1dd879710e21caa1ddc18d158a1d921d9c54909f50e96206840f01e50e8e23488a0819f033c409818d181a1d920fdcba303f616521ccc2f112810e0617882ba819f06343b283810e92069c06788390f2d0e261948389065d0e5607c88c0871309c444c42f5834e2112067c0cf0f5a0bd416388150aa206343b2838115021d2217ac389019e1eb4371891d05ea0ca409482a10efd0e2606787ad18661dfa1c1c2d317c90e0606787ad0e5606343b286e316ca0e02174c3e900c214642d5858701a1033e0c68765062a13142d980cf0be6005c38582e91081033e40b877f0e560e0c1c480cf10290e260c68c0b0ec90e0e0c6876507031e5c41c818d035a1d920c6c18d0efd0df603e896a85e7049420f42bf8da236c417a8933057e0bca1bbc823125d0c1615d897317350bbe197832905f627320c6c2ef13b60c141bb881705fa063414f4377860a0b444528814869323541b943458002007219fc5370a050c163d68305067e239439543058f5a0c1419fc70b00021fe40ec872a860b20543958305166a1d22182c0ad19120a5a177c8bd05250bae0e284291a0d01f62a6853b0bc2179c2cd85cd099a01f2174c2e30f2e0b9404e80010b661f943df86e105d2204c39582ef0c4620542e4890f135a2c542a7867b089217ec2b782eb0d3d0bbe37087bf0fca1cac174881305c61e5c16e809d00021fe4177881511820b3424980fb0c9e17c2177c5c9190621fc5da42e99442027417482eb90fe2eda174ca7d0636158c18c40a585d21d540528c5505de0bac3d387b10f0e173c2f240a585de1ec417587a708d21b143d1879f0df617942da85cb0b9a30541598405014a20ca177c5510f610bae174875503b21dba04ec09d12950ba660587b080e32c5403880090cf10b6e1d98348856b16cc59642af865e0c9c0b38898855b012414340ef88220d1407742a78aa6086c1d184fe851b15ec63942898e36155c3f742838b9614fc2ef427f8cd61a0a131c2bb03061822122c4a1084508f637982d110921bd211cc493192908be3ef86f084532c542f3846b0cf1089e14f899f1391085e10389a0841315145e3420585d20ab411385fc84030e2c1c8855c83fb095455041fb8bf618041108b7683e310fc20a41e98f622cac3c341d998d200340598189052d07060d18a4683531cdc595874c830b05a468880168237046c66b417b971e1062089c3c3051a15c2063c783018e03fe6058750818f001c595876d0e2e312c3ef407984960c62003c0010ffa03fc00087fd018e01e40658c690016044c3fb80070ff6153440f85e105ba173c1508609188e1e42089c0010f721b543ec80cb10822c0c16e822104ae0a8461181130f22173c56483a4822705ec48840c780021ff406380ff98161d7a063c07900021ff46348c65018e017c08983070c16182414f84bb03f203fa003cc6500021ff418a80cb000e002c0c281138f22173c08985e0830b22fc6118a0304122442003cc65096a031c5938cfb000e0b6c350400782c6001c0c2883e832f0c1c3bc418588f62c3209fc18d14e104be0e489fc822715443fe40d58cf217345e1407d873219ea03cc0010ef1000e089807d021d0006000800301aa1dac10b8811014e01e409f40d58002000c097874f01aa2c7c408412f8002000c03c8117903a006439840d58002000c06a80798002000c3e287f10dda01e207fc91105760b2407f410186f61a5c1b940d187d2250a067c2cd060e065a001cb5d0005012613c876c802707ec11740038092000c10b87628007012438a80130006033c40f8766819f12342f486bb025e155c53b84b30c0e15f42cf882b09d5012602480cf00060612067c01305aa23642f58b6b090214b41c9406f82560c42024c01311b6000c0808049103e1cb2024c01311b60ff4024809b01a21c7c1f281170e4e17040d4871300de15dc2ab8b270b5217a424c824708be033c51a406f80de29d20d4c11707ca146414b819111aa28bc67285ad06b207a41ba40d191b603441f7829703220cec4ad88b70809034639384b5164e25e429b806f0bd1012646d87210e3a034438f8049110a1c4c38c8aef0352045c39383ef12c22b3c22f85e90a6e155c2ac81a304a22a2c3914117896a2844593806f891221d2024c3e50a3231a4493806f0e4e2584444845f066e17a42ac872314260c3c4e4892313ce01242fa406f8a320f9447f80c7142209bc0374101912e004a068c33b12f222dc20540138006004c08b872f02021da43c187c30fda1ba400180d110320c64127831b027a2422068c0cb01a227fa098c04906e903462c482790f360c1c06888ed100d045e0098117014e0c1208bc75b0d721d5c03c40c9860e0a7a03cc0030381004e0018a370026032403c874d0196000c3978c43022e207c40c41178dd6319440380c702021bac41584b5022d01e600182050592000c098841b0b8234fc18d8319027a01e42e785e308da106c15a8143027a002469f8b15049607644268333019a26f203cc7890f1a01e2098c2c90262) (ReplayFast.packedGroup 6 0xf941bc46c9896a109226ec3eb09ba160a35fc59f0c0d170e28c85c28d7712d430540fb85aa1c92001c0fb0005197619689b107d116c602f85b081df03bc006439d868619ac325421b8cba010a03ec07d064101b61288ac706320b840f1821b0b360e7403646af89660e4a1dfc6170c3d03561df80d4820b0efc082407d877e01f2114c3bf045101c61df80708d470efc53d468d877e20c232ac3bf0ca91a2e1df8baa8d130efc425406d877e01b2343c3bf16ed0f261df83c881230efc048467d877e32a233dc3bf16f119e61df8bb28ceb0efc5c24673877e2c9205dc3bf017519be1df88508ccb0efc53e4663877e21ba330c3bf0cf5184e1df86128c3b0efc30e465f877e1a1a327c3bf0cf918f61df863c8c730efc31c4635877e18d202ec3bf00b918ce1df86328c970efc33c461f877e187a322c3bf125919061df88548c7f0f8c271463182da14ea316c063145505560aa82808c570f9c1b9462180021bda307c4b5086e1092302c1b91625180e0ac80688bfb0fac29745f586a62faa2efc4e9011213922eec4b5164d17162448542877f14742df83be8b870f942d645af887621e22c9c4b5084d164621d84148a8711e41c9452b887617b227ac44102d6138a0fdc59303f50dbe2e1836e840b175410244ef804e22a2026c2f7009913b62e38a9c848b171412243bb82562eba0b3c167077506160308184898b10ec66c4443898a110a0b8c4c502e1125e2628496897f131425f401189da0042273c4e7002113ae275801089d313a400844e589ca0042271c4ef002105a60b4801082db05b4008415382a600420abc157002105660ac8010896312c4008447b88f6004223cc479002111de23b801082d705ac008442f885e004221bc437002110d621a80108883110400844e189c2004226fc4df00211376271801087d70fac00844db89ba00421f3c3e700210f961f2801089b3136c00844d789b2004225bc4b7002112e625c8010896712cc00844b5896a00421f1c3e30021120e24180108913122400843e187c20042243c4870021057e0af801082c7058c008448d891a0042242c4d7002110f621e801088771214008416582ca00421edc43b00210f0e01e8368877f0efc1e18508873330ec3fd437d9816207211dc4f50019043e2fc84d081c315d40e380e1111d000e001823b021d098e18382628317011468340178a3220ea008c5911a4a062c2c885db002e1eac00887090aa222942f088110b9e031c0648794831716440c588a51021062e0088709002e1eac2c885db0aa213f40d186cf0e8e0714063404d985e14ac0c54017802e15442c84017809a005c408404d801a150c3b183db03660e6402681c50ef901361be826d03da2fbc28c804d143e1df21edca350e8d0e660d9829684ff0e5c1a1827f07b50df63678591101a15344fd880d07321d1c00887090a861d8c39487bd0fc216441be87ab059e0a4a1bec25500020df21ccc729101a16442a187630a9a004438485db121e178440885cf0f2a1f7c00387ab07321df2008c0110ef90d8621f802a802f22942c840118bba004440885bd002d00462ee87ab00220a7c16e8361146e1d1a1b0c5430ec6004414f85350b5e16440228c4103fe33d2008cc2906c2150c3b185910bb617743d5874707720644008829286c322fc18383608b5f17742c885af0b9e005c3ca8307117e03241b0c9470186177c48883610c15178e02281f68bbf2d340fc83911a0517762a1876319de1ca22ebc12f0a26012c1aa454398161642295c5430a5516c60618c1e827f04fc00642f98346290a05ac281016a055617c815507d116462d887ab101e16443b186cf05a221ca2d8c5b10e8e12b43be45c98162172414b4433886636ba2e4c189001916de2148606885b11c421645b1901e16443b186cf0c82222a2d5c4310821165e51785e88b23203c5a485908b1f10a4238858e8b231ca42f582cd158a1e522c7c6090c0e16946848139061608d429a83108b0f0b1c1788127857624d41778c330462049a17cc281064e0be42ba42af858e0aba2c1c53b065915fe29b87da80a70104029862d0c4d15ee0618068805f1e04017879882530ca41198129010e01a21ddc26b138d0bbe1dd82ee831b0eec0c6438987760e221bbc3bb06ed06161dd81848af30eec54842278776089a157c3bb055d10261dd84088a3b0eec28e457587763442289c3bb0a2515ce1dd8b6489ef0eec27b456f877627322b1c3bb17d9049e1dd81268aab0eec5ec454f87762f222a5c3bb1119150e1dd89d28a7f0eec491428187760a0229dc3bb139d14d61dd89c886170eec185452f8776231a295c3bb1369113e1dd867487d30eec48e423b877608ea16fc3bb113101a61dd8068820b173c2f088a1020a113c2a1407985be01e2012c025122d015e3b7871700ae1e02098c51907d204c2006c3bb001914162be82ff0c190c1616986ca85d31414174428d8a0a0c120c1c5050305033e14680ce84c71414131412f825e033a28fc9af019d08de11b80ce8a3b247c067451b8a0a363a28bcc21019d14564b180ce8a27209406745118afe033a27bc9d7019d13ce45780ce89e322c406744cd97be033a263c9f5019d12ae45380ce86a70d4c06744958aea033a245c4f3019d07260e480ce88e31454067446d8a0a147a232c513019d074e28281d2885b))) (q (q (ReplayFast.packedGroup 6 0x1a6c0e281fe82cf005c3d080cb008a07ac68381888043005c3d080cb00421d640b380450d36341c0d981898fae2e4400e41678d36052e0e281b303e50086010804504de231434d4021804214fc03481c703de064441c8c970f15008600b87a101861b340d68b5b158a34c414384fd0f16008413d8093074222fc5a087470fad005e0068189002d04861f583fe820f0bec15240e190ae138a02cc50d0a5e301200bc0590eba0714355851d020e005c070877f03ce03a404d80f10eba07140dc82ef075e10dc0a5889f060a04820a5c5bf13e21fea090c5bf13e21cb2083c75d038a3464353401781c21dfc0f380e901363464136832d05e2005c00c81210ed5005e28e8d1901c20bbc3ae81c50efe079c07880e904da005c19682f105ba026c0a58765020e1f2c44f83050e3d052e070875d038a1dfc0f380f100b210dc355410786ae026c3b28443029625fc0038791056a1d7a02cc7750eba0714373810703ce03841778d190efe03c417482a1064614ec20d84dd138e0edc02c41078eea0384177875d0efe079c07480f105d20a84191853b038a041c0b384dd0dcd0ede1db83e283cf1d74070804503ce160a3b1c04b088203c2174c51d0efe1d740e280e105de34643ba8763009603c421f82e9065a09b440d87fb16320c1439642e985ba14ec178832305d2206c53287988ec71d8c3ae477f8eba071c3bf475d81c20bbc3ae856f06460a923b1c1c50ec51dfe061829b126201a23b1c41b1a321d8c28e477d8aaa1cc23bacd190a3a1df43ae81b9038a1dd23bec0e105de09ac19188e68eeb30b435340e184ca03823b2c357181e1d8e355869b03061a9a3aec1ed01c201142c1475b887617c2038cc0b103201c43fd81ad158a1e643968a2f04711b2621786c88e7f05a40ab806880e31f04372873f1032014602880708e7f1f04372873f0e5a02a4050875b059a1e6433ec83905c2066430b87210cf91d6e5a485ea8e930c1c662474787fa0d1239fc73f0e5a0b3456287988e7f17b4246872c8e57181c30585350616090c0374729896a1ca429a86ba8e5305a41f38010867f0cfc2f4472184ae092c30f470b891a17b2222c4eb09d20f94222470987b61c0e1f284e287c70e2c1f184eb0272130a380c0b100391bb638986eb92521aa2371c441140d168e1f285a28ad31c1437c85690de10296052871a845f08bc38242c38dc60b0c4c646e396621e1a132c2650ae91b8623984d087071cdc37c87870f321c6413683828dbb012c21f80f28db724a400646b791160032350c16b065917960d986a880ff0bbc03f81590ade0c9a2f1c26d00fe0c9a134c75104d21c5a0e6c1c91931045e2f1876b0bca17a408b81cc8bcb178c3b58557039a17b41668ac50f39178e46c82d517ce07322c5c3e502be110427141cd8902327a08bcac5022e07343ce41178aae369a00ccc53022e006438880010ffe0a5c0598730822f1ecc08b873086ef0b0c1bb83808a9f14ec4c4854e898f10bc20a4117859e3272036c34d067600b44de8ba70a1225e44828365024608ac485858b0225006608b87d70096131c00c8731015a01b22a5c51907ca0dea263c1170fae110400cc731098e1ffc056854b003220742f285cf09fa1e740c888528ac7072463e85128a97154400c881c8a23154c2a08510822f045c26384ff0ffd14be11581128a23066c34644ff8aa225e2263cc53172112de32f88c88043008400f828e80a30284028449788761e9215cc43b0bd10aa63c88007158a1d7a0b1c16300d109d624088d8841b1b741f4406d82be03ca003c2750bb608343d388a50ffe01b43828007057101b613b827500da22943ff8551166a1d0c23885e109fa173c0c884f3099a1e44184853f0bc601a2106c275055209d413b806d041a09b415c420d8852176c59a874308e2131c106855d0a221de2026c2c30099103623c848916190eee0ac84b700210e6611a8b3c87232d2c0f142b9966a1d0a154c8a50ffd09de3bc80fb81f6154445285e10ffe173c3c8830718e603240fc82bb05921c9207dc7fd01f601b414985eb0aae103213ac7fd01f609da131c4890bd107ee01e86ee830712841b74137835e0cf4280406d8ef201b43c8813703060bc461983290776021c2b7827504660a7a0c1c06d0f221fec2a486d50f721e9c1cc81830e86166c2ca855f18e61ffc2de801d00e622945b38915028e0f442fc82e703f60ae42684183826e01b43c881830ffe229435b87fc83070c1c1318514826f01b43c882cb05920b0c3fe87a7166a1d0c09b82dd10c504de3fd851517261ffc639860b030604da036c7fb00da281407d87fc84ff16fc035854909fa13ec2cd8191035e09fc1ae835b0a1a0ffc0dc8c1c80db01b4154407f8a7605b4177406d8ff601b4039c549034609540f184ff0b3601cc00a836304fd01b63fd849700fe01b43d342a98d421d0a036c5490e4a0aa43a181a300d90aa60568d1d052101fe3fd807f05521b6c535874285531754495407f892e1fec15487ff072205740568563065201fc29744978ff61c943828c170f4e15243bc854b146a1d0a1c8ca050ffa21e44178b6b0ab60e4424b42e185c22d4a187c30f0dbb12e4305463982b205b403442b98892174c1bf801d05721a4458f8474857309442de86d5034617fc15c81e305ce18e401c801c8db71ff416886a08d9f) (ReplayFast.packedGroup 6 0x4aa087c5bf174e0d34284822b133a08e419c833b066200a4361810f168605da087c65f0c3a193c34e8691079215c4239810f18fd05de2df8ba7069a1424115899d04720cf419c833b066200a416b825700ba05dc27e85410c3a193c5dd869107921b8202ec5bf069a14241158029025613bc32b83f700ba048e210812315390b5e2df8ba7069a1424115899d04720cf419c833b066200a436182a50a8213f40cd84ef07ee149c04b8420854b197c30e864f0d3a1a441e4857108e60c74643868a847316fc014850109f606440d181ad035e066c10785510a82154c11c825b028e0a9432f861507f20b5c14d834d13390b5e230840485370b5c14d86f70e2e0b6c3fe87c70ebd0b6e3c18d0d0ef50b5e3a687450de61c4c68687428537052c14d42a5829205042df80290c6a0a8e132831885371c1437a86f101660a5a13fc5690de90996116831284b713ec11fc501041e0c8211cc5510a6e1f0c45a83310a0206b43ab81910aa21f0c556871d0d4a1ee211bc0290a1a14241158a4b0ae2044c34e849f0cbd08d6266842908e2163c2b785a482c7054c0b1422784b6244a111cc0d0ea1081651a87328403080410287a70e86001c3af82230ff6188c424879084470954424879111c21f6c51c848c840b1e9c2aa8778840321a416982d50eaa0b340f3cac50f0d07965d081ca831b09940c6410b887a042a0edc45b026612fa00fc343003e005406c418b81621b72044c32903160c9a023c3ef08820184023808906d603ca094c129064d062e0ac83e8830b141431c84ea82af055c2b84171885e10420abc22d04460c62095c5090a1a08ac0df4121813a13bc13d8bda80ef2e9c03b896c82130f6c20a40878882021a080c1010c060cb2080c16d065903c649c820080b3146402c40e1896611e427540db966a2072044c0691a0a05a431580f1069631d2043c29b047e01a4682818a810b06140b8404f81860a8404280cb0e0204ac04280c30196013c076843f0039021606182a1138a2c043a7403387ca139a010c021010e05a4022805f019600cc00e876b02961d7c1f7841b010a1d9c2eb853f07d60d642e3808d05b604c43ac834d0112036c4cc80e881b7037c61c408982d2011404680f301c2042427140858296106c01080330ebe021c04283b2810f032c01981e6810b011419b833b0eb211041f38100806700840a5841b010a02bc019808701b602240e5815702420d6421e80e104de0ffc1b983a509c504861f3812082af072c0448033110607141fe802103ea091c137827f0ecd022601080331106021c0618d070ed601a445287690876071421e88e7046a07b40c88bf6810f00cc010843d03ca21b40784033810a220c0ba87570296106c0ea80330096011406e87591a0e145c2c2876b069a0dbc253850d0a120d9c2b6856b067206fc32c864e810b008421e8085008a021c03480c302ae03b2043c0850042021c025843d02be121c076841311d60d1c0868c97071624fa043c08518ca1dac0108087114a1da2043c04b087a005c21d8413192e0d1c16b83b0810b008421e80f302d2341c3b588a50b221da202cc04b08821b3a010c14b1872030c05c80590ed602140348045010e00840e4851303ea08dc1a58244810f052c02c876b0942170461c80b9083e16d459b85ff05ba021a042c14b00b21dac25085c11872030c05c8085083e29e42da8753166e0c0c043c515030615940ed8758810b052c042804b0eb2220c0c1848a810b071c0f981f5032214fc4aa876680b3341c02c814b1872030c20d80450042175c27889190ecd0086022814b0042106c1ac80850eb22e9c0dc81f504de1b1a042c045087e0de444181c5010901660a5802108361a5c02c8d07010e1b740578714810f10fc025808701120dcc19b8501110606441754059829617042f98c39018602e435c841b0eb207ac3b385d70a7e2e9c1a681b9180a108c2518d0700d6011402c81ed0a4627ea0f5c6c30eb1008661c8c630536220c0658c390ebe052c00e876b0b8202e44a082dd03d61d9c113848b179a00820f5c5c10a9209645548a49120d079e00e876b0a6a318a0b3c75f068a1daa0a5c90d029504e60b3814b018a10dc49d81c70392079443680690ec604e41ab842683cb01140c5c16901e1059e4a3814b82ce00340e2818b01921e4c0a581ff0322315c0f2414b82960cdc1d988048297052c4028c2b0d56059c0c480c90322315c0f28792829730ac0b38589029614741ff804b0d2e341c1518c0d0ec2315c0f6808b06e6037c14b414b8d56059c6838045118a052c1378761181a20120f2c8390ec1059e39380170f522024065801d02ce1d843dd86d901221e4c0d68c0b09fa201c29b8238812309e417185d50b7a02442ff82050d11059e393880911ca22944034093886e164a03bc22b09dd019603287d7031600843e9891900ee071434d407780420ffc0f9406580421f4c00b87a100ca1f2c1d787cd0aca1ed4366881f04b20b941738599064216541cd80770a7a1a1c65740218d9a005c3d080cb02ce1d64010869b0312024c3eb418985d609bc6834093835a00745ad850107fa007c0d68b5b109e34c427e80931b5900860b387590042079434d8191002e1e8436680cb02ea06243eb801d16b613f428083fd003e0e845a0827d050d062614f8619050d059e43d802102ce)) (q (ReplayFast.packedGroup 6 0x1c3a04fc037025e1bec04f82b90e0a0cec10b409f825e1bec01b85570ab20e4c25984790c0e157c2cf84eb0276019c04f42178bd211e4244805d07261774383412f806e216c603889d0abe04bc1c984bb042b019c383412f8ab2324c37840e7872612240734037819e1be401b8b2b0e1d00de214835b113a1bec01b8355025e1bcc5398214806f10a46878037042b13cc16e8235146e1bca109c5bf147d083e35686fd003a05cc452870f041e1be417180910dea084c37884930166299418d87070276264c1e042138dfa1ab410786f901221bd445288030e1d083e452870f003a238c378417382e628fc10787d10e19083e00e82b90a6e155c2ac84fb07260cdc4e080f10dea02cc378420388be08520e9ca0d052504661f28118830300843a8417d8aca0f4c1ec83d1025605f461686010bf606f42da85d10d0e142432f8031169d05f62b283d307b21284252866e82af11ec088405387ca13d2007c2110426003c1d38052827323140e94111827212240884139961e123439141238b7e142a018c4a30061044e22083db0225046639f8010818310ec20884b5084a0db427240258182009432381bb0ce21a52016c5c7069a2ce40164101985e0402089c75f00021bd2087c5571ae103ee38a82d30a1d02f605e8a050e5d034e57080c7958a1c5205ecac50dd61c5204ccbe30ef9017609b8501069a24145d3834d0b7e1424115819b000a0ecc1a685bf0052142427d83651216154c33981230ca900fe128803f035e066c10784fb174e0cc402e403f8a02031c19e83390662092c12c8251069a16fc014850909fa0da42a080d3007e02f44fc815702261a742548098817b0d34276842307ea02f433140d38a820ce419886270c52026459f83f509d9031e002825906720f7c33f863b0d020cc4125834d0b7e00a428484fd0caa150404c85710952174c17385fe80ef027c09b896b174e0c8412b80770336083c42c805c80ef16fc1908257048e0c6c087807702fa027c4b580c701a62e9c09b834d0a12001427e88450a0214dc198805d02ea046404f896b01f61b9a08cc2dd0abe0d6c2d2846d05721e0c30480190bf20dba087c09f026e25ac5d381ad050e1404190827b0662095c02e407782fa027c2df896b018e034c09b8ba7000a1d5c190825700ba066c27e88450a6e0ae42df87c30ed206b4143827d04f601da07dc137174e09642a484fd10b2166c0cd83d700b9034e1a685bf0a12157c09b80d30ffe0aa4639877881a71ee45d3801d024209dc3af40c780520ff41a2806c813f027c08c8320813f00142df835b005225ac09b83210636096412b810f013e20143fa8745018e202445282e3100e1e4c4718726818f0b7400285bf0c161824259855f0aee0e4c28581b9018e156415c40c7853e031a04fc2dd000a1aec16e825704b2091c002835b0272034c00c87ff0ed6302c562809e81a70b7409b800506b6199445282e3013e1de43dc80fb03021d7a04fc357085e027c3cd843b0856034c263409f86ae027c03888190f021d9c0bfc2cb0519034e04d8980813f10bc24b8425085612c405c80d30136105424184d7090e2c3c04f8cb10582085c2d441398e861d3c21788a5092e1d32087c35702721bdc087860f0ef5043e08787850cca22941718181007504e616e817f027232020c0c1ad1a4105fe3a286f3181e1d0a0bec24b0641043e39d877102721bf204cc5410aa6197a04ac5bf0052187c329863d0d32198c2a084fd033606fc5d3850b0ad612ba01dc7830e6a19b43b640058b7e001412582a2800b08e419c833b066216fc014803b0a12142c1ae835f0dde001432882d709aa060404c84730d2218742a080948133154404ac4fd033606fa002c5bf047200ec284835f0dde0d74285810f067a0ce419d8331005205f400286570ca6196404a85bb02fe185413e80970132193c0c081410292187a0c0c2e909a902662a08180812b080c1fd865f012a02642a08b5b030313f40c88b15191a0a6a002c5bf005208e4198833b0672043c01d850906ba05f41af86ef0a1606042dd82030c6e00140df417d8cd205f432f85cb0ba211cc26a84cf02820f24637420388a2112c267418182fe06fa0bec453089a133a095c49d16e500ee11c833d06720cc42df80290d8604ac0d18b4304a207745148507037600ec1b1823709a6050416b81130cea196c574820282571b0c2df823906620ce4114810f067a0cec01482a5070a04ac0a08149028e0b5c08986750cb612742e985ff062e0b8c0be8191035a0a6a0bec203042206040be85bb0a1a112c1ae84ce825708e4361831b0b7e0bbc1c280290606194c16d81130bf217dc26884d308960d742dd850d02fe04aa16dc5bf093e0b6c26884d3089a112c1ae85bb02fe1432181c69f0cca15c2177cc8707aa0ba622484d285b7049417484d285af05040a48634854b1b0c2df823906620ce4114833b00520a942a086c30b7e00a411c833106760ce411482a50ad6043c27e819b05b619a423982ef02820b5c26842ef990e00a42b5863d0c3e1a6432984af099e0ba61ae812a85b716fc01486510d260b6c2578c370c690b6e2df814102560d7426982d7824a0c6a152c65f0c3a0a9434e869104ae15c423986b30cc508a62a888a5178a2c5425b410f84720cc42df834d133a043c59a855109fa08a40cd81778ca6) (ReplayFast.packedGroup 6 0x11341bf844708be1c6c016871d008e1cb42a484fd006206bc23a868f0f1e13ea023c04711461cba023c5e90aae01d2020c39f0cc100c612c807c80130004004402d8a3a013438d83fd068a1cc400086f10e2e00b438a803101261c5c026871b00021bc42df83fd02963194683873f001a06cc1758891052e022c05c80df0022011c24c80aa80631c5c043872f009a1c6c1fe83450e6200b438a80010de205fc38c871d006201040a583ef00d60a5c04d800d159e2a4c0c4872d0ac2197a035c5e50e29010638b8713009a12b438d403185c21ac40188713177a2b1c31a40319a0e01ac03c8634805b013438d83fd068a1cc438b80010de21c7435880a1016a02a4016835b00821c4c0a580c30c361854323803100b601ac05f853501c9030e0ba86a88063013438d80010de21c5c358871d014202d4054802d06b60104389814b08360d641f7804b0b7e190c018813b02820b5c05f821d160e1324265897513c6026c19b80e9018601a4098872d049e159a018c6b106420c6c11080310c6901060008bbd0202185c30886150d0618940208111032a0b5c31a831b024a23ea0cac24d0719044612f895303c206f416b402d8e3e1c5c026871b00021bc40168a5502961c4a080c19504f60a1a016c71f009a1c6c1fe8345005a1cc205ac04d0e360ff41a287310e2e000437880b501271c4c080871f06ae024c01687268203013438d808707fa0d14398830f00021bc422087290e4e0d641f78101022201a468283e70c5619dc2714111861a2cf430584b302221c8c1f084e2820304ec39f8953061a20a43964047861e011c06385350482182c14e84991ab902d6026871b07fa0d1438b80010de2052c20d8359016a0164064cc0d0e59031e0238068816b013438d80010de21c5c0a58731005a1c7a043c0c700f61c5c0438727009a1c6c1fe83450e6215444168719019222fc0dc80b902462c1c2af8cb4810f013438d80010de20ff404383570e2e024c1a28730810f1c54026871b00021bc420d87170296013c4a380871275013605a872f009a0404487417d87760fa2080c0b50aa21cba026c731020202d4397817d0e2a334c2a6872d009a0e8c38c410182021cb40be8715016a1cbc38b8377140a1c620c6c2fd0e2d040638b82fd041a04020bec0b50e5e031e38e86b100a102d60be80b5018e1c540eb818d0b0e1bc414d89fe83af031c38a80b50da615fc27e40c7816a0b1c0be872d19421f6c5b585570e460afc4f640b5816a1c6437680c6816b05f439683fd0e2e1c640eb80b510721c5205ac31515c202d20ebc191034e0ea438a417d94d61c4c05e87130e32161c38b412b8b7e1594616817d025606f42cc88f704c2075c29c85470cf6046c33142c384861cfa157c2c319150a8e29b82b885370c5402489d100ad0a0e16f816d071104a609482a084fb052c3bd41ab860e06aa11ac0010469099e38780010ff907d637f80010f9504e609c81f481a3034461e813084a700bc3a541d1881e22e20d5c76f0c421de206ac4830725006e0e881ab10310026234828300360f1c2f389bf177a002406a86a309f20d0432f862909aa0b5c020824d03c5074612981d10e190996677872c8007120400142538ff606ac40c800103b31ebc0e7c2d104ce0ea201cc03904a506ae017889a80272ca412481bd04ca004a082c3ed002100be396829b0e1a00bc3fd80010f5e07643b380a70ae60a8a017c02f0f5e01c40d58766805f00bc4688819039e0b3c37287c10536041438641cf85361c343e086e5039e04163b38279020907660d5827d0f5d06ae14d870d00021fec0ec8780820b0a1c4218105033206ac3bb42a58ece01c43d742a390861e6214dc29b015a0a8c3b3429b853601c43b38c45052d0a8e038829b8f5e005c3c0428d80e21d9a13ec2cf039d06360c682ae84ef07b40f7804b07fd09563b7814b0e7108f63d88b0b057108e64db871b0b161e82003c0070ebd08de31e8684846b020437b422f841e1bea0bfc30702fd033e12a8b6c8103033c37d822f046a020442f4235832228041d486f4845f033c37d85550de1084e2a48a3281030b1c04040e1958a1be2067c0e1019e1c3460686f4819f08bc37c820f0e220c1c304855f019e084c28581b9019108be0708ac50de9038607086f3045e29ac386422f88b21bc2070c8270de100de37b806d0e2200dc38680e10d76182c24c823507fa08bc03986f2846b1bdc38383510e09038616e80e0845f00dc21d82b90a5a156c45981710a51038601b870d045e0384168881f0df508be37a8037181a1c320b9c4e90bbe1caa01bc0370e2201b60b986fb00da21e437a81ad01c20b1c41c86f881c301b42f64081847a1be2036c48d0de100de03680370b8a249c26b8b26806f17a42ac8557072612cc11784e501c216dc03686f7006e182c37f853507b610d40408359187d08be2ac8557072612cc35f406d80da17a42ac85570b3a0e4c259860680db10ec38285c50bba1c1c11786ff0b8217cc356806d080d08be2e285dd08ca14641ac85c50aee155c1f285a9048e1bcc593848503460e42115c5c50bd1080e1908247040504be002809f835a087a01bc22b0e1e027c01b812f000a1bea115c55112f213f40c8882d0df208bc10acc0b0de9027e01b8215013e1c3c183822996561be210ac6090d76157c10a42179816)))) (q (q (ReplayFast.packedGroup 6 0x53c001411781fa1d545a4811c81eb03f415c8537022e01d400c806d057214dc23c80fd0b7a04c417185d5079e0c6424c845d01ea0ac410584fc8263002c47189c10ea5047603684790bd1045e4e0875481fb01b413a800a81cf06bc28840c1859a002a036c0fd01ce155c15c806d0552002c2628c9480db01d400c855705720d1403a85570b1201b43aa8ae10bd501b600c80c1035a24dc0364111891a002a07ec0e701fa002a024c7510092306414341018c72138459740fd891a0b4c65e40ef84da170a076c54109f903a60d382ac80eb03a407685590d5e03bc03a81850bfa182a077c0ed0ab203a42a140ed81d208aa03ac0ed04c601d2076c55900eb01d40748393096611e40b9407581d201d425981b700ea12142f4407580ea137c303859f0bd101d630585b701d2176c2c480ef00c2044407684eb02d2058c07e87a7047a040403a40fd87fa06ac07480ed00be16242f480fd1615044607780e90222000401b81690b8a13aa088c0ef01d2044421e8169081a13aa088c0e90222123c0cb82a8822303bc2db80e90ab20e4c03a83070ef2040629582b7131d01d641a82a900ea04fa077c0e90b8a1cac27540ed88f2122454440e98aee181c2ab82b90aee177425c80e9124e16a41cc853f00d2020c1e58485080e0d6423688b906e503a62ab84d70bd1014638786ad0dfa0142059c0b30015039606981a481bf003402e848a81a7034c2ed800b059206a206dc2cf001503661f486a081a71d34064c2d50015031e5628732818713cc00c40c180320ff41a280c31aee1e8406081ad018e002c1fe8345035a21243c382cd10bd031e1fe83450ede1ebc39c82550096106c06383590ac5031e06583ef00160ff41a282b51ac20e0c28080b9059a0cdc6ba88e9026201a2061c00b07fa0d143d780c1091a162c6bb87a081830ff41a288a50f6102f6385800a816b002c1628380815f057c00540ab802e1e0a04bcb4500150256057800a809b238c005401980321dac1be804d001600643b58117181a094a049c2d30015021e220804b17fe031a042c487001501f639f80f301da01142bd404d80321dac1be804d0015006600580190e9e036c026c117009901ae0b2800a809b29ac40d404799de002a016c549034607f45948b4315f605340e1400b80160134389400b808e1c54016872d00160c5405e82ae809b1c5c0268731005a1cb40058b13037207f2026c0470e2a00b4396800b0a920134168890f0e5d0136016872d0a92011c38a8c8b0099011e064802d808e00b4605871519160672023c06b0e32011c398800b058e2294397406b80160c54035872f01a600b6397802d0e4a17ac2f68557071d01ae02388a50e61011e005818d001613cc304855f0b7e142c302871680630a0c044400b80161cc4452872f0062147403585bf005a1c9402385ff1202175429587190596213c38a40478a3a002c398807d0ada00c4023813b0e36229439787d10e5a00b426287250e121c7c38e8499023a13a4275842f087a0f3439386f100ba0d34253814306720f0c04a407d8062011c09d871b00161cc4452872f0a3a1f44396802d098a1c94384871f00d616fc300896d09321c9c21784e880d700c40058731114a1cbc016872500d61c5415189c080d71c6c0058731114a1cbc17187190e2e0b740168031098a237c29b8973009b28d43894047805a1c6c0058731114a1cbc01884c50a3a1ac418d82e30e3201dc650809f0e2900c638d800b0e621474016871d0d62001401886f1028e011c02684fd077a066c035824b04ae351c31a86410c2a01e666080d880d71c6c0188b030de1013638d80310de2051c28e8005005a154c026801f047d01362a085530d6200b438d851d00161cc401886f1008e1c4c0978715114a1cbc2df871d0cce184c2e9849d09822a9c16e871712e61c62023c147000a068c51a8251083a2d9c01c8553003e19ac33240318a3a1c6c358802d000a1c7c09787150e4a002c39888a50e5e16fc05880310e262ba43688718806302c421f818b00962fec042400b8e3600c40268525005a1c9400585370a921cb428e86b1025e1c54035838f0aee011c2e486f0808f051c101400b805a1c9438d8031009a149428e80050e3e1c744e08a3509fa13ec38a8713035e0cdc005838f0a4201f403c87270862011a03ec02d0e4a04ec0a3818b0de101e626a84d1072e126c1ce4047805a1c9420b809b01621bc40a389a48017147438d804d09f60cdc0168725000a1c7c2d5871b0a3a0134002871f13821c5451a8713005a1c9438b8047001a10fc005404d8062147401687250a4a1cbc262807500d601344e08a350e3e1c5438983db008e1c5a026c51d005a1c941ad83570d921c9c5d381b900d6270451a87150e261c5c023843d14e100c622f803100d601e422f851d0b7e00b4392871d146a13f427d83bd03360cdc1cf804d02e211bc1ad87270d1e36240bb40798a3a1c6c016871d000a13f427d81af009b0e7c1a1839d0cd61a3c58a8472808f2e0c2c64031808e1cb4018872f005a1c9438d851d088e117c0268075000a1c7c21880ee80eb1b2421780c106ad00c638d802d0e3a00c2023c44d088e117c023406b8a6e15442f4872e809b112c226851d0b7e16ec224837f08be00b43588727153a0134231872f083e025c47884fd09f606bc0cd8b40809b) (q (ReplayFast.packedGroup 6 0x2c42050c0e706b201b43a681a3016a1ff42418477161e0f6c1f281e10722091c2d48101014200443c1814305f60cb205ac06d08be0ff405a8441086a03d4387880707de11543b480eb836e1e0a05ac3fd022e0f9407381e1026603ac1ac818d01de02d20c6c06d031904ce1fe83e500da14640998359016a06363d880f500aa02bc0ab8010826701b428c874d07ca06343d880b580da1d341fe80b502661e0a0c6c1a307ca09441c8413380da01ac0db85a900221da41f4884902661e6c0a48934816b01b43a6853301421e0c02a87b1036e1da442480b50f3503ae1d5837081cf039c24a811681cf01b407587fd0f861ba40f0845f031a1f540f9833b080a102c1f883f301ce1002075c06d090611dc075417d82fa16a20f9c7d512f21ff20f5c157003107861da806d0a5a15720edc06d0f05075e4bc877283a301ac06d832e81c7040c07180688387110402586e303a2152a0dec0a9028106de06d8088835713f429b87db012620da0d4c47d067e24e20d3c26d034b057419740c1818217c2002c0050a39067e06085ec833b1ebc03687b081bb21f40e28a0d01ba1e8402581f30a3206743d740dd86b621f40e28a0d112203740ff88ab03e506760588199981a1d520cbc33b17a5065604e842c831f10e41ac418d88ca168a052c6c5034e0a3c49b821f029e02920c4c43d02f2021431f8709068d03f607e8414830b021420a417f811a04f20bcc095010a104a0bbc1db028105ce046812882df057c2f641678182079a0b2c55f05ba04f20b1c53f02f10436051813c80170434005415382a6002a0a8c151001505860b0800a82bb0574005415f8926002a0a4c2c5001502b6056800a81f303e400541438be6130a00cc607003105063058018827b182400c41298c1a0062092c4b90031047e2c0801882330c2400c410386020062071c2ff003103461868018819b12f400c40bf85ee0062054c2fd0031028e2be8018814315dc00c409d88520062046c307003101d6014866e80e309bc068403f84ae00fa02fc3310739016e2208118802b005410d4055868a0592021c1650f4d00d60b1800a80472d6c04d8315181a01c40118075001600040b28487035a302c01a8807085e298201acb5b0146302c18a8c0d00e2008c03a86e90f86213c479803506320c6c09e8720806b2d6c0518c0b062a3034038802300ea1ba43e1884f11e609ec2dc85b305ba00d41908143019a199420f8867003100d612b824b0e4202ec1794023981a01c4605800b00022b1401187c30c461e22011c84f04f62d6c051814715ca027418d832104a2095c0d680550c22046c09286250086134c1b18d30801f04a414f4003801e06b40118165001e000c05480a1050e09ec3b886bd0c2a0154340805b0282253424884d314a60f72011c00f0012000c011402795260a2c28087e70c95008e0b280010102008c01a814109a206b43a08b5a804716cc01180271b0e052c07186b4806b000401a80810be6002c02f833315962ab410c809b08be052c39d8a3712d60944424819f177a191409d8789044a0b34526821080bf028405480010102002c33e80550332067c0b986150632190c16e80bf160e052c3a28737018a0b340c74055850e09ec47986150c5e1c84190831902920b5c1128ad48013000c0b2800f0012000438786e90f8602a41a280a1003219f43cd878300aa1d344238a3712d609440cf8bbd11e60504317861f044a2b4c66e4055823e052a001c00f0012000c5628165068a1e0c3cd80190932269a001c00f158a12640b280350006182c16e83070d821e24054884f06360c6447981410e41000e007831502be2b14005876d059a06b4147809b000605ba01ac747003100862de83ce801f059400086f5001e1d44010801d94d61cca007c165003a1d4c170816700021bd418a811d001e118423380350292060435c87570e662b1c5a18662801f1d4c17080010dea1ae43ab803502921d44010873304a2068c51b8ac7129e2d0c0f182a705ba198c00784f307e2176415585bf0b7500d600086f512d61d4401080c6803b002c0b2800100121da4166801d003200d41848176806b0594000801d0032332c004876902ca000437a801d003205fc02f80550af2040c16683150576220c103803514ee06142ac808d023a34140f54185801217bc3b4408d82ca00243b482cd00021bd42bc80550576007400c8883040e040c53b817f062a15641d6808d04e60084336417f80d20c2c1ca405582ca0004004876902fe015402f80f911820074185801882ff059400082cd00c2007400c830b02ef252415d405580d201540b2800100121da4166801d003208ec53b87490ea100260b2846919a626fc47e89df0ea2059400086f519a60084399854502ca11a455686b9001105ce5fa872082d30b2400541658daa14740b2812f000d059618a8169023a01b40b287fc82e318cc333801f09f505a62a489c1000d056e147815b050d0596605800682bf303408e40d7886211942fa83530956126405c84d301ae0f344f24157896a00620a7c0a70402002a08ac1150015053611b83dc827f14ec19183eb0b5902261408631011104c6240800a823b006c152411782ae002a07ec47f0015035623b80d481eb099c3d8406d80da11e403a88cf001501d60368075003203f407a8117068a0aa43af800b059a) (ReplayFast.packedGroup 6 0x1e0c0738059010e1f5202cc33b01bd013e00e805909fe039c39f805b005e03440e1804e81a30d54032811880b7039c0a585c11256021c2e7806502021e2a02cc0d1005e016402d40d1981a1d4405780ad0dc6016e27f877280b30f9402d805902c60d6404e40878e7e021c0a54061803a05b4030407d993603ba031c153024a1112030c7b10ede0184605875503d203bc031814d01ad018600e815b087a1dbc06e807d00c20344473406f80da055c21b811103d60504244824300de20d4082415b8086056c0b987b082f30fbc025844109322e0420f834b01721d8c26d8348826b055c0f58141048601bc18881350ec505ce00e816d80da05b4017415b803a13fc3d080cf0eaa06b411c8209005d039e0e380e6829b055c611411983920652067c0af015a1b8a031c17f011a033c160405b80c6016a088c15703d613a41618140809f1104381401d809e007439c86f30213008c0728732803b013c0888251166a044c01180010086021400e806d0ed202cc0e081090fa90076088804f166a044c0008043003a04640398818803b008c00e82a4823303242954111966a1ec40368111018e06643d74113806e1c3a05ac4e309d20fac0928118809f013c05a874d00da044412980c7181a1cca05ac04f015e044c05a8189008502d60a6844107ca02d4271414d80da068c52b41138346056c08880c702260a9402185490299044e08880c7034602bc1fe811d0a9205b46068213079a256c27181130eb105b608880c70331056e0d1804f12aa2062063c0c90bd9013e057815b18162cd439980d3018e010c21e804f012d031e59a8551015e031c27f873d08820f944ee84e2818f0ff40ad8b35015e04740cb873d0882013e605873301a602b439a804f018e0a420adcb350e71053621e850302f104ee04a843d0276104a08cc069021b04640864145828600fe01f856f024a06f20a1c0a9131218e202dc12500b502ae055856e827f01ac05f8149065104ee31f8346812f021421e8095012d04ce0568294825f036c0ae8329065e040c1f4412b8252049406c400f8152003a090c16100d1045e0b68b62822b09ac071410b96d62d62080c08d0a2903be04682a081cf034414f40d782d202340b982bb019f07e414f40c781e606d468280d115d902ae092814081431704048401f89fa007c280409182961e0a016c02d019d019e138832c80ab02a409e403f81520cb2015c01705f21d32006c0050f621ba400681ad043e24dc055870e801b003400287b10f06073401d400d8f0606c40ea80050f621f0c00b870f001a201c015803b958a1e6a015c2f10a9e09ac0b0802182920c92006cba700ce15b4090400580aa0ff400680050dd21f0c3b480230e1e1e0c01d874d02960084050802b06de17e4033402b8dd20ff404f40218ed2008c38786e90f861e0c1fe803b0e9a052c010879b063200ac01f809e8077008c05b402b8632091c01181c912a201140f6819102b606c410f40218ed2008c3e186e9012100160068021007600ac3ac800500d900ae01d80c70ea60c5401582a4818f013402a409781de05e201dc05502be31c2019c0c70e6d00860068315004201b41528c0d062a01b4152805507fa01cc3e88733103e0b7428a875080572a940e5402180aa0034010820f0046051c674802b028e057c2188411066e096a015c023028e1d84430845f033d0096097851c804301540af843f012d0036010800d00aa02cc064815f08321b5c2f8400d80420154012802b00760d841078147129a0c8401782470a3200cc006403b80420094015805503aa0a1406b82e30075035e18a831b108204ec0c5822e811f02cc14a402b80da00bc3e8851c804b0084012805501921d6c29b843b07b63042012c02101920094107814700562c8c430402b8192009402a802b041e051c4b58744805710c4047809b041e051c59189a4804b03244b4805480430154010874d004a039c1fe807300562062012c1010042009402a408f88ae0a62012c70f0faa1d3401283db00eb02cc0c240258f861ba40a3884105ca0b9c01284a109a6124403a8b0304ba053203ac2e705ca16f4095825f07b22a3c4a2899d0d1500963e186e9004a04ac28e4025900e0b9c0a387d50f861ba42de881901ae01d4577814504ba023c0d0802480eb0b9c17285bd0c6601d433f85f911f50406010874d020207ec387410186b60404085805482030154073c78301620a54219880714f205a43cd402180aa008407340ef91d60452073c31905c603bc3cd402180421f5407380a1062e01da073c05501ce02c407acc31052d039e02a8021063604ec3ea870f1082021405984c70832201c475800b184600fc28f87828043008402a401f8aa6007a019c1b30b4d00861b080e70e1e03bc3cd82e30042298c18d88410932206409d83db010a00ca077c0b302d21b7a073c0a1063604ec0c580b30e1e051c1ed818481430b7428a8782805701b402a843d016200ac14b874d03220944190813b12b10226044816b00da1d340f080e701421f5423682ed0ffa10f40ed8155027e16c406c40a186b603ba044c06d011202d43fe848308ee02842988b0e811301b438780e70e9a068c0f087d508da0bb401e87fd090611dc0ed8b0f03c6091c0448101027e0cb2050c1e107ca02841ed817c81df01b43ea80b50ffa120c23b8b0f00da))) (q (q (ReplayFast.packedGroup 6 0xb440078268800300240018001001600642a48c0d0eb21da44dc8a05048e1d4c0ae801e803300640d1801d108a1da200ec01905ea21243c1879b103205240aa401984a6007400b81a702921db45958782801700240018001001616242a48c0d07fe1d641e98a6b09fa1ccc0c8859b048e07bc0fb81b9008a2e9c07180190ec1002e00180210ece002c3a8402b800628d42bf80e88043000c0ae8093005e02a4194401f817e0082004c02b0a9228d400f8009008200ae015801e8023002c008402b800604bc132400b801602a42ba8067136201a200fc009003e15246068204803f000c0ae801f0ece00bc054802b18162062015c0930651007e001800902ba007c001802b005e1ccc59a8768805f0a6c427402b80060c54011c09300ad007e054865c8013000c00480008033000c09e81410abe0334091856f037209da004c04b002e07540ae800904a6152400c801f0046009606d802e804730343b4834f0ebd007e04a86dc803305740498329022a0692004c26d0a320024196401586f6063c1ba400991f204e2001c009000600543aa80c918b6006200ac0250006002400a8043009a079a00acb5d0df5000e012800900320754001801504a6152400f815f016605ea00fc23500850056064803e8007000401280090032075400183fd003e094c2a48c0d04b21bd435c814714620f4c1ec83d1063e0f1411681710236005427d401f8006057c1fe804d0bd214dc01186f50d721d5c3a9814715920c8418d824b04ae1c8416e80c3077a01dc335801f0336190403c86168047008c07040258012006401580250192316a012c02b0eaa06b401a802b001200cc0af80950b1217a458585590aae0094078403380561d540d68033006b25543d74033808600ac3aa81ad0ede00cc52987a080670064015804b10fa071463e840880570024015802d819204ca015c001001200640ea800302be02540158253181a1b0c0f8875880570024000800302be02542f485590aae1064012c347012a10fc07e8cf280130064000802b004a002438781470c9a0c6a004c551001200d41ad802d07fa15440194035806a02cc01a8525175231da01ac04309fe07d2004c55100120ff401a835b006721142f085e7035e00ca01ac2150046051c3ac80770a39009601a8019000200ac01280ad01e900d600c80010056009405685511665009600483fd0302302c37480248057006400087b118161d5401580b3110d00ae01587b0806711ac23185cb00be13ea016ccd3008500660168035005a006400086f30092057c02680c70065012639c8b75000501060698549005f02b4551402d803200040168a6b163e02940178754805b006401680c914d6023c064811d007f031c5b585eb006f04c4324402d834600b400c80010006057c535828d150e17a437a810f012a06a2016c6fb003200040168ae1026500be57087af018e0a242f5402d8eaa1bec0b388490f0e1dbc04682bd005a146c0628176805b00b43d7809d02fd006600c802f006b042439c402f966a00643d88b1f0001006600c80e5003200763a68c0b0e65006600e8019166a1c3c01780b10f060a5c0c883b8805f1f0c37483fd016e1da2015c07b008500660218001003201ec3a64019803212b400ec739166a1ec200cc73500232cd43c1400180020044036802b005e0064168801d0286088a00ec001002200ac01f801905a2007200cc11701c60062015c0110002024c000801100da0064015810b105d006600c813c8057000405f80a9009100760368223005d00460008011028a1e0c00e8011000202ac035832c803b000400881030ade02fc0e88551105a302c3a9401986520c9c0ac844e8023000400c8011037a1e0a008c0110032032c000812502ae1e0c0548bb0803300042a88b350e6a00644e087328033034c007401180020074089878302d602a419680111032022400c4011815205ac19685890c5a30343b4829f128e0a841198807017201a404580830056004424c8034805710f422087fd00561f5201ac0f301622c1c3fe401d803a2cd4379401d800205ac59a873501520ca419680d30e6604fc39b89b70b9e24ac129801981b204ac09285a109d5002e051805480030074030800100da00bc12c831902ca0f12000c00100c2007400c8023006e1da43c180e70d6e0214059807502d200d4263841907b6201c19b88eb068e1f5402e800b071624fc28f403780020ff42a885e10b9a149458a8859008231da00cc019006e1c3c00083fd165609fa01bc2170033018400e80190302303401b802e8033000421e801d01622dec20a80f301aa1cfc26c811f003100de000843d015e021438480b505b2025a000c061003a010c000804f00da00dc0178c0d00b2106c0a5866d00a1016600e804f00da00bc03082590a92010c000803704fa17042cd83c5079a157c02c81790882004446b812880b30fbc0eb801909322c1c05c851f09da0192028c13500dd013e03080430002013c02886f500b2055c31080010226035c114405980c2013c02180010226007402884ff03ea154437a862101ce016401783e500b60d642f3807108be018c034405b8392027463e816280b324ac2e786f9011a05a403e404f8086007402780590836024202cc4ff003a013c02c841b0296033c3b940598836052c07f404f80c2007402780a1100e) (ReplayFast.packedGroup 5 0xc365800101b600141c3800b0f8616f401482931116061c3a6803900220e043cd40138006073c007c001000a000c3d880c91476003c021815f14d1003e00080050f62003400180c91476003c14a40118baa064c55b801315620efa007c4fd0aa6032404d887d152605d4362879f01da0e1c27e868d0a6e3024159400d8006003406d800f0e1e21e45b58037105d003e0018047001b000400280030f6200b4117400782de001a001c00900061d9c0008769000a03ec3aa4003800600264528000800700040028009001a067400780111032024c2958002802301b4424879b029200c2007c001000a0024006819d001e206404980bc801f02bc0ea806d0112014c3ea8a5502761ff2006c51d000216f45a18005035a2a0428080290aa60cc4006801f0016003c58e870d00460042007c1ad0002140419885bd1502154c0148b43000a0084007870f0072005452381df007a04dc12481bb108e292c33c811b12010056014809e801f21240d6801903561c12006c1ad0002140419b884903aa0014006815d0016003c40c84030f32024c46182f1070224d4402832501f2060c11880690fa634140458014801f0574007879b02920bc4192824707d207740dc8106801f024c0aa400d80022a0429b8005001e1ec2004c51d04a60004002800900da1ec43a6800b0bc6052401d40098012000400281ad0b7a007c005802109fa14dc012800d0e99009604985ef02be1d0c143858704f21e42010c1ad07fa13f42a9854100520cd4010870f0047029c0134021926e020200fc001000a1ec427e8537001f059c2f540098a3a094c004802f02ba005c3a680930501002e01187828013000400281ad0f620024021815f0b2d0026000806d0e7206b427e85370a02294c19b87a10a32012c00a83cd04aa0fbc5b482b508be03043c340038e1a2c843fd40018a3a000c00080090016068c00788451639003e06d83150b12003c02b400b8006002c000401d81b603da005c0e501b6002c135856f01c60544194400b81b60c9c005832e80130004001882f0a6e28d4004400b82c2038a004c00300021b6c0724001800600040048769108a2cac0d187530e661d440a480bf024d00266068c0b158a1e6c40c814900120fa401780f912690006001800b000229ac07d87668003000c0008315003202040154019834616fc59080108017000c000809300161ccc04c8750801716fc18a81ad001624dc008c28f0052053c10f400b981a024c18a808100ad002605f8149021a0cac0a0812d0241000600180090002068c535884500222062000c00b04a6152400080250005002e001812f000100260018001050a)) (q (ReplayFast.packedGroup 3 0x290c039400b8002001400380090eaa1da4005800f800615240f28000800f001c006ca6b0005001e0048733000200143aa8769000e002e3a8809300fd001e0018a6b0006002c0038003000216f42a480090d721d5c39987690ea2161c00b87530dea2adc55782270c3e194c006819b035e06fc61684f7128a1d8405d8244801b2554001400b981a1d62004cc0d0005001e00080050332000e004800700060004002819d0016006c2d788188017001c0368001000a06740758002800f00240018007000200140ec8818800f0024001800f01b6002c003808f0ff9001e06d8285000d002e28e8013001a000c00780db1476) (ReplayFast.packedGroup 1 0x22294006800300020014003801d0f61001e00181cf000600040028ae103a5000e00180070012003c00587330346))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2221899 : (runProg 6 (evenMask 217) (s2221899,get4 s2221899 0) p2221899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h92 h113 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) 60) u64 64)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2221899 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u22 Z1032 22),Z2126,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z365 71),(R u57 Z1254 57),Z2365,Z3690⟩,⟨(R (R Z651 u69 69) u73 73),Z1589,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3949⟩,⟨(R u1 Z828 1),(R u37 Z1876 37),Z2847,(R Z4046 u27 27)⟩⟩,⟨⟨(R u1 Z45 1),(R u7 Z1137 7),(R (R Z2194 u44 44) u171 171),Z3327⟩,⟨Z450,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2388,Z3823⟩,⟨(R u7 Z722 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2700,(R Z3969 u14 14)⟩,⟨(R u22 Z876 22),(R u37 Z1911 37),Z2895,Z4067⟩⟩,⟨⟨Z163,(R u71 Z1174 71),Z2267,Z3415⟩,⟨(R Z519 u27 27),(R (R Z1499 u89 89) u125 125),Z2432,Z3907⟩,⟨Z768,(R u50 Z1732 50),(R u50 (R u22 Z2760 22) 50),Z3989⟩,⟨(R Z942 u27 27),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3002 57) 60),Z4095⟩⟩,⟨⟨(R u71 Z321 71),Z1201,Z2330,Z3609⟩,⟨Z577,Z1556,Z2476,Z3929⟩,⟨Z798,Z1825,Z2807,Z4026⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2048,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4146,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1072 u69 69) u86 86),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z369 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2369,Z3704⟩,⟨Z696,Z1594,(R (R (R Z2615 u49 49) u52 52) u179 179),Z3953⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1889 101),Z2859,Z4051⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1146 7),(R (R Z2219 u105 105) u123 123),Z3353⟩,⟨Z460,Z1447,Z2395,Z3866⟩,⟨(R u71 Z736 71),(R (R Z1655 u92 92) u128 128),(R (R Z2722 u49 49) u181 181),(R Z3973 u14 14)⟩,⟨(R u50 Z880 50),(R u101 Z1932 101),(R Z2909 u128 128),Z4071⟩⟩,⟨⟨Z186,(R u22 Z1183 22),(R u37 Z2278 37),Z3430⟩,⟨(R Z541 u73 73),Z1532,Z2439,Z3911⟩,⟨Z778,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u50 (R u22 Z2766 22) 50),Z3994⟩,⟨Z952,(R u101 (R u71 Z1999 71) 101),(R u57 Z3106 57),Z4104⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1217,Z2341,Z3633⟩,⟨(R Z593 u92 92),Z1568,(R Z2484 u128 128),Z3935⟩,⟨Z802,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2815,Z4032⟩,⟨Z1008,Z2056,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4152,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R u22 Z1097 22) u30 30) u150 150),(R (R Z2164 u105 105) u122 122),Z3317⟩,⟨(R u1 Z392 1),(R (R Z1335 u89 89) u92 92),Z2373,Z3746⟩,⟨Z702,Z1600,(R Z2645 u123 123),Z3959⟩,⟨Z864,(R u101 Z1901 101),Z2875,Z4056⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1158 71),Z2251,Z3380⟩,⟨Z482,(R (R Z1471 u30 30) u157 157),Z2409,(R Z3897 u14 14)⟩,⟨(R u71 Z745 71),(R u37 (R u1 Z1666 1) 37),(R u113 (R u101 Z2738 101) 113),(R Z3979 u14 14)⟩,⟨(R u50 Z884 50),(R u101 Z1937 101),(R u57 Z2921 57),Z4077⟩⟩,⟨⟨Z247,(R u22 Z1193 22),(R u37 Z2287 37),Z3500⟩,⟨Z557,Z1539,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3918⟩,⟨Z787,Z1788,(R u50 (R u22 Z2771 22) 50),(R Z4017 u27 27)⟩,⟨Z966,Z2025,(R u57 Z3116 57),Z4109⟩⟩,⟨⟨(R u7 Z340 7),Z1228,(R Z2353 u14 14),Z3647⟩,⟨(R Z597 u92 92),Z1580,(R u121 (R u113 Z2525 113) 121),(R Z3939 u14 14)⟩,⟨Z808,Z1865,Z2830,(R Z4036 u27 27)⟩,⟨Z1019,(R u57 Z2070 57),(R (R Z3209 u122 122) u125 125),Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4163,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R u22 Z1101 22) u30 30) u150 150),(R (R Z2168 u105 105) u122 122),Z3322⟩,⟨(R u1 Z402 1),(R (R Z1339 u89 89) u122 122),Z2382,Z3757⟩,⟨(R u7 Z710 7),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2692,(R Z3964 u14 14)⟩,⟨(R u22 Z869 22),(R u37 Z1907 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩⟩,⟨⟨Z158,(R u71 Z1167 71),Z2258,Z3386⟩,⟨Z493,(R Z1494 u89 89),Z2418,Z3903⟩,⟨(R u71 Z751 71),(R u50 Z1724 50),(R u50 Z2754 50),Z3984⟩,⟨Z917,(R u101 Z1941 101),(R u57 Z2928 57),Z4085⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u22 Z1197 22),(R u101 Z2311 101),Z3506⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1548 u86 86),Z2463,Z3923⟩,⟨Z794,(R Z1817 u97 97),Z2793,Z4022⟩,⟨Z982,Z2031,(R u57 Z3124 57),Z4114⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1242 57),Z2358,Z3665⟩,⟨Z628,Z1584,(R u50 Z2560 50),Z3944⟩,⟨(R u1 Z817 1),Z1869,Z2836,(R Z4041 u27 27)⟩,⟨Z1023,(R u57 Z2083 57),Z3231,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4142,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1049 u5 5),Z2135,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z366 71),(R Z1256 u27 27),Z2366,Z3691⟩,⟨Z685,Z1590,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3950⟩,⟨(R (R Z833 u49 49) u145 145),(R u37 Z1882 37),Z2855,(R Z4048 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1139 7),(R (R Z2195 u44 44) u171 171),Z3328⟩,⟨Z454,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2389,Z3824⟩,⟨(R u7 Z723 7),Z1634,(R u37 Z2703 37),(R Z3970 u14 14)⟩,⟨(R u50 (R u22 Z877 22) 50),(R u37 Z1912 37),(R Z2906 u128 128),Z4068⟩⟩,⟨⟨Z164,(R u71 Z1175 71),(R Z2270 u124 124),Z3424⟩,⟨Z525,Z1527,Z2434,Z3908⟩,⟨Z775,Z1734,(R u22 Z2762 22),Z3990⟩,⟨(R Z943 u27 27),(R u37 (R u7 Z1974 7) 37),(R u57 Z3010 57),Z4099⟩⟩,⟨⟨(R u71 Z330 71),Z1202,Z2332,Z3610⟩,⟨Z579,Z1557,Z2479,Z3930⟩,⟨Z799,Z1831,Z2808,Z4027⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2051,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4148,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1077 22),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z370 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2370,Z3742⟩,⟨Z699,Z1595,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3955⟩,⟨(R u65 Z849 65),(R u101 Z1891 101),Z2862,Z4053⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1148 7),(R (R Z2220 u105 105) u123 123),Z3372⟩,⟨(R Z462 u14 14),Z1458,Z2401,Z3868⟩,⟨(R u71 Z739 71),(R Z1656 u128 128),(R u101 Z2729 101),(R Z3975 u14 14)⟩,⟨(R u22 Z881 22),(R u101 Z1933 101),(R Z2910 u128 128),Z4072⟩⟩,⟨⟨Z187,(R u22 Z1184 22),(R u37 Z2281 37),Z3443⟩,⟨Z546,Z1533,Z2444,Z3913⟩,⟨(R Z779 u14 14),Z1765,Z2767,Z3995⟩,⟨Z954,(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57),Z4105⟩⟩,⟨⟨Z334,Z1225,Z2343,Z3635⟩,⟨Z594,Z1569,(R Z2485 u128 128),Z3936⟩,⟨Z803,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2817,Z4033⟩,⟨Z1012,Z2057,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R u22 Z1098 22) u30 30) u150 150),(R Z2165 u105 105),Z3318⟩,⟨(R u1 Z395 1),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2374,Z3752⟩,⟨Z703,Z1603,Z2679,(R Z3960 u14 14)⟩,⟨(R u22 Z865 22),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4057⟩⟩,⟨⟨Z141,(R u71 Z1161 71),Z2253,Z3382⟩,⟨Z485,(R (R Z1472 u30 30) u157 157),Z2411,(R Z3898 u14 14)⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3981⟩,⟨Z892,(R u101 Z1938 101),(R u57 Z2922 57),Z4078⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u22 Z1194 22),(R u37 Z2290 37),Z3501⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1542,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3920⟩,⟨Z788,Z1799,(R u50 (R u22 Z2772 22) 50),Z4018⟩,⟨Z969,Z2028,(R u57 Z3117 57),Z4110⟩⟩,⟨⟨(R u7 Z341 7),(R Z1230 u86 86),(R Z2354 u14 14),Z3651⟩,⟨(R Z598 u92 92),Z1581,(R u121 (R u113 Z2529 113) 121),Z3940⟩,⟨Z810,Z1866,Z2832,(R Z4038 u27 27)⟩,⟨(R Z1020 u92 92),(R u57 Z2074 57),Z3211,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4164,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R (R u22 Z1102 22) u30 30) u150 150),Z2170,Z3323⟩,⟨Z440,Z1384,Z2383,Z3818⟩,⟨(R u7 Z713 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2694 u114 114) u124 124),(R Z3965 u14 14)⟩,⟨(R u50 (R u22 Z871 22) 50),(R u37 Z1908 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4063⟩⟩,⟨⟨Z160,(R u71 Z1169 71),Z2260,Z3388⟩,⟨Z497,(R (R Z1495 u89 89) u125 125),Z2420,Z3904⟩,⟨Z758,(R u50 Z1726 50),Z2755,Z3985⟩,⟨Z921,Z1958,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),Z4087⟩⟩,⟨⟨(R u7 Z304 7),(R u22 Z1198 22),(R u101 Z2317 101),Z3519⟩,⟨Z573,(R Z1550 u86 86),Z2465,Z3924⟩,⟨Z795,Z1818,(R (R Z2802 u86 86) u114 114),Z4023⟩,⟨(R (R Z991 u28 28) u148 148),Z2033,Z3158,Z4115⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z1244 57),Z2359,Z3666⟩,⟨Z635,Z1585,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3945⟩,⟨(R u1 Z819 1),Z1870,Z2837,(R Z4042 u27 27)⟩,⟨(R u22 Z1025 22),Z2086,(R (R Z3232 u64 64) u191 191),Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4143,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1060,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3257⟩,⟨(R u71 Z367 71),Z1288,Z2367,Z3696⟩,⟨Z691,Z1591,Z2594,Z3951⟩,⟨(R u65 Z840 65),(R u37 Z1885 37),Z2856,(R Z4049 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1143 7),(R (R Z2217 u105 105) u123 123),Z3351⟩,⟨Z455,(R (R Z1392 u92 92) u123 123),Z2392,Z3825⟩,⟨(R u7 Z725 7),(R Z1653 u92 92),(R u37 Z2710 37),(R Z3971 u14 14)⟩,⟨Z878,(R u37 Z1913 37),(R Z2907 u128 128),Z4069⟩⟩,⟨⟨Z184,Z1177,(R Z2273 u124 124),Z3425⟩,⟨Z529,Z1529,Z2435,Z3909⟩,⟨Z776,Z1749,(R u50 Z2764 50),Z3991⟩,⟨Z945,(R u101 (R u71 Z1988 71) 101),(R u57 Z3011 57),Z4101⟩⟩,⟨⟨(R u71 Z331 71),Z1213,Z2335,Z3613⟩,⟨Z581,Z1562,(R Z2482 u128 128),Z3931⟩,⟨Z800,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2811,Z4029⟩,⟨Z1000,Z2054,(R (R (R Z3183 u30 30) u58 58) u190 190),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4149,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u22 Z1083 22),Z2154,(R (R Z3262 u123 123) u128 128)⟩,⟨Z386,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2371,Z3743⟩,⟨Z700,Z1597,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3956⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1895 101),Z2863,Z4054⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),Z3373⟩,⟨Z478,(R (R Z1469 u30 30) u157 157),Z2404,Z3895⟩,⟨(R u71 Z740 71),(R (R Z1657 u92 92) u128 128),(R u113 (R u101 Z2732 101) 113),(R Z3976 u14 14)⟩,⟨(R u50 (R u22 Z882 22) 50),(R u101 Z1934 101),(R Z2911 u128 128),Z4074⟩⟩,⟨⟨(R Z189 u66 66),Z1187,(R u37 Z2284 37),Z3469⟩,⟨Z547,Z1536,Z2450,Z3915⟩,⟨(R Z780 u14 14),Z1773,(R u22 Z2768 22),Z3997⟩,⟨Z958,Z2011,(R u57 Z3111 57),Z4106⟩⟩,⟨⟨(R u7 Z335 7),Z1226,Z2346,Z3644⟩,⟨(R Z595 u92 92),(R Z1574 u27 27),(R Z2486 u128 128),Z3937⟩,⟨Z804,Z1845,Z2824,(R Z4034 u27 27)⟩,⟨(R Z1017 u92 92),Z2060,(R (R (R Z3207 u122 122) u125 125) u128 128),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4160,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u22 Z1099 22) u150 150),(R (R Z2166 u105 105) u122 122),Z3319⟩,⟨(R u1 Z396 1),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2375,Z3754⟩,⟨Z704,Z1606,Z2680,(R Z3962 u14 14)⟩,⟨Z866,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4058⟩⟩,⟨⟨Z155,(R u71 Z1163 71),Z2254,Z3384⟩,⟨(R (R Z488 u66 66) u73 73),(R Z1473 u157 157),Z2414,Z3899⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1677 1) 37),(R u113 (R u101 Z2745 101) 113),(R Z3982 u27 27)⟩,⟨(R (R (R Z913 u66 66) u86 86) u114 114),(R u101 Z1939 101),(R u57 Z2924 57),Z4079⟩⟩,⟨⟨Z288,(R u22 Z1195 22),(R u37 Z2291 37),Z3503⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1545,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3921⟩,⟨Z790,(R Z1813 u97 97),(R u22 Z2773 22),Z4019⟩,⟨Z970,Z2029,(R u57 Z3118 57),Z4112⟩⟩,⟨⟨(R u7 Z342 7),(R Z1231 u86 86),(R Z2355 u14 14),Z3661⟩,⟨Z599,Z1582,(R u121 (R u113 Z2532 113) 121),Z3942⟩,⟨Z811,Z1867,Z2833,(R Z4039 u27 27)⟩,⟨(R Z1021 u92 92),(R u57 Z2076 57),Z3225,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4167,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R (R Z2191 u44 44) u171 171),Z3324⟩,⟨Z443,(R (R Z1388 u89 89) u92 92),Z2385,Z3820⟩,⟨(R u7 Z714 7),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R Z2695 u114 114) u124 124),(R Z3966 u14 14)⟩,⟨(R u50 Z873 50),(R u37 Z1909 37),Z2886,Z4064⟩⟩,⟨⟨Z161,(R u71 Z1171 71),Z2262,Z3390⟩,⟨Z500,(R (R Z1496 u89 89) u125 125),Z2427,(R Z3905 u27 27)⟩,⟨Z764,(R u50 Z1728 50),(R u22 Z2757 22),Z3987⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3000 57) 60),Z4089⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1199,(R (R Z2325 u105 105) u125 125),Z3560⟩,⟨Z574,Z1553,Z2470,Z3925⟩,⟨Z796,Z1819,(R (R Z2804 u86 86) u114 114),Z4024⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2034,Z3166,Z4116⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1245 57),Z2361,Z3670⟩,⟨(R (R Z646 u69 69) u73 73),Z1586,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3946⟩,⟨(R u1 Z823 1),(R u37 Z1874 37),Z2841,(R Z4043 u27 27)⟩,⟨(R u22 Z1028 22),Z2117,(R (R Z3233 u64 64) u191 191),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4145,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1067,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R u71 Z368 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2368,Z3699⟩,⟨Z695,Z1592,Z2613,Z3952⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z2858,Z4050⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1145 7),(R Z2218 u105 105),Z3352⟩,⟨Z456,(R (R Z1393 u89 89) u123 123),Z2394,Z3854⟩,⟨(R u71 Z733 71),(R (R Z1654 u92 92) u128 128),(R u37 Z2714 37),(R Z3972 u14 14)⟩,⟨(R u50 Z879 50),(R u37 Z1915 37),Z2908,Z4070⟩⟩,⟨⟨Z185,Z1182,Z2276,Z3427⟩,⟨Z538,Z1530,Z2437,Z3910⟩,⟨Z777,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u50 Z2765 50),Z3992⟩,⟨Z948,(R u101 (R u71 Z1997 71) 101),(R u57 Z3013 57),Z4103⟩⟩,⟨⟨(R u71 Z332 71),Z1215,Z2340,Z3632⟩,⟨Z583,Z1563,Z2483,Z3932⟩,⟨Z801,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2813,Z4030⟩,⟨Z1002,Z2055,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4151,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u22 Z1089 22),Z2161,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u1 Z389 1),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2372,Z3745⟩,⟨Z701,Z1598,(R (R Z2619 u52 52) u179 179),Z3958⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1896 101),Z2869,Z4055⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1151 u151 151),Z2250,Z3375⟩,⟨Z479,(R (R Z1470 u30 30) u157 157),Z2408,Z3896⟩,⟨(R u71 Z742 71),(R (R Z1658 u92 92) u128 128),(R u101 Z2736 101),(R Z3978 u14 14)⟩,⟨(R u50 (R u22 Z883 22) 50),(R u101 Z1936 101),(R u57 Z2919 57),Z4075⟩⟩,⟨⟨(R Z190 u66 66),Z1191,(R u37 Z2285 37),Z3471⟩,⟨Z548,Z1538,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3916⟩,⟨Z785,Z1787,(R u50 Z2770 50),Z3998⟩,⟨Z961,Z2022,(R u57 Z3112 57),Z4107⟩⟩,⟨⟨(R u7 Z339 7),Z1227,(R Z2351 u14 14),Z3645⟩,⟨(R Z596 u92 92),(R Z1579 u27 27),(R Z2487 u128 128),Z3938⟩,⟨Z807,Z1848,Z2829,(R Z4035 u27 27)⟩,⟨(R Z1018 u92 92),(R u57 Z2067 57),(R (R Z3208 u125 125) u128 128),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4161,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u22 Z1100 22) u30 30) u150 150),(R (R Z2167 u105 105) u122 122),Z3321⟩,⟨(R u1 Z401 1),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2377,Z3756⟩,⟨Z705,Z1614,Z2683,(R (R Z3963 u14 14) u27 27)⟩,⟨(R u50 Z868 50),(R u37 Z1906 37),(R (R Z2883 u64 64) u184 184),Z4060⟩⟩,⟨⟨Z157,(R u71 Z1165 71),Z2256,Z3385⟩,⟨(R (R Z491 u66 66) u73 73),Z1476,Z2415,Z3900⟩,⟨(R u71 Z749 71),Z1712,Z2753,Z3983⟩,⟨(R (R (R Z915 u66 66) u86 86) u114 114),(R u101 Z1940 101),(R u57 Z2925 57),Z4082⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u22 Z1196 22),(R u101 Z2304 101),Z3505⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1547 u86 86),Z2462,Z3922⟩,⟨Z791,(R Z1814 u97 97),Z2781,Z4020⟩,⟨Z976,Z2030,(R u57 Z3123 57),Z4113⟩⟩,⟨⟨(R u7 Z343 7),(R Z1234 u86 86),Z2356,Z3663⟩,⟨(R (R Z621 u5 5) u14 14),Z1583,(R (R u113 (R Z2537 u97 97) 113) u114 114),(R Z3943 u27 27)⟩,⟨(R u1 Z814 1),Z1868,Z2834,(R Z4040 u27 27)⟩,⟨(R Z1022 u92 92),(R u57 Z2080 57),Z3226,Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1132 7),(R (R Z2193 u44 44) u171 171),Z3325⟩,⟨Z444,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2386,Z3821⟩,⟨(R u7 Z716 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2697 u114 114) u124 124),(R Z3968 u14 14)⟩,⟨(R u22 Z875 22),(R u37 Z1910 37),Z2888,Z4065⟩⟩,⟨⟨Z162,(R u71 Z1172 71),Z2264,Z3412⟩,⟨(R Z514 u27 27),(R (R Z1498 u89 89) u125 125),Z2430,(R Z3906 u27 27)⟩,⟨Z765,(R u50 Z1729 50),(R u50 Z2758 50),Z3988⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3001 57) 60),Z4093⟩⟩,⟨⟨(R u71 Z320 71),Z1200,Z2329,Z3608⟩,⟨Z576,Z1555,Z2472,Z3926⟩,⟨Z797,Z1822,Z2806,Z4025⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2035,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4117⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z1253 57),Z2362,Z3689⟩,⟨(R (R Z647 u69 69) u73 73),Z1588,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3948⟩,⟨(R u1 Z825 1),(R u37 Z1875 37),Z2843,(R Z4045 u27 27)⟩,⟨(R u22 Z1030 22),Z2124,(R (R Z3234 u64 64) u191 191),Z4139⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2221899 ok2221899)
