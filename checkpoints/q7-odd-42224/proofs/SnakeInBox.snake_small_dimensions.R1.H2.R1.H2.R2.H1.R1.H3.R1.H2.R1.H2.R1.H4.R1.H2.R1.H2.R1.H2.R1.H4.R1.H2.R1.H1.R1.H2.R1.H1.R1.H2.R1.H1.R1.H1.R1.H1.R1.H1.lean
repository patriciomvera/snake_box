import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2287636 : Store4 := (node (node (node (node (node (lf 286725) (lf 12148170899) (lf 9445746397715736690848) (lf 286725)) (node (lf 47830433718291) (lf 35738356211759) (lf 17114783927) (lf 47830433718291)) (node (lf 35736342700049) (lf 7315496973) (lf 3162383) (lf 35736342700049)) (node (lf 828759099600830600) (lf 14967070875) (lf 116558433779736) (lf 828759099600830600))) (node (node (lf 1677860873) (lf 1098979476296319140) (lf 15906726059) (lf 1677860873)) (node (lf 819742003801809042) (lf 864796144030826654) (lf 68727731888189) (lf 819742003801809042)) (node (lf 15100813457) (lf 5839151123) (lf 3211559) (lf 15100813457)) (node (lf 2213825486369090469900) (lf 139103053766869) (lf 116560312827956) (lf 2213825486369090469900))) (node (node (lf 5435957261) (lf 9076626847213796245654) (lf 139104127393965) (lf 5435957261)) (node (lf 14698111123) (lf 1153027620231119024) (lf 69827176546398) (lf 14698111123)) (node (lf 8338730055520019054755) (lf 990910679573217476) (lf 3350935) (lf 8338730055520019054755)) (node (lf 11745452199) (lf 69825498701911) (lf 116561118134336) (lf 11745452199))) (node (node (lf 5570207763) (lf 101717107974297) (lf 2023669) (lf 5570207763)) (node (lf 6375858207) (lf 5436383241) (lf 17249050817) (lf 6375858207)) (node (lf 99517413499013) (lf 123709622509781) (lf 3211615) (lf 99517413499013)) (node (lf 1450157) (lf 1843297) (lf 1450157) (lf 1450157)))) (node (node (node (lf 10872832132) (lf 33538661834789) (lf 884772) (lf 10872832132)) (node (lf 47832447049751) (lf 69823350956063) (lf 8389615723) (lf 47832447049751)) (node (lf 10625612834976808763408) (lf 13758931085) (lf 3293455) (lf 10625612834976808763408)) (node (lf 129204361732267) (lf 68725987057755) (lf 98967589650476) (lf 129204361732267))) (node (node (lf 1207006482650996740) (lf 34638441930775) (lf 7315742765) (lf 1207006482650996740)) (node (lf 252215324504653832) (lf 35738356260897) (lf 68727664771132) (lf 252215324504653832)) (node (lf 123708011454617) (lf 14698586323) (lf 3195179) (lf 123708011454617)) (node (lf 792728653582860428) (lf 15101305045) (lf 139650057355316) (lf 792728653582860428))) (node (node (lf 3288604689) (lf 35737953558581) (lf 1648386740300103726) (lf 3288604689)) (node (lf 14832377997) (lf 1153027619828400288) (lf 9445881521099734106334) (lf 14832377997)) (node (lf 3557072931) (lf 1098999269854716100) (lf 3293515) (lf 3557072931)) (node (lf 8781505959783715651750) (lf 69825364418591) (lf 138552693194836) (lf 8781505959783715651750))) (node (node (lf 945853788618670227) (lf 12953526453) (lf 2007219) (lf 945853788618670227)) (node (lf 12819112095) (lf 5369266184) (lf 3227907) (lf 12819112095)) (node (lf 1324087980348203042) (lf 123159866687700) (lf 3211631) (lf 1324087980348203042)) (node (lf 12953460881) (lf 53332622934048) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 2483200005) (lf 270246767524986916) (lf 901190) (lf 2483200005)) (node (lf 100615582834835) (lf 11732696719070564040734) (lf 17114833147) (lf 100615582834835)) (node (lf 15100813471) (lf 1513262256791060496) (lf 3277077) (lf 15100813471)) (node (lf 26941055131685) (lf 68725987057741) (lf 116559775957036) (lf 26941055131685))) (node (node (lf 253969) (lf 279253966913945622) (lf 7315497005) (lf 253969)) (node (lf 119307817394327) (lf 292768064666533920) (lf 1153060609606975724) (lf 119307817394327)) (node (lf 3422855203) (lf 1744981) (lf 3260721) (lf 3422855203)) (node (lf 3288719399) (lf 139103053717709) (lf 117659958689846) (lf 3288719399))) (node (node (lf 10805715085) (lf 4362543159) (lf 2105583) (lf 10805715085)) (node (lf 14765260940) (lf 565253) (lf 9445881518900173848766) (lf 14765260940)) (node (lf 3557072901) (lf 47834259308566) (lf 3227987) (lf 3557072901)) (node (lf 1369121227842879504) (lf 123710025195735) (lf 139654889193596) (lf 1369121227842879504))) (node (node (lf 29138736029701) (lf 35738221977645) (lf 2056403) (lf 29138736029701)) (node (lf 14966579355) (lf 1925339) (lf 3326211) (lf 14966579355)) (node (lf 1368229) (lf 6376104027) (lf 3252619) (lf 1368229)) (node (lf 1466419) (lf 123710025212113) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13221601413) (lf 270246767524872212) (lf 7315742763) (lf 13221601413)) (node (lf 118209782161559) (lf 140200686117039) (lf 17114816731) (lf 118209782161559)) (node (lf 10805780625) (lf 5839167571) (lf 3178785) (lf 10805780625)) (node (lf 59926672416805) (lf 12839492372788973043788) (lf 139649520484396) (lf 59926672416805))) (node (node (lf 1433759) (lf 105015642742935) (lf 139104127639725) (lf 1433759)) (node (lf 7969822190145161576584) (lf 106115691389089) (lf 1153060609204256988) (lf 7969822190145161576584)) (node (lf 225203073663139875) (lf 50583239802948) (lf 3277117) (lf 225203073663139875)) (node (lf 4228243495) (lf 1826911) (lf 1753174) (lf 4228243495))) (node (node (lf 7674638256168252833928) (lf 3825639449) (lf 1007699) (lf 7674638256168252833928)) (node (lf 2080595991) (lf 712775) (lf 17249067233) (lf 2080595991)) (node (lf 99517413499043) (lf 9076798002144061571222) (lf 3178845) (lf 99517413499043)) (node (lf 12953460911) (lf 123710025162911) (lf 12953460911) (lf 12953460911))) (node (node (lf 10182981044251920580612) (lf 1423172670715232300) (lf 16980549813) (lf 10182981044251920580612)) (node (lf 1318945) (lf 7315529805) (lf 3293449) (lf 1318945)) (node (lf 1450149) (lf 8255168603) (lf 98966247473176) (lf 1450149)) (node (lf 3691405347) (lf 141302345441441) (lf 3691405347) (lf 3691405347))))) (node (node (node (node (lf 286739) (lf 12282388643) (lf 9445746396616225063072) (lf 286739)) (node (lf 30238650343447) (lf 35738356211743) (lf 16577650871) (lf 30238650343447)) (node (lf 53328528744465) (lf 14832771277) (lf 3211535) (lf 53328528744465)) (node (lf 1342130966160048171) (lf 9224371956933029675162) (lf 117657945423896) (lf 1342130966160048171))) (node (node (lf 1188963496839159812) (lf 134152566751396) (lf 9224444023324234498218) (lf 1188963496839159812)) (node (lf 1253401) (lf 1144019871287656622) (lf 68726792364093) (lf 1253401)) (node (lf 15101075617) (lf 6107586579) (lf 3227943) (lf 15101075617)) (node (lf 3984766962290204688420) (lf 16980353243) (lf 117659824472116) (lf 3984766962290204688420))) (node (node (lf 2214731785) (lf 9076653869361651826838) (lf 1957999) (lf 2214731785)) (node (lf 119857371898002) (lf 1153027620231119008) (lf 69827176546366) (lf 119857371898002)) (node (lf 1351717) (lf 1098999269854716114) (lf 3195211) (lf 1351717)) (node (lf 12819226795) (lf 53332690001951) (lf 117660629778496) (lf 12819226795))) (node (node (lf 3422740499) (lf 12953526455) (lf 2056437) (lf 3422740499)) (node (lf 3468267126628559306774) (lf 5369282628) (lf 17248821441) (lf 3468267126628559306774)) (node (lf 1368103) (lf 119311441764505) (lf 3277151) (lf 1368103)) (node (lf 106114751766673) (lf 53332690051105) (lf 106114751766673) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 29140480991253) (lf 557092) (lf 1409359877)) (node (lf 10256632915856673923090) (lf 69823216672815) (lf 8389615707) (lf 10256632915856673923090)) (node (lf 10625756950164884619280) (lf 15906611405) (lf 3326223) (lf 10625756950164884619280)) (node (lf 129204227498147) (lf 68725718605909) (lf 100067101294636) (lf 129204227498147))) (node (node (lf 11611021453) (lf 34638307680295) (lf 68726792478765) (lf 11611021453)) (node (lf 252219172996694024) (lf 35738356162593) (lf 68726725247036) (lf 252219172996694024)) (node (lf 123708011454609) (lf 14295916691) (lf 3178801) (lf 123708011454609)) (node (lf 1062946280693907620) (lf 139103322218701) (lf 1490998) (lf 1062946280693907620))) (node (node (lf 5436088337) (lf 31339772813337) (lf 17114718443) (lf 5436088337)) (node (lf 10738679948) (lf 1613893) (lf 9445881521099734106302) (lf 10738679948)) (node (lf 29140078338053) (lf 1761367) (lf 3342667) (lf 29140078338053)) (node (lf 1450033) (lf 12913153249393756520478) (lf 139652204838996) (lf 1450033))) (node (node (lf 29138736029715) (lf 12416622745) (lf 2056439) (lf 29138736029715)) (node (lf 14966595743) (lf 876635) (lf 3252619) (lf 14966595743)) (node (lf 11745419427) (lf 119311374647448) (lf 3244399) (lf 11745419427)) (node (lf 1581233) (lf 53332622835744) (lf 1581233) (lf 1581233)))) (node (node (node (lf 4630683653) (lf 270246767524986900) (lf 901158) (lf 4630683653)) (node (lf 118207768879251) (lf 106115691372719) (lf 16980599019) (lf 118207768879251)) (node (lf 106113677910169) (lf 15101206733) (lf 3211543) (lf 106113677910169)) (node (lf 33538124898341) (lf 68725718556749) (lf 117659287601196) (lf 33538124898341))) (node (node (lf 385055) (lf 252231819058266134) (lf 68726792233005) (lf 385055)) (node (lf 828750302635278472) (lf 292768064666468384) (lf 1153060609606975708) (lf 828750302635278472)) (node (lf 2886000675) (lf 51132995624981) (lf 3326257) (lf 2886000675)) (node (lf 4228259887) (lf 16980353237) (lf 138550679928886) (lf 4228259887))) (node (node (lf 10805715081) (lf 3825655833) (lf 17248919761) (lf 10805715081)) (node (lf 2214846487) (lf 5704884293) (lf 9408965512754617893054) (lf 2214846487)) (node (lf 10773132750418740527108) (lf 51682885550102) (lf 3277139) (lf 10773132750418740527108)) (node (lf 11879702701) (lf 140202833862875) (lf 11879702701) (lf 11879702701))) (node (node (lf 46730922074117) (lf 68723839311925) (lf 2056371) (lf 46730922074117)) (node (lf 12819095703) (lf 15705260236) (lf 3350935) (lf 12819095703)) (node (lf 1450151) (lf 6241869907) (lf 3187075) (lf 1450151)) (node (lf 3691421747) (lf 123709890961617) (lf 3691421747) (lf 3691421747)))) (node (node (node (lf 13221798021) (lf 101167217918116) (lf 8255299691) (lf 13221798021)) (node (lf 100615985488019) (lf 140200686117023) (lf 2072701) (lf 100615985488019)) (node (lf 12953329817) (lf 6107603027) (lf 3277089) (lf 12953329817)) (node (lf 59927477755949) (lf 123709890978005) (lf 100067638165556) (lf 59927477755949))) (node (node (lf 11678236816) (lf 7010591510958326464662) (lf 16980484301) (lf 11678236816)) (node (lf 972878685320454280) (lf 141300197744825) (lf 2089087) (lf 972878685320454280)) (node (lf 11476967587) (lf 50583239802900) (lf 3326269) (lf 11476967587)) (node (lf 7449468967) (lf 53332690034775) (lf 1835104) (lf 7449468967))) (node (node (lf 1204243) (lf 4362543129) (lf 1007667) (lf 1204243)) (node (lf 6375596059) (lf 5436399685) (lf 17249067201) (lf 6375596059)) (node (lf 12148121765) (lf 1108004270019068054) (lf 3195229) (lf 12148121765)) (node (lf 1450159) (lf 140202833862815) (lf 1450159) (lf 1450159))) (node (node (lf 10182981059645083369476) (lf 1423205656265465900) (lf 16443416757) (lf 10182981059645083369476)) (node (lf 35736342749209) (lf 6241755205) (lf 3178765) (lf 35736342749209)) (node (lf 12416491657) (lf 14967087323) (lf 100065759117336) (lf 12416491657)) (node (lf 3691405331) (lf 9445746397716005191888) (lf 3691405331) (lf 3691405331))))) (node (node (node (node (lf 141839281831940) (lf 12282388627) (lf 7315431461) (lf 141839281831940)) (node (lf 47830836387863) (lf 69823350956087) (lf 2056315) (lf 47830836387863)) (node (lf 53330676293657) (lf 14832738501) (lf 3244303) (lf 53330676293657)) (node (lf 1342130966160039970) (lf 1810525) (lf 138548666662936) (lf 1342130966160039970))) (node (node (lf 10268778629) (lf 134152768102564) (lf 1941613) (lf 10268778629)) (node (lf 18143619768341) (lf 1144019871287656606) (lf 68727664902236) (lf 18143619768341)) (node (lf 106113677861009) (lf 12470404365078758055954) (lf 3309863) (lf 106113677861009)) (node (lf 3984766962290204688396) (lf 123709890928845) (lf 123157382692916) (lf 3984766962290204688396))) (node (node (lf 3288473609) (lf 9076653868811560468630) (lf 8523735147) (lf 3288473609)) (node (lf 10805797005) (lf 1153027620231053472) (lf 69827176415294) (lf 10805797005)) (node (lf 29140078338083) (lf 1098997070630109380) (lf 3244363) (lf 29140078338083)) (node (lf 12819226791) (lf 69825498701855) (lf 138551351017536) (lf 12819226791))) (node (node (lf 5570224147) (lf 106115288719513) (lf 2007267) (lf 5570224147)) (node (lf 10805829787) (lf 4698177544) (lf 3162371) (lf 10805829787)) (node (lf 3691307043) (lf 123709622509721) (lf 3318163) (lf 3691307043)) (node (lf 12953460909) (lf 53332555735073) (lf 12953460909) (lf 12953460909)))) (node (node (node (lf 2483101701) (lf 31339638464533) (lf 7248314404) (lf 2483101701)) (node (lf 10256777031044749778962) (lf 69823216672799) (lf 8523833451) (lf 10256777031044749778962)) (node (lf 10805829785) (lf 1712209) (lf 3178773) (lf 10805829785)) (node (lf 128654538793122) (lf 53332555767885) (lf 1409068) (lf 128654538793122))) (node (node (lf 11610988677) (lf 34638307581975) (lf 8389501005) (lf 11610988677)) (node (lf 252219172996677640) (lf 35737953509409) (lf 141304224768237) (lf 252219172996677640)) (node (lf 8265006124671624741008) (lf 14698602707) (lf 3211569) (lf 8265006124671624741008)) (node (lf 1062946280693907596) (lf 15101305037) (lf 105565330604086) (lf 1062946280693907596))) (node (node (lf 5436219409) (lf 3825655861) (lf 17114718383) (lf 5436219409)) (node (lf 14765260954) (lf 630853) (lf 9445881521099733975230) (lf 14765260954)) (node (lf 3557138469) (lf 51682885648454) (lf 3178833) (lf 3557138469)) (node (lf 35737416622125) (lf 12913288357932669026334) (lf 138552827412566) (lf 35737416622125))) (node (node (lf 46730922074131) (lf 12953526425) (lf 2023635) (lf 46730922074131)) (node (lf 10671579287) (lf 181426532859980) (lf 3285391) (lf 10671579287)) (node (lf 12282290339) (lf 123159866687640) (lf 3285391) (lf 12282290339)) (node (lf 1450129) (lf 53332488618016) (lf 1450129) (lf 1450129)))) (node (node (node (lf 4630814725) (lf 252230719546621972) (lf 573478) (lf 4630814725)) (node (lf 100615985504407) (lf 106115691372703) (lf 16980599003) (lf 100615985504407)) (node (lf 123705863954585) (lf 15101206673) (lf 3227927) (lf 123705863954585)) (node (lf 59927477723179) (lf 12839366271999406669900) (lf 123156845821996) (lf 59927477723179))) (node (node (lf 148437157003280) (lf 279253966913847318) (lf 16980484331) (lf 148437157003280)) (node (lf 972878685320454294) (lf 292768064398032928) (lf 1153060609606910172) (lf 972878685320454294)) (node (lf 3422871587) (lf 46734814781461) (lf 3195197) (lf 3422871587)) (node (lf 7449485359) (lf 16980353229) (lf 1572928) (lf 7449485359))) (node (node (lf 11879587985) (lf 35737953542169) (lf 15906513073) (lf 11879587985)) (node (lf 4228128799) (lf 5704818693) (lf 17249067261) (lf 4228128799)) (node (lf 11611185315) (lf 1108007568621101266) (lf 3293523) (lf 11611185315)) (node (lf 106114751783085) (lf 123710025195679) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 46732801155093) (lf 68723839311917) (lf 1728691) (lf 46732801155093)) (node (lf 14966579351) (lf 5436448837) (lf 3211529) (lf 14966579351)) (node (lf 1515687) (lf 8255152219) (lf 3219847) (lf 1515687)) (node (lf 3557187619) (lf 141302345474265) (lf 3557187619) (lf 3557187619)))) (node (node (node (lf 1122313) (lf 1098979476296319140) (lf 7449960491) (lf 1122313)) (node (lf 118209782145171) (lf 140200551833775) (lf 68727732019293) (lf 118209782145171)) (node (lf 15100813465) (lf 5704933395) (lf 3260709) (lf 15100813465)) (node (lf 33538124849165) (lf 139103322218715) (lf 1474612) (lf 33538124849165))) (node (node (lf 1187857) (lf 9076653869361651925158) (lf 16980484269) (lf 1187857)) (node (lf 10671579283) (lf 141300197744817) (lf 69827243663423) (lf 10671579283)) (node (lf 12013838499) (lf 46734747664404) (lf 3277119) (lf 12013838499)) (node (lf 7449600047) (lf 69825498701915) (lf 2064508) (lf 7449600047))) (node (node (lf 1543675923) (lf 106115288719541) (lf 679987) (lf 1543675923)) (node (lf 4228112407) (lf 4765294601) (lf 141304358772929) (lf 4228112407)) (node (lf 11611185285) (lf 1108007568621101206) (lf 3244381) (lf 11611185285)) (node (lf 12953460911) (lf 140202699612375) (lf 12953460911) (lf 12953460911))) (node (node (lf 1237015) (lf 1423205656064065580) (lf 138554908508340) (lf 1237015)) (node (lf 53328528793625) (lf 7315497029) (lf 3195149) (lf 53328528793625)) (node (lf 1515685) (lf 14832853203) (lf 1245208) (lf 1515685)) (node (lf 12282405043) (lf 9445746397716005191840) (lf 12282405043) (lf 12282405043))))) (node (node (node (node (lf 1335429) (lf 1482805) (lf 884804) (lf 1335429)) (node (lf 47832447000599) (lf 69823350956079) (lf 8523849851) (lf 47832447000599)) (node (lf 53330676293649) (lf 15906480325) (lf 3260687) (lf 53330676293649)) (node (lf 96218878664867) (lf 53332555817045) (lf 139648178307096) (lf 96218878664867))) (node (node (lf 10268844169) (lf 1499191) (lf 8389501035) (lf 10268844169)) (node (lf 252219172996694036) (lf 1581121) (lf 68727664902204) (lf 252219172996694036)) (node (lf 123705863905425) (lf 14430150867) (lf 3326247) (lf 123705863905425)) (node (lf 3984766962290204639244) (lf 139103322218709) (lf 138550545711156) (lf 3984766962290204639244))) (node (node (lf 5435957257) (lf 1515577) (lf 8523735087) (lf 5435957257)) (node (lf 14832328845) (lf 9445602264933327044768) (lf 69826371108926) (lf 14832328845)) (node (lf 3020202019) (lf 1098999269653364932) (lf 3260747) (lf 3020202019)) (node (lf 16040583343) (lf 69825364451415) (lf 117661971955796) (lf 16040583343))) (node (node (lf 10403111059) (lf 12416639129) (lf 2007251) (lf 10403111059)) (node (lf 10805829783) (lf 5369282568) (lf 3195139) (lf 10805829783)) (node (lf 3691372583) (lf 123709622493337) (lf 3342687) (lf 3691372583)) (node (lf 11879686289) (lf 53332622934096) (lf 11879686289) (lf 11879686289)))) (node (node (node (lf 2483134469) (lf 33538661720085) (lf 7449665575) (lf 2483134469)) (node (lf 10256777044239291965458) (lf 11732417495893667069982) (lf 8523833435) (lf 10256777044239291965458)) (node (lf 12953329823) (lf 6510223377) (lf 3227925) (lf 12953329823)) (node (lf 1417261) (lf 68725987057749) (lf 105564659515436) (lf 1417261))) (node (node (lf 13758734477) (lf 279253966913945638) (lf 8389500973) (lf 13758734477)) (node (lf 88520954929289) (lf 292768064666533936) (lf 9445872513900345131228) (lf 88520954929289)) (node (lf 2617548835) (lf 14430134419) (lf 3244337) (lf 2617548835)) (node (lf 1062946280693858444) (lf 16980386013) (lf 116560447045686) (lf 1062946280693858444))) (node (node (lf 2951695242168969035784) (lf 35737953558553) (lf 16040960209) (lf 2951695242168969035784)) (node (lf 14765211788) (lf 696389) (lf 9445881521099197104318) (lf 14765211788)) (node (lf 3020201989) (lf 51682885648406) (lf 3195219) (lf 3020201989)) (node (lf 35737416605713) (lf 12913288357382577635358) (lf 138553498501216) (lf 35737416605713))) (node (node (lf 46732801122323) (lf 864792845495992472) (lf 2023603) (lf 46732801122323)) (node (lf 12819095707) (lf 1925325) (lf 3293443) (lf 12819095707)) (node (lf 12282355879) (lf 123159866671256) (lf 3309935) (lf 12282355879)) (node (lf 12953460881) (lf 123710025212121) (lf 12953460881) (lf 12953460881)))) (node (node (node (lf 11074117765) (lf 270245118056103956) (lf 7449976939) (lf 11074117765)) (node (lf 118208171548823) (lf 140200686117047) (lf 17114816747) (lf 118208171548823)) (node (lf 123708011454623) (lf 1728595) (lf 3326231) (lf 123708011454623)) (node (lf 33538393350181) (lf 12839492374438441861196) (lf 138550008840236) (lf 33538393350181))) (node (node (lf 1433745) (lf 279253416822489110) (lf 15906726061) (lf 1433745)) (node (lf 972878684850667656) (lf 292766964886405152) (lf 1139548161054703836) (lf 972878684850667656)) (node (lf 3422904355) (lf 51132995510293) (lf 3244349) (lf 3422904355)) (node (lf 4228243499) (lf 9298167940976811344076) (lf 1736788) (lf 4228243499))) (node (node (lf 14027071633) (lf 4362543157) (lf 1153052362329948336) (lf 14027071633)) (node (lf 6375612447) (lf 13691822212) (lf 141304359002337) (lf 6375612447)) (node (lf 12148056227) (lf 999917878962176150) (lf 3342675) (lf 12148056227)) (node (lf 11879702701) (lf 140202833862871) (lf 11879702701) (lf 11879702701))) (node (node (lf 46732801122309) (lf 68723570810925) (lf 16980549845) (lf 46732801122309)) (node (lf 14966841503) (lf 6241787981) (lf 3227913) (lf 14966841503)) (node (lf 1368201) (lf 6376087635) (lf 94568200896536) (lf 1368201)) (node (lf 3557187603) (lf 123709622460577) (lf 3557187603) (lf 3557187603)))) (node (node (node (lf 1677795333) (lf 134152768102578) (lf 549499634927362090) (lf 1677795333)) (node (lf 118209782210711) (lf 140200551833759) (lf 68727732019261) (lf 118209782210711)) (node (lf 12953329809) (lf 6107619411) (lf 3309861) (lf 12953329809)) (node (lf 59927477723173) (lf 15101305051) (lf 105565196386356) (lf 59927477723173))) (node (node (lf 2214731789) (lf 9076653869361651925142) (lf 15906480301) (lf 2214731789)) (node (lf 14698143899) (lf 869299194036617376) (lf 69826438225983) (lf 14698143899)) (node (lf 11476983971) (lf 50583239688212) (lf 3326271) (lf 11476983971)) (node (lf 12819243183) (lf 53332690034719) (lf 2080894) (lf 12819243183))) (node (node (lf 3422724115) (lf 12416639157) (lf 8187953202) (lf 3422724115)) (node (lf 6375596055) (lf 5436399625) (lf 17249050849) (lf 6375596055)) (node (lf 12148056197) (lf 1108007568553951382) (lf 3277149) (lf 12148056197)) (node (lf 12953460909) (lf 1144037465621479582) (lf 12953460909) (lf 12953460909))) (node (node (lf 30238247673875) (lf 1564735) (lf 17114783959) (lf 30238247673875)) (node (lf 53330676293663) (lf 7315628109) (lf 3244301) (lf 53330676293663)) (node (lf 1351817) (lf 14832853147) (lf 105563317338136) (lf 1351817)) (node (lf 12148170915) (lf 9445746397716005126304) (lf 12148170915) (lf 12148170915))))))
set_option maxRecDepth 524288 in
private def p2287636 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x14ca293c5410a4d0c962b2832485db159417640358aca00d2002c565000913e62b284f88a3b15b428e454f8ae2153a291c5710a4514562b885148a1f15c428745058aea14122a9c5750c6d0aee2ba82ba8aa315d42ad45358aea14d227ec57509f914062b98500864b1554192454f8aa20c922a4c557064914262a983248a0b153c19242ed8a920bb201ac50900691406280803489df141401a400589de001211ec2670479184e0ff861e8a0f11dc32944e788f603b2271c29709b60b1a1ecc319010e0d3a152c5070069079e002864d0a25078e2da81e307b2079c12386b1054a0afa0f3c1e70b6a078c15286bc8607195414742a5854a1aaa0f3c5ab0c260f642da81e303ce16d427182c48577139c00241e78d2209fc18182bb066216fc24384c30d260ee41fe836b069607cc36283e10afa01d40f386668c270f642be85bb00ea0e3c3098681067e116420286c28d230a9431343d98b6a078c1ec8265057e1a4435546c5851a08c406f86928317062c0d546c3871e12921ecc5b504da0b241ec86c189c616ea1ecc38f07b1184e1c7867880ab015430946a180ea084a2a1c487094914c604e823e854b00ac06841e787160e4c1e585610aea150c22282ec83af079c0eb803a85470a9401c82a28a3714c42b6851a83c71a840f1858c88a7120c04f823e87eb113422b41e387ea078c2da81df0246098c181c4e30591078e2da81df03c616d41fa824704b20c0c15f83b7823615f2181c49b0662091c12c82930d56047c01582c9060615f4355811f09a10c0e1818453076e0bc409d41e38b6a077c1fa85b503c6098c15f80f90236047c087803b0c1e01f42be8075014d078e0f186aa8d7f01d433c46bd84c60afa1fac6a10b1a0fd41c2857d0d1701d433343f58b5616d434581df049a07cc08d826d057e0b2413f83f505df0bbc11846bb87920f1c2fc46b9866a0ce2345c3850b760f6634585aa86ff0dfc01a4109806a04241bfc5010ae614621aec09707b20d5e1ab846d06b90bbe03e80b483c7126c1988037023e078c01580cb06fe0edc177830b02751ade13682be8cab195401a45078ada141a35ac5bb0b7e1ace1e085b88d63093412c857a8d5f0c6419c46ad81e601a2345c24d03e61ab43458615067e0cec202845909491ab6255869d080a0842345c20f066a1a2c24f845e866b0cd4205409381260d6211ec23f047a0254312437b86fa0dec1aa46ab852a0a4c01d46a9816608e40c0429f853a0a7c01d46a786320b641a844d1804e0162267c4d108d6133a352c26d05911a8e23084c88d430e1413b869f885e12aa34ec4a908b20ce234dc31906a11a660f482c88d2f121c2544695863e0eec1a64693890e1312348c02b02320342272c57309ca0012347c1b1045d1a3612685ac89ef15c427b468b871e1a042558689841e1022343c46b08c210ec257460f84c6183a342c35b06ba0cb41ef46778cee084a341c2690435152e2a582ec8c2307cc11941c5848208fc0e286108693096403a80ac86830d0423383488d030e3c19d467f88b20cea33ec08300fe13aa33dc255043119e610a867788ba0cea33ac087046119ce16c841483ab078c0ea803a8a07021c05340f18a0600d2061c0f1018519c618c833a8cdf027412045458a8a0bb2336c09906b519ae08280a68cd30b3c3034667859e0cfa332c099047d198e03a833c8cc30b3c203465f892216fa25cc49308c6175425c865d887618b2057c0af0301151e2af84ed85da13b42a341c1805e06ba09fc1c1027e0632112c0990481086e10d84690449196e24381a68ca70e84329465980ea0862327c12503d2193a32bc03505221956283856d0a7903ae075805500751436002807909ca15cc286465386520d1a328c285055d076e0ed803a8c1b07bc306464f84da0b1a326c57509cd192e24384a68c93011402182b4882f105c203464781e20e041ef464586320d3a321c2e5008e0b8a320c0750c7f084c22e833c8c7b116c26244b5896a118c25c463b888a130231cc45b095118de2a182ec8c6b07f410f4633890208fa26bc4d70c630f5c23f84cc8c5f0e3c19f451784a20ada279c3b308ee0c9c1a144198a2e0bb4279854a834f0f0426241858342069c20c81848c5b124c24a82f28c5711dc2fb462984e21632313c299053600ea312c16f0075188e13985848c4309c413985968c3f0564111461d892212ba30dc47b043d1866243842f094d185e0b68203048118560f9824d0429183e0b7860f0526090e23782428c2706fc308c0e90075183e149823a8c1b076401d460b82ae0872304c43d0961181e18c833c8c0b077c0ad82690301180e0f081eb0b1d14a62ba85288c0311e410e45ff84d609b42cf45fd865601a22fdc47908f617222fcc03505da140c2ba85428bef0ecc25945f5864e0d6a076c201043d019e0768067014117ce1d984b68be30e0c07782a08bdf0eb42f6c39f05e517ae19383548a1700d4279850a8bd3053410841ad885e102209dc1af035a04ec0c645e7820a0ac22f2c31507fd178e13482c089d7001401a84e70aea140a274c00509d613a22f0c1f30425177e00282ed09d215c42a244f1800a13cc27845dd8092176e01a81d10a0215cc29541118242044401d45d98b6e0b3c19c45d7810e0d422eac3a3076a0bca044c08907860a0c1a7845d0461174e124824f0af1) (q (ReplayFast.packedGroup 6 0x264241826704821dc404e816d0166009400447f387c60ac23f8c3a307bd1fbe0e782b68bef11dc2fb470585121c12342c6850116018c10947ed887a12da310c6210b4e09d42c446298c5216723f5c2cf0d72199a3f4c0ff07d11f9e38187e30b4d1dc6058811903890276197809d00d2191c3b8412585ca190c0114113824a044c01d47e586c613ca11ec119007505de14f823c817305dc05c47e38b7a09cc2da47e189aa12ca3efc2fb05c50cb619683828fbb10d432a47db889a00ea2fbc4b90bed1f6606e80aa8faf06cc39247d582c609fc11d47d3892e0bca3e8c10501551f3e2b383ce8f3f1e7c2d9466b80ea095433541c983120722331c2cf0cc51f3612986748f97006c16b451f8a7609ea125c08704950016002851f02a51f2616c834c89d704bc27547c7805a033a3e2c51100f51f0e23c87bc8f830cac00447bf80fa0d4a3dec1fd0f7919962418664848b0ebc25a4175848a05d411f421f8aca087a3dec261043d1eee083850a8f730e3c167869c8f6f050c341478582ba1e122f5c3630bd51cb61e081a70e5a0fa23dac2730c951ece0ad86828f63056c12f821a8f5f073c2fc47ad849207cc142822e8f57096c15747a98aa607343d3c1cf01e118d612f8634843b097c10e423383f601fc11947a583e6092410847a384e61c7a3d0c06f05751e7e13985ac8c470ad408282af0c4615e2185c4b1061612ca3cec06d0ca51e6e0c381a88f3311cc3af4797885e1b0a3cac15b04351e4e13b86188f23070c0d4478f829a08623c6c1eb057d1e2e27083b48f1310d425a47878aca088a3c2c02d035d1e0e26281bd09811e0601a856e83df0b2416181ef0c4d1dfe185877e8e8711e437284b10e861dfe1d1877d886a0bca049c32f01251ca613987288e4f10b41c884aa8cf709cc33d82110e4e1db21bfc37f02151dee21f843705e51de624b849905e51c7e1c786968497092c2ad470984c61c22003c0070e3d1d5e1268756838310fc0e046f589161bd23afc4db0ebd011e23f80468cdb120c33642438906090a3b8c4830ee11dde27086908443057c110477585a21cfe0a8840a8e470e3c13987228e131cfc38486aa8ee70e1433343b5876a12d239fc2c10586076439f4771865e02741af476f861e041c1f6476d8ea61cba3b5c6190b091da616682d10bbd1d6e1e081a708b20d322e9c75b0ba615fa3b3c48709811c660a18718860b0d141a1830505ad111e143844709851d960af80088c1707fc3054763870a12ca3b0c2750c311d7e14c844d09951d761e284c484530f043228229034d174e2e9857a8eb71d6c3ae85ac8eb709543ad475d8b3e092c2bf475b8ba6166a3acc3d309321332337c2550561090e102866e8477090c11d475783e608420c5c43703151d5623d82228ea7122421384a68ea310bc3a7c14d081117d604c848306c617d23a6c385096910e621c858c8e97011432b4749836a06c42094747829213a23a2c14d03a11d0e1da843b096d1cfe08f873e838307840e0474184d6086a39fc10f00751cf608d86a4887311dc21c404787ae13642644043808e010c1f54641859e190239dc12f042110ae244842b094d1ce616c83528dcf07fc3734737820a0e3c1f4473588ba0d42353c0870d4d1cce04380aa8e630e2424584a88e5f12a425382ff07121512396c27f01f20afa395c2af056e1c1c14081070bf10eee1e183bb0bf11ca633d82110e4f01c42b9472581e213bc15d857300d6084a391c6390d411c8614382890bf11c7e0ae802d031b06bc0d4842103191a1602e808a88a709d415740f786ae0d6c342847501ee114a300c15b0c0113ee28084fb00511c6e246871a8e3b0b442b9471b891e17e238cc1cb03011c5e1d083428e2b123c260471385b2104231bc6370b191c2608f869888731c4431b84390e111c4625884b50e1f124c384c3a10e111c360af815700111c2e23a83428e130ec4179470785061c1607f82b08e0709cc2ce41ed82a208520edc1ed03b51c060f9828504611bfe0fe826104811bf618f83210bbd1bee101820500111be60fc81fb05751bde14284c48deb0e2c25446f3871e12a2378c31d06791bbe1dc86928c9b0ee41eb864c8ddb034c06f83e88dd70c7422f46e98896125c264454783ca078a1cac547072918ce14b86328dcf080400446e588f212ca14ac2c9052a0b0a371c10109dd0c060d181a1060200a2370c0fb05611b7e0c481aa8dbb0c4c1ff46db8c6e163a36cc07d047d1106220858885170a3414580f08daf07f412e821c8d9b037405345598d9a156236ac1b509851b4e1c383e88d9b0cec17d833c8ab313b42af839687971b3428082a50ab2158c1e583190c0e0cec17d83968da315841e546cf81f6037c05346cd86360dc419d46cb86320c740f3c1e7011d035e06a80d709890a5614a860c8d930c6c1c3833a8d8f0b24161829503a91b16143828909dd1ade1c3838d0a951ac6167840a8d2310f425a4681877a0f142fc465588760bca329c31d06751106220843905e519361ec85b88c6f12cc25a8493092a1104179461f890e1a4c15882af0952035c1b883cb0092142c2b3457583be1ada2b9c1f503ee13a22b8c30b060e0d1a2b6c3bd078213b4284845e8acb11a423a83468ab707cc118455783e608ba2aac4e9085a15122a0c4790c2514fe2a0853e8a77150429d45338a82) (ReplayFast.packedGroup 6 0x7dc109461f8df208c2305c7010562178430587a48a07121c2528445080e187c19b85028c3f1b54252840707160cdc2a986cf0da1177624384c3098e023c1f085dd055e06d430f45dd8d2e0e2c1c98487098e1a4c26182af05620f240da866b0bb91c6615b81010e411c5e15387e70d6f1adc2c646e3854e1f9c3d8858c81db03b410d45778af21ec42bb4559891a123c22c85588dab0e4c3b242258906089211ec0fb04791a860f986a08cff03ec371460b81a6092204dc09b017a01a211fc761047d162e128857a898f095c263859c8a2b0c643e444c7848e207a11fc7950b1503b638681fd012203b4230823e811f023c2dd423d820203c2047c08f09760a9c198826f0b39023e25d82a7066209bc358823d0f521e8c12d808f08f204140a1822303e20ac430584c70a2a0e34199871908bd182e08282b10cfe131e08285e7032e0ad2047c10502860ac415a81970cfe01b4039821b0f5a131c28a838d06661c5c26283c50daa192404780aa8a2b182c28a83ec8cff041415a80ad0c9219fc1c68717098a0f1436a467f8cfe182a3d7c015067d1eb612f85b28eaf096c2c2423d847a0e3c243881f048e1e8c08287570f53207c12f87fc8f4712ec15385ae8eaf1d5c305427d8286086a047c08f04f91e5e21384a48ecb10b4252475784ea179a305c7e90c1515662ac867e8db3097c36c471f88f21c6e31a87fc8c0307f412f86008a2b11643ff8716811f14dc28a84e9011e07e422f471989361c5a36ac7170daa176a38bc48d091e09f429d854a8da706e4209426f84de16d2365c33f07da0b8405646b585aa15ca335c42b0f5d0e5e274855d072d0b4e169833e8c172014261426f84de16ea2d7c0310af909be2db8257040e00c42be8105069201d400e85af044e0a143d6861504de0ad40b187188b5f095c03a866b0b5e1bdc10a81490c160a2436586628c17095c03a821502921bdc335866308b21d7436545af88ba198a2d0c48f077a13122c8c7070f521caa2c7c2510e0e10ac3d7872a849300442ad805d049100c601885be89d7051415d80f1020e073c28b424984920abc1588557009206c42754031806216ea2a4c14d0ead0ca623b83290e2d00c601885b4813b13c42a440318062027413584f388f6086c273860b0ec9027604e84f30b1e169c2cd82510fe61c0c2d3458f8062027427985ab0fc60cc4051858e89e7164440a803109e620322c8c031102a0d8c406458f83e6092410987ad0e021e9402e87f880630274018858f0b5e17042e486b504e609d42d086b70b211ad612887f28b1f00c404e858f0d6a1b4c40d87f68da71c6c36946b58b5a16cc3d1859b1032086c0ad858b04ea1c7a2c7c5c5090e1ad42ff859f0436056c3cb858e8fef20743ca87f6903b09ac3fb46d38da6207440fc21b02861ac240ec26b0da5206e3d185bc8e37092414287a30e36165a40cc26b0f46166a018c5b7006216d240bc445083d00c640880310b391fa61e287e8900b0ad41f681b5100900c640a8031101b131c2dc404d820e0ad402683ec8def01dc0f646f18b4217ee2fd86ed84d6203235bc26b0f2914ce40885a2811b01bc37840318696205440b808d02a209243d68701031e028c018806f063a0b3c19e408d84921eb4380834b03e6085403b806f031e028c018c285011a00cc01883c501fe1bb437b82b5091a074429986b6811b023428981650575205e40a858d0b6a09c40a687a4902b02742d548138b362046135880f88f2203610d80ed0e191c6e1388705055e0ac40e681cf09de03c4406838d07c61c6c262480d8cee01dc3d0880b8ae605141084809876611dc3ee84b6898f0f0412882850dee103e22d8459045e0d3420784c68fe7121c14286970fe61bda403c319063a0232329c06f0ca50d5e04b8356900b01342ed4803820e073c15a48018a2602323ddc0ff0f750b5e00c82d68fff0bd419c476780921d9a38fc5af0e3e16ca3fec2850b551fee182801b06891fe6008812f0a1902762df809d0b751fde2d3823d8e061c7a07bc3c104ce08f204ec09d04ce1fc424185b8813b099c04e80f70feb099c2dc87f1878208f616c823c8f7f116c108423d8f7e08f207bc09901ed1f562418099016e02d402981c48ecf01341f546d38b4e188438f46b58b8a1f8c38f46b3877a1b4a336c4750cd91a162a985690891027604e85be8c8f05540eb818083a7009408681d302ba05bc0c0409d813a16ea2fec2b1055e01240e6837e85cb0aec290816884831c3410d409d813a09040fe82670c360da2120c1fd048108f61a68459098a1f5420a409d813a16d2101c009021b0094101409d821a027411e86b3044e028c3f382e50b3a095c2de87050c961a5c3b3868505fe0e242228418821b043403e80990d6a0b9639c85b8821b0274133823d06d211dc1d98119021a08142fe80bd0c8d0436133811905ca02cc08686478c4a16e413f846d85b21d6a172c267003a0094004861708da0d1c16585b905b20b9208cc027023108f61b185b6840702cc086823c813b099c19883690906026430b82030fce1fc4102809c8233046405946258c4a08ea101c33106d202643238241040a080c3f8c00904ce009405980f90232043401d816f047609fc158877184ae1672323c0990906099c1208475040a080c1af80090c52191c012802d0166033c08687f08483))) (q (ReplayFast.packedGroup 6 0xb4c0a0820702b219c41c286290693135434842d380d20b4c154810101f6098403a8255042607cc32b833f837a1b4a169c5b900d2050432f827f067e11fc26a84cd09960ee41ee844b07d219543a6415982b2098403a825500d20b4a19fc27f00d2050432f84d70b7505660ac826086670a9c3f142d3856e06cc0ba874b069105660f981588547197c26a8742850f04b406842618282167426a80690cbe1d0a0a0c1410b7908fe386822283930eb42e74187871a0b4a0a0c069028216fa0acc07504aa084a0a0c15902821b542dd4141828216720acc15904e601d412a823e82eb035436641598282056413f81870932125c17984730902136411e81c90b460ee4322807d02e9061e0a08159090209fc26c8631099a061c2d1425f8dea177a0acc1410e06050415380a30ba605642cd8075047f084c22d86590c7e1014253415982820a9c05185d30d4216720a0c0690b7e05640a0848509361de42dd86f3066a03b20acc23f028209fc26c847308d61de412f85b902b2072211fc14104fe08fa12fc497093208f4179423f89b216ac3bc823d0b720f641dc81c8847b13641eb81c986260eb426783ff089a04420d1c111075a17920a0c069028216fa0acc3b90db219120a0c141090209fc0d185bb02b21cda0d1c14104fe120426c8631099a16e40c3c3b90a29058e26c84cd09960f6c3ed414182c616ac2dd8105071e0fb439b8141030716e418c86af05b6175a0a0c3b904fe11fc0a0416382c616ac0b5c6a70b71058e13f84d90c6105661dc8141899a1144269413182b6088a014c3930261003e0d281a3001e00a2098c433095502f60c18138811f0adc02280ac80db1bd425484ab0d3a122417e84ec80d301a404785bc80d301a412d806d056203ec1578049090e130c0da87610bb501b604780690b7a1a5c1c5839300da0a2412d842b0cd61c62036c08f0b7a01a434b839307160a1c144806d017a04043a985f880db023c2de80690d2e0e4c1c5848700da01cc19b83330ea6152c22f84f10262102a05ec06904b60adc05680450a01023e034825b011e02f4085c59d021619640a6858c817b01a412d871f055e023c158804901f60f840a081cd093608f405e80a500e611e430f86350b550506085858c818b1b1433f87ee817b15641e584c480d308fc0478069075e137c27240698b7a03b411f808f00d2056c0f080bd031617bc0a080c5039105060ad81c103c2062c17980bf03fe056c11180d108ca00ac01d818702d6050205ec0ed047e056c0e081e100d2096c243808f07c2086c12f87fd0b561a4c26180bd035e109421b85ef01a203e428140bd805a00ac00480c1017a00ec17984370dbd01a6076823f011e01a40ac81ff03c207040c585ef02c60bca0e4c79b0221058e10d822304be118c23387fd0dde0e0a034c48701da08fc12d808f09760cc4153815b03c2070410d825f0ffa16ac151869309860ee422182610dce0024111846308ce01a403e8231046a11740b1833f019a0e0c08881c905e50cfe1c285d884c307843e38785086e17ba122c2cf0cc2128c19f423f811e0c240a5c62902170ebc26f869081db163413a85bc80ef01dc0a5821881b716dc06d835d04c203b42be823f1022042c26f82450b1108fe0c788110c51036e11f80ed06ba0f8428d84c7055e0ac4024851901b6116c347837e8a3708fc07684c706ba0f8415880db0bf9098611f80ed0afa0d7413086b102861d04184426187c2098426382b10c16169c06d826b0bfa1e542cb4261898e0f8413045198092130c06b81b50a350986243863c847f03b4130857d06ba08fc0858812847f16cc15385dd0f3e166c135823e89cb1b9432e84b4866b056c0e042618afa0984076835d09ca042e26f84c7059e02340858661084a12d41c2833f0672083c19a410b87c2042a272c4df0f860ebc34885890c52131c2bb82ae82170abc158840b009205240a8814d09ca1464295810b006607422bbc66103321ac2130c57701da0d741f082610ed616f2130c2610b4e0c242ee476b898e121c139863d8c32130c15782b1036a012406b851b83a2146c085457781da16142bb82730bb915de2c2863d0ed615da076c5b70ffa03b41ae857d0f86167426f83af0f431a44371858c81db03b41aec4bb054e00c4047858081db03b418487fd0b6e03b4143828904fe15f42de859d090e1a5c37a84a70726109c2fc87a1007a16e404c826706ba18923d0c319059e19a422f820b08151b8e167867d829a102a076c0ed0ffa19f413a86e28cfb0a142c285c90b660986130881e81db1ff433e820704fe03b42bb467d850a1e8433e86190b6519962be86650b711e8630c85c88ccb07f413086648cfb207c130876a8a9b08bc118816702ca19f2280c289050e176a188c5010a9a0c4239ac0870e691d9616b83408e6b1cd433a4729897e104a1a6c371063e0d3200dc01b0011091621e8244860b0094182463d84ea15da06dc0d301ae116c11840d981b6036431e82308493052c124420d841e0832335c1cd0cd51c5e03b87a08d7f09d438b44eb84b21afa0bbc48102ed092613884ea841b0834124466b84ea19aa2c7c2750b1d19ee12a867a8ab3121c2ac472384aa1ca2076c26101d9026e102809a844309ac110470189221f8236ac2550e450d761b2835c86130a9c3f342d786120b5a368c06f0d9f) (q (ReplayFast.packedGroup 6 0x12fc39c4463829e0b4420541c38d5604ac14a40e9835e06ac02880e90385075e0eb8456822f045c095803a87f70c541fd43d7862a0f5c23141c3838600ea26ec02903ee117c030821289b30e74256c3a705e5108e12382570807203c2cd44018d4612c21ffc31307e10fce18a862680af0fdc02b83f284bb05b4259424f854e151a057c26d015d03ee12780fa81970974065429584c60a521fec49b0d7d0f8626d8422801b1384006436987c20da21b7c3e106dd04b61f0812c86db0f841b643df87c20f7a1fdc4010b750fe61ff85ba87ef0ff42dd43f387f616ea1f8c4030b75049e09385ba825704ac2dd4115822a16ea08bc1170b750f461e885ba873f0e7c2dd439d873a16ea1cdc39b0b7504a609485ba86c30d842dd43ef87f216ea1b2c3650b750f6e1f985ba87af0fdc2dd4315862a16ea1eac3f10b750f4e1ed85ba875f0f542dd43ad87a616ea1d5c3d70b750c4e18985ba874b0e942dd43a9875a16ea1d3c3ab0b750d9e26c85ba85bf0ea42dd411d823a16ea090c1210b750a1e1d785ba84df0fbc2dd417586ce16ea0b6c3a70b7504ee26f85ba824713742dd40c5824616ea006c4d509be0032005c48b001500c63a9816c801b00342da402f82ea1d72006c2df0b7a16fc2dd85af020a00c4272802f04e21c142f382b703660034062402f84de0ecc23b80310b1a18dc3f68493092a12b417981e1005e0ecc09d803700720a1a278c4bf07d100360828271056e073c006807110161c9216fc0310afa16ec2da803109ca09cc15282df0b7d139612c82570afd02be089816f015e183a0efc1df0bc5034e0f987a50426034c118421d83fa0872271c26909e5135e0de844889a71d7c01d44c784ee1522185c70109620c2c1d0877c881b066c20644b9884a1022242c47709c210f43bb870f096111f612b823c88d712e425842938e9a19e2132c26d03d6099416082930225118e35582c6871707ac39e42bd852e0e2a132c2650529083613682bd0c1a025411d40d381a6083206bc3c501ae0fa2219c70d0ea9108e2268299099d034e06982b087b3102400a840683db01c40f643cd800e036a122c075048a1902058c1130162183a1c6c0290a890e2e13181eb09b6138c240864f02261e640bb437f864e0d8c1a1437d88ee17ca006c257042607d410c8105014e02b415882b701ba011400687d686bb135430e433589160e24252432d83b20b02184c42f080d0be6014872285bf121c3b680290cf50b4e0ff81570ea90a9603586ce84bf1b4412f42a386e6117a061c381018509862288210847b09c43c7421f8f7e129a0e8c4cb0386108a0e0c3b90e71068e01081030155060e244879682fb0f041a9416d89560e442a2416b82da191a005c10507d2038412d82a50a7a158c277850f07da001c1e7816b04e60a4404380a70156002c03d832105be175a0b5c4ab09520be424485f8819711ec06586d682c711ec10f40ed81da16d20acc0df0ab5035606a87d882970bec20341418f02112207dc2830dc1039e0be861a8197139c38640a5840a14c2033c0670142039c06540698a8a122c397402982a21d1a003c15904b6001c0148069014a04140a585ba81e718042c640a580d2001c0148629029616742dd807509aa1a441c286ca80d301a415180078052001c0768309066a1de2039c3370815001e0148309000e1ec40764007805203b418485bd0b56063c0a0815b000e16ec082838f0e6e0ad402683ed077201b40c1807308fe029403e80f30446119c1af40f383e21532003c15b000e11bc2308222800f16ac07982a7000e03e42d5864d02b60cc405184d901f6058c169837d06fd001e2d580f302b6050415a81cb02d6042c0168791000d05ae2d580f30c9a056c153846702c713640e086e909920bcc2f7844d0be1042e373822281f7136413040f381e611fc0b540f38c9a136426640a5846a187c0d8852d03a101b61c786ca808f1354304402982b2096c02384330051011e1c68029040e0cc4085847c80530d741c680290b4a11e4235402980520e3402384790b39011e26c80470b7a0d7403480a3071603e407d806d0c8a0294334406d8dea0cc41dc83cd06fe158c1c2806c8053011c1c6802901e504460d882ae81e7168c23c85cc808f03cc1ae8047047a173c26a80750cee0e1432c814d0d221652079c04702c60f62023c23d02c60e34231846107ae136402384cd03461134079803b0c82169c08883af0bc908f60b1838d0662126c23e41a388ce11841af4163871a11e4014823d08c611840a0832d09b20f5c02381630dd2113418a8121034617b41ff423d871a11e41ae823d08d700a42e7423d871a118c15384d904790f2e12d82b082c7120414f8162871b096c1c684d5079510ce2dd810508650f2e1e5807500d20e3432f87630ced11460f985aa8867050433743d986ba16921e5c59d071a1354034865f0dca0e8c034865f06161df425842a181d20a821c6c5bd00530504157874900510e2e0a082b08053050415882af01f6040401485da86ff0dac1fe423d847a09861eb847f0992071c22582a1022203bc130423d88fe18c43ac823d0fa50cb62f385ce84c309842f7832d05e50d760a085e685a7132422582f304c30eb436e402980521bd433541418282056603485be828305041308255040e056408282a9021616ea0acc26100ea) (ReplayFast.packedGroup 6 0x4f20c0c2510e0d05fe2a984ed02fe15a42af81cf08920e643f485f8811310bc3b08275066a1d4c342403180460b3416c867308221a540dd8089085e163c13a84090062051c29180b88113008c16782cd05b2104434a8673037606942148409028e0b440c0819b01120f0c0cf855105760e64190876f01c607ec01a419f8376148407881690ede041c1288399056a1574115819f09d1022616c87c906a60c8415d82e504a20224116880301e106962a984ed0a9615a42af87bb08920e64278875a8337066c0cb8408830319cc16c841103761a5401182d1059a0b3c0c081cf034a04bc204842909da152c1dd855f0f76069a0d2c2d9082206ec34a803504a202242c880f105761be40cfc32101c500d616c8411037602e41728525064200d40ccc35101be1f220c0c67305b210440dd869500460b4416682cf02fe10a420e8409034a051c0c082e50642038c0318350830309440448517020e13ea0bfc55309da152c2b4855f0f7611241cc82b300731dbc39040238816101c0a1814d029e051c0cc819f085e10a42188039020a008c2a982bb0646039c05882d90d29039e1c38338816305fc073857b0162094432840e78de216f43f285328047041408380ff09ea03c4092802305b20ba41f2833f055e091c12880e7027a05fe00a8581043a15e2058c5850b0202c42c3413d880616ca073c339063a0c6c2ef40c3802a15f2033c1b902d100e62058407085e067c0cc82b70a2e0acc13f814f028e096c03382d90072053406140398eae00e42d940c384b6108c33280390af1019e05c812509f2149200cc5b7003213842fb40198032167c1d980670186003431540c38c5a0c1c00684b480cf11dc1d98507068e11c4404401988ee0ecc0bc813d0032039c3aa401988ee18d437682d3076611bc23a815d0402002400c836d019e019c061835e827b04f42da4179868e15941958432827b138409e84710926125417983b3096a11dc2b840fd8ee612d2041c0fd051a020a0bbc2f10fb905ce243864b084e10b4108869709ba0a8c2a240e38836117a06cc65305761c5c3d78614817b07cc308855701ba03c42778529057600a405e4083810603641e280e282e304ec12e416f83061294216854a82bf0d1c2b887cb04450576234870a82af1224245854482ab07ec375413d89c20972086c4db07c2045c1fc410988261d240dc87aa81b711240de81b50f5502e62088415037605a205bc2a505ca07d439d40958ce6025438940b188ee124426a830a815f046400a40a5877a123c35987830452035c084409980ca021c2a74091875e0fe2013c3ad073a0fe2012c027004a1bec0bb407387060bca00ac5b9012216e404c848304ce185c00485b90132099c08685b900e60d8c01c801501460a7406d85be80e7099c2dc87d50cda16e201cc5b904ce026411d816f0906029430b8202802b16e413384830132185c01c8009048605bc00a4039802e02bc2cf80b1090602641338025016602dc1b185c1017200dc01c816f038a18940f881bf0302050c3f58073042d02e61338099021902be05882670906026430b801703fa1bfc2fa816f0faa17041b28015001202bc3dc85c4802b099c1978014816302c400b85b4816302c405c80f307fa16f205cc2670906026430b86290122074c00440b1831e09d431488110b7902be23c8220812b06ec1724091840a099c112832f02de005200bc0af002e02640584017802e099c08d80ba802f005c19883690385005e04a817102f2099c05c8091027a005c05882bd0132172c2e387f102520b1c05d86ab07ae134209ec09502e2099c004813d044a171c15e81548123099c1028091048618cc2e381558b961fc40e140b9817205740af8009012a05540ab82bd0b3207642d4415f82ba02e42fa809502be002438685a302aa164c3c985cd09c21c220afc26701ee05ca0aec5f5012a099c0af82bd02e605742d187f10b51057604a82bd02ba05fc2cc81d984ca13843a885d082ff17d43fa4173825205d405d40b9812202c6133860f022602ca057c17f012b025414a81d9015d02560b9816f0162099c04a860d022608e415f40b1816205cc0b7811304ce02e20b9c267041a02bc0c080270d560afa058c1730162099c15f86ab004e1aa20b9c173041901a62548391094e109c03484dd0e5d0456093811500750bf61c782fc8543001c19880db0cbd0a7e003833101b5097623b825c838f118426484cd053e071c150451f88c2133228dc1cf039a13ba28cc1b10bb5145623b80da8a070dac1fb417d8a3e152a020c04105b219cc116817c8a0308a408483e889cf09b43c6440f85b60f9a0ecc1d9022508a628083e8834f0e641f44041808209342ce81a709ce0104129840e834f069c114804089cf121c2de440f902215f20d3c1a7008209342ce41a7834e0104129840f0082091c273440f8b02196c2fd41a7808209442da870d0d0501061e0840f034d00fe01f804107d5140602583e6858f1b0409482c68387098c0f581c30d820b020e1c6c1038501a610f84270422102c38e8068843b11ec10e43d78d820f5a08cc2d9059e145434d86730822190c06f81bb082e050204dc4310852051c2ef40158122046404d803a80270054009821885fb1b4437a84a90d3a12ac31c848905fa0e3410844e588ee05b425741db83b6115a26fc7350822)))) (q (q (ReplayFast.packedGroup 6 0xfcc106403f83a21362013c04b004e04ec01f4027809612440de813b01d6015c08b807301d604ec0258057022e009c0e884ac81d7074426c804b062a189c248813b06ba083423083d309a501ce08683f107560daa02bc1dd07e9012e248813b00e603bc0de813d074e0c4c34383ff00ae03ac02583ab0886045425d81c70b8204642e141c78e2602e209ec1d1027a0bca025c44d0096115a02bc0ef00e6124409d8056827b03bc039849102760eb41ce805787ee015c0e3835c81df10ec212807303a20bcc19480e38cc216da039c073075a1f74039826f01c501ce0e884910276076c189831507b6083409e84c9089e11341ae803b08ce03bc039420d892213342678461089e18720edc4910276076c12e85b683b7074424d81db073a02c20edc13b0b6a001c2be811d07f10746248813b089610d40e8840080670b3c01941d1886a112c09d83d303b60f4c21a849102760f5418a835d0076119423081d081d704ec21d83a708ae0ffc343804b01d508161658136840709c400c41f784ea1a7a0f8c15b043907be20384ab03cb0bec1ca408f8cfe023a0f1c34d072a0bdc3ef41bd89aa1392036c06d01f206a205ec31303a9010e06b825903c616841de8043037a021411482bb0606059405e41e38a8a15cc06b8553010a0e34275856c83c30d143fd82d7033d077e13b83b7031d07660cc847908d5075e1f883f907a20daa06fc0df079d042612c864081b70a9417c80b78eda1c9c0ab4067802a16c2030c54f0a89017e0308508809305240a881f70ae60aec297856b0a42017c15782b10e9201243a2405f89ae019c209401384e61d4c3d2840908160864108842d002607d402f857304be15ac28680db021202dc20941c5838a088c0b087c083ab075c2c640e981d216320e9c4850b1907260ef858c831f093c2c6416b82d61632076c18f01d90716309858c826304c42c64047808e16320dfc3490b1906ee0c7862083731dec2c6418b831616320c6c18d0b1906d62ba858c835f07542c641ab8eee16320d4c1e30b19069e2a0858c834b18142c6402b805616320c4c1890b1900b6016858c834306ac2c6419f835e16320cec4370b19066e21f858c833310f42c6416182c216320c9c1e10b19056e0ad858c832309f41c786b90c5d06163d9858c80db096403a806c82f30e1406c415981c205620b6c1a90b1905a600a85ac82c70c6c20c8806828f1aac1604141829a12e209ec4610e0104de1c28340826b121c223411382da038e09d84b481871a442c640b98b06001c2e340b185e60e9c0e440898a9614fc14740858f0608a407840638d8e1632027c1e50b19012e0df84ca807f09b40f7811305320cb201cc02105ce012c055403388c6102c16c86430ce60b6420881bb028e003c16c8411080e0b8c20b84310dfa0664188403185b21f241a9831f010a17e2011c331079a0462007c02305960b3c018800f039a0cfc01c810500660b4401f80e3055e09c40448015009e059c11a822f00c61be440040898b0a16042bc83b308ee05e2027c57b027a09ac2cd403f80460b2c1678031001e073419f8039020a114c06182510b5500e615a82b304ea038a007c03100460b3416782cb001e104420982db05ba00fc290817f07da00e4044839901c6157c27684290812051c0b480b10336067405c804f033e03c2058c17f0a2e1c1c3d34089885e10242c7814702d100fe011800f08220b7416d841300620b4416682cf0596022409b85250a46149c01f845f026a0aec0fb80630162152c01c80ff020e13ba01cc03907d902c6214841f0812064c0c88143085602c407187d0807f0504192855300c20194214841f08fa10240c98191028610ac058803f0fa104de01182cf059a00c4007841105b6022420982d1026e117c0a085530a0a10a420f80030e9e10240c9819102d2050c21580b1020a145a044c5510112154c244848d07320fb41f380ff0f761f3a0a0c37706e60f9a09bc1350df205a2044c37906ea0f9a021c3bd0e29003e01182cd011200c416882cf0596003c17580e3008603fc083810502fe050427d8529077a123c26282a9055604dc0a1814d016104de0c281a1026e04cc22f841506e6103a021c02300860ad40cd82b081c7091c128825704b604f400a85850b0215e41d9816281730acc15a8271007d010e02182eb01c6148c0d28141097e12f414283e907d60dcc16d845f082a04d405c41a5877e067c1f483eb06ea0dcc16d845f026a1052071c56b0d8a1122021c76f061e00e61b883ea801f008c166808900620b3c0078271033600fc021855309da15a40bf855f08920ad41cc80388087008c1678031059a02240078271007e066c1688429088a10240a3819d01c614842b0817f056a067c07883cf0085067e070828307d60b6c05c417f81fe041c07840e3888a154415d83990ede05fc15480ff0f7613bc2b38523079e038c1f3417f87d20ad4070850b0f9d00fe1238251033d003e01182cd01120b3c0bf842900460b3c166808902fe1074222803105a21d3c2048147007e13f42a883990ede003c0d380ff030206941f441a78ede0aec222850b09de159c29183cf07d20f9c15682ab01c70b6c05c86f90c3e0194071403f8a4215840d383cf01e200fc0e7810700870c3c021804e834f03fc0c080b905b60fac0d2c0e10562091c0cfc25b0186) (q (ReplayFast.packedGroup 6 0x4a41ab401b856e1d9c2ed400b825a07f400d8385020a00dc0228141054e03b412d82b70562073c0e687fd0b7a002c25440458226006a01bc12d0036001c2db847308d2011424d83b1074200dc1798177011e12c2022c12d03fe0804004816100360e1402285bd094a10940168193033d02ae09f816c808b04b40fe825b008a006c2d585bd08b204141c280070b6e121c244848b093e0b7c20383ed07d20bd417082db0aa602ac2eb856101bd011600d8105000e16dc096838503fa096c239846f029e09fc3fe82b7036616f4254848b0b5603ec022839b074a0bcc01a80ff0275053e00d83cb020b001c2db810505bd050600382df0b6d006e0a0812d003600dc04785bc8037001c2db856505960c2400d41418282006e09680070b6e07fc100856505ae006c1658193034a067a0a0c141000e16dc2b282cb061216f20a0c46908e612ca022c7530e4e154c2fc85610ece011439983ce825b004c2ce4113800e0ecc2db40b58b86004c2d1407d8236139c00b85b303e609b413f823100fa02d405886b1008217241b185cc81cb0b7c1b080c501a31d9406840bf8b7a00dc05f859c81c306f40a740bf81de02fc0a6800d08ee0ecc0708141095d03860778471068e0b2c205408b88ee1c4201bc0ef006e091c27940378b7a06fc0778037076611ec08980cf04ba06dc1a3834305ae022a067c47308e20382045c3ef01a100de07783b308f60a9c045857d0bce041415a81cb08da16e4193834705960b5c06880cf01ca04b401b8197034e056c0c64197832e1032045c47b0f7a022c2d580410b7106fe077847b0e35026e16f809a837b0b5c06841b788ea0cac11f41b185be069416785b6834b1094203413d819a039c09e419d8d8207ac06282c8822b045c08a803a82f31dc4346417180e2162c2bf415f8e9a1faa0aec04b0b89056601580d0829f0b7c1a0413f8842067a07ac35b01ea04fa090c121073e0fe20a2c19d03a904fe25d83de827b13242df413b899616fa09ac4cf0b7d04a61e985be8247048c2df4117853616fa08ac2990b7d04461ee85be821b0a5c2df4107889a16fa07fc44b0b7d03c626d85be81d712642df40e9892e16fa073c47f0b7d021606b808481a7094406940e188f6057a06cc31b01cd035624384c28183096412240a182b6028202ac05501d102ce02387a4811711ec1bf407184b6094c2d64027875a16fa009c013054e01c401385bc80e3011c0458255047a01c408282a50cde053407580d501c20fac170867c8117004c00385b7017e16f2023c333008e01dc2be8007018101de2db80070af9011e051833304e2081c02385d500ee16fc28a800d0c6d01de199820704e2011c2ea81be808f124c0bb837d009600962ce8077029a01dc01285b70b3a011c3b8808b0b560fa407f8653045202cc2ab8281005213ba059c0ff016604bc06c817f05020442059c007041e0aa419d85570ab6201c09780d90a25022e04580c280ef00942ce80c3008e1dc403b85ab0f4a16dc04583e90552155c0b280d902ce05fa045c5b7021a045a03bc27104c100962db859d0186045c0238771000e15f403b838507d203e413380150c8a01f401280b280ef16dc03b808a81bb1b2410a840b0d6a1512045c1bf022d01de2db80070afa09c403b80ff05620374078407784e21b4403b80070afa089c07581450576144c04580f18c8a0052075c271042207d42b982bb09fe146c15b82af020e05fc0db8300818703ac2de404781d616f43b8859d077216dc1508117008e120400686e9099a09fc2ea80c304e201dc2f482b1055e15cc07f851a808f16743b885b7022e04541dc85ab02b203c42ab8281008d03c608b83b902b2059c023c04701e2045c25d831b06320c741e782490ac205e40df40f182b2045c1dc80f10bc20cec138810d870a06fa078c00d022e0a8403782490219011e0f9800d05421e9410a8271008e06fc2308385099a1c5c13f804d01e1045e14f85be822b16dc15083b9022a09c4006810c822b07d42db82a1077208440a2812f0b5608bc13f800d0a3e011a086c199037e100422585d481d71c0c2db877105fa167206dc22f036205fa047c4d50b7d01260ad821a806b0d9c2df40138026095413980da802703ac13982550ea6001c22d81f503e618e4253842d00920e541b880130d260a2412a8273026a086403882a505f21c9433f82b7008a02ac01a81e680930954139845b094e18e40fa8753054a054410582f90aaa0dc402485bf026a1a4c04786c4809309cc0f9875309760122075c27304aa1d4c1528007042207b4075848b03de05242aa40eb8ea612a4253842d05460e52066c3ab0b7d006603a80188183080c05fc00d087102c60f586c1007d0286027816c813711ec1a1815d0389025605181de81230694027813f02d9012e09d804b073a125401384b308ce118406284b5012203ac0eb831508aa03341628381017e0304355850301420d7a048c027025209b4013804b073a04ec25a82c90c1a1154048403585b219cc04a8035010200e2013c13b0096125412e813b00960e7401385bf013602c4077c3cd0b6d03ae025849502e102c62cf87a10b81026e09d804b073a12543724073829e026a025c04b02760a1c3c4405780ea0a4a025c6550276126c05884b4807f04a43524027804e00fc1d687dc807f00fc025813b021a) (ReplayFast.packedGroup 6 0x5401e805302e2008c001857d0662001c0108013001600a400080b480470d84003809b009100862e180230b59000600184870b3e1dc422382d90e2611140f18543095210b401084bf078e011427681010c9200e43218511015a020400087688043000c389844505b2121c22386930f9200c41548321063e008432184ed015a0b443e2404980921672029c015000e0124028c1f10b3901262be80130b690056058801500361672011c08705b2137a00ac03d0afa005400186c1000e0b7c01180c504fe1a4c12583b907ee0d842dc403d800602fc0ae80b1000e06140e1804b0b4e16142d9800303e603942e6808705b21c4c3e684bf06a500de2db8005800e00dc013838f0006121c0778005007a001c027806d0af9001601b8027071e000c2438007014609b400b8049059e1fac3618191084e10b42cd80d70cce0ce406c8155002211740b18553000a02140978729046d01261c78003012a1a5a01bc027071e000c24380ef000e180c01b857d00da00f616787b901b205bc29d8278806f001c01b859f0bfe012201bc49b0fc61ee2013c0270b6d00d61bd80f506a9009e00180ef006e001c01e8051000e06640d584e102be07640a1878b0c5a009c1d1807b006901460c285a6807b001c30185c50b3e06640ad84790077067c016810a806f000c0778007006e0b3c06c808d007a0dbc02885ab04c6018c006858500ea042433186070d62061c01d83170b9a0e34241844506aa0ee42604051800e17142be8199001a01d407e403d859e1984212803d002e16aa01ec5c502d200343a686ae8077001c001848d02f900de003800301de09340f986f7059e1ac40468149006e13a429b857d04f6042201bc0070b6a00dc00685bc80670a2c349401b84d20672003c0070066006c3db81ac8067006c24d800301da186200dc007003600cc01d84e30b9100ee27085b7076618ac06784b48067001c00d87b70d61006e00180bf0b690066270838a801f019405340078b3a1d44003800e802b070c2d5400f809616f2003c007029a00640078409084a16f42708014801f053420484310852003c2c2825900ea0372007c4e1001e15f200cc003017e17142be8409001a10940078015811616da003c007002e11442d580b1049a028c00180bf029a00542f4820300f900560a68003081600542048429086207cc30a854900de0cdc0ca80a50066177a003c003017e171402586e30b6e11dc1d9837f0b86010407b85ac80070064028859d0032001c00d800300a6006400380f1007a03e4087811f057200ec083813507720fac1868263023e043c01d8107009e03c422b819b028a0ae409a82590b560bcc08880e10b7100f602780f104b20b1413f810d022a16ac228803d03da1532029c019000e006c2be826d000d006e078804f0035014600380f102b6013c13481c90592045402a805100a602842108090806f013c39e403588820ed417940198032001c0788269003607a43068115021e0b0a00dc2c10592047c08a40198036000c0038035003215e401b84e10bee16dc212874d0f3a1ac416780d900e500de27085f701c5006627082a7029a15f412c800f0406006410c4035800e03c41c5403382ca04e2012c409080e050c1658786801f0964204842500ad001e0018007001e16d200dc59d0ea216f2003c003000e16d404780fb0cbe009c23b8024802b0b5439f40078b6a005400980070b6e002c01a40158b7a16d40018037002a091c0248770802b15f435b801b0b3a00ac3b7842d084e011c31c82110eea101401980b709ee04942d582d9002900ce02387310302037c14085f8803715f435b833100b216740238407059604dc1b18753008e129c22d821308b2087c0a88391066a15142a5850f0a7e006c03c805d00ce0d3c1f183c3056e0ac40d9829080370cd4176856f09da158c2a9804703e61cac0c080d3006606cc26b801b0e260f3a02cc703095500de06186b70af900ce15580da8057128c24e8068804f12c43bf84b28007012c0014023809e00ca001c5bd0006008c0f581230065000e0138023022a04ac08b860d02460c5400183f9024203fc1d482f2804f008c08a8123020a008c134810d004e045409581170c1a00ac2d584c70b3900ae015815907aa0ea402c817b01560bca019c0c50589008e02585bd0066008c2da8037066209d421784a7091607dc21581e5061100de0058013006b00a42ce40338afa031c011402988f604c2011c04b0b6a01dc01185b70b6a00cc074834b002a039c1b280cd012600a41358240806716d407480330b9900a62d9859d03761522011c5b50b6e001c2be85b5004600d41b280cd012e00a40838037007500a609383fa804716dc01181190171008e2db80af0052008c2e640298d6e1dc42ce80470da21d4c37a8029085a04642d8838d016500a636884090956129c014839302ad03a6217866081c307cc33a808704fe070409a40bd8412128422f409781c20d9406680e7027a11c4075835903720bcc04b80bc81c303a407f813c818f047406340c9809e1af2063c2df02ea038203dc04f08ce11a40c581a1033e062406480c7005600b401d82c50d5a0022001c3f90362115a000c001000601ea031c063021e047c0d78146820b04ac34c40fb811e076206fc0470aae1464157404587920f1c35d850b085a052c0b7403786ca))) (q (q (ReplayFast.packedGroup 5 0xa42cd82850022111406a40198012005400180050b6e167c23d8543070a009200bc009002a10940018487000200142db8007003215f400b820702f2008c34b80470f3e180c02081f30b86117c19383630eea035c00d833f0a020ee42f5846103c1006e0018001008200142ab855b0b420594032809c802f000c00480190afa00542168427090e000400380170d6e1dc42cd82850d26168422386810aa605fc15884a3009900660048015084e000c2438001000a16dc00380a300e2004c00b8447001600a42cd82850022020c311804d0bb5005e0048425000a16dc003859f0c0611ec0ad803a802b000c05f85c48027004c00d85ac8013002424d8001000e074c01340098b7a00142db80150042000c0008017090e0a9c113800f094a10b42128183000e09640278263003e1cb42a285530b720214193848307721dd400c857300b601ac22f821500ca050c054819f06be0074016809f02d60022007c0030002096424383890722008c253840907b21a240a480bd005e003c26086930f061114044402380560002007c001000600141e083e3001e0272010c0150196167200fc001000e000c1de85a107d209fc07c80c8802b16f42d5801700420a9c00f80110029007e0018487000e109c3a98445102e10241ec84130266054c13c851d0a71004600083910712000c1298041090e001427685450aa6008c018845f03f207ec27482d1003e004420540318132017c05340238002000c08183e30065004600880ac8043005c15385ab0037000c0008259090e0014020808303e607b422f817300360e241c8802b08121a240a4809d00fe08cc05381a302ce0f8c31d85f8803707cc00184870002117c12c81ed0106150c0c18019085a01fc11983230346059c2fc40198006000424380070a86060c2168042802f15f400b8007000a006c00c81d30b01006600c801b8afa006c00180070002046c0c285ab0082008c010824d03e6173413681b506c609fc177402382360004001826d0b460d8c19380bb060a034423080348043000c24380010236010412681f308be008406883630b71008600380010006010408d8005070a150c0c1842d036a09fc11885a100ca018200dc0370001005600184870002001c2548543030609e421685390a6a13b41de8084800b0cc40028001802a00042db40158006008400d800101de00542cf80070c0606a408e80c10af90086001800101de057400ac015018a001c00d818f0b390056003801b002a013c360803f0afa1a2c00386c1009e00fc2be80750cc20bfc16786b1067a05240a8831b063a0e5a00dc01b0002000c07785b4802b012c2d34001818e) (ReplayFast.packedGroup 2 0x1a5a009c0090b69004600580050b6e001c028400b800a00242db80070006002c24d83b308ee02fc36d800d0332167c25b84730051002e00b8009002a000400180050b6e002c00987b50a8615f42d680410b86101c1b182048017001c005857d0d6e1672005c0170032002400a8003000a16dc003800b0a86)) (q (ReplayFast.packedGroup 1 0x240018015002600443da80110026000c00480150016089c000800f01ee05a2007c0030afa003c2a140138012005400880130002095c00180470056) (ReplayFast.packedGroup 0 0x1400485b7000e000c005800109360ecc23b80bf0db60034079859e8003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287636 : (runProg 6 (evenMask 217) (s2287636,get4 s2287636 0) p2287636).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h29 h44 h56 h58 h59 h60 h64 h74 h84 h93 h94 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3907 u29 29) u93 93)
  have u67 := (R (R Z3908 u29 29) u93 93)
  have u78 := (R (R (R Z3964 u14 14) u29 29) u93 93)
  have u33 := (R (R Z4051 u29 29) u93 93)
  have u97 := (R (R Z4052 u29 29) u93 93)
  have u39 := (R (R Z4054 u29 29) u93 93)
  have u103 := (R (R Z4055 u29 29) u93 93)
  have u120 := (R (R (R Z4061 u29 29) u56 56) u93 93)
  have u115 := (R u120 (R u116 (R u84 Z2680 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2686 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2692 84) 116) 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u36 := (R (R (R Z4053 u29 29) u93 93) u100 100)
  have u50 := (R (R (R Z4059 u29 29) u93 93) u114 114)
  have u51 := (R (R (R Z4060 u29 29) u93 93) u115 115)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2287636 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z1271 121),Z2486,(R u1 Z6 1)⟩,⟨Z497,Z1558,(R u121 Z3038 121),Z497⟩,⟨Z775,(R u37 Z1915 37),Z3382,Z775⟩,⟨(R u84 Z1017 84),(R u101 Z2317 101),Z3951,(R u84 Z1017 84)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1338 u74 74),(R u101 Z2736 101),(R u36 Z159 36)⟩,⟨(R Z540 u67 67),(R Z1600 u93 93),Z3168,(R Z540 u67 67)⟩,⟨(R u78 Z799 78),(R u57 Z2080 57),Z3500,(R u78 Z799 78)⟩,⟨(R Z1097 u150 150),Z2361,Z4025,(R Z1097 u150 150)⟩⟩,⟨⟨(R u7 Z338 7),Z1391,Z2799,(R u7 Z338 7)⟩,⟨(R u78 Z632 78),(R Z1654 u94 94),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u78 Z632 78)⟩,⟨Z859,(R Z2165 u74 74),Z3613,Z859⟩,⟨(R u71 Z1167 71),Z2388,Z4070,(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z396 1),Z1423,(R u121 Z2930 121),(R u1 Z396 1)⟩,⟨(R u7 Z725 7),(R u36 Z1831 36),(R u120 Z3305 120),(R u7 Z725 7)⟩,⟨Z907,Z2250,Z3752,Z907⟩,⟨(R u120 (R u84 Z1221 84) 120),Z2435,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1293,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z512,Z1563,(R u57 Z3110 57),Z512⟩,⟨(R Z779 u14 14),(R u101 Z1938 101),Z3388,(R Z779 u14 14)⟩,⟨Z1053,Z2332,Z3999,Z1053⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1347,(R u50 Z2760 50),(R (R Z269 u5 5) u14 14)⟩,⟨(R (R Z570 u44 44) u140 140),Z1609,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z570 u44 44) u140 140)⟩,⟨Z803,(R u121 Z2096 121),Z3519,Z803⟩,⟨(R Z1123 u94 94),(R u78 Z2368 78),Z4033,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z342 7),Z1395,(R (R Z2830 u39 39) u56 56),(R u7 Z342 7)⟩,⟨(R u78 Z693 78),(R Z1658 u94 94),Z3258,(R u78 Z693 78)⟩,⟨(R u50 Z873 50),(R Z2169 u74 74),Z3668,(R u50 Z873 50)⟩,⟨Z1177,Z2401,Z4138,Z1177⟩⟩,⟨⟨(R Z436 u74 74),(R u84 Z1431 84),(R u121 Z2934 121),(R Z436 u74 74)⟩,⟨(R u71 Z739 71),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z3321,(R u71 Z739 71)⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2270 u100 100) u124 124),Z3820,(R (R Z938 u3 3) u20 20)⟩,⟨(R u84 Z1225 84),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u84 Z1225 84),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1310 u58 58) u154 154),(R (R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59) u179 179),(R u1 Z43 1)⟩,⟨Z522,(R Z1579 u29 29),(R u121 Z3132 121),Z522⟩,⟨(R u78 Z788 78),(R (R Z2035 u39 39) u56 56),Z3417,(R u78 Z788 78)⟩,⟨Z1077,Z2343,Z4008,Z1077⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1364 u59 59) u155 155),(R u50 Z2772 50),(R u7 Z304 7)⟩,⟨Z579,(R (R Z1629 u64 64) u160 160),(R Z3206 u94 94),Z579⟩,⟨(R u1 Z819 1),Z2117,Z3548,(R u1 Z819 1)⟩,⟨(R u7 Z1135 7),Z2372,Z4042,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z362 71),(R u60 Z1401 60),(R u120 (R u116 Z2890 116) 120),(R u71 Z362 71)⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),(R u50 (R u36 Z1728 36) 50),Z3262,(R (R u78 (R Z704 u74 74) 78) u94 94)⟩,⟨(R u50 Z884 50),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3701,(R u50 Z884 50)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2409,Z4167,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z454,Z1511,(R u121 Z2940 121),Z454⟩,⟨(R u71 Z746 71),(R u101 Z1901 101),Z3327,(R u71 Z746 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u37 Z2278 37),Z3854,(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1235,Z2463,Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1314 u58 58) u154 154),(R u37 Z2710 37),(R u65 Z68 65)⟩,⟨Z529,Z1588,(R u121 Z3143 121),Z529⟩,⟨(R u78 Z795 78),(R u57 Z2067 57),Z3469,(R u78 Z795 78)⟩,⟨Z1089,(R Z2354 u14 14),Z4016,Z1089⟩⟩,⟨⟨(R u71 Z330 71),Z1384,Z2788,(R u71 Z330 71)⟩,⟨Z597,Z1638,(R Z3210 u94 94),Z597⟩,⟨(R (R Z833 u49 49) u145 145),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3602,(R (R Z833 u49 49) u145 145)⟩,⟨(R u7 Z1146 7),Z2382,(R (R Z4057 u29 29) u93 93),(R u7 Z1146 7)⟩⟩,⟨⟨Z386,(R u60 Z1410 60),(R u57 Z2924 57),Z386⟩,⟨(R u7 Z716 7),(R u51 (R u36 Z1773 36) 51),(R u120 Z3298 120),(R u7 Z716 7)⟩,⟨Z895,Z2219,Z3742,Z895⟩,⟨(R u84 Z1213 84),Z2415,(R u84 Z1213 84),(R u84 Z1213 84)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z1521 u14 14) u29 29),(R u121 Z2979 121),(R Z462 u14 14)⟩,⟨Z758,(R u37 Z1908 37),Z3357,Z758⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u37 Z2290 37),Z3942,(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u57 Z1250 57),Z2480,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z1276 121),Z2487,(R u1 Z15 1)⟩,⟨Z499,Z1559,(R u121 Z3041 121),Z499⟩,⟨Z776,(R u101 Z1933 101),Z3384,Z776⟩,⟨(R (R Z1047 u5 5) u29 29),Z2325,Z3952,(R (R Z1047 u5 5) u29 29)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R (R Z1339 u74 74) u94 94),Z2748,(R (R Z162 u3 3) u20 20)⟩,⟨Z546,(R Z1601 u93 93),Z3178,Z546⟩,⟨(R u78 Z800 78),(R u57 Z2083 57),Z3501,(R u78 Z800 78)⟩,⟨(R Z1098 u150 150),(R u78 Z2365 78),Z4026,(R Z1098 u150 150)⟩⟩,⟨⟨(R u7 Z339 7),Z1392,Z2806,(R u7 Z339 7)⟩,⟨(R (R Z651 u69 69) u93 93),(R Z1655 u94 94),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z651 u69 69) u93 93)⟩,⟨Z864,(R Z2166 u74 74),Z3663,Z864⟩,⟨(R u71 Z1169 71),Z2389,Z4071,(R u71 Z1169 71)⟩⟩,⟨⟨(R u1 Z401 1),(R u84 Z1425 84),(R u121 Z2931 121),(R u1 Z401 1)⟩,⟨(R Z728 u143 143),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),(R u120 Z3310 120),(R Z728 u143 143)⟩,⟨Z917,Z2253,Z3754,Z917⟩,⟨Z1222,Z2439,Z1222,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1296,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),(R u1 Z37 1)⟩,⟨(R Z514 u3 3),Z1571,(R u57 Z3111 57),(R Z514 u3 3)⟩,⟨(R Z780 u14 14),(R u101 Z1939 101),Z3390,(R Z780 u14 14)⟩,⟨Z1056,Z2335,Z4000,Z1056⟩⟩,⟨⟨(R u78 Z287 78),Z1352,Z2762,(R u78 Z287 78)⟩,⟨(R (R Z571 u44 44) u140 140),Z1614,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z571 u44 44) u140 140)⟩,⟨Z804,(R u121 Z2100 121),Z3545,Z804⟩,⟨(R Z1124 u94 94),Z2369,(R (R Z4034 u29 29) u93 93),(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z343 7),Z1397,(R u120 Z2834 120),(R u7 Z343 7)⟩,⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z1712,Z3259,(R (R u78 (R Z699 u74 74) 78) u94 94)⟩,⟨Z881,Z2170,Z3670,Z881⟩,⟨Z1182,(R Z2404 u39 39),Z4139,Z1182⟩⟩,⟨⟨Z443,(R u84 Z1434 84),(R u121 Z2935 121),Z443⟩,⟨(R u71 Z740 71),(R u37 Z1885 37),Z3322,(R u71 Z740 71)⟩,⟨(R u84 Z944 84),(R (R Z2273 u100 100) u124 124),Z3821,(R u84 Z944 84)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R (R Z2460 u44 44) u64 64) u176 176),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1311 u58 58) u154 154),(R (R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59) u179 179),(R u1 Z44 1)⟩,⟨Z523,Z1584,(R u121 Z3136 121),Z523⟩,⟨Z790,(R u120 Z2051 120),Z3424,Z790⟩,⟨Z1081,Z2346,Z4009,Z1081⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1365 u59 59) u155 155),Z2773,(R u7 Z314 7)⟩,⟨(R Z593 u74 74),(R (R Z1630 u64 64) u160 160),(R Z3207 u94 94),(R Z593 u74 74)⟩,⟨(R u1 Z823 1),Z2124,Z3551,(R u1 Z823 1)⟩,⟨(R u7 Z1137 7),(R u78 Z2374 78),Z4048,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z365 71),(R u60 Z1404 60),(R u120 Z2899 120),(R u71 Z365 71)⟩,⟨(R u7 Z710 7),(R u50 Z1729 50),Z3263,(R u7 Z710 7)⟩,⟨(R Z885 u20 20),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3703,(R Z885 u20 20)⟩,⟨(R u84 Z1209 84),Z2411,(R u84 Z1209 84),(R u84 Z1209 84)⟩⟩,⟨⟨Z455,Z1513,(R u121 Z2941 121),Z455⟩,⟨(R u71 Z748 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3328,(R u71 Z748 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u37 Z2281 37),Z3866,(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u57 Z1239 57),Z2472,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1335 u74 74) u94 94),(R u37 Z2714 37),(R u65 Z71 65)⟩,⟨Z531,Z1589,Z3158,Z531⟩,⟨(R u78 Z796 78),(R u57 Z2070 57),Z3472,(R u78 Z796 78)⟩,⟨Z1091,Z2356,Z4017,Z1091⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1388,(R u120 Z2793 120),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z598 u74 74),Z1639,Z3211,(R Z598 u74 74)⟩,⟨(R u65 Z843 65),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3604,(R u65 Z843 65)⟩,⟨(R u7 Z1148 7),Z2383,(R (R Z4058 u29 29) u93 93),(R u7 Z1148 7)⟩⟩,⟨⟨Z387,(R u60 Z1413 60),(R u57 Z2925 57),Z387⟩,⟨(R u7 Z720 7),(R u36 Z1819 36),(R u120 Z3299 120),(R u7 Z720 7)⟩,⟨(R u84 Z901 84),(R Z2220 u99 99),Z3743,(R u84 Z901 84)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2418,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z1524 u14 14) u29 29),(R u121 Z2982 121),(R Z465 u14 14)⟩,⟨Z764,(R u37 Z1910 37),Z3372,Z764⟩,⟨(R u84 Z1010 84),(R u101 Z2304 101),Z3943,(R u84 Z1010 84)⟩,⟨(R u57 Z1251 57),Z2482,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z1277 121),(R u50 Z2560 50),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z500,Z1560,Z3105,Z500⟩,⟨Z777,(R u101 Z1936 101),Z3385,Z777⟩,⟨(R (R Z1049 u5 5) u29 29),Z2329,Z3958,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1340 u74 74) u94 94),Z2753,(R u84 Z181 84)⟩,⟨Z547,(R Z1602 u93 93),(R (R (R Z3179 u58 58) u64 64) u190 190),Z547⟩,⟨Z801,(R Z2086 u33 33),Z3505,Z801⟩,⟨(R Z1100 u150 150),Z2366,Z4027,(R Z1100 u150 150)⟩⟩,⟨⟨(R u7 Z340 7),Z1393,(R u51 Z2817 51),(R u7 Z340 7)⟩,⟨(R u78 Z680 78),(R Z1656 u94 94),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u78 Z680 78)⟩,⟨Z869,(R Z2167 u74 74),Z3665,Z869⟩,⟨(R u71 Z1172 71),Z2392,Z4077,(R u71 Z1172 71)⟩⟩,⟨⟨(R u1 Z402 1),Z1426,(R u121 Z2932 121),(R u1 Z402 1)⟩,⟨(R u71 Z733 71),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z3317,(R u71 Z733 71)⟩,⟨(R u51 Z932 51),Z2256,Z3756,(R u51 Z932 51)⟩,⟨(R u120 Z1223 120),Z2450,(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1302,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),(R u1 Z38 1)⟩,⟨(R Z515 u3 3),Z1572,(R u57 Z3116 57),(R Z515 u3 3)⟩,⟨(R u78 Z785 78),Z2011,Z3412,(R u78 Z785 78)⟩,⟨(R (R Z1075 u69 69) u93 93),Z2340,(R (R Z4001 u29 29) u93 93),(R (R Z1075 u69 69) u93 93)⟩⟩,⟨⟨(R u78 Z290 78),Z1358,(R u50 Z2770 50),(R u78 Z290 78)⟩,⟨(R (R Z572 u44 44) u140 140),Z1623,Z3186,(R (R Z572 u44 44) u140 140)⟩,⟨Z809,(R u121 Z2102 121),Z3546,Z809⟩,⟨(R Z1126 u94 94),(R u78 Z2370 78),Z4035,(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),(R u60 Z1398 60),(R u120 Z2841 120),(R u7 Z344 7)⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),(R u50 (R u36 Z1724 36) 50),Z3260,(R (R u78 (R Z701 u74 74) 78) u94 94)⟩,⟨(R u50 Z882 50),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3689,(R u50 Z882 50)⟩,⟨Z1184,(R Z2406 u39 39),Z4145,Z1184⟩⟩,⟨⟨Z444,(R u84 Z1437 84),(R u121 Z2937 121),Z444⟩,⟨(R u71 Z742 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3324,(R u71 Z742 71)⟩,⟨(R u84 Z945 84),(R (R Z2274 u100 100) u124 124),Z3823,(R u84 Z945 84)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1312 u58 58) u154 154),(R (R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59) u179 179),(R u1 Z45 1)⟩,⟨Z525,Z1585,(R u121 Z3137 121),Z525⟩,⟨Z791,(R u120 Z2057 120),Z3425,Z791⟩,⟨Z1085,(R Z2351 u14 14),Z4010,Z1085⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1366 u59 59) u155 155),(R u120 Z2781 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z595 u74 74),(R (R Z1631 u64 64) u160 160),(R Z3208 u94 94),(R Z595 u74 74)⟩,⟨(R u1 Z825 1),Z2126,Z3599,(R u1 Z825 1)⟩,⟨(R u7 Z1139 7),(R u78 Z2375 78),(R (R Z4050 u29 29) u93 93),(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1406,(R u120 Z2901 120),(R u71 Z368 71)⟩,⟨(R u7 Z713 7),(R u50 Z1732 50),(R u120 Z3292 120),(R u7 Z713 7)⟩,⟨(R u84 Z891 84),(R Z2217 u99 99),Z3704,(R u84 Z891 84)⟩,⟨Z1210,Z2412,Z1210,Z1210⟩⟩,⟨⟨Z456,Z1515,(R u121 Z2944 121),Z456⟩,⟨(R u71 Z749 71),(R u37 Z1906 37),Z3352,(R u71 Z749 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u37 Z2284 37),Z3868,(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z1244 57),Z2473,(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨Z141,(R Z1336 u94 94),(R u37 Z2716 37),Z141⟩,⟨Z535,Z1597,Z3166,Z535⟩,⟨(R u78 Z797 78),(R u57 Z2074 57),Z3493,(R u78 Z797 78)⟩,⟨Z1093,Z2358,(R (R Z4018 u29 29) u93 93),Z1093⟩⟩,⟨⟨Z334,Z1389,(R u120 Z2794 120),Z334⟩,⟨(R u78 Z626 78),Z1641,Z3226,(R u78 Z626 78)⟩,⟨(R u65 Z845 65),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3610,(R u65 Z845 65)⟩,⟨(R u7 Z1149 7),Z2385,(R (R Z4063 u29 29) u93 93),(R u7 Z1149 7)⟩⟩,⟨⟨(R u1 Z389 1),Z1421,(R u57 Z2928 57),(R u1 Z389 1)⟩,⟨(R u7 Z722 7),(R u36 Z1822 36),Z3300,(R u7 Z722 7)⟩,⟨(R u84 Z902 84),(R Z2221 u99 99),Z3745,(R u84 Z902 84)⟩,⟨(R u120 Z1217 120),Z2420,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z493,(R (R Z1525 u14 14) u29 29),(R (R Z2998 u114 114) u124 124),Z493⟩,⟨Z765,(R u37 Z1911 37),Z3373,Z765⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u101 Z2307 101),(R (R Z3944 u29 29) u93 93),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z1265 121),Z2484,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1288,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R u65 Z22 65)⟩,⟨Z503,Z1562,(R u57 Z3106 57),Z503⟩,⟨Z778,(R u101 Z1937 101),Z3386,Z778⟩,⟨Z1050,Z2330,Z3959,Z1050⟩⟩,⟨⟨(R u84 Z184 84),Z1341,(R u50 Z2758 50),(R u84 Z184 84)⟩,⟨(R (R Z569 u44 44) u140 140),Z1606,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z569 u44 44) u140 140)⟩,⟨Z802,(R u121 Z2093 121),Z3506,Z802⟩,⟨(R Z1102 u150 150),Z2367,Z4032,(R Z1102 u150 150)⟩⟩,⟨⟨(R u7 Z341 7),Z1394,(R u51 Z2824 51),(R u7 Z341 7)⟩,⟨(R u78 Z687 78),Z1657,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u78 Z687 78)⟩,⟨(R u50 Z871 50),(R Z2168 u74 74),Z3666,(R u50 Z871 50)⟩,⟨(R u71 Z1175 71),Z2394,Z4132,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u84 Z1428 84),(R u121 Z2933 121),(R u65 Z424 65)⟩,⟨(R u71 Z736 71),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3319,(R u71 Z736 71)⟩,⟨(R u51 Z935 51),Z2262,Z3757,(R u51 Z935 51)⟩,⟨(R u120 Z1224 120),(R (R (R Z2456 u44 44) u64 64) u176 176),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1305,(R u51 Z2613 51),(R u1 Z41 1)⟩,⟨(R Z519 u3 3),(R Z1574 u29 29),(R u57 Z3117 57),(R Z519 u3 3)⟩,⟨(R u78 Z787 78),(R u36 Z2029 36),Z3415,(R u78 Z787 78)⟩,⟨Z1076,Z2341,Z4002,Z1076⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1363 u59 59) u155 155),(R u50 Z2771 50),(R u78 Z293 78)⟩,⟨Z577,(R (R Z1628 u64 64) u160 160),Z3205,Z577⟩,⟨(R u1 Z814 1),(R u121 Z2106 121),Z3547,(R u1 Z814 1)⟩,⟨(R Z1128 u94 94),(R u78 Z2371 78),Z4041,(R Z1128 u94 94)⟩⟩,⟨⟨(R Z360 u136 136),Z1400,(R u120 Z2888 120),(R Z360 u136 136)⟩,⟨(R (R u78 (R Z703 u74 74) 78) u94 94),(R u50 (R u36 Z1726 36) 50),Z3261,(R (R u78 (R Z703 u74 74) 78) u94 94)⟩,⟨(R u50 Z883 50),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3699,(R u50 Z883 50)⟩,⟨Z1196,(R Z2408 u39 39),Z4151,Z1196⟩⟩,⟨⟨Z450,(R Z1443 u124 124),(R u121 Z2938 121),Z450⟩,⟨(R u71 Z745 71),(R u101 Z1892 101),Z3325,(R u71 Z745 71)⟩,⟨(R u84 Z948 84),(R (R Z2275 u100 100) u124 124),Z3824,(R u84 Z948 84)⟩,⟨(R u120 Z1228 120),Z2462,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1313 u58 58) u154 154),(R u37 Z2703 37),(R u65 Z67 65)⟩,⟨Z526,Z1586,(R u121 Z3142 121),Z526⟩,⟨Z794,Z2064,Z3430,Z794⟩,⟨Z1087,(R Z2353 u14 14),Z4015,Z1087⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1367 u59 59) u155 155),(R u120 Z2783 120),(R u71 Z321 71)⟩,⟨(R Z596 u74 74),(R (R Z1632 u64 64) u160 160),(R Z3209 u94 94),(R Z596 u74 74)⟩,⟨(R u1 Z828 1),Z2135,Z3601,(R u1 Z828 1)⟩,⟨(R u7 Z1143 7),Z2376,(R (R Z4056 u29 29) u93 93),(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z369 71),(R u60 Z1407 60),(R u120 Z2909 120),(R u71 Z369 71)⟩,⟨(R u7 Z714 7),(R (R (R Z1761 u97 97) u100 100) u114 114),Z3293,(R u7 Z714 7)⟩,⟨(R u84 Z892 84),(R Z2218 u99 99),Z3706,(R u84 Z892 84)⟩,⟨(R u120 Z1212 120),Z2414,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z460,Z1518,(R u121 Z2978 121),Z460⟩,⟨(R u71 Z751 71),(R u37 Z1907 37),Z3353,(R u71 Z751 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u37 Z2287 37),Z3941,(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z1245 57),Z2479,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z1337 u74 74) u94 94),(R (R Z2722 u49 49) u181 181),(R u36 Z156 36)⟩,⟨Z538,Z1598,Z3167,Z538⟩,⟨(R u78 Z798 78),(R u57 Z2076 57),Z3495,(R u78 Z798 78)⟩,⟨Z1094,(R u78 Z2359 78),Z4019,Z1094⟩⟩,⟨⟨(R u7 Z336 7),Z1390,(R u120 Z2795 120),(R u7 Z336 7)⟩,⟨(R u78 Z629 78),(R Z1653 u94 94),Z3231,(R u78 Z629 78)⟩,⟨(R u65 Z849 65),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3612,(R u65 Z849 65)⟩,⟨(R u71 Z1163 71),Z2386,(R (R Z4064 u29 29) u93 93),(R u71 Z1163 71)⟩⟩,⟨⟨(R u1 Z395 1),(R u84 Z1422 84),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),(R u1 Z395 1)⟩,⟨(R u7 Z723 7),(R u36 Z1825 36),(R u120 Z3304 120),(R u7 Z723 7)⟩,⟨(R u84 Z904 84),(R Z2222 u99 99),Z3746,(R u84 Z904 84)⟩,⟨(R u84 Z1219 84),(R Z2432 u103 103),(R u84 Z1219 84),(R u84 Z1219 84)⟩⟩,⟨⟨Z496,Z1553,(R u121 Z3037 121),Z496⟩,⟨Z768,(R u37 Z1913 37),Z3375,Z768⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u101 Z2311 101),Z3945,(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z1270 121),Z2485,(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287636 ok2287636)
