import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2459912 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15301640259) (lf 155653) (lf 155653)) (lf 16040452263) (lf 140202699579551) (lf 3457321)) (node (lf 5435957261) (lf 69823216705591) (lf 7449976939) (lf 3539297)) (node (lf 50029725442067) (lf 876621) (lf 9445818464107210014896) (lf 1695751)) (node (lf 55528088969221) (lf 120960776315076) (lf 141304359002361) (lf 126455112319016))) (node (node (node (lf 10000343173) (lf 15302516836) (lf 10000343173) (lf 10000343173)) (lf 106114751766697) (lf 57731139264581) (lf 3178813)) (node (lf 1220629) (lf 11806208975238511067168) (lf 139104396091627) (lf 3285391)) (node (lf 6375612447) (lf 6241787981) (lf 8389566565) (lf 16912539772)) (node (lf 30239724199971) (lf 136903762043093) (lf 3252619) (lf 2031788))) (node (node (node (lf 1368199) (lf 138552693194836) (lf 1368199) (lf 1368199)) (lf 11437512784544570728470) (lf 1892455) (lf 3342663)) (node (lf 14295474325) (lf 55531042086981) (lf 1957999) (lf 3187075)) (node (lf 14966579351) (lf 778319) (lf 8389615723) (lf 131951596797976)) (node (lf 89464347826477860678565896) (lf 6241869909) (lf 3195149) (lf 17046683702))) (node (node (node (lf 647185) (lf 139653412798566) (lf 647185) (lf 647185)) (lf 68723839311901) (lf 136904835916005) (lf 3408215)) (node (lf 31338296188951) (lf 8486466157489704943750) (lf 8855513644349823500462) (lf 10200743943)) (node (lf 106113677893785) (lf 6107603027) (lf 17181941980) (lf 126454307012636)) (node (lf 792728653582860428) (lf 121510330736797) (lf 3490073) (lf 12885549120)))) (node (node (node (node (lf 548883) (lf 16107044931) (lf 548883) (lf 548883)) (lf 62125695688745) (lf 6241787937) (lf 3326251)) (node (lf 5436088337) (lf 69823216672799) (lf 16040960235) (lf 3457381)) (node (lf 1286173) (lf 12175328519692063703106) (lf 9445818463007429755056) (lf 14228185172)) (node (lf 11342749829) (lf 990910679573102740) (lf 141304358969537) (lf 139649252048936))) (node (node (node (lf 11074117765) (lf 16107823216) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 59930162274341) (lf 3350935)) (node (lf 15944596496389) (lf 140750441922736) (lf 139104127639725) (lf 3408241)) (node (lf 4228112407) (lf 5167947789) (lf 8523800663) (lf 11543969816)) (node (lf 126455515504774) (lf 16711885013) (lf 3326211) (lf 12885426230))) (node (node (node (lf 22541666230281) (lf 131955757547606) (lf 22541666230281) (lf 22541666230281)) (lf 35737953558569) (lf 130857454854342) (lf 3260747)) (node (lf 30238247673875) (lf 14295867589) (lf 62129856897071) (lf 3416479)) (node (lf 2214846489) (lf 1827023) (lf 8523833435) (lf 92369446043676)) (node (lf 1044931881915957384) (lf 6241820749) (lf 3211535) (lf 647226))) (node (node (node (lf 1187975) (lf 16913465468) (lf 1187975) (lf 1187975)) (lf 1564735) (lf 16712016103) (lf 3490139)) (node (lf 10330428896601853558792) (lf 15637995657) (lf 62129856946257) (lf 11274616839)) (node (lf 864779649745649816) (lf 1744981) (lf 14093884496544902529118) (lf 139648446742556)) (node (lf 3288719399) (lf 995415378645057692) (lf 3391773) (lf 125357211287616)))) (node (node (node (node (lf 1597573) (lf 16912449603) (lf 1597573) (lf 1597573)) (lf 62125695639569) (lf 193520221159456) (lf 3408183)) (node (lf 10805715081) (lf 1581121) (lf 62129722712165) (lf 3408231)) (node (lf 121506840682645) (lf 1925325) (lf 958547) (lf 15301927012)) (node (lf 15369347237) (lf 12618104419007622332438) (lf 141304224686273) (lf 1409091))) (node (node (node (lf 7231862348606289805445) (lf 16913129596) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8855301943827497320592) (lf 107598678058756990325784612) (lf 3473729)) (node (lf 10182728842672787832836) (lf 1597507) (lf 139104396091597) (lf 3539313)) (node (lf 10805829787) (lf 14832771277) (lf 7986667575) (lf 10201096216)) (node (lf 57727649128487) (lf 1794139) (lf 3514795) (lf 1695798))) (node (node (node (lf 11342651529) (lf 126459138850916) (lf 11342651529) (lf 11342651529)) (lf 34638710399019) (lf 130857387475110) (lf 3244369)) (node (lf 47832446984211) (lf 15369543813) (lf 69826438291503) (lf 3539325)) (node (lf 2214830105) (lf 5436448785) (lf 14020088513050675347516) (lf 105563585773596)) (node (lf 58827026554915) (lf 6241755165) (lf 3326223) (lf 15301640250))) (node (node (lf 1302663) (lf 69823350956091) (lf 16712016101) (lf 3277151)) (node (lf 88520954912905) (lf 1044953874766020804) (lf 62129722499121) (lf 1105974)) (node (lf 2617548835) (lf 64327672045589) (lf 14093884494345342271550) (lf 105564391079976)) (node (lf 7449468967) (lf 1826911) (lf 3359011) (lf 138551351017536)))) (node (node (node (node (lf 4630585349) (lf 14228774996) (lf 4630585349) (lf 4630585349)) (lf 11216124835161333678096) (lf 7181492323) (lf 3522871)) (node (lf 1543675923) (lf 96716463925156082222497824) (lf 62129722662989) (lf 3539303)) (node (lf 990878240020267148) (lf 1925339) (lf 1007715) (lf 16107233392)) (node (lf 30239321546787) (lf 118761685827734) (lf 1157564758855909568) (lf 14362706006))) (node (node (node (lf 319495) (lf 125358553464916) (lf 319495) (lf 319495)) (lf 34638307581975) (lf 129757943210148) (lf 3195205)) (node (lf 10268876933) (lf 811075) (lf 139104127590573) (lf 3506547)) (node (lf 10671579287) (lf 15906611405) (lf 17181909208) (lf 116558433779736)) (node (lf 89462576903014139050622984) (lf 14967087323) (lf 3211529) (lf 15435874358))) (node (node (node (lf 918820095555379332) (lf 139653278580836) (lf 918820095555379332) (lf 918820095555379332)) (lf 11585104751532957843482) (lf 62129454243881) (lf 3424597)) (node (lf 1253401) (lf 1630279) (lf 132507192090855) (lf 3441023)) (node (lf 4362346521) (lf 132505178579089) (lf 14020088509751603462204) (lf 13892812828)) (node (lf 15704899755) (lf 139103053766869) (lf 3277079) (lf 16912449594))) (node (node (lf 1695919) (lf 69823350956079) (lf 136905372803241) (lf 3408225)) (node (lf 972865490711134344) (lf 1044953874766020744) (lf 13577312605488242360368) (lf 12886007872)) (node (lf 6644129827) (lf 12544308434414017740820) (lf 140754603065534) (lf 13892911144)) (node (lf 16040468655) (lf 6376054815) (lf 3227943) (lf 14227767363))))) (node (node (node (node (node (lf 286725) (lf 15302418532) (lf 286725) (lf 286725)) (lf 16040583343) (lf 1004422578034032798) (lf 3522857)) (node (lf 2214731785) (lf 69823216705583) (lf 7449960547) (lf 3375461)) (node (lf 50031738724379) (lf 745551) (lf 8892402629997261095088) (lf 1105999)) (node (lf 1315073083908046852) (lf 120960776315028) (lf 141304359002353) (lf 131952670539816))) (node (node (node (lf 11074084997) (lf 15435874383) (lf 11074084997) (lf 11074084997)) (lf 132503030833321) (lf 59930162520133) (lf 3195197)) (node (lf 15944596496403) (lf 11806208974138999439392) (lf 132507057873069) (lf 3309935)) (node (lf 2080595991) (lf 7315529805) (lf 8389566549) (lf 17046757502)) (node (lf 56628540203047) (lf 16711885015) (lf 3260675) (lf 16912842876))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (lf 11437512781245968597014) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 14295408773) (lf 55531042021381) (lf 62129856929895) (lf 3219847)) (node (lf 14966841503) (lf 909391) (lf 8389615707) (lf 16644243480)) (node (lf 792726454291169416) (lf 8389369947) (lf 3244301) (lf 12885426234))) (node (node (node (lf 647199) (lf 16644964464) (lf 647199) (lf 647199)) (lf 1423172670715281436) (lf 15638257893) (lf 3424599)) (node (lf 31338296188949) (lf 14027382981) (lf 9372026984762365821102) (lf 10201653272)) (node (lf 106113677893777) (lf 5704933395) (lf 16980476124) (lf 131951865233436)) (node (lf 1062946280693907620) (lf 139103053717661) (lf 3522841) (lf 13893107776)))) (node (node (node (node (lf 548899) (lf 16107724912) (lf 548899) (lf 548899)) (lf 62126769446959) (lf 193520355475536) (lf 3178801)) (node (lf 5436219409) (lf 140200686117039) (lf 15906726059) (lf 3506533)) (node (lf 85837127663781805736280084) (lf 1695949) (lf 974965) (lf 14362001415)) (node (lf 15369314469) (lf 1761367) (lf 141304358904001) (lf 1409078))) (node (node (node (lf 11074183301) (lf 2031695) (lf 11074183301) (lf 11074183301)) (lf 106114751733905) (lf 107598678076773038304280644) (lf 3375425)) (node (lf 46731190542357) (lf 140750441922720) (lf 139104396091621) (lf 3441009)) (node (lf 6375596055) (lf 7315628109) (lf 8523800631) (lf 10200989720)) (node (lf 1384489) (lf 14564368537) (lf 3350935) (lf 548918))) (node (node (node (lf 9740061023700435124228) (lf 16644751446) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737953558553) (lf 130857454854310) (lf 3342667)) (node (lf 30238650343447) (lf 15369609413) (lf 69826572574767) (lf 3441021)) (node (lf 4362346527) (lf 1958095) (lf 8523833403) (lf 11544002588)) (node (lf 1044931881915941000) (lf 8389369941) (lf 3244303) (lf 1695802))) (node (node (node (lf 1302673) (lf 17047683198) (lf 1302673) (lf 1302673)) (lf 35738356244535) (lf 136904835915945) (lf 3162463)) (node (lf 10330428900450345598984) (lf 15638143173) (lf 62129856946225) (lf 11275395112)) (node (lf 864779649745649808) (lf 51132995625029) (lf 14093884496544902529086) (lf 11544100904)) (node (lf 7449485359) (lf 1135028616763703452) (lf 3490077) (lf 126456722931776)))) (node (node (node (node (lf 13020217476) (lf 16913031292) (lf 13020217476) (lf 13020217476)) (lf 62126769446929) (lf 6913040483) (lf 3424567)) (node (lf 14026940553) (lf 35738356260921) (lf 68727060930667) (lf 3424615)) (node (lf 121506572181645) (lf 1794255) (lf 1007735) (lf 15435874311)) (node (lf 125905692565637) (lf 12618104422856248573974) (lf 141303956250817) (lf 1597612))) (node (node (node (lf 1105927) (lf 17046683727) (lf 1105927) (lf 1105927)) (lf 8855301943827497287824) (lf 107598678076771388835266596) (lf 3506497)) (node (lf 86321931657349) (lf 565315) (lf 139104396091565) (lf 3359091)) (node (lf 10805829783) (lf 15906513101) (lf 141303956185305) (lf 13087473688)) (node (lf 57728185999399) (lf 6376087635) (lf 3547567) (lf 14227767350))) (node (node (node (lf 6198790635083801870468) (lf 131956697071716) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11585104751533025091626) (lf 1908841) (lf 3342673)) (node (lf 47832447049751) (lf 117111747289221) (lf 110620845065368920025317422) (lf 3359103)) (node (lf 4362346525) (lf 7583965201) (lf 14020088513050675216444) (lf 10469531676)) (node (lf 58827831861283) (lf 8389369885) (lf 3195157) (lf 15435874362))) (node (node (lf 1433735) (lf 35738356211759) (lf 136904835899561) (lf 3318163)) (node (lf 119307817394325) (lf 972891882010476680) (lf 13577312605488510992464) (lf 475143)) (node (lf 2885984291) (lf 12544308438262509879364) (lf 115457101795695841518534718) (lf 11274838056)) (node (lf 7449600047) (lf 6376087639) (lf 3391779) (lf 139650862661696)))) (node (node (node (node (lf 4630618117) (lf 14362001487) (lf 4630618117) (lf 4630618117)) (lf 106114751783085) (lf 6913024035) (lf 3359035)) (node (lf 1812111379) (lf 11806208975238779568176) (lf 68727060930637) (lf 3211625)) (node (lf 990879889489035404) (lf 1053962173398220994) (lf 1007699) (lf 2031623)) (node (lf 56627600613411) (lf 999917878962077846) (lf 3187075) (lf 15302230116))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 65425170161687) (lf 127558718357668) (lf 3227973)) (node (lf 117108257235077) (lf 1614019) (lf 139104127393965) (lf 3539315)) (node (lf 12819095707) (lf 15906480269) (lf 16712007896) (lf 117657945423896)) (node (lf 89464347826477860678582308) (lf 14967070875) (lf 3227913) (lf 16107044918))) (node (node (node (lf 139271) (lf 131956831289446) (lf 139271) (lf 139271)) (lf 35738222026781) (lf 62129454227497) (lf 3490133)) (node (lf 18143619768341) (lf 12027664488512300269574) (lf 140203907735783) (lf 3473791)) (node (lf 4362346513) (lf 16174948497) (lf 141304224653533) (lf 116558702215196)) (node (lf 97318390243469) (lf 121510733455517) (lf 3375385) (lf 17046683706))) (node (node (lf 927837191354318982) (lf 69823350956063) (lf 16175145129) (lf 3440993)) (node (lf 972865490711117960) (lf 1044953874766004360) (lf 13577312604388730732592) (lf 1597447)) (node (lf 10699552938607316860963) (lf 12544308438262509764628) (lf 140754602934462) (lf 116559507521576)) (node (lf 11745452199) (lf 8523603999) (lf 3375401) (lf 14228676692))))) (node (node (node (node (node (lf 286727) (lf 15435874371) (lf 286727) (lf 286727)) (lf 1450033) (lf 1144036915530023070) (lf 3195179)) (node (lf 3288473609) (lf 69823216705567) (lf 7449960491) (lf 3391845)) (node (lf 10404368998033204142098) (lf 876623) (lf 9445818464107209818288) (lf 1695879)) (node (lf 11611218085) (lf 118761551593620) (lf 141304359002305) (lf 16644374568))) (node (node (node (lf 13221568645) (lf 15436734566) (lf 13221568645) (lf 13221568645)) (lf 106114751766673) (lf 55531981545509) (lf 3277117)) (node (lf 46730922074131) (lf 141300197630113) (lf 139104127639781) (lf 3342703)) (node (lf 4228112411) (lf 5436448781) (lf 7852564565) (lf 85772107743256)) (node (lf 88858040197222780681601030) (lf 14564384921) (lf 3285391) (lf 17047060606))) (node (node (node (lf 1122313) (lf 125358687682646) (lf 1122313) (lf 1122313)) (lf 93696104730989123407757334) (lf 108203214782563847118798886) (lf 3195211)) (node (lf 954848893111279748) (lf 11953868503918561476612) (lf 69826572574827) (lf 3375485)) (node (lf 1318945) (lf 1712335) (lf 8389615675) (lf 138548666662936)) (node (lf 1044931881915957412) (lf 6241869853) (lf 3326221) (lf 548922))) (node (node (node (lf 647215) (lf 138554572243056) (lf 647215) (lf 647215)) (lf 1423205656064114716) (lf 136905372803303) (lf 3490135)) (node (lf 10330320810210796666888) (lf 14564253893) (lf 9372022478413690945710) (lf 10469212167)) (node (lf 106113677861009) (lf 6107619411) (lf 2089087) (lf 16644276252)) (node (lf 1062946280693907596) (lf 139103053652125) (lf 3277083) (lf 116561118134336)))) (node (node (node (node (lf 9518817198302440767492) (lf 2031683) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35737416572945) (lf 193520355475488) (lf 3309873)) (node (lf 10805715085) (lf 140200686117023) (lf 16040943787) (lf 3539301)) (node (lf 85837127663781805736230924) (lf 1679555) (lf 1007733) (lf 14362402902)) (node (lf 125905424130181) (lf 12618104422856248672326) (lf 141304224751857) (lf 1409082))) (node (node (node (lf 13221666949) (lf 2031823) (lf 13221666949) (lf 13221666949)) (lf 132504104607913) (lf 107598678076773038304280612) (lf 3408193)) (node (lf 46730922074117) (lf 1153027620231053472) (lf 132507057823949) (lf 3457393)) (node (lf 6375858207) (lf 7315496973) (lf 7986798679) (lf 10201022488)) (node (lf 26940786663461) (lf 136903762026649) (lf 3449251) (lf 1597494))) (node (node (node (lf 10268778629) (lf 138552827412566) (lf 10268778629) (lf 10268778629)) (lf 31339772715033) (lf 127558852591782) (lf 3178833)) (node (lf 47830836387863) (lf 15369674949) (lf 69826438324327) (lf 3473789)) (node (lf 18143888220177) (lf 1712209) (lf 2072701) (lf 10469425180)) (node (lf 1400875) (lf 6241820701) (lf 3260687) (lf 14227767354))) (node (node (node (lf 1433745) (lf 139654889193596) (lf 1433745) (lf 1433745)) (lf 35738356244527) (lf 136905372803301) (lf 3211615)) (node (lf 10330428900450345582600) (lf 14564237449) (lf 62129856716849) (lf 1409159)) (node (lf 864779649745617040) (lf 51132995624981) (lf 14093884496544902398014) (lf 11274731560)) (node (lf 3154468903) (lf 1135028616763637916) (lf 3522845) (lf 131954281152576)))) (node (node (node (node (lf 1089541) (lf 17047249022) (lf 1089541) (lf 1089541)) (lf 11215908654132681310224) (lf 7181475939) (lf 3473719)) (node (lf 11879587985) (lf 35738356260897) (lf 68726792478821) (lf 3457383)) (node (lf 720662262378037388) (lf 1794243) (lf 974947) (lf 15436144742)) (node (lf 15369281669) (lf 122060287959238) (lf 1157564759124410608) (lf 1695916))) (node (node (node (lf 73735) (lf 17047347326) (lf 73735) (lf 73735)) (lf 1351829) (lf 107598678076773038304034852) (lf 3522881)) (node (lf 10537345173) (lf 581699) (lf 132507057627309) (lf 3391859)) (node (lf 12819112095) (lf 14832738501) (lf 140754200363224) (lf 10201194520)) (node (lf 57727112241161) (lf 6376087579) (lf 3383707) (lf 14362001462))) (node (node (node (lf 1207006482650996740) (lf 16644866148) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11585104751533025091610) (lf 62129454243941) (lf 3375445)) (node (lf 84023517438318590189256710) (lf 125908377182341) (lf 110621361578709332567638062) (lf 3383707)) (node (lf 35736342700049) (lf 12396716465226540220432) (lf 14020088513050138345532) (lf 13087506460)) (node (lf 1342130966160039970) (lf 68725718556749) (lf 3277077) (lf 16107044922))) (node (node (lf 1433759) (lf 35738356211743) (lf 15638241449) (lf 3342687)) (node (lf 7969714099905612644488) (lf 1044949476048404616) (lf 13577312605488510992432) (lf 1105978)) (node (lf 2886000675) (lf 12544200348022960848916) (lf 141304358887647) (lf 13087604776)) (node (lf 11879702695) (lf 8523604059) (lf 3457315) (lf 1695811)))) (node (node (node (node (lf 4630683653) (lf 14362992726) (lf 4630683653) (lf 4630683653)) (lf 132503030849709) (lf 7181459491) (lf 3391803)) (node (lf 1812127763) (lf 11806208975238779568160) (lf 68726792429645) (lf 3391851)) (node (lf 2214846487) (lf 1679437) (lf 811091) (lf 2031751)) (node (lf 30239724216359) (lf 122060220711062) (lf 3195139) (lf 15436447846))) (node (node (node (lf 1122439) (lf 131955623329876) (lf 1122439) (lf 1122439)) (lf 11437260579666835849238) (lf 129757741613220) (lf 3211591)) (node (lf 14295441557) (lf 1630403) (lf 8855504637150434525356) (lf 3252619)) (node (lf 14966579355) (lf 663631) (lf 140754200363224) (lf 125354526933016)) (node (lf 89464347826474012186542088) (lf 122060556427418) (lf 3326217) (lf 2031670))) (node (node (node (lf 253969) (lf 16644882534) (lf 253969) (lf 253969)) (lf 68723839311931) (lf 1621357445551800420) (lf 3539285)) (node (lf 13745439023113) (lf 12027736546106338197510) (lf 132507192058031) (lf 3506559)) (node (lf 106113677910173) (lf 1080978823360118928) (lf 140754468831452) (lf 117658213859356)) (node (lf 130304007577765) (lf 139103053766813) (lf 3408153) (lf 12885450816))) (node (node (lf 1187857) (lf 34638576148527) (lf 16712016041) (lf 3490145)) (node (lf 32437673631771) (lf 647245) (lf 132507192107241) (lf 1105987)) (node (lf 1351717) (lf 121510599237829) (lf 1153061708313116862) (lf 117659019165736)) (node (lf 12819226795) (lf 105785658223678075989245982) (lf 3408169) (lf 14362001475))))) (node (node (node (node (node (lf 286739) (lf 15436636262) (lf 286739) (lf 286739)) (lf 35737416622121) (lf 6376104017) (lf 3309867)) (node (lf 5435957257) (lf 69823216672815) (lf 109412288176133265261609002) (lf 3424613)) (node (lf 10404369013426501148690) (lf 876611) (lf 9445818464106941382832) (lf 14227767303)) (node (lf 125905692598437) (lf 120960574849172) (lf 141304358969585) (lf 138549740404776))) (node (node (node (lf 10000375941) (lf 16107044943) (lf 10000375941) (lf 10000375941)) (lf 132504104607917) (lf 59930430971973) (lf 3326269)) (node (lf 46731190509587) (lf 106115624206496) (lf 130307900350637) (lf 3375473)) (node (lf 6375596059) (lf 7315497029) (lf 8523800679) (lf 92369177608216)) (node (lf 95668787273862) (lf 136903762043033) (lf 3293443) (lf 475190))) (node (node (node (lf 22541666164741) (lf 126458199326806) (lf 22541666164741) (lf 22541666164741)) (lf 11437512784544503480342) (lf 108203214755541699262988326) (lf 3244363)) (node (lf 1237015) (lf 11953940561512599404548) (lf 69826572574823) (lf 3391869)) (node (lf 18144022470681) (lf 1695943) (lf 8523833451) (lf 139648178307096)) (node (lf 1044928033423917192) (lf 68725718605909) (lf 3162383) (lf 1597498))) (node (node (node (lf 9961593105864873607174) (lf 139654083887216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1423205656265465884) (lf 16175145191) (lf 3539287)) (node (lf 10330428900450345598996) (lf 14564335815) (lf 1974385) (lf 10470088732)) (node (lf 725166411895472272) (lf 5839151123) (lf 69827243663455) (lf 138548935098396)) (node (lf 1062946280693858444) (lf 1135028616763703500) (lf 3326235) (lf 117660629778496)))) (node (node (node (node (lf 1106053) (lf 2031811) (lf 1106053) (lf 1106053)) (lf 62126769446953) (lf 193520355377184) (lf 3359031)) (node (lf 14026940557) (lf 105565935485086) (lf 1941613) (lf 3359079)) (node (lf 88521223397525) (lf 1794253) (lf 958563) (lf 15301640199)) (node (lf 11611185285) (lf 12618104422856248672278) (lf 141304224751809) (lf 12886310976))) (node (node (node (lf 13221798021) (lf 16912449615) (lf 13221798021) (lf 13221798021)) (lf 132504104607889) (lf 107598382910851810972958756) (lf 3440961)) (node (lf 46731190509573) (lf 140750441808032) (lf 132507057823917) (lf 3482023)) (node (lf 86441664369572614550798358) (lf 14027432133) (lf 7986798647) (lf 105563317338136)) (node (lf 26940786663433) (lf 16711884953) (lf 3482023) (lf 647222))) (node (node (node (lf 11342520453) (lf 139652339056726) (lf 11342520453) (lf 11342520453)) (lf 35737953443865) (lf 1071984270166769830) (lf 3211601)) (node (lf 47832447000599) (lf 14295801989) (lf 69826438324271) (lf 3506557)) (node (lf 35736342732825) (lf 7583965261) (lf 14020088513050675347548) (lf 10469457948)) (node (lf 32438747488291) (lf 8389369933) (lf 3293455) (lf 14362001466))) (node (node (lf 1695889) (lf 35738356244511) (lf 16175145189) (lf 3244383)) (node (lf 88520954929301) (lf 15638143113) (lf 62129722695761) (lf 442375)) (node (lf 864779649611399312) (lf 46734814781461) (lf 14093884496544365527102) (lf 11274764328)) (node (lf 7449468971) (lf 1135028616360984732) (lf 3522847) (lf 16644571200)))) (node (node (node (node (lf 872488965) (lf 14227767375) (lf 872488965) (lf 872488965)) (lf 11216124826914795094032) (lf 6778806307) (lf 3506487)) (node (lf 14027202705) (lf 35738222010401) (lf 68727060930661) (lf 3506535)) (node (lf 990879889489084564) (lf 1925315) (lf 974931) (lf 16107044871)) (node (lf 1368103) (lf 122060287959190) (lf 1157564759124345024) (lf 14228488276))) (node (node (node (lf 188423) (lf 117661971955796) (lf 188423) (lf 188423)) (lf 1343636) (lf 129757943210180) (lf 3547567)) (node (lf 117108525703317) (lf 680003) (lf 139104127590605) (lf 3424627)) (node (lf 14966595743) (lf 15906480325) (lf 17181909224) (lf 13892780056)) (node (lf 26940786647049) (lf 104576584825608357357961242) (lf 3178761) (lf 15301640246))) (node (node (node (lf 95118293049477) (lf 138553766936676) (lf 95118293049477) (lf 95118293049477)) (lf 11585104750433446215706) (lf 57731273498665) (lf 3391829)) (node (lf 86871620378758) (lf 8412670172895966150788) (lf 110621361574202983892762670) (lf 3408255)) (node (lf 2214797329) (lf 16174948557) (lf 114852565098911132447113276) (lf 10469629980)) (node (lf 1342130966965370923) (lf 68725718556701) (lf 3211543) (lf 2031674))) (node (node (lf 1695903) (lf 69823350956087) (lf 16712081641) (lf 3375457)) (node (lf 972861642219094152) (lf 1044953874094915720) (lf 13577312605488510795824) (lf 12885426183)) (node (lf 6644097059) (lf 12544308438262509879316) (lf 140754603065566) (lf 11274936360)) (node (lf 12819243183) (lf 8523604055) (lf 3309861) (lf 1695939)))) (node (node (node (node (lf 4630814725) (lf 15301640271) (lf 4630814725) (lf 4630814725)) (lf 106114751783081) (lf 1876069) (lf 3522875)) (node (lf 5570256915) (lf 11806208975238779502624) (lf 132507057873125) (lf 3211631)) (node (lf 4228128799) (lf 5436448837) (lf 13651140118578578866258) (lf 16912449543)) (node (lf 56628540153895) (lf 14564384981) (lf 3227907) (lf 16107536496))) (node (node (node (lf 1237127) (lf 16644735060) (lf 1237127) (lf 1237127)) (lf 11437512784544570728486) (lf 1062977070777794724) (lf 3227975)) (node (lf 10537312389) (lf 1613893) (lf 9298240007368015970476) (lf 3449251)) (node (lf 12819095703) (lf 647239) (lf 8523849851) (lf 126454038577176)) (node (lf 89464347826477860678582280) (lf 1810525) (lf 3178765) (lf 16912449590))) (node (node (node (lf 385041) (lf 138553901154406) (lf 385041) (lf 385041)) (lf 68723570860061) (lf 132506789404901) (lf 3359063)) (node (lf 31337759301653) (lf 15503909063) (lf 140203773485287) (lf 3539327)) (node (lf 106113677910169) (lf 5839167571) (lf 17181941996) (lf 125354795368476)) (node (lf 130303739076749) (lf 139103053717709) (lf 3424537) (lf 13087801408))) (node (node (lf 1140957193) (lf 34638576148511) (lf 1925227) (lf 3514795)) (node (lf 32437539397651) (lf 630851) (lf 9445818464107210014928) (lf 1597575)) (node (lf 55528088969251) (lf 121510599237781) (lf 140203706269886) (lf 125355600674856)) (node (lf 12819226791) (lf 140202699612375) (lf 3424553) (lf 14362894422))))))
set_option maxRecDepth 524288 in
private def p2459912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13820d3c041034d272e02081a8880b0d2420244e38696138a201c34908050b8615e82e089cb0d2c272413d869204f209cc03f0271272626389c7882611124e2c9770aa5270e16f844893830d7c067838e8b9b1734033487381aa003443985d68b3b167400646b383b2078230fc4f309f6131410888ca8c3718dc30f41f78daa186a04ac09503ed191636a86b2843b08a410e807a86130c2426986450d861a7a2d5c1d5061216ac30449bf87e20e524dec105000e07524ddc3b90af526763e5899c937312bc21f49b793560dca4dac53f0aa526ce16f839a8b9b1a842e649b18fb60fdc3e749af896a141216bc2bb05ad26b623384db0a0d26ae28e836f086126a61af8376934f0cd419882f0934b154c4d1c51b06e5268628b837687df0d7c1c843eb87de0c3c1f5499f818e0e5a4cec6f500f5266e06383f1072d266629f856c8c771af431d45bb8d7a16ea4cbc3af08fa014417d499589b61122331c0cf02a20e3c2d6c40d0b5a198a4c9c8610a5e1f024c8c84f0a621f024c7c46b0a6d263611082a89317111c44285fa931315144c3c3d30aa5192e32583088b6b16d44b449858a7614e423b859692a303ac43e82a2926f104c22b893712a210b2307c6d50c1e090a4c1c48f0ac526060608382891b1234281497f92f6248c2a9497d8cf6104220cc419083621d24bdc52307960dda14cc24b04d60a644bcc88312d125be17c844f008a25ba4bbc51b06ed25d606580c90b8524ee12e893a92e7148c2ab897192460dda4b7c197037d25b62a8896b916a13ea4b4c0cf12cf14c4120496588e610ea4b1c225043601ea10ac2150c17182c03348f982a21042344c8f90d1123be1d488e48bc323bc2f045e38a42125c2a845df8d7e177a2d9c5b30bc517262e4806692c3104c221495f8c5e184c49e495d88d214d2300c3af0a7116be2d7860092b7019c32686c10b8d25660c287a492af163c29b45ff8d7e17fa4aac8bd0821254e2c6887e9137096c44d46478c8e0c2244dc14f0539195e44d865692a31a142fe494f88fa25361d7853a929705640734949886214741bc464988e214d22d2c3090b4a19224a3c19d04fa08fa4a2c1fb03b1250e33f85e092830b4421d487d90fa177a49fc2df08c6113249ec52f033e08fa487c545050214ac487855092771514135855111160a6a49cc0370072090a486c5290a4614fc1fb83cb0ada24342a9493788ae067c0dd493582b223042a8465f8daa197a499c137012a01ea498c2cd08c610ea497c18d05aa10ea496c2770535226644c861a925722043624643893e10da05dc0bb0709166e2cd8643061124a626383f70add21ce361859c8907084c1a984fa82df14fc2a841698a5609dc439406b82d201ac0b74083810a020c15043bb8902120c215413d827a0eec202457186be0e3a2b7c5710a2615ba493c54b04a524962a2826b0aa6222c14f49238d96196635f8658924314ac1408240923f16142af491d85be0e722f5c645061116c62d885ea923716042b0491985021fca48bc0b7122b0f8c1c145ab8b56192a489c3f70ad903d605b80f4922311dc29a490f8ada243645886c492170a2c146807a91a70f2c208468f91a61a3a483c3ad120d24262c08534920f02dc07b4187830e072a482c3af0a79240e0c884b9087117a636485e892030cdc19a855c91ff23b417b82f905960d7247ec2df073123ee2a2855291e723cc19748f98d5e1b3247bc221030a072a47ac2cd087523ce17c82f705920d72478c2bb057a0bda19dc1e103c60cec02c48ef8cfe1b3a0fbc1f7026a01ea476c345068e0be22f6c5b30bd91a16364868491d712cc2af432f85f20bdc19782d68b5b16b433d48b7916e195a474c221030a070a473c4b90abd2396238853a91c7175c302c6c30c0923861d488df88fa163429e47fb8ff6004a46ec3af075620fa46dc709103201ea343c6bf0d0d1f1e3e386f5002508b611681c891b302f41d580f691af22c433b48cf818e233c12148d5874214e2469c6d50d4d2346140856c919f039c466c60f0daa176a465c0670612172436186448b6b183c2da862b053923262368534918f0f8c2b048c588da14da461c4610a6d230644582a2917f103445ec6330cfb19fc33e48bb875a14ea45cc40d0d8f1b1c45bc6c90cf122d644486a8913f22c435346d3913e1b4a349c6bf0d2518662d9861891670f340a9840c91631b5436948af818608da456c6930d7e1b6209cc13901ad22ae2da865f071d22a61fb840c914f1b64309c6bf0c25229636c88a38d7e198a450c50f0a16067c222489f8daa18aa44ec4af0452079c047850891371b242ee48998daa1b1244bc3d70aa51ace359851e8b6f019c02585c70d8216da44ac6410ba3019c2d585d091270f4c2064891895e064421c465b8b62196a0f2c1d903c922360ac888c911f222c14e488d853a154c445c62d11131b243634887875a14e2442c6d50d1d220e31588818daa183a43fc4790a6d21f635f862e8b870034033859d0d8617222d0c10d0216015407f85c30b3f00342d0859e90f71abc34446358b6618d243cc6c90cad21de035806d051d21d600683090b3e1af4323460b8b8e1b043054317862e004a439c19f049208fa1bdc531019e0e421bac3750a220dea0d1c1a309921112438c0d304ea09021e8c34f07a210421f9c3c507e61032437c2cd0701) (ReplayFast.packedGroup 6 0xa8424784b90c5e18c442c85ff0cd2116c27a84fb09820d3416f846912dd120e135893d12d21634295854b124208fc49c80c70196067424181590542083c40944838b1a18ac31888b10cd215ac2b683f107ea158c1a1848f0972204c10784c5072e1ff4422845b09f6120c478c34f1195204e42489cd10b5203e0ac82a080bf1dd402f874f0f9a1cb40a785610b0216343ed87d504ee083c40782a080bf1dd4135805f0e621b84392880b04b600542b085810b1a1d1c3a0852b0a96083c496862b110207dc4588921047e09542b6812b013a06641fb887280bf15842c6858104d61dd4405801500be204c479405f84d61c1c3fc88170eb6210c12d889b0a56152c315888103ee22c449088e3047e249c2b580c900be06642428755801a181c0ea413d8eaa1e34394813d0eea23c24e0c4650a6d23c613585610b021634478862b110225a44e089d18746213a09ec7290eea15842c0858d027a1e324e7c96904821be43e7413d84d623c4315862f1102177c4b4893d1382213c430815905be20540508117027204f41cd49c184d624f44b48921018e1e644e6879c91e31e7c0ac820f0541200e2c785810fe614ac1e683a31005238e140852b049a24843fb823e90171dd440586b90d76238c47887670fb2096c0a7826b053a18ac440896913430e8c42648f191e21d3c0a785610b0216343ed87d5079a09dc10782a10c6619f420688ff874626c2478c26b0ac21634409876302b2083c150862b110225a41d1875c91c71f343fc881710821d6c135825b029e226c2b0862b0c6616042c6888103ee22c433e8843107a0f44295854b124e08fc12a856b03de12140cc81030b55202e3ba880b0d721dd447887450e5a1c94135825b0ac216042c687470e8214ac2a5820f125a18ac44081f71162248411f825504a615ac2b6819d033203fc07e848503aa0fdc47180d491e31dd4478874f0fb202ac0a785610b0216343ed87d5079a09dc10782a10c5618b43178633110221e42ef867d02d20dd40768411081a1f4c15f8045069a26c416f82f291e31dd413588f10ece15842c0858d11e71da43b18159041e0a84315888112d224f4490875d0df21d82478c7751025205639980e69027053c135889b101f18bc2ef862b110218cc33e862d10f21f7e05580ed01ce011c02483cd08220dd419e82b30fee1f7c11f480b8f9a1ce4420883f0eb609ac44d862b110225a449e8837107615842c088430df224823aac75510161dbc3b687490f0e1e1440786fb0ee1203e393877504d6226c315888112d20e8c3be480b8eaa1e5c3d087a30e521e2c40586fb0f1d202e126874b01561e34135889b074618bc3cc85df019e252a3fbc19d0fed201e1f8840c90071f9c1af83f70cc51ffe3e186fb0fb11f7e28589a08eab1d543d087a30f261e3a3d6c7ad0fbe033c3f347fb8caa19dc1ba8411057e0d3417d47f7833225d23efc2810f5a03b406385db110224f44e687ea8f5b03a446689208f27163c29c47558f2e1e2c3aa87758492092c39347058e0a1d2a3aac74b0ed61ca4055814f0f1a09ac44d862b0c5e22042ef8969127a039c3cc879d0e67031c47e470981560f342088375067a0acc4ba470584b61e3237fc4650a691bee2c785608df3031c4e646ed8a5608fa373c7770ee6170a36ac20b0926232a364c77f092e1e0a361c2bb070d1b0647f88f08d7f14c44e040138e32004a35ec7210d791aee37186ba8d731c7435c46b78de21ada35ac6f90d691abe38487fa8d5b1c3435746a18e2a1ab234ec6e70d411a56388869c8cff1c8c34a46738dd619fa335c6ed0ce50c6e382831a8c5300cc31442bd80860af2158c6fd056106a602081a885c30d1c17042dd8e0a19aa15ac33f05690b6e19f82da856b0ad416e42db856a0b6a18dc6ff06350046008831a8027202c00946bd9026004a35dc73300251ae640780128d6f1eb400946b58fbe004a357c7ff00251ab640380128d431d54009469d9006004a34ac815002519fe3ba80128ce71e4c009466b8fee004a314c6fb00250c5618a8012857b0af400942b18562004a186c30d00250aee15d80128b5318a42d446278c52189a304c6290c11179e31485e68b8b18a42e245bd8c5216f2033c67300cd0036339800c8b471a842d145f98d7a17e231fc6bd0c7d17ae36185ea8b3b1b0c2ce46398d8618e2311c6c30c45174e36185d28b831b0c2e045c78d82171a31bc6c10cd504be31b812e8c0718dc30145f18d7e17c22f7c6c90bdd121e36484868b971b242e5461d8d9218721dbc67f076d199633f86648b9f1abc2e746698d5e1ab22fac6af0d2905ee36a817a8a3f1ae428f45f38d76147a2f8c6b70a3d17be35a851e890f1a7424343b78cd20eda0bdc5f102f5173e2fa817a8b9717cc0bd412f8bde04ba033c5cf00cd171e2e380668b4f172c033400d8b4e00322d1c5a3001916a62d4800c91e323c44794975806e25d24a4c5251291249612e892490e314c4438430986860c2220cc2b908310cbe478832e8b6f00d42db49ab8a2226aa0d1c52f034527361d188fc834b00e40d244d5868613521aac33d06a90b1e15982c689a70d0c26944d78686135a1fec34107f90b1615982c4809700d402542dd80760b7216dc03b05b5035601b80d492670d244994053807a014a1aec34506b9035e01f80d6835307ec0d444e18696)) (q (ReplayFast.packedGroup 6 0x10b251dc0bf0f8d1ffe27d87ff06a6172251cc25b02a60a7251bc0bf0d7528d60f5856a94670f042064a318836111a517c037006a03aa27cc33d068613e2190c321063e0dd2516c4b910a528ae19e8341081d28a6023801f0381289e49e848293af118c4eb4a25928603b20aac20d02aa0a82090c11f024215b2511c343068215a2510c2b705721912142c54b07f60a123ffc4fb09ea0d3c3ff4a1f8a960a0c50ec4cb0ad528562488435058217aa014c0290ede1dec3c387850eda28542b04a0b8ef2282a50ac7270ee61ba43bb858f0b0216343b887890f061dd450a8a12943713042254a19924223344a54a178be21b6250ac54b0a560564135825b01560f3444d862b0c5a18cc44081f7116217a433e823f124e15b42b5810d07a210440f8848501021c22509c74914231dac3398a0f817e28360c7823693cf14ac06783f713cd282e008867292df09c44ed4029805225bc3df4a098b26181a503c47110ad25be014896f0f79281626385270ad1280e276856e8923124420a842c94030d841e0837693ff131424884f4850b0a142b649fd8596118c21b489f913e13d24fdc0110d5d27e6138889a93ef27dc42347ad8fc61eb24fbc35f13c127d6008869c93e718ac458856e93e309e413d85a68b370d542cd864c92df25bc2b049ef8a9609c439049ed8f62004435b496f805216343dd802912de1e9a4f5c67d081927a643c89e093cf0d7c4a589e5871e278e32f85da92df163c014896f0f51278605583cd06ed25be4b7872a93bf118421c49dd8a961c824edc54b00bd27662388983874614ea407c24f101d25be127820f0b021f040ac854b04e20a84315862f0c6222c42ff866900be1ee44b787210f6925be23483a305be275c3db845b130625ba100c449089a0804271496f89ea13ec260834d12dd275e16f893f13ab112410081a693a715a4452838c922716a4408c3c10792192a401c3a30a711ffe26285ea8e4314a448942678746026e234853a80bf149c263856a8053017c04d88410e8a1f64434826700511be62d3863f05691886297819f08ae104c22341f587461922014c7f1005207d4436872110620abc155890b044a1e8a0fac1f510ca181e23b853683eb1f64140824d105e204438f81f512d2268429c426790d2099c014c0a1015608dc3b386bd0052046a133c7f10b1221b4140859310ca093441788110e3e07d44b4893d1242213437c885e83eb0934140854b03f614ac30b88810c26250c0fa86d90c3e15b41fd85c700ce173431086070bca099c401409b80be026c3ff87d683bf00443e3409b80be026c3f781df050221ac2c2856083bf077c2b049bd80221ae23efc0670b9a181c2f281d5020a09620efc83f03be1d0a384c3f507f6232a30fc04902ae03b20efc1df0ac507d61e68151049a07ec29585db0caa19dc3ef83d1081a104430983f50db215ac26283fb06a6232a0efc7a10fde1614435854b0a561644431824d10561c6c406848f097221540ef81f5110222c44b4893d124215b4425885d018e0fc448e41f582a202ac126854b03f6176c32a867703ea03b4073817f0302012438441df8f42077c3b24407849a03b4073804912e907d635386830caa17ec22d8525049a152c0fd852b137a10d421686130582147436c83770ada0f041fd84070c3d026e02f809b03e906f602381bc93a31e543cf84b1139d1f7e12681510fbd273e008866a937b093422d843505660b0c47180490422070248cc36306ed202e2c785810fe51eb600886b48df7163c3c7409b8ac2026c2c785811231026e2b0858f0fca09342c785810b1a1f743f087f30fda14ac2a586fb137a1eb4126854b03f61f843ee86f7139e152c29586110c2e184c405861d12861b642f282550ada049c1da809a937b09342a581fb0a561f8437b81510292055c2e680670bca181c4e788038a961844309861d0db20954493856d0ad60ed424289bc8df709342c785810fe616343f6854b03f614ac3f087dd0dee1bec4e882670f5b02ac40183cd0f5a0114023804911c6220430987fb0db211a42b584c70fd52746126854b03f614ac3f087dd0dee189440589cf92d224f449087e70df21faa405c6170c2619f436c856d0ad60fec1fa84c50b9a16941a983c908211bee0a8814902ae099c31185c883f714ac0ce84cb047e229c2b541f58df61cba02fc05f0f42017c43487d704d61d0c3ba81df10161d940c7889b046e18ac3188027110219a42b18969127a123c25984b910962174431885505be083c22d84f5098211440d381f503f607820efc13d046e046c0ef8562827b02fc35c405f80be1f6409e87a2902b11a4409c3a30a6904f609e88408907152c2b5825903de121403386a309a504f613587450eea04f43b3814f0156226c315862f1102177c4b4893d109a217c1d18814827b204c35e405f8eea04f402f84830e5a15842c0858d0fb61f540ac852b04ee083c150862b110205a449cc9cf0fa5120e24188130d75120e3ba85610906204e02b80bf0235120e2c6858104d6120c29981590026083c150862b110205641358013041e0a844b4893d13a214ac2a5823f032e18ac458856b09820e8c225884689071634409848291e7031c4904813910218ac13581590542083c009409b820a026c06480e6890716342c0826b12d224f4241884f10c2219c0ac820f0ac6) (q (ReplayFast.packedGroup 6 0x1f2432f88b1164215c40668b1d056a131c4948aa904f22c562a38b14963b190431f85d113e2132c2b74b1b881e19dc440865f1636130426387d3163a113c16c8b2187460ea43e787cd0a522c7e1af838c963b065c3d3852b04ee08fa58dc40f0cee22c42b782770f4d23fe0ef8b0f0b0223fa58cc27904160a82587cb0f0f4d2c5e23487d2962b15244654b0f8a7611a40ef85810fb6247c3e182770a56163429d84530faa1f4c2638b0f08fa1dbc0cf844516271a64588c61912792c3e13b85190826017c3e886df08e618640b4876e91e30d4c47841df83be181c3ea45098a3a10ca0fcc50909fe07e42724b0d88ee204a585ca490c56197c4588b07871e146c3904b038a2e2852577c4771209077e0ef8ae38ede2b3e23e8536959b22f415041df83be2b343e6499b875225720efc91f0f861e9c12484e70f96157c567874f02a61e342b084b9095212ec3e881df07722bbc23487d30826266c57187da95df09242ad88130f9e0d7c482872d019e02ac4f0865712952b3e2af8acf0f1a1f2c2b084bb15dd2bfe43c83768d1f1a3c221491f92ae2bfc4ab84710fa2255c2c78afd16062c1c23487d308261f3c29687d50e5a114c3d3819f019e09343c6891f088a1a64584c6190485247e2b087cb0982131c3ed891f0aee12a425d83b903bd2c1e23b8956960b0a2c2704b03875e1e4a580c51b15512bfe23e876e95fb163c4014afb86be0ddc1c68af790f21982577c3dd03bd2b8e2bd857704061382567c4a90f192ade0a783770cae039a55ac20f125928ee107827712be24b22adc55b15de1f342928ab68ab72bbc3e685230fb22b3c51d8af70fae2ad457d858f0ab62b8a57dcaef0f9a14943e887d715f311c429b4af7959e02e43e34af58b1a231255fcabf09e92b363c6855f0ac212a45664af3871e278c0734af18b1a14da55ac7d7159e2ad423987d10a4a2bb43e64ab5956a1f4429287cd15df2b3c576c0c30f8d2b363e583d915992bae0a880e6956b062c5678ab508752ba6255855e95cf24f4572c8830541266e22c820f098e266a571c06b00512b862c0853695af16042bc4acf95ae1f342928acf0fa12b7e239853695bb12242af489f913e2aa256dc189046d2b660c2878c95af1f5c56b83a907092b5e3eb8acf0fa214843ec87cb07520b241c183d907c6077c3a787a715821dbc56b87930f852b5e0a98ad715b209243ea820f054218ac440893d01361f4a56cc58d15a52b5e13b87db15ab160429c4ad38942157a568c92b04852b2e5658384959f08dc0c8878c959b0f7c0ef4acb85aa0aea564c7a70a8a1efa563c5f10d952b1613a8ac382960a72534c25d14d12b0623e853a957f19a431849718a4602ac1eb897114e12a7e1d08394940f145c1af8363088e167431e82da934325a454f86be9337149c0cf8277054211142fa8630824b042c086812500aa17042e4471f8e3e1efa467c9430cfa039c4cd840c8e3f281c0558151079a26845608453105e1c7c292847d0f0e11dc234886510be104c297819f157e26a442688cf033e14bc2098399072e0b641f8844713d61a5a55fc19f0a5e195432e88850b66068c22380e7148e033c065889505b526863df8abf049a268450349af8a3a27824d0c3cd015626bc32e85b302a2039c06789a09583093455fc47d0f0d2af609980d6935f14944d489a086b317d430a40a9808e02a4076422984520d644d74abb8a9e15042a1864a8b5b16b435f4ab99182156255bc78d0fa2064411b843d156b00b43e34a838a7e114c23884690fa21f4c24b84130a9e1b1436586cd110a1a1c3348a8308592ace0b78ab1916a13d2557c5df0cf529a6130878d0e9e29a4556c18f0f8d2aae43d86cd0aa12aa629483f70ad12a9e2a888b509e529fe290849714fd2a961268a8894fb148c05583d714fa29c24eac9d508992a8e32b80e8937306444dc4aa1885614741b94a9f8cca185a54ec19108752a6e11b8a99832206543354a978ec22a5605f86a095271d3405f86b69523148c1e58a7d0a9d2a3e126824f0f512a361a9815711a52a2e07e8147021509fe1278523079609fa06dc3cb06be14a41fb897b071e036c2064a8985022774543c8a712d12a162c4853694ff093c53f4a83898e149c27a81ad08890de632c8687086a10ac0be851d046e02841bc488d8a460f2c4464a81850224f445389da84ff151412e8159041e23042a9427d84fe09f42d34a7f8a8a0974107893494fb1b2c32c837494f705641e5841106e60c7c1aa4a7983320374121422585560abc112890a94ef0474095840c94eb047c1204a73817e1aba538c54504be225a537c415085529b632384170b3d29ae11c81be943b17ac51f8a1d119529a651d823694cf1a1443c82c303022522532c2810ad5298e14082588433183410c4a6186c20dca267c4cf0ad5297e38b8809119529760a480cb01d505e6322817904b1296e24d854e94b30cf41a0840a94af0adc1598372945328a41634a55867a0d0c2794a3d882e28f2529c81f10021c3c4654a518986110a527c281047e25a40cb893f1099285611f87f70481126602b80308923124450a84990bd5293641880110d79292e1f8856c9493056414e49fb903227ea2aec4ab0ab9291e024814d01d9291625984bb148720a40088012945b12cc5164a418f3e12ac3cd4a3f85120a1c2e44a3d82fe) (ReplayFast.packedGroup 6 0x1f341bd83930fb614fc29581590796235c1fd840102aa0a8410385d10ca6233c3088617111219f42a7841106460d52200c7a70a5618ac44088ce87270dec3ea82e30f9a1bd420082d910f610243d385870a6a0e8c58782e70f9e26b429880cf040a2c441f7437b85c61f3420082d908121e9c107880f072618ac1d1865f0f9e0d7c1bd48cf88121e9c12689388727083c17187cd08020b6443d84090f4e09340ef87d90ab61f143e481590796203c315862d0c5e18cc440865f10f217fc33e8a8d11a60d341c980ad0e9e0dec1b987cf057e0b7c17d87d3008a067c22c81be8e9f0934581439385c61f3420487a7049a077c3ec855b02b20f2c407862d0c6621e446789a90f9d0b8e43d84090f4e09340ef87d90ab60ea429a82e30fb6161c3ea8159041e0a84315862d11021a14444839301821d3c1e982610aa6144c49cc93d12710e4e2ad8383070a0efc15f82cd0fa2125c22d8b3c85c715944ad89b112b61e9c29581df0fb214fc1c9840908020ea443d824d0ab61bcc3e287c905be1f4c1cb819f018e2a0c12287d50c22220430988890c561b640aa856b07f60fd44078a490982133426888cb040a09841e7874f0a9e0304247838505c6140a4adc7a70a56077c3ec853f08021024126856d0dbe18644b487cf05be256c3e9439387e2102420083a910f614d43d3824d12b61f4c16f87cf07262a1c3ed43938f4e1024067853108020b642c387d5041e0e4c588c80f0c6a199a4adc87b08120ea429a87a7049a256c3ed85870faa05641078ae692b71e9c2978409049a077c3ec853f0ada2c4436f4401881203644ad87cf15da1f343d384010fb614ac0ef87d90a7e256c3e7840907460e541f8856d0dba19f454fc15916a110064ad87cf10f610241d185350f4e09340ef87d90b0e1f540ac820f054218cc33e84010f9a26fc5a84401881203641d18a9f0732100406b4b51879610324adc4090f4e09340ef87d90ab61bcc3e48b510fb62d4c3088617110221e4332867d0c560554407820f040e1f542c38b3f0f9a0d7c35f8a7b07f2256a5a9c7a7081209344b44b518f4e10241268a869507067c541805e950f077c3ec853f0f4e10245438720962f056439080eb0b661b7a46bc56d11ae1032576c3a102812b1624a817f10e92a0e453824494d7165c29b498b814a02b42ce487b90f62c5a49bc24d0b66180c53580ea90f721ec58e493582b20a8a43dc20f0f4e067c2978453081209340ef87d90ab61bcc3e287c908e21f4424b8413126e06040bf8a8304e621ec30a8243033e14bc12680c9019e25d42ce80490c7a06fc16d898a90f71e9c541827504e611c43e8841303be1f6424b820f033e114c204824d0ab61bcc3e287c90b5e21ec3348935037e10ac27d85410a86012418f88ca9507083c3d38409049a0564573493588e21f440ef87d9092e083c3d38409049a156c534893488131e9c39684090a5e1f4c48fc46912991ac62c3853488131cb420487d10d1b11c44a6440988121cb40ef87d9092e1a32204c72d08121a363ea847712991026396894d123e1f0c0ef87d916a21dbc10787a70492156c37987c50f92114c23884690fa21f4c53486b10d1a1a64348863511120a8c20485588d1b1f243e286f30ab6077c3ec87a716a21dbc48f87c30492083c3968a690d620d3c1a68413033e0ebc222844709860b64346842b057e2bb417987cd008a0f2c0df8559111217f2346c68d0d0e18d43658ac50786156248fc72d075e247c5a8876f0f4e077c3ec855b0a7e14ac5a9845308ee11c423487d50fa21f4c0cf84c70826260654184450d261b644c04b53929a1cb25a8c94f0e592d3e458805e969b161c29b4b4b8b0e21fa5a4c5930a792d1e239853a92db11ac29d46b189f625ac4b686b107860f3c2a0863515892d1643c8372958b0a6c1518ac504e6056c4654b4388c214ea51dc24914752d062c48886967f0ea4488496b92d6156259ec42b167714642a74b3987960dd259bc47d16592cd62658b33898a232a598c35f079625fa597c477165b0ea429d48b99172154a595c8b113312ca60a88892964f2b643b74b2588d6113a591c8cf0d9d2bfe57f867896430e8c5604b1d88ee1f5258dc54f0d8e102a4b0c4550a4e131c4b049c988aa2722583c159041e093c1514aad86be14b4126819f019e1e34583897b01422ab411b4b078c1e19524c0c3bf03be1f6455483cb07a61f3c3e6874f07422602576c2bf15da0e12501c0bd0709247e3ed88ff8b1214e20a0c399072a050406b47ff80be146422146ab89da23c42a3856a865718bc33d86ab0db20a842b787210296056c26584c50a92232c3ff88f10656102a45ec6170c26199436c8b06881f22f420741df9406077c48f87c308fa23fa501c53b03be247c50187c2961f0e8c1704a03875e1cb412587a691ff1dbc12487a683bf077c5878533123e1f0c2c685810fb61f5447f8a0302b20ebc39648b7916e0dca501c6f30f8a1f2458d8353069e0ebc1d183a90e5a1f3c3e6835f164618ac33b8b19081a0f04592889511461b6458e827b14060a8258ec529163a232c15a8547098a274a44ac3a30f9e14a41d487cd075e1cb437987c9164215c415a80cd11292c9637987c50f922c9436e86650d7e1e9a592c4c712522aa413d854711952c8e1d187cf0a520ea43e683af0e5a0d3c1a986f30f8a)))) (q (q (ReplayFast.packedGroup 6 0x235a5aacb370f652d4e29183cb01bd25fe291897e96a32c8439d8b011693092c59087b4966321942c0886681bf103433b86790cbe21e42b880df13512c9e420858d10792c763d185810f49170e24b85c314512c6e58d85930b1e219258dc7ed0b1a1fc2588c9390fe6161c3f64b058fd2164c4294b0390b6164c3f54af795ee15c2580c7e70b26212257fc18515b311f456c4ae38fca163c4204ad98a760ea43cb4abb8d6a164c0094aad85760e02543ca8703121af2543c1890b1e1ad2541c185031219aa53dc24b0f1529e612586b694db06143354a31830a1e3a514c521092e27924fac52b147e17241fd856c93cb104c22a842c938b061439449c395fe1032275c53f07ee270c55484ed09d62c6a4e1c6d70dba222433e854f09e2102a4d8c52316611f5e24b853f0fad26b629389c8932b2c8439d4981966e1ce24adc7f304961f0249cc5890b26219a49bc5290a4614fc1fb83cb0e42235c36b80e310f226a2485c7e50b2620f2469c52910821d6c1fb83d311ad233e12587ba916f148c53847d78a9e149c3eb489595922cc443dc0a1046d1fee1a583490aed198e1e686628faf131c36288850fad0e3e1fb84c70fae1a5c34986650db22c041c742478502091a3ebc41308aa1112185c30b068a0d1c3eb82f08fb3097449e892b0aa51f5e01282d68fa30f5c4d447cf87a622e23acc75913e91f1649e89690e7d1dbe16783848deb25dc2a746f38a8212542a843c5878a0fd420646d5882a29b231cc4c70889156e22f889089630f94258856289b3079c0f084a303b10ece0b183b2881313644e143b382ba01ea1b2c3b913762c142bb427382aa1f5a0efc5b301d1061e28c855682ab1e9c204818704961f0c0aa876f0f1a08840c282370f8e008401388f70386078423581a8830f05543b7847d03be1f641d9804502aa1dbc0c38a690de61f0a0c3c6d5076601140aa876f03be1f641b282730f86164c3ea84970f1a1f44110818684e709cc20487a704ee1bd413987a704ee0ecc02281550ede22042ad8197038e0554593455b8f4e1bb4139436583be1f642ad82730a7e1544367867d0d961964362865f02aa1dbc20483650f9a036c31c46f58c562922379c8f70f191b560aa8ae284e70ecc02281550ede077c3ec87cb0dea1f6c1398a690f86162411582af0552242c046878d030a23a44c781a903c109ce13981550ede1f6c3e186b18b122b3a139c15504e60ecc10280450ede1e340c2847d039509d61d0838284e70ecc0aa84090f4e077c3ec855b0f921ac4315862d0c662204444867d02b20d943e683cb0b5e154c20880ad01ba144c120808704e609d42db46b1926a102233ac3a10a7508ae115821f0b12242c15589330af50ece0aa876f076618e659087ce8b871a240b745af911221e41e589c4880321e444489c487670ecc20487a7019e1004551840106be077c4bd87d8880305543b780a115b208da1d9c3650f990e4e109849b0da90d960aa8b370edd0b8e0a483f913ca03aa11dc0cf0b661864075811f12d1055611d87d308d21e9c20482e3071605543e181df0fb214ec54289b106ca0ea40ab87cd079616b21b2c7a7081209340aa87c305c62a143ed8a8705120a1c37987c90b4e18fc51f83650a7614c40ef87d90ab61f141d487cd07960e4a1b2c7a7081209340aa87c3047614dc1718a850fb62a1c14482870b261f541c589b10a76033c29881df0fb21bcc3e287c90c2e0d94332804911290dee0ce81990b850d9629f86170c26250c332867d0db203ac1c78aa902ae0d942628b3511e20f3c20542e38f9e08ec13387d28477077c3ec87a7081208ec1d487cd07462ab43e7423b82aa1f0c11d845308b22d243ea423b82aa1f0c47f87db0a762c7423887d10826077c3ec853f0f4e067c297855b098e260211cc4651329055643d8155165a1f320aac40910f61e9c0aa82770fb6056413a8273049a077c3ec855b0de61f143e483cb06f617242e886390472145c298852f04761f3c3e983a305be1ac43ea83b301d6011417c82f7069a0afc45b88d284731bcc3e487a702aa09d4139837b0ba219043e281df0fb2102443d82770fb6172417183cb0ab60e4c3e7823907461ac43ea4393849a033c121819f03320ad44c583ef15ee26a211cc20f0de61f243d3815504ea09cc1bd85d10c821f140ef87d9081221ec13b81590b9218e417183cb049a156c3e782db07460ecc1c98045008e10044a584070ff6031c11c888511fa1f4c22c8a308803093453c898a876719d41e581590bba177c43c88890cf62a7c20883fd069e0ecc5008abb06e602b424b82c687270e8c20487a7049a1bcc3e280eb01da031c11c898b11fa1f4c22c841b126e1a64223437b88121e9c0aa8159049a077c3ec820d00920dec3ea8a8d0d0216cc49b80eb08b2031c06787d3139a1f3a1bdc40903be1f6443d87a702aa09dc3ed83cb02b209a42c3853507461f3c2d683f10af50b8e204887b0f4e055413b87db02b209d4139824d03be1f642ad86f30f8a1f2430b89430cfa0b8c0248a8d01d61f54067858710261f3a171c1590796185c33e8411153e18542d78611111221e42e485d10c72194c171820f069e2aec24b849309de17ac51483b306e50b8e0ac83cb0c2e19f42088611111221e453d83550a360c8c2a7415588121e9c12681df0fb2156c37987c905c6) (q (ReplayFast.packedGroup 6 0x13fa149c829105a11dc416882906960d1403784ff0b0e20d42c688310a060a4c5268778852714fc12787370a7622ec1d38819103a0f2c094852907ee0a5c14988d6949b088c3ca49cb86920d2c5c748ed84d628e2189c15b0ba10bae1c382eb07050c2e0cf823c838b063c16e406f905a20a40378821095e1e52037c795038a20a41898a41149a272c20f81ab17261f8c23b894d0e6e0564037881906160f2c1d187b1103a0fdc2d6406f868e01bc1a283a905e223b4167805297270d141a582270b2611dc28349cb906a161c3fd41c590521de43ca882d08f2088c0c289cb0389014602888ec93970d1c03c834b0892272a5c8c347069611225c7c2690afd0a660a7829883bf033c0ef4b8d86960d2441a85810aed2e2e291852110712e0622d852103020b0c5c04b89910a22c44b08a0505b226fa5c3c85510c6125c43447218a7e1c825c1cb83170a214422c8852970b115c22d885a97071dfc3c184550f012e0624b843496ff16045bec55f067215825bdc8590b0e214a376c2810dd921be1d4886e94cf02b45334919814a24625bcc10916ef2a4c35b818f0f152a4e549823696eb0b541c345698ada07cc2b44b7382ae01240754b7180ce1a8a37ac87911121bd224fc49f08712dbe1f083db13d92cae5248b2b0c552c9e41e8b2712211bce29f86f302de154c24e83c311952db6466824096d72a1c35e4b13831e1af2585c2690af52ade209852b033e115c5898446848b03ac46682449437065c50d4a4d896a128c52646ab867a1aaa50ec52b1439281e15b8a06916b02ac55b46638a4a22d22b8c52916150e36298866282530f2c291853f0aa61b144588aa90cbe0d7c29483f7071a1b2c32c83730d9e19f439081f30ae204a41a18037081a102c04485a70c7e0ad418f85c70c9a131c1aa432b87ee0caa50eca2314391a262908688940f14745034a15849a2852527c52b149d2ade2918ab6871f14b41c74a7b8a4629ea585c3f716150de629283788923149424847d984921f62486c52912191bd629186f486cb0c641b24b3586862cd2478c33d11e10dee01c837a8e9f0adc3a74ae784922b9a50cc24b1431274e29489d28e130d0438446c191da1b022acc5210ab1269629189a48faf14843eb45af8a4616ba5b4c5890449297e4138a5e96cf06ac01449e78496279a373c6e90dcd262612f89888de71484379430b861623b2123c52b048d2d9606c80de93a329044e8440988ce1022539c0c114e5291605a8a36948312a45224a2d945a29024e7c795139d26f641689bc961f010c58742e180860b825b1c835002219fa528c36106c616a4320864b05b629425b0c6190be52ade1eb8ab696bf16344754b5d859a0e125adc4a90abd2bae0678aea8fb3151413587d896ab21f40734b53891e15525a8c62f05412d26543867e93430fdc4d04b3385520aac10f83b295ff00b421d4add8a7e15a256dc75f017e1a52559c2af05520a2c1d9497386be0f5c055897295571ecc12587e4954315ec2bb820315ba138253dc5570d9619643438aa094e3030c35d468f8d1e13ca518c5790aee050c20149a590f222244d24689870a0e0c15f83bf08561a242aa498184be1d42363c15107a6104436385548ab3125c5558a288aab1564286855491a70d3402282f4916b125c1e584f5113f22d42a7427988aa131c44f40e38a4e09e4268856a81bf2c8406f873b08fa234c3a380e30e8a0fdc4e2898101421cf451b8725166e255c39c872f06be14944e1c153079a270a4c0c18b138a10ec01686ba81c7037c469874716421cec071898106be28c432c897b014227164e2823694630f2c29183f70a7e1b2c33d86d90a9e102c2748aa891a7037c23e8a85166e14dc39787390b021d1429183cb138a234c32c86cb14d2154c2a2815491a72c8439d835f10f625ea070c52901c1037e06f847d11a628c45388a8512ae21b2538c7f315c21fc2518c8d301be2c8459b8a710fce1f941af8a31046e1ad40aa80bf12e21d42538cb2108fa2a14427884306be256411b815512e219fc05f876891a72c8453d88d30f6a14a40708b5491a729ec29f854d164229c457f815505022cdc41b88d314e608da469c75b02a2234a538ca7b1642038c29580e10ffa1c2c40d8ab30eba05540a883cb0a4614ac29f828114e225c446b86c50d9e0d841fd88b10cfa287c2b58a8d07a22cca559c6ad150f02fc56d40e187ee038253dc0df164211f453d852b166e14dc5718a87156621341fb866315ef1d9c35e80bf046d2ace29589570fce0fdc3318751046e02fc35a466386be198a53dc47d0f52255c3df40df8496037c5aa48958a42125c55945c38a42170a06fcb4901be11f429b858116ae037c23e85370b02092c2918a7b030a29a444a495b830a08da06fc29112b614a41fb8159049624dc1e680df0a1a235c50bc27102a924de35b8a9315b5038e23e80e30a6d24362a58a1713dd233e1df856081c72d444678b11163614a41fb890d0b261cbc0708b37121503861af8b5301c6038457b897a921b233c5888b1b16a21d040aa8b37107a24dc14087ba919f2434467874096b306143cf490d921a0a445a5895b0e8d24364868b590e8216343a24b59921a092c5ab858d0f752d5e12587be921b2d4429483f716ae24340ac8b5296af26041258b54921b0fdc29f852907961cac13b890d052e) (ReplayFast.packedGroup 6 0x111c399c2d90729052e42a8bb104ee1c6c415838b0296217439986130db21902399cbb104e61ccc49046418ada13462a582728297153413b819f08ae104c5cb8ab70c560b6c31e86410c4624f430a86130bea1b64222856d09a2152c0a5826505392e860c08bac809b1e8402686b8936722044d9499f933e09024d9c9b315f7031c12040b3832a1a82026c04d01650eae0438410815f0eac057488391061bb2481c463120502be5d08afb015e1db43bd874904ee0f340a98785074e1df41fb8baf91ae152c0aa40af875e02ba1d2c26107490c4e51c81548297052c18943a5911e26d2057cbb115f61ef413b882b101a20fc3b283cd02a60e9442583f706be22cc46b86770d0214344408635138621c415080af041a2eba5dacb2515352ad64d1856a925b00dc01c823c8de7148412e8947125a0834379455b8ab609cc431825d15692bee1d78afa976708dc35a818f0f1d244e20a891297631fbc12487bc95f702d411b8ac38d72063c3d045d5958608da15ac23f04820664068859d0b4618f42ea82b501622bea5d7c23f048203441bd4bad858610c23d3c27704e21e9a5cfcb9f107d2eae10287a1095e06445d4c1e700ae1ae20c9c0b90cfd02ce168819301652e9e0b580f8974b00f407b4a3387ea28ca1b3c36701320e420c4c1890d5d2e8e28d8a4b0739038e2b580e3099a1c222b3c5190ace11125d0c3af0fdd2e7e2928854943b128450e4295852a10325cec5630ac212ac2cc4b9b87ca2d8a5ccc15304c21f3a561c6ad031e1e6213dc27b15852e4e1fb8b1e8df30cfc37c4b9182fe167a4f8c5a713e2081c1504b6996d215825c6c79913de1e325b4c56309661662599c14b08192c9605c86b892fb28e436989ee85f3062435c40258a2e142c15f802506e60be432c834d12f9245606089149567004435d40bb85aa02ea294c2d5032610f20afc16502be01ea25ac86d0a522132251c7a1096a128c4de449992c61d92059c0b30931230625289ce8feb054c46087788c6f004434a44ff8e921fd43b5409789fe025c28045bf8c6e16fa558cab10aa1264e4c98a6b8a4e14ac3dc4a1d87ba2d8a4c8c9910a5614a43da49a78e8e14ac39540b7877e0f4c1c180b70ec911ae2b08b7d0abe1da423587a4932f12a44de498787ba0f944f6496387ba0f944de48bd909614b442e41198b06158208bc117023204cc046816c914b0f742b0483587be0f645b1483186aa102a416c0110d4120962b08b7d07b226f2410c5830ab90f8e1e583e2903b00fc0218398903311f43c447fb8ac212a41ee89fa89fb139c2af856109fa12844e883b90aed1fd61ee84a9141517de2fb858913251f8e421858110811f2e26d844a8f630df421b440f82b2103c14e47798a26142c4c3400d801a2aca39bc00d166508ae006822a876700341d94225801a0892380c00d16d1004600680108bf300344b14095801a025210ec00d043901ee006807a8bef1ea429787ea8b6f1ea429887e688d70f742548b6288930e04016838288130f641ef89bc87c71fec4bd434b892e163c42f43498812119c16f8395134e0ee44de434788b610b21a2c4c1157d0a3e2f28104848f16343b1423190ba212c49f885482e720fc3b283e310d101461d189b2803f0f8c1ec83df0eb10036006882d02e614ac3d8400d905a00340288736801b1ec400f80cf001901be23588ba801b00343f1817300de20943d882770ef20d1c1a58b25032e007c0e382470f95071e1fb88bc80df1de423e806f165a2062037c06f02e600343f1801f00a21cdc3d883f704ee1afc452892880a31de423e83af00a1007e00f881c834f07240e38185046100363bc847d001a255c41841838b1e2b7a0b9c00d171a20c206dc0190b6d027e2fc89f080f306245ca400d801a20b203bc4931439003603b800d0fc60d241a588350b1215da03bc06f17261de41a383450a7e131c00f881d15521b5c23e868500ee20641d482f1057e0b3441084970a42104c22a842a80ef14fc0378b93098e007c40e8aa90dba19f433286d710f21de41a2852306be0f2c06d83730e6e0afc4cb401f96421de2006c779105a0d1c1a5800d104a11ac224400d94d21ec43e5826b0a8a01dc410852100de125c2a886c503ee094c12a86cb0d0e069c3fa870108261154514852f0856191400f8173013e00342fb818280ef0a442a6806f09ce1de403c807706920d2c4168473051e15fc5354779834e1de251dc35f12fd069e0d3882c9397083c14d4297833e2722149c0bd075a2b2a0d3c293052e20c42c0883500de069c3f187b104922e444128795950209ca14bc06f034e1f8c10787b104921e5414b882514d228ec41a89cb12be0a6a5cbc88112791e560d387e30f620924037820f1042148403782dd892e071649d8272834f1ec41498589106a06ac037834700f20d2c3e581a705ba11444128a810f2a09340e28737172b02e411b4b93904a2e462348b90971f25e44074a4d910225a2491c17d10f50a4e30087370f6214e41d1881d052620a655282728ff7248c2a7417b882e05ea14bc46117210a4e3fd883480df20a4416834b068a01bc14987e30b2614141138794852720b4414834b068a01bc14988310b1a0a5a149c82d10521ec45268587106a09dc29f8293105a20a45348477165a253440c888d0e6d2936416882906960d14037829788ee))) (q (ReplayFast.packedGroup 6 0x1cfc026872a86570d7c195865906ed1cce03c891703560284395804d0e7e118439982d908760afc1ba865513ae197c5c9873a922f01e445648f180f208dc394818f0d75228e37087310e6a0b6416f873b1726228c19544b9915a1cac026873f13be12e439448ad83221ca2418c0790e85194e2e887090ca620c22dec41101da021c1908355009616f432946f38ad61bcc2b6460b808e03b2123c3bf079a091c2b042178c16085a40ec3c9069e10423ffc56b0de70fec59a43e587ca0f7455945d98b1a12c42b0855f07ba128455945d787ca12ec2b145d38a920fd42b642958a920fd414a856c80f301e42b7c1930acf08dc33f818f0f49143e4ac8b950cfd142623c853a8163131c44288b10ffd01e603c802301620eb456044358a9628e44be862b108e2d3c4244395840a0a6a0c4c0b512b502661e58523136a1b3c33e83130d96196413b86c511621b4431a8881125a05a404c40fb8d0e1964284837281ab1b1436886cf116218d433e856b03120a7a03cc07901f6008a03cc07901aa008a057cb210eb901e605782770162008c03c82bd086a1a745ce83f107ee1ab41d38394886b02d45438a6d046d026611f809904810c4e1fd8b32856b0a840c4c41103d60ad20b4c15b0542022c20840fb8d5e06245ca40d580f21ad2058c023164a0be411b4099816e02641bb851b062615ac2ec81f10b99026605b809901aa175c2ec85d30b9a02c40f8801d156902de1a183410add02be011878b030a2e5435b404d849209dc07d81688047008c2b3881c8047008c40e80b70ee202bc37987e7009a11a445d404d8f521f0c14080bd070a15343f582cd0fd2013449488ad052d10be217850f086920763f780b7815e02dc4c28023103a02f45cb481d816e02bc379881d04921ed40aa87a716f227bc3a686df02a6096c31a829f041e2b3240ec6f3016e008c05781550f4e245c40e88f112fa02f411b818f0d3923c605e8237031e1ab240ec79912fa1d2a390cb5f0f751bce01180af04f7207405e8385046e00be01782ba816f02dc478878517621ef4434884b04ee1c8436f86d70c6a1864444827a8ab7054c130829c84f709dc3d0871b101a20ac49e885d0ab62154139825d04f61bca478c7850f7a09dc05b8023015e2ec442589170eca25f413940bb91e2134c18486a506a2174205bc78512c2008c0578bb1016e21a429080bb10a902de3de886904ee14fc05b8bb713320fc4139825d136a1b1444088f391e60e5a1d2c15307a60e92525cafb11f9267e3d1825d0f1925863c28023015e2ec448b87bd0eca09dc139854b147218ac44088b11496267a05dc0bb0d711cce23089d48047008c2eac78f13661ad2026cb1b0a71008e02680af00461db45cc898504ee17543c18bad07e20fdc3be853b02aa11a44ec87810efe276c36d85f50e662582369ca390da6276a5d6c77b04ee2e761e68153175d2c5659a8b150ad52e660118749016a2e5e11b87ab8ce6063c3b5431386be0d8c06a4023809a02bc01187ab130a0c4c2ea8b970a762e64234885a97330fdc29d8b9908d2211a5ccc153049209dc10782a1029718ac440814a972f092413b8883833e05544418a388627092413b8b99062618ac5cb809b10752e662ea8b99173a026c42d4b9d879a092413b8153041e22fc1504b99849209dc0cf80f702a927ce05c80128f57008c02680af0f6627cc1fa83fb130a0f340a985390b1a1eec107815504b61e9c2a587ab0dde0a7c3158633116219f42b58a1f098a23c420849f3815e27cc3df853f0a462e624f9c7a713e6026c3dc49f393e62b362ea87ba93e7054c10784c70ade1b7c31a829f04b605524e3c20f098e27cc150402380461d2c34e89b3817228324b3c58d1191008e011804d0acf02bc4c240fb8ace24f207bc54b0dda229c2b64023809a2ddc05780f7004603ea2eac58d0a7103ee05a82370a721634009818f0f3d008e1fb8023016a1752011c24904ee083c1f88967110218ac1508145016a08dc07d839500460af24b3c24907e209dc4cf45678c261b6430a85f5033e11642b3805e92271e745af885a921b214c5af879a81ef01345bb824904ee02bc0aa854b0ada1b7c30c8921127a031c05a823701ee008c48f86a082d309dc263856f0dbe18640b4404d809a1fba438c19f138d1aae0cf86ec809b01343c2460d83d208fa15ac08b00ce1aac306821681a30fdc4388acd041e081c1e6827702a622cc46b86770cf2146c2a3854911622e5c43c856f06e60b04184404d809a2ec43de8277107e0344319867d056a21c61fb88b2856b212c0268bb1015e1ef413b883f01a218cc33e862b110222cc0a5c3f1133d034651c8272809b1d943c2804d01a220fc425886914d204a2068c83f176201343de827701b220ac406871b10960fdc1af887110aa2e7c0a586df0c32259c06886b9047e09cc00a8199121a244c15a487187ee20344158bb104ee052c36f86dd0c3219f4438896701a21ae411f8b9d002a0efc1bd815b08190ad636f8619127a0ad20a5c9ef04e501363c287bd04ee02bc5d8883f009a21a429f83cb0a46052c5db899907e22eb45348523079626d44d986c4976f21a436b888914d2154a0a5c27304ba1f644da885d0da218d42ad87a0809b2ec43de80af009a052c1f88bad05be0e525d6c3f110aa09dc42e819f08ae104c49e86150bea) (q (ReplayFast.packedGroup 6 0x1ba43b687730eee286406580c90de6232c2e685a70dbe179430d810504b2074c2cf80150ce5020e05f801280170344043801907820f241e68159014202b40528371060e020c150862b0c5e22040fb88b10bbe02dc51781550a960a14510856b0de6002a041c0a1060e0dc41b680a5015a0f041e483bf02b20554041850d0a9200d42b081690b1a209a0b4c54b0ac6121c51688e30daa2d82041c54b0416083c3bb86e90eda1dcc37986df0dae18642f78921047e05dc4ba401982b205542a588d707ea00640dc81eb010619340b441eb8c5e18cc2ef867d075603b20dcc159008e016c05083070a92012410682a10c5618b431786330c6a22c434285ff0cfa10441a8850d090e06e2023c21306a62554150401982b2006401a86ee803305540ac868b0542152c46b83fb068213b402386770d0219e444088b10b6621e42b580ed06ea07ac00c82b30b4e16ec20e821711c6117220ec019041e012a023c4ed02aa056434589f90a96235c1fb83f1008e24dc50c80c704cb02bc54382bd0d5a0e8c1cd404782b213b40aa868b0542152c46b83fb0682153413280470eda085c0f581e90ad6229c376404782b21a2c2a588d707f60d040ac82a1040e17342f289f907ea151c50c80c9020a111c02380ed0bb622040fb88b1144d09964fc8159054229242a588d707ea0d04107881d0eda1dcc1328a190dbe1b5c06485b310f21074076801906e9133e19082b3099d16f62c68b0c89db05540ac868b13f20a842a588d707f60fd41a080a1015a029418384ed0cee22040fb88b10ad607ac00585cd041e17943b686e7020a1bb40ba825889db056405280ad02aa1a2c4fc8a490a96235c2a6841d088f152424381590542151c10289f907f60fd41a0820713e217342f28105088d121e3c88b5f1011111e31f83f707f60d042a585bd06f6167c30886150c2618742fa86d90906096420d81cd05b6111c22b890d145a2bd42e381e30f3d107620882a10a96235c1fd83f50682082c107881d09da13c42e886e70ee60994325841d0dae074c243468b8a96235c1fd83f5068218ac3178633110207dc45885df0cfa15ac51780db014202ac05680a50d16002c183ca83046d002e2a5850d0dda07c42de800b060e1f7a345c54b0ad6235c1fd83f50682132c40e84c50de6193e00587de8c9b2abc076431387f60c4c46b86790c8321e424645c795ea09160c8879e81b71044519862b0c5a18bc45888790bbe036a01ac037006a00e412245478eda1176107850c8373029405680b7038206e40cf81991316167c34d864708ba151c29284150ad617cc240836f0865036e51780b706ea123419082b301b516f62868a150a931dac5af87828a1b1c843c54087810e03ee13b87bc810f034417f808681b71bcc267408781f61d941e680d1015620ac0ac854910c6021c36f86d70dba18d42d988790cfa0a8458c80ed06ea0c4c0b4820f01b5021e2a4886301f61d941e680d101561c6c40681590a1a18b4317863310f2177c33e848d01da28cc1898411103a15ac0438b348a1b14343b2454981f61d941e680d101561c6c415815909ce152436f86d70dba18d42d988790cfa0a840768375062610440b4801906420d542de864d040e171a2a4c4e701f61d941e680d101561c6c406882b02b21524316862f0c6621e42ef867d01da28cc1898411010e0c84267454981f61d94068850d93f209ca246c50d12ed03ee07d859908ff1e84180c56116b6258a07dc0d101f60bfe12587bc81f712e4068815901f60bfc3408635054208143d0818509662ea217fc15908220d3423d87a1030a088c25981e3091a258c2b140fb81f61e1215ac2ff146a085a132c313056a0bfc2b540fb81a2056412780fb0cee1a0433c88b10c6a21e43428a490542081c10687a104ca0efc5b44265816e03440ac871b09ce04242a6847f060219041fd85cd00ce1a2c31286a3173e215413282c10a960dd41b9856b1356115c269447f8f4212cc40680b70212153417f88d70e12158c23f896285ff152c2a3854904ca189c32540fb8972034417f862b116218bc4068159146628ac38d84e706261044327820d0d16133c5cf80fb10a9193e068824f05fe18bc0ac840d07ee212c1f88411062618ac45885df0bfe20345198a2b0e36139c3458b9f10aa03ec267804916e607040638457123a217207dc31f064603ea267c3550c9e19342f585c70a8e133a345c46f11221e8217fc0d105fe12e61df842f96d21e8217fc159049e0a841068207149228cc515871b09ce04242a68313081a10442d385cd0b8e17241fb863f0c4a1934132854b06aa0b6c17f8301063e0c8c5d5842f017615ac36c8b9f01f62152217c85508ae104c21786830d16221432d844706ea066c4c5448d89421232194c3290249034603c80d10e8612e42ecc0df0e4d12e603c80d10657092439540d180f20cac3a0883101a2254c39340d18b1a1ccc3988af50e561cf429285d90e4a054c25c873f08ca204c068873a89731764392872b0e66220a195c0790e660cac1e68725114612e439348a3948a271225cc20f035601e4418873309721cac39e804d08b61cfc23488a313a91cce13b872a865720c403c88f106561c9c5228725173a0fdc4ca432b91e220c403c87330e7a149422d87350e621b84050820f06561cec1d1872b009a1cfc4518140922f) (ReplayFast.packedGroup 6 0x8c03c852b132601bc3b6402380d609c41d68565052206ac011827b132109c619c806b0aca0a443d981d38a5601e2035c3390e721d0c0e98727075225b4035874511be228c392872d1642037c138406b8752074c393806b0a121d02035ca690e4e25b439f806b168e1cf20e9c1d30e7e026e1d4809a877b16341dbc3a90a71074e2b289a708822cbc0e9406b8a42149c03543ab893a10aa1d2c3490ec90dc61258b6d02dd0dae3de852b00110d2609e805d046d0ce6004852b0aca264c4c882670f790cae229894c8627016c11b411d823a0902180c881033a08fa091c8810246090215cc361076d056e1af82b8808f056c02342fb873e0d2207bc52b01ed0136293804c84b314bc12c42f98b222ba2171ca590ca50ae628b8a5081770d0c05d42b584962e3a0f5c15703d509c613884348533145c5d142978b0613f2066c0cd05c507ee14381fa8163149c05840f7850203da14ac2b90da90a3e13087f4831b063457f42658a4a2e8212cc45710e1091e19c84fe842f096c14c42138a4e0a5a06dca8f01b500ee01d86f8841b29ac2fb417184c21de20b7c14f0156039a04fc52307aa12742a74087829e02ac043406b88aa131c24b853f02de170c0358aa70d8a084c105833d110a22c44e4856b007205c413b809e840f020c18341f1830a2bda0f4c4b7139d074e48b87408387081428041b990360d7c19f83430682274a09bc14f015604dc05741b785660ae421541a590a205e63ce819102db2a5c11b41378bc2039a094c88b015d027e04f81a482270b5c17940d58f7209243c040b7831e1ae2057c52304c2225a04cc3c70aa501ae26384551129017617c878480b72a0c3d54029910222c43768a1b0ad500661d1847705f50026004817d046e016c2b282910012026400c802910d205f43c287650f420c042cc84b304462da408981e680b701ac00c82ff00ba09ca014c5650522002404c87a7003201ac03c812910d205f411b80a10972016c0ac871b026e0c4c01480ed1492203c2ed85dd0bbe083c45888790cf602dc14a8375099e1042035c0d500331e9c004817d0522159403c8155003201ac0b6805d046e2a4c4d080af017e19cc59086ac815f01ac148856500f21e9c0aa801902da0174004817d15262684057874882db1c9c451872512fa2652035c01900d6092c06d406b80320a442b280790bb100660b6817902aa01743d3800902fa08dc0508a9303a628644f380c7003202fc15e86ad07460e6200cc159003228ac050805b01320024148856500f20da403580c516ce00541df88e3026e289430b416982d21d9a0bcc16d02aa1e9c004817d0522159403c872b0e621b842a58237148a1aec392801504b628e44be862b110207dc458823f124209541428199013a21ca0b6c2910aca01e4127832a8253093c3a1410f827a1d9204cc099021e04a209bc05b036e00a4407410f8a7e043a04cc09905fe04a604c80d58522159441840998a7e035404c810f8f4e043a06ac54d0522159403c813701331534148856500f204a2004c565052201e41b4800901aa02640b6874502aa01743b387a3141e1af20b6cb570e8902662b2829106d203540048079013204a6534812902621cea04cc0990aca0a441b480d5001201e409bc24f01c2037c098877c81331e9c04c41318746261204cc56505220da409880988033056433b8681110222c431a85b3101e03ec106801881f702b4305409980f21ccc03c80090e8a148c1d2872b14d204a404c40d5801204dc07d883102b2093c415880d0e3621a429f83cb0a46235c1fa83fb04e6097406a89b4826f01e400487a7026d05a605f86bc826f1d0c43481318a7e043e534888c81a30fbc4f180e8810f2d54150405d879a02ac138815900ba226a004c0d1010e0024071c24b049e036e5b2876c80bb07ac014c6330cfa056418980da803302dc50a400b8ffa27344024009810e285c04380d100f200641df800900fa05540058029077e1584123858d0105016e0ac861f041a00d62ef8b5080531534183802902da04dc0988561038616343cf400b8a960174030805b079a056410982a10c5618bc45885df13ba15ac4b7856d098a0fc400580e70c3e031c132878100a21df2005c1f707820f241e680ad014a0db41b88a211022191c2cf85e7020a05e2004c0d1010e00641e083c9079a0efc0ac854d001605542a5800902d2043c0d581d3126e286401a80cb019206e4315888103ee22c437680b70ad615b40f880e30b9a0a3c24141b982b200d452482a103721b7c36e86190cfa1bb451581e9042d06e605b82b4821f152c2a68079005201ac08782070c5622c40dc42078a92152c0ac82a10a1a06e436f85b30c3203b40d786ec837315b41f881b90387158c1de8a4083731e7c2de8b8c82d303440438019077e0f341e483c1001605540048159060e14342a48a891432032c06385630ac2123c516858d109205a41038ae5128d05a6292854b07820f2452f841502d21b5c34285ef06d610ca0b4c54b0ad615b426683f1123a244a004c54b02b205a4004854b02b20a84102820f037224dc01a81d30de61b7c2d9861901da1bb40228197038600ac53641d38ea602fc15841b98e9202fc33941698a9605641838169001318ac31781f71162177c05b82850ad6287c5178b15098a002432741698a9605641508b19041e))))) (q (q (q (ReplayFast.packedGroup 6 0xc2a136c26d013907ae3dc827f10bd074605887be82f7177443c816f8156148c3e8412b806e09da094c78701630f5c14e81290c8218b204ec11901622034415871b0156053c01b804d024a1ef414e862b0c5a18bc31985e910f2177c33e81d110c605bc07688b307a20f3457581eb05e20274095810d06ea0ed41fe801b02f507462c1833881630bfc05841a18b820152058c119079a2034415871b0156053c01b804d0f7a0a5c1c580b110c6011c14e862b0c5a18bc31985e910f2177c33e82f1021a0dd40b780ed081a29dc1e8801701920ed41fe817b8cde19b4338863b0b76167c2f585cd058e012c0e881a102fe05ea058c119069202c408c855f069302ac01b8869067218b42ad4297806e1ef44258277819e14c41b8412982520a7208cc119049e036413b80df142509de08c824f0749046613b81190eca16043b2827706d20a5c29b856116fa0fa41dc846915410a5e14b8536823309dc08c858102ef1e8405b8176838f06ac1a4411984ee04642b0855f077e0f74247847f038e2b3c2078247041e116c0ac89350c6218cc334867d09ea13044038576881f29043cf41c78ac20f741df8b7d0abe00dc0e3863702b2122414e85770c660fc44f541c78ac20f745be855f11ce230208cc4e70b0604642af83dd038d0f1e20c8445090a173a1b5c465169909fe1e3840e84ef09dc1b580370f7e056413f829d0c562204204885f08d225a442683a305be0e64063823d032e1132204c037127909fe13b876716d61e1a13bc277006e0f1c564888c84ef10241b5827704da103c3dd827f02a909de40d82770f69103e01b8277067a0d042074359927a0d64310440988121d341e384090e9a1d5c13b440988120f1c3b68a870d6d102601b8159053a18b431985af0cfa0284515830704ee1db21e4c88f0aa10dae1b587bd078f00dc1dec1590b690dae3de8869105609de01b804d02b20f2c446829d0a26150c315862d0c66220413b867d048219c454f80cb07f90ce62d78868865b096c2354037809a00dc3e0826b0fb50bee48084b7086d026e23e8812806f049417d809b006d0ca623e8ae08137026c2c083270f79026e04d835f04d215ec2bc83f104e609ac194874d029e02ac0b78af30bba142c4f4409b86be09a406787bd0b022b5c2bd83f106521d3404d85250f6e239c3c543298ac2157c2448986864f09ac13942fb84e609ac3da803704e609a413587bd0b022b5c2bd83ff16fe157c24489ec806f00dc139826b0f7d0bc61e6810a84db161c58640af931602bc2f74137903604da071c477169900de139826b006e01343e0403784e609ac3de826904da09ac2a2825d0a46038c3d78159079622e41f8857b0b0e1eec13f878b006e1db40c28a9282ef043c11b41378ffa1c2c46541258496038c3de40af8a2a05dc121408581be1daa01bc3d7015600dc151862d10f2222424680ae806f04dc01b83d70156049436886cb0b6617b432c80ed021a0dd404280170651049609b803707ae02ac0578555091a19742d985ed01da04340428017065a049209bc1370a3622d215cc543078e0ae2005c00b101909de444809910f2148c2a98555134a295c2a083270b4902662918543013109c6511853f105d05ce0b9829508622b14215406b80d61d120e6c2cb079105ce1e38a608297063c0094023801e1aea004c0090f7a14ac13b802304961122026c009012601341b4854d029605cc0e6822384b609ca0e6c00900461ef413b8093009a052c125852b0892212c2b2829108121e84254855f0b320bec42e8a490c5622040fb84a904e2088c0c281e3039a249c13942718f7a24f43c2414b8012024c2b28291085d02c625987a0813702ac4e140938012008c434804d14d21ef4125852b04e2212c1cf8092809b00241b5883e801301345908008812709dc595814b1491002600483a915820132004c5651322002401180d9009a037c3d9845d106d013601180d901260bc41d4804d0b7a038c57682df01361db43c0878304ee24543a486d304e5026e02689d90046024c17883a9009a16f406c856515da0b7c4c982d901c62e0c3d3809b041e203c139862b0a96220445880b10ada1ee41f888f28137214c3dd8ab710b50136178802301c60ce404d804c867315944c8877d08ba1db2026c2f101260ef402641c789422742026c0230aca264407181590f4e0ce4026884910b6033c0e3830a809b083c026880f12f2211a19cc7b50f761ee41fb89c680a70ea402942f181260bc42de83a3004612e4127854d067210d43d98b2704ee14ac107880f0c56220452542f1804612e412785651322002441b87b3151209ca049c0930aca0a44098417585be0502049c56502ea0ea4241405388e20b3417b82f101262d74061805282eb008c2b284ad0a7e038c4c88009106e1dec3d98277019e05d221ac339086912e619c877a896b22ac33b44ad8aca210425a8008890f14fc2f144838522261222ec2770893033c0e38968888f0dfc2b04435907620f402687b2883b0da40e943c9895a10fa15ac0c30d7109ee1e3836112fd00a62958028806b00d407541af88922ab20bac175038e0ad40d7823c84e309dc067857083db030c00941d394e608da0bac277019e2c5a03cc17503da16aa037c41316c224f2035c25d0e59008e2b2829100d6008c0e987bc804701ac2b2829104e2) (ReplayFast.packedGroup 6 0xdc405087d30d8a1b2c367846b0d420a0444086590cfa1cfc00a897b151a1d3a080c83b05560a9c223885f02da217410282910f72164c581858910c2040415cc78104421e72080c4970a460f5c29f854f0d9a19a436586870d8a22c43678823100a1c4c5c28b81147a198c4ff84fb09960d4c1a789f50e1216742f58101057105b620c816c88d702cc207445d879a23e21cbc25f02a20e5a224c1850f39111e2c7885c872f0f3429189b11172211c1f8839d072e2c3c42e4435908e27dc0a883cd02f719640bd443181861a82217c3af074627dc39f441988021e72207c23701721a82204c0c1016a20ec012873e8803063c35043d1952e283435043bd84aa22642a8438b8b1215ea1b8c8b70fa50d5e3c0873f069b037c09e434988e223d20e0c1570092104404581c0868b1e7c0a5c14b046d03be0778abc859f0b3c15d4011863600445564339842206fa196c54b14c90bc6209819f05e10ca61eb854f0d9e02ac32d8374825711b409588c88643033c17b860f0bb507e61ab81f885e32c242f9417b8cf622a208cc7ed08ee0462072c5d501ca1cba08cc1190a6d049e0bd82f680031d4412f800082331f743f086f716362c443f685870baa1cbc3d480e5024e1f9405781190fcd049e2ea872f16221f0c04cc0990fce1ad41d0810781861dba057c3cb0a4614ac29f83f706be112406785ad0d7e0a2414381570cce19842e4861910f202bc4bd40e596ca2a3c3b840998f522a245528b650ee102063118262808b12d445440198a8212542a7400182a20f5c05585230fc21f7418586790822224c00c865d0cb217b436582f1021a22dc04c8553024e020419285410c9617142f381070002015200cc0ab07ae0dd40a88523091a154c36885ed021a006c185867908221b2c4f0816f06421fbc34382bf0a3a1f9c0a8867911260fc41eb8411069a177434880ab0a461bdc3f087dd0652031c072804504ce276459080190fd62e0c3f487710fda056c24b8a3c86531f9c1d183968617148c20042ff86b6141a17bc0ab15d50b1e0268843004a1d1a141c28304a607bc2b5402b80561ad214ec04d0df61e8213bc03f174909b6135893c848f24c40ca82bc829f0d0c5b884d4827b00940a78247006e04f43bd858116fe157c2b084a907b2282a09ec247006e053c09e8581030a2b542238236827b009413684e70b02263c5bf855f0ac212a409e89fa84db00945a5883c847f175c3fd855e806f0b1c01b877d0f0e09cc12e876d04d60ef201bc277048e0b1c3c382730a8a09743b6826b006e1dfc0b8826d0f0505c62c38b3e806f09cc163876d04d609dc12383a107161e1c2a2825d0ee61ddc17b878302b20a74315862d006e22040fb88890e92094c12a807982060f4c0b88555047e126c249807885ef161c46442c7848e2cdc13b4297860e1dea13bc02510821dec123802514d209cc13b87b284ff125c41c4277804a09ac59083bd106d09b62f18159111d091e0a78025107e1e140c28223856a08da0f8c4bb132d07ae2908174838f2d6c41241a188ea23d20bac26b1312222c2ad414f808e1daa095c4ab0f622082025cad31049011e3d0802515b100de06080370dd61df41d08aca806f11cc33a892f0d590096092804d004a21ac0268025008e1f6c12e886d04b61da45a48789065a056401b812b1662083c150862b110203643e08969058e012a09cc0bf0cfd04ae2c684b10ac228742af4025824a0092094c0bf0cd5009609c8025008e04a42c0855f091e15845bf812b006e09cc382825b16be239c25487490ec61d7c3ac8159041e116c1dc82a1068a15da09ec3b9154104e601281290b0215841ee81090abe123c1df8b7f025600dc12381590272139c10782a10c6218cc334867d081a0fc42bb84c1091213d455089cf0022116c4818694827329044e884a10f3d04a602381290f4204f405b823682570094194812a82632a1c335412b838e011c094c2230ec9045e2c188ea8163161c4884087967610b201ac48f0de9009604388690162219402380370f7e267c139825b0ece07c43c3820f004a2e3c426402590ca1e1c10787bf006e0da414880d902b20a84573862b0c5e217c1d188810bbe11a447e82df018e04e44a58035047a09040508045032e045c17b893f077e009419740b1810e038c434408794d2011e092804d010e011c3c48159006e0a74315888110d603643e0840912d2012e430884f074605d2023c04d010e02c443381ab008e2d243b4404782b200dc14e86330cfa207431785df0c5a17a405583cd021a03b40238017009606842dc40b1810e0134058886a8233163409840b1809a021c3e0827f10da2d7c3d24087824a021a04ec4971571021e043812b013a0464055814f006e02c413b858108d214da043c12b013a0464055814f006e013413680b1052e0e8c40a8581166223f409480c7041e021a095c0370232053c055812b03d602c404e83cd061609de0a787bf109a2bac43e829c83d704ac04e8119029e00dc17f827703d50c2e2c08aa107e2074217fc2970256027408c814f006e0bfc13bc58104ed0bfe01b814f015602c409487bf10ca0b1e1078ae6852f2c8404e427795420fc41e681d1917e0a72095c26d013a04645a581d1013a2d7c08c878b16be04ac3cc41d183d602ac0a7803703a202ac01b827f109a1e1c0678aeb119a)) (q (ReplayFast.packedGroup 6 0x11c416b4167801e059c35683c303ea1c721e1c00f00460b5c38e83a305e5059e38e8af9001e01a4039807111b619cc38e86950a6e1c7400786f10a4a0d7c0678531049a0b240cf83210cd61a74378800f0f8e0bc40b385450d790bce38e802300d2010c01e853d05e611dc1ae4075938201d2028c05100e90e6e48f8074848f091c03a43978f9601d21b5c36b00e900a6014807487271bfc03a438192ba01d21bcc9d500e90dc622088bc86cb247403a435788820d92100c20100e9099e13380748697266c03a433b931e01d211cc23900e90cde5a18074866727f403a433193be01d2197ca4f00e90c6e4eb8074860324c403a42f5927e01d216fc2df00e90b8626e807485ab137c03a42cb88c201d2164c46900e90ae62318074854f119c03a42a58882138213dc45100e909de2258074845b113403a422b89b601d210fc44105c1084622084e4841b117c03a41a588ca01d207cc8c300e9008e0118333066e0c44187871d0de201cc0388043007a003c07c82f305ea0e8c299847d08ee11a4238870d08061bac38c807509c21c44067819f071e15dc33f40f98dc6008c19983370e3a010c01e83af05e5008e38e81a501f21bac011847d034d07e638e807100d200f401f83ad120e2e9a0d3c07300d2010401e81a682d71c740348043007a003c36083a9043d008e00780f90dd6069438e86f100e601c40348043007a05ac386847d0d820ebc01180df03f21c8c544899c83f32a1438e416b81f21bac0d2871d00d2010c01e800f08fa0e8c36040f983f21c7400786b502d61b8c1d7807100d200f401f80f882d71c74039807100d2010c01e802511b60b241d482f306620e0207cc0f904ee29140b541f9862206940fc820d0e3a162418780730a6e11a42708a30841b1c741d188fe83f3069438c830f0e3a07e410684690e29083637887230a561c74039807100d2010c01f819f041a1b8c2028471075e1c441cd89ad0e1a1a4c1fb86d901962672106c7230e3a1bc4126820d08e21c420fcc073034a0c4427180430082113c03a87230e321c74378803d001e00fc0fc8711041a093437188d9075e0cba106c6f1033e26b434c861900e601c403486ed133907e616584368353003c0d4820d0d6a013439141a584221c8c02684e70e3a003c55d81a50e3a0844273800f0e46013455d8441062211dc0fc421f8d5e0ebc012802284231c7423b8b4d0e3908365a5871c83531c7423c8041007a08b20d2c9c10e2905e60ab841082cf175c2b08b5b07ba0c6a0b2c0ff0ea9057e1a9821109f503561e588fa80f3150c13d407590ba059c03c83ad15821f4c0af885f0a8a217403c871502ce01d43f588870526214412e804d10c2161c42d85e30da218d43dc826b01a901e63dc80750fd61cfc125804d10c221741ab87d302be217c2a2825d02ce09ac4118805149218ac316888103ee22243e2825304aa211c0b883a110b6178c428816500f21d820b2c16700ea1fac20481650709057e3ce80750fd60134430885d0b02059c2b0855f16fe0f640af41679076059c42e80750fd6013443080250e7e217c0b6c3af15a9059e41d816710ba01d43f580250e7e1ee43e9826b04ba1514291855102da1b4442d8635129e03563c080d51395059e03a87eb0f721f4c1358823100a1c4c247816710be09742a285230796154c36281f704aa05b442d849710a205e40a9810301fa0e4c492416d80ea1fac42e804d10c2009439f858715dd059e42e80750fd6013443085810abd059616a86a08203150c1e1854e81e30a1c18040cb8a96234205dc4d30d4a0fd41fd80bb06120f3c20881570ba102ce065814701cd026e1d488fe80eb01d442880b300ea214411b86a1005a10ec238885c80eb1e7442e809b00ea09a414888050e260f44080883b0156059c42f80f107ae05945818589041a125c43086f51522054433c86d70582235c54683c50ffd0596080883b07a2026c292816510b9059e42e809b020220ec29283d10b1e059640187b9108e0dc44fb824d0caa1e0432f86b1054e1afa0afc4a9105904062008431046d03c62a287d281371cfc15c879c80eb01d4428809b08d61cfa04dc85d00ea21440d2816d1076026c2c4858f10c2217c29189d90869026e03a8af910a101d60b6883b02021c54292816701e21cfc03a82a50e6e1d8442e822b10c2026c21a40758f3a03c439f816d1076040438a807507661d8405582a902ce256c077885d0d62163c430885f0fa614fc1cb407581e2057c11b8a9500e9057e224816681e3059c080871502be087c3ce816502c206144ad80b901e20cec0d488e882cf1e740b3873f05731004207416790ba1e043dc824d0f3a05b441d852502020f44055816706e205f41d182370a7223fc3e980ef0b1e21842a5839710bd059e3c087b9049a05b441d8525020205141488823100a1c4c05583cd02ce0dc42ee85fd0cf20e8c054861f01ce14e429d88ff0fee2c0c2c7845310c206ec208885f09e20ae20b3c525052221e4342842f13c2147429c853b1606114c1a5842c80eb0404036807502cd0dc642389f70cae0bda15cc3cb0a4a14fc2a786d10d961b3c2d986590d0e0de433e80fb12320d1c1608a3305290a9e1fb8860820304040b6c6a10186106411b4101854e0aac41d810110a2069415c844710be0a4442e8b030b1221843dc88231536) (q (ReplayFast.packedGroup 6 0x210c358816b0ef6051408f85dd1112178a08fc24d01ce033c1ae40ff8f9a097c2a287070ff2121c140852b0d8a1b2c14181f711621a1c07f8253023e017c196833b098a1dec51e875487030b2429b437d950a1564164436b93661aba1a1cb8b0f9a09742a2826d107a15443688635107e1f3412e85370a7220fc46e847d0e722c1c3bd426d8f661f341a1877b171620fc50487e5009a210c124825d0a8a1544362888104da0daa1a1c83f14122d2c1a1437b878a0cf21aec803106d0d361d1883680e301c428243438fca0134421433f82a61d6a0fec1fd00850b16162863b0371005e00b832500a904ce1268a808013002409940bb801202ea057c009015d0cf6004859a800f002400340e18012038219bc00910e90a56004829482b700240ad421580120852190c00910210c56004837a861b00243a7427d801209f2182c00914290c0e0048a3e85fb002424842f980121692179c0090bd50b5e004864a851f00242e8427180121722033c00900cd087e00487f68373002432341738012169a09bc009080d04ae00488e2812700244ba4063817e018c35a40658a460f8a031c0b5004a28da017c729004a1e3a004c82b005e205c004882f00c601940498271129a1cd2049c06500c600bc40b8513129a14ec39a83a3004a06e41864065805e205c004882f0796148c229847708e20b24413881f0256125c289889f14a9018e401881b0a6e114c23b84710592209c40f852d025501861248174805f20ac01782250e6900be41583a9060a0c0c17e806500c6018406c8093005e294c19b8b37043e014a017c82b07520b3c017882b075214ec59784530256209a049c02f10560ea45608777012604dc40f845702562cbc413413793b220aa049c267105500be41583a9001220bc182830305fa0194031806115821ddc16b813702e61f84049824f106605c4413820f051e1d5c060802e85af14b4167c2c90a7505ce415809b1066149c133412b801220bc1a1833f067a0bca004c009105604ac57e87e0825720ac02688330b02200c004c12b001211f4415412b82e604ac40d852d0642207c20982cf110a1a9c17c88270eee0b5c18a87e085af206c0b9852d02560c8440f8413059e1a5c33282d7102e20ac1a0c3a90f250c8600484711055002640d882b15c220cc00489570fc10be6415847715e220aa16bc341067e2c7a095c12b102e114c4158ae110661f242a581b8825720ac0b9812b104e116459b8776825720ac0b9812b103e115c4708776825720ac2c6881b02560be400487e082e705cc3f0882b009a0b24419894d12121cd41d482d682e720ac1648956800f001c1e340e18a4205ca011c52b004502be07080ae85e314bc178406f8a5e01ba141c545077900ce2c48032823f152c141411d823e0472078c52b01e10ab62988320824714ac091412b82560ab209fc0d9027d0cb6295832c819714ac065412b8b1a04aa00cc52100310c5e16f822c862b083c27c430d906616243f042718a9a00941e587e114b2162433b8833116209c2179c49708261a3a16bc025102d0b3e19f834308850aee067860e855b259c2ae846d07be0f641be864316c500a614080288527123c198427f85be0502106c20d072d089605e83ad005f08dc0178384843b09244e542178a8a09ca0a6c5db01d504fe0d5834c826703b4074814d12e9035e06b813f02660ab2100c3af070107e61d18b8904cd003e00782ce805f003c01741af801e06ba0fac00f0d8507260078292801b003c00641a9801e0eca0d3c00f044905ae007870082cf003c2fc4121801e0aea07ac00f06290256007831680f7003c1864073801e0252038c00f043901a600789328087003c03d4041859610ea01fc27f107900f61fd8121081900ce2c985330401007e007830d062a0c5c4de800f14f2013433f813d007a1af401286af01b20c5c15e87c70d6e00cc576801f0d5a085c107866b16be004a01ec0250d5e1ae41d4800f004a1abc2a6830d05760c54556838514e60fb2019c00f061a0c5418b891b1379008e2a58281057a220445886ed124224f44b48197018e09ec356839d09820fc42b9400f80461c7423e800f0066008c020803d039208843354033804606a40d340238e3a01a4021803d001e008c1d48033009a1ad401f82c90696164c360403f801e00cc02686b5004601c435683f70e3a0ea437885310ce601a4021803d033e00fc039858f0b26131c35e86c115ba11c436d86950bea26b201fc00f0ce61bc40cf803300461c741d480710d5a010c01e803f11b214f435d805308ee033c34a838f002500ce011871d001e19fc019809b0d6900ce00780230e3a03d459f8013069619cc3788033041e1f1c089c26b15cd03d600780430e3a008c07a80530d2a1aec339867f00e616242c086b50d7a29fc3e340f5801e1c74011867f168207e2039c71d001e004c55d8587009a19fa038c71d008600fc1d083988067003c38e803d007e05140a981590d3a1aec1d680f48047003c339816700d201cc03888db001e1c7437886fd0e0600cc0b586b50b12163c2c9867f0d7a008c1d183af0d5a1aec12680ae8047008c034835d0e3a010c01e800f02261b020b5c06900e601c446d871d0046010c01e800f009a009433f86bb0b0e0ebc0b5835d022711c40894167801e059c35d871d0046003c1d7890505e6) (ReplayFast.packedGroup 6 0x56412581d90eba21340f588448047089435d801f0d6900461df829100d2162408882250022063c0c8805b162601ec04a8abb0d2a19fc07a86bb0a42125c29f83ed0a9e2dbc3628155049a008a008c369046e074c008411187d6283c1654069822a01a41f58111046e063c1654069822a0da411288d500d2069c5bc81d3001a055402d818f0cfe0ce435d41a7834e0dfc29c41a7846e063c09dc07b01ea0fb2034c22502ce086c039806902ba004411b818f0f8e0e2c19f4115834e0abc155816702aa04ec185822511aa045419fc011046e016c0c7867f0d761adc19ccaa50d590046061837f00210456060811486170aac157816702760fac08a80bf059701ec07a83e6822b08dc0ed8114853b1efc5bb87b51592097c0558a3a85370f3c52d40898ad20224138419b8836066c31c427985960de213ac3cb0a46153a136c52b05120c541214223844e00ba10ac5c505ad070e2aa888b043906b61e588790d0a222448c81010385050e1e08372826f15dc2bc828d080504c61e988f8815302a409b41298032153c24e82d6811710ac537841309ad02162a085430371011e28e836307560382022c4f509e6022c10a402f8f4206b409887a30286088c3cf80450b121e3c023876b005e1e6c53f8272805f06b406c81430f4201142c4802f11de1e5a022c7a10f1606b406c8045049a0212022c7a102621e943c587a3035a01143a58129077e0f2c3cb81d30182016c13a878d154a1e62094c66b02621e8c3d0814304460114094879b0a421e9429f879f092e153c36288850e961e2c543876b04261e34164802882531d2c0948a9a808b1e2c3d2852b02621e8c0d683d302a209e413685110a421e6c14d8799019e0fdc022429b93b21e8213cc1ad02a204c43d183d30f42050c11187a50f161e7c36286cf110a19f445487991642099c4ec876b04261e6a136c1310f462624139426587520b3a0e8c61f155e2a320a1c7a102861e6c238833e828707440a141e98a7e13ac13c41d190061e820a1c7a102861e640e8876b035a1e8419f82c90f1609341af81310f4614840d680cf042e0bc20e8c7a108fa0cfa0c1c2cb086d050e1db87968263153414e81310f1e01340d680d9005e1e5c46380470ed6093c3d087a502b2246c5bf855f077e0f644e784890aee2b5c38283f104d20742098c7a10a9a0a741db87a10a9a0a740c181310ac22df42af83e90632181c25e413182621dac0d6854d053a1e8440187990f16033c0c1879b12ae11dc164879f033e0e3c0a187a483071e840c187a10a9a0a74132874b035a1dac3c5824d0ac203e42af819f03d20f643cb82ad10061e62132c55f0ac20f740f4c4a503d106b639487a104da0ce414e87a104ca1e3c2c487a50a7e1ca418587970796148c111879f05361dac24b845b0a9e1b1436586cd075e22143438669059e131c4d68a29035a13d2132c78b06861ca414d876b04920ce414e82230f3e083c18587970a460b720a1c91b16fe157c1ee89cf09122b5c2bb814304c90d0e3cd8729153602e4335433f8a6e1e8219cc7290f420ebc29c87a086171ca411287a0853b1e843d1829d1639088e11187a08537253c3d0426d8d1a1e6a111c5870b261e94026878e80bb01741114011812a03d403d83ed002109961dc8402847f0f5c18542338e82009441e4089881a02242054147850e15aa079c69d031e22ba075c16b01e60d1203ac59300e9028e09c867f032a08da004c1990012087c05180eb028e0c520fec59f052a05fc0cc85ca8387006451e854f0a3210ac13282c1066d06263d2886d031207f4421886d0ac22d6c0e187690156239c42c8525077e200c42789a90cba16cc3e0824d15d507f65ad88350ac106f60c081bc83c70b2c13b404980920ce20e1c3dd173506160c281c31085076613585b483872564457867e830b06ac0c2886b0313206429b41858f8221ac2878747004a1fcc2c78b4901be2c844368769024e213a028c0c7019e014441b414584ba1f32016c797107e181c016411f84ba09ac124895f139500b60a2848f023e0dac5398185108200fc0c8843d005a03120c2c145091e157a0a2c83f028a06143f285370a7206243bd824f11ba1ce20c4c47d107d061607f81890ef606144c68221026a0aba0c4c36b0e7209343d94145907e1f340a28843009a1f94504883d031208843bd87b315020e0208fc11f046d06260a28843009a1f9407f82a9055e047c09a4145907e03fc3e6855f108215140a287e5141205ac542883d08a62be441c8b8b03120034154875b026a097c0be837c83131514102821b00d201cc0d4857d0eb6130412f8ab0828b1f3407f883f0abe21042a2825d0f6609ac0a2883d03861dec01b8adf0e722e2c0c4833f0791070e41f87cd041e2be45c5893a828b1f343d9826b01fe20fc2af884104ba151443f877b028a15444628b8a828b1b1436888810c6a24f414d81a50456070a09ac1e703c6023409a81fc823f063c35740ff81fe21041b58739097612a44fd8561077212cc357823f0eb6054441f8561077e1f340c782370f66009c29c811f108615ec2bb814504061f9443b81d9027e08cc0f0414582d60a2c03986b2823f152c140852b11ae0fdc1a640ff907e2be43e6854510722e2c136883d06861f9441f836b0e721abc00a818f03a608dc3d9875b014214dc12f845301fe)))) (q (q (ReplayFast.packedGroup 6 0x1d1c2a68497005e1cf4437801b0c91007644e802e802f05444a185b10cfa03b4086810b081a104403f8017064a0ed410a400f91020fec1448a7702460474097400b845e140a004c1b308a6003c004801d016e0a4406985370a7600d401d80a30052002c1a6402987462112005c01d016e00240cf8075006a0a4422985370a7606cc00780d30076028c0668273032e01042a58281014a02b42958957036a078c01484c10bb619dc0888a5d0dbe186412080c700160c54546832e819b214c122887a8147116c1d18b00808324e422d8102807700ec0558273151224e43b4845b0146216201dc829108500d60cf800908a602dc29d853701a60a4400e800f036a06cc0cb80351216116c1d180f9106e077c36f4035801202dc229853b12ae007400781b503660e8c01a886d109e148c1e58040806b003c0cf800908a614ec1d18991003a06d40d9819d006a033c1fb835f019a2bcc0688157007500d60cf800908a602dc29d83a312ae01d40cb81ab1092213422d83cb108a078c1bc84c105ca04440c180350dad0446196827281f3114c41c884315c6078c18b853f09822aa441b40e9941220f2069c009033e099205bc01d033e002400781b50366114c0cb80b7023208b402682df109e0c9c08a40b7803a03640cf8009001e06cc0cb81ab08b6014c13c82d9016e14ac02682f50fce033c12387e506be0e44333861912421f0a05bc7f3048e0b1a042c867009a0462029c859009a1fa200ec009010a00740cf8453035622ec3a0845b0e7a091c0294085803a00242298085129a1d02042c085033e002422981970356116c05b894d0e7902de0f184c1129a09e416c873906361cec1af83f709a2274a042c19f0012003c1cd8746803b002400784e7003a0464026832b0e8d0076004819f00e9005613482a88013003c435819f08a606cc0da801d10aa116c4318273050200bc02687ef044e20340ce8197016e1ae418b8277002a26cc42582e10e861364067896900ae185c3b2894316e60022028c53f02a20fdc3e74041819e2a8c4d4401d88a600bc0c8843b05a21ae2007c00f003a021201cc8e7005d007600e819f032e114c007822d04ee15940da81b1036600e42ba853b08a60ebc59680410e721f8c0a2815900a22542020c3af004a0b9445680408073067c07c800e803b114c00780e9150a04440cf8453032e09dc16a84c1045a0b6410681b5036206cc0cc819d007204643ee82f50b6e1f9c08987ad063a0ccc2478069019e14ec1d487e50796034c068801d13160d4c1384113861e153416c8069019e044c15f82cd0fca148c1af83ef07962d1433041138082060c0c884be8223067c229819704ee0b5411682d9036a06cc08987f10b020bec1a587ad05ea00b403488a50b6e1f9c3a880cf01560342074c00f010b03a45da8742803b148c1af84f70d4e1aa432f887911121bd41b9854f06ce00742cf808481a70f2c29880d307f20fbc333865f0c3219dc53a840c81d3065c007841f033e08c4067853108a608b416c80e907de0442074c197001e107c0cf8231019e203422981b5036606640ce80390cce16cc11d80e916e609c44c58111907e2a6447a400f833e114c0cb800f08b604441cb8862822b033c0ac8a4d029904460cb819f08a6003c22d80e302220c5c4244111833e003c22d80e30aca06d40d881b3022604640888b31022a1d040ac80cf14d2254208ac19f0735044e2298a8482230d2c1008232801f114c42a800f15c2215a007c85508a6003c54287e8801f153442a81b10366114c0cf811110a6045408983a9023e1cf40ac81250c5a18cc444867d14d204ec3af80c1001e006c017400f801e0e2209dc3d30aaa13bc208412594d224d208fc19f07362152089c19f022504560cf834b022720e4012839b0e7904462c3834b0a6a20e41d78107804a1cf2081c84f05ea2162045c18f005d01260cf845b049a06f40248521092e28f40498209099213d2035c1a9043600ba030c49703d1016e59b8726806f26e4017401b820e0134088858702aa2cdc01b81150036093c02d8b310ec601845bd852102ea1eea030c155077e1eec12e826b11da257c316833111122d4a02dc05b075223940ac820f01b20ea43b3825b0f7e05c4089827e80b7036412e8a7f07520d243db805b023e09fa00dc115006e044408381550b0e0efc00d81c900d61d143a0872b04d6047c14981c2803705542c3804d0752006c5bd8b310ec6148403087ba8037083c0aa801b0ece054c3df811304c9006e00d87b7023e099200dc54504ba083c02683bf092e116c29085e312d62ac436286d10d960d3c1a981f70c6a17b43438a3d036e049409e81f304de022c09d825d02a60e1450180a10dc2043400d85a0811706dc1dd808b0d3e1a9430282f3051e0754372810304ad04f6107829f02a604ee5018724824b06dc26082bf066a0eec1f683b107720bcc2bf869f04d2022c0f78252822b044420e4037966e284401b40bd827a1c9a01bc10702aa2cdc3c3854504ba161c3c186e90ee60efc3a48153006e1c9c1d681c9017a22ec3bf86c908a614842f1876d0d121b1413589250276105c20a81f70506094c105801502c900de0928036820f00441d481070d69016e02d811482e31d1402d87be822b01343b687bf0f821edc53f81710f7504460c78011004501a62ea872e80b7) (q (ReplayFast.packedGroup 6 0x1d142a2825f116e26c436286d10e7622c431a803f00a201a42c487470502276c1334051831e23b201fc0b10e8201ec2c382c68067008c01f802504e600cc08c858f00f500ce01f8025002200cc05f805101ca00043f8880b15121f9c590826702661dc2000c02500010146028803f002200cc05f80d9014216242c780b7012a026a05bc0a106be028c0b4886d07ee0e32051c545092e019204dc525109a1ff4385875d109e0f2c24b825f14fa1bd448780790d8e0b0436b83fb06a62cd419640958a4a02841d182670a7605040b882d90796151424b854f0dea1b143488b890c422062028c033007e00ac01288010e1e1fa458285890b1e216442b8273015e2114590826702661dfa015c08b005500fe019808b004600fc0158838807f008c0088033017e1d6c20f8095052216242c980e915c6210c01f827317160f4c29f854f04be1b1402881f9106d02560a880d90fca0474555804d027e16042c380bd0fc6004c1e98261013901ee08c8593002500ce06c80110046031453982b10c520af403185890b1e19fc35e80af0d5a0e8c0a0401181360a44183823704e6022c33986b7057a025408386bb0022162455d8567026600cc1674011846e022c03d86bd060e19cc35b81070d76093401186af00221a7409388030d59004604d807b002208dc051813b0296057408d40a381360c1c11b808b0ce61adc08386bb049a0af407a80230d5e0abc154800d01ae05741348567080a26841ce86ac80f7026c11b808b020e1aec03d8095057a03d435b83070ce609cc011858f014602dc2af8a43026e0abc154800d0352159c0ff8203026609ea083c09b046e022c54d869501ea05f41398023020e163c05b855f02c204dc15741078d5e0a4435e8545020e004c55d8aee820f0f2c29284970a9e0e6c365868713c9026e04d81071536056434a41078136008c54d81071071006e3a2801b0e49026e5d9802301360a5c0268023108600b42c085870026083c20f87e3007e2e2c3d982490389026e5d9809b01e6056435b40f3804a1caa04dcbb30626026c2a68099004603cc00982730b0e0f2c124852504d6097406a87d90da208e41c9822b034a18d417383950a0d03ce04d82490a4a083c16e409b84920264012809b0e8a02c448d8b7f022e157c3a0848f025e083c22d8ab307ca0ee439285771616054c26080c3957e0a8204dc15902da1af204cc04d004605ba029c2c3015a2522015c4711281008e0118197030600ac061837f11fe1ad2015c0230136065c5d940238056062c011402b868202640158011032100ae04c8a99032e1fcc08c87f10056014c273859711aa1f9c07983bf032903ce290811900c20d2a04cc36904e6026400881d3044a08dc07980c314e205440d7867f0d7a1adc1d0854b07a614ac14088d707ee1ab204cc19700d209cc04c87f2832f089400fc18b003d036e148877501b506561d48382813b1484107809c803f007c35d4191811608d40fa417582ea063e06f87748317030c045823683070ea40d740498092090a083c1070fd105c63a2871f02d105be2b782c681b7036c395416b84ba260208ec2c70fc9042e3dd88630faa0a0408e80290f0609344d0810a805f09340cf82ac80230044017407180e200ba079c0f3005d059e294802e82cb0dac01740ff81fe00ba09ac135005d05664d9802e82af071c017415583e200ba08bc117005d05364c6802e8297059c017414591ee00ba09ec8e9005d04ee0ed802e826f0774017412f895200ba092c4a7005d015e02b802e8247088401740eb83ca00ba041c1e7005d004e41e886501d6219c3dd886304e60494017814b10121c5c01780130e8202bc42480290f0609341e585230142048c04185330ec605445918988824b202438b802f00261d0405789831091048e4048717005e004c3a080af021503ae41e88650a46048c10b87bb024a00bc4318a8511fe03ac3a082c900521e0c1268853074621241af80cf05e1049643184711509048e41e87ed004a047608e8740823f05ac017411d802600ba08ac3cb10f21a144db8b38802726cc0094113861a2782088c26d0479040e10182a4810b16142b08357016d00a643180290fda021409f894f0e8100a6014874113e60c1a014c10301b2081c3b18029159d042e4018848820703a40f68b59046d00a64318741004a2c6c08186590d9600a2081c741004a2c6c0b78b21109103e654e802e81a70784017406780ce0862066c53708ee1d0416484710e7a0334068cacf0e4d033627387390a4a1cac2af848f0ac2200c066817d13ca1a0c442821304b21d1c2608357026d033639c84e710061cec1af85250e5615844678237014229141bb80b70caa0d5c44282130e8d02de2b08b7d07d102c62c0858f0e8e013439740a396be00ba04fcb5b005d01fe259802e80eb08a4017405b891e2a6421e403b832a0ae44a04035911221e416089a3013d006e397801b007600d2020c4af005d00d63a0846d009a2d343a3401b8e5e01343a38471006a1c9c00d8b4d0e8100d623887391582062c01a820503960bb44b2403b80b6006e397820f006a1ce41d4801a806b09840a982a30c5a2224014c8b704e5006e397804d0e8e00a4397815304c2006c3688635006a0a8c1078ac10e4d00d639780df0eea1caa00dc01b0e5d00a6058874080370f4c1308555009a) (ReplayFast.packedGroup 6 0x29f403c89730da20b0c2f68a8b01360ff42df80548123000408740338a421a140db8032811b03a41118110810f22243428521010d021600f811f08ae0092015c001005621a2039ca8302460534157804300e6023404880b709160212015c125003e038c5be8561013e00ac2af8001023e037c4de80e5022e218c3de80cd173e0ee4126845b0206041c134804300fa031c2ed85dd110221e45338112818f02ac0a882f701ce212c0638100824b007c071809f0043000402880210d71046e1dc8102804b03b41118024822f027c24c856080b30c6402c411185520abc08b8042820303cc1b240df8002055a06ac5210202104400c80d501bd041600087bc817b09a44b4401f810202fc00f80bc81cb02fc05e40339112155444486850a42037c2a780190582150c2a28032804b03a408d802481bb05241fd88d681b700b406d831501ba044206dc31500ce06fa016c61f12f604ac016830c80cf036c033402b81ca00aa012c0430209007e01280bb01b2007a08fc00110a9041607680e90209035618f80d480ff000403f80bc808703fc07a8042823b0e7c13f40298b2200a208dc2a705fd017e1f880c706c9011626386c50d9a2214458866903462814022805e823303c405441038096040c083410982120fa202cc10907d9015e0848058807f015c01f411782c600fa08ac3e1007d04362b2859482171594108404b8aee012a083c57b009504162bc804a81ff0a3402540f58516012a079c3ff009503b6115804a81d3162c02540e58b06012a071c5850095001e29181ac800b00140034089807a0222007c52b001d037e2908b3c81b70a1c30640d78a4204a2011c523004500d61ea803481370f3404d40d585660b12069c527033503461b08142816f2a0c05b40cd891e03fa039c0730269031600084a2818711bc0e640c180022b0a05fc001016102f60008742813702ac0a8810c8133026c43184590131026e229809a8177000441f40b9958e154205bc12301a502d618a81ba8163056435c40a7884e2ce432e86590b6619ec523837b0261028e0a880ab06521bd415f85dd0cf203b44698130813b16440154063911221e430e82810a56152c38d880d015602b4052803f014617bc1b6809d13320a14196801900c607bc05d409d813a21a2051c51d082e105421085a906420dca04ec59115a616444b1856081370b3401b409995320c0204ac12502cd002e1ad800a804f0f6c01f402181160c1c0108027010b04f4091894501a5020600087ee80ff00943f7406b800201343f74069818200fa031c53f0502298c2e981050bce04a2030c39f16b901460008784808b04b402240478d0a21e41e5811506e60604023404b800221aa01fc0010ec900ce131802f8c4e0b5a016c081060500ae03f855e805300040254023893a0b041ea81870865006e0f7814e802300a43c1400d86c6029c1bb4001805618040088001001a29143928023005600b40508273019a1d142a2825f1362200c39d400d801a008c015802d002214dc23e801a801b00342688061004600ac0068033007e00b4292880301b200440508063059211f42638273005e01a436b86db10f217d44d48051135901a6554832d0f69018e4ab800080c3008c015800d006600fc016880301b2004429b8525059211f40b883cb00c21f5c028c7b5033e1df201fc10b005900ce0158606805f0efc1e5856102e100360068033005614dc011802d0022006e40182c908e22b6c422877f005e1eda006c01b006600ac0008023005a004401f811f04e60144035800c80a300b406c803f0a6e0b2423b80a1010a004c0b880a306be1d743be84130a6e114c016854d042e25c412f8a7d00260adc1af823f0ab20b0c160870b0d2205fc0ad403f83121e2409c87c1109e1da401cc24d024d00ce00086b10309006e01588028003008c015802d0022018c00d806900661fc400082728067008c015802d003601a401c87e90a4a0044031875102a20f34050803300f6200c3f340338056006c08c8023005a1584008806316fa0fa41dc855f025e139c3f989bb0aee080c15283808037008c015802d004a006c01f874101c60b1a00dc04d004600ac016801100c6006c01980b90d7a15bc00880b900462dfc48d80f507d100ce00d84e7004600ac01680250022018c16387250e8a157c0a9803916fe246c247812f0e7a2acc1dc89bb0aee2c2c2608203054a0cec39380db041e116c061401b804600ac016801100c600cc00d803f01be036a01fc02b0c0100ce011802b005a0094008872501721a7200dc54d004600ac01680250022018c01f80330d1a006a01fc26102a60f2c012809d0c020342019c0250c021cf2015c023006600fc015805080f705ec4d4402b804600cc3d9858f0046164c009809500f600cc3e087bf16ee14fc1e58273053a1adc45b802b0d8a07e43db4095807e00cc395407b807e00cc011858900a31ea407987b2807f00cc00880b90d6d00ce13980330022008c02880690132160401f87390e8a018c29181750e4900fe011803f0d5e004405a803300a201a404c85810046161c009826b007e1af4291816b01aa1b4431a821d129e19ca028c03f0066004405080230b12163c52286bb02ca064c2a586bd057a1a7412f88b713621b1435688b1074e26fc065403f806600440508023017e02e439287390162))) (q (ReplayFast.packedGroup 6 0x9c4de4009804a02ec003c001000e21a4001804d010200340bb80e5023e0da400380210f7a0934001815101560f34292807b10961c6c40682730a962a040fd80230bb600240bf80a8801f093432a865d0b660462006c09d10c50026001852b0a960a0406e824d03f6047c22d85250bf6195433b8683038224640298271062a0bf41fa80f6800f000405f807f017e1d0c001800901560f2c08f852502a201ec425871b101a00443de824d002a139c0068019001e097c0034019823e0044055804502a20f2c001853f0a4a114c22b82df01461254053400d823e004405580450796149436f86d70dba16cc43c88890cfa291c5008019067a1172003c0030a5602ac0228011079614fc08f8525005221e44448a67008e001c0068a010032035c14a8429066e18240cc85cb03ae07bc0a34029823e004412680030a5602ac0228151009a18442ee85fd0cf2291c05980e701f6117403380c9043e0d540dd8b910ca10056001853f0a9a2e1c014827480130f2c001853f023e149400a85530d8a220440680110e3602fc3a187bd049a00a400780090059003e27383cb000614fc08f85250aa61b4436286cf0cfa0044126800f0a561b2c32c89190b662204444804d005e187c1ba82c3060a00ac143826d02fe024a017c4e70796000c29f811f0a4a154c36886c50d9e19f4008824d001e14ac3658659123222c4444804d015a00cc0158a7b084a0dbc05c40298da21b1405f874300061b3c33e8011049a0f2c007852b023e1494365865912321b343348687110220342a68863170e116c0788b8102be28f418a80930485005605f87430e36203400883cb023e1ef4126802909ce00540048035101a02fc3a187bd00220934014871b09ce0054017811f08ae002400183cb0a7e0134292802d0c22185c43c88890cfa010a014c011017e1d0c12680030a561c6c40683cb0a7e153408f852510c62e1c22d800704ea18442ee86790dae1b143658029007a2a340788687015a02940b98a3d0b3d0116001853f023e12741608a90806b00b430888790dea109c1ba402f802200241e580030a7e013408f85250dbe1b5c30c8879111200d4376802e808700d4031802f84ea006413184270c4a034417c402d80061bb4139401580220934001804d023e010c01780150cee1a0433c88810b6600b2017c011049a000c026811f0dbe1b5c2d98619005b21e4533802c802b010c08f8015093a1254008824d000602bc29583cb0a7e0134292803d005e21e44448a671232280409482f303720cdc313863d03fa098c16d8251039e0cb41ac8308805f0934001852b0c22177430f82e3128e0a1c13185d3005d010e00a8011000614ac29f811f0a4a010c33c867d008e108c1b7851e8087005400880030a5614fc08f852500661b5c36c804708460dbc2f84033814a02b4001852b00220f2c29f804d023e149401e8033082e05fc01585ef0d0a26aa019c0a5015a047c24e84950796000c29f898b066e0fd4044402b8bfa184412680030a56070403380b4802b004412680030a560f2c29f804d023e149400382750c2217742fe86790dae1b2c01e8659123200a4056801501b60d440bc4029800614fc13a86cb0cb20044126804d023e2a44161802c802b004408f8525000614fc13a86cb0d0e28f41e586591232001c36b852b0cf200f436285fd0bba1844126804d015a038406d85a306de070431284250052098a008c36900a20004001804d0102048c010853f0a9a02fc08f880d0e3620fc3de8743015e212c00884e7092e00ac08682750d8a0b7c458830701420abc00a806501de0a62008c01100060134040847b028a013c35c40218002000c434804d01020e940108311063204bc08485628057047c20980030a7e125c22a804504e900a62a58644804722c444080cb00be248200dc863005220fa002c069022a0b4c1c3400380021ef4072801b0056000c08f800100e600cc0028023049a05441e9845b092e0364050804315d617742ef86851112021c33d818101a9010e41f811d10950016000811f00560394039800300362034139824d0a4200144c44033849a054422d849700021c6c40680ab03a2001c33c80548037000c03980e5003e0004015811f004a20fc00d8b76804b01a4011c0c1046d006e139829108b6125c1e580330cf22a3430880010e362034290854504ea1b2c32c868712322e0451e859f04fa0c14186851500ca248c1a34005833e14bc36286d10d961b3444086030d0e19a40244003803e000443180e90446047c01580e500e601e4001883f05520f4c000886301d2041412682230e3614842a6826901fe010c07a827300fa097c2a28005003603b4011848f018a155c362804b110203cc05e884a804701d404b8071011e03ac02c82ea803724f430886150c3a17d4129825504b2121407e801a800b000415a400380f201cc072801f0002218c0748105010a088c38d880d0056047c01282a9033e14bc12681270a4209a4139825f0a8a24f40378359011a184430a836105b6000c0bf8685111217d431e8023000a0bca03cc00100f2218a046c24d0a42067c49e806f0c22185453385f5140d01e6046801e80e7039400f80010056153408f805100ba0c1c039883f014203a41e58863170e1bd433c8a8d0122054402ac81d04e60f2c37a86791652148412f85451312) (q (ReplayFast.packedGroup 4 0xc431845904e600ac05583d304be22dc4b8823f0d9e1474348801709861112001c0c1003603a41118023001a000c00480830032015a005c005001e004c060800a801f00ac0558523033e0934297815103a21164263801101a6111400789ae802314fc055852307a61a6434886930b6621e444486f50db202cc500829b00ed002e015801b004e088c001800d0022020c02b806d0216002a016c029000a001c3a1883f04e629f415f802080530ad4017401d950600a2002c0010162001443483a516ee00ac2978743049a067c06082730a8a007408786b9003200fc018802d05d20bbc13a81410d8a0aec425401d803a1ae2002c005107d00ae000802a803b006400e40118032022c008402b80561ae2012c307004a048200ec08b0039000e061800280670264001402f80c2000a016c05b000500ae01d8002805306840014027893e000a012c18d0005008e01b8002804303e4001401d8876000a00dc46f000500661688002802b10e40014011887e000a006c0410005002600e8002800f11d40014005800601a435c809516ea00140064003800e02ec001806b000e0004072805d0f7a0934008800910d21e5400d400981ca0004001805d049a002408f852104e61aac4958988802300043de80e50006017400888291095004605f811c801b) (ReplayFast.packedGroup 3 0x7c00080b10056000c04e8743000a038c2af8561013e046c0aa40058f7a00ac001809d10c600143c2813304e5001600380250041000e00080bf10d2000c002800900161d0c41f8785109600e43de400b805600240018371000a212c3a187850f7a00ac40680cf033e09340a8803307a609cc12f800b0486184430a8617111217d44a1867d0aaa22845b9813107e60c8c24084e90679002e56889888013000c0028007150600743a1883f109609cc12f854512e6123c00a400390d200a401687430f7a1e140158005107e067c126852f101a1c6c005802b101a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2459912 : (runProg 6 (evenMask 217) (s2459912,get4 s2459912 0) p2459912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h44 h48 h60 h64 h89 h90 h92 h94 h100 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s2459912 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1174 71),Z2427,Z3512⟩,⟨(R u7 Z338 7),Z1566,(R u37 Z2703 37),Z3764⟩,⟨Z606,(R u37 Z1876 37),Z2907,Z3918⟩,⟨Z880,(R (R Z2164 u105 105) u122 122),Z3291,Z3994⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4121,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1219,Z2544,Z3598⟩,⟨Z440,(R Z1631 u64 64),Z2781,Z3823⟩,⟨(R u7 Z714 7),(R u37 Z1907 37),(R u57 Z2951 57),Z3936⟩,⟨Z928,Z2252,Z3322,(R (R Z4014 u22 22) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4138,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1364 u25 25),Z2594,Z3651⟩,⟨(R u90 Z485 90),Z1729,Z2806,Z3866⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3110 57),Z3956⟩,⟨Z996,(R u48 Z2330 48),Z3373,(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4161,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1516,Z2675,Z3718⟩,⟨Z552,Z1817,Z2855,Z3895⟩,⟨Z796,(R u57 Z2070 57),(R (R (R Z3207 u94 94) u122 122) u125 125),Z3975⟩,⟨(R Z1123 u94 94),Z2373,Z3437,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4095,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1189,(R u48 Z2450 48),Z3525⟩,⟨(R u7 Z343 7),Z1572,(R u101 Z2729 101),Z3780⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),Z2911,Z3922⟩,⟨(R u90 Z904 90),(R Z2169 u122 122),Z3297,Z3998⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,Z2560,Z3613⟩,⟨Z451,(R (R Z1654 u92 92) u94 94),Z2788,Z3827⟩,⟨(R u7 Z722 7),(R u37 Z1912 37),(R u57 Z3011 57),(R Z3941 u22 22)⟩,⟨(R (R Z969 u81 81) u91 91),(R u100 Z2263 100),Z3327,(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z158,Z4143,Z158,Z158⟩,Z1399,(R (R Z2641 u113 113) u123 123),Z3666⟩,⟨Z496,(R u100 Z1749 100),Z2813,Z3875⟩,⟨(R u48 Z765 48),(R u101 (R u71 Z1999 71) 101),(R u57 Z3117 57),Z3960⟩,⟨(R Z1021 u92 92),(R u48 Z2340 48),Z3384,(R Z4054 u93 93)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4165 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1553,(R u100 Z2681 100),Z3739⟩,⟨(R Z570 u44 44),(R u100 Z1854 100),Z2862,Z3899⟩,⟨(R Z807 u112 112),Z2117,(R Z3232 u64 64),Z3979⟩,⟨(R u7 Z1135 7),(R Z2377 u112 112),Z3452,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4099,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1201,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3574⟩,⟨(R u71 Z365 71),Z1606,Z2754,Z3786⟩,⟨Z691,(R u101 Z1892 101),(R u57 Z2917 57),Z3928⟩,⟨(R u90 Z908 90),(R Z2194 u44 44),Z3305,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z87,Z4129,Z87,Z87⟩,Z1232,Z2565,Z3617⟩,⟨(R Z461 u26 26),Z1659,Z2793,Z3832⟩,⟨(R u71 Z733 71),(R u101 Z1933 101),(R u57 Z3015 57),Z3946⟩,⟨Z977,Z2276,Z3337,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4153,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1449,(R (R Z2646 u113 113) u123 123),Z3691⟩,⟨Z509,(R u100 Z1754 100),Z2824,Z3879⟩,⟨(R u48 Z771 48),(R u48 Z2026 48),(R Z3180 u64 64),Z3965⟩,⟨Z1036,(R u48 Z2344 48),Z3390,(R Z4059 u93 93)⟩⟩,⟨⟨(R u71 Z327 71),Z1557,(R u100 Z2687 100),Z3754⟩,⟨Z583,(R u100 Z1865 100),Z2875,(R Z3906 u91 91)⟩,⟨(R u1 Z814 1),Z2136,(R Z3236 u64 64),Z3984⟩,⟨(R u7 Z1148 7),Z2382,Z3477,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1206 u22 22),(R u57 Z2499 57),Z3579⟩,⟨(R u1 Z389 1),Z1627,Z2765,Z3792⟩,⟨(R Z703 u94 94),(R u101 Z1901 101),(R u57 Z2923 57),Z3932⟩,⟨Z919,(R (R Z2220 u105 105) u123 123),(R Z3315 u112 112),(R Z4009 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4134,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1358,(R (R Z2589 u113 113) u122 122),Z3633⟩,⟨(R u90 Z480 90),(R u37 (R u1 Z1678 1) 37),Z2797,Z3840⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),(R (R (R Z3101 u92 92) u122 122) u123 123),Z3951⟩,⟨Z991,(R u101 Z2304 101),Z3352,(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4157,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1473 u25 25),Z2654,Z3710⟩,⟨Z546,Z1765,Z2833,Z3883⟩,⟨(R u48 Z777 48),Z2053,(R Z3184 u64 64),Z3970⟩,⟨(R (R (R Z1075 u69 69) u81 81) u93 93),Z2361,Z3427,(R Z4063 u93 93)⟩⟩,⟨⟨(R u71 Z332 71),Z1562,Z2691,Z3759⟩,⟨(R Z597 u92 92),(R u100 Z1869 100),(R Z2884 u64 64),Z3910⟩,⟨(R u1 Z830 1),(R Z2141 u44 44),(R (R Z3259 u123 123) u125 125),Z3989⟩,⟨(R u71 Z1165 71),(R u48 Z2389 48),Z3501,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4092,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1175 71),(R Z2430 u112 112),Z3515⟩,⟨(R u7 Z339 7),Z1568,(R u37 Z2712 37),Z3775⟩,⟨Z609,(R u37 Z1879 37),Z2908,Z3919⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z2166 u105 105) u122 122),Z3292,Z3995⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1221,Z2547,Z3599⟩,⟨Z441,(R Z1632 u64 64),Z2783,Z3824⟩,⟨(R u7 Z716 7),(R u37 Z1908 37),(R u57 Z2952 57),Z3938⟩,⟨Z935,(R u100 Z2257 100),Z3323,(R Z4015 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1365 u25 25),Z2615,Z3661⟩,⟨(R u90 Z486 90),Z1732,Z2807,Z3868⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3111 57),(R Z3957 u60 60)⟩,⟨(R Z1017 u92 92),(R u48 Z2332 48),Z3375,(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4162 u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1521 u22 22) u26 26),(R u100 Z2676 100),Z3719⟩,⟨Z558,(R u100 Z1845 100),Z2856,Z3896⟩,⟨Z798,(R u57 Z2074 57),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3976⟩,⟨(R Z1124 u94 94),Z2374,Z3439,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4096,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1191,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3545⟩,⟨(R u7 Z344 7),Z1588,(R u101 Z2736 101),Z3782⟩,⟨Z675,(R u101 Z1889 101),(R u57 Z2914 57),Z3923⟩,⟨(R u90 Z905 90),Z2170,Z3299,(R (R Z4000 u22 22) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4126 u60 60),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1225,Z2562,Z3614⟩,⟨Z453,(R (R Z1655 u92 92) u94 94),Z2790,Z3828⟩,⟨(R u7 Z723 7),(R u37 Z1913 37),(R u57 Z3012 57),(R Z3943 u91 91)⟩,⟨Z970,(R u100 Z2264 100),Z3328,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4144 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,Z1400,(R (R Z2642 u113 113) u123 123),Z3670⟩,⟨Z499,(R u100 Z1750 100),Z2815,Z3876⟩,⟨(R u48 Z768 48),(R u101 (R u71 Z2000 71) 101),(R u57 Z3118 57),(R Z3961 u22 22)⟩,⟨(R Z1022 u92 92),(R u48 Z2341 48),Z3385,(R Z4055 u93 93)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4166 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1554,Z2682,Z3750⟩,⟨(R Z571 u44 44),(R u100 Z1858 100),Z2863,Z3900⟩,⟨(R Z808 u112 112),Z2122,(R Z3233 u64 64),(R Z3980 u22 22)⟩,⟨(R u7 Z1139 7),(R Z2378 u112 112),Z3456,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z4100,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1202,(R u57 Z2490 57),Z3575⟩,⟨(R u71 Z367 71),Z1607,Z2755,Z3787⟩,⟨Z696,(R u101 Z1895 101),(R u57 Z2919 57),Z3929⟩,⟨Z909,(R Z2195 u44 44),Z3308,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,Z1233,Z2566,Z3618⟩,⟨Z477,(R u37 (R u1 Z1666 1) 37),Z2794,Z3833⟩,⟨(R u71 Z736 71),(R u101 Z1934 101),Z3095,Z3947⟩,⟨Z979,(R u37 Z2287 37),Z3339,(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z188,Z4154,Z188,Z188⟩,(R Z1469 u25 25),Z2647,Z3696⟩,⟨Z512,Z1756,Z2829,Z3880⟩,⟨(R u48 Z774 48),(R u48 Z2031 48),(R Z3181 u64 64),Z3966⟩,⟨Z1041,(R u48 Z2345 48),Z3413,(R Z4060 u93 93)⟩⟩,⟨⟨(R u71 Z328 71),Z1558,Z2688,Z3756⟩,⟨Z585,(R u100 Z1866 100),(R Z2880 u64 64),(R Z3907 u93 93)⟩,⟨(R u1 Z817 1),(R Z2138 u44 44),Z3237,Z3985⟩,⟨(R u7 Z1149 7),(R u48 Z2383 48),Z3479,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4116,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1210,(R u57 Z2503 57),Z3589⟩,⟨(R u1 Z392 1),(R Z1628 u64 64),Z2767,Z3794⟩,⟨(R Z704 u94 94),(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),(R Z3933 u60 60)⟩,⟨Z921,(R Z2221 u123 123),Z3318,(R Z4011 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4135,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1360,(R (R Z2591 u113 113) u122 122),Z3635⟩,⟨Z481,(R u101 (R u65 Z1692 65) 101),Z2799,Z3841⟩,⟨(R u71 Z745 71),(R u101 Z1941 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3952⟩,⟨Z992,(R u101 Z2317 101),Z3353,(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4158,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1503,Z2660,Z3713⟩,⟨Z547,(R Z1787 u36 36),Z2837,Z3884⟩,⟨(R u48 Z778 48),(R u100 Z2056 100),Z3198,Z3971⟩,⟨Z1114,Z2362,Z3432,(R Z4064 u93 93)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1563,(R u100 Z2692 100),Z3760⟩,⟨(R Z598 u92 92),(R u100 Z1870 100),(R Z2885 u64 64),Z3912⟩,⟨(R Z833 u25 25),(R Z2143 u44 44),(R (R Z3260 u123 123) u125 125),Z3990⟩,⟨(R u71 Z1167 71),(R u48 Z2392 48),Z3508,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4093,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1182,(R Z2432 u112 112),Z3519⟩,⟨(R u7 Z340 7),Z1569,(R u37 Z2716 37),Z3776⟩,⟨(R Z621 u5 5),(R u37 Z1880 37),Z2909,Z3920⟩,⟨(R u90 Z901 90),(R (R Z2167 u105 105) u122 122),Z3294,(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1222,Z2551,Z3602⟩,⟨Z444,Z1652,Z2784,Z3825⟩,⟨(R u7 Z719 7),(R u37 Z1909 37),(R u57 Z2954 57),Z3939⟩,⟨Z938,(R u100 Z2258 100),Z3324,(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z141,Z4141,Z141,Z141⟩,Z1366,Z2616,Z3663⟩,⟨(R Z488 u73 73),(R Z1734 u36 36),Z2808,Z3873⟩,⟨Z758,(R u101 (R u71 Z1988 71) 101),(R u57 Z3112 57),Z3958⟩,⟨(R Z1018 u92 92),(R u48 Z2333 48),Z3380,(R Z4051 u93 93)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4163,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1525 u22 22) u26 26),Z2678,Z3722⟩,⟨(R Z568 u44 44),(R u100 Z1846 100),Z2858,Z3897⟩,⟨Z801,(R u57 Z2076 57),Z3211,(R Z3977 u60 60)⟩,⟨(R Z1126 u94 94),Z2375,Z3446,Z4070⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4097 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1199,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3550⟩,⟨(R u71 Z362 71),Z1589,(R u101 Z2742 101),Z3783⟩,⟨Z678,(R u101 Z1890 101),(R u57 Z2915 57),Z3924⟩,⟨Z906,(R Z2191 u44 44),Z3301,(R (R Z4001 u22 22) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4127 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1226,Z2563,Z3615⟩,⟨Z455,(R Z1656 u94 94),Z2791,Z3829⟩,⟨(R u7 Z725 7),(R u37 Z1915 37),(R u57 Z3013 57),(R Z3944 u93 93)⟩,⟨Z971,Z2265,Z3333,(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4145,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1402,(R (R Z2644 u113 113) u123 123),Z3689⟩,⟨Z500,(R u100 Z1752 100),Z2817,Z3877⟩,⟨Z769,Z2011,Z3158,(R Z3963 u91 91)⟩,⟨Z1023,(R u48 Z2342 48),Z3386,(R Z4056 u93 93)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4167,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1555,Z2684,Z3752⟩,⟨(R Z572 u44 44),(R u100 Z1859 100),Z2869,(R Z3902 u22 22)⟩,⟨(R Z809 u112 112),Z2124,(R Z3234 u64 64),(R Z3982 u91 91)⟩,⟨(R u7 Z1141 7),(R Z2379 u112 112),Z3458,Z4075⟩⟩⟩,⟨⟨⟨⟨Z35,Z4102,Z35,Z35⟩,(R Z1203 u22 22),(R u57 Z2493 57),Z3577⟩,⟨(R u71 Z368 71),Z1609,Z2758,Z3789⟩,⟨(R Z699 u94 94),(R u101 Z1898 101),(R u57 Z2920 57),Z3930⟩,⟨(R u90 Z910 90),(R (R Z2217 u105 105) u123 123),(R Z3311 u112 112),(R Z4007 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4131,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u90 (R u89 Z1322 89) 90),Z2567,Z3619⟩,⟨(R u90 Z478 90),(R u37 (R u1 Z1672 1) 37),Z2795,Z3835⟩,⟨(R u71 Z739 71),(R u101 Z1936 101),(R (R Z3099 u122 122) u123 123),Z3949⟩,⟨Z980,(R u37 Z2291 37),Z3341,(R Z4042 u91 91)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),(R Z4155 u60 60),(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R Z1470 u25 25),Z2648,Z3707⟩,⟨Z515,Z1758,Z2830,Z3881⟩,⟨Z775,(R Z2034 u36 36),(R Z3182 u64 64),Z3967⟩,⟨(R (R Z1046 u5 5) u22 22),Z2346,Z3417,(R Z4061 u93 93)⟩⟩,⟨⟨(R u71 Z330 71),Z1559,(R u100 Z2689 100),Z3757⟩,⟨Z594,(R u100 Z1867 100),(R Z2881 u64 64),(R Z3908 u93 93)⟩,⟨(R u1 Z823 1),(R Z2139 u44 44),Z3245,Z3986⟩,⟨(R u71 Z1161 71),(R u48 Z2385 48),Z3483,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1212,(R u57 Z2506 57),Z3591⟩,⟨(R u1 Z398 1),(R Z1629 u64 64),Z2770,Z3803⟩,⟨(R u7 Z710 7),Z1905,(R u57 Z2926 57),(R Z3934 u60 60)⟩,⟨Z922,(R (R Z2222 u105 105) u123 123),Z3319,(R Z4012 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4136,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1362 u25 25),(R (R Z2592 u113 113) u122 122),Z3644⟩,⟨(R u90 Z482 90),(R u101 (R u65 Z1698 65) 101),Z2802,Z3854⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1962 7) 37),(R (R Z3104 u92 92) u122 122),Z3954⟩,⟨Z994,(R (R Z2325 u105 105) u125 125),Z3359,(R (R Z4047 u60 60) u91 91)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4159 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1504,(R (R Z2668 u36 36) u60 60),Z3715⟩,⟨Z548,(R Z1788 u36 36),Z2839,Z3885⟩,⟨Z787,(R Z2061 u112 112),(R (R Z3205 u122 122) u125 125),Z3972⟩,⟨Z1115,Z2365,Z3433,Z4065⟩⟩,⟨⟨Z334,Z1564,(R u100 Z2693 100),Z3762⟩,⟨Z602,(R u37 Z1873 37),Z2886,Z3913⟩,⟨Z864,Z2154,(R Z3262 u123 123),Z3991⟩,⟨(R u71 Z1169 71),Z2408,Z3509,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4094,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1187,(R u48 Z2437 48),Z3524⟩,⟨(R u7 Z341 7),Z1571,Z2722,Z3778⟩,⟨(R Z625 u5 5),(R u37 Z1883 37),Z2910,Z3921⟩,⟨Z903,(R (R Z2168 u105 105) u122 122),Z3295,Z3997⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4124,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1223,Z2553,Z3604⟩,⟨Z447,(R (R Z1653 u92 92) u94 94),Z2786,Z3826⟩,⟨(R u7 Z720 7),(R u37 Z1911 37),(R u57 Z3010 57),Z3940⟩,⟨(R (R Z964 u81 81) u91 91),Z2259,Z3325,(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨Z155,Z4142,Z155,Z155⟩,(R Z1367 u25 25),Z2618,Z3665⟩,⟨Z493,(R Z1735 u36 36),Z2811,Z3874⟩,⟨Z759,(R u101 (R u71 Z1997 71) 101),(R u57 Z3116 57),Z3959⟩,⟨(R Z1020 u92 92),Z2335,Z3382,(R Z4052 u93 93)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4164,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1526 u22 22) u26 26),(R u100 Z2679 100),Z3724⟩,⟨(R Z569 u44 44),(R u100 Z1849 100),Z2859,Z3898⟩,⟨(R Z806 u112 112),(R u57 Z2080 57),Z3225,Z3978⟩,⟨(R Z1128 u94 94),(R Z2376 u112 112),Z3449,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4098 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1200,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3572⟩,⟨(R u71 Z364 71),(R (R Z1600 u91 91) u93 93),Z2753,Z3784⟩,⟨Z679,(R u101 Z1891 101),(R u57 Z2916 57),Z3927⟩,⟨(R u90 Z907 90),(R Z2193 u44 44),Z3303,(R Z4002 u22 22)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4128,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1228,Z2564,Z3616⟩,⟨Z458,(R (R Z1658 u92 92) u94 94),Z2792,Z3830⟩,⟨Z728,(R u101 Z1932 101),(R u57 Z3014 57),Z3945⟩,⟨Z976,(R u100 Z2269 100),Z3335,(R Z4039 u91 91)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4146,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1411,(R Z2645 u123 123),Z3690⟩,⟨Z503,(R u100 Z1753 100),Z2821,Z3878⟩,⟨Z770,(R u48 Z2025 48),(R Z3179 u64 64),(R Z3964 u93 93)⟩,⟨Z1034,(R u48 Z2343 48),Z3388,(R Z4057 u93 93)⟩⟩,⟨⟨(R u71 Z322 71),Z1556,(R u100 Z2685 100),Z3753⟩,⟨Z573,(R u100 Z1864 100),Z2871,(R Z3905 u91 91)⟩,⟨(R Z810 u112 112),Z2126,(R Z3235 u64 64),(R Z3983 u93 93)⟩,⟨(R u7 Z1145 7),(R Z2381 u112 112),Z3467,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4114,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1205 u22 22),(R u57 Z2497 57),Z3578⟩,⟨(R u71 Z370 71),Z1618,Z2764,Z3791⟩,⟨(R Z701 u94 94),(R u101 Z1899 101),(R u57 Z2921 57),Z3931⟩,⟨Z917,(R (R Z2219 u105 105) u123 123),(R Z3314 u112 112),(R Z4008 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4132,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R Z2588 u113 113) u122 122),Z3620⟩,⟨Z479,(R u37 (R u1 Z1677 1) 37),Z2796,Z3837⟩,⟨(R u71 Z740 71),(R u101 Z1937 101),(R (R (R Z3100 u92 92) u122 122) u123 123),Z3950⟩,⟨Z982,Z2299,Z3351,(R Z4044 u91 91)⟩⟩,⟨⟨⟨Z290,Z4156,Z290,Z290⟩,(R Z1472 u25 25),Z2651,Z3708⟩,⟨(R (R Z540 u73 73) u91 91),Z1763,Z2832,Z3882⟩,⟨(R u48 Z776 48),(R u100 Z2049 100),Z3183,Z3969⟩,⟨(R (R Z1047 u5 5) u22 22),Z2348,Z3424,(R (R Z4062 u60 60) u93 93)⟩⟩,⟨⟨(R u71 Z331 71),Z1560,(R u100 Z2690 100),Z3758⟩,⟨(R Z596 u92 92),(R u100 Z1868 100),(R Z2883 u64 64),Z3909⟩,⟨(R u1 Z827 1),(R Z2140 u44 44),(R (R Z3258 u123 123) u125 125),Z3988⟩,⟨(R u71 Z1163 71),(R u48 Z2388 48),Z3495,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4120,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1213,Z2541,Z3596⟩,⟨(R u1 Z405 1),(R Z1630 u64 64),Z2780,Z3820⟩,⟨(R u7 Z713 7),(R u37 Z1906 37),(R u57 (R Z2929 u25 25) 57),Z3935⟩,⟨Z926,(R u100 Z2251 100),Z3321,(R Z4013 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4137 u60 60),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1363 u25 25),(R Z2593 u122 122),Z3645⟩,⟨(R u90 Z483 90),Z1712,Z2803,Z3861⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3106 57),Z3955⟩,⟨Z995,Z2329,Z3372,(R Z4048 u91 91)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4160,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1510,Z2674,Z3716⟩,⟨Z549,(R u100 Z1799 100),Z2843,Z3886⟩,⟨Z790,(R u57 Z2067 57),(R (R (R Z3206 u94 94) u122 122) u125 125),Z3974⟩,⟨Z1121,Z2372,Z3434,Z4066⟩⟩,⟨⟨(R u7 Z335 7),Z1565,Z2700,Z3763⟩,⟨Z605,(R u37 Z1874 37),Z2906,Z3914⟩,⟨Z868,Z2156,(R (R Z3263 u123 123) u125 125),Z3993⟩,⟨(R u71 Z1172 71),Z2420,Z3510,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2459912 ok2459912)
