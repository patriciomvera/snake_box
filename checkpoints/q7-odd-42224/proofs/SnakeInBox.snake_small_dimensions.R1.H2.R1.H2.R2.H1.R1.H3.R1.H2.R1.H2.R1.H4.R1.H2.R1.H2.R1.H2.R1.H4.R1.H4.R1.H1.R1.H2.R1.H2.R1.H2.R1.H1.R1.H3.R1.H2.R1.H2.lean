import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2264376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375445) (lf 155653) (lf 155653)) (lf 123705863938193) (lf 69823216672799) (lf 131407143297191)) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 100617059360931) (lf 1794255) (lf 110621361574202983892762670)) (node (node (lf 86321931657363) (lf 98967321215016) (lf 86321931657363) (lf 86321931657363)) (lf 97318390292621) (lf 103367511432038939215151126) (lf 208915397443676)) (node (node (lf 102815008776339) (lf 2031811) (lf 102815008776339) (lf 102815008776339)) (lf 3691405347) (lf 69825498701915) (lf 3326235))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (lf 11476967587) (lf 140200551866543) (lf 136904835915945)) (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 57727112224777) (lf 14832771277) (lf 111225898279995991999184976)) (node (node (lf 47832446984211) (lf 11543273516) (lf 47832446984211) (lf 47832446984211)) (lf 3154468903) (lf 53332287348761) (lf 8658083953)) (node (node (lf 121506572181645) (lf 131955757547606) (lf 121506572181645) (lf 121506572181645)) (lf 1499191) (lf 140202699579551) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3506535) (lf 13221798021) (lf 13221798021)) (lf 3557138469) (lf 1614019) (lf 130857723322538)) (node (node (lf 9731940489) (lf 17046683655) (lf 9731940489) (lf 9731940489)) (lf 792726454291169416) (lf 1695943) (lf 1007735)) (node (node (lf 7896026205551422750854) (lf 126455917625396) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1450033) (lf 6376087579) (lf 3449251)) (node (lf 6375858207) (lf 31339772813337) (lf 123710025212065) (lf 3424565))) (node (node (node (lf 84122371432581) (lf 3359091) (lf 84122371432581) (lf 84122371432581)) (lf 30239321546787) (lf 15637995657) (lf 132507057873069)) (node (node (lf 10403111059) (lf 16644243480) (lf 10403111059) (lf 10403111059)) (lf 102815948431523) (lf 132506252353681) (lf 7986798679)) (node (node (lf 720660063086346376) (lf 13893058618) (lf 720660063086346376) (lf 720660063086346376)) (lf 11879686313) (lf 6510321741) (lf 3211535)) (node (lf 18143888220177) (lf 12685107373) (lf 6644342821) (lf 3326271)))) (node (node (node (node (lf 9518817198302440767492) (lf 3490133) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15100813465) (lf 12819325111) (lf 127558852591782)) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 1925339) (lf 132507192058031)) (node (node (lf 99516339658901) (lf 13087604776) (lf 99516339658901) (lf 99516339658901)) (lf 103915460010125) (lf 122610110881943) (lf 69826438225983)) (node (node (lf 1286173) (lf 14362992726) (lf 1286173) (lf 1286173)) (lf 1482805) (lf 69825498701855) (lf 3522847))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (lf 24741763391523) (lf 9371806279240076607646) (lf 16175145129)) (node (node (lf 1695903) (lf 12483354682) (lf 1695903) (lf 1695903)) (lf 89464347826477860678582308) (lf 15906480325) (lf 111225898279994892218925104)) (node (node (lf 100615582834835) (lf 126455380754476) (lf 100615582834835) (lf 100615582834835)) (lf 7449468967) (lf 123709622509721) (lf 1729453183866896480)) (node (node (lf 8117414157133615939732) (lf 131956428636256) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 93696104730989123407855654) (lf 1843297) (lf 3309867))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (lf 99517145063587) (lf 5167947781) (lf 893035)) (node (node (lf 10805715081) (lf 94568200896536) (lf 10805715081) (lf 10805715081)) (lf 1044931881915941000) (lf 62128917192781) (lf 1007715)) (node (node (lf 31337759301653) (lf 102266795671606) (lf 31337759301653) (lf 31337759301653)) (lf 62125695672361) (lf 14832853147) (lf 3514795)) (node (lf 12819112095) (lf 11585104751532957909034) (lf 1013431976714764448) (lf 3359031))) (node (node (node (lf 10268778629) (lf 3539315) (lf 10268778629) (lf 10268778629)) (lf 56628540153895) (lf 972891882010476680) (lf 130307833036972)) (node (node (lf 29138736029715) (lf 98966515908636) (lf 29138736029715) (lf 29138736029715)) (lf 129205167022243) (lf 6107619411) (lf 16712007896)) (node (node (lf 972865490711117960) (lf 131953878499386) (lf 972865490711117960) (lf 972865490711117960)) (lf 16174686381) (lf 6241755165) (lf 3326223)) (node (lf 10625473221738958618640) (lf 12685058221) (lf 7315431461) (lf 3227975)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (lf 2617548835) (lf 12819292335) (lf 7584161895)) (node (node (lf 918820095555379332) (lf 10200743943) (lf 918820095555379332) (lf 918820095555379332)) (lf 1384489) (lf 6241787981) (lf 140203773452463)) (node (node (lf 810733705035423890) (lf 123156577386536) (lf 810733705035423890) (lf 810733705035423890)) (lf 8707709976289488486564) (lf 999917878962077846) (lf 115457138711704186097745982)) (node (node (lf 88521223397525) (lf 15436734566) (lf 88521223397525) (lf 88521223397525)) (lf 1387139475112869924) (lf 105785658228184424664121374) (lf 3391779))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (lf 3020202019) (lf 12752224416) (lf 7449976939)) (node (node (lf 1140957193) (lf 15033171975) (lf 1140957193) (lf 1140957193)) (lf 97318121824421) (lf 15906480269) (lf 132507057856721)) (node (node (lf 118209782161559) (lf 100067638165556) (lf 118209782161559) (lf 118209782161559)) (lf 12819243183) (lf 16711950553) (lf 3227907)) (node (node (lf 2214846487) (lf 16644882534) (lf 2214846487) (lf 2214846487)) (lf 93696104730988573316399126) (lf 53332689952801) (lf 3522861))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (lf 99517145063557) (lf 1630279) (lf 7584194637)) (node (node (lf 14027071633) (lf 10201096216) (lf 14027071633) (lf 14027071633)) (lf 58826892337187) (lf 12396716465226540220432) (lf 811059)) (node (node (lf 84628054144109948558278664) (lf 117659958689846) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11216124826914795126800) (lf 6510321755) (lf 3211529)) (node (lf 14966579355) (lf 105015911211163) (lf 843875) (lf 3506487))) (node (node (node (lf 11342585993) (lf 3219847) (lf 11342585993) (lf 11342585993)) (lf 88858040197222780681601030) (lf 1044953874766004360) (lf 69826572574827)) (node (node (lf 29139004497941) (lf 13892812828) (lf 29139004497941) (lf 29139004497941)) (lf 26941055131685) (lf 6241689621) (lf 1007675)) (node (node (lf 50031738724379) (lf 14362894422) (lf 50031738724379) (lf 50031738724379)) (lf 132503030800529) (lf 123709890863261) (lf 3408153)) (node (lf 10805829789) (lf 851282596235411612) (lf 1603340847549022244) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (lf 3422904355) (lf 17114325151) (lf 136905372803303)) (node (node (lf 9961593105864873607174) (lf 11275395112) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 57727649128487) (lf 5167947789) (lf 1974385)) (node (node (lf 30238247673875) (lf 139649252048936) (lf 30238247673875) (lf 30238247673875)) (lf 8707709976289488437388) (lf 122060220711062) (lf 17114710238)) (node (node (lf 121506572230805) (lf 2031823) (lf 121506572230805) (lf 121506572230805)) (lf 1387139475112755220) (lf 140202833862871) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (lf 3020234789) (lf 565315) (lf 109412288176133265261609002)) (node (node (lf 3288473609) (lf 16107044871) (lf 3288473609) (lf 3288473609)) (lf 128104984289447) (lf 647239) (lf 8892402629997261095088)) (node (node (lf 118209782210711) (lf 12080242740) (lf 118209782210711) (lf 118209782210711)) (lf 16040452267) (lf 1794139) (lf 3293443)) (node (node (lf 4228112411) (lf 17047683198) (lf 4228112411) (lf 4228112411)) (lf 12752183446) (lf 106390194929471083827036192) (lf 3309873))) (node (node (node (lf 22541666164741) (lf 3441009) (lf 22541666164741) (lf 22541666164741)) (lf 810740302977712260) (lf 8486466157489704943750) (lf 893005)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 10994736881380318609451) (lf 123709085556881) (lf 2031796)) (node (node (lf 84628054252200188107194376) (lf 16644489270) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 132503030849709) (lf 6241869853) (lf 3195149)) (node (lf 8191210140627843104918) (lf 855787295844155546) (lf 6913024035) (lf 3391803))) (node (node (node (lf 24740152582149) (lf 3441021) (lf 24740152582149) (lf 24740152582149)) (lf 127004935774371) (lf 1695949) (lf 69826438324327)) (node (node (lf 3556974613) (lf 131951865233436) (lf 3556974613) (lf 3556974613)) (lf 11068532859376786292772) (lf 1531274456344330260) (lf 8255266875)) (node (node (lf 10404369013426501148690) (lf 15436636262) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3959857203) (lf 121510666272924) (lf 3522841)) (node (lf 15100813471) (lf 69823216705591) (lf 108203214782563847118798886) (lf 3178833))))) (node (node (node (node (node (lf 286725) (lf 3391829) (lf 286725) (lf 286725)) (lf 15100813469) (lf 11732412989545260630046) (lf 130857454854342)) (node (node (lf 9887797121271134814221) (lf 3383707) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 127005338427555) (lf 1925327) (lf 132507192090855)) (node (node (lf 99516071190675) (lf 100066832859176) (lf 99516071190675) (lf 99516071190675)) (lf 130304007577771) (lf 103367511405016791359471638) (lf 208915800096860)) (node (node (lf 120409073901723) (lf 17046683715) (lf 120409073901723) (lf 120409073901723)) (lf 3691405331) (lf 53332690034719) (lf 3375389))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (lf 11476983971) (lf 140200551866527) (lf 15638257833)) (node (node (lf 1302663) (lf 12214255623) (lf 1302663) (lf 1302663)) (lf 31339370061833) (lf 15906513101) (lf 111225898279995991999184944)) (node (node (lf 47832447049751) (lf 13892943916) (lf 47832447049751) (lf 47832447049751)) (lf 4228243499) (lf 6510288921) (lf 8658083937)) (node (node (lf 121508719730837) (lf 16644751446) (lf 121508719730837) (lf 121508719730837)) (lf 34638441930791) (lf 8265145767599913156766) (lf 3162411))) (node (node (node (lf 7231862348606289805445) (lf 3539303) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020201989) (lf 1630403) (lf 1941613)) (node (node (lf 10805715085) (lf 17046757502) (lf 10805715085) (lf 10805715085)) (lf 1044931881915957412) (lf 1827023) (lf 974947)) (node (node (lf 1253401) (lf 131953475846196) (lf 1253401) (lf 1253401)) (lf 62125695688749) (lf 6107586587) (lf 3457285)) (node (lf 86441664369572614550798358) (lf 31339772715033) (lf 123710025179297) (lf 3473717))) (node (node (node (lf 92918464454789) (lf 3391859) (lf 92918464454789) (lf 92918464454789)) (lf 56627600613411) (lf 14564335753) (lf 132507057627309)) (node (node (lf 84672462880915) (lf 139648178307096) (lf 84672462880915) (lf 84672462880915)) (lf 129204227498147) (lf 712787) (lf 7986798647)) (node (node (lf 972865490711134356) (lf 117660227125306) (lf 972865490711134356) (lf 972865490711134356)) (lf 97318390276241) (lf 53332555702301) (lf 3244303)) (node (lf 53328528777241) (lf 12685107357) (lf 7315726405) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3539285) (lf 1106053) (lf 1106053)) (lf 15100813457) (lf 12819325103) (lf 1071984270166769830)) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 140203907735727)) (node (node (lf 99516071190661) (lf 11274936360) (lf 99516071190661) (lf 99516071190661)) (lf 130304812884133) (lf 119311441649815) (lf 115457138711704186634747998)) (node (node (lf 18143888236557) (lf 15033172047) (lf 18143888236557) (lf 18143888236557)) (lf 31339638579221) (lf 69825364451415) (lf 3178785))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (lf 29139809902627) (lf 12819341489) (lf 16712016041)) (node (node (lf 1695919) (lf 1695751) (lf 1695919) (lf 1695919)) (lf 89464347790445215167578120) (lf 13758931085) (lf 132507192107241)) (node (node (lf 118207768879251) (lf 131952938975276) (lf 118207768879251) (lf 118207768879251)) (lf 7449600047) (lf 16711885015) (lf 3162371)) (node (node (lf 8117414157133615939724) (lf 16644833376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 93696104730989123407855638) (lf 53332690051153) (lf 3326251))) (node (node (node (lf 581639) (lf 3211631) (lf 581639) (lf 581639)) (lf 99517413499043) (lf 565253) (lf 7315742765)) (node (node (lf 11879456905) (lf 98966247473176) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 53331750395921) (lf 1007699)) (node (node (lf 31338296188951) (lf 12214362166) (lf 31338296188951) (lf 31338296188951)) (lf 62125695672337) (lf 14967070875) (lf 3522821)) (node (lf 14966595743) (lf 11585104751532957909018) (lf 1013431976714698912) (lf 3408183))) (node (node (node (lf 11342520453) (lf 3252619) (lf 11342520453) (lf 11342520453)) (lf 30239724199971) (lf 1044949476048404616) (lf 131957301805228)) (node (node (lf 1677893651) (lf 100066027552796) (lf 1677893651) (lf 1677893651)) (lf 1053937981860438178) (lf 6241804309) (lf 1040507)) (node (node (lf 1269787) (lf 16644522042) (lf 1269787) (lf 1269787)) (lf 132503030833297) (lf 761885) (lf 3358995)) (node (lf 10625756950164884652048) (lf 12685058205) (lf 1603340847951921220) (lf 3342663)))) (node (node (node (node (lf 1204359) (lf 3490135) (lf 1204359) (lf 1204359)) (lf 2885984291) (lf 12819292319) (lf 7047274537)) (node (node (lf 918828891648401540) (lf 10201653272) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663461) (lf 5436448781) (lf 8855513644349823500462)) (node (node (lf 810733704834072708) (lf 126455112319016) (lf 810733704834072708) (lf 810733704834072708)) (lf 8707655931444491223180) (lf 122060287959190) (lf 115457138711701987074490430)) (node (node (lf 88521223397517) (lf 16107044943) (lf 88521223397517) (lf 88521223397517)) (lf 1387139475112869908) (lf 105785658223678075989245982) (lf 3457315))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (lf 3557072931) (lf 104466222547104) (lf 7315742763)) (node (node (lf 3288473613) (lf 15033491552) (lf 3288473613) (lf 3288473613)) (lf 92919941079177) (lf 8707854109071898083468) (lf 132506789224625)) (node (node (lf 100615985488019) (lf 102266661453876) (lf 100615985488019) (lf 100615985488019)) (lf 16040468655) (lf 15101272217) (lf 3252619)) (node (node (lf 4228128799) (lf 139653412798566) (lf 4228128799) (lf 4228128799)) (lf 105015642742935) (lf 106390194929471084095537232) (lf 3178801))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (lf 99517413499013) (lf 12027664488512300269574) (lf 7584194605)) (node (node (lf 14027202705) (lf 13087473688) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 15101206733) (lf 679987)) (node (node (lf 84628054252200188107210772) (lf 123157516910646) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11216124826914660876304) (lf 6510321755) (lf 3227913)) (node (lf 12819095703) (lf 855787295844155546) (lf 876643) (lf 3522871))) (node (node (node (lf 11342651529) (lf 3375485) (lf 11342651529) (lf 11342651529)) (lf 88859811084653856798556166) (lf 876611) (lf 69826572574823)) (node (node (lf 1946361877) (lf 117658213859356) (lf 1946361877) (lf 1946361877)) (lf 59926672416811) (lf 1531274456747098180) (lf 8523833451)) (node (node (lf 50029859659795) (lf 15033172035) (lf 50029859659795) (lf 50029859659795)) (lf 16174686353) (lf 123160135155916) (lf 3424537)) (node (lf 123705863954589) (lf 1564735) (lf 1603340847951675428) (lf 3260747)))) (node (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (lf 6644129827) (lf 105015911309487) (lf 16175145191)) (node (node (lf 1187975) (lf 11543085063) (lf 1187975) (lf 1187975)) (lf 57728185999399) (lf 7315628109) (lf 62129856946225)) (node (node (lf 47830433718291) (lf 98967589650476) (lf 47830433718291) (lf 47830433718291)) (lf 3288719399) (lf 1777753) (lf 17114710206)) (node (node (lf 121508719730843) (lf 17047347326) (lf 121508719730843) (lf 121508719730843)) (lf 12685058213) (lf 123710025162911) (lf 3375401))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (lf 29139809902597) (lf 581699) (lf 16040960235)) (node (node (lf 5435957257) (lf 16107233392) (lf 5435957257) (lf 5435957257)) (lf 128104447402121) (lf 778319) (lf 1085498367919390896)) (node (node (lf 6715326495144419672198) (lf 13893009460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819226791) (lf 6376104027) (lf 3326211)) (node (lf 6375596059) (lf 12282282134) (lf 106390194929469984315408416) (lf 3277107))) (node (node (node (lf 22541666230281) (lf 3457393) (lf 22541666230281) (lf 22541666230281)) (lf 810742502000967812) (lf 14564335815) (lf 892973)) (node (node (lf 1812127763) (lf 123155503644696) (lf 1812127763) (lf 1812127763)) (lf 10994736881380318601250) (lf 16175079633) (lf 8523800679)) (node (node (lf 88520954929301) (lf 139650191573046) (lf 88520954929301) (lf 88520954929301)) (lf 11879702697) (lf 6510321741) (lf 3244301)) (node (lf 1318945) (lf 103366643761306) (lf 7047241797) (lf 3440955))) (node (node (node (lf 24740957921293) (lf 3473789) (lf 24740957921293) (lf 24740957921293)) (lf 100617059377319) (lf 1679555) (lf 69826438291503)) (node (node (lf 1946329093) (lf 16644276252) (lf 1946329093) (lf 1946329093)) (lf 90673421184014633310388236) (lf 1531274456746983444) (lf 1711438235333132380)) (node (node (lf 102815008792731) (lf 16107044931) (lf 102815008792731) (lf 102815008792731)) (lf 3557187619) (lf 123160135041180) (lf 3195163)) (node (lf 88521223381137) (lf 69823216705583) (lf 108203214755541699262988326) (lf 3244369))))) (node (node (node (node (node (lf 286727) (lf 3424597) (lf 286727) (lf 286727)) (lf 10805780625) (lf 11732696719070832476190) (lf 130857454854310)) (node (node (lf 86321394720901) (lf 3408255) (lf 86321394720901) (lf 86321394720901)) (lf 127005875298467) (lf 1794243) (lf 140203907735787)) (node (node (lf 99516339626131) (lf 102265856147496) (lf 99516339626131) (lf 99516339626131)) (lf 103915460059301) (lf 103367511432038939215052822) (lf 2089087)) (node (node (lf 120409073868947) (lf 17047249022) (lf 120409073868947) (lf 120409073868947)) (lf 3959840803) (lf 69825498701911) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (lf 93469629776035) (lf 140200551833775) (lf 16712081641)) (node (node (lf 1433735) (lf 12214919222) (lf 1433735) (lf 1433735)) (lf 57728186064937) (lf 14027432077) (lf 111225344864161882050265136)) (node (node (lf 84023517438318590189256710) (lf 117659287601196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7449468971) (lf 15101272279) (lf 70927023743073)) (node (node (lf 6936696433977169445004) (lf 139652339056726) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638441930775) (lf 9371954918371161129118) (lf 3195179))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (lf 3557072901) (lf 1613893) (lf 7584194667)) (node (node (lf 11879456909) (lf 85772107743256) (lf 11879456909) (lf 11879456909)) (lf 1044928033423917192) (lf 1958095) (lf 974931)) (node (node (lf 18143619768341) (lf 16644472884) (lf 18143619768341) (lf 18143619768341)) (lf 62125695688745) (lf 104576584825608357357961242) (lf 3482023)) (node (lf 10805829787) (lf 31339638497305) (lf 123709622460577) (lf 3506485))) (node (node (node (lf 9731907717) (lf 3424627) (lf 9731907717) (lf 9731907717)) (lf 30239724216359) (lf 15638077577) (lf 131957302051020)) (node (node (lf 1220629) (lf 92369446043676) (lf 1220629) (lf 1220629)) (lf 129205167038635) (lf 745555) (lf 7986667575)) (node (node (lf 972861642219094152) (lf 123157785346106) (lf 972861642219094152) (lf 972861642219094152)) (lf 132503030833321) (lf 6510321693) (lf 3260687)) (node (lf 53328528777233) (lf 103916399665325) (lf 7315726373) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (lf 8264866511433774596240) (lf 12819325087) (lf 130857387475110)) (node (node (lf 95118293049477) (lf 3211649) (lf 95118293049477) (lf 95118293049477)) (lf 8486322024707362447494) (lf 1679437) (lf 140203773485287)) (node (node (lf 99516339626117) (lf 13892911144) (lf 99516339626117) (lf 99516339626117)) (lf 130303739076749) (lf 122609976533143) (lf 115457138711704186634747966)) (node (node (lf 10478164982626875818004) (lf 15034081376) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 29140480991253) (lf 69825364418591) (lf 3277089))) (node (node (node (lf 78582687194285503361908741) (lf 3375461) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2751766563) (lf 104466222547104) (lf 1117024664621465768)) (node (node (lf 927837191354318982) (lf 14362001415) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826474012186542088) (lf 15906611405) (lf 132507192107185)) (node (node (lf 100615985504407) (lf 16644407340) (lf 100615985504407) (lf 100615985504407)) (lf 11879702699) (lf 14564384921) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 139653010145376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 93696104703966975552176150) (lf 53332690051105) (lf 3440941))) (node (node (node (lf 1122439) (lf 3244399) (lf 1122439) (lf 1122439)) (lf 99517413531813) (lf 13758931077) (lf 7315742765)) (node (node (lf 14026940553) (lf 100065759117336) (lf 14026940553) (lf 14026940553)) (lf 32438747504683) (lf 62128917192721) (lf 1007667)) (node (node (lf 31338296188949) (lf 13087719478) (lf 31338296188949) (lf 31338296188949)) (lf 62125695639569) (lf 122060556427418) (lf 3547567)) (node (lf 10671579287) (lf 11585104749883086422042) (lf 1013431976446263456) (lf 3424567))) (node (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (lf 56628540137507) (lf 1044953874094915720) (lf 1957999)) (node (node (lf 1946329107) (lf 102265050841116) (lf 1946329107) (lf 1946329107)) (lf 1053944579064422562) (lf 5570600981) (lf 1007723)) (node (node (lf 32437673631771) (lf 139650460008506) (lf 32437673631771) (lf 32437673631771)) (lf 11879653521) (lf 6241755165) (lf 3326231)) (node (lf 10625756950164884619280) (lf 12684992669) (lf 1603340847951921188) (lf 3162443)))) (node (node (node (node (lf 1335431) (lf 3539287) (lf 1335431) (lf 1335431)) (lf 2886000675) (lf 17114325175) (lf 62129454243881)) (node (node (lf 918828892453707908) (lf 10470088732) (lf 918828892453707908) (lf 918828892453707908)) (lf 57727112241189) (lf 6241755205) (lf 9372026984762365821102)) (node (node (lf 810733705035423876) (lf 131952670539816) (lf 810733705035423876) (lf 810733705035423876)) (lf 8707709976289488486540) (lf 118761685827734) (lf 115457101795695841518534718)) (node (node (lf 121506840682651) (lf 16107823216) (lf 121506840682651) (lf 121506840682651)) (lf 11363446580124630417428) (lf 123710025195735) (lf 3522851))) (node (node (node (lf 13221568645) (lf 3506533) (lf 13221568645) (lf 13221568645)) (lf 29140078370853) (lf 12752126112) (lf 7449960491)) (node (node (lf 5435957261) (lf 15435874311) (lf 5435957261) (lf 5435957261)) (lf 128104447402149) (lf 1695823) (lf 1085498367919587536)) (node (node (lf 118208171532435) (lf 12080144436) (lf 118208171532435) (lf 118208171532435)) (lf 11745452199) (lf 136904298930329) (lf 3260675)) (node (node (lf 6375612447) (lf 16644964464) (lf 6375612447) (lf 6375612447)) (lf 104465886920854) (lf 106389051217826615441096736) (lf 3211569))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (lf 810742502202319010) (lf 12027736546106338197510) (lf 7584194637)) (node (node (lf 7674638256168252833928) (lf 10201194520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747488291) (lf 16174948557) (lf 13651140118577370775602)) (node (node (lf 84628054252196339615170568) (lf 126456051843126) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 97318524526761) (lf 53332555816989) (lf 3326217)) (node (lf 14966579351) (lf 104466222637226) (lf 811043) (lf 3227961))) (node (node (node (lf 6198790635083801870468) (lf 3391869) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 96218610196643) (lf 876635) (lf 62129856897071)) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (lf 59926403964965) (lf 1531274456747098132) (lf 8523833435)) (node (node (lf 10404368998033204142098) (lf 15033983072) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8855234388183685070992) (lf 123160135155868) (lf 3473689)) (node (lf 10805829785) (lf 34638576148527) (lf 1892455) (lf 3293515)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 87650737709102135901454371) (lf 105015911309471) (lf 132506789404841)) (node (node (lf 1302673) (lf 11543830572) (lf 1302673) (lf 1302673)) (lf 57727112241161) (lf 7315496973) (lf 62129856716849)) (node (node (lf 30238650343447) (lf 100067101294636) (lf 30238650343447) (lf 30238650343447)) (lf 4228259887) (lf 6510288983) (lf 17114579134)) (node (node (lf 88521223348365) (lf 123159664394326) (lf 88521223348365) (lf 88521223348365)) (lf 12148056213) (lf 140202833862815) (lf 3408169))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (lf 3557105701) (lf 680003) (lf 15906726059)) (node (node (lf 5436088337) (lf 2031623) (lf 5436088337) (lf 5436088337)) (lf 97318121808009) (lf 909391) (lf 1085498367650955440)) (node (node (lf 7895918115861830975622) (lf 117659824472116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16040452263) (lf 6241869907) (lf 3350935)) (node (lf 4228112407) (lf 104465886920854) (lf 123710025212121) (lf 3375413))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 810742502202318980) (lf 15638077639) (lf 7315497005)) (node (node (lf 82814444134824463330082835) (lf 126454038577176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 96218878664867) (lf 15101206673) (lf 8523800663)) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (lf 132503030849705) (lf 794717) (lf 3326221)) (node (lf 18144022470681) (lf 104466155389082) (lf 7315677253) (lf 3522875))) (node (node (node (lf 24740957888517) (lf 3506557) (lf 24740957888517) (lf 24740957888517)) (lf 127005338443943) (lf 1794253) (lf 110620845065368920025317422)) (node (node (lf 3557007381) (lf 139648446742556) (lf 3557007381) (lf 3557007381)) (lf 11068532859376786243596) (lf 1761367) (lf 208915800211564)) (node (node (lf 102814874558611) (lf 16107724912) (lf 102814874558611) (lf 102814874558611)) (lf 3557187603) (lf 1826911) (lf 3244315)) (node (lf 10805813401) (lf 69823216705567) (lf 108203214782563847118569510) (lf 3293521))))) (node (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (lf 123705863905425) (lf 11732696719070564040734) (lf 1071984270166769830)) (node (node (lf 95117487743109) (lf 3441023) (lf 95117487743109) (lf 95117487743109)) (lf 127005875364007) (lf 1925315) (lf 140203907735783)) (node (node (lf 86321931657349) (lf 11274838056) (lf 86321931657349) (lf 86321931657349)) (lf 130303739125925) (lf 103367511432038389123694614) (lf 70927023595583)) (node (node (lf 981871590655615122) (lf 14362001487) (lf 981871590655615122) (lf 981871590655615122)) (lf 92484965266054652776169490) (lf 53332690001951) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 140200551833759) (lf 136905372803241)) (node (node (lf 1433759) (lf 12482723847) (lf 1433759) (lf 1433759)) (lf 57728185999369) (lf 14832738501) (lf 111225898279995991730552880)) (node (node (lf 87421443301523) (lf 123156845821996) (lf 87421443301523) (lf 87421443301523)) (lf 4228243495) (lf 136904298930391) (lf 8657969249)) (node (node (lf 8117288054694580748428) (lf 126458870415456) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 93694038668630720082395158) (lf 9371950412022486253726) (lf 3244331))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (lf 95119098552483) (lf 630853) (lf 7584194667)) (node (node (lf 14026940557) (lf 92369177608216) (lf 14026940557) (lf 14026940557)) (lf 1044931881915957384) (lf 1712209) (lf 974899)) (node (node (lf 13745439023113) (lf 139650057355316) (lf 13745439023113) (lf 13745439023113)) (lf 26941055115281) (lf 14967087323) (lf 3490053)) (node (lf 10805829783) (lf 1405154423445291048) (lf 1013431976714764496) (lf 3522869))) (node (node (node (lf 92919001325701) (lf 3473779) (lf 92919001325701) (lf 92919001325701)) (lf 56628003282983) (lf 1044953874766020804) (lf 131957302050988)) (node (node (lf 15944596496403) (lf 94568469331996) (lf 15944596496403) (lf 15944596496403)) (lf 102816082649251) (lf 679955) (lf 16712016089)) (node (node (lf 972865490711134344) (lf 126456320278586) (lf 972865490711134344) (lf 972865490711134344)) (lf 11879686289) (lf 761933) (lf 3293455)) (node (lf 53328528744465) (lf 103916399599773) (lf 7046996005) (lf 3211591)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (lf 1335331) (lf 17114325179) (lf 1908841)) (node (node (lf 112711552966797) (lf 3244417) (lf 112711552966797) (lf 112711552966797)) (lf 8486322024707295297670) (lf 5436448837) (lf 140203773485231)) (node (node (lf 702645114753925252) (lf 117659019165736) (lf 702645114753925252) (lf 702645114753925252)) (lf 6936768500368374268044) (lf 122060287959238) (lf 115457138711704186634616894)) (node (node (lf 10478164982626875768844) (lf 15435874383) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 31339638464533) (lf 105784551419033653416149022) (lf 3359011))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (lf 29140078338083) (lf 12752224432) (lf 1925227)) (node (node (lf 1187857) (lf 14362402902) (lf 1187857) (lf 1187857)) (lf 89464347826477860678565896) (lf 14832738445) (lf 132507192074417)) (node (node (lf 118208171548823) (lf 139649520484396) (lf 118208171548823) (lf 118208171548823)) (lf 11879702695) (lf 136903762043033) (lf 3195139)) (node (node (lf 1302559) (lf 131956831289446) (lf 1302559) (lf 1302559)) (lf 93696104730989123407757334) (lf 53332690018385) (lf 3457325))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (lf 95119098552453) (lf 112163408068740) (lf 925805)) (node (node (lf 11879587985) (lf 102264782405656) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 12396644407632502292496) (lf 811091)) (node (node (lf 48930482233353) (lf 13893025846) (lf 48930482233353) (lf 48930482233353)) (lf 11215841098488869093392) (lf 1810525) (lf 3383707)) (node (lf 12819095707) (lf 94905178124557991190806554) (lf 1013430876934635680) (lf 3473719))) (node (node (node (lf 10268844169) (lf 3187075) (lf 10268844169) (lf 10268844169)) (lf 56628540203047) (lf 1044953874766020744) (lf 62129856929895)) (node (node (lf 3556941843) (lf 13087506460) (lf 3556941843) (lf 3556941843)) (lf 1417261) (lf 6241853509) (lf 1007707)) (node (node (lf 32437539397651) (lf 1695811) (lf 32437539397651) (lf 32437539397651)) (lf 16174686377) (lf 123709890977949) (lf 3375385)) (node (lf 88521357631641) (lf 103915996946589) (lf 1603338648525766692) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (lf 6644097059) (lf 17114325167) (lf 7584161833)) (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 31339370061863) (lf 7315497029) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 16644374568) (lf 1237015) (lf 1237015)) (lf 8707709974640019669132) (lf 999917878962077846) (lf 140203773386943)) (node (node (lf 86322065875085) (lf 2031695) (lf 86322065875085) (lf 86322065875085)) (lf 1387137825643986964) (lf 140202833862875) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (lf 24741763391493) (lf 12617908384) (lf 7181459499)) (node (node (lf 2214731785) (lf 15436144742) (lf 2214731785) (lf 2214731785)) (lf 97318121824393) (lf 663631) (lf 1085498367919587504)) (node (node (lf 118209782145171) (lf 13087703092) (lf 118209782145171) (lf 118209782145171)) (lf 12819226795) (lf 16711884953) (lf 3285391)) (node (node (lf 2080595991) (lf 139654083887216) (lf 2080595991) (lf 2080595991)) (lf 12752183462) (lf 106390194929471084095537184) (lf 3244337))) (node (node (node (lf 13745036271621) (lf 3408241) (lf 13745036271621) (lf 13745036271621)) (lf 774711505958748292) (lf 15503909063) (lf 7584194605)) (node (node (lf 1204243) (lf 13892780056) (lf 1204243) (lf 1204243)) (lf 10994736874783114616866) (lf 132506252353741) (lf 2039989)) (node (node (lf 84628054252200188107210760) (lf 131953610063926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 11879702701) (lf 761947) (lf 3178765)) (node (lf 14966841503) (lf 104466222637210) (lf 7181492323) (lf 3359035))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (lf 100616656707747) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 1677893637) (lf 126454307012636) (lf 1677893637) (lf 1677893637)) (lf 59926672416781) (lf 1531272257321074708) (lf 8523833403)) (node (node (lf 10404369013426501156891) (lf 15435874371) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3691421747) (lf 1008927827197264028) (lf 3490073)) (node (lf 123705863954585) (lf 34638576148511) (lf 108203214782563847118798918) (lf 3342667)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 140200551866551) (lf 16712016103)) (node (node (lf 1433745) (lf 12080021511) (lf 1433745) (lf 1433745)) (lf 57728185999397) (lf 14027432133) (lf 62129722499121)) (node (node (lf 47832447000599) (lf 102266124582956) (lf 47832447000599) (lf 47832447000599)) (lf 7449485359) (lf 5973401625) (lf 140203706269886)) (node (node (lf 121506840682645) (lf 126458199326806) (lf 121506840682645) (lf 121506840682645)) (lf 103366241058964) (lf 140202699612375) (lf 3457321))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (lf 2751766533) (lf 811075) (lf 16040943787)) (node (node (lf 5436219409) (lf 2031751) (lf 5436219409) (lf 5436219409)) (lf 128104984289417) (lf 1712335) (lf 1085497268139327664)) (node (node (lf 7896026205551489900678) (lf 123157382692916) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 16040583343) (lf 6241869851) (lf 3424517)) (node (lf 6375596055) (lf 31339772813353) (lf 123710025212113) (lf 3391797))) (node (node (node (lf 9740061023700435124228) (lf 3539313) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1368103) (lf 14564253833) (lf 7315497005)) (node (node (lf 10134659219) (lf 131951596797976) (lf 10134659219) (lf 10134659219)) (lf 102816082665643) (lf 16174948497) (lf 8523800631)) (node (node (lf 119307817394327) (lf 12482895930) (lf 119307817394327) (lf 119307817394327)) (lf 16174686383) (lf 6510321693) (lf 3162383)) (node (lf 53328528793625) (lf 12685107381) (lf 7315677221) (lf 3277119))) (node (node (node (lf 9887797112474236461060) (lf 3539325) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875314855) (lf 1925325) (lf 110621361578709332567638062)) (node (node (lf 3556941829) (lf 94569274638376) (lf 3556941829) (lf 3556941829)) (lf 97318390292645) (lf 103367511432038939215151174) (lf 208915800211548)) (node (node (lf 120409073885339) (lf 2031683) (lf 120409073885339) (lf 120409073885339)) (lf 3959873587) (lf 53332690034775) (lf 3277083)) (node (lf 10805813393) (lf 69823216672815) (lf 131407277777095) (lf 3342673))))))
set_option maxRecDepth 524288 in
private def p2264376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2dd6343861b0c0913a6274857f09fd2dce37587230e1d2dc604481fb03591cae437872b00112dbe03982c68ea721ac3a94b6d8a6e18ac039847094ab1a1c30148118b6e29544084b6b93661b8c4ad4b69934a1b944ad4b6793c221ca5b2c39316c7283c27a4b618de22d7e2b286fe8fef1fdc23b4b5d8a4603e45ae4a13847a185c15747bf8a4603e42ae815914261efa58ec5d10c262bbc58e85ec96bb056450a839296b70ddc1d64a6387760ee419d8a6296b3144c22f851896af2d2455d86fe96ab0fac1cf4b538d9a1b443808b51906617b25a7c5370c562d36039846c9697175c2ec89cc9693157427a4b478c4a2d1629886e896871b2c27a4b4186ee0e4259fc11d0232276259ec23d10070ddc1ca47bf8f7e200c59dc39514bf1b4c27a479f94be1e7a59cc701166f2aec27a4b358dfa2cce51486a8966309dc5164b2f823e1b941d54b2d881a0f4e0bd83d28f670d9c1ab80ac869f0d3c3d980989657078c2dd4a798df620ce53c88328eef299c3bb47798c9e1bf23b9c86d0ee51d363a687788ec31d8404c4b298ba217da593c9d5072d1d163a2879e964b09fc1db4b2384be11443044b21826e0eea3f8c7f108ed2c7e5098802963b20bc3ce4b1b826214522d6c5ad02a52c6602a82ae962f174432985ec962b17bc36784f6962715f42da4b1182620ee2587c3f3076d2c3607c84f696170d04216415d82ba0b02584c6290d7d2c1e2998a9e8fe709dc1db4237846e0aba39bc4770e6e1fca582c08f06312c0e13283f507512c0619a822305d92bfe41587768e831f043e187410e8a21e44198afd8e021b242f64afb86f2280257cc13107752bde371826907512bd630785eb0be61744120823d1252188447f49f987da10bc21b841913f12bce36e86eb0b0a15743878a9b0dfd2bc62f686c90df92bbe309826905512bb621a859d15b12bae07c8398901b220c406425d88120f5a12ac255001e0972574c20506da10d23efc765109e1f7a573c1cb019e02b2572c12f0a252b8e2ce871e95c316542874adf825a02b2508ca110fad2b764ef887286bb0d740564adb84fe182256cc37306be02b256bc4df01591fb6067833301591cb639687ed08ed2b5633985850e212b4e2e885ec95a313343544acf8c461162566c6eb0df92b2e1bc8397159327bc37e4ac790da21e2562c4e30a011c4e12f827f1362174436d85f88e231c4c360871095871bdc1e44ac18d8e1b343874abf93aa0e4255ec23d12892aee43c880590da2012553c361154d2ae636f83f907552ade36686fe883b05ec20e83d6956b080c21a4ab386760b1a558c6730d412abe22b8518955b1fbc23b478587ca0f5a3a4c7490f092aae210842301592aa62cc871c954f091c160474f8e9e1f5c1e54a69881629a2552c5850e1d2a1e0e283d707b607245434aa3883e0ee2550c62b15152a7e26985ce953b1c3c54dc88110e52a662188a97882e10640564a95858e087c1644a398e4e15742dd4839947220e2549c40907712a4613d80ac951f283c27b4a8d85c20c42545c5370dd12a265078396950f0cdc0564365849a0d941644a85884e0ee2541c6870e352a0622b851494ff1bac32d86fc94fb1bc437f4a7b85fa297437e4a7990ba21ea53bc361049a0b2253ac277077529ce104853502cd29c620a871a94df0074536c441088611b2535c30f062212c40484a69881a02b2530c27b14c1299e415887c94cb0cc4531c1c90159298620883b494bf1d143e147878e9a1e1a52ec87b0f5f21743d74a5b86b602b252cc857105f21dc4174a57881e0f5a24fc46f08da127c2274a558e82209a529c565031d294627184f6949f15ac3804a4d8ba22372525c4570c111dee438877a8f5b1f0443687ac94930d8412682c0948f0d841b7892a8f4b21c43d2483190da20c24aec95d11520072522c36f058d290e29b852d134529061b786bc947f22044114a3d93be1e6a51dc1d1030d28e64418854946f0fe438747c98f92220c3b74a358cea19bc519c09908ee1d8443887ee946312242bb4a2f83aa1c72516c3b70776074c09e4829905620a2515c5b710eb21d443b8824945327a442b4a279102215241ec86d10791f4e3a687d29103220c4404a258ce61a8a511c5850b6d28862be870a943f221c3e6c86d0f9928762808a1b910e286643688108f8f1d343e34a1782aa28563df8a1390ee1dc2430c6d50dfe2184508c88310e5283e4f687c4941b15ac37f49c9882a2722505c8610da928260bd83d6940f153c37d4a0581120c623b4c7eb0e7b026439e8768940715942db4a01846a0e424ffc08901a927f6120839093f7088c14749f983fe02b24fbc1f9041602b24e4c41906de02b403689c893eb105438e49f3847a0e424f8c3790e020e4c4f7c9c710f127b63a4880893d70de41c949e990ee21d24f3c6e30ba208e413485ed13cb17e44f1c82d13c3220c41c49df91061f224eec00d002e095a4edc18f031a01f40b7816d13b3002404c872f10e21d823adc75b0e670024398c7330e61275e2f689d58f86274e42e883293a30ddc1c949cf90ee200a4e6c00908ee1cc443587f0939712242bc49c9858e0b2410f828e938f1d043e049c58de21bf24e1c8770f7d1ece3af886f0f6527061f383d1062926fe30e827f058d121e243801c937b1b9408f85210a0526ee13786750bf1158e26485630b75) (q (ReplayFast.packedGroup 6 0x2e162be871c962f006c00c884695970b344ec4aad84c22cfa536c7d10fea140a533c3490d5127ee11c8b16939302741ba49858dbe0ea24c0c90b120e27624bec1cd01c205024bcc40907c210b45ca87b292eb0d84216497186ee21b41c9894d93861f2a49bc41f07b9242603784df01a923be0bf8a6686f70dec1be873290d321a41eb48d3883e0f521e9c3e106ae0d9c1e948958ba6282a441c5d5141521de327891487a729a41e980ac90e315241ed486f847a2392436c377075521ae1bb83a890d306142424867882e2722432c3e717a1218e3788aca90bb028c536485b8dca2e1200ec8bb0039213e459884e9093224c4244847917e211a422c8a5108920fe450883e905722bc4154821916e208240dc8951035206646188188fc722643f144438982110a245c05113f51166260845888ab12e422a44538972114a22ac43b08a9114e21d84528037006c24540118022122a00cc019091500764be801c909f25d400e484991a60072423c981003921164a6801c907f24dc00e482b92e20072410c9790039206e477801c9033261400e47e392120072242c485003911ee23d801c8883110400e473b8fc61cea3f0c7e30fc11eae3f187aa8f031f8c3c0476d8fc61db23aec7e30eb91d563f1875488ef208423b409990420262004c82100111ff641087fc8e6b213c39a47d590d61f523cbc86b0f2d1fa643587e8902f21c4556472f90e21cba3acc8710eb11d2e437874a902721bc42447a390de1e8a3f2c86f103508763f2821c83871f940e1402d8fca00b23d0c7e50f411ec63f287b08f2321b43c8473f90da1cfa3c7c8770f1d1dae43b876a8ebf21dc3af47d990ee1f6239cc82b0e711fd641588128f1321743c4476390ba1d8a3a1c85d0e851eee42e885a8f2b217441f4639910618e22a2c8830a891d9e441876681bb220c06e46d590ce1b523c9c8690da91e4643286d48f1f218c36a4639908a18e23c4c8470c71151640b85448ed720642a244778fea11da1c3c7bb070d08763ca821c8ecf1e3c10e47638f2608723afc7910439070e3c481c281bb1dac06e40998ece02623a5c75f01311d1e3b18098805b1d2c016473f8e7e00b23a1c74300591ce63a3802c80131ce400447358e6a002239dc73b00112d2e5c68b98967f011c59f47ef897a1fba543c43f169529b60548a86893f29b424f49e78c26279a5c2c51f17092b563928ad495e71c8c57949bb8dc626ea533c40914cd2dee3148b7a959f14ac540444388862b3a55cc37f157109c6024827084e70124139467f897a19fa268c4b709a119f625e867c8d0312f434045938976164a2c7c4bb0b1d164625d859080bf011402f405d808a017222ac04b08a9114e0258452899f12dc2674125808e04925bec61d16f91fb626287ec95cf130c5734075809a01d209ec04f0279050602781408277013c09d413f809e04fa4fdc33513f50a36028828c851701441454693898a1a4a144c05105110a3e028828e8b4b130c2d24695898a1a522d3c4c30b4d168e26185a288b3110c22c4697898a1a5a5c0c3391701306626e80ac982f19cc60ac5d10bf1304e5a186fe9823105421a4c0f8b321722606c4570c052e16271811f0a012d3622b8b4c8ecb1d9404c47df8ad62e12201c70d0d460d1438586a303820d343ef8402981717845864c09823e258a397c72f00111f763f287dc980f0f2c3de87d791061f5a532c0cf14c9301636885ec980704dc1dc4c0189460352505c88314150d661b58359015927fe17083d48efb01bc4ff473182ea0024398877c8fdf11dc33e87ef10e2212a5ffc33f01590f461e8830e97fb15f42874bfb82720ee25fcc5470e39297e52f839297ef12b4257831497eb00fc0894bf3849e0b025f8cb370dfd0ed6027805107692b1e4b08ac697df01cc0b44bed8d0a1c6a5f5c23d118d2f861b984e10d752f361f18be117992fa60c383d697cf0d8421b4be58b1a162c5194be3977e13ca5f0c40f07c6282456c478b8f1602620f4c09903d21e2e3af886f0f152f7e04f809d08512f76346871a970b03f45c24bdb898612fc2e64bd98dd61bfa28bc4570a2d10161a2834d080a1f7e3ef80988ecb213c3b24bd786d207fc4ff4bd5895a15ca5e9c37715ed2f462a483d693ff137c4ff4bb18dd61c3a5cccb991761113e220844e979f0f845e6c40f08652f2e30d86870d792f260ed8432978f06242bc4bc58d0a198435d4bc38bc61c023cfc3950f3e0aa25e0c3f307a92efe36784ed0bdd2ef609585129777138c27a4bb989c62ce2305c4c50982182a548c3b9076e04b45484bb78262058a5dacba5076d2ece13d83b68f831bac3e04bb18d7a1afc256863b09152ebe01e8112965b0f8c5964bad83a602b25d5c1170a012ea625384a108cd28863368a20974f041c0b44ba5882610440564ba387c623aa5d0c3f315ed2e7e5a9874107212e761bb8a00973716642874b998882110c2334ae3952e2b8a5cbc36d14b52e5609683b89727109421380ac972313742e64b8f8262059a4e5c47f13952e3626284bf0d79299e1f183d690132024533870297171b2c2794b8989c6140a2bdc27d0d2218122bac57b08fa15d25c3c6c70d8a2d925c2c7c107252e0e56289a0958f22a405647c18f822b1c37f4b818c7e0baa5bfc2e104492df613e86890c092dee1b88b7980e20b1a5bbc379072d) (ReplayFast.packedGroup 6 0x2e940f88a5b085d35960ff8d6386da10da3e4c3ad0f9205526b0c4e309ea13fc6afc9cf101d357607c85ad16792bd64e98af49ab727b43e8497181f225c2637c60f18de17b26acc0f918e5355e50587bc9aab18541348673075a34c42fc4d5383c6054a6a8c6f11291353e1ee83d507c6061a6a6c79110f1352e5a48a0f07252cde079856b166e28326a4c33b067a1c6a6a3c6c509c6139c2fd872f0fce114a6a2c4d5096534fe19a8d3e9a8709141ca4d4182fa0f5a680cb2f1a02216a69fc22305d50d761b8835c9a7b149c5cd4c73878a08f463986d10d9e2a3c1ca4d3b8afa173269cc9d515d534de22987e90fe131ce11e8c729a6b17e42fb82670ed31da42294d33838e04ea698c7950f9d30662e485cf0b3a3062697c6cd0e192b7e5d283b707720a1c56f4cdb8c96336a174c2e9044934b611c83490ca62c72695c38107061cba563c68b0b3227dc2e648118a46204442d495d92c222a42ce8597152e2b1c4ae868f8d1e1c6a693c61f12ce1744327860f19e225b46938d2993a621ec3814ca987861b8c13485f90cda32a41d44d2792c222a42f68d0d047a247c54c893299e31bac307861f12ce193c2e886fb10e621e443d89e110621eec67885ec9a4b2b34691ca290d451dce3b988269a430da41f684329a3f343432d8d1d93a621ec37e4d1b8dba16143854d198dfa28a43504d178c9e08f468ac6fd13de0e42633c6dd101a220427f8c670e153386079856b19c22832689c37f101a148c271885b19ee1b942bf8a0b09e603ac07b85d3088e220a674cce91a2327bc53e4d0f86d20fa421b4d0d8cb63172685c6090c06342619e8288963f2c7c0aa4d078bd61b3c2794d0589b614c42e746338796036c1e483cb0c6605d43c087f69a07195c1a48b3495330fa454c4d018fea1f4267fc4e30a3e157437d887310f221f44068805105213d40a280f9128d33f649383ed11e933ee47483ed1235294628f8a5099f3148c2ae8ce10df533de28f8bba99eb148c26681e7147107760b681dd031928d635486a3099a132451a4c5388ae180c3048c53067a122434a41458aba138c36e8585169214040a285b699e70d9c21b4cf18ce61b6c35182930bf133be20a843099db2e942184ceb8c3e2502674c3c51955339e2918b4899cb0dfc1fc8af7143e3122671c3f707ea1d1a670c879100a13ea176c33705d9337e26d85250b9d337622b899c940b0d9c5024cdb8ba6317266cc0890359335e0d881bf0b6d3356425867c941b1bc45064b0386fe2c0a65bc37f023a32da669c7f10baa1cca65ec59919792c5641789cf089608fc58a4cd187f21c321e7c3f9079d0d463dc835082af077c08e8156999f19c43864ccd885a2fec3d94ccb882a0ee2664c3eb07d2239a663c1b7079533162b386550df5330e25b84bb0b65330621e843909e532962ea8ca4997f31a464e8a32997b14942e4466f8cde17da646c437191a10c211bc059046d32ee114826105512ab61d48aad075532e622985fa996f0fdc1d54c958c8a32543288816996b10541db4cb38afa1c3a658c347055d32be02d81e102b10bee03f82fa995b097c2fc4cab86f2307a654c3f30e35329e20083ff0ec1329611685ec83cb07942dd45518aa216da353c4b7097a1a9a248c491091e13ea441c7f70e760e1444145b9896e12ec2dc4ca3902e328627a849509ed327e2728a0a993b10f421c84f68a77139429d84f48f1713942a885810a8906d60d981b50e1d07ae3c581ea993712f425d870a993310f421f8a0a98f31bdc2c48c78992f1bdc1fd86770e19325632285f3088e205a649c18f09f601dc2228042991f24346474c9184a60e7a647c011003600643f14c8d88262b62645c28b1913005c09e4c8787e61c32642c5311907187c3744c8195b210ca63fc6730db61c2a322c6450ba617b263ec4e50aa213d263dc6710c8a1a8a63cc3fd0e1d31de36e89a2944f289c3514c758afa1402639c5ef106e20d43e389ed072a1b4c586472d8e5a1d5a638c4370862104c3d94c6f8c3e17444b34c6b934e31ac4cf4c6d8c4a25a2635c4e318a1206e008881a98d3011c022815498a7314c28a4c6788a219b43014c658fd20dec22983950bee318e3ca87c298c3174430985ec98bf134439687f898bb08e42f64c5b822e055262cc0df0279315e4a7801b00220064422476f901a1dba62aca590d45314e09c85a50a1d314629180f30abe13d2627c33b0515313637b8aa49897005c007810e98931bdc6204c478e16286c27f4c4586661a4a621c5510ab61fda552c6dd1549310636d86730e19140e08f86e506fe0f0c3de87c513be203457f8b2f075a140c0aa83f707ea09a402d8c3f8e8e1fa422a4c3d8dc609a43098c3c8b5b047c27185230f7a1f144068aff13da16b261ec5d10bf530ee295861f08ae11b402a860904be0ab261cc61f08ae14ac304851504be045c1d345ad90b616b427a4c378cda181261ac23d07292576008895c9867187c3024a99886e0d9c54c4b1780222c5a618c94d072930be2c08589146530b602d81e702b1176616785d90ecd30ae02c82ac985319b44f340dd89ce046406e4c27868e01ec17e4c2589ce13d2611c4570c3e180a610c10d020a211a60fc0f9072530762648a32983718d45e8c0090f520b5a4aec01b0032257240dc01b0032206a556c26515592e66597885b07e6))) (q (q (ReplayFast.packedGroup 6 0x36f469d89650e4e25a431386d70dd224cc50b8da89a7722a469d89049b7b22a44828d5b1a7718ac69d4d5b9ab6259269dc4050a1a252437485271a76258a6adcd5b1b7936fe2238cf89b7b101436b89331b7715744ae4ae786da0d6c54b843115ce1c72453c611114d36e668282c69ab7148c2024d3b9b2a285e28f811f06ee03e450b8c1e9a0b22a469d4b23903a1642454cb231152187c4b349d984ca09844ec4b238a1a25242028d5b023e1b9468288a912ce0f0c36b89330a3e03e459e87bd13be20341d68b231711356e4548967080a1434148814312c6187c29584571502342c28780170277075409d4d058a1a25241bb8d9491531014286894907861b8c13488a90a3614c4295896512c6365408f83771b3e356c1d648a98c26365445489690a1a252420283c301f22cf44ea8ad2915314344a4837704d21b8c2fa840507860a440a188a90c4a36e44b18459023e34141d689650f9614844e78d9e9b7314344a4837704d21b8c20283c30ba203e459e87bd13be27841d685fb022e114428a4db78c3229526dac5230aba16da682c53109b6119c237803500ea03240658d050b9a36c62a38b4a947f1c3c51f85b6944f289c3864d9781d603dc3974c6f81ce1cca4afcd2b075914462cc85270a21229e6208673144d10166d88905119e14dc2868949114e257c6cb86e90dae189430f893312d2259c1df8377047a193c371826918de2c7441689df10d60eb40de84049b2f36c4482850d12921b7c6da860f0c4a187c4b489670c9e09a433985d10bf220ec4178d969b6b2a2c4674db39102346a6d8caa1119d161e29786e889d31bbc27485870dfd36be31386e89b5b189c32789689b571bfc37e849b0aa61fc25e4c3f31791363e30c86e89b1307540a0458793d2203a2bfc5870afe28ca286c50d1b29284e327823d14261e744e1882f180b30141c84ad38c9e08f45694bb78d5e29c25b1c1c707712cce0ff81f1174a36222e2cb330e0514362e289690a1a146c327852b0a6e14c44b188cf12ca367c2ae872710112bb63108ada956b1b2437d45c58a1a171429b88ce92bb03e44ae887f10f21f1c4028a5e92bb03e455b86ff183e1b2c5b145c5976e14344b088a90b8a247c32d824112ba1c0c566855d12da2bb44b2495d81f2146c43f88790f8e20141cb86d3156a13d22e2cbb712ba03e40a1850d12c222a42e28d8f07e610544b686eb1b5631c41f688ed0ad61bfc43c880519ee36a26d5c20b12ca2bcc6d4c52b12c5363e1b480f9086a10bc10580c901a2259435f855d0c860c2c38182c910fe24143e383c51b4d17161b48ba5077210d41db842f038e0fb4056820d067a171435e4d278a4e25924aec6270c3224144b383c512b92bb620a871d0b862bb2639c41518db1c7428483b8976f143428d852b0a62258c4b284e30e46367c4b68801082a0ee4406811714e21c74343857d12ce1b842804ab58aba363c4b2495d8c1e08f42e88aeb0f86274c2f6864f18d914363748961115225744b18bb7156a25b420a8a710e3a168455483b9076e0cf44b281310a1a02b42ae88cf19e2148c4b487270c5625a4307890518e6349c22280c901a211a255ac6e9156a18643108969120a193c390823d18de35d6418887915992ad64ae89630dd2183c4b385d119e225a43278ab5105a365c69dc62b120933c631286e8956b22044f089670db61bac39086730e1635d45fe495d8dd2183c55a851f0a3a233c4b282090c4a187c315896912ce241432785d10dc208f42f6882d1062278443c895d0a9e32b44b6872119e132b620a8a71076e31d63368cac956b1ba44b088a918ea259469d854f0ad623b410185cf1b5225a435984e1174a2ad26d4cd3b0a9e15ac47682030dd2193c3158905047a31bc418887912bb173c2e48a9f09ba25744b68d918e422b3269dc4e30dd225844548b4712d2193c3158905047a31bc4168835101a27b427a861f01ca03f407c896711da233c37081fd1b2205a408b84651a762b1263acc6d0aba1c9c32788091b3e31d44674bb781ca03f407c88ed119e07f45db4da7847a0e626d2c617047a0aa2323c6470dda1bf26d1c6770ce228ca6d0c4e316af15745ab4d9f89c603e45a44a2b94561bfa6cec031007a0b126cdc03500820b126c9c1e3140535f637d88750b652ca630886db0ce62ca260bc611182d31d630f89671b2631d46be4d9988aa13a26aec3c31ab931d61d087270dc2193c2e8862b120a183c453895f1b26045c6cb882d1062203444088591b3225b420a84e30a3a31d438e4d998ce61bac2014d978bda08f46cac6d71265364e4b088a91b231b9c1dc8ba5040a01bc0b3446188c208140b34d8f8a9e3414101856b11d936363c98a0b0f8e2004439839709f217a43804d8b99de10540f88d898f6610ba6c3c5150a1e075406f813a9b0b129c2274d6d8fa21f343fa88871ad928761db83bb07e6045c50e87109b0714ac22c4d818e961d5c03f4d7f82d2037c0a04d798de635e26bec13112c535ee08b81669af31bd45194d778dea1c2a6bac9670c1e11445944c1d899a30726b9c11f0a422cbc36985009ae31b3c2f84d6f8d7e1ad4199869698c308f46304d6d8a021b2c5524d6b86ee03e42d68c1e9ad3194c3514d6786ee27ca41cc8390bed33b620b869295631b2c68d41158e4a2ac2088c111001a045252dcd6519da) (ReplayFast.packedGroup 6 0x3f44628e2d0af6389c46e8e1f11bd38b646b88931c0a27e46b288c907c6196c715c1470de21c02714c415076e10d413d8bf89b9f1a6c47188d711260d04315880f104a373c46f86e90a3614ac46c84e31c4e2b5c71288dd0dc2388a713c4170d161c6a712ce0500e236cc5bd4e23882a1c741dc857d1755373e34d88e3026a387c6e788dc9c432e4c1db4dcf91a2235c449889111aa089c1a0862b0dd21b5c28d85310a56232c2bd88db11b2193c702855d0e4e138c0578071058e2a5413f88cd06ee1c0c439887f10f21f5c3e38805072e13cc07e8447118a27e45fc8d651192096c21a83e30686373c1f98147098e1bc41e485b305a615fa694c55d1a51387e09a82270c561ba429888db0c9e384470ec55d1c371c9c6944e118c9e35f2707c5890e1d380e37d8879106217c427688609afb174430885ec8d370d0431586e90a3614c429588db11b2138c2c286d71196157437587230d36237c35ccd7d0d720e2c6d04df5858e36ce54a828e874b1b742c2880d11022b141d28aa49afb208c43985b30df6131c526c6430d7d1ae636e8c67149a282a09ac3410c5637b41618df5026a1ae446f86e90a6214ac46d88d90d3a238c2ae869a8d3b235c0288d491c091a6e39386eb0b0a36cc68d869d0d3635f26d9c885111227a441486fb0d3e16ca5b3c64f0dd6384251fc6db182d1ae609a8df50c560d0416482c31bda2d1c46d862b0dd214ac23188d911ae014435e833d09c6157470286bf0c8637fc47186eb0e46161437d8c6710e504d66fa862b06820b2416180511bda04d436b86e90a6214ac23186b9128624ec49e893f0d7e1af4321833d1c0a251c375872319fd1ae602883c1147e2e3435e8e19067a384c4a98e0512b61c8c35c4a3f932a38644ab46b98dd61c1467f86430d72367c3368db31001211636e86eb0b0a15745528a3f110a05344e78cf6826b380c6fa86d70e0a18ac1a082c900d60b0c6f687210dd61ba4298852b16ce38541e08e0f1c3204d44224e1980a209ec70bcba5015a2d8c21a4e0f8e42263470789889c2b24fc49e864f19fd2d9e12f827704f22d9a709c951078224f25b3c6eb1c260f0436f893f128215745b34e138dd6254c4aa855d0db62d9e339864f1bee2d9c37d41359c1a1bac12f83c112a6157470789510a5604d413e864f12aa384637d8ab18db62ac209ac051051e02b409a8a809c1f1bac3828d9f19fe200434d8db29c1b24ec1e0894e82672e940994e039bea18ac1a082c900aa0b0c6f68e029c170fbc1cf4133826602b2701c0510c561ba436b85310a56380c6a48e099c0a381e26284c30e3138160568a97086a072c38e4e039336251c4d689a501f20f046cf895b10162e941dc874d086a045c0ed81508eef1ddc0a84e0192ae0f044a14dff8d7e1af419e8dfd8c761a5a6fdc9e914fd2ac6339887313c237da420c5850ce637dc420883d0fea221c55885009bf30dfc1fc83b09bef174430885f89beb18ac28d86e89be737cc291851f133937ce46d851d11b104ce09983b89be318ac6f7c073059137b63158deb80e20b226f4cc1d0d3a18e26f3c1cd027937962cb871c8b5f21ec3dd88731102184433981150b5e1c2a6f1c285077500d601a844e9bc31f144e389ed10f2304a6efc56b19ed37764d68721135137561bc8dd49bb723cc4628d9f11d10966006801704b1375e310827f0c161b5c56d860507760edc029833f03a602b46ec8dd7025201b4163853714ca2ebc0b44dd98586032c1624dd78c4209fc36b8adb076e181419f860b00a60eec0e980ad0dd2142e02983bb0a16117c51682c5058e003400b836304b5375607e8397138e21e45b04dd38aca28aa5afc6eb16bd23c64e189e907221b34380481b91e2206a603c3790de2301c1c84dd18d9632cc2a64dcf801600cc01c80d5152d37365a186fa9b9710542174dc98d9e17aa2aac5550b0216da669c5d319a5371e1b6835b174a02b41dec12d077937165a88a7e9b871a145384a8391da2a0c56c841715ad370634884170e3536e609681669b5b05a40e381649b530c742dd85b7017e07043a34d95863e0c6c2fc4d5b84661cca69dc23d0be52fe60ff8bf89a4f1a0c6064d0586de0b0a676c6830c092fe60f880ac95c706a40d284af01252b5e5e588ed15ad2b2605c80bb0d5125a60fe843692c71054218842f16c61fb2482c54717f233b438c48ed8d0e1c640eb871a9153051c4b5450d8d921c02202c37315b21abc57141478a1a25242028147078236520a3cd950a1a25246d486df1a7601544548905080a0ddc476836f06c225a448f87210cae2b24566887310fe277c3e383930722051c11383ad04be0b12476c50d12920ddc6d486df1a7601542028963123e341421b843507da0fcc47680f107261ef44ef886b04be36e24b1cd3b00aa22a44828ac9058e097c4b14ac98a1a25241bb8da90dd622a448286271b5a25a43908ac913f9258e286894906ee36a436f8d3b00aa22a448284050dd20b241138b410f7a277c1d6811f12c6149c6ad4d058a1a25241bb8da90dbe1bac69d8055080a370447680f107261ef44ef8db904be0eb408f89631a0a1f7c37487231a4d36e64548db9120937066d482031ab725943918d5a9b5325b46ca850d12920ddc2028c1f0f7a277c4068d050dd22e646d44dbd8dda193437e4d3b91522414202850d1292)) (q (ReplayFast.packedGroup 6 0x229c35c827f15b60edc029860b05ee0db45d246b98b521c141a9c6b901f20d4a35cce1512850d4e6d089a10d3a267a17bc7230c56287417b82270d710bde22f862b0dae1ba4295851b0b520e2c1a982f7166e23a4510c37901f2157455b4a1d8f6a2eaa459c0711749229e315836f0f6a2e3445383b716f62e92453c36f08be18ac5c687b504f637fc26f8e1682f3071c21a414b8e0a0e2c36b862b0f6e052c37485310a5624fc459898d133a377407c84e30dba0dbc22f89a70ba205e40a38379141636343de856b072e23d41208cfd14b505e631586e90a5610240bc83b70d7337b470c414b8f6e0e2c36b862b02962d14315893f116626344d38dd70d72051c37488a713520dbc22f48a78a56267427186dd0a360de407c864f159a218c43988791416201460547b787161b5c3158b451089052e1c586d70002373c0a5893e8d7310241f183b9076e09ec656836d015a073412e414b8db6174434e80f9131a22cc31589a90dd20dbc28d852b133a138c0a58791141621e44008cf70ad623d452d8a7f19f9052e4ce84e311660de40a3814b0f6e23d234ec6db0ce6193c30888a70d460fcc42a83b713c2097c6fb438b8c563754000838b11c61ae434e86eb11be38942d4862b1442237413f8adb0c0a115c33688d91be61b742c284e31439288630886730c9e15743518a290df51a7635c88df0716238c71280010c56233436f855d0dd6193c37d887310f6220434e87bb0a561d6c46e861114491d6e22b8c0d1442143a35cc6d711960e2c4718e250c561bac2ae836f0dd2146c29588d90b0a138c35c469d91b20e2c4718e250b5237cc37583a4871738bc46f86d71196389431586e90a3614ac46c84e30aba193c694869d071e384446e87030c561ba429588d909c6146c36b88cb10e621e443d88050f7613d427980fd071623141b6875a93f309fc285475b91ae224c3ad88cd04fe38823adc62b0c9e1ba429588d909c6235c44980010dca2b9c54b83e30e36051c33686f10d46176c505438f8aba0e3c3818abb16911a76315864f0eb623746be8227058637b434e475b8c561ba429588d909c6146c36b88cb11a2235c4498891000215ec22f88cd06ee38140578ded0e06089c43f8879156e1ec440280fd01fe03bc27988c5088e27e46b288c907c60bf417c814700fe0b3c3ad445f8c561ba413f8aed08be0b1a717c8d71126376a716cb93145e0ee26edc62b0dd214ac6ed4e2591ae224c31586e90a561c8c471872711be376e713836f1c0a2b5c03884df1bda116423586bf0082344a6eacb4511b5229e375864f114d35d636e8d749b9f18ac5a24d758b0a0522626c3f918991ee63278d24829b03cc2b5880909e9052e079856b17e105262718149029a052c3dc8b48829314842ae85b71046209440689cf158a052467b4d138952113a5dac4e30dc216145da867304be287267fc64f1aea3842656c3e317f210b25e1c6d3156d2ed633986dd1bee210441e8117110e0ee41f98ad497570b1c0388bb495e71e546fb4ab79bc20e5a3eac5230b0a367c3dccd5f15891a6e22b846c878f251c1e0895a826b0cdc17540018c560d043da869b026a089c374851b0a6214ac00083c70f6e051c3ea8d650dae0d04217851b0f6a38347098845152e1ee23eac18907d60fb470987d5108b24fc1e089528fab138c378855d0faa0f0449a889f127233ec32d870110e621e44028d128fab24c448e80f90cb62ce23dcc55d0f7224c44ad80f90e4637845bb47b98782251c1fc8af28f6f0f8c6b2842f07e6103c534899b1312263439188448f6b013402882c6878f18ac374852b026a0d041e3862b0dd21b5c000852b0a62146c34d8135044e0d041a9c6f103120d4c450893d127624fc7148a5b128e33ec391865b19fd0d4e07c837916ee1ef43e289ed06a615746cf8de1131222bc3918e2913490d4e64e86f1116626344c588b1133a38a42718cf714a226b4650855708961b7450585d30ba2220c4d380d704fe28b2000c62b0dd214ac298851b0d3604d4113834105222adc36b8dd70002267449f88f509c603e42b584f502f2202c0a387c716ed0006374852b044e0d040008353078f05e40a343538dd21b5c295851b05ef1b3c36586c50aba138c4cf893d11e603e46ea8b770e461ef43e289c7134a27844f68879195a2f0c27d4001844e00020bcc6d708120edc1dc8435085e087c0e3813d07c2003412d40018dae1ba428d80011bb623a447b88f31002202c07c86e1101a1f1c5bb8e23028e23f4204858517560ee2000c55d0dae0e84374851b01e6078c62888011016201440687c70f0e21e44138dcf031a063c00086cd0d820e5c49e8e23128d0006059855d16721bfc17b849d0e4e0d4c3db87b50f721f543ac877b0ffa0f1c04084d116ee00042da81bb0a8205e270fc409085d373e37587230dfd2ade6e788eb0dae18ac374853112a61a6c295895109c63144402887910161f1c079855d129e229428d8135044e0d0449883970d9a2adc59c87230e4e190c4ad89570d6e389c3438e249b9f18ac374852b0a62146c34d834107821b5c49e893f11d2138c08f86e501e6078c62888011016277c406874d10b605442be858500aa251c163825f0e3a0fcc20783b106fe051a34dcdcf13d2273c34d88e3068218ac37486d70a3614c429588cb11b623642ae84e31692) (ReplayFast.packedGroup 6 0x111435f847106822c626e8c3e707ad318e30985d10dc609a459e8c630bf530de12f8c369b530b9433086830c81368e2af80fd09c614745b2454d82fe15326b5c06d02c1080604f8200946b147451a4d47887a351a420c725108116be36d85ae9427185c5094ac7898a2b1a0a2c723028925c61e089709a6f10ec69b4b678e422d9a6b3c3c11ad5326e1df8d6681bb03ac06e4135802604d25dac05100a6181a335c55d0e461bac37f88731102346c28e880d09c61b742c284ff10f22014279887d10522a941958ac5037a12f402385b70b6602f43a387e908aa123c3a587f90ce61342333c66708fe19aa441c4391105100e64d8402896712dc2594a358e4a2ed2353c6a71469351e3678d46955b0f0c55648418dc221022d7c7250b5d16e62dc8da8828b14740a24da18d8a37421d2c51d07492416244890496670fb45994d9f897a368a60ec4b7183915fe25d857e93b301244ec4d738dca35ca6aac6df1aa92f9625d8be498332f6c60c4d258e423492623c6dd188d30be25d8c2e96430f045904d37897634da3dcc7210f7104ce00981329b1714746d04ad38c2a2b4a6c1c3ed1b15260644b898094c71ed45314cff8e4233fa598c0151661285e1e08a16884f109c5b14d758a46367a59ec3bf167917661c285d881bb0e0c06e4d538dbe37e23c5c6f50f1528161f68a0490bb027442e4d279aea245a67dc61b1a4d33266648cfa962f266458b4c3180a6360a221c05308851166029845897e70f9c0d681a9011a05f440c45ab933600442d5466f89ca139c39d866e971b088c145466f8fd61fdc229866e96430ddc07c8c3107592c3e5978aa78fa61e4a182c3051359296616f83d49497151c2d3496b8f420aa2459ca0b1059229e17283da827f074c09f4869823e14846a9476990661c0234fc9ef0e0516ae4cd801b00322062259c69f1bd10c16182895b028600043158d6b143a2692182c523028600042ae895d0e4e229c4db42018d2613742e685c70402272a0c2c087001a0104019830505fe0c1c1eb80d5096606540c34135830a005c006848910d204d41ed42979bda0a5c6ba89170b563802389c36d1bd51c4620483b68b571c942d58769136219cc3088711105a37fc49688b313461c4c1dd81430e4a1da44d886730c221b6c388882d1bfe24b445980e11046268c2908a4b0ba209744b586f706f2346c44284e30f1d292e1f68d9311f51c4e29087250db619cc308825f0e26210441e8117110e1c2c37b8a9312d522ce4d886db11661c4c41e888717191c464f088810e262c3c3884769933222fc13f8623076e2e94038836d058d16ae4cb88bd0b0a16244d1864f0b5622cc4968769149626c23b4c7250ce618446ff8a59105a20c426689e110b22ca41a187688b571c9412f827f13621b6c33986111bee20ec4f089e910aa1a842d5870291670d844cc88bf164222cc423806b17e522ce3f988b3154d380614b8944949709fc3118a4a9a6f16142c08d368687194c1a186a29aeb0f144a24a598ca637fc52c8114945b1ed45164c53974a2fec056441b84f6106c1db42979bda1c947008e05052e146c2958d7512790a5e7008ded1c0a24046298ceb0e4a1a742ae829716cd314e6f68e011c0a240439285a90d321c14375855d1c2a314c4a08b67052e1a72702c5a90d321c141e28e051226187c305890f0a56314a702c6730db638144f088811bee097c39286eb161e3102702c3c50e4a1a644398877159938060a180009bff09043298d7c9bf70db403182c89bdb050c6ea80011bcf25141e089589bb710bc218835b17f1375668e89310786240268ec3c1078a240a54dca9b1891341e13c8604981737ec4424b31802e2cc25e1c9e90e012eae1dd81d3076d2e3637587230e15278e4f185f6970b107c38d4b49886e10bc20b8bf8968b138c2b580f316712c9e3298241164e35f2514c70110f220144188d06926f09041cb487587c6051a41cce2d0159202641c86a08f6b013c02883ba884b078c2b285bb10ea1c0a1c5c0e1126d052e13d8425076d05263278d1d1c21026e12782c88003026c000862b02920e2c5a286e9082a14ac0a5438b9b9e26b20a4c62b0dd2026c0a4838b0002146c29587b5134a367c2ae880510f2229c4db864f0f6f1c9c38147b58a5616a404d8415029718ac38e8e07076a0edc1dc871b1a9209fc0ea80ad08b204f42d18071001a11f4244844f0d26137c235414980021b5c31588a11276251c5a2893f1bb61b5c3158149143a24f20a4c6d712861c9c1c5809b0002251c29184150e3a0edc2be827f02921b844a0409b80020e2c36b862b1c1a0f1c3db86e90a3614ac70984e30f6a026c038836d1bb60b1c700825f101224c40a587270aba193c372811f0afa1c741f9840f028e28961bf86f107622b7437d47b587161b5c00083c70c561ba42958e1309c6146c3db8e0d144a1ed46ed8a971c021c742be8809029528962718e0d06de380440488a102962a5c5c2480981f2339c393855d0c9e20220a5c9310e4e1b940a440018dd60e2c36b800102962884709860b8a42182a510c62b143b14ac37446b997862fc21a9c52314410bde263805508d500060a585a90e0a0e2c36b80010c561ba428d852b0e46229c17b814708120edc13f835281c303846f3460b8e4635d217bc62b0dd214ac28d814b0e0a0e2c36b80010e46)))) (q (q (q (ReplayFast.packedGroup 6 0x191e30d84db08cd13164d88627135d130e2c28d6c89831bdc1e541e5899a079225fc73b0fd512060fe897481432664050899b0902373c4c644818dd6265440d86730e4e12044c48d1b111220a43fa8885139e028425f84e30a3a15740a284f311ae11145b64483823e25c2050c90d01422662055c655015511e632b86fc845709a460b40ab84561fc2050c0a1127502a655d86fa8143266c05083c5077e235c4a78bdb08f2263424189888143266c05488d717b611e44c689890906266c05488d708f2262436e899501420fcc4a783f911522a2c307861f132234b42e8867304d2248c2fc83e1108610bc3d083411b4902a64cd84c3015202ac298898c8157253c36f852b1312047c3ea40a9815212044c440a98986050c05083f3052213f426080ab0152131437383b9076e180c64544c381420fcc4cd89950982130c323850f13120ee436e81170e421f5472b898c8c8f266c4a783770982130c28789890c8e206e4c8861f1cd5191e08f89950ba2355225ac2230511028605084818982130c295850e88f31304261852f0a1d02864cd89890142263423c88d70902253c241c9951516187c51a89908903266c4ca8a8b0c3e26445e98a1f15a911e64c480a1131a14844cd85850dba39b44ca896f115612d423c894f0902222c44288890f8e27a43fa848312c21bdc1bc89eb0722191c6d580e90455120e4c48a93022e2b12240ce43131111e62c283771a0102864c48e6d0902120c25f84c308f22f6c46b80a11cae253c59787cb138614c42e68203103603c459e4e5797b6028446b89891336147c2718e5712c2120424184bf098611e459b8e6919d1395e240848308f2102437587df10360f8c101843081430a4405580a9014212fc23c837906ee22a44a7871108120ee409e800d002e01d4145844f1cad39b64cd872113292f6e29a8bda932b26544cc84c5097e39b431286b49cef08d41cc4e7580ba1d4c3a34e73849a0e7a4c2c37f13092f262c28aa5179216da738c409086139b6736899897b708245ed4e6d890611e43348e6d132939be11e83bf055939b625f84c506d2189435e4e078aba1bea5e9c3bf17a5266e703899a9cd713042628602973b0efc5ce4e698a9e206c10185ca9ccf0e0c08c83ac92771b5c49d4e658fb21f2a731c23d157e318262ac6531bfe184462a4e6187c635945348dda9cbf06f40a94d519aa235f272ec3590cc60c5251ec957147a250a72dc55d16cd38e611e8940875f185c11f844b1c710e9e1d786c7074d39663e189c713a621e45784e578a62187c2384e55889e3912729c285076d39461df89589c9f393c00a82e107ce0f4c21b4e4f87ce00545fc840b13fd2cee07c855d0a461bec43f88790f8e201459d4a15942a054a5fec6d10d860ea2594c9e111022ca463f845117f9330666080ef0e5d393607c88e0947b2bbc51e8bd29c97245411e89429c93193c4da4e478ba222ca722c47108d2187c22c4e438dd62a92720c377165d38ee71d8e3f8c26185c4d74e3b922a18444894e398c9e17ca4c2c3f9130928c623f8a30962b03dc58a4e3181d63092717c40b07b135463398c54833338b44ac8931129e06640ff88a51aa229a44a48a9712b61bdc5fc833f0406254c0fe88cd03e22b6471c86430e461bf443f87c7195600046ea4e218aba33a270bc6bd09461ada70ac6190c0935460cc88a5129e07c456c842e8333385c0cc4c578482301a0ccc19906e610da5e6c55d1c4925762ae84fa833322944a78199129229a45e683d68333066421b44a586f224da0ccc94f114a25744ad86f718ae24740cc834106de2b644818431039e075c0d58077006e024c25285cb12a61c8c640c65b047229ea62bc1990352315c0e7843098af22944a78e2e979b29a40bd8c8092bb2d240cf81f115b121467168930833325640cc86d712611c2e387832b0e151d3e04c8850833f10dc2188373152d0666718854f114a253c4ac8e331c2a189471d88cd01f234740cf89530a46066448e895d0e46256c5e68e20833338540cf89531c6225642a781990c4a38ec4668e3312060da46908c57129233a43a7872312b5315e452894f14d202240d289c10a9212b462b474f87e638c44ac8e330332189471d88cd1a3a03e4452894f179a2a5c4a48d5101120de44f581a50f7a05ac3a74e3b914a253c71b843708621ba44a98ad9083214bc4ad866b12a1385671889590c4a11fc244857312b238cc481854f1c6e233407c8d1d0a62136c5a5823d06d22bac70a891c9c6f14d43744e31914a253c5fc81f115b2080c4a98e3103fa23340ed854f0a4603e44ac8e3b0c8638f441285bb098e189471b86bc9c7b273c4f48dcc9c772564452894f17f207c456c8e371c73189435b4e37867e10ba718c7231c4e256a710ce25129138563e287c313da274c67b8e2112a1067e2b7857118ad066671689311c2a24740cf819901ca38c271ac9cf167538ce1b784369c63153c452894f1c4a25241eb840d1c5f2b6421b4e2d8dae2562712c65b04823862710c65b18c233ec4aa4e198de22ddc4f787009c2f0da421b4e1586d2067c21b4e0d85be0c3a702c17f07ad380631e83d4810b07fc04281ac975b013421b84310662032c5d64df9809a16642e680cd152d08ee2cc8bbc845708ec11587329bd3166429485c89633184c2e8823d0e8a274c63085ef0c86) (ReplayFast.packedGroup 6 0x2d2646c86e111b92b1e0378ac695db01bc0564ac783f605a2532cd230df91cb65b586db0dbe2552253c8e30dba2362100cc530db61b744cf408b91c61b6c46e401b8712129c045801b1bce26e420a820111562aa4045801b0712379c69384a7137210543f982011156206c00f897f132e050c36286c1135603e4291855d19ce2ce44058e490cb2192432d878706de3044496842f03b6109c1f683e111f608344548a53031a02bc04081710e5929562cf871c9037300c4234201894e022c00d89b90712379c20a8b251a4d006e52a808b094e26e400d88ab1362166437189f512b1006e52a84a7011626e4100881b0a4a006a221c60d0886181252ac08b01f226ac2918c8c9157268c37089b09037268c372895904fe32d2357c17f00210806045891710360804455854f01160e2436086c7157a22fc357841512e2256437189b10722271c43c87010c8639243438be09157206c10088ab082a105c04588bf12b224ec3728cbd134522ae40d82010d5f022c3578aa913451abe04580f90dca256437089b111561aba00dc4571735004600c80110036213a4fcc4d10b65243600c801b0022208246bc68d14e1222636188889037022c4d580f91035230e3078617136a26c452a805314c91abe4da86858d0e29c222dce590721080604584a71371022e0a182010002050c253845b04020f1466686c50d82347448c87b518e6105453880f90dd22aa438e83b71222167c6a4828b171a148c2ae8abb043e2ce432188770cb61a1435788ff191e022c1894201840218ac6e786e90a56230a182cba51225080622d82010a3632b45ff4201860a116c46b890d0af62aa42cc89710e3213745638200921b116c5d68b4701f222ac5ed48d791ae244407c88ab19e226a246bc6c50d8e03e42918d4a9187116c0a18bab1be632b2182c4a71186373c18248c3894e116c07c8c53123222ac2958cf1136d20e62ae872711ad15ee02780530a29116e22d845f8a56320a22dc14308be000422f83c5094e1b143608919121e116c28f80f910ee321459c855d1221117e25381430712243431086e90a36117c2bd883901f22e1c2ae8b4888bf230c5b48dd704fe117c52d842b076d20e631086e90f6a20e44fc8aec921b1b0466f845b121a24544878c8501f224443938d8a921b337c22d8c85028637cc4868cad1351116e30c868714aa23b4374871908b614c42d18bcb0d6a11f42448669176a0d6266fc4a70d8e269448c823d01f222ac1ca89b70f8a2d1c4f68d75135933360008bac995b03e4646c55d170d322e54c8a6298e318ac48c496394e21ed44b14c5393661b844d24c35934e1b8c4a94b498a5614c45a44c17843e0a225ffc52b0a622eaa5fcc6870c092e96371890296af2d5c5d24bdb935e1b844d04bad92261b844874bab934e1b844ce4b578dc62d5a5d2c9550dca267a5cbc9570dca26825c9c9570dc626ba5b6c9250dc224a25abc6e112a12d264ce86e512a5143e120823d11fd04ee09d850e814302847304b338142393a598c0a11cb92b9e0508bac95bf02846fc4adb81422e5a56cc0a11691067e050819e95af02846564ad58142371a566c0a11bb504ce0508132957702846294839814220e252dc0a114b52aae0508e28953302845994a9781422b9a548c0a115ad10160508404950702846c14a6981422fe2532c0a11505298e0508c70945b028454c49f781422b7a1aec0a106b9266e0508ccc9333028464640118142004200cc0a100311ece05087b287a702841e9401b8142006a4bcc0a112f126560508ba493230284532498d81422e4a4c4c0a1155525c60508a9692df0284548435981420d624b0c0a114c5253e0508ad8927702844fb4923814229a2433c0a110cd02b605080ac8d37275c1c8444d80d6113434d4889847a2222486c0f911551956047830f17ee142e01e81ac894f0e2436c86df094e195436e895101f2149c4a9851b0a15129e32a851b0dba1b6c253899f0a4e269c07c850b8d8a1b0448644a78caa14c4050865502860e24253862104fe2b6c30287b5076e2eac2858bfe894f195428d84a70d8a1b04488872301f22d5a32ac4a70dbe1b6c32a89551246240a486c72316ad195625386db0caa244c6e786db094e1954489890d098a1ba2486c6db0caa269c07c86c50d821c942ae864f11af02a467346559246129c32a8d8f122919561c481430dba129c46b8655121a248e31086e8921b1a6425386c50d82244407c87250aba339c43b80a891af02844878aed0c4209fc5988053145a30cc1db8bab001a0cfc0568dd900e2096c1b182c68f831f041c844a781f2129c1e288ab8d861b1c11e8617072a1f0c4e988898c9e17b240dc6c7186a03e43628888894f129c36e86db1036267c4d7888b8a5633c240dc6dd094e0f1414883890d8a1b1c40d89a101f2392c1ca87c50caa27b467389a89037129c36e861910361ba2444c7c513da339a40dc3c50d8a1b1c2958b47133a03e411e8ce70fab283c1ca46478d86191a373c6170bd9191e329861718b9129e07c86dd13461b6c4d883c50522050c36286c7183e1f144f68ce713561b9c39089b508ae149430d8cfb09b62b843238b1708de11342538a9f019201d2373c6c501f21b1c1e28c1f0f8a27b467389ab138e21e436e89a30d821f7c5668bd911f6153c1018cdf1c91195630f85270dd1)) (q (ReplayFast.packedGroup 6 0x13a268dc6131a351466362851893370ed44cd4cd3887e334a5f9cb3317e52ede3098bb696bf1c8c5af4b4d8a5a2d32241c6e5090508ae36d822a9643006c5904b91840e2e42360c04b0d812a361f28a8c80330f9c00c4da58e46390a6b5c2051ad521b600d886c90d7006c43544b587d239ca19ac3350969368603682c089f31b3c27c4d9d81de363e1be83928273013c09c80ac9b070d540564d718ace196437d4c1f86ee307a6b6c5e109f109ce10a82729aab10e421f85ea9aa327bc1cc4ba780d22e9a6a5c62906ba350c13d82c29a8718a41ae8deb015934f63f9881a9a5f372427c4d23825e059a5c8c533172117de129824b108d15a62b4844709e510ee21d843f0bed34762ab86fe8f7319cc30887b897d312245f44d1b8472194c6a84d0988be245a62ec5d10c26317266fccdf076a0e7c084810b07720edc1eb83d5025a088c242818699f724b4129824b108e337e09483b8986f277c4408c37130933361bf88a89843308447d4cc7925a331c47d4a1b94362b02663cb331841309661286fa997b0b2c17c4cb397121dbc0aa4cad887e10e42f84b93893e113c03a80cd08cd1efe07c85230aba1bd441281e717261efa4fcc73d185e1ffc4fc4c91864e17e23aac5230b76056405d849109a2017c3aa87fe991f139c5054c8d888e13ea586cda109e91bd64e18e3489371bd42c0870e887b10f421c8b0d11a1125624a849b0be5320e0848e0a98ef27f432d869e98e72e243f38454989f17445054c3f93fa27bc53f4c37986e1c32612c879106220146b884f2951f03fc2258a8f184930d607f844b184a283c27d4c2581fe350a60ec3551c19305632786170df620cc69d4bcb87aa2f2c1ed44cb983a19f43f7885309961cf2607c0ef18492f2e0e781869777042c648401982fa229c00c4bb784d230525d6c26913092eae18d831f174b34bc1d44a8d84962a325cdc49f008211b25abc23f16ad2e4e05d85ba971b03f44e844bf897e11525b4c6090c06087c6844b57889617ba5a8cc950ea201725a4c2410731059609481649637189c1ae82c6960f01340b2469b8d9a1b2434d4aed82622b7c6f1868495c317443098d0c95bf04c40b28163019225822a8c5810aa12b564db8dff125d07be0f78ba48a331b2c659851894f319e461744d98ad6136252fc0fd1b461b346c54a558776313c1dc48d79386273c52f48ad87aa0edc19a8b8c8a0b011c02585049113013457646c78abe03f45dd46c1897230fa346c04700962e2445646858206042c42346338cd6243a2ffc17d0349136607e86eb0fbe1b4c5f844a7941e0e6222fc24904a2211a202ccc70c6508ee019804108d5022e63b89b880c329e438e401b8036022c47084a70036022c47088bf00c226e411d8dc1040108ee045801b11c21a1427e8a430d0a022c03089b9117e08ec4da8687033e10144b8842b089b137c5e54405911210d211dc08b0d0a01844dc801b11c222fc1c4864f089a103c4b888a9080a26ac2cc823b181e2b7c2e6854f02d21c6426c80e50d1a2c5c70c8ae10ade2af430085ff0226367448b4405811601844dc844d117e25c420b864f0036238434284050d821b1c393845f0dfa245c43f8bab0f8e03941cb8623044e1c4a226c685011601844dc8bdd14aa2c5c22689ab0b32303c25085cc889b022c03089b917ba1a1452a8b1700362384202872708be245c22b862300e6113424f4889929e168438f4685811601844dc801b11c222fc36089a30dca256420a88d7086a1cb448b8685136a392430b8889106221e438086fd0a9e1c9c4d58de5160e2c5a554c3e311512a160968a848e5b09fc56a46dd8cae1712030c08b0036238445f86c50d821b1c36f86dd12b2268c0988c530e5a22a4554851b0a5226ac391855d14fa2fc443980e50fae05841dc83f3132a0f2c030816b07760a1407188469553022c00d88e10dbe256436e89a302621cb445f83b902ce01bc4ca4a798b4202b2396c8bf040a26541dc44a7915626c436d86e3137210144ac446184fe2b54163445f81161b043638e511a2d11765a886fc880b105458843059ca6211a017c02f02c1080610281f50159022e00d845f0116080418285351c6e082415c8b570b3234f422e85cc857314d41048e37082a2da460887b5077229c41db82b9080a0ccc0968693051602b426e847f001e01bc72a4305840214dc100801b08be022c3748461186a157430786c11542189418284a71725118620a87b5077229c41db871d026204b419e85a3015a12241028693176e10d2100c01b08be022c5d68b49082a2aa400d845f16922eb404588db18e6006c22f88dd0d821ba4315862517d6237c39381488117022c100872d0a5e04c437487b507722c6c2308994894f1c9c53c445f8c3e2a2c22f801b094e2e6c20a86c30d821b1c1dc871d009e03840ea83b70d0a370462c80ad04fe237c4638beb0c9e185c2f6883710621f1c43c83970dfa1c0407e87270a9e231446d8203182203140d344a788be006c2538537190529e63278a791111314e0988a9297ff01bc0b44be1925a198c3308b1697b7167c38c4bb5825605925d6c8cd0dc623725d5c16302d204bc03680ac974b07ec0564b9b919a1b9446c454d90ca15323bec1070202211a1b5c36b03f61df25c3c2850c112dae3da898d12dd1f963f2875696d3149c2cc81310a25) (ReplayFast.packedGroup 6 0x131454c84350906161c433899f0cd626ca241c9b106de2fa40af8699098a2a6421a83f30dd22374295848295331ba44aa81db154223740008be9128214ac6fc899e86bb027c04e80c91b662c6a030c97100c1057e1b788b706ba26cc55585a902be0d744d9836f1822372c20a8427116e352c1068b0913620c2c7348e0b0b461c721aec36f0e0a0d7421a815f0e0a37f41ae85a915322d8c1064a998e46057c5f48941116e028454c896712520de47448c3e9bfb0dbc184c4df013e18a4184435d8c520dbc45b89950822137c184c6bd1bfa2c220afc36f17d222dc0af89950822104c100806d0c521c4c484835d061210da0afc699136213140af4309861200e412d4b6b95d22daa6f4c089011a248c6a088209a3729a471782df03260c5250dc3790799262649483e7116e0234044808f143626247024b918dde154c37d4a678cae299a11bc349046d28de1ff8d1a8fdf00cc06a467d8dee28da265c67d10a616042c484cb0fde15842dd81e70e7924160b780dc8d83115436087e704ca257a2dfc599116e08245c88de90b9a25c448284a10b7e2432744c001136107860f0818e9d0f1bc43758967081e26ca742c35f085d395e2ea8261059e1d9a595c55f16552fee21b843108262b6a408c80510212fa636b89b0830f2fec56d87f3180609741ea8be9030e0bac23e8e570631295600b812914a936f6335899e98d714dc2958c6b11b928461e58a110df92bc60bf8a1a89ff0f9c71781aa897f27a4417823915e1046e28084ff023612fa57ec82f13d22bf26c7c1e700b616ec05f82ae81d303a46c74d1d80e6188c162465f9b7a197c68e87f08fd3174c2e887e88957046c639403b807612ac2274e8380360de437b8a0a8f5b08d41a483970f5a0bf273ec12b0a2934ce2b287271cf91da63b48ae0959710dc217820512450ed637b83cb158605b40b78aca82bf0ed437483b902be04b44a78434983318945454c0b840a10da5e1c723181636923b4c65b0ed108466d2888513d22d7a06cc3fb004e0fe455c898515861c3406c8211183524ee49d8c188b7f1c7434785bf18311a6e0ad80df1a6519d61bb8e628cbb2f0c3e545fd8c9e398a24cc25f10d5117632e82fd093217ca22dc45b0d361b4422e42678cea099c2fe4cd18dee33423c9c5d104d21e4a6b7c56b0df621f407989ed09f516d60f185b49a631bc45054ce78e4630fa511c2270482291c16442178e46085a4f1c4d51add1e4e3c987d3075921a600d85d10c26278c6304811904e288a261cd3110d1085e2ae86df0dd6161427184c3023e204442d840107fe079c40a880f0ec21f4c4e78ce701ee085a740c83315c139fe6a68700868b0d341a28a329cfb195c3814e7b8dda192437d4c13939e27a46094e7987aa0ce438d4a5989be1af2387c40b14b106ee1fe83cb03761c3a739c37913f938064918e009cdb0b941e983149c5f0f9c53482df1c5d36ee2918dba894f129c67b486981e621a21fdc3fb07920c943864e6b8da21b9a734c47d091219a2093c00d002e049c12d810302c1048e28084ff02461b02714c3491c5133661bb87de95e3196c5784b07809e2c1a1f7c3ef19b139863788148837f06fc4364e5f84aa00f401c83ed03491d3e25e874f0cfd376637888a89b0737646c182c29cbb29f44f789ea942b28544e84d5b848a356a086c10d020a206272bcd430cc9282650480ac9cab2ad42f64e4f8df61b243734e2b8cda2eda3f4ccd30fe2046c3f484551711377e26386a09aaf1a2c38d86b70842190c71544838906267a698c771139e328e0798dde9613137c584498d815a2634348871a893b063c24e8700991b12c458b455b8ab632324a4c37706f22522543c57d1a0127ee54385f90c6a1d8a40ec07108d519863788d568907250424189548c6f18544fd421b8dca086a21fcaf71a6230f210dc6f10a3e138c27e811f06fe0eac6808b0f0f961f4425d843f0fb2273c3fa83c907961a3410d4591962e1984496421b8a8206ec31b821b0b2220746cb8ca29c870de45b2463f86ee2e6219cc63f06721a4a71ac4e509e938a630b8239055108a611482630bb1382e3138c6d0dd11dbe28f84fd0d1a1dbc6344d2b8366397a10bcd971a56085c3c74df981f2307c28f8a15823e28526f5c7bd101a216a4b5c61315c208e44b588369477152c51d465f8ace197a69fc63f1a7d197e32f8702842f1b0c10b83ac9bc715f442d4d1d8dde34726edc385059e2b0a13ac275044935ce194870c9aaf0de46ab89ea86f72ccc410422f8e660dec117839084df18a413743658026002c424426f80e60d92136c3a9075609bc1368b3e9447148451144c3823e14842c284c2943724a459980191041130e2618b2f143635ca6e4c03f073d193632f864d0fed371e2ab84e517e137161208daa87a30f440d24c378dbe30da6d5c65b1b890d76314835d15291106020844099f7326c4a68bd2954f17445538af68bf7012c02485fa99bf24b41f28cfb19bd34be4a68b3c836306c40da86cd0755346e44089df0cee09945d24ac19102277c0dd81b715820eaa328c4470ca234ba337c4e30cdd061623e8184998303fc6604cc38692346a5dbc6e3176d1b1e28e86c6969b188c5a649f9998627e2337c6c50cdd319600d8c64830b02740c24d8d80363632587c6e5161d132e25e84ca8d3b1c8434e44e98aa6))) (q (q (ReplayFast.packedGroup 6 0x11e61e883e1125202ac4d3813304120dec2e785cd0a8e153c45b842b15b6253c62289af0cae1b2c27e871b0b4d0f460998be912820dec05589a7041222dc21b84310662106c49483d115b602b44a789130196034c4d7823502d2173c2e6865701ca153c70c86cb12ce13f42a3840f0b4d0f46104843107a238da20dc209086210dc71b87b307a3075c0e985cd08ca29ca1bdc1330156269c29a89b084bb2a8409941ef8cb61d045a98a00826704cc4d841658de211e2099c0ab134e04cc6e78912826702ac4d38133168e26ba099c1ef05221a640b289b30e4204ca0b2c0ab134e14c40b288b71276097420b856b1bca1a3c47b890d04062a7a0b2c1650a9e09764d7829103de23745f489411c7638e4327874115d505960558b47134d02ae0b280ab03df355c4d840ab82ca2fa44a080ab12aa0efc4d88aa1122502ae05589b082bf01cc0988b8f14c20802055c5370156244c31586e88157057c1488e3b17d225042d48d9d0156153c0af89af1c7215d4327828101ca2d4c72c839682cb057c4d781650e4e04ca0e6c6f701b105966fa88dd136214dc5f4894102be26bc055854f0e4e05944b38a7d136221fc3e3837913fa24a426282271cba03946fa88dd0b5222dc0398df102d20d540f7857482cb37d446e80ab0a9e057c4d78be9128222dc0b289290cae1edc43f87c7039a01cc4d8853713fa09041bb839912aa039420d81ef02d1073605585a90ae905960af89af17d225046fa88dd0156153c1bd81cd044e093c12388210c9e1edc43f89b10f8e14dc039839107320ddc072816512a907361b083e1015616a445b8319039a0c44257857705be1524100825d12ea122c6d0892286f70f846fa88dd0156057c2d484ad098207345188664839b0d841f081fd09020dec0e683d0898302ac256815f0b520c1c12782470cca21c4410801914610e3e266834d869a1aa21c6c87d106a393a1bec9ed168502ae4d880ab1bf9073659988b71bd104ce4d7864f15e102ae4d88be912821a7c6e3815f135e1c9c2ae81cd12aa04cc4898537050223dc07e80ab06fa0e3a140c8b703fa2b1c0b48163132a01a4094812d10420a040564133839a25546e388b70266267c33589b3082a2ba44b741cd936215740af89af0e4e1a7c5f4894106ee0e341df8913039a23dc07e8ab7044e13043768928898315745f4894102be26bc393869f06ee073447b80fd1bc224da0e6cbe91282371c4d8838d077e244c2ae815f135e1c9c34f81cd07c6259c6d98879100a130422c899f09c613cc2228b4e839b07f45f489411b8e0e341df8913116e06a40e681cf15b625a20e6c1fd1b8e26c445b842d039a2a5c0b189b30a5e36f21c6cbe912820ddc2ae815f135e1c9c34f89b11b8e382c74288f701fe07f432f898917b219ac439899f0fae1f2c3e081fd0a5e058c08b8ab912ce0f8c0d4838d0359262645b89b3131224a432b870310fe1f1c5f489fd128126260fe83ed16e225c4218465f8aba057c4d787271b8e270c4f4865f17b236cc3db81ad1366259c32b89889d0b37844e84e0b81fa37845c64db38aba29f234fc51d133e2fa429188dd0d3e26c428d8d9d1b8e250456f8955077e244c26088f701fa36ca140c281076d36760af8727135d2bc65f48af112811a7e28d8dc702be26bc5f489410e4e1574327851d133e2b7c4aa8d9d11ee1a7c5c64d9d935e193c5f4894109822bc64898e3b1c72116a260c1fd00e614b40b4438d82d62fa44a082411c720e344948913011a023c2408af107e613044b34c1d849e307253ac7471c1628ca0e6c1a9085a073456d465f97d225044c78977116a0fb46ce8929045e197a099c8b7026235ac53a8a61040204cc0b080671041371e6e389b09c17356c3224e059ab61fc25c7c52d171d371e6e38dfd91ba355c6facbe902be26bc4a087271b7506460c88e2e9b9710dc21883671245371e5f480e502be26bc4a08aa112261c9c2ae8dc70a3a362c366838e9b8f15740af89af0e4e193c365c99f0a5e244c5f4870310fe1f1c374860f1c722d4c3654db380e618ac2ae815f135e2fa44a0864f0e0621fc3e38db312ce314c4aa8dc706ee24dc4944dc787c20d843878df49b67057c4d7864f17d225045e688631252089c376c3611be11b2e5f489411c720e5a055c55d02be26bc5f48941131e25dc45a80ab17e21b4c1c7ce39156d02ae6d1855d0d9a1b2c3768ab716ca02ac1c7437b8202041c1bd4da38dde371a6abc8dd17d225041e280011225282620483d4898b0de41c8446387da248c3878a0882bf057c48984c508c5283e5078b7688c7118c4b386f11b6623dc2b28be912820de40af8913047a22dc1c889c710f22d7c38089b30c86196c4d8892906d2368c4cf86250d7e355c26f80609b672fa44a0846312ce0de40af8913047a22dc378855d1b660e444e3887914fa1c04391865b136624a41b483ed15b136ce0af84c51225118e45b846318d70f8c54c81ff14d2248c7424a99886210dc1b9892286d707f41b589231a41118e23188f6898b2fa4262894090cf2d4c3a0858781fa0e5a231c15f12262fa44a08463098b0f14262446388c6131646e8483983226c2231cbe91282057c489823d0b5203c41cc89b10f8a18944f68c6b0dd10d761b786270dd238cc217835d039202b419d833f1636118c35e415f82be0dbc34c88b71362) (ReplayFast.packedGroup 6 0xc644e082df030a02b209dc8eb0332255a089c589036a16da051c62909be2072029c0f113a1014609d8514809f1a2c20b871e803f15ac07e8013072e1f144e389ed10f200565a1870080271b343698b38801722fc02880150016004c00f8849022622fa026c3df1151007e00580150026007c176882a803f00540058013003e1f8c026884f117e35742fa404d917e14c414080150016004c45f804d168e0072026c8bf009e0134539800b002a004c3f180a300a6097440c82b909822e4a2fac6d7107d097600a8013001622fc027804d14e621243f1801f00a6097436b882b107e047c11e849f164209a4260435d8bea0d72184c5f5061122b62fa8a54867317d419c48ab8bea39e2004cd1d001122965fc800891432634004489d986e002244ccd070011224e2fa88ac90e32da4004484195da0022396c72d0011208664280088f6b17d445547ad964a00223ccc5f516d9113622680088eb72f740044305860a0022376cb8700111b765a6800888c31184004444388860022365cc2300111ace72980088a2f145c00446b198660022354c5f51c7d1a7e2fa8e3a8d2f36a40044693955e0022348ce1500111a263ad80088d0f370400446839bae002232fc5f5186118b654880088c473034004462199da002230fc8ed0011187663380088c37342c004461993ee0022306ccdd0011182661d80088c0f30e4004460596fa0022301cb750011180656780088b7f2a04004428385060022143c287001109f613e80088af71804004427984f20022142c2850011115e22b80088af31a2400445778d2200222bac683001109fe13f80088a23187400444d58c420022269c6230011130630f8008895f186c004448b8bea122a146c5f505190a2e2fa828a890717d4349428f8bea0a3a240c60d001111e6303800888b31814004441b8c1200221e8c60300110dee343800886cb17d422c43138bea1a5a139c5f50c59096e4df8008814b186400440a38146096c25184a9117e014c026853108d1028e12d84a3095211fc23e88bf003e02940518053009a00540058013109e09cc234846b0a3614ac31586250c3e22bc2d1889911760024349811f04d2210438c881884e7224c12d84a3095222fc029804d0a6e11a212dc273113222fc028c62b00a2013445f82c706c20b1400a800b0dae096a140cdcf117d09ce45f82731126044e29b88bf009a002c027801302ce2c1c36b81fd022509ce13988bb0c2e22fc02682ed115e0a0428f853109a61b5c72288a1088a3562140c01f05da22bc45f80150016004c4278d5d05010bb645f852b0af50afe207871a8573007c1348a3f107620bc45f8ad3050109ce45f805300a209cc45b86190c1109ce45f82730bea11fc31289e285031b5c450427384e6226400f8053117e36dc0048269002a189460c84d506ca1afc1e1834106d225ac44e4273917e189c028804d1489097645f8053009e1442109c3df14ad04ce4fe89d51bfd02ae2ab8e34803f1ed445240099362002449480ab134e04cc45b853508360fb447b856b026630640048929116e02ac4d381330a6a106c1f089670de22fa44a0837907da23dc4d782130c9e1c0443c880501fa138c70c8d6d1b1900265f489410482002417780ab134e04cc32d89b11c6e183c00f891304ba25541df8c9b03de1f0c2788af484bb2fa44a0800901fa23dc09980e506f60a0200fc25d1361002600f89af136202ac4d38be9128209046e789130692194c0998e370c1e00240a1898f12ee1c844d982b912aa0ddc1df8b410f5a07bc50987c30aae02c401089d316a1084e4d781330156269c29a8009133e1c842df89b2803f120c0994009936204cc05589a71c6e183c15f84c705da259c378801f00120d0435989af0c9e2cd200fc6f107a21bf450688f707da196c49440098156269c0998209086a0fcc17689670de22fa44a08379098e0f4471b860f06f625dc45a887310fe277c3eb87c707960f24165800912520fb447b80fd02de2ddc113821304e629cc0b480df0226007c01b83130c861ac44d78d19166a0c7c60d4273826602ac4d384651c6d00261f98be912820de409980ab134e082400d8977116e22d416682cf08f2039407f80ef02c605a40048117019a1e644ca895510da0ec41df827288f32fa4252894085db0f4409980ab134e38dc5f4894104120f8c1f088f7125215ac07e82ed086a3a1c20486ff12aa21fc1bb87c7126d0bb6263860f06821acc36e89ae857f0f4409980ab134e38dc1bd820917d225042e785cd0a9e15f424082ed07c60f8447b89cb01fa12bc21a8479057e032c0538c1906e912be5f4894100360fcc743840f0dfe2a744d942ed890202ac4d3813304120dec2e785cd0a8e15f42a783d117d2250400d88b712ce29f4439887f13be22043e382ed02c6045c0ea84af086a0fcc5d889b3082a25c44aa806d10da0efc48944af92ce04cc5f48941116e1ecc56d892907e2244c57d83bf05022552176c967026602ac4d3820917d22504072803103462ddc08989cb0af20fc41138017095a12bc17683611c72244a176c43505da0c4a240c0ab134e04cc104837b0b9e17342a383d117d222dc539816903aa037c0d18113139615e401e8037095a12041f887b3086a035418983370159120605589a7026608241bd816901ca173453981d5116e11e421a80d51245)) (q (ReplayFast.packedGroup 6 0x180428a8965047a193c43180e5111214dc0b4470793560d7448886d7127e0efc4a983c511b618043d9812d08260ee21b1c1fd19fa10da1aac36306aa02b20aec20104f60574530425b933e096a1aec9ab15420d7400089aa86bb23744b289ab0dae24fc1bc835d11ea18ac374851b0a561c1a030ce2700c124361b083e9085d237652d88dd0c020f841b08e1e91bb23741ae88f5003618041f0836112a60ddc4d58a7311b603c44e887bd13be2a0404e80c9085e0fcc20783a9135a097c375890d1bba3362540c60107c20d840cc842e94e708043008a6f87c21c3a534c4571b0d237630083e117cd0d76300836107da0d744b284370c022ccc1f6882b128205f40c98c1d109d0d7630083ed117618041f688af12a60dfc1b083f3146224fc00d8a69044e13143de89c713be21e41d4825f1356237421b89ad10560cfc1ae89a90d23193c6c8435d86ba1a42534c60107da0d844d5843710560cec31582c281b30de4378801b14fa39743e0887313be1f5c44080d894c718a46f74707933a138c38346018c02296e49f8a318dae26aa10ec5d10cb61bc42b58a3114522ce438080131076112c43f8d47059e08c410e4a3193d2273c50ac56b0029279612482790a2234124c7c37f1a61067e0cf842f040a0ae24b9c3df127518b60da862c924f0cbc60b484580da0b2231bcd6b06b20ee2300c6011355183607284a48c0318343008c1913511806493860112a6183434c801b108a37745508a8b082a244430784c10e360edc31b85d10cda097c4f248458a6e1fa44d68aa1151624442608a71069219b462a47e9848233fc31fc4c10dd11836493860d135226ac120884513aa263a306c8db1356183467886250482006c4c589731162196c295899d01f2007c4c784e311ea1ef43e2896f13be20344f689650c7e02ac5288ca11d06112c3f4460d8a3633c2300c9270c0228c430689aa8d8307f421a460d8d8224445ce87c313a6183457080a48c1b2a2c306470781fa15ac5b246c1954218361bb88db078227f43e189d307e6196c52d891115c2271c43c87c515fe1ef440689df07421b0451689ad07f21bac61f8965149e1c1c47a885b07c626743068d4100a11b0607c83c106ee006c4b988b10a3614ac695899d023e138c5c48a15142e2a3c05b86c094b70f04313836f0dd210d40ed8df90a562672518c377124e26a451888db078226ac4fe87c313a62112518c9ab124e28c44888b9d0f86274c4938ae1148b13045454a31948a249a300c9270c020f041df88db122226ac5188a45848226a432b8377003629142e88e11106e20c44e987c710f224dc07e88f50142259437886d58daa29562758700948b13545454a318782236c500cc1913551a3e3458bdb0d1e1a2c70b80108c03249c1bb8a0113fa1f0c4e989ab0cb6090451886011afa26a431386e9154214ac46d8e41133918064d5837700360eac08b84d51516236c72086011339181e1bb860711b528c64938a0106ee27f43e189d312222b844d584c114622a2c46d4a3186ee181e7208607133928b61bd871a9403249c1bb87cb138627f24fbc3d30f660c040bd84fe93c71d041cb49cb87862eb24e0c96f115102a62b580a91945269e4d389bf83ea06d24d9c4571cf926c66ed83b4877709fc12d83bb00aa316a4d7c19907ad269e3f1842f082208024cfc7ad00da0d624ccc3590869265620a8b6a93230ae438e449987e61262422c8db1bfe090432784c1131e1ef44e389df101a21e46c8863f935a006c1c486e90a3614ac4ce84e31c46254c422863e931f236c57583c5000224424c6c8810a562ca42608688931309f405646a99256291c1f688dc819f10c419781c7019e02b224bc3891c9624544c988b90d521e7c48a86a90ba20efc1c48e4b132622e424b88030f7a1f0c4ef874513a62d5c3184497922a326c3de84970f8518c613483bf06ee006c1d68bd3037a2bbc737831d017239d224bc91513be2f4c4f08bb7065609a41df837700360eb40de86a90ba20e247258993117225ec3a289d315de39bc63085ef177e02e43188497141635e43a7479f84d217441df8377003603e4590880318c61e7c08f811d0f7a1f0c22989e10e8a1fac6ca8e6f00b61cf24bcc51f17110b9e4ba893b03ea1eca13ac2e704e9253e00b82e116662f2a333c2ef0ccd0216042894e92ef35cc435400b80162fea0afc00b02bd0646005819092eb002c6e549718016322a231c00b08c525be0058c6a92d3002c54c436b80160daa1aec00b06b90186005806092cf002c68d41878016061a27fc00b09fd25560058e6c929f002c7004941801638ba220c00b088124ee0058aca9253002c6c148a180162282491c00b1a85244e0058d4a921b002c58d472d80161cb2100c00b04011186005846091ef002c59840a180160282476c00b15b523760058ad8833f002c0cf48bf80162b5a45dc00b159922de0058aba916b002c70448af8016296a424c00b155518b6005862c907f002c541482b801629a240ec00b14c51fb60058a2c8c33002c30c47e3801626623d9c00b0f65121600584848beb002c53744878016121a1e9c00b07a511ee005847a8a2b002c4bc435980162652176c00b13210ae600589708503002c1ac425d80161fb20dac00b129d06660058922815b002c056418580160f9c25084ad011a05ec0ca87b30caa) (ReplayFast.packedGroup 6 0x1e1ae80068c9b0d7432649b386ba2732136c35d04d926b61ae8cd283d30d740f4466f86ba19ba1a7c35d069d26ae1ae8c4293530d744ec49a786ba3602202c35d080926761ae8d34932f0d7467141eb86ba07aa4c9c35d1559262e1ae8ca6930f0d74519488386ba220a4b2c35d1929254e1ae8cbe88ef0d7423b473786ba1cda40bc35d102d1fde1ae87f68e7b0d7439e476586ba1d923b0c35d0ec102661ae80988e970d743a547f186ba1fc23a3c35d0e8d24fe1ae8b3e92730d744ed4911993a138c6508be49217082c1ac48cf930a0eb460488ce91eb029c4e448db934e1f8a234c4dd08d12356044819886bb0d744cb48d383f202b2458c4dd0416004244ec4190ae21c7a434c4570a4a119a283c1170a0d0b1613c82c4909f136c35f435d86ba1b5c49c48218b7a16740e5820b101302b40da85790d791e7e29982090b39132e39184ca839b1b7c0e64007800e27ea305c6130f3d09b6371826c82471b9409142178c16085a3c9c6e30f251c1e3718aa683df08d40f7438d8c9e0e32357c6f114210fee37b83fa83771bdc0dd41b38de2345a0d8c1b303611a3e36f8a368cfb08c472b46618036198230dc6df1581099e30a82668c130f046fc43078c520c1a303c1c916c5180629689b28b9f1b7c66845cd8dbe19f22e5c3c11c8117261e08c1e8b8f027c10045a98db626e2106c5a9041915ce2d485728b4b16a42d245a38b52168a008c5cd0021170e2e580108b83172400845bd8b8e00422cec5cf0021081e10380108417082c00841f383e600420fbc1f7002107e60fc80108b2b1654008456f8ade0042104c2090021166e2e180108a5314a400845258a4a0042299c53300211386270801089bb137400844db89b600422ccc5c10021165e2cd80108ae3167400845358b2e0042298c5990021135e26b80108a4f15c4008450b8b7a0042281c535002112f629380108407080c00844bb86de10ca25cc45708350d761ae899688c71304295861a86bb12e446a846306ba130225cc35d148912de02187270953208400844638dd2118c1b1c53100210d761ae89971542242c2548a8a86bb23541ae8363121600444cb84630953265c25e84b90c4a264c327886886c700444cb801b06c6118e25d84b90036148c2ae80f91ac228744c34363897a12e425b860f0c4e264c32787270ba220221aec99706ba373c485435d932e12f425c88690c9e2d1c4c9430786de2dba181c17f1ba10b9e1fc889c830334ac70740a587c20b9a021c64f0c2e08f422d40118c020d8c4b28503135a0f8420789ff0022213c52b81810f6610ba008c01106c6259428189ad081e18041f0800d00860f6451d871c808728c400888f5127e0c0c1b189650c020b7c2b58503135a0f8405289a90e0e0d744888bcf0402236c088885d041a03240618043044e2bac32786170e81010e181860106c6259417283e1014a010c18c84a90cc90c0e1b189650c020f843d9885d06c6259430083e112e900461b189650c020c1c0088a0508c500461b189650c02140c4d683e1081e27fc6a0884f011a0c1c1e982df05ca0c34181801110ca2f521e9c3e107a60c3a186c3e103e220ac3d98e0c860f0d8c4b28503135a18041f0840f13fe350442780a513520d74488898b1162089c129893f0c2e142c183830d11a607f4415895311b61e7c343450b8c0200f417f8253011a0f841ae8967035a397c0c286ae8a070d8c4b286010a16140c47a42ff85fe0f4a285c9ab0dae24fc05289a90e421c1c1ae89110ad603f45ec887f0f8e369a008c601011a0f840d684ff006205ec0bf80ad18020042186c60106c625945998307061a0f640be817f109e2f54285450387c225d40f8882b0f66102c217436394b602944d483631bba1bc4383835d12220de468b4363814a26a4383835d122228c449f89ab06c6236c65587c30e8a274c281864f0c2e08f45698d3b088a1822281c6010c0e23d441f8953146224fc1b188db01f21c1c655835d1222262c458899d1be6138c2814607946224fc383836311b632ac4e38879014a26a4378864f149d0d8e05289a9146224fc378870706c615ac07e89eb138e21e4327870086c723d430082ef03fa0d8c67e8cf286c723d430082ef03fa33f415c8430814b280405288f50c020bbc1b48362814b280447a87070c020bbc46d8cfd0d1e26ac36b80a50c0e24fc4b881db1056254c2bc8df90c462672303c68f0c020bbc50088db19fa0da4383835d12221b5c40e893f0866254c07c83f31a5e181a347c60105de280446d8cfd11ea26ac36b893f12e203e431289530d1e25bc4b2468f8dae24fc1bb835d122209a400d860106d21c1c4f587bd13be2f4c4c283ad07e626b408f8d21133a1a3c41546af8c0206944aa86ae9403280452d4a0d84c61f9c65c419f86d2067a500c9ab0c4a280230dc4570c36005c0284a019402236c4d580fd0e0e0d74488823d07321ba43e2852b13da328c4ce470786ba24444d586d7127e0f1446d8c1913561b5c49f835d12220f1446d870703fa23d44d489e38ad603f411e864f0c2e23765a989e28e0f1c1c4d5835d12221b5c49f83bf12a60f1446d860105de14544b28c111bba23742168cfd141a03f443f87c7047a2dda46ec35d122226ac36b893f13520efc4a98707182237741ae891113561b5c49f83bf12a6104c20883c511b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c8a1dec0730a6628da020c0a30082248a1d9c17102da261a15bc6d10d920f2a04dc0670135096e56a8946848f23cc33588fc838b1bac35c415f86f22c9a0aec1c502ba096c039815f0c5614dc1b28b9a838b0714148815d056e34244a2825b0ba2057c4d184e307661df410f8247060e24b44da8dff105a0ef420a840913723a0c45443bd838a0ecc3f9877c876707140fe825b02be268c03984f9049e04b447686c106b210541d98b7b137228d44da41c58522057415b8d09128a096c2e8815f134601cc11388fb038a22a427180fd16ee1ef43e28e8313da26e43638415077907160ae82b7081223ec1488d0900e62ebc27c83d3038913e6530820102c10f4e0af89a309c60a440ae82b71a12251412d87b5022e0f4c28e85850d8e357c28043d380e60ef6104853309fd0ade0af89a300e60574113863702522514530820108560584072810111f61b1c40587c716ee13e20e2c995137105760ae83d3056e059c521815d07a6071421542b7877a057403682b7133110ae039853302cd071612d815d001626540e28aa1085610d41b789b488570d64215830913690f4e1de827b0a990ef60ae800b07a623b421583bc8a9b04b41d98ae901590716550854c82bb07140ae44ff89fe10d22a6c25b132a28d44dc45138ad62d9a27fcdb911d913e654988a888c3151c2d144438ad6304a12dc27f0e5a096c4cf82c084b7267c396825b04fe186404f84610f5a18dc124825115f21054221446188c2135436c44878e4226e2221c4870d2a110a251c9b50e4a26e21e9c2c102ba01b44cc41f7840e07dc05643c789ba02b21adc20709ba0042191c27909710c3612f811715550c0e26d85c285cb0424218843703520b660e781b484a7124c2e1424f8a662fba10cc4db0d6907a605e81e90b6d07161ad8200817b16dc05e85b28327082421a419186de296c21740b782a602dc0aa414181ca24da086c65b1559035613f8710812b035435f84b10129031e34086a48183031c060846a811b27a473d882f010a196423b87f113661ea4046821904c20b6419183a881f703ec22584f916ad023639989ad045a0e04130875e810b39ec65286fb0d9217ac5ab8447136500ce3a08c9a80330f84599810d08fe12241728019165a206404683d3007a00cc04281910326238c2b9814083272ccc086847f0912006440c82e5011a0f4c127891904a6251c1f08955044e18ec504895b1182182c4dc86b10e1e305a0c8c19512810216599810d08fe122400c881905ca02341e983e112aa00f4042410d87c204344fb8193032207142d5817f09fe0bfe04489ae838b2ccc04781ab02fa05ec40c803d0caa00c418c82df094603540564193821a2ccc1f08bf303fa250410181c51056064c471817d02fe0b7c18688190b5623dc129824f136e251c2068918821b0f84560894105fe12b42d58547021a153446a81a4821b0bfc25685ab11de15bc56089410a9e2ccc072810d1532251c4718523078e23bc4ad837700360f844c18665186a38cc690891907e6066411e80af0dea1f2c4c942ff9582250459983e105fe28140cc8abb07b20c040d2810d128e2a644718513060616aa289c3e1140a066455d836112320da44db8527081b1c9c1be42ff9582250459983e1044e0bfc56383f30332103420489b90112256c0d280e5021a00f44a388190202037c47183c710061ef44ef85cb134a144c2d58527094216945ac80d48a27151c2958512958305fc56085aa958f0f8417f896708652b06599817d030a206255dcb33063202346a08818956f148c2ae80f916761b343ea8b4286fb0f14291855d01f208f4327838d06fa2cea557c3c51b7508fe11f8c2a955b090422d4aab80362d6a553c4db03fa14cc2ce4a9f86b22ecc45b4a9d89b62d2a4b0c6d71371171e5c781310b8e258231bc103025218da54cc1070202206254bcb8518ea1c42548c72700852a3e3398c7f0d4215f426385bc8c0f0f7c3f18e1f0c0e06d2541c19907a9211642280ac950307e42cb801094eb0dc418449a78c561c261b186e8876b22043eb86eb0e42194c11c83490c2e340c68f8c810c8e336c652845d0be6349436886cf016a325c01281bb1b3e269c1da8a570ab21c242a2485d885e10c442e88ec94e723b421a4a5b86b2082c0054a5782de05c44d94a3b885e10c40fc88ec866f07e410587b3057210ba0e4c3190622030c0e483368ccb11f424486648aab15544e4428185021aea294c1f9041602b20a0c16102d214a42188409028128de26d846e94670f8c101843293f71c8c4fd4a31972a06d2189c6bd0d7e18ec189497187da25c250ecc89051527c637889f0942f080c2b785c2866f0cdc056484f8c52213a508c5310e39280628186e893ff082421884350e360fc4199837501a6032c2ce81a302d127ee2b287c093b70f844ba842f041606621f7c1ff07dd2766096816290d304c4104816700de0d6458848098de21da2304c54b0b4916b61f582030fc500d626d84af0a4a115c24988690b3a11bc5d480348927082c0fc880881cf05bc073818c8727082c1b9843280430084249808083d7006c1bc83930f7a277c65b85ad165e182450b83f5016f02dc0f5435d86ba38124d8c35d136118c61ae86308c170d7430544cb86ba132a4e6c35d14e9085e1ae8216868b0d741a243b586ba0ed24e4c35d18bd) (ReplayFast.packedGroup 6 0x19cc36d870d192e17ec1fe837c84e31bc40a486110c9e17443bc8879106217ac0158d5510e62784460894700360de4119875f141502fe30885d10c9e1bc436a87210ce637140c38dab0f720aec68c889f064e0fe41fe8231017e0af413846d585de174432786f10d32096c4a3883113a6006c1bc815f10f21b523b9c67306f91d7e2e884470cdd1cb60788b488e1f16046bb46c189ce1ad627289b28d4b0cac648467586962b4232ac3891a4e2382313c38908eb379c47041b986f211d416986f914360f240dc87308c3b002c4ac4609848217ca2ecc33507a916de13e8b6e83bf14942988a1111620ae208ec1df080204722bfc533041205a20e8c54b03a2168a1e3c5290b8216742b883c6824715fc091411d823a186c2c481c28b530744304454d9cf61bec32c87f6857b1e5c3a341cd89d6282a013c1cd0989008e01180270559049e47682bd024d0df6351837d0d41150e1c18c8e8a7b114c61e450f840610da248c1b50865100e1008889171d07e621881f9085d0ed6104853310d210c421b841508260d64069835b14961672067c0cf085d0e2e0e380ac83f307e40da437d817e0d3a191c41507ba353c0e8871c856b013c29485c284ef134c1914251985a1dcc67a421d99fe0a4c5b341c584a208740a1892d04ee24ac29182b512360df447f8a470c4e00041c5891d1b761c8c49784150296304442483b7116a034447381c50e250e2e496821d04ee24ac1be88ff1b5e0ad448d82511ace14ac492437d856a246c10e83c5052209dc4958251125a143c31286e90a5624946ba880b0f8e2baa13bc64f071623fc1288727043a24b41be82768717094410e8143125a18ac00086e90a562494271838b11ce028448f86f1076a332407c8838876b094410e8921113622bc45d8d65123a0ae410b892e87170944393892d14be09da13fc26915550946496821d04a209fc374862b098223fc32786d712360f142878d3918c10ad636b892c84ff0d8c49642778dae246a128c92b125a1894384892c843b232449682770a0618fc2e882510c9e232410e88ff0c2e24b413b85030d32226c13f891d10d21b5c49287991236138c569882d106227844408859056a24bc37587210ce63a0c20142b58a061b5c20a8a9713fd09fe327892d0dae246c1df8674845709a432786170dd61c841158b6713c220f42a78855110e2a3a13bc8c9125a14dc31f88c904a2157410e88ff04ee24b213dc3bf008509de32786d71236386c6304251925a232460c892a843b2a84496421389c614742c2861c83231a44439887f10f21ec441883b4830f1c84352417980fa01ec04ac37f136101361f983f9009a10b2031c063079614fc2a18e7e80c71f6c3eb879110e614f4380400b922e09fc2a685b704f604440bc89b900c614a40c38227049a0acc15a825119fe10d400589b506b20fac2708094830f245c2db806302f2044413b825f04fe13e4470818713462a7c04e89b90576084a0c3c9b90dd6061c1f483eb125a18dc47d418793721bac0c8839f136a392424380a91841018e0bc89b900c619ac4d1406382f226e40c388a90dee044448b8a9f015e09fc2d485b704ee097c27c88e1117a25fc3918063044e0934684892d01ae300c53f85d10cb60fcc4398879110217644188c7916e61c342f885810cf619e43a3898708921cca031c723153e02742ae8bd910e622040318d3d0caa084e48989b480c71c8c2ae8bd910fa20a443c880510e622044f087d70a461bdc05788bd12fe018c6fd86c10c1e03946108bf11b262cac36986cf09220fec53c85f8830f044448b8a9f0b6e09ec2a6840907be22fc601842d1a12030c0c341798222245c2db827b04be153413f84f911c210540bc8213180634f46848dfb0c1e105435a8523117a24342178849125a0f7c47d88a901e60872109c17913ea02740888917199615342db827b082a1ad427c80e118b2168c10984b509122c041c589b51cd22c220bcc917082a15342db827b199605e405646d987be0f52360c879100a21fc3c3852316aa23ec07981e319250e2e088827f122e10542a685b704f61ad43938ccb09f223844d18c59071622a43788779029221e4113880516aa328c47d438b87162a8a289c1d51995044648b84f904fe153408885b685772ac43484111928a09ec12f88e1022226d415d89b90d8214a436c851311f60fb44968aa901f2057a36cca5b08591b064da84871372251435cc2971b750aee08888e1128a03e413d82ba8627122424142bb882a26d438e84350afa076c415852911f6148c2ae872718262094501411191c2251413d81111822109c4158529015a23ec29180d11226071611382b5149a007a088c9b911c2251407c827b0d82148c2ae87230d7210d40ed882b0cd62f6460981c511f604444d1887f10f220941138d3d0f0e20145958c93098e0aec18946c18a5210d435cca7506b11ad635a88d308691ad610584348d4b2a6c0b2465587e6105462489b88c6f147c32d8b448b6f245c2db822704fe32d44dc83b706b22dec67f89b48b6f245c2a682c1076e01c41ac45a583c61ddc5af454d84fe245c2a689b911da332c2098a2e8a9b0dbc4da83410d3914ee3788b4484ff245c13f84d30f5a104c1ac88ed16f1140636380fd15110ef631483bc89ff12242d1403f807e05a227cc15d122d0f4e650853b102e)) (q (ReplayFast.packedGroup 6 0x1c542be858509b6124c21985c317be361403a846a85bb1b7c228844084b314ec134860f05360a7430b89b5032a04140e2825f0bee26e445483f906fe1b7c12c8847044a12e416e89a30836114422088e10402343a220c4e3023e2cbc28f8a6c84b322a41bf83e9177623842e3811f165e1f443fa841b08a225e20c2cb7f108d04160e280a511c21a5c1b4810509b61afc3318b1705fe23ec01a856b01e6180c4d141059372097c02481c5014a23844bf82170b8d00f61f08369011e2c1401e8259020a17fa01ec36907c22c140478b33108e110401e8d45030a0692172c4c501b2154c2b0419584be09a4307829b0a76168c30b89b5032a26e417288fb0a42238425c89a30cd6167e26d879e8a43171c375863685cf1bac39181e30b0a14846e942e5928a26e41f582e509720b9a172c1fd05c90b9e4d182ef11c2047c173859f11520fe455c8bc30fa2080c18187f51bc5167e1f589af07b60dcc26f81ff0d7e06ac734863d19190b9e0b589c10dd60dfc1fc8ab91cca0f2a0cac5a3128a185c4da853b05320a5414d860f04d2167c47d89b905ce0fcc1fc88a907d60f5c0ca817b09210b9e2a7896f11520b9c52e862c85cf196c37583eb06fe18b417e887300ee277c3eb8ab9079605ac1738203006a06944d18109023e2382173c6eb0e460b9a30fc575162d167e2a7853b137225fc14c82950092187c45483f90cb6167c316c6eb0cb61c0230fc5a30a7626e430b89b50c1e09a412f894507be12e44d1866b09b6124c4b44603823e147c58f8cf68b8f12e44d145a38a7626e430b89b504d2183c14d83770dd630fc32d89fd0e461ef44e384db101a21e424987010a9e16742e180350a6615f44d1885b11c10bfe1f082030ade05fc17f81aa8b3f21cc43f87d70f6205e417e4561938e21e43de87d713be0ddc39186eb07f229f44e28ab90ac210122c6c6571a29152e68884c4857b14d415e453b8a7609a412f860f0c2e22944da453b8c2e09a414e829b0c1e097c1d086d70c06106c25c813d08a226845cb853b148a237a29dc11f01f213fe28f8cb2861b14ac22b84c10b7e0c3420d44898f8e32aa242c435176620aa241c6d702790a3e54a828e88fb1c8c23e86d7119511f600d855d0dd619ac37f88d910e614ac678898d11bd11ee28e8bc888d311ec242857288c3140c0b3801108ca1ba2227c533041202b4444816708d215fc06f8bf483ef07dc00842bf82620ee42e3806f06b10a2e09e894484e30dfc1fc8ac284571c2c05e876083bf1bdc1fc8bad143e1c520a5c6df0802262c4d4895e827b03044a381df0a5609c41b140e181ee08aa060c0c1119614dc0ef40c183be0d8c28d852b127a138c0a58ceb018224c40708451137a203c4f4813d0dca050c29d89430002193c2448727034f157455a413d926214ec4a18935113e24046ea828a81c324c4675853b1286193c2ae853b12861c9c372811f0836097c070857d0e3a0fcc2078a25126503862ae885b101e27a43db40c1927a138c0a1853b128610541dc871d01c207541db868714e21c9c32788a10b46118409e8c590af611f4006814d089e23a4060882b034d052e295893d028614ec37082bf000217442448931029610544fa8a710772120c0ea84fe891314ec4a1872709c6130c47480a1126636cc378837f1a990afe49e86e10a76240415f866d067212244988dd5023e09a426188e90b1a22a420783e3165a0f6438e854b0b45163629d894306fe0eb457987ce891310544fa85130b4612242418d49076d0afe480893d09c60afc499858d0786047c1bf86f10f250c4e18985a28b1b29c4498453b83be127c2e8851b0a5630643128363127a232c2718e270b1a22d426f86bf0d7a14ec38e83f3082a103c49889330de20dfc2cf8b0f000224022cfc2911baa1c1a29dc643013a24f438b85a3086a10bc73481ff07c223a429d89328b1b127c1b48373036a0dbc0e282b91202196c38e871b03aa19b41dc89e71261127e713861f0c5911be1b481c488db0f840e243fd910e21e436f83f90e422ec437d857d0a9e170201fc46f093e11b4068803e83bf33c40ef43278b1a147c4888d970ec10c8e397898a857b22c44c8428b8c9e185c271851f0e4e02143e5880f137a2e6422a86cd07021f9c6cb8838810b15744e7882f13d238c45c88084845703ac4d9421d8a3a13ca0efc21d12621ba467581df127a1ba431589010c1e250c327822b09c6251c15e828b11510af62e882690dc61bc41bf878f0f9620ec6fb8ca90cda232c38d83f305720ec4102806f1af5077e3748ceb0ba20874498862b120209a4371860f1286227c327822b128e077c393855d051624cc378837f0df621cc43c89e1141620c465283af1a8d0a2e20788ab057e0f8433689e7038908ae1348e5b045508764a186e90c1e33ac31589010c9e087414589470dd61c846618b29038a21cc4b886fb0ad623a2145c5d11286193c20a8a7112c6284438e8b1118060ce4393855d0afa167c46583230f6e148c499887d0de220a468f8d93199108764a186e90c5624041b2821d128e10545388ccb0e3a0edc19e81d5015a0a2c2418017001e11fc244813d089e168c4448468843b1c84661869d038a25c4474856b043909c6335893c83a710c421b8bdf03a60cc405640bf8c9e1bc414885d10c2202fc3bc887310f6278444087bb04e2) (ReplayFast.packedGroup 6 0x8f430541c78b6a071c18483bb882a306467883b90e3a31b424f8513076e389c50e4309923208f460c8cf111c614ac1e280f90aba129c4d241c78b6a05741b78daf0002146c2ae842711c603e446b877107760c240ae83590772121421a81c70419109e6d7836f02ba127c6088e271092197c2138041041916d64ad85b506de36bc24f8e270cbe22d4020c09d1612028c0208d128b6b256c2da8c19119916d6481823d02860f1457587c50f8618944f68d7512a214ac2318b1909be0182186c7230e4e26dc18689570aba18c44a183e10ebe392c44f869f13ea15f42da88df0ac223e43b681fd0ed233bc37888748b6b174400d855d12f61d7c29180f9078a356437a844710761dc44128a97185a22a44f88e431c4a1924272876d139216d447c489f87c218c472584151286006c2ae875f148a237c29180f9078a1bd4260880f0dd20ee438e8c6d022e15f45c1430d8e4e18c44a1875f061a326a44dc46313410c361f0849709821ef44ef875f077e1ba429b830d11be359c4d048118002002a3afc3e1122911864088cf6889b112c3af43178c4a137c2268e2b0d790bfe0f3898a818b168c062831685771d0c0eb846085270d8c67841c585260aea08cc1190389041608281c4830b06140e2403d807a0712177c2ff0389049e17781268137026c0e2425b85de096a19bc3370389006600c81c485030a040e2486593b607121f7c3ef038920fe4b881c4839307240e2481d85de23d2052c0a5038920665dd81c48feb253c0e2435586aa07120cfc19f03891fce48681c48fdb259c0e246978d2e07123dac97503891ece53781c48f5b0bbc734479f85de27723ccc2ef15c51e5e49481c48f23229c0e2478d85de34fa137c26f038917de2fb81c48f0b320c0e2477d9666071225ac4b5038904d617781348eef1e140e2476d907e07123b2c81d03891d663f681c48e9f266c0e247438f66071238acbf70389145628a81c48de70bbc5c046e190ca071236acbc503891b365eb81c48d8329dc0e246a994920712343ca6b0389022604481c4810f021c0e24301860207121abc35703890b8e17181c48cd30bbc33442e185c207121b0c3610389095e177825681270bbc049437585de0dd2175c2ef05d50c5e18b81c4862b0c540e2408f811e071212ac2ef04a90c4618881c486330c640e243f185de0fc2331c66303890c2e18581c487cb0f940e2424b84960712126c24d03890d9e1b381c487db0fb40e243e787ce07121f4c3e903891a0e39186eb0aba0f8448a865b0df63a0426046318dae26d230dc4090e222a4c1ef80ce8c2b15744e7882f17c62572301c05b1961175e1ef897310ba0db40cc45a3951a07121f0c9b50143175c2d180a107c2328c51089a087c302840c480f9028625ec45c880b0f8e17244ab8683000217445a48aeb148e0f82050c8f9134e050c00080a1115203e42ae8e5d13e21c8c4db865b0d51175e55088de8b8f07f4080852f0256058a2d1c6d7128515862d189570b8e201443c85608b8f171c4da86c71486175a2b0c37701fa25ec45c880b0f8e0e5c12081c5014a22a437885610bbe293a2d1c15d122a08f42e380fd0b46202c3e38b771152314c05289a1038a14742ffc65b003d171e07e81890bfe057448a856b0b8d17fe4da89570a06175e37484c11542125a2e3c9b50a061ba4104838910d213044d085d109c6113c4db86eb0ed236340e283790a2a22a2227c5030dd213044348365041210544fa8c11076e15c4197844e8b471b1c15f89a087c309040e2856111520f8470f4561900a21e44008233048a006c3788379149e282c32486590d810b7e16f81c48aa708cc1228bd0865701cc160432986520cac43541bf838206fa187c30f03890d1e3798cce85eb0d241a3874e85e71bc41bf826915ee1f2c3e787d913d21d141e4870105ea0bcc154453b82ce037c0b445218412124e68781c4804709a45db823d10861f1c3e987a1167a008c318435181320d42228c73d0ffd10f622b841b0c46097c3368ba486d70d246b4436986b210ba172c37f14150b764ea8b48853b136c2578492853727a44e78447171635c214ac76d0c99099e26f806f08e107de26d81f683db1d943c681ec84b3185433984cd099216142c4899d0bae30bc69b826683870afc4d141b19102277c2c4840119ae186c0d881c282af047c6cb8c7282ab365c3f3411986d20f84219408389b614cc24980758b3e151c008400d801a120c03a80f904b20a6c14a88030f86274c3e289ed15fe01d40a1829d04ca01242918c7d02b205542ad843d02ae30b40f1811912a61d844d485d30eb2112c2f887430c96020a12cc00d06c6003430786e8832b0fe438a4075801a183c374853b04be09a4307800d1516238c28d86eb0c1e2a2c20d845908a2115c1b1866d11b21c8c2c284e3188d003629d82950536183c134825f009226e430b89b5032a07141b4800d128a01d4470825909b60824299859f1b62004212cc377038a25fc4fd872311f60b941b588a880eb25141b48105097201d44d1410587e60fe421783e1115101d61bb8b2f0f961f344e18887098a36944ed88a8801b185c4da853b032a071414e829b0c1e09a412f8291020a096403a88e1001a171a03acd0f040215e422c400d801a26e445486f707f20dfc1f483690dbe0e840a18b2f0f9a221c16e84790cda))) (q (q (ReplayFast.packedGroup 6 0x145a15dc019008202fc36b813d0ac2051c29b86e903fa127c26e85ab066202941f6883f05750cc600c80bf00821b5c09e8561028e07f429b86e909ba16ac4d084e30dd6006c1f0875f0cb60dd4198843107c622a41bc84c10ba222cc62e45ab80820f8421a835912ae125c26044dd803202fc02086d7027a15840a3849f0a6e07f404e84dd040514de297849f0a05143e23b87a883d30c7435140bf80321b5c09e801b017e1c94375864f1c0e21cc43c887b13c2220441887bb03d2174430886731bfe2b4c2fd8c7f1882045435185890d4a13341a741e9803202fc392864f0dd6381c43e882910f220144398881101a157436b813d0a1e18fc00d81430a36290c34681130b0a1b1c38581e88a1f14bc31f40bf8a6e140c00c86d7027a1c8437480a5115202fc05288a906f20064390864f138a21cc3eb801b110206ec64b887b0f76140c37482090b56051c41f83ed0a1e0aee21881d3057516ae307864f0e4217f411e84c1112e1dca29bc0190dae04f428187e889b307f40a344bd95ce058a259c2f10b1212ca1e8c4570cda0f4224fc0410cd62682011c3bf004507060e0837c840716745258010817f02fc26a4019803225844a382030782238c1df8919154226e2101c9b90406183c25e89b91542127a25ec8e3097a1c2224fc203137201044db86171231096e1f681468407080c47189b904b628044dc8041136e193c4b0894700320ddc6388e630981096e10188e3137201044db8961128e0c340218aa11231080e25e89b9134e00644b089470b921f0c4e9825b028e080c4dc80f9028601044db83a11232193c569823d11ba153c2318363134a127c2e044bd937201044b08947094f0c346dd425b92c2251c07c89b9008226dc12d87c5138e21e44f684a70a46193c2b585fd13e208f4120896d0c162462253c961128e03e44dc8041136e193c50a425b92c2251c4e88018846b079c5648158822314b408540199372044400c895b1232057447184a70ebe1c9c4b08537128d044600c891912b625844d381108033256c26c89b9046a00644b08947107e051c07e856b097a096c4b68711081211b40678a92897b25844a38041136e1ba4307823d0c9e237212dc961128e146c28184bd11c626941e284e31c85006600c8235894e1c9c4db401992c2251c12d88e3046a051c07c84a7136e25844a383c5090e00643e189d30b55096e11a814712c2251c00d83b50a660f8c434896d134a0de437884e3094e26dc2438a010982391c12d4235846a129c4db42358c66238c4b08947046a1a644b08947090e195c186864d9402183c2fe463392c2251c1e284a701e226dc73b87c313a6121c18685ab86c61ba412d84c08b1b0de4378858c89b326e4319895b12c2251c02089b709b2193447144d9828e20fc0fe8961128e01044db8657069208d43338617097e215c1b58a670cda131c26c85030b3a153c293856f0e0616ac43f86410f6232f226cc041136e185c4b08947046a195c2ae870311ba21e4072883104b61362319c9b9008226dc4b089e3128d17f62b588668beb080c0a34329915208f42624147828e23ea18dc3290d460c6c18e886a8be318a452c41c7838e07e22dac2090eb1042e269807304ee18042fa40678216019c0b444b793d220bc686865b1569113e37c8894872f103c218427b8e42330a0a3c483008223e42da88e510de09ec1cb88c5078a113c25b861700362b4c2e8882d106e27843e38a97098a051a227c5b511ca0e5c46283c50bfa23ac26086e90be20d8a1cbc04111f2193c2da88e5072e23ac1df83771cc629121cbc27b008223e432783890b6a2394522844f15a60c34694427b808223e432785b511ca185c43788fd0dd61c84319865f04f6143472c86d1072e039426c427b808223e447e87210b6a239413d88ea8cbf231402088f90b6a239447e87210c9b0f140214633808223e447e87210dd616d443781488bfb23ac1bb85b511ca01042fe88f88c4b01041868e208b6b16d44d3460b86c221922f8c6d7027a2a2c37488c50a56359c47945b580820c3431586d7027a2a2c4628537800236ea289c17d0f220694044808f03321b8458b450d8c9e1de441986e689b314dc30c820517fd129e02089b8893f15f4242426b84d61d8a242cdeb0b9100661cc89eb046a00644b64451836a28ca213c3f919f50f1e3918aae877705d43bd8760862f0ddc4a48ba302750af63918dba85270dcc0ff8bdf0865091e39e864c83d703e41e081ea838f0664105896880833064020888b0526091c47189a50dae04f46b381c6848f33c4149851b11163064020872309060af418b8147048e136400083c50c65091e4b78246862f03e4391855d183233a472e80010c650af6149888b183219ac46c40c1831e02d426883fb08a1012e1ef804a80c3196422385670a1a17c2025c04b12760dcc0cc404b886226fc49d40238c26008a020c4270cda0dec0208373036a0dbc15c80610e3a15c460c86d701820c5c15e83bf00950c5e38281c6857b243c6b388c680830c5c213837b1c4e306415e86d70182222c45a836500820eec463890f1ace240a18bc6d70182389c15e8625084e0dec38288b509be1afc3218c61105a278418b81c6857b18941b183c7057a2a72025c6130096224401144278e36106415c81b50c4a2962184c28f058d012e07c8c630096) (ReplayFast.packedGroup 6 0x256430c84df040a01bc1b98909007611aa060c00d005e051c00e80190c2e26d4032856b051622f44bf83f90182124c11c865b0c5a21cc43f89df0fae1ec44c28179054a0bf2060c02f028e006400e86130c2e26d401e88e100ca0a2c45e897f0c1e0a741008b5f0cd6030443f812507d103061af842f0af20cec23c4065805e051c00e803d11c2185c4da86130032183c00d80fd00ca2564728800d06ee2cf42d487bd0f8a271c45489df13da21e41d683a9022e0fcc06086c71346290c2df40c1853a167c08c854f0c59019600c82bf13460e2433584db0a66167c04183b5169611bc1f8840918a62a4c4d1812d0cd6127a017c01d007a238430b89b5003207f4017806512b2070c27e866b09b614cc553820303462762032c02f07d60a2c03288a900320034246402f80ca007401e88e103fa185c4da88db0526256400685c1005e10dc16c8430805f22a40fe8019091a0a2c08481d3034a00bc3cc4065803a185c4b789b4807b0a4400e8617136a184c14f828b01820f7c10681390d2e00f4177817f00ca26ba01ec46f17c22c5c3f6803c80cb0624663877d07be07fc1f786cd0a2601942344139803200741488617136a0a7c375860f0c26030409c895907861b7c14583df0cb6071c4d180350aba1c8c37d887313be220421e41c792b20f7c45e897f0032085c0e3420d803a0a4430780190c26185c4da829f018204e44ac83c304190a262f1895d101620143a68827195e1554595415983c6148c0798d6f1c7a11143b8882502b20bdc595420d828e256414583df0286071c26189a308ae0aec106840b051108361ef81c70512027c053835f041a10b215dcc4b10e20e7a144c289097104e614583df0a6a102454987110aba1c8c14382850576051c0f180f308c2268c22b81391036137c032823b1b9211aa15dc40907be22fc20e81b481830a7c145801d0c2e26d430988bd003222a415d855d079e2564060814707d61f8c41581ff08220e2a060c7230a461bdc5b08b3719c2078c079887310fe1b4c36285e3088e28ac3eb88810f0e10942c480c0879f007430b82bb0aba148c4548613003200341e189850f961f443e689cf13d220a444383cf09f6178c3918dcc879f27a44e787d907f20dfc36f85230dee22f44bf80f301ee03ac228878f09d61c8c5b98c790b9e39ec1e783250995114636785d50ba6176c39d89ab09e50aee00c88a90dee0a7c145801d0c2e26d430988bd12fe0a7401a808b1346138c2288959001a0dfc1fc83c308822c3c15d815588aa17540aa42bb8a3e138c0a188cf161e1f2c4e782ba88a316b42498637028d0a7e0a18291003a185c4da861300361954726823d053e0a7401a89a309c60a8428f895908a222a433085db0b21114620481190cb602fc1cc81470f8628cc22887af068232f4596429f803a00640a182910caa0af200ec041003a0a5436b828b053e0f14253429f8c1e1c2214ac61711bd04961bf83f90dd61b7c00687d30fba1ec44c283b102f20f2c1e1829f054a05c406d816d05fa0a5409245a9930a25345c645958cae35446c8459191c239345078a5085430ddc00683c501f2047c28f8b2105421f22095ca43020604ac5de85a901c515d62928595002114fe3808add175914d63f1890b03f1143e1458d270e5912361df8c9b129a261221ec43d09720fcc2ec42d787be071a15cc6a906c22c04187402786ee009c4f542b58082237c46386170bf908be1ef843081d30f241e582d702e2143a027c23d0aea013c00c822f033222a407480f4845f13841b986ba81eb17fc26240e985961902027c041113a03a426b84e1015a0ae4027853517da2c5a074c89d036a1c14020897f0d321aec35e86430c1e03a41f98415081e2564454822f01ea12343318241021a2d0460387290f861d0429f888d13a6153440b40f5808203d42c8422f8a6a285c15a81470a9e03f44f840f58082190c4bf8699048219a40868b41180e18bc39487c30e8214fc44689d3092a205a074c89d036a1af430786bb0c86010438f853501d22c5c6e1875b0daa25642e8824113ae2d02074c041113a06d435d86bd0326238430786430e0a22f44bf86990cc609040868729111e03a43e189d30bda174451640e981d20e6407a822e8af7159c32c8700877b010432a83c50b550b1e28884db077a01cc35e857b058d197e16782d313650e2e1db83b9050e0e2a2cbc59715c918ce223844b110517fe3de87d704e1171e1b7884e8b8311bc21b45ab9022379a2a6c5d30c9617b21d9c3c907960b341d9453781f2147c271801316c914260b481610a1236220d3c64f0e4e1f0c4e389d310f2069c37345179c221d7a27bc72109bb245c24dc0410ebd0f3e375837f07f20f3c24d81750f02153224fc1b50325091e37887db10f20f241e58701059a05c40b6824687db1b5c48b43758aba1eda198c041122d0aee36785db09ed02fe12085fe803b010405f80190dae04f42b0814703fa0f8472585370dd20aec00e8255086e10d41f683e30d0621a45ef4255808215840a385370dd2183c0fe83670196034c32d868302d21674072854f11b9007600c8041017e0aec36b813d0ac2051c2e385370dd207f41f085ab066209541ba832f065a08945d3801c86630aec00c80bf00821b5c09e8561028e14dc0fe83e1014a0fb441f87430862255c0e981d7092e)) (q (ReplayFast.packedGroup 6 0xf3e0e98dba843b138c10e406980d2041c0b443cd8a3e03e411e861700361ef43e287c3101a27b44e980ab18c21b9c4b284ab13590ef649f886d1a5602da1aac22704821e5c1aa827d10890eee1ff84010e9a02da0c3c3f9030d069616c8366831306241f8410f8312043a048c1890121051e0d28146835706ac0a341a98352051a0f9c1f3028d0ed62938146874b15bc0a341f183e2051a044c089028d06860d08146820f041c0a3419d833a051a0d1c1a3028d07fe0ff814683f707ec0a3439787c6051a1c5c3eb028d04060808146821304240a3408f811e051a0bfc17f028d066e0cd8146832f065c0a3417b82f6051a0bec17d028d0e16382842886f71c1434a43718e0a169a00cc71900310dae38e801886cf1c6c00c435b8e3e006219dc57100310cde2108018863f108c00c430f88320062186c41700310bde2d0801885eb15dc00c42ef881e0062171c41500310b66345801885770dec00c42b78e2e0062003c41f0031001600280068457044c11541578dca055a158c6f107f9046e282811a854b1b3c33741b18dbe06c20dcc47303710a8664e83d2816f31a405b42598db60962031c6ef00c50a7e51e875e824f09042a9406f824e0d8201fc06f007d0a761ff8baa83bf1b6c0ef429b863e0bd214cc6e508810a4e28f8b4483670de40d9413386f204ca029c3c100a504be2af812e851b1b9415042838c2e0daa0fbc53303ed09fe1f0849684df0e1433e424b8a462caa06bc3c501ad020e1268082844b0efc13f420d86e217c2103c3df10b90816299835a83930bb40e4420388da1ed20fec04117c107861c483bc83ab1b5c2fb402181620082004c6d70011074e020830c838f0ac449340a1808202820e2c56d093906b645e80411171067e470804111bd06164bf804112f5060e726855d13e1033e1db80cf0771056e684839e827309045a089ef0c5904be07981e3031d01d629984db041201d2095c4fd00e6290c6f788ed03ea348a023c04700922aac451412587ce051a090c01b0de20de464c410b9a9a1bf2081c5310031035e0788e76818b0fec1dd83ca81830a2c4ac8de713a102f61bf817903c226c2041c3e906c20c3a01ec397094500be4d1827708ae134c342807314861b746d6803f021626246cd402b847217541678385194a1d9c14c82f88053184c017401d93520aa2004c01d001e0fa4004400f805226d2004c009003a26d401e8959001e040c1cf8e49044e09347088917105a20c413489e110f228fc00c85b5014a3764703400f903200f44ac80090dc600744da88bd12fe17dc4238785073e083c0a380e51c9215ac30885d10e0621cc43c89e1100a20c43288d7d0bd600ac337898f1152020c3fa83610cca168a004c0090d0a00744da803d12b20fa425a8819073e245c4238e49044e00a4007808b814a22a2014c3e90e4e121c19b8758801f1bc406b8617117a25fc28687790d861b3c2ea85d310e621e43eb880d106218041d785f313461cec31987eb08aa003c0b585410a0e038a007c37f056e0f341fa8bd080130fa4125839f01ca00243c28147003a00a445486f10ad6392438089b510e61f5c007803d12b2022c3938d8b1346290c2df815b086d022e3c282090b6a10b400c8bdf04e20b2c343400984961e140a3801d005222a4378856b1c921c0443c89b5106221ec3dd88730fae277c10783410012089412f8279122e185c1d7808b0a6616d400c84871a4a0d0401e8959117a25fc3a185b50b2e00644d18d5304e231ec33b812117a1022e37887271b16268c5218743025e16fa004c24b0f0a051c00e802911521bc42b58e490e0221ec3dd8879106221cc3eb803d12b20dfc10789b5117a25fc16582e3160209c41e483cd001200640b789170c2e0ebc2da87330e4e2b444cb40298496003c00b83e505c2061414187f507b6060c33280c50159007601e89590052092c3c2814707d214840cf80190dbe0074045808d809622a2045c6eb0e462d8433588731346290c44084af0d1100761f4819f00321bac2908723007a256436f856b0496083c45e85d104de245c00e8269010622a41bf8b6110c221cc43c89e110622d5c6a3408385c21ecc1468224805309bc48b86850d3200f44ac88bd12fe0fa4290819f08de20641cf8019003a211c11386df01ae1c8c375855d0106268c28e858509c6022c562811701c605ac05e8823104a277c44083a50f16273c30a8c4d011a00a427a40bd89c61614375872308f616cc05e888513d20a6c3b58e7b1391022e4068a191046221c23d408389fa04aa01ec083115200f40848685028e15ac07284f9117a25fc09280c10a42006400e89b51c921c84348887310f2220440288310ca214cc43489a30116325c09c86b30c320fcc0578bb1068e2f9209cc69110f220c434e81c51af9049601e80c10032046633581c281830fa45428ccb082a1d0c0ad842c8107102466f403b8a6600ea032c1ad028d00f601e861907d20d9c605403d89f20a441f4839f115a17da01dc06f040e05a2017c8c3003b007401e88e100ca0a2c01781470c2e26d430988bd12fe0064307856b009622a401d8457134619ac14e84db092614cc2cf8083002208e432d862d04062d2c43f81af03aa0d043c387b102c60be461380e5059a0b3c0f689388077007430b89b5007a2384032828b009622a4309860f0182) (ReplayFast.packedGroup 6 0xa2c1208237122e0efc5ce87bd0f8a1f0c4ef89ed13a607dc4d184e300660a3428f848501f206fa019c3bf06ee196c731897f11c214cc01989b5012f0aec1284033973a1f0c3dd89d3077e0ddc32d8e630482185c1a483af00661534509855712ca025a11bc28b058e10ac32d824106ee0f044fe87c313a632b43de89df028601041d082370a2e118c4878485165e15f41f9836a846f03e41bb83c113fa1f0c4e987c513da1ef44ef865b0286010412083a11cc6118c11b89a1051a138c28f8485037f15340df82a0846f03e41bb83c113fa1f0c4e987450f8a2bfc3de89df0cb6090430b8e29046e07643048ca50c06099427783bc858f10ac020828b06ee090432d8469118e23440cf83bf173a0a5401983491a5a0f8416387c30aae284c225885913a6259466d809688d3196c145804106ee090400d8a45024a174434f88a90bda1bc441688371062282c3e3887914aa1292215c5f504b6144a0fbc1030a4a07da0f5c01b01f21dbc0f544198c9e2714244887e87cb05fc46643dd8dae002447043d58cda0d6a19ec0730a6635fc21541a987be0e7c0d4817d08bd0c0626d8301109d07ce0f9833b060500660818019067a0daa1b4c109073d0cfe26c8109049d034e1d386d1001a3432063c6350cfd02ee11c82a90f361e744ef882f17fa3432003c3d3000e11e41ee40978ea2212c02e80970176031a053c0a701a50cf619f831f0159069619b81a486270f9422442bf85c6010452282bf07720edc2288419025a0cf4189433385c62ecc2944301812616f217ac8db093e06240968a9285c3040c20c425189b612bc10c8093104107de45884ea8337040c0cd41ab88da13d417a850681a70cec0fb40cb89b2105c1718451103a10c419980ad01a6032c2ce81a30afd05861cb8e70828f05ec47641258bea0bbc1cb843081130bbc1cb83d4810f04940448087028e032c0b481610a5e25f20bfc25b06d1041e2918250810f0224032814702fe05f42b98715010e14c2080c4d904b610b43a1817b07b20b8418081470356041c08084688a630b84234452784b6148626c8513886e10c418787428a1703940d4450785de14161b5843306761d0a17ac2f50a5113e6292837089eb0bbc1b344eb88460daa265c76512160d5a25ec1b5181512b61048533097a15fa15bc2b70b3912ae1c584d9086210dc18781b4894f170c04986ba853b0a741a8449182f617d424844a380aa0542250c4af087912764d7817b0159125e15d86bd09c21122249c2e3019d0da63b281f103fe1d0c1b4448d83fe02b2243c4b101210d5e217843106ae14a223dc20b1ac511e63c683b685bf0cdc16f4473862a0c4401c809088a30b8c1b3444988461072220c3f5132e31bc49c43198126199a043c087095a12843f78318883f0dcc21a441d85760d9a20bc2e308690b7e16f83d486bf16dc10042b78126004435d854706e20ada04ac3f9012a11241d943318a221882186c3f907650b1e4e382c685e721fc43c87c7058f20c4602428f86b60cec0da41f98a520c341794019820600620ecc241173d066e177836a81270104049828b03b2190c2a7819b0f5a01d4726846f13e22194454419b8082024c14581d9095a190c2a7869903fa2c5c120863b173e108448b8613006a268c0cd8537033d066e26d84ad00822c5c31d854f0c860764049828b03fa09045cf860f0d7a06d41af8421122e07dc0eb833b0272066c4ac40938082076425681f901260b1c2108917051e2564134833103fa2f1c4b585f507162c2a198c6430a9e151c2a487ad06b61ddc375841685e7166420e8528858f07e4210809300820a3c1638613122d0a3e256828f0a6a1eb420f42c78a9e190c0fc842106620b5c02083f301261a641798521058e0c34375819f12b222a432e89ca85e70b5c0fc842101260764020854f05e62562049c1f9095a136c25786bd08de00d43d68bc70716024c1f744178a7e22a2161c9cf13d200520fcc1f9095a18ec334428f87d214d20fcc2c7067e0fa40fc41d988a21aac35681d9095a18ec147844105860cf433482c78a52124a147c4510d5a1aac20b81d9008211d40c9833f060e01cc14782c688a310840ec44418cd20932214c5f5071610da211c30f061a02b2210c62909b6290220fcbc70715107616c835a882f07641488041001507660208917082e07641df828b083a103e104838b03f210dc1af840f036910762568bc70f5a00220ecc04112b2066c20881f70082066c17186eb0812104c46d854f0a8e142c0fe837115be1da40d188410311066e46d8209095a153c0c9849f08de0dcc096819b06761bac3b48618833707640cd8549178d105e0208417083a349c48b83c312b214d43d683e8883b0104470441985c60daa20bc041095a2f1c47084158082349c48b8041078625640e7c38b0a69024e0fc853505ae0ff425686430a9e01042fa843709260d7c0da81cf081e024c20580e513461bac5dc4093873e051c01c8092881f075c0fb440b80821a644d1851f033d0bce45482f3122d0ff604f809d070a0e4a1f8c9a3033e1bac14943ef857606d4187836687d70fe43eb888107f609c46ed85cf05a61cbc66a43e789b210da1f2c4af14b10f8e2be81170d250866257821887c308f455f8d3a806708f401943d3800e0d9a0e0c67310e621ec4f088810f7626ec63f81c11881)))) (q (q (q (ReplayFast.packedGroup 6 0x6a4145838b026a0da445482271cc106a63298e1d1bfd066e1b7862902be10d20c5c1170945057e5598308829f097c1d8413582120e7c22f8249026a05f41eb83db063e0cdc17580ad08fe07ec2b981a8824b089c081c2911be21872076c52d108102e613f8956814f25640208956814319b415d82830c61025e54389a28033006404b836a8033006414889a7001618741f982ef061e108c45488ed0de202840fb89a308f602e4053863707d102e612d84290516379c2e5894d1ce502be32d837f0de203cc2b582470e022014439887f10fa1f5c482878707920f2c0ee82cf05a60b3449c83b30ec2062c223872f09f6090c0a78738814f22a41bf86f112fe0a2c6f381890036014c3de89c713be1f5c43c83a90792293c2bd82150642192407440a18846006404b89a7040a238204bc019067623b404b8333082d025e0538019067623b40818097014210bc21a85f5134e268c6f387f307be196c45486f10525028604b80a7020600642be80a1134602e405786f10c6e00642be8103067623b405380af052218744d185f508660e2c0f5828a815f268c148861d1152081c05740bf8bea0e5c21940b98206006405380970142268c148861d0afa1fcc057c4850515028619d80a114e617d42cd86e909aa120c07980af1152182c16e8dfe815f193c2b589f0812f029c19d8103003223b417788a90de202fc04b80af134e379c31b8428815f268c36b8e12812f0bbc45480bf0cb61bc421180af07e6029c00c833b11da0a4405c89a712fe22f430e809706fe1f2c4e187d913d239cc1e4870105160b4c214856d076502e608180b8817f0bbc45486f10846029c0818019017e11ec1f4825b1bce384c050864f052502fe17788a907e6029c081857d00320a4405c80bf0c3a0dfc68040bf85de22a437884230142193c23d829304b502e64d389a2814f006419d80a705c60ccc53940a7867602e45398209014d02e619d81030846082c19e80a7934e2382023c4db056d00ce1d0804710d60aa415683f70065025e1f982ef199a2cba01fc3e9092500ce05c8350803300cc01f89170ad6025c05380bf00322564171861b076e22a437886370ed2268c14381030a4a22c445b40198cb608e407981430ad60f0c07688a907be0bbc09283930032268c20586371946047c37282c300261b2440387cb13a60eb400685ec824b26d41b586170afa040c57e89a3101e216a05fc033007e245c04b80a707d2124c4ac83c3017e22a41bf80ed0c86392423784db0d7e1aec257866d05b22edc294884308661f4c5d040ed8de20a4c0fb89a2817f0fa417782df0a521412053c56b117a25fc1ee88e10472196c104802916a6029c45486f10e021da4439887f10f21f5c3c387b1100a20c461380fb0a9a17cc22383b307e602fc4ac83b70c320a14342803a817f09bc1fb899707ea07b439980ed1271029e177822e812f245c1458abd13c603f44da8097014e349c1cc87c509b627b465189a3020614942de81f90021025e32d80bf0bfa146c3098096814f238410489b5117a11bc053841712b1029e2cf84db014e024c140866d00460aea01fc6d7007e0a2c019812502be066c48180bf05c2147c487419b8cb601041e289e312ae0b842b585371341057e019828b007e196c12080410bfa032c34f8129948a231a092c65b048201041d08377024a050c1e080530f86274c09485170ad614dc231890e8253196c7318143008215ac4f185371135049632d8241024a1934463412586ee196c12083bf1cc6291415a403f80660a2c020803f0252241c44b890310ee15ac07e82e305c20d5c487846d11520de43788e19024a0a4c5f541298516010411e8129078a03cc1cc87c513da278c4ab82e10ad633dc4d041298082032e4f180ca807f0a2c0208377007e241c44b88770ad603f409288c7078214dc4f8890f033622a2092c0fd0ad601043af801b014a2804454860f0de238645278233048a21cc43c89e1100a20c432884c1054a313a01fc3a10516010464d87c513da00fc0a1812504fe118c65189a0824b0efc1d08c9b0f7a277c02387c313a608f400d86170c9e38445cf8d550c8a12540d585591152205c5818cb70ec20d1402d8a12807f0a2c020803f019715840cf403f93c60a2a019c033007e0e241c5849310a100fe019842b05160904065891712fe22f44ac865b007e2384726865515d61f143e189c703ee27b44e98879134633dc570806114a2153c22583cd136a12bc0f981b5092d00fe17185f5082e07dc299806907720edc0968129065e06d418280ad04e60d9401f40cb851610ac02080cb039a1d7c07c812506c622a4374815f0981073614580cb085606fe1e2824115d61f0c4e98ae10951032e145801b006610ac0df80cb06c61ba409284c111521744569815f06f21bc441681cd0ed1032e02088c70196240a0dfc041033e255c065c503019500ce21585f500660e2c36b8917037e23841e181f71346047c2718237136a0944454837f0de2086c3c983f305760a3c219425187160bbc24883d6846f268c28f84e3023e0f0c32d8239117a25fc30b8d2d024a22a4378821b07ea0fdc11b854d0be632942238251167202dc2ab8775130e1d1430142518a3e13c40ab8afd101d08de1bf851f09c61b944168835101a09bc22789ed02ae0a8442d41bf8716042425640338856) (ReplayFast.packedGroup 6 0x5a200fc007002a006400f875f007a02ac1f687270dae2384699887f10f221f43a688051052134c066c1e30aca03cc2918a39194636d427d84c7134615f422284570d26062c23540ab8032007c3af8727007a007c3af800707da1b5c2eb861d11520064699887d105221e44028873101a1f5c1bf86f10aca22f44bf8007002a134c01780ab0dca138c0f28569089e048c1fa83b2807b06a4003401f800e0fb400a82bb0a220dbc35e844901a2033421b839b0591001e00c828b000e007c077804102da00f40bd83c5019505ee30b865304820bcc699416d8082050c06540ff80821582077c01f000e0a4414580ef0caa0a2c003801f01de394400a814301960aec09a83d3031103be00c85650cb600540ec8617136a008e15d83ef0625007e0d28019002a0a2c003801f004600f432983490c2e074c37881b314ca0f141df866d08a2233201ec19f078a0f3a011c8e1004622a4177841d081a26d2011c65b052219540c1401f802a29140d2828b000e005400c86f10cb622f4120801b0aba007c5e68701173a03bc07f887310fe21e44ac87d7101a1ec44028831038600ac28e84e3043a33040dc86330fce366200fc9c710f2069c2ae89b50e020aec378816c800f0a2c1208015003200f400f891709ba291432985651a66231c43f81e301e21f1c3c38e1900a60634454890302d6001a00fc03d0516005400f828b007a008c12080190016187423a865b0aca0ddc4788c770f9606f2011c0150046007e24d84d50dd2194c28d8241003d008e30e8377004502266d688ed06bd00f61458241002a006401e891703a604cc4548a4506a6231a01ec28b003200f409988a9154209040e9855d0002152a01ec28b04820064005861d0cb600f40d588e108ea1ef44ef81bd156d00f626c865b048200642ae81cd11520bbc1cb8089007a10b4381834111da21fc0bd87b103a332f41ec41cd8032157430e83770cb622f44bf8241003600543788bcd0e02039407780ff10e621e440281cd0ebe1c9c70186cf0ba6175403984d3015613cc39d81690c661fac521845509d1073600a82bb06de0c4a0dec01500321c9c4da851105760dbc70b86b70cd20cc424c841c82db13d445440238482005400c85011346290c03984d3004502ae039851b003214744d1802388ae2e6c09540158032008c00a80ab02da18c40de8e811a6506f600c8023002a02ac0b686310716124c71681bd078634b20dec8e1033e194c0e98ae1026620c44548879138905b63af83ed03da06a40de86d703c6184432985d112fe22f430e87271a661594378837f10e621fc43d814913c21e1c3dd8231048626ec073867508821cbc357816d0ec106f636b88e083530fb41c581a906da23b421181f1086102ae00a802300321a640cf865b01562b8441688370f4207340de88a905de181c0538c2906cd07364ef861304721a640d681850716124c05386e3078609a458e86031cce08fc1a081cd115208a439981d0815700541f680ab03db22a417782068157010400c801507da0dbc0d480230d32067c30e85d10aca078c32d86f10e0221fc3c380e710fa20a443c880510e61a640d681850a4603cc055895d025e156c0ee844b00f607b432f80af0cda18e41fa898683db0dbc314820d0d7a108c2638b1306b507461bf899704d906a61c5810d885e10dc0ff842281130dbc0e640158046006414580150c2602240e881a90219074614886550aca07ba044c613011207b408641a5826622a2086c04111be0f140e9810c8113184c14886550cb60434731872706f226d44548397039a06941b9849c802b0a2c120802300320054463891709ba194c3088dff106221e40e98d3303a2116c4548dd505de0e5c44940158516008c00c8089002a06a424d40158516090400a88e083db194c6ff883110f204cc45481d183a62712099c2ef072e13d41b58431085e072c12e4089851609040e8875f1bfe20dc3e381ab000204cc4548089067213d20d5c28b0c3a002c0d541d18516090434c8041033e005630e800b08ea196c5a087c5138e27b443c8014839b0bbc1cb81a508660dac0e5848c802b3934291855d002906be145861d035711d4726880283370e2c1b44135835610bc4df84308047066c308865300461b5c09a8019122e25fc45e823906921c9c708883110f221646998b91138a0a0c26c838b02121a9c454866d073e06bc17786d90f3e10b4449835b065a2224284419b826a008c0cd86d70032245c4da804b115206f62b2880883570c3c25e842283371b5c25589b4804704d400c819b0516008c0d4cdff106221e469940238516050c0d684dd0046029c15f89b5015b02b416c8450815b0b8c100841f172a02b2011c24106ee326c1df802319f61ef43e18e6313be1d14325822515de06f414d419b8032066c0d4828a833704d400c828b033626d415f80b883370a2c26c8041122e2b8441b87c7173a25641718a310869053e08b814e826b0a440cd875f0c22194c00c8135154205742e8895912fe22f437181ab051634cc439887913c220c46be85eb044e08c4226898f11520bbc36c83df0672122c1eb832b06b623b417b81d0835705745508959026a09046ff8377106e1f1c2c3419b803204d4039815d06de18a40af830906de10bc531839b06de10bc0d28188826b0a440ae807309b2066c3af8aa10e4e)) (q (ReplayFast.packedGroup 6 0x21fc3e380d70232238200cc0030dd60014145861d00230ddc32d80fd149e27bc49b4007884e000a002c28b000a004400c8007037e29140cf4007800600441458005003217d402086eb04822b8402e8769106e06fc2a787c7033e140c00386e90b3a0e5c23288a90c1a15fa00cc0030dd60f1c2ae819f0ed22912008c28b000a0a444da8019014e007c01180210caa17d43f180030b3e14cc01a84db00ea068c0b18011025a0dc2010c003136a0064053801f0bea1bac32d824100421ef43e287c3138e27b43d789d310f21c042a78025115210241cb80bf09220d040e84025901a26d400d81850056167c01a819f1c9a268c205830314a2138c2be844b0235008e00189b50516001400c80a7003e17d4375829115c21da441b854f0f8e00842cf8654804339cc0b088a8803f000c33583c70386238200cc9b50cb6000c1df8b9d06ee339c09c87bd1cc617d42a7859f006a2034181819f1bc6268a003c00309b210c421b825506b1001600285f50ebe0a2c24d861d09ba002c0038475049e17d41b7843708ea068c2cf4007800617d41bb836f048206141c881390f7a153c2ab856713be001c45480bf072e24ec1f98199033e13842e5859d0a4a268a003c24106ee0e443de89df00060fe455c80f518ae0b4c06d81b702ea1e043fb40058516000c24d861d06ee1374005824100361c8c6738a7f08ea21fc3e3893701ca000c39186eb0cb61574701866b0ba2290c01e400380660084003801f07d21b5c00c80030e4e008c2b281e3000a256417183b9004a0e7c11381d5071a04dc4f68ca31345009617183b9022e185c393864f0dae22f44bf80e50a4602143b8882510ae05440a98db5054615f41ea86a2800b006401080230006001c00f80330786078c30b87270c9e1a6436b88bd12fe03cc29184c3020e02144d18771104a054c5018563022e15f401288a905de1b641ad83390d25000e04480330042007c00386d7136a00fc053808b08de22f44bf83e9003202ac21782690dc60f0c261852307e60bbc45486f106fe2bdc383843f00be1f2c3e784e508a6000c116882f13d21e543f38061000a205a044c007003e1b5c04489b480bf0f0c1348af70e0e1f2c3e78b150f2a351a019c007003e030c1f640258aba148c71e88251b261bc45b08ce11b460a4c43f844b0f0e077409785930fca0202010c00707ba007e145801f000e00640118021078a2a4400f802301e200642b281e3000e008411e83c507321f143a4818d02d600cc17180ad035a061400c823d07321f143a48a530aca06344e388790f86274c3de80070de22d844f881c503a63924324808b015617442f78025018100ce00f8019000e008c01083c5079e00ca010c0f103c615940a1805f0c9e1edc43f87c70f0e014c0c6861d02d602c46f682e301660084056c0ad115100862b2864f0f6e21fc3e380530c3a03c40f1878714a60634439801b0de204845bb80e703ba05c41228233018e0082059c001112d00862b2864f0f6e21ec3dd887f0e9a21cc4f0872703c61cac3ab80b309821ba41dc851b022e10940108150816717443538d9501660d3a063c7270c9e179c67c40b193e202c202fc14309361d7c00581e100bd03064f0801b06f205c452b881704c61d9c16a884b018e17e202fc0f103c6159424d8185014e03043e289c70e9221e40c6816b00be02c645482ef015b11b41eb405f81e2078c5298565031a0ddc37889f102e2071432488170ea2148c5ae8c350162017a011c00704b6008c21881f10e8610ba011c25b0045022612d846f021901b64f4882f1ca9007e036800700320a2c00f88e1033e074c4f1819f02fe04cc46688a9077e06ca00fc28b003e278c145801f01fe26d4145801f011202b47284089936a02b4019c9590516001c4da846f006622a4177846d085d00ce4da808b000e326c4e388790f861d143de87d713be00642b2837712fe08f400d86f116061c043248659006609a4130808901d1022e0038613015501b6064828b003201b446388e103a618ac00086e914be14ac46c406d800e022c07e80190aca001c378837901a21d7c327872706ea218c439887904662784090883100da245c44b8a450ba2184405ccd8d089a17aa036c0d10ebe0d8407e87270c9e218c113810306ea21e4418880510e604844f089df0de2362c5218233048a0de400d856500da07d40778651154202e445e85d1054a3632077c60f0c220d52036c43507e6108c03682c1029e059a068c699008211bc09a84dd001601cc3148a6301560c2c18482d90d6d0326003825b0a4204341b088c6818709341b083e90fe610dc17784230392030c06480830c7a0ae205cc4d31bdd02ae15d846f0625028612d836107cd017605c894280470c3c3a1810c803f001c293401598ca1fc2003c01f00460d2430b86530472005400c8727000e159469984bf16a617141c6887310fe21e43ce8857099a13244f687d70f6220c414182f905fa35543738645194a0c9403e86c90d9e1a04426884b10a61d4c3d288170fc20b6c0b88c510796151402e8583055e0aac1d18406800f008c00c8727003e0d2430b86530472001c00a855d096e215c53386750506028426484f511521bc40b2850d190221fc43c85d30f6220c417c83af059a01fc34088130ead008e0038631002a008a044c3f3083900f603984d30112) (ReplayFast.packedGroup 6 0x185c1a4827b05220e2c00c8525007623841e1803f002d00ee1c585f5021201a401d839f04ae0884541404b800a185c1a482830096217c3d08cba802f149422b80510902005c0be86f307b500e608f80030dbe00140c8823904f60a4439086eb0ca6331437d854f0aae019401c8257041e012c33b867101c20162025c11f0a3e0014141804b10aa20340ab40598a3e0d2466286fb0aae205c3fb87e70eba1eac22a82db171213fc40a805b00b21ec417d404b80061b7c00286170692194c1418a270776217a01fc29104be0cd45e080ba8047000c00f838b003217d40028699122e1874005833f11c2008c269803f1152010c025815b02fa038c09f83d6809730841ce8279113209d4174837a8087134c292845714d212e41cf82b3173500fe00186df000a1c84375816507f221cc4ef88810e1a19b422c862304be268c08f8d528047000c1c580050e421bac0c388a90046220462083f3009a051c1eb4023800a000c32988731b21007e45e897f000600642fa80050e421bac329828b04821de443f887910f61f1c3d888310f76007c1a48617075e329466d8a670506064453d82f908ba19dc05a807f05b61e8c3ab401f8516090448b861d03560ddc0a0824e8033007c0028003003209ec5228483000a185c1a4800304f61c8432980431a4a0f14336866b0d96236200cc01f00031b5c00280030e421bac14582410ef2052443f87c700021ae400c4001948a1c84000858d1682165445480d501f2233200fc005000622f44bf87210dd6194c2ae8e0710e621e443d887d110220c43dd8829003e008c11c861714ce06443238d0d194a0e3c141854d099222a43678677185e2ec41f9803f11c2148c41c8d97045500fe26c822e8047000c00f838b000a194c39086eb1c0e21f44148879100a21cc440880d117a25fc48b861d001600a4269803f11c205144d1845704ee30841cf841b0c46071c33680230b9e22a201fc91707161364084819b07ce01bc0ad402980061b7c43d87bb10f220c4439888113c2001439086eb0ca619cc2e886111c2231fc4dd86a30d421c3c259401f800a194c00187210dd6381c43c883110fe1f1c1458dff0cd6268c0098043003e3942009c4570516090448b81ab09a6004a012c6170c2200660948916802713f4521812b00e62e6a002c0190026136c01281430082000c375865b000a00a42b583f10e0200d42928a8110e61b6c3b481b51102137430e8301084215f416b866d032a22a2014c01309b600940a18041000a000c0e785f50716029c36f802907da105401f84af006a268c205811f0096094c2be885b102a203c3a687d3105e2ae4454805d01a60eaa02ec5f507e60ffc20084910a1602da025c01300820c641da83a50c3e086201fc2390026136c32d800313ce2c7433683410d7610cc25380930f5a075c27c859c80530dbc2144025808223840098005007e103c02083ed005208e402588a9035a061400186eb0cb615ac316876916a621cc43f88790fae1ec44188c2719b617cc2228025014e14cc25782670c3100fe009803d8b3e024c2e340338dee0b92016c88113be17341f18ab880571cdc4d9877f02ee0372010c3a1094100663188004802700143188019033e0084009856500061bac3b4872314fe21f441488791062010417389a303c6196c29180f3029a36d4367857d095e115c686869302b20a9c08b85a48027010430e80030dbe1c8c0108a7f10fa20a443c880510fe1e1c439888110f6159400c819f03c61bac32d81ad030a148c079814d025e092c2a88e310226004c2ad86cf00fa01ec26889c90ff61fe4399874b04620b44135402180420a44002800307161c8c375865b008200640cf8e0710e621e443e880d100a20c44148ae1028a12bc4d184570056029c3768c21073e106c12b82870476137c45b402b8082000c010865b0e461bac703887910622b844028019033e21cc406887d105205144d184af0a4600142ae8e311102277c11c8c2508960a441c583a107861b7c21e86df035a0614454837f07d50086002800307161c8c375865b008200640cf81ad030a137430e86df0aba148c703821710e621fc43c887d13461f5c44088051052044c718802113ca1444610839f044e309430284450c46115c33680a30b9e1274454402180820e2c1b7800b0c3a17443148021005634240be83d7135e01c40af402b8c520e2c020839f1a0a1c4c61082231505008e21b842f03fe0662010c0030dbe1bac32d88a906fe0fe435780631bb603143988243089603dc02b80790059006600286310082006405381190005006600c8005035a06140118020804b0254001402380061c8c2b286eb0dfe21e4418865b008200a411c85f30a9a2d4c43f87b1184e21cc3eb8447061a0232010c00509ba0dbc00180410cd6268c521862900e6298c54a8d090d0a2ed200cc041000600141c584d902120e7c32d86eb0e4600641f68e0710e621e44188ae1095e084c4d180ed08ae21c200cc0030e461bac32d8041052205741b784bb0c3a01347038873110218a40398aa502be00ba002c0030516001432d86eb0032126c07f819f0046035a00cc0030dd6196c0028019052200840cf850f0047271c43c8a4e8043000c4da828b000a006401086eb00460044053402391b60bd420481888043000c5af887f0f8e2e74053800316be))) (q (q (ReplayFast.packedGroup 6 0x1f5c090849b004a187201dc56b00061bdc00086d707da09341f4861d06c200c4380887313be1f5c4c2827104be0b2c3548083062201ac0388486806300043218030804b0de400186f700020fe42d482710642009201cc4db0d761afc3368bb7095d00c6126836107d21fcc0e48436805f1cbc39a87e70a7a0e1a015c9b3102e2832014c0010006174433989bb06f9009610a80e880470eb41d383830295005e5bb816f024d004e001805313de1a42008c08f162d001600180050dd61c8c00884dd07da241c44b88c70c9e0a2c7038523052e03e400d887310fe21ec55b8cf9107222043a687bb048a08cc2f3844709ca139c0c08235136626041a3831d18f5004600280110dae126c145801b0c9e1b5c00187230dd611f47038523052e03e4439887f10f221ec55b8cf9107222043a688310f76179c21c844709ca139c6348181046a367c4e681e90e190046001800106c21c8c375800512fe22f430e800b11c2157436f82170a46268c00b864f0022381c439887d08ae2204414811300260a2c1f484b501ca10dc08288390d361462009c8e10c9e381c43e882919ea148c2ae8879100a38c443d87bb106221cc4ef88bd12fe39341bb86270ab631f4009831b1399005e45e800312fe0014470861d042e268c00083610ebe005c288802305160fa425a824d13ca34143608c2104fa00c408780df12462d640e581d70859008e3af800511c2187445e897f1c9a0784011855d000a2384291861d06ee30d40018723000222f44bf80d90dd61f7c72683890dbe002c67c895d0c921964400880b0f8e04740d782330bbe327c01540238aba148c1bb8c3500061b7c39186eb004608cc2f485e11c0e38f4439887f10f21f2c3b88825110a150c08e88050eaa356c39781e70e8e262c4bb40238a46000c36f855d0e461bac55b86f50c9217743e5888500460ffc4bb40178ebe001447085230aba002c30e800300020d8439186eb0c52005c14583e9096a093468286c101ca1c4c245806b01060c4432181fd0cc6381c71e809110f222140ce8197034220140268b0c802f17443af800511c2148c001861d0dbe22f44bf87230dd639340f08377002e19ec33c802319f2257432c8801003e282c2a184e506b9008e2ae852306ee30d400186df0e461bac223801f046617a470388731416150c35a401f8a46157439186eb0f7e1bd43b88825110a06044fc401780061bac39183770026174429182170dbe007c67c895d0c92196440080171102150c387835c803f000c375872306ee004c2ae8523186a174410b86df088e005c11985e91c0e38f443988790ee220944428543100a1d54386872f05fd005e2ae8523186a17441ca8ab718ca1f1432487f113da31f2009c523002633e44ae85e50fa9004e2f385e3156d001600180010286002414586eb0e46001426e8917120e225c327855d1c0e21cc43c887b10fa00945228881100a20c43dd8829022a19cc2d78c4118fe384435185b1181e356c2dc4005800a2914002849b0c221744327800106c2000c39186eb0aba381c5b38879009220c40e081251c210016002861d00020d8400184d30136044405081050422268a002c61d117a0014008c5d100061c8c37580010c9e18440e08e06800b01cc0008009051618741bb855d06c2000c391875f060e18a4531821f0cd62f6404d8a23108e290c43f853b0f8e161c26c40018022005c002865300061bac390877910e621fc43c887b10fa22043d887a110621eec41480130982000411c83490c2e340c6138647194a336c14182f9195a11742f984c70cda19dc22286b104be0aac0228055032211c416d851b06c61e942b28c2f0455000600280030e421bac0088001134e0d8c00f400180020042009c0030dd60014390877910f61eec43c883110e622044f080110ca619cc2e886110db62b840a487b918fe17ec6ff8d1908760d0c2f5834b05e20a2c247878907da30bc4d3401180061bac00280170e421de443d87bb10f220c443f87b110e622f44bf8653002208e41a486170322340c61383af194a0a0c17c845d0a9a19dc16d87a70f521ccc3fe809908ee05cc3c584ce8023005c00186eb000a1c843bc8873110222f44bf89170c3a1b7c00980110516008c269802911c218dc4d1802f115200e41ef83f3147500e637583d10e1900be079856b00061bac00287210ef221fc3c388730fae21e41fc80bd015e05e4121844b00ae1cfa014c4d3041214cc03980670a76211c22f82c48047000c36f86eb000a1c843bc8873110217440a487b91882150c118824306960c8a009c61d122e000c3758005002e1c843bc887d105221e4402887f0e9a1f1c45e897f0cd600a44d184d3019a004c01788e08033147c2718003165e340414c8b0f0f96162c22a85d3139e1f9c6508816802f000c00286eb0e42006400b89a706c6007c13d863e803f0fb41458241029218fa00bc8bd12fe000c002801f0046064445480170c3638b200bc0030032007c011829112fe22f40028191115200ec4708617069208e413d838b0bea1c843758653002e268c1e1804b0cee19c401f839f007221cc43f8879101a1e84402885b0c0632ec193403f823e0f0c36f88bd12fe1c8437580e51842083c02c887310fe21e440687a1100a216c3018326807714cc01d40178742007c4bf88bd000a000c01181911152) (ReplayFast.packedGroup 6 0xc39186eb0c1e184c22b81590c920a22008c00700061c8c3758e490032381a006c00d000205fa006c0070aba000c37587230dfe21cc44089df12fe001445e866b1346000412d800911c20a444ac83c30032002c00686130029002e34c80070aba000c37587230dfe21fc439852310fa20a400283c303621b7c43c88051c621d3444089df13d200445f88c2d09f61b4c225899300160ffc0a5822d127d004634c80070aba000c37587230dfe21fc3e385c910e6148c43e8829000a0f0c0d886df10f220147188831110227844ef89e90cd60a4407b8011001628a465285e109da042c019802f00250066003887f10e600244708523000621f441480050786157439181b10dbe21e44028e3110f61eec41889df117a25fc4da8e490c2e1a3c1d7838f194a26a449f8022802f001c00187230dd619646df401580061b7c000825b130a004e01088a8802303ac07b80030dbe001c29180050aba1c8c375811300221754116838100161e3c4178bbe802303ac07b86590c92001c291855d00061c8c3758d9713661604115400b8f3a1f2c1e180030dbe001c0008d8f053a0072004c009000b00140034009800200241458abd000e157400187230dd619ac37f89a3148621fc3e38c9b12b2314c09888a916ee039407e84d902c5001e00589a70016005424d80010006001c00880130dae04f432786eb149e21cc390801b118e0a4c4c6890e80271b5c12d85f502fe004c6ea88c6802b0044000800b0dae04f40208007077e0f1406583e48023000400586d7027a000c05288a906f21bdc500860f0036004424d864f0d2221cc43c89e1024220c400a80fd0ad617f411984c10ba217ec05c40158006002c008849b0e42000436b813d0036029445483790d2221cc3eb8881037621ec3dd89e10c9e280430780a102fe225c48180291489004600080030016029445486d7027a1bdc0a18041000e0efc11e80cb04b605fc09d8721001f0524522400b8022001c00180010dd6005430e891700160d8423a83e9006212d412680e5002e003c2b588a90e0221cc43f87d70f0e09c41658083062201dc2588037031e02440ed809f013a0e1421640178056005600888e1000e000414883c31a4e25641f484ca80230004004828b117a25fc00a861d122e006407e80111152005c01e875e802f000c1fc837700361c8432786910d5e21cc43f87d711021f1c13883fb068e005a008c0010021006600080150142245a00ac00100120a2c1048143000e394401a817e800f000400a80090516000c00380a511520de437b801909361c843278d910fbe21cc43f80a102fe277c3eb888102421f1c44b8027120500660008003000e005405288a900120a2c1bc80410412050c11e80cb13e6096c0bf89c7086e0d5c43c834107e61a4414f8a44800f000400a800700230824101400780020064003817f12b1001e00080030032096c00a80091152009455e828b06f21bdc4bf820907f2131407a80070f7a1f0c4e382cb13be1f5c4e988791572018434889b508de10cc01c87010c86101402783150a72004201cc8a900020054004828b0006009455e84c5138e21e434889b50a9e167a00cc001002a00244548025051608240a1801912b200d6065846f0326104420985330806011a00cc001002a0024145897f003100964bf8001002a0024145861d122e028400cc0fd171a15ac3de89f10fae192432c8024802b000400a80190bea080a00cc0010006005412d85f50032004c0bf86d7027a01044548949006a27cc4e388790d22067c053827f08c607ac4d040358dae04f4001849b118e13dc20c402d80061bac390864f0df621fc43c87c7106239ac1ca40198032256400a800104b6132a00cc0150bea000410188e1000600542fa800111520fe41bf8019005a024c0fe84db0b8615d404b401991c2000c4da80190e421064145402d915200d4001800108de136c01c86bf108612bc3e98bac803300d445e897f11c2000c37586311c921c846728019134600b401d8873140d00661bf800307f2138c00c829902aa2c3a01dc631006a185c00187211c920dfc1fc86df12fe238400a85f5005a149441688550b3a0ac41d784c70f9a0d344c94035802a00ae2fa800104b6245c009c361086d003e1d0856b00061bac000846d122e23841b0801305161ecc16b8031001e14a43af80a90df601344d1887311023104021401391c2245c00186eb0026014c3af89c710f2293c32185c6802b000400a846d10ca0d5c1768202802b000c454803b0ad600fc145801b01fa278c19489f1030a06b40cf87bd0f8a1f0c32186490cb227844f689d3194600541b186e90c1e130407d85d11d061394273802a802b000c0d68185047a00044da89a308de00d426d85d10c261aec5ab8e830cda139400a403f915215ac01d80030dee000436b83dd07d201141498701134621cc01f802d93be00041ee8003139600d431887210059011600086d700060fa4454803b0c86192432c8e4908de14d41fe8959008a1f6c41e8038808b000436b83dd12fe000c1f4853512b201144008ca3134615ac079878303ba0dfc1fc846f0dee09c41e582cb02e211cc39b84d7103e1aec2c780350cda077a022c37f00060fe436f86f70002277c3eb8b03130a0984074403f8996256201dc56b00760a2c07e89eb13e21ef432786490cb2)) (q (ReplayFast.packedGroup 4 0x1894291840d01f20f143df8ab711521bd40c281ad002e192423687cb104a221400f870b0b0a16044d08817139216ec0ed800d014e10243a7400d93160994435400b800a002436b813d047a0104003855d00061c8c37580cb0016067c14a864f182a381c036844510e621e442b883115a6130410988d90a561b2c22b866d1bbe119a005c0090dae04f400284d900160efc007894b0019003e0018009000a000436b813d047a0104003855d0e4614544548a7d0cd621fc3e38b7701ca003c4d0852f15bd003e00280090dae04f411e8003000e1c8c375800e801b001400486d7027a08f400180070aba1c8c37580a71146193c30b806d148a20ec42b8885022a096463f400b8006002426c800500021b5c09e823d000e1574391854b1152040428a8199010e039401683170f81002600480070aba000c39186eb00022384291800d01e6005c00586990dfe110c43f8879104a1e1c402824b025e13ec05a84d10ffe1d74225808080170024470800700061c8c00680f30aba002c00b8523117a25fc00286eb000226d4724840d0c2e20e4042828b0d8a1394412888507d2044c0f280cf1b3e321a005c00911c2001c0018723001a03cc2ae81e308c2268c45e897f000a00044ac83c3057a0a2c1f480110d32002c002800701e6005c0f185230aba) (ReplayFast.packedGroup 0 0x3000e000437587230aba001400480410dae04f400d823d0016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264376 : (runProg 6 (evenMask 217) (s2264376,get4 s2264376 0) p2264376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h30 h32 h42 h50 h60 h62 h92 h96 h100 h122 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3707,(R u1 Z5 1),(R u1 Z5 1)⟩,Z799,Z1572,Z2639⟩,⟨⟨(R Z270 u5 5),Z3880,(R Z270 u5 5),(R Z270 u5 5)⟩,Z954,(R u101 Z1895 101),Z2832⟩,⟨⟨Z467,Z3981,Z467,Z467⟩,Z1105,Z2193,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z637,(R Z4098 u60 60),Z637,Z637⟩,(R u57 Z1250 57),Z2385,Z3449⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z843 65),Z1594,Z2682⟩,⟨⟨(R u71 Z322 71),Z3904,(R u71 Z322 71),(R u71 Z322 71)⟩,Z986,(R u101 Z1933 101),Z2880⟩,⟨⟨Z509,Z4003,Z509,Z509⟩,(R u7 Z1141 7),Z2230,(R u62 Z3266 62)⟩,⟨⟨Z696,Z4143,Z696,Z696⟩,Z1341,Z2427,Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3791,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u50 Z882 50),(R u101 (R u65 Z1692 65) 101),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z361 71),Z3937,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1017 u92 92),(R u101 (R u71 Z1997 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z545,Z4029,Z545,Z545⟩,Z1182,(R u37 Z2291 37),Z3333⟩,⟨(R u7 Z725 7),Z1397,Z2465,Z3566⟩⟩,⟨⟨⟨Z178,Z3833,Z178,Z178⟩,Z919,(R u100 Z1854 100),Z2783⟩,⟨⟨(R u65 Z424 65),(R Z3957 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1054,Z2057,(R u57 Z3013 57)⟩,⟨⟨(R Z593 u92 92),Z4055,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u96 Z1219 96),(R u62 Z2343 62),Z3384⟩,⟨Z769,(R u96 Z1528 96),(R u50 Z2551 50),Z3612⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3713,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 Z803 96),(R u96 Z1580 96),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,Z964,(R u101 Z1901 101),Z2839⟩,⟨⟨Z478,Z3986,Z478,Z478⟩,Z1119,Z2203,Z3231⟩,⟨⟨Z652,Z4117,Z652,Z652⟩,Z1288,Z2392,Z3467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,Z865,Z1605,(R u100 Z2692 100)⟩,⟨⟨(R u71 Z331 71),Z3908,(R u71 Z331 71),(R u71 Z331 71)⟩,Z992,(R u101 Z1937 101),Z2885⟩,⟨⟨Z522,Z4012,Z522,Z522⟩,(R u7 Z1148 7),Z2256,(R (R Z3289 u32 32) u60 60)⟩,⟨⟨Z701,Z4149,Z701,Z701⟩,Z1363,Z2435,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z892,(R u50 Z1731 50),(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨(R u71 Z365 71),Z3941,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1022 u92 92),Z2025,(R u57 Z2923 57)⟩,⟨⟨Z549,Z4034,Z549,Z549⟩,Z1195,(R u101 Z2311 101),Z3337⟩,⟨(R u71 Z739 71),(R Z1469 u30 30),(R Z2484 u128 128),Z3572⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3841,(R u100 Z182 100),(R u100 Z182 100)⟩,Z926,(R u100 Z1866 100),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z443,Z3962,Z443,Z443⟩,Z1067,(R u57 Z2076 57),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z598 u92 92),Z4061,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1223 96),(R u42 Z2347 42),Z3390⟩,⟨(R Z779 u32 32),(R u96 Z1537 96),(R u50 Z2560 50),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z814 1),(R u96 Z1584 96),(R u50 Z2648 50)⟩,⟨⟨(R Z295 u69 69),Z3895,(R Z295 u69 69),(R Z295 u69 69)⟩,Z970,(R u37 Z1907 37),Z2850⟩,⟨⟨(R Z489 u106 106),Z3992,(R Z489 u106 106),(R Z489 u106 106)⟩,Z1124,(R Z2218 u105 105),Z3235⟩,⟨⟨Z679,Z4123,Z679,Z679⟩,(R (R Z1310 u30 30) u58 58),Z2406,Z3479⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u50 Z871 50),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z335 7),Z3925,(R u7 Z335 7),(R u7 Z335 7)⟩,Z997,(R u101 Z1941 101),Z2897⟩,⟨⟨Z529,Z4017,Z529,Z529⟩,(R u71 Z1163 71),(R u100 Z2266 100),Z3321⟩,⟨⟨(R u7 Z710 7),(R Z4159 u60 60),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1367,Z2444,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z904,Z1765,(R u50 Z2765 50)⟩,⟨⟨(R u71 Z369 71),Z3946,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1030,(R Z2034 u36 36),(R u57 Z2927 57)⟩,⟨⟨Z568,Z4042,Z568,Z568⟩,(R Z1206 u32 32),(R u42 Z2330 42),Z3352⟩,⟨(R u71 Z746 71),Z1487,(R u57 (R u50 Z2490 50) 57),Z3578⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3868,(R u100 Z186 100),(R u100 Z186 100)⟩,Z938,(R u100 Z1870 100),Z2808⟩,⟨⟨Z452,Z3970,Z452,Z452⟩,Z1077,(R u42 Z2135 42),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z609,Z4088,Z609,Z609⟩,Z1227,Z2370,Z3433⟩,⟨(R u96 Z787 96),(R Z1551 u126 126),(R (R u50 Z2566 50) u58 58),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z828 1),(R u96 Z1589 96),Z2678⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3900,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z977,(R u37 Z1912 37),Z2859⟩,⟨⟨Z496,Z3998,Z496,Z496⟩,Z1128,(R (R Z2222 u105 105) u123 123),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z685,(R Z4127 u60 60),Z685,Z685⟩,(R (R Z1314 u30 30) u58 58),Z2414,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u50 Z877 50),(R u37 (R u1 Z1666 1) 37),Z2722⟩,⟨⟨(R u7 Z340 7),Z3931,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1003,(R u37 (R u7 Z1971 7) 37),Z2908⟩,⟨⟨Z538,Z4023,Z538,Z538⟩,(R u71 Z1171 71),Z2276,Z3325⟩,⟨⟨(R u7 Z719 7),(R Z4166 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2460,Z3550⟩⟩,⟨⟨⟨Z155,Z3828,Z155,Z155⟩,(R Z914 u114 114),Z1817,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u1 Z389 1),Z3952,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1047 u5 5),Z2052,(R (R u122 (R (R Z2998 u106 106) u114 114) 122) u126 126)⟩,⟨⟨Z572,(R Z4047 u60 60),Z572,Z572⟩,Z1212,(R u62 Z2339 62),Z3373⟩,⟨Z754,(R Z1497 u125 125),(R u57 Z2503 57),Z3591⟩⟩,⟨⟨⟨Z259,Z3876,Z259,Z259⟩,Z947,(R u101 Z1889 101),Z2817⟩,⟨⟨(R u42 Z456 42),Z3976,(R u42 Z456 42),(R u42 Z456 42)⟩,(R Z1098 u30 30),(R (R u42 Z2142 42) u58 58),(R u57 Z3123 57)⟩,⟨⟨(R Z625 u5 5),Z4094,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u57 Z1242 57),(R (R Z2380 u106 106) u126 126),Z3439⟩,⟨(R u96 Z794 96),Z1566,Z2616,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3708,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u96 Z800 96),(R Z1574 u32 32),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z271 u5 5),Z3881,(R Z271 u5 5),(R Z271 u5 5)⟩,Z956,(R u101 Z1896 101),Z2833⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,Z1106,Z2194,(R u62 (R (R Z3184 u30 30) u58 58) 62)⟩,⟨⟨Z641,Z4101,Z641,Z641⟩,(R u57 Z1251 57),Z2386,Z3451⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z849 65),Z1595,(R u100 Z2683 100)⟩,⟨⟨(R u71 Z327 71),Z3905,(R u71 Z327 71),(R u71 Z327 71)⟩,Z987,(R u101 Z1934 101),Z2881⟩,⟨⟨Z512,Z4007,Z512,Z512⟩,(R u7 Z1143 7),(R u42 Z2236 42),(R u62 Z3267 62)⟩,⟨⟨Z697,(R Z4144 u60 60),Z697,Z697⟩,Z1346,Z2430,Z3517⟩⟩,⟨⟨⟨Z87,Z3792,Z87,Z87⟩,(R u50 Z883 50),(R u101 (R u65 Z1698 65) 101),Z2753⟩,⟨⟨(R u71 Z362 71),Z3938,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1018 u92 92),(R u101 (R u71 Z1999 71) 101),(R u57 Z2920 57)⟩,⟨⟨Z546,Z4030,Z546,Z546⟩,Z1186,(R u37 Z2294 37),Z3334⟩,⟨Z728,Z1402,Z2468,Z3568⟩⟩,⟨⟨⟨Z179,Z3835,Z179,Z179⟩,Z921,(R u100 Z1862 100),Z2795⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3959,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1056,(R u57 (R u42 Z2067 42) 57),(R u57 Z3014 57)⟩,⟨⟨(R Z595 u92 92),Z4057,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1220,Z2344,Z3385⟩,⟨Z771,(R u96 Z1529 96),(R u50 Z2553 50),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3715,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u96 Z804 96),(R u96 Z1581 96),(R Z2645 u123 123)⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,Z966,(R u101 (R Z1904 u69 69) 101),Z2841⟩,⟨⟨Z480,Z3988,Z480,Z480⟩,Z1120,Z2205,Z3232⟩,⟨⟨Z654,Z4118,Z654,Z654⟩,Z1291,Z2394,Z3469⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,Z866,(R u96 Z1634 96),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z332 71),Z3918,(R u71 Z332 71),(R u71 Z332 71)⟩,Z993,(R u101 Z1938 101),Z2886⟩,⟨⟨Z523,Z4013,Z523,Z523⟩,(R u7 Z1149 7),(R u100 Z2257 100),Z3317⟩,⟨⟨Z702,(R Z4150 u60 60),Z702,Z702⟩,Z1364,Z2437,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3820,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z895,(R u50 (R u42 Z1732 42) 50),(R u50 Z2760 50)⟩,⟨⟨(R u71 Z366 71),Z3942,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,Z2026,(R u57 Z2924 57)⟩,⟨⟨Z552,Z4036,Z552,Z552⟩,Z1198,(R u101 Z2317 101),Z3338⟩,⟨(R u71 Z740 71),(R Z1470 u30 30),(R Z2485 u128 128),Z3574⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3854,(R u100 Z183 100),(R u100 Z183 100)⟩,Z928,(R u100 Z1867 100),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u42 Z444 42),Z3963,(R u42 Z444 42),(R u42 Z444 42)⟩,(R Z1072 u69 69),(R u42 Z2124 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z599,(R Z4062 u60 60),Z599,Z599⟩,Z1224,(R u62 (R u42 Z2348 42) 62),Z3401⟩,⟨(R Z782 u32 32),(R u96 Z1538 96),(R (R u50 Z2562 50) u58 58),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3722,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z817 1),(R u96 Z1585 96),(R u50 Z2651 50)⟩,⟨⟨(R Z296 u69 69),Z3896,(R Z296 u69 69),(R Z296 u69 69)⟩,Z971,(R u37 Z1909 37),Z2855⟩,⟨⟨(R Z491 u106 106),Z3994,(R Z491 u106 106),(R Z491 u106 106)⟩,Z1125,(R (R Z2219 u105 105) u123 123),Z3236⟩,⟨⟨Z680,Z4124,Z680,Z680⟩,(R (R Z1311 u30 30) u58 58),Z2408,Z3483⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u50 Z873 50),(R (R u96 Z1656 96) u128 128),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z337 7),Z3926,(R u7 Z337 7),(R u7 Z337 7)⟩,Z999,Z1957,Z2904⟩,⟨⟨Z531,Z4018,Z531,Z531⟩,(R u71 Z1165 71),(R u100 Z2267 100),Z3322⟩,⟨⟨(R u7 Z713 7),Z4161,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1384,Z2456,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z907,(R Z1787 u36 36),(R u50 Z2766 50)⟩,⟨⟨(R u71 Z370 71),Z3947,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,(R u100 Z2048 100),(R u57 Z2928 57)⟩,⟨⟨Z569,Z4043,Z569,Z569⟩,(R Z1208 u32 32),(R u62 Z2332 62),Z3353⟩,⟨(R u71 Z748 71),(R Z1494 u89 89),(R u57 (R u50 Z2493 50) 57),Z3579⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3873,(R u100 Z187 100),(R u100 Z187 100)⟩,Z940,(R u37 Z1883 37),Z2811⟩,⟨⟨(R u42 Z453 42),Z3972,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1080,(R (R u42 Z2138 42) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z612,Z4089,Z612,Z612⟩,(R u96 Z1228 96),(R (R Z2376 u106 106) u126 126),Z3434⟩,⟨Z788,Z1553,(R (R u50 Z2567 50) u58 58),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z830 1),Z1590,(R u100 Z2679 100)⟩,⟨⟨(R u71 Z319 71),Z3901,(R u71 Z319 71),(R u71 Z319 71)⟩,Z979,(R u37 Z1913 37),Z2863⟩,⟨⟨Z497,Z3999,Z497,Z497⟩,(R u7 Z1135 7),Z2223,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z688,Z4131,Z688,Z688⟩,(R u122 Z1332 122),Z2415,Z3508⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,Z878,(R u37 (R u1 Z1672 1) 37),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z341 7),Z3932,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1006,(R u37 (R u7 Z1973 7) 37),(R Z2909 u128 128)⟩,⟨⟨Z540,Z4024,Z540,Z540⟩,(R u71 Z1172 71),(R u37 Z2278 37),Z3327⟩,⟨(R u7 Z720 7),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2461,Z3559⟩⟩,⟨⟨⟨Z158,Z3829,Z158,Z158⟩,(R Z915 u114 114),(R u100 Z1849 100),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u1 Z398 1),Z3953,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1049 u5 5),(R u100 Z2054 100),(R u57 Z3010 57)⟩,⟨⟨Z573,Z4049,Z573,Z573⟩,(R u96 Z1213 96),(R u42 Z2340 42),Z3375⟩,⟨Z758,(R (R Z1498 u89 89) u125 125),(R u50 Z2544 50),Z3593⟩⟩,⟨⟨⟨Z261,Z3877,Z261,Z261⟩,Z948,(R u101 Z1890 101),Z2824⟩,⟨⟨(R u42 Z458 42),(R Z3977 u60 60),(R u42 Z458 42),(R u42 Z458 42)⟩,Z1099,(R (R u42 Z2143 42) u58 58),(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,(R u57 Z1244 57),(R (R Z2381 u106 106) u126 126),Z3443⟩,⟨Z795,Z1568,Z2618,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3710,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u96 Z801 96),(R Z1577 u32 32),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z284,Z3882,Z284,Z284⟩,Z958,(R u101 Z1898 101),Z2834⟩,⟨⟨Z472,Z3983,Z472,Z472⟩,Z1107,Z2195,Z3211⟩,⟨⟨Z644,Z4102,Z644,Z644⟩,(R u57 Z1253 57),Z2388,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z859 u89 89) u113 113),Z1597,(R u100 Z2690 100)⟩,⟨⟨(R u71 Z328 71),Z3906,(R u71 Z328 71),(R u71 Z328 71)⟩,Z988,(R u101 Z1935 101),Z2882⟩,⟨⟨Z515,Z4009,Z515,Z515⟩,(R u7 Z1145 7),(R u100 Z2254 100),Z3272⟩,⟨⟨Z699,Z4146,Z699,Z699⟩,Z1347,Z2432,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u50 Z884 50),Z1712,(R u50 Z2754 50)⟩,⟨⟨(R u71 Z363 71),Z3939,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1020 u92 92),(R u101 (R u71 Z2000 71) 101),(R u57 Z2921 57)⟩,⟨⟨Z547,(R Z4031 u60 60),Z547,Z547⟩,Z1189,Z2299,Z3335⟩,⟨(R u71 Z733 71),Z1408,Z2479,Z3569⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3837,(R u100 Z180 100),(R u100 Z180 100)⟩,Z922,(R u100 Z1863 100),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z440,Z3960,Z440,Z440⟩,Z1058,(R u57 (R u42 Z2070 42) 57),(R u57 Z3015 57)⟩,⟨⟨(R Z596 u92 92),Z4058,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1221,(R u62 Z2345 62),Z3386⟩,⟨Z773,Z1531,(R u50 Z2554 50),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,Z806,(R u96 Z1582 96),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z290,Z3888,Z290,Z290⟩,Z968,Z1905,Z2843⟩,⟨⟨Z483,Z3989,Z483,Z483⟩,Z1121,Z2214,Z3233⟩,⟨⟨(R Z675 u30 30),Z4119,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1296,Z2401,Z3472⟩⟩,⟨⟨⟨Z61,Z3775,Z61,Z61⟩,(R u50 Z868 50),(R u96 (R Z1653 u92 92) 96),(R Z2695 u114 114)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3923,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z994,(R u101 Z1939 101),Z2889⟩,⟨⟨Z525,(R Z4014 u60 60),Z525,Z525⟩,(R u71 Z1158 71),(R u100 Z2258 100),Z3318⟩,⟨⟨Z704,Z4152,Z704,Z704⟩,Z1365,Z2439,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z901,(R u100 Z1751 100),(R u62 Z2762 62)⟩,⟨⟨(R u71 Z367 71),Z3943,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1025,Z2031,(R u57 Z2925 57)⟩,⟨⟨Z558,Z4037,Z558,Z558⟩,Z1201,(R (R Z2325 u105 105) u125 125),Z3339⟩,⟨(R u71 Z742 71),(R Z1472 u30 30),(R Z2486 u128 128),Z3575⟩⟩,⟨⟨⟨Z184,Z3861,Z184,Z184⟩,Z932,(R u100 Z1868 100),Z2806⟩,⟨⟨(R u42 Z447 42),Z3964,(R u42 Z447 42),(R u42 Z447 42)⟩,(R Z1075 u69 69),(R u42 Z2126 42),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z602,Z4064,Z602,Z602⟩,(R u96 Z1225 96),(R u62 Z2349 62),Z3430⟩,⟨(R Z783 u32 32),(R u96 Z1540 96),(R (R u50 Z2563 50) u58 58),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3724,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z823 1),(R u96 Z1586 96),Z2654⟩,⟨⟨(R Z298 u69 69),Z3898,(R Z298 u69 69),(R Z298 u69 69)⟩,Z974,(R u37 Z1910 37),Z2856⟩,⟨⟨(R Z492 u106 106),Z3995,(R Z492 u106 106),(R Z492 u106 106)⟩,Z1126,(R (R Z2220 u105 105) u123 123),Z3237⟩,⟨⟨Z682,Z4125,Z682,Z682⟩,(R Z1312 u58 58),Z2409,Z3486⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3782,(R u65 Z65 65),(R u65 Z65 65)⟩,Z875,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z338 7),Z3929,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1000,Z1958,(R Z2906 u128 128)⟩,⟨⟨Z532,Z4020,Z532,Z532⟩,(R u71 Z1167 71),Z2268,Z3323⟩,⟨⟨(R u7 Z714 7),(R Z4162 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1388 u89 89) u92 92),Z2457,Z3546⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,(R Z912 u114 114),(R Z1788 u36 36),(R u62 Z2767 62)⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,Z1034,(R u100 Z2049 100),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z570,Z4045,Z570,Z570⟩,Z1209,Z2333,Z3359⟩,⟨(R u71 Z749 71),(R (R Z1495 u89 89) u125 125),(R u57 (R u50 Z2497 50) 57),Z3583⟩⟩,⟨⟨⟨Z188,Z3874,Z188,Z188⟩,Z944,(R u37 Z1885 37),Z2813⟩,⟨⟨Z454,Z3973,Z454,Z454⟩,Z1083,(R (R u42 Z2140 42) u58 58),(R u57 Z3117 57)⟩,⟨⟨(R Z621 u5 5),Z4090,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1231,(R (R Z2378 u106 106) u126 126),Z3436⟩,⟨(R u96 Z790 96),Z1564,Z2594,Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z833,Z1591,Z2680⟩,⟨⟨(R u71 Z320 71),Z3902,(R u71 Z320 71),(R u71 Z320 71)⟩,Z980,(R u37 Z1915 37),Z2869⟩,⟨⟨Z499,Z4000,Z499,Z499⟩,(R u7 Z1137 7),(R u42 Z2224 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z689,Z4140,Z689,Z689⟩,(R u122 Z1334 122),Z2418,Z3509⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u50 Z879 50),(R u37 (R u1 Z1677 1) 37),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z343 7),(R Z3933 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1008,(R u37 (R u7 Z1974 7) 37),(R Z2910 u128 128)⟩,⟨⟨Z541,Z4026,Z541,Z541⟩,(R u71 Z1174 71),(R u37 Z2281 37),Z3328⟩,⟨(R u7 Z722 7),(R (R Z1392 u92 92) u123 123),Z2462,Z3563⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3830,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z916 u114 114),(R u100 Z1850 100),(R u50 Z2772 50)⟩,⟨⟨Z410,Z3955,Z410,Z410⟩,Z1050,(R u100 Z2055 100),(R u57 Z3011 57)⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,Z1215,(R u62 (R u42 Z2341 42) 62),Z3380⟩,⟨Z759,(R (R Z1499 u89 89) u125 125),(R u50 Z2547 50),Z3596⟩⟩,⟨⟨⟨Z264,Z3878,Z264,Z264⟩,Z950,(R u101 Z1891 101),Z2829⟩,⟨⟨(R u42 Z459 42),Z3979,(R u42 Z459 42),(R u42 Z459 42)⟩,(R Z1102 u30 30),Z2170,(R u62 (R (R Z3180 u30 30) u58 58) 62)⟩,⟨⟨Z631,Z4096,Z631,Z631⟩,(R u57 Z1245 57),Z2382,Z3445⟩,⟨(R u96 Z796 96),Z1569,Z2619,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,Z802,(R Z1578 u32 32),(R Z2643 u113 113)⟩,⟨⟨Z285,Z3883,Z285,Z285⟩,Z961,(R u101 Z1899 101),Z2837⟩,⟨⟨Z477,Z3985,Z477,Z477⟩,Z1109,Z2196,Z3221⟩,⟨⟨(R Z647 u69 69),Z4116,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1256,Z2389,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,Z1598,Z2691⟩,⟨⟨(R u71 Z330 71),Z3907,(R u71 Z330 71),(R u71 Z330 71)⟩,Z990,(R u101 Z1936 101),Z2884⟩,⟨⟨Z520,Z4010,Z520,Z520⟩,(R u7 Z1146 7),Z2255,(R u62 Z3278 62)⟩,⟨⟨Z700,Z4148,Z700,Z700⟩,Z1362,Z2434,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z891,(R u50 (R u42 Z1729 42) 50),(R u62 Z2755 62)⟩,⟨⟨(R u71 Z364 71),Z3940,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1021 u92 92),Z2011,(R u57 Z2922 57)⟩,⟨⟨Z548,Z4033,Z548,Z548⟩,Z1194,(R u101 Z2304 101),Z3336⟩,⟨(R u71 Z736 71),(R (R Z1416 u32 32) u60 60),(R Z2482 u128 128),Z3570⟩⟩,⟨⟨⟨Z181,Z3839,Z181,Z181⟩,Z924,(R u100 Z1865 100),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z441,Z3961,Z441,Z441⟩,Z1060,(R u57 (R u42 Z2074 42) 57),(R u122 Z3092 122)⟩,⟨⟨(R Z597 u92 92),Z4060,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1222 96),(R u62 (R u42 Z2346 42) 62),Z3388⟩,⟨Z776,Z1534,(R u50 Z2557 50),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,(R u96 Z1583 96),Z2647⟩,⟨⟨Z293,Z3889,Z293,Z293⟩,Z969,(R u37 Z1906 37),Z2847⟩,⟨⟨(R Z488 u106 106),Z3991,(R Z488 u106 106),(R Z488 u106 106)⟩,Z1123,(R (R Z2217 u105 105) u123 123),Z3234⟩,⟨⟨(R Z678 u30 30),Z4122,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1302,Z2404,Z3477⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,Z869,(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2700⟩,⟨⟨Z334,Z3924,Z334,Z334⟩,Z996,(R u101 Z1940 101),Z2892⟩,⟨⟨Z526,Z4016,Z526,Z526⟩,(R u71 Z1161 71),Z2259,Z3319⟩,⟨⟨Z705,Z4158,Z705,Z705⟩,Z1366,Z2440,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z902,(R (R Z1763 u106 106) u114 114),(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u71 Z368 71),Z3944,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R Z2033 u36 36),(R u57 Z2926 57)⟩,⟨⟨Z564,Z4040,Z564,Z564⟩,(R Z1203 u32 32),Z2329,Z3341⟩,⟨(R u71 Z745 71),Z1473,(R Z2487 u128 128),Z3577⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3866,(R u100 Z185 100),(R u100 Z185 100)⟩,Z935,(R u100 Z1869 100),Z2807⟩,⟨⟨(R u42 Z450 42),Z3967,(R u42 Z450 42),(R u42 Z450 42)⟩,Z1076,(R u42 Z2128 42),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z605,Z4082,Z605,Z605⟩,(R u96 Z1226 96),Z2359,Z3432⟩,⟨Z785,Z1543,(R (R u50 Z2565 50) u58 58),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z827 1),(R u96 Z1588 96),(R u50 Z2660 50)⟩,⟨⟨(R u7 Z305 7),Z3899,(R u7 Z305 7),(R u7 Z305 7)⟩,Z975,(R u37 Z1911 37),Z2858⟩,⟨⟨Z493,(R Z3996 u60 60),Z493,Z493⟩,Z1127,(R Z2221 u123 123),Z3257⟩,⟨⟨Z683,(R Z4126 u60 60),Z683,Z683⟩,(R (R Z1313 u30 30) u58 58),Z2411,Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,Z876,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z339 7),Z3930,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1002,(R u37 (R u7 Z1962 7) 37),(R Z2907 u128 128)⟩,⟨⟨Z535,Z4021,Z535,Z535⟩,(R u71 Z1169 71),(R u100 Z2269 100),Z3324⟩,⟨⟨(R u7 Z716 7),Z4164,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2458,Z3547⟩⟩,⟨⟨⟨Z152,Z3827,Z152,Z152⟩,(R Z913 u114 114),(R u100 Z1799 100),(R u62 Z2768 62)⟩,⟨⟨Z387,Z3950,Z387,Z387⟩,(R Z1046 u5 5),Z2051,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z571,Z4046,Z571,Z571⟩,(R u96 Z1210 96),(R u62 (R u42 Z2335 42) 62),Z3372⟩,⟨(R u71 Z751 71),(R (R Z1496 u89 89) u125 125),(R u57 Z2499 57),Z3589⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,Z945,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨(R u42 Z455 42),Z3975,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1092,(R (R u42 Z2141 42) u58 58),(R u57 Z3118 57)⟩,⟨⟨(R Z623 u5 5),Z4093,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u57 Z1239 57),(R Z2379 u126 126),Z3437⟩,⟨Z791,Z1565,Z2615,Z3670⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,(R u65 Z840 65),Z1592,(R u100 Z2681 100)⟩,⟨⟨(R u71 Z321 71),Z3903,(R u71 Z321 71),(R u71 Z321 71)⟩,Z985,(R u101 Z1932 101),Z2875⟩,⟨⟨Z503,Z4001,Z503,Z503⟩,(R u7 Z1139 7),(R u42 Z2227 42),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z691,Z4142,Z691,Z691⟩,(R (R Z1335 u89 89) u92 92),Z2420,Z3512⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u50 Z880 50),(R u37 (R u1 Z1678 1) 37),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z344 7),(R Z3934 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1015,(R u101 (R u71 Z1988 71) 101),(R Z2911 u128 128)⟩,⟨⟨Z544,Z4027,Z544,Z544⟩,(R u71 Z1175 71),(R u37 Z2285 37),Z3332⟩,⟨(R u7 Z723 7),Z1396,Z2463,Z3564⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3832,(R Z164 u36 36),(R Z164 u36 36)⟩,Z917,(R u100 Z1853 100),(R u62 Z2773 62)⟩,⟨⟨(R u65 Z415 65),Z3956,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1051,(R u100 Z2056 100),(R u57 Z3012 57)⟩,⟨⟨Z579,Z4054,Z579,Z579⟩,(R u96 Z1217 96),(R u42 Z2342 42),Z3382⟩,⟨Z765,(R u96 Z1527 96),(R u50 Z2548 50),Z3610⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3879,(R Z269 u5 5),(R Z269 u5 5)⟩,Z952,(R u101 Z1892 101),Z2830⟩,⟨⟨(R u42 Z460 42),Z3980,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1103,Z2191,(R u62 (R (R Z3181 u30 30) u58 58) 62)⟩,⟨⟨Z635,(R Z4097 u60 60),Z635,Z635⟩,(R u57 Z1248 57),Z2383,Z3446⟩,⟨(R u96 Z798 96),Z1571,Z2626,Z3696⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264376 ok2264376)
