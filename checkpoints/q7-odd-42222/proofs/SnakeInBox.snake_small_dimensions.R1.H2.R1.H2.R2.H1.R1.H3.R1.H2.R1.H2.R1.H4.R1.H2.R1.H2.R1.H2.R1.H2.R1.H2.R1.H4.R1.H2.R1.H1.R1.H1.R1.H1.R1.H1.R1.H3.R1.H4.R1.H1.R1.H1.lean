import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 125356808634426) (lf 286739) (lf 286739)) (lf 59926672416805) (lf 14698602707) (lf 8523833451)) (node (node (lf 1543675923) (lf 125359358771296) (lf 1543675923) (lf 1543675923)) (lf 29140480991253) (lf 53332555816989) (lf 3195149)) (node (lf 7969822186296669536392) (lf 103915996946589) (lf 7181492323) (lf 3252619)) (node (lf 123705863905425) (lf 972891882211819656) (lf 132507057627309) (lf 13087604776))) (node (node (node (lf 1630343) (lf 139650862661696) (lf 1630343) (lf 1630343)) (lf 385063) (lf 990909030104334484) (lf 8389492828)) (node (lf 46731190542357) (lf 1107986675685277846) (lf 105181121517887267174711324) (lf 3277083)) (node (lf 88521223397517) (lf 4362469408) (lf 1876164) (lf 14362402902)) (node (lf 29139809902597) (lf 7315529805) (lf 110621361574202983892762670) (lf 13087637548))) (node (node (node (lf 756688309946753158) (lf 123158724870216) (lf 756688309946753158) (lf 756688309946753158)) (lf 62126769446957) (lf 119311441764505) (lf 17114734817)) (node (lf 116560313417877) (lf 136902151184565) (lf 1826911) (lf 3350935)) (node (lf 10805829783) (lf 55531042021381) (lf 7315742819) (lf 10201194520)) (node (lf 100617059377319) (lf 647239) (lf 1007715) (lf 12080242740))) (node (node (node (lf 1433759) (lf 17047347326) (lf 1433759) (lf 1433759)) (lf 132503030833297) (lf 9150593986187843240088) (lf 1144052859925168320)) (node (lf 18143619751945) (lf 106115557187765) (lf 9371954918371161129118) (lf 3277139)) (node (lf 53330676293661) (lf 8486430125394151096454) (lf 68727060930661) (lf 109961632350236)) (node (lf 101166882300070) (lf 101553901283135817486237712) (lf 16712130775) (lf 14362787926)))) (node (node (node (node (lf 1409359877) (lf 139650460008506) (lf 1409359877) (lf 1409359877)) (lf 486415151055323148) (lf 46734814781461) (lf 16980599019)) (node (node (lf 1812127763) (lf 139653010145376) (lf 1812127763) (lf 1812127763)) (lf 3557064724) (lf 53332555767885) (lf 3244303)) (node (lf 10404224882845128286226) (lf 9298023808193998979228) (lf 59930162520133) (lf 10470088732)) (node (lf 2886000675) (lf 876635) (lf 9298240007368015970476) (lf 116559507521576))) (node (node (node (lf 40134925950981) (lf 14228676692) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 51682885648406) (lf 8523833455)) (node (lf 29139004465157) (lf 106115288719541) (lf 139103053766813) (lf 3211559)) (node (lf 121506840682645) (lf 869298094524989600) (lf 61029808136231) (lf 16107233392)) (node (lf 55528894341157) (lf 7315628109) (lf 8855513644349823500462) (lf 117659287601196))) (node (node (node (lf 9887797112474236461060) (lf 138551887888456) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695639569) (lf 136903762043033) (lf 16980582625)) (node (lf 1252017190694215698) (lf 106115288604825) (lf 69825498701911) (lf 3211591)) (node (lf 14966579351) (lf 125907840344261) (lf 7449960491) (lf 123155503644696)) (node (lf 1035923583082487942) (lf 1827023) (lf 811059) (lf 125356405981236))) (node (node (node (lf 2214731789) (lf 126458065109076) (lf 2214731789) (lf 2214731789)) (lf 1466419) (lf 8255152219) (lf 3187075)) (node (lf 17593863929864) (lf 103916399665325) (lf 53332689952801) (lf 3277149)) (node (lf 53330676293649) (lf 40136939708425) (lf 68727060930605) (lf 123155772080156)) (node (lf 101166882300040) (lf 123709085524113) (lf 17114783927) (lf 16107618416)))) (node (node (node (node (lf 2483134469) (lf 116561118134336) (lf 2483134469) (lf 2483134469)) (lf 130303739125901) (lf 46734747664404) (lf 16846250171)) (node (node (lf 15944596496403) (lf 139653278580836) (lf 15944596496403) (lf 15944596496403)) (lf 101167217918100) (lf 53332555702301) (lf 3178773)) (node (lf 119857371906203) (lf 8523358255) (lf 59380406698052) (lf 1491079)) (node (lf 29139809902627) (lf 1925325) (lf 69826572574827) (lf 126455112319016))) (node (node (node (lf 40134926082057) (lf 15436636262) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 8191327264458147414166) (lf 1148555360443678942)) (node (lf 83418980732527781374738436) (lf 106115288719529) (lf 139103322218653) (lf 3195179)) (node (lf 8117414157133615890572) (lf 1613893) (lf 60480052314150) (lf 85772107743256)) (node (lf 88255274378863047984037892) (lf 14832771277) (lf 62129856716849) (lf 131952938975276))) (node (node (node (lf 112160656195725) (lf 14362001487) (lf 112160656195725) (lf 112160656195725)) (lf 97318524526761) (lf 136903762026697) (lf 16980385985)) (node (lf 118209782161559) (lf 9150449853405433495704) (lf 69825364418591) (lf 3162443)) (node (lf 53328528793629) (lf 1026932878649893058) (lf 16040943787) (lf 139648178307096)) (node (lf 26940786647049) (lf 62127843418185) (lf 2023635) (lf 138550545711156))) (node (node (node (lf 5435957257) (lf 139652204838996) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 4501428942933745877018) (lf 3285391)) (node (lf 88520954929289) (lf 139100906021037) (lf 53332622835744) (lf 3342687)) (node (lf 106113677910169) (lf 40136872591368) (lf 68726792233005) (lf 136349911810076)) (node (lf 10994736881380318601250) (lf 6107603027) (lf 2039929) (lf 105565599039546)))) (node (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 119311307530437) (lf 68727664902236)) (node (node (lf 46731190509587) (lf 138554572243056) (lf 46731190509587) (lf 46731190509587)) (lf 100617327796375) (lf 68725718556701) (lf 3227927)) (node (lf 51129505521685) (lf 1432179869768597534) (lf 59380406452260) (lf 13422878792)) (node (lf 55528894275619) (lf 1053962173398220994) (lf 69826438324327) (lf 98967589650476))) (node (node (node (lf 92919001391241) (lf 17047249022) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446959) (lf 9076798001593970114710) (lf 17114833089)) (node (lf 117110136348821) (lf 136901614297257) (lf 139103053652125) (lf 3195187)) (node (lf 253975) (lf 55531042054213) (lf 135255433986214) (lf 12215058456)) (node (lf 56628003282983) (lf 15906611405) (lf 62129655382064) (lf 102266661453876))) (node (node (node (lf 1187975) (lf 16107044943) (lf 1187975) (lf 1187975)) (lf 106114751766697) (lf 123709622395033) (lf 16175079617)) (node (lf 963870386419851398) (lf 1126003273486450858) (lf 140202833862871) (lf 3293515)) (node (lf 35736342732825) (lf 1468229558850879559) (lf 62129722712109) (lf 12215091228)) (node (lf 26391030841352) (lf 53331750363153) (lf 1728691) (lf 1597622))) (node (node (node (lf 2951695242168969035784) (lf 131955757547606) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12550840499) (lf 14967070875) (lf 3178761)) (node (lf 119309428072601) (lf 139101174472885) (lf 15101305049) (lf 3244399)) (node (lf 123705863938201) (lf 972891882211819716) (lf 139104396091621) (lf 98967321215016)) (node (lf 128655344124075) (lf 6107586579) (lf 8523849851) (lf 13893058618))))) (node (node (node (node (node (lf 141839281831940) (lf 126456320278586) (lf 141839281831940) (lf 141839281831940)) (lf 216197523944275980) (lf 1744981) (lf 8523833435)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 3557179428) (lf 68725718605909) (lf 3244301)) (node (lf 7969822190145161576584) (lf 139100905971885) (lf 6913024035) (lf 3187075)) (node (lf 8265006124671624773776) (lf 972891882211803272) (lf 139104127590573) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 13423370312) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 990910679573102740) (lf 16980484317)) (node (lf 29138736029701) (lf 9076626847213796245654) (lf 123709890977949) (lf 3178785)) (node (lf 121506572230805) (lf 12953559217) (lf 15839568068) (lf 15033491552)) (node (lf 55528894308389) (lf 5436448781) (lf 132507192090855) (lf 109962706092076))) (node (node (node (lf 900812294115631238) (lf 125357748158536) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695672337) (lf 123709622509721) (lf 17114734785)) (node (lf 1237015) (lf 101716973658265) (lf 53332690034775) (lf 3178821)) (node (lf 14966595743) (lf 11953868503918762827780) (lf 7315742763) (lf 13892780056)) (node (lf 127005875314855) (lf 778319) (lf 1007699) (lf 116560312827956))) (node (node (node (lf 927837191354318982) (lf 117661971955796) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751733905) (lf 9150593986187843141784) (lf 1144050660901912768)) (node (lf 17593863946260) (lf 106115557187757) (lf 1843297) (lf 3293523)) (node (lf 35736342700049) (lf 8486466157489704943750) (lf 62129722662989) (lf 10469629980)) (node (lf 96768366002312) (lf 123709085556937) (lf 16712130743) (lf 15033876576)))) (node (node (node (node (lf 2483101701) (lf 13087801408) (lf 2483101701) (lf 2483101701)) (lf 486413501586505740) (lf 51132995510293) (lf 16980599003)) (node (node (lf 3422740499) (lf 126459138850916) (lf 3422740499) (lf 3422740499)) (lf 103916265447573) (lf 68725987057749) (lf 3260687)) (node (lf 10404369013426501148690) (lf 4362559535) (lf 59930162520101) (lf 11275395112)) (node (lf 3422871587) (lf 1486246157188972620) (lf 9298226494919463764140) (lf 117659019165736))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 11745452199) (lf 47834259308566) (lf 8523833439)) (node (lf 46731190509573) (lf 101717107974313) (lf 139103322218709) (lf 3227943)) (node (lf 121508719763613) (lf 1614019) (lf 60480052543558) (lf 16644104312)) (node (lf 55528357404677) (lf 6241755149) (lf 9372026984762365821102) (lf 123156845821996))) (node (node (node (lf 9887797121270329483268) (lf 139651399532616) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446929) (lf 123709622493385) (lf 16980582593)) (node (lf 1252047977422446610) (lf 136902151184537) (lf 53332690001951) (lf 3227975)) (node (lf 999887088878043286) (lf 125908377215173) (lf 4501501009324950700074) (lf 125354526933016)) (node (lf 1035927981531652230) (lf 1958095) (lf 679987) (lf 126455917625396))) (node (node (node (lf 5435957261) (lf 131955623329876) (lf 5435957261) (lf 5435957261)) (lf 3959857203) (lf 6376087635) (lf 3195139)) (node (lf 84122774184073) (lf 103916399665309) (lf 53332555735073) (lf 3211615)) (node (lf 87046200935750735069642768) (lf 44535120453641) (lf 68726792429645) (lf 125354795368476)) (node (lf 1400875) (lf 132505178546321) (lf 16577781975) (lf 16644489336)))) (node (node (node (node (lf 4630618117) (lf 117660629778496) (lf 4630618117) (lf 4630618117)) (lf 846773498580123788) (lf 414377900465750036) (lf 16846119099)) (node (node (lf 29138736029715) (lf 131956831289446) (lf 29138736029715) (lf 29138736029715)) (lf 103366241173652) (lf 68725987057693) (lf 3227925)) (node (lf 119859250970779) (lf 8523358239) (lf 59380406698020) (lf 12483354682)) (node (lf 55528088969251) (lf 1794243) (lf 69826572574823) (lf 131952670539816))) (node (node (node (lf 9740061028098951421956) (lf 16107724912) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 35737416622125) (lf 9076798002144061571222) (lf 17114833145)) (node (lf 99516339658901) (lf 106115288719513) (lf 139103053717709) (lf 3309867)) (node (lf 2214846487) (lf 46734412161093) (lf 131407143297191) (lf 92369177608216)) (node (lf 1368103) (lf 14832738501) (lf 62129789829200) (lf 138550008840236))) (node (node (node (lf 253969) (lf 15033172047) (lf 253969) (lf 253969)) (lf 106114751783085) (lf 119311307448473) (lf 16712081633)) (node (lf 118209782210711) (lf 9150449853405299277976) (lf 105784551419033653416149022) (lf 3195211)) (node (lf 35736342749209) (lf 1630279) (lf 1941613) (lf 92369446043676)) (node (lf 216195324652584968) (lf 62128917192781) (lf 2023603) (lf 139650057355316))) (node (node (node (lf 3288604689) (lf 123159664394326) (lf 3288604689) (lf 3288604689)) (lf 3959840787) (lf 14967087323) (lf 3293443)) (node (lf 119307817394327) (lf 139100906021021) (lf 53332488618016) (lf 3195245)) (node (lf 123705863954585) (lf 43985364631560) (lf 110016382146554406048989228) (lf 138548935098396)) (node (lf 102816082665643) (lf 5704933395) (lf 16711884985) (lf 13087752250)))) (node (node (node (node (lf 1122439) (lf 131954281152576) (lf 1122439) (lf 1122439)) (lf 401455) (lf 990910679573217476) (lf 8389607532)) (node (node (lf 46732801122323) (lf 139654083887216) (lf 46732801122323) (lf 46732801122323)) (lf 135801968320663) (lf 68725718491165) (lf 3277079)) (node (lf 144131132739452940) (lf 1432213954629058590) (lf 15839568068) (lf 1105999)) (node (lf 29140078370853) (lf 1679437) (lf 69826438291503) (lf 12215222316))) (node (node (node (lf 110511187435657) (lf 13422420040) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605737) (lf 123709622509781) (lf 17114800369)) (node (lf 98966516727957) (lf 136901614297241) (lf 9298167940976811344076) (lf 3211583)) (node (lf 6375596055) (lf 46734143692805) (lf 1108016365720617126) (lf 102264782405656)) (node (lf 1324083581899038754) (lf 8707854109071898083468) (lf 16175194349) (lf 105565196386356))) (node (node (node (lf 1433745) (lf 16107823216) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 136904298930329) (lf 1144052860462170336)) (node (lf 1253401) (lf 1126003273486450842) (lf 123710025162911) (lf 3342667)) (node (lf 53328528777241) (lf 1468229559387799623) (lf 68726792478821) (lf 102265050841116)) (node (lf 26391030824968) (lf 62127843385361) (lf 137455463973042) (lf 13423263816))) (node (node (node (lf 10805715081) (lf 136353804124246) (lf 10805715081) (lf 10805715081)) (lf 12550856883) (lf 1810525) (lf 3211529)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 6913040483) (lf 3285391)) (node (lf 106113677893777) (lf 7969930299079227113608) (lf 132507057823917) (lf 12215189544)) (node (lf 1417261) (lf 12470404365078758055954) (lf 8389615723) (lf 116560715481146))))) (node (node (node (node (node (lf 1589382) (lf 131953878499386) (lf 1589382) (lf 1589382)) (lf 486415151055323172) (lf 51132995625029) (lf 8523833403)) (node (node (lf 3422724115) (lf 131956428636256) (lf 3422724115) (lf 3422724115)) (lf 3557179412) (lf 51133398294557) (lf 3162383)) (node (lf 7969822190145161560200) (lf 139100905971869) (lf 7181459491) (lf 3219847)) (node (lf 2617548835) (lf 745549) (lf 139104127393965) (lf 11274936360))) (node (node (node (lf 22541666164741) (lf 1597519) (lf 22541666164741) (lf 22541666164741)) (lf 909359) (lf 1761367) (lf 1139548160517701820)) (node (lf 46730922074117) (lf 1107986675685179542) (lf 139103053766869) (lf 3178789)) (node (lf 121506572230797) (lf 12953526449) (lf 15839568068) (lf 15301927012)) (node (lf 55528088969221) (lf 6241755205) (lf 140203907735783) (lf 11543371820))) (node (node (node (lf 1155085) (lf 126457259802696) (lf 1155085) (lf 1155085)) (lf 35737416572945) (lf 136903762043081) (lf 17114603713)) (node (lf 47830433718291) (lf 136901614280873) (lf 69825498701915) (lf 3195205)) (node (lf 10671579287) (lf 11953940561512800755716) (lf 7449960547) (lf 116558433779736)) (node (lf 127005875364007) (lf 909391) (lf 1007667) (lf 117659824472116))) (node (node (node (lf 1187857) (lf 123159530176596) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 6376104027) (lf 1135043461647171776)) (node (lf 13745371906056) (lf 106115557187741) (lf 53332690051153) (lf 3178845)) (node (lf 53328528744465) (lf 1646665) (lf 62129722662957) (lf 116558702215196)) (node (lf 101166412513416) (lf 132505178579145) (lf 17114783975) (lf 15302312036)))) (node (node (node (node (lf 4630585349) (lf 109964048269376) (lf 4630585349) (lf 4630585349)) (lf 486415151055273996) (lf 50583239802948) (lf 16980598971)) (node (node (lf 5570224147) (lf 131956697071716) (lf 5570224147) (lf 5570224147)) (lf 103366442524850) (lf 53332555767837) (lf 3293455)) (node (lf 102815008792731) (lf 4362559519) (lf 55531981545509) (lf 11543830572)) (node (lf 3422904355) (lf 1679555) (lf 1957999) (lf 123156577386536))) (node (node (node (lf 40133852274697) (lf 15033983072) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 51682885550102) (lf 8523735135)) (node (lf 46732801187861) (lf 101717107974297) (lf 123709890928797) (lf 3309863)) (node (lf 6936696433977169445004) (lf 1630403) (lf 60480052543526) (lf 16912539772)) (node (lf 55528894275589) (lf 7315496973) (lf 1974385) (lf 125355869110316))) (node (node (node (lf 95118293082253) (lf 14227767375) (lf 95118293082253) (lf 95118293082253)) (lf 91880723694654925561987088) (lf 136904298930389) (lf 16980517089)) (node (lf 100615985504407) (lf 136901614182553) (lf 69825498701855) (lf 3260743)) (node (lf 1318945) (lf 125908377247941) (lf 16040960235) (lf 131951596797976)) (node (lf 1384489) (lf 1712209) (lf 67076786634802) (lf 131953475846196))) (node (node (node (lf 2214731785) (lf 136353669906516) (lf 2214731785) (lf 2214731785)) (lf 3557187619) (lf 8255168603) (lf 3227907)) (node (lf 101715094462613) (lf 139100906021045) (lf 53332622934096) (lf 3277151)) (node (lf 88521357631641) (lf 44535120437257) (lf 68726792429613) (lf 126454307012636)) (node (lf 58826892337187) (lf 1728595) (lf 16577781943) (lf 16912924796)))) (node (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 1062952877965025450) (lf 50583239688212) (lf 2072701)) (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 103366442524820) (lf 68725718556749) (lf 3326229)) (node (lf 1286173) (lf 8523309103) (lf 55531914428452) (lf 12886007872)) (node (lf 29140078338083) (lf 1925315) (lf 62129856897071) (lf 138549740404776))) (node (node (node (lf 9740205143287027277828) (lf 16644595832) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 35737416622121) (lf 9076770979996205891734) (lf 17114833137)) (node (lf 117108525703317) (lf 136902151184567) (lf 121510330736797) (lf 3178801)) (node (lf 270367) (lf 55530505183301) (lf 135255904018630) (lf 94568200896536)) (node (lf 25841275035683) (lf 15906480325) (lf 62129789829168) (lf 139649520484396))) (node (node (node (lf 647215) (lf 15301640271) (lf 647215) (lf 647215)) (lf 106114751783081) (lf 136903762026649) (lf 16712081601)) (node (lf 819742003801809030) (lf 1531963) (lf 105785658228184424664121374) (lf 3244363)) (node (lf 53328528793625) (lf 56630687899719) (lf 62129722712165) (lf 94568469331996)) (node (lf 26391030841380) (lf 53331750395921) (lf 2056403) (lf 12483739706))) (node (node (node (lf 5436088337) (lf 125358687682646) (lf 5436088337) (lf 5436088337)) (lf 11289668610479358230546) (lf 16846135515) (lf 3326211)) (node (lf 119307280507017) (lf 106115557138605) (lf 15101321437) (lf 3309933)) (node (lf 88521223381137) (lf 43985364615176) (lf 139104127639781) (lf 139648446742556)) (node (lf 129205167038635) (lf 6107619411) (lf 136905708208312) (lf 109963645616186)))) (node (node (node (node (lf 1237127) (lf 136352327729216) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 990910679573217428) (lf 8389607516)) (node (node (lf 15944596496389) (lf 138555109113976) (lf 15944596496389) (lf 15944596496389)) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3326231)) (node (lf 414348759850500116) (lf 1581121) (lf 1933541) (lf 1695879)) (node (lf 24741763391493) (lf 5436448837) (lf 110620845065368920025317422) (lf 102266124582956))) (node (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 62125695672361) (lf 119311441764553) (lf 17114800353)) (node (lf 116558702772373) (lf 106115288703145) (lf 8265136760400524181660) (lf 3277119)) (node (lf 778271) (lf 55530236715013) (lf 1925227) (lf 13087473688)) (node (lf 1324114368627277863) (lf 1695823) (lf 16175177905) (lf 13087703092))) (node (node (node (lf 1302663) (lf 16912449615) (lf 1302663) (lf 1302663)) (lf 106114751766673) (lf 136903761928345) (lf 1144052860462170304)) (node (lf 18143619768341) (lf 1126003273486385306) (lf 140202699579551) (lf 3178833)) (node (lf 35736342732817) (lf 127008023060679) (lf 59930565189677) (lf 105563585773596)) (node (lf 97318121824393) (lf 62128917192721) (lf 17114800375) (lf 1491023))) (node (node (node (lf 14026940553) (lf 138552827412566) (lf 14026940553) (lf 14026940553)) (lf 102266796671155) (lf 53332555817045) (lf 3227913)) (node (lf 7969714099905612644488) (lf 139101174472877) (lf 7181475939) (lf 3309935)) (node (lf 123708011454621) (lf 936859236700815496) (lf 139104396091597) (lf 102265856147496)) (node (lf 26941055131685) (lf 14430150867) (lf 8389615707) (lf 117660227125306))))) (node (node (node (node (node (lf 872488965) (lf 138550948364346) (lf 872488965) (lf 872488965)) (lf 3984712917445207425036) (lf 51132995624981) (lf 17114833147)) (node (node (lf 5570207763) (lf 138553498501216) (lf 5570207763) (lf 5570207763)) (lf 29140413874196) (lf 68725718605853) (lf 3211535)) (node (lf 1269787) (lf 139100905906333) (lf 1876069) (lf 10201653272)) (node (lf 3422855203) (lf 876621) (lf 8855504637150434525356) (lf 13892911144))) (node (node (node (lf 40133852209157) (lf 1695939) (lf 40133852209157) (lf 40133852209157)) (lf 11879702699) (lf 51682885648454) (lf 2089087)) (node (lf 46732801155093) (lf 1107986125593821334) (lf 121510733455517) (lf 3309861)) (node (lf 103914654638229) (lf 12953460897) (lf 1892455) (lf 15436144742)) (node (lf 29140078338053) (lf 7315497029) (lf 140203773485287) (lf 116559775957036))) (node (node (node (lf 42334217805837) (lf 131954818023496) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446953) (lf 119311441666201) (lf 16980582641)) (node (lf 47830836387863) (lf 136901614280857) (lf 53332690034719) (lf 3227973)) (node (lf 14966579355) (lf 117111747322053) (lf 8255299691) (lf 117657945423896)) (node (lf 819750800968704134) (lf 1695943) (lf 811091) (lf 123157382692916))) (node (node (node (lf 1140957193) (lf 125358553464916) (lf 1140957193) (lf 1140957193)) (lf 132503030800529) (lf 6241869907) (lf 3162371)) (node (lf 17593863946248) (lf 139101174472891) (lf 53332690051105) (lf 3195229)) (node (lf 53330676293657) (lf 44535120453701) (lf 68727060930637) (lf 117658213859356)) (node (lf 828759099802173576) (lf 132506252353737) (lf 17114783959) (lf 15436529766)))) (node (node (node (node (lf 1409392645) (lf 12885549120) (lf 1409392645) (lf 1409392645)) (lf 97318390292621) (lf 50583239802900) (lf 17114816699)) (node (node (lf 1220629) (lf 138553766936676) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 68725987057741) (lf 3326223)) (node (lf 120409073885339) (lf 8523358267) (lf 59930162274341) (lf 12080701492)) (node (lf 3615787041520735256611) (lf 1794253) (lf 62129856929895) (lf 125355600674856))) (node (node (node (lf 40134926016521) (lf 15302418532) (lf 40134926016521) (lf 40134926016521)) (lf 16040452263) (lf 9076798002144061571270) (lf 69827176546398)) (node (lf 46732801122309) (lf 136901614297269) (lf 123709890863261) (lf 3326247)) (node (lf 8117414157133615939732) (lf 1728707) (lf 56631426072614) (lf 17046757502)) (node (lf 88253503491431971867082756) (lf 3984911095072614285324) (lf 62129856946225) (lf 126455380754476))) (node (node (node (lf 112711552966797) (lf 14228774996) (lf 112711552966797) (lf 112711552966797)) (lf 91882494582086001678942224) (lf 123709622493337) (lf 16980517057)) (node (lf 118208171548823) (lf 7084382990303170461848) (lf 69825364451415) (lf 3342663)) (node (lf 35736342749213) (lf 954875284611965122) (lf 15906726059) (lf 138548666662936)) (node (lf 26940786663433) (lf 53331750395977) (lf 2056439) (lf 136351522422836))) (node (node (node (lf 3288473609) (lf 138552693194836) (lf 3288473609) (lf 3288473609)) (lf 3557187603) (lf 6107586587) (lf 3252619)) (node (lf 119307280507029) (lf 103916399599773) (lf 53332622934048) (lf 3318163)) (node (lf 106113677910173) (lf 43985364631620) (lf 59930162339885) (lf 131951865233436)) (node (lf 10994736881380318609451) (lf 5839167571) (lf 16577650871) (lf 17047142526)))) (node (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 1062952877965025420) (lf 121510599237843) (lf 68727732019293)) (node (node (lf 29139004465171) (lf 139653412798566) (lf 29139004465171) (lf 29139004465171)) (lf 135802102669463) (lf 51132995575837) (lf 3211543)) (node (lf 18143888236565) (lf 8523309087) (lf 486444291670442020) (lf 1597575)) (node (lf 55528357404707) (lf 1925339) (lf 69826572574767) (lf 139649252048936))) (node (node (node (lf 9740205152083120300036) (lf 16913031292) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 62125695688745) (lf 9076798002144061472918) (lf 17114833121)) (node (lf 117110136316053) (lf 101717107875993) (lf 139103053717661) (lf 3309873)) (node (lf 253979) (lf 42336097181701) (lf 135255904018598) (lf 98966247473176)) (node (lf 56627600613411) (lf 13758931085) (lf 62129789599792) (lf 12215287860))) (node (node (node (lf 1216014783430770704) (lf 15435874383) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 132503030849705) (lf 136904298930377) (lf 16711950529)) (node (lf 963857191877664902) (lf 846779546229620890) (lf 105785658223678075989245982) (lf 3260747)) (node (lf 53330676293663) (lf 1468220762757857351) (lf 68727060930667) (lf 98966515908636)) (node (lf 22542538801160) (lf 62128917192777) (lf 2056371) (lf 12886392896))) (node (node (node (lf 5436219409) (lf 126458199326806) (lf 5436219409) (lf 5436219409)) (lf 12282405043) (lf 14832853147) (lf 3350935)) (node (lf 119309428007061) (lf 106115557138589) (lf 15101321425) (lf 3211631)) (node (lf 106113677893785) (lf 110514274869385) (lf 139104127639725) (lf 94569274638376)) (node (lf 128654538801323) (lf 5839151123) (lf 2056315) (lf 12482895930)))) (node (node (node (node (lf 1368199) (lf 138551351017536) (lf 1368199) (lf 1368199)) (lf 385067) (lf 972894631594852500) (lf 68727664902236)) (node (node (lf 29139004497941) (lf 139654889193596) (lf 29139004497941) (lf 29139004497941)) (lf 1107986675685277862) (lf 105181121531399715726917660) (lf 3195163)) (node (lf 414348759850450956) (lf 4362477601) (lf 15839568068) (lf 14228185172)) (node (lf 55528357437477) (lf 6241787981) (lf 110621361578709332567638062) (lf 105564659515436))) (node (node (node (lf 110512261243017) (lf 117661166649416) (lf 110512261243017) (lf 110512261243017)) (lf 35737416605713) (lf 136903762043093) (lf 17114800321)) (node (lf 116560313385109) (lf 106115288703129) (lf 9298167940976811278492) (lf 3326271)) (node (lf 10805829787) (lf 55531042086981) (lf 7449976939) (lf 109961363914776)) (node (lf 1324114368627269666) (lf 663631) (lf 1085498367919390896) (lf 109963242962996))) (node (node (node (lf 1433735) (lf 17046683727) (lf 1433735) (lf 1433735)) (lf 132504104607917) (lf 9150593986187843240136) (lf 1144052860462039232)) (node (lf 18143619768329) (lf 1126002723126591642) (lf 8265145767599913156766) (lf 3342673)) (node (lf 53328528777233) (lf 7896134315035445444742) (lf 68726792478765) (lf 13087506460)) (node (lf 828759099802173576) (lf 101553310987325458780586000) (lf 16712130791) (lf 14228570196))) (node (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 68725987057755) (lf 3178765)) (node (lf 7969822190145161576596) (lf 139101174472861) (lf 6778806307) (lf 3342703)) (node (lf 106113677861009) (lf 972888033719779464) (lf 139104396091565) (lf 105564391079976)) (node (lf 26941055082509) (lf 14698586323) (lf 8389615675) (lf 123157785346106))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba450c34b0835 0x13ca451c4810986 0x79a452c3d30922 0xbd414648a78386) (w 0x1a1438186b49153 0x22b602b824f1157 0x19d600186770ce9 0x1472457c5ff0c35)) (q (w 0x1c0436a48b18aa6 0x22ce001838b0cda 0x147245ac08f0525 0x8c40f148b78af2) (w 0xc337866c83c7 0x19ac38286868cdb 0xa42337c00300ae 0x208c00248b9855a))) (q (q (w 0x2dc14848238e32 0x22f613b82ad1177 0xa1245fc0b30521 0x68c14148c184d6) (w 0x15ee2bd851c9187 0x1fa462c3310821 0x66c14148c7809a 0x232e24984ee9193)) (q (w 0x1a3e02b86770d1d 0xb0c14a48cd8d9e 0x23460268216919f 0x19e2469c2eb0525) (w 0x15c01b86850e06 0x235e0c0806291ab 0x10ba46cc4990c39 0x128c1cc48db87fa)))) (q (q (q (w 0xffc2ed44af895e 0x237e0e1853891bb 0xc82470c4b70c49 0x132427748e382b2) (w 0x239e30685da91cb 0xa32474c2770541 0x11542fa48eb84ee 0x23be0b084ee91db)) (q (w 0x176414848f1891a 0x23d62f185f491e7 0x9dc47bc2ed0519 0x23ee2a6853491f3) (w 0x107247ec3fd0869 0x106429048ff895a 0x9dc15782908833 0x1a1c38286d29203))) (q (q (w 0x1dfa481c0570716 0x146a482c2bf0586 0x1c4c00249078696 0x213c03149098fe6) (w 0x114c436484f8e3e 0xf9c1c0490b88ba 0x243e13c828c921b 0x12488c34b06fd)) (q (w 0x1472489c7810e16 0x175c31249158b06 0x24661a58520922f 0x12358c7050d61) (w 0x1241ac72b106a 0x1a7a48dc7291066 0x123420a469f8e0a 0x247e1ae8538923b))))) (q (q (q (q (w 0x202e38a880b0009 0x302490c3ef0821 0xcac29040c18806 0x1c343d080049247) (w 0x249612a80628f43 0x79a493c7150009 0x174c15249298382 0x24b60e0892b853a)) (q (w 0x14195832d06fd 0x1c1c39e8004925f 0x24ce2e782da9263 0x17fc30e49358542) (w 0x248e4918004926f 0x17e449cc56d0c35 0x1ef63de80049277 0x1b3249ec60f05bd))) (q (q (w 0xa32366c69b0df6 0x70c0f2493f8606 0x250e2f482a09283 0x14924a2c25b03d1) (w 0x1c7c00249478af2 0x25260e080628e3f 0x1ef2384c7090009 0x1d7c38447bd8e1e)) (q (w 0x1c7e414871e8e13 0x117441a475f88a6 0x1c8c41680049053 0x7c24a5c179105b) (w 0x7c6101820d0a86 0x1b6a4a6c1c10539 0x19de34e838b0cee 0x24d613d810d1269)))) (q (q (q (w 0x10724a7c10f0731 0x2d425b895187fa 0x1f663ec800492a7 0x12128c2511251) (w 0xba416d4827904e 0x2556369838a9253 0x16ca4abc5ef0541 0x9940f449598b26)) (q (w 0x25760f982d892b7 0x18c4afc10d05b5 0x171430e496192ba 0x25962cc862e92c7) (w 0x10424b3c5c10a29 0x25ae14289698b96 0x1c41b7496d814e 0xfbc214496f86e2))) (q (q (w 0x51c23c84e092e3 0x14fc2a2851092e7 0x25de195852292eb 0x16e24bcc5f90c35) (w 0x1c14335497b87ba 0x25fe27d851292fb 0xe2a4c0c26b0505 0x7a2334c6690da2)) (q (w 0x14d2368c2c9007e 0x95c031498386ba 0x2616066806284af 0x10824c3c5750a39) (w 0x1c0c348498987fe 0x1a4600180b10cce 0x1af24c5c5610c35 0xc6c35ec68b0df6)))))) (q (q (q (q (q (w 0xb84487498d80ae 0xee42a7839885c3 0x263e13d82da921f 0x26224c8c0a70511) (w 0x170430d4989894a 0x247a4cac5131327 0x5cc46b491f8bd6 0x265e13588c891af)) (q (w 0x187c4ccc5c10a25 0x267601880e49337 0x124cfc1450225 0x7e24d0c8390e5e) (w 0x19c436b49a38456 0x1b5e37486718716 0x77a0cec19d03b5 0x8c419440f181e2))) (q (q (w 0x269e30389a0934b 0x16aa4d4c0a70821 0xadc15049ab845e 0x3a24d7c0d1135b) (w 0x34415049b18062 0x26d619c84149367 0xc824dbc3391241 0x171c20849b9848e)) (q (w 0x159428949bb8a2a 0x12344da49bd89f6 0x27060b380e2937f 0x17d24e1c3390a31) (w 0x34421a49c588ba 0x27262ea85cf138f 0x14d429c86471355 0x26ae30486070b9e)))) (q (q (q (w 0x76a4e5c4fb0a21 0x1b541c549cd8062 0x273e1eb84f28dab 0xc824e8c3ef081d) (w 0x70c14f49d382c2 0x1b74381868493ab 0x27661f089d780ae 0x1082089c1470225)) (q (w 0x51e2ea841b01ee 0xa3a4edc0b9051d 0x8ec19049dd816e 0x2786047828493bf) (w 0xd544f1c4fb0a55 0x279e12089d293cb 0xc82343c68700ad 0x22ac02b49e98482))) (q (q (w 0x94c031424d849a 0xd5429748ab84ba 0x27b62e5840e93d7 0xf5c1ba49ef850e) (w 0x272e19c89ca93e3 0x103a4f9c5c3081d 0x140c45949f58916 0xbac14649f78a02)) (q (w 0x27ee05380e893f3 0x107c4fec5d90525 0x28061ec837293ff 0x280e256844b0845) (w 0x1892502c4b70839 0xabc4744a078aa6 0x282e0d982a69413 0xa4a506c1a303b5))))) (q (q (q (q (w 0xe2a507c27905d2 0xaf414a46db8db6 0x284e249861c9423 0x27b41424a158bfe) (w 0x17d250bc0ad13db 0x10042704a198bbe 0x24b250dc435086e 0x169429a492d8562)) (q (w 0x1c0433e4a1d8bca 0x1b1e38086c68cfb 0x199e38186670005 0x287e02681750261) (w 0x28861fa84c3084d 0x10ca511c55103ed 0x258c1424a258982 0x28a63898062944f))) (q (q (w 0x247a515c5f90c39 0x258c464491f8386 0x28be1eb85b8945b 0x344415c82b0009) (w 0xe5c25d4a31803a 0x12ea1dcc3b90b12 0x223225dc38d0726 0x10aa519c56d0ad2)) (q (w 0xfc0f24a3587de 0x28ce5198620946f 0x187451cc5c30819 0x9ec17282da9477) (w 0x14941988a3a947b 0x7ec1dc847b1466 0x18821dcc6150806 0x190c4934a338ad2)))) (q (q (q (w 0x100c30a84bb0772 0x206a493c6410773 0x11ec49386451466 0x34408143b98772) (w 0x24961318924924f 0x1e063c084af0ea5 0x28fe0d4819b0f1d 0x14d24c1c5eb1305)) (q (w 0x30c2144a418b1a 0x147e28f88809487 0xa7a4adc03f12b5 0x3344a44a458382) (w 0x124a4c2a1053e 0x12ec00248319062 0x1f6638887d88977 0x2682523c47b1455))) (q (q (w 0xee61dc847b1456 0x10262e384090a29 0x1d6a524c3ef0819 0x123f9c7f3095e) (w 0xfac46343938726 0x202426487fc918f 0x11dc16d4a4b8ffe 0x100c25d447588ea)) (q (w 0x293638884778c2a 0xb5a527c1a30f59 0x85a16bc2dd0bae 0x1bec34542dd8aa6) (w 0x1af635e80568d17 0x10da37dc02301f9 0x10da528c5eb06ba 0x1fba218c4310ba2))))))) (q (q (q (q (q (q (w 0x10de23d86451456 0x10c23f7c977105d 0x2182067c0cf09b6 0x289a26dc6451456) (w 0x2fc0964977814e 0x18c08682d7041e 0x97412982fb02fa 0x202c21b8a4c817f)) (q (w 0x185438a84ba825b 0x1c0c351420f8806 0xb2419444378d0a 0x13b41b384268977) (w 0x10de21b80568d47 0x11ec526c9370fa9 0x29560d9853694a7 0x240a52bc4090819))) (q (q (w 0x22ca268c4d1099e 0x6840c883f307e2 0x251252cc9ef081e 0x68c4464a5b807e) (w 0x297e05389ee94bb 0x2742530c55714b1 0x17bc3838721014e 0x9ec14e82a70566)) (q (w 0x7400f89370e26 0x4b4107847b08ee 0x11de2fc861e841f 0x1c4e30881f505b1) (w 0xbbc3894a6384f6 0xfc082471384f6 0x299e53184ae94cb 0x299a419c833100a)))) (q (q (q (w 0x20e239ec73b0e7a 0x84c2a9890f08ee 0x1fba41cc47b042e 0x12bc3c082110346) (w 0x49408a8a6305ae 0x11dc2b38a58824b 0x20243be87f30a7a 0x494108c47b0fee)) (q (w 0x1cf405389ef1072 0x128c08a847b1066 0x11dc2b38a60824b 0x21843a18787014e) (w 0x4921dec3bd10b6 0xac415983bd126e 0x11ec19486450cb2 0x28a2092c2fb02fa))) (q (q (w 0x48c07f43bd8ff2 0xa720a5c0cd0296 0x18c13d801d003e 0x29c10844a3877a) (w 0x1740a580bf0e76 0x191427c84f50946 0x20cc08a840304fe 0x97c12c825304ba)) (q (w 0xc9417d817d024a 0x34421840bf824a 0x2fc23d84da824b 0x52e23d8936817f) (w 0x4b4107880b017e 0x1cbc2f482a6817f 0x289a096c01d003e 0x285c384417d815a))))) (q (q (q (q (w 0x34c150420f88f6 0x2fc10742118bde 0x1bda05fc3b90f42 0xe2c2ce86d30e0a) (w 0xc962458936841f 0xb621dcc03b118d 0x26c33744318c22 0x12be2e482868947)) (q (w 0x187a26dc5c90a25 0x130431844f98916 0x19ae33580028b3b 0x2302369c2b10651) (w 0x1af418c473d814e 0x16d409e82490633 0xfcc2e646bd8c5e 0x16d411b86bc8e87))) (q (q (w 0x9b40d0866c8d7b 0x183c318478184de 0x25f434b47878bd2 0x1a2c02b47ef8006) (w 0x5f624c817c8d17 0x123f9c9f30c39 0x13ec29647f9905e 0x253a419c593105f)) (q (w 0xbec38e871714c6 0x216e1e489729073 0xd82430c22d1445 0xcb41af4361865a) (w 0xd8e196836286bf 0x16aa26fc3c909bd 0xcac1a845ab8796 0xf261e484e086a3)))) (q (q (q (w 0x71a0e5c01f0395 0xf2c2d441c7803e 0x72600f81c88797 0x36206ac01d01a9) (w 0x7406b40d9803a 0x10600d804081af 0xd3a021c01b0085 0x178c504434f8656)) (q (w 0xf7e1df83de89c3 0x134a26ac3c309a9 0xf0c26b44d38786 0x16861e285a089af) (w 0x167a1f0c3bf07c1 0x9ec4a6459f878a 0x231e13d895c8b53 0x2582107c3c5041d))) (q (q (w 0xadc4a4490f84f6 0xe33980029293 0x15a339c68900ad 0x1a3402b46858d0a) (w 0x9d635c827480af 0xfea1c5c6d90715 0x1b8c1fd46898dc2 0x1a16381868487f7)) (q (w 0x1b12340c7050d01 0x1c14373468d8e0a 0x1b1638286f28d73 0x2552335c7050cd5) (w 0x1c1413a46d98e0a 0x1b2e38086ca84eb 0x1a62349c7010d25 0x1c0435546998e02)))))) (q (q (q (q (q (w 0xe37780028d57 0xe2a02bc6ef00ad 0x1bbc1fd438b8dde 0x1a56360869487f7) (w 0x1aba34ec6c10d39 0x1b0435f46af8d82 0xcae19580048d7f 0x121c6c38d0009)) (q (w 0xe54002432f865e 0xcb61968004872b 0x12360c8250009 0x1c5c1cc4005906e) (w 0xd5e1e083568733 0xd6a1acc3c106b1 0x1c74413435b8782 0xd861e383608dc3))) (q (q (w 0xd8a1afc3c706bd 0x841964363878e 0xf1e38d86c0865b 0x1fe21ccc71d0731) (w 0x1c9c41846c18e4a 0x1b9e390882a8dc7 0x243a002c72d0009 0x17b446f46ef85de)) (q (w 0x1b542b581b08de7 0x1c06333866d0d4a 0x1082381c6e100c5 0x1c5e2ec87058656) (w 0x1e4a38ec5d90841 0x17323fcc78f0ac2 0x1a2433a882589fe 0x131426486db0ce2)))) (q (q (q (w 0x209e2e989328d13 0x20ae13d860f05b1 0x20c6136826f0cd9 0x72241bc27b1279) (w 0x9ec14e82a10bda 0x12ee12c84ba853b 0x94c45580cd0539 0xb8c15984bb0652)) (q (w 0x243e1e3866e84a7 0x240a468c2ef11a1 0x1072499c2390aae 0x1e14337493d8baa) (w 0x253e0cf81da929b 0x148428e83b5069d 0x257612085b892ab 0xd6a4b0c19f1379))) (q (q (w 0x25fa466c3c1119a 0x163429b4973833e 0x26f632387cc92fb 0x270a504c3d31205) (w 0x29c1424a238aca 0x2966325880a9453 0x75a530c3f3081d 0xd7429d4a67804a)) (q (w 0x13344814a698bd6 0xce44dd4a6b898a 0x29be27d852e94db 0xd62538c57b111d) (w 0x17d2539c6730d96 0xcbc2ed4a75888a 0xf641e78a6a94ef 0x6440d084a294f3))))) (q (q (q (q (w 0x11f424486da8947 0x29f62b2851894f7 0x29fe04d80af1165 0x71e29a822f038d) (w 0x14d429c822f0b55 0x2a0615788ea845f 0xa82541c2af0be9 0x12342074a858186)) (q (w 0x10ba544c0a1150f 0x18ba069c0d30792 0x59c4dc4a8b8992 0x2a3e0b38320951b) (w 0x2a460b381590ed1 0x1b72549c19f0a25 0x19ca54ac3e10cd2 0x32a54bc3110626))) (q (q (w 0x66c1444a99899a 0x34e06984349537 0x293a48ac9150f41 0x15fc48d4a4f8336) (w 0x1d6e187875a953b 0x2a7e0d980c3054d 0x2a8630485750c49 0xa3252aca5503a9)) (q (w 0xbe617c8aa38552 0x2a962c885550b69 0x2a9e1f8847d081d 0x2aa62aa84fd0a25) (w 0x6fa555c5930c5d 0x115c2fa4aad8d56 0x2ac60478290955f 0x102559c5630da9)))) (q (q (q (w 0x1061bf837900fa 0x2aa428c833f0db1 0xf141e1862e80fb 0x10441d2834486f3) (w 0x1b0c33583f3081e 0x32a55ac6850d0e 0xfbc1f98ab78fde 0x11f426284709573)) (q (w 0x1324065447187e2 0xfc4232840e9577 0x2afe37584d2957b 0x226a560c5830c49) (w 0x1ef2561c6390c9e 0x9dc5514ac5814e 0x2b1e55e84d29547 0x1aa217cc27705f1))) (q (q (w 0x2b2e00c8ac98cd6 0x248420783a5093d 0x1b9437684d307de 0x2af655e86850d16) (w 0x127e33886e9093d 0xe9620783a50821 0x2b361e9848909d9 0x2b3e012801903b5)) (q (w 0x16d4287822103a9 0xd144904ad1844a 0xefc1e184f095a7 0x9c4412834495ab) (w 0x19a433a86c315af 0x4e40714ad98db6 0x2b4611b8ad095b7 0x223256ec12d14ed)))))))) (q (q (q (q (q (q (q (w 0xe7420a4adf8b06 0xf142db4ae1873e 0x58c0744ae3877e 0xa5413b82d095cb) (w 0xaa41474ae78526 0x18e44d04ae984ee 0x2bb623e84ee95d7 0x762577c31d15cd)) (q (w 0x127a578c1d50016 0x57c279449f874a 0x2bd60478ae695e7 0x144a572c02b15c9) (w 0x20c436a4af78326 0x1ec42bc87ac95f3 0x2b7e2bf8ade95f7 0x2bf63e685790f91))) (q (q (w 0x202a57fc5791235 0x2bfc3604b01861e 0x275e4eb83de9607 0x19d41f980950821) (w 0x158c2aa850f0db6 0x2c1e37b85a0960b 0x2aa403e85630db1 0x2a7e54f81d880fb)) (q (w 0x762027c04f0775 0x6140ec43bb837e 0x6940ed4b0983b6 0xeb40244b0b804a) (w 0x39a586c2050406 0x58c3394a9f953e 0x676012819c961f 0x2312588c58f0a55)))) (q (q (q (w 0x13fc57b48c5811e 0xefc1e285b295ef 0x2b3e56783449627 0x2c561df83c309d9) (w 0x127258bc5670c31 0x844455449d8dae 0x190448d46d78652 0x2c6641689a11157)) (q (w 0x2c6e3b483010f55 0x2c7612281630641 0x20b258fc3f10819 0xe2c37a4b218cb2) (w 0x644335438b8ae6 0x1bd2591c6870deb 0xa0c34380930146 0xc2c1868b1d1182))) (q (q (w 0x6944dd4b2584d6 0x8944814b278682 0x2cae245882c9653 0x19b2596c3c71205) (w 0xa7a597c6d509fe 0x171c2974b318366 0x2cd62cc852a9667 0x75259bc4fd0a21)) (q (w 0x1d0a59cc223043a 0x9c4412427384e6 0x4cc09d84ee8e87 0x2cee27e8a928267) (w 0x20b259ec3f30821 0x122c30e46418c82 0x2d062458a2a967f 0x15c42af84830db5))))) (q (q (q (q (w 0x12645154b438d1e 0x10a406e84ee968b 0x122c1f784c913ea 0x2d1e2b084f881bb) (w 0x238a5a4c5450b99 0xc045404b4b848e 0x2d3e13b8290969b 0x29d2541c5e31505)) (q (w 0x115c5414a758bc2 0x2d4e2b4861a96a3 0x10325aac4830c39 0xce45abc5110b8e) (w 0x177c0e3853896b3 0x2a4e2b68a92838f 0xce45adc5c10a21 0x283a5aec561168e))) (q (q (w 0x1a3433d4b5f816e 0xfdc4594b618686 0xab41514b6387ea 0x157459d4b6584ee) (w 0xa840e289849677 0xa120e2c2b3053e 0x2740744985813e 0xd4420d409d804a)) (q (w 0x12b405a841c96cf 0xd5c36586d496d3 0x12c340868696d7 0x47e08e811f026e) (w 0xa82591c1a11645 0xba41464b6d84f6 0x95a5b8c27916df 0x6b4143425784ce)))) (q (q (q (w 0x2dce11581f684cf 0x2dd62f0843f11b5 0x107a5bbc32b0a45 0x23ec28e4b7988a6) (w 0x10741d9835091f7 0x2df60ad80e296f7 0x2dfe28e85830f39 0x16da5c0c5650b69)) (q (w 0xd542954b8387ae 0x11f42448a7e970b 0x2e1e0d1897e94ff 0x28225c4c5cb0851) (w 0x180c3174a0987ba 0x1296252841c9717 0x240a5c6c5c70a55 0xff420d4b8f8c06))) (q (q (w 0x2e4e04580c89723 0x2aca5cac33d1061 0xfbc2134ab38aaa 0x2e3e3008b8e972f) (w 0x2e66342867f0091 0x8425cdc93f0f39 0x2e7621a8a1b0bb2 0x10d4217814901a9)) (q (w 0x2e7e1eb84f081ab 0x26325d0c2f51545 0x1a425d1c4c90996 0x170430f4ba5802e) (w 0x178c15d85f48c3f 0x27962c989e4974f 0xfdc5d4c6990191 0x271c2ec82a09757)))))) (q (q (q (q (q (w 0xd541b94bad81a2 0x2ec604080c8975f 0x2ece01783db175d 0x14c25dac43f0be9) (w 0x56c4654bb78366 0x25661eb89589773 0xa125ddc3ef13e9 0x240a3c0c2890f02)) (q (w 0x17d25dec5970b22 0x17ec30d4bbf88a2 0x8e449989031783 0x155e2ab8bc09787) (w 0xc445e0c3131205 0x133e2678aaa978b 0x6840c8826f0cd5 0x68c0ea4bc78d0e))) (q (q (w 0x2f2e0d185189793 0x1b525e6c8310b99 0x187c2884bcf8ab6 0x2e1e2b08b868c3f) (w 0xa125e8c4db0505 0x19cc33588310126 0x28c4184bd38d0e 0x2f5e144828317ab)) (q (w 0x240a5ecc09f0511 0x3ea261c4cb0986 0x5a41904bdb829a 0x240a5efc24517bb) (w 0x259c59f4be182d2 0x1b524b3c1a30672 0x187430d83a908fe 0x2f962fe861c97c7)))) (q (q (q (w 0x27f447f4be788fe 0x2943354be98172 0x2e447f4beb812a 0x10fc2f080d491ff) (w 0xff406a4bed87fa 0x22a616088a881ab 0x24ca5f7c3550859 0xa0a499c24b0ace)) (q (w 0x17845da4bf18332 0x2fce2cc8902976b 0x2fd62fd855f0c35 0x13c25fbcb33084d) (w 0x186a5fcc07100da 0x1c42dc4b5b96b6 0x5bc0314bfb80de 0x15f43124bfd82f6))) (q (q (w 0x6a4127457d8972 0x30060cc866c97ff 0x14525ffc1a317fd 0xa12601c2830b92) (w 0x20c43358c05812e 0x230a603c199035a 0x8642964c098b92 0x179c2174c0b843a)) (q (w 0x4f4339442f89b2 0x86c27984ef00ee 0x4140a081008bcf 0x229e15b88a68283) (w 0x303615b80cd0205 0x2502607c06f1319 0x123450b4941856e 0x30464b18282942f))))) (q (q (q (q (w 0x304e33386c30685 0xcc404784af0a29 0x712257c41b083a 0x131427641c58bda) (w 0x171430d4c158902 0x6a42b68c178506 0x121c24d8bce9833 0x9b44b1866d0c36)) (q (w 0xa0c04b80a90b8a 0x121c5f24bcf8512 0x124c04f8a2697cb 0x17bc22088fc9837) (w 0x3341524c1d81a2 0xb24131825500c6 0xa962c9852c84ab 0x2cba60fc5d50841))) (q (q (w 0xf5c2764b2f89fa 0x120426284ee9843 0x2c141f884108903 0x171c2884b058a1e) (w 0x6a45e84c238822 0x17ec2ad861a984b 0x9bc0498286984f 0x27cc30c4c298346)) (q (w 0xe6413e8a769857 0x30b6306800484fb 0x132429585c10c5d 0x23ec1174c2f86aa) (w 0x26ac31248fb8bbe 0x24a613c89289357 0x284a618c32d11bd 0x51406b4c338bf2)))) (q (q (q (w 0x51618087a081af 0x79a61ac3010529 0x106a61bc01b003e 0xd0446a4c398656) (w 0x206c323881e9877 0x19543258898987b 0x9043d74c3d987a 0x9043d44c3f9032)) (q (w 0x191c4354c419026 0x191c4424c4390de 0xbac5404c45910e 0x9e417682da988f) (w 0xc3c4844c498c1a 0x20b2626c2ed1897 0xbac1474c4f8c7a 0x2d365a687a698a3))) (q (q (w 0x13ba629c56112f1 0x15a44bc4c55891a 0x31660ca866c98af 0xa82599cb330855) (w 0x7c1514c5b81ae 0x2dec20f4c5d803a 0x1d9c17d87a896f7 0x31860d4897e98bf)) (q (w 0x17e43174c638aca 0xcd419e88b298cb 0x31a6458897898cf 0x27aa635cc2717c5) (w 0xf6427849eb89f6 0xf640b484f298db 0x31c613c890898df 0x2422639c593185d))))))) (q (q (q (q (q (q (w 0x178c6184c7584f6 0x31e6179862498ef 0x18a63dc27b1489 0x841af40638422) (w 0x176414c843886bf 0x2c160cc8b048533 0x2daa5bbcb770d81 0x35a5b5c4c9098a)) (q (w 0x9ec14f4c7d8bde 0x2e365c6842a98ff 0x15845e54c8186aa 0x320e24589769797) (w 0x32163df8c730f89 0x2da2643c0150161 0x17744d04b698ba2 0xcf40d685148bbb))) (q (q (w 0x644122866e9913 0x1bd2337c0a9012e 0x1bd614282830152 0x1a42458c8b11121) (w 0x50406c4c8b8012 0x3236047810081b3 0x323e27d83390a29 0x2c42648c499081d)) (q (w 0x19d436786db06ae 0x19ca588c3f107e6 0x324e190830b02d2 0xd8a1b0c02106c1) (w 0x2b7c57d43638042 0x2bee059893095bf 0x2da264ac0b90e3d 0x2a743d04b69889e)))) (q (q (q (w 0x2abe2ef8aae992f 0x271a238c60308e1 0x174c14c49c78bde 0x326613589848533) (w 0x34a64dc5fd16a9 0x180c26740d38bde 0x2dae1e18b6a899f 0x1342535c3c314d5)) (q (w 0xf0c26144d18786 0x28261df8a088987 0x2e8a5dec3c51779 0xf0c53c4ba38786) (w 0x179e56a85e694f3 0x2f0a55ec3c31579 0xde435e4bc38496 0x1a261e186888d7b))) (q (q (w 0x30c264ec60f1211 0xb45004c9f8bda 0x29f60cf8a7c9943 0x1f62648c0a11921) (w 0x10dc0b54ca384ee 0x6840c8866c82d7 0x31460598c50886f 0xa241418bd518d5)) (q (w 0x15ac23f890297ab 0x17e461389790c3a 0x329e2478620994b 0x184c46e4ca98ad6) (w 0x17bc1fe80d31957 0x153c2184cad84f6 0x184c08782da8863 0x1bf602b86fc8a9f))))) (q (q (q (q (w 0x18ba638cc710525 0xce46114caf844a 0x2d9e1fe8b669963 0x29aa53ec33914f9) (w 0x298211bc249046e 0x2c141434cb3812a 0x1892582c0a704ce 0x32d618385830c16)) (q (w 0x2a5c65bc0a91061 0xc841448283048a 0x1e4c63987969973 0x28060178a009977) (w 0xd7a48bc9170525 0x146265ec44908ba 0x48c20f4cbf8ac2 0x32ec3c84cc18836))) (q (q (w 0x32ee3c687830f16 0x330e3e682470ef1 0x29763c98a5d0f99 0x2bc04d87ef1761) (w 0x2ab65568a968fdf 0x31fa662c09b0cd5 0x2f2a15ac5e3056a 0xc40ec4bcb8672)) (q (w 0x33262458620998f 0x812665c1310e11 0xa32666c23b0336 0xaac4754ccf8556) (w 0x334e11f890299a3 0x72a66ac2ab16e1 0x8640eb41cb8a4e 0x122c19c8a3a99af)))) (q (q (q (w 0x336e0b4868e99b3 0x33764188bf10cd9 0x19ca66fc02903b5 0x2f72670c0291062) (w 0xa3a5eeca97047e 0x1dc4814ce385da 0x26ce2f789b299cb 0x339e13b82ad051d)) (q (w 0x33a613b82ad0519 0x22e2675c0b50e11 0x2fac3434ced84ee 0x33c6061842c99df) (w 0x1b52679c4ff031d 0x170c5554cf5886e 0x33e60598ce699ef 0x25c265bccb70511))) (q (q (w 0x154c1034cfb8992 0xacc0bb832899fb 0xa7c63e892a99ff 0xf740af84f098fb) (w 0x159c24d86209a03 0x34162b386209a07 0x6ba683c355084d 0x852684c0030d4e)) (q (w 0x30c49541f983f2 0x2bca686c1b31a17 0x92c1904af387ba 0x26ba688c1691a1f) (w 0x14ea4d7c5ef04f6 0xc1467c453b8bda 0x344e15c88f499f3 0x34562ef82cd11d9)))))) (q (q (q (q (q (w 0x189268bc3391351 0x12dc3844d198afe 0x13bc1cf84f09a37 0x1e9c5608866873f) (w 0x347e323876e9a3b 0x29c63d98a711131 0x239a690c5830f41 0x34964848d2384f6)) (q (w 0x32b63ec832d1959 0x349e06984731871 0x2282694c5bb0a39 0xae45df48a1887a) (w 0x34b615c8bb49a57 0x2702697cc5d14ed 0x6643804d31814e 0x34ce1cc8a768e03))) (q (q (w 0x169c3714d3588ea 0x34de30789a08b4f 0x235a377c6e10ddd 0x1b8450d48d78dc2) (w 0x252637089489437 0x1b5a129c6e104a5 0x1b8412b46d78dc2 0x71637081c484af)) (q (w 0x2e725fec6e117f9 0x1b844d54b9d8dc2 0x18e37080629357 0x249212ac6e104a9) (w 0xff445046e18dc2 0x135a492c4ad1143 0x293c3bb4d398de2 0x2c0c28d4d3b947e)))) (q (q (q (w 0x34fe0b380e69a7b 0x24aa6a0c241151d 0x11342fa4d438366 0x351e10d8bd29a8b) (w 0x352600e801f1255 0x10d600e80210869 0x176a6a5c3071581 0x39a6a6c60f04f6)) (q (w 0x2b7c28e4d4f8186 0x354e0d189809aa3 0x249649280bb083d 0x355623d832b0845) (w 0xd346abc3990655 0x236a6adc5211ab3 0xb6a46dc43b065a 0x7043814d5d85e6))) (q (q (w 0x358668d80049abf 0x18926b1c27b054d 0x320c0024d65953a 0x359e2c281f69907) (w 0x10da492c34b1249 0x34a429a4d698136 0x1bbc13088d09ad7 0x35b61798c4a91a3)) (q (w 0x16fa505ca0b03a5 0x32f429c44f789ee 0x2e0e1238b828a73 0x107a6b7c03b0e05) (w 0xcb460e4d718656 0x112415d8bac9ae7 0x35d662e8948975b 0x98613081750771))))) (q (q (q (q (w 0x35621dcc25703d1 0x5d438144a7894e 0x271616689c49aef 0xdfa4a9c44112a5) (w 0x3445b6437f8656 0x5fc0b887029af3 0x10dc19986d482e3 0xadc0e1892a9af7)) (q (w 0x35fe1968b9c9afb 0x13ba6c0c32d11f9 0x10cc260841d08f6 0x34444814d8387fa) (w 0x155c0ab8b289b0b 0x361e4dc8d111706 0x36261b8896f0065 0x20d26c5c0f90541))) (q (q (w 0xbbc4844d8d8892 0xa44184d8f861e 0x2a4c2e482829b23 0x23c44364d938336) (w 0x19cc418828290db 0xc44190831302d2 0x23ea6cac19b0476 0x364c4338d979ad6)) (q (w 0x2d0438f4d998bda 0x30c4b84d9b88aa 0x367643784c90542 0x17b46cfc60d14ed) (w 0x366c0028da184f6 0xaec2f6827b18ba 0x368e07982a09b37 0x36826cdcd9b1895)))) (q (q (q (w 0x36962f6827b18ba 0x270a6d3c2bb1896 0x13b423d89ab0aa6 0xf5c47d88170346) (w 0x132440686471036 0x29046324da99022 0x1dfc2648da9103e 0x11742f68d9b1026)) (q (w 0x8ba520c455197a 0x1e6423d89ab0aee 0xf5c3e48a7d09da 0x1f4432387cd11f6) (w 0x2d043e187bf0ef2 0x29043e287c30992 0x115465e845d0bda 0x22145e58880845f))) (q (q (w 0x26ae432884111f6 0x1f1c6c98d6b1101 0x83c3174a418f1a 0x8bc4164bcb995e) (w 0x36844c08908845f 0x191c47d88910346 0x365c4484d6b8e5e 0x35ac4b3c89f12ce)) (q (w 0x22243cb884b10e2 0x11742f6822f0fa6 0x21f2117c455197a 0x312c13d82f31b3a) (w 0x2d043c44d6b8bda 0x36646c787a69b27 0x35ae6b58d931682 0x26ac5208d8f0f55))))))))) (q (q (q (q (q (q (q (q (w 0x35ac3c68d6d110e 0x29f444849ab8bda 0x191c3da889b11f6 0x259c438884b060e) (w 0x22243cb884b10e2 0x205a4b3c5ed1356 0x1e7c40d88fb14fa 0x2d0440f83070c8e)) (q (w 0x1dfc40a8811101a 0x29f43e4479f9042 0x191c3cc87cd11f6 0x1f0c5a087d1060e) (w 0x1f1c3e987790f7e 0xaec117879f12ce 0x8be22a8cbd08ba 0x1d4c3cfc4c911e1))) (q (q (w 0x1daa40dc78b0f12 0x1d824b3c8750f3e 0x1dca4d5c83f0f3e 0x369c43e8a418f3e) (w 0x13240b08b9e94fb 0x218c41e876510d6 0x29f622a845d14fa 0x290643e8a4110dd)) (q (w 0x1154520864714f9 0x2d0461987649483 0x290622a8a4114fb 0x221a6b5c1a30511) (w 0x220447d8647168a 0x21943b480ad1ad6 0x115465e8a410f1a 0xfbc0568a869483)))) (q (q (q (w 0x21fc4388775150f 0x290622a8a411112 0x20544088a870eb9 0x8bc22a8a411026) (w 0x1f0c3cf87569483 0x1f1c3dd87d30f8a 0x20d422a822f1482 0x17b429c422f9b1a)) (q (w 0x8bc41a85398386 0x240407784e0845f 0x2a1e2dd85349483 0x8be1178a411069) (w 0x251a520c5ed0541 0x230c400434f869e 0x312a65ec30f0f72 0x2d040024d6d84f6))) (q (q (w 0x365e00f82a69b1f 0x183413d85ed14ee 0x366e4a386629b33 0x26d619c8a571369) (w 0x29b427e84ff14fd 0x366252bc515136a 0x17c4201845f01a2 0xc3c3dc4a6d845e)) (q (w 0x363c5368c4a94ff 0x3676460890894db 0x68c52b4da78f7a 0x2bc1444da98672) (w 0x22dc3314dab8342 0xccc6c3838a9b5b 0x18842fd85fd145a 0x227c59f848b1476))))) (q (q (q (q (w 0x212c6d488911b5a 0x29b43e9885f0f2e 0x1e72199c22f0be2 0xc3c536c7f71b2a) (w 0xc3c3be4dab9b56 0x36ae53f8dab1b5b 0x36be3da89971011 0x282c0ab816919c1)) (q (w 0x8ec0cd89df1192 0x217413d82ef0f66 0x36c6187880699c3 0x189433185ad192d) (w 0x36ce306871f096e 0x198a6dac0b50e3d 0x2e626dbc6250afe 0x333410183ad001e))) (q (q (w 0x5a41bc82d903d6 0xc8414485c502ae 0xc4411d819b1192 0x36cc007c60d022a) (w 0x8bc2f8827b1226 0x1fea6dcc3330f7a 0x30242894dbb861e 0x15fc2bc8adf149e)) (q (w 0x189433185530b5a 0xd42527c4b70be2 0x51c6ac83b7876e 0x2d409886090c16) (w 0x66c1064147896e 0x189452785530476 0x3e40988045028e 0x4ba106c4b7016a)))) (q (q (q (w 0x182c6d18a41133e 0x2002304c5ed0bae 0x1fd453685c91912 0x7ec4cb88c90af2) (w 0x18243128a4f0cc6 0x36ec05a84b7041a 0x8bc6dc83330be2 0x36e453f8db91b5a)) (q (w 0x66c2dd8a5495bf 0x18346d986250476 0x198c25b87970bda 0x18245274a5590e2) (w 0x29544048997041a 0x1e5c43880b5096e 0x8bc2f88adf0fa6 0xc3c3ce420d8666))) (q (q (w 0x1fd466f8a6c8c13 0x18244cb823b0336 0x36b43cb4a4f9b5e 0x1f4a536ca4f14ab) (w 0xbcc5368adf94fe 0x2f2a106c20d060e 0x361c5e54da389ce 0x11fc247853f1b5f)) (q (w 0x28ac4bc84c91516 0x1e943d48db38bf2 0x126dcc7b30f46 0x36fe23d8dbd9456) (w 0x1c126cbc01d1b2d 0x287c6cb86ef0baa 0x1aca6cbc0b504f6 0x4c402281f100ae)))))) (q (q (q (q (q (w 0x5340ab816906f2 0x232419085c504da 0x365c6dc823b0336 0x1c7c22080b51b7e) (w 0xb542f685270622 0x15a45e540459342 0x13243bb853f0263 0x365c545847f091e)) (q (w 0x17e451589790f16 0x1e243ca84411b7e 0x17b429380450f2e 0x2f2a022c20d0666) (w 0x123c29f89031a22 0xc4c515897908fe 0x1f142648a8b195e 0x1f443e185f90882))) (q (q (w 0x149c02287c10fa6 0x1df2022c20d0666 0x292c632853f1b5e 0x11fc247830f0fea) (w 0x17e4515897906f2 0x36be6dd84411b62 0x260430d81a31161 0x1e5c44f88090bfe)) (q (w 0x22c656f85271b5e 0x15a423f848f1b45 0x25e44ef8da397ea 0x21bc3d385f91456) (w 0x13245214daf8f12 0xc44424887d19c2 0x28ac6d1897899c3 0xc842e285cb19c2)))) (q (q (q (w 0x149c6dc823b1192 0x4c2670c2ef0bda 0x2fd4264847f091e 0x1ddc2fc8a2b12f2) (w 0x110467087950f16 0x4c617785271b5e 0x11fc2478d910da9 0x8ec0cd88c903b6)) (q (w 0x227c3da8a2d17ea 0x4c442f87971096 0x32bc481413185de 0x139c2af815702d2) (w 0x186c4ef847f091e 0x1f443cc85f91456 0x4c43e087d30ef2 0x834458804505de))) (q (q (w 0xecc25e40458666 0x2ab2098cd9b1582 0xc440ea826d02d2 0x8ec0cd88c913be) (w 0x176c20081310eaa 0x1d4c3b18da90ed6 0x100c50b845f0ec2 0x36da106c5f10a4e)) (q (w 0x11d4098433388f6 0x68c3d38d1d10ce 0x1d940b08cb913be 0x18342f8884d0f12) (w 0x68c6a88d3a8263 0x1e940b08cb91372 0x105c2ed44018eaa 0x18945438662882f))))) (q (q (q (q (w 0x4c4220835f082e 0x4c630685f1041a 0x105c3da8d191135 0x58443889df1372) (w 0x4c43cb8775142e 0xecc1a741318c1a 0x64c336420d9b36 0x26fc4da80990156)) (q (w 0x834560434f891a 0x2a5c1a787c9041b 0x123463789cf0f9a 0x1f4c3e085f10806) (w 0x36da1a7c7bf02c2 0x17c41a787c3082e 0x105e11d89d2869f 0x1de43ab834f0f32))) (q (q (w 0x17b413d860d0262 0x1dd2098c045045e 0x19ba1a7ca170eb6 0xc2c46089d3061a) (w 0x217c3ba88091302 0x2b7c337ca551896 0x19b2098c0450262 0x9bc0b48a970052)) (q (w 0x23244ef8a0b04da 0x1d54068823b0336 0x1d843ba87530ec6 0x17c42018a1708be) (w 0x1d8466f86909163 0xa24136826f02c2 0x8ec0cd88c90642 0x32dc14144018802)))) (q (q (q (w 0x295445b8a3e94ab 0x8fc1208a970f26 0x1ddc3a981610642 0x1ed2200c4010f0a) (w 0x10043cb8775082e 0x36c13d82f11162 0x114117866f0bda 0xbc453f422f8262)) (q (w 0x1d5c4e9823b0f32 0x4c411787d30ef2 0x2d043b94131808a 0x83a200ca17045f) (w 0x11fc247853f1b0e 0x25e43b38a8b0cdf 0x1dcc22085f91456 0x22c63b287610ec6))) (q (q (w 0x32e44ef81a314e1 0x30cc0b0885d1372 0x149c18888b114e3 0x1e5461987529163) (w 0x22c620088b1150f 0x31bc11a8a151319 0x232c24989d3027a 0x212c3ba889f02c2)) (q (w 0x22c6458885f0f2e 0x2ab63e88c330ead 0x4c44588adf8fa6 0x7c6d04045808a) (w 0x13244b880c3054e 0x9ec22385ed0dce 0x22c61e08a728263 0x2302539c4c9172d))))))) (q (q (q (q (q (q (w 0x1ff433989811ad2 0x5a44588a7310a2 0x22c45394b9782ae 0xc3c12283130ffa) (w 0xc440988b970642 0x4c622383650a4e 0x2ec4064808b0509 0x25c41ac86cd172f)) (q (w 0x1e2c366c4c914e6 0xd9429380db0262 0x114c38f8313088e 0x32de3978da08263) (w 0x260418584a31181 0x55c0b48cb71012 0x128a65bc87110be 0x20244c088c1061a))) (q (q (w 0x226c3da82610dde 0x26e412282350476 0x269c4388cb70642 0x4c442f872f0f2e) (w 0x21f2098c04508a6 0x83a251cb410d9a 0x11fc247853f1b0a 0x28ac4bc8c65041f)) (q (w 0x213443784c90622 0x128e18984a310c6 0x26c1d38cf50505 0x18842fd85fd196f) (w 0x2cfc5138a3b12c6 0x1e5c44f88710916 0x36c09884a310be 0x114c22383650a4e)))) (q (q (q (w 0x1b343b34131808a 0x2762366c313142e 0x26e41cf84f1048a 0x1324670c1610642) (w 0x1b34431884d0eca 0x33d6189881b0622 0x33d43ba8a1710e1 0xd9429380db0262)) (q (w 0x4c60228453088e 0x15141898b930b99 0x1b622a2c6011516 0x2e4e277839f08fa) (w 0x55c0b483111161 0x1b3c34e85451726 0x29cc4b883590d92 0x1f143e184c907de))) (q (q (w 0x114c09887c10fa6 0x36c0228365088e 0xbc456040458a4e 0x15161378c048263) (w 0x19ca367c43714a9 0x2a5a5c9c14f02ba 0x1144164c05848a 0x64434840459016)) (q (w 0xfdc14282830342 0x1a5c5d84d198b96 0x170c14286f50852 0x31b237ac5450b8a) (w 0x32bc3394d1d82be 0x1bd62a286cf0dea 0x70c2f6897d0c5d 0x327c022497d8992))))) (q (q (q (q (w 0x354613b8c50808b 0x23a26b4cd930f29 0x2902474c0d1055a 0x114520c2ad04ee) (w 0x21f467d886e9b0b 0x3bc1484a7d94fa 0xab413b8d851b0f 0x277c3da4045808a)) (q (w 0x8ac0e447b58606 0x364615382d91b0b 0x364e2f7860d05e6 0x366e15380610391) (w 0x11046d58a6d0f85 0x364c6254a6d888e 0x36a43b54d93808a 0x1d5c3b187650ec2))) (q (q (w 0x1ef450b871e9b43 0xd3c3fd4da38e12 0x368a1a7c30f0f72 0x14726c9c4411b26) (w 0x208c1eb8cbd153a 0x4bc23d84ed1226 0xd3c260885b060e 0x176413d843914da)) (q (w 0x3dc07c8d9304d2 0x111c1b084410bde 0x12a46db40f7808a 0x24ac0e480610792) (w 0x10e4536834f060e 0x364c2eb85d904f6 0x1104223836101ee 0x3de2f880450bde)))) (q (q (q (w 0x2ec40b48699152d 0x13244e8897109de 0x2e62536cb150626 0x171405783ad06f2) (w 0x3334144820302d2 0x66c11d89df1192 0x7ac08a87a1075b 0xc4c30682f305b2)) (q (w 0x3c3d34b158622 0x1ef41798b15001f 0xe641308702962b 0x98631284b90cc6) (w 0x91c2da85930dc5 0x43c1308553153a 0x231c2f88d5d0e26 0x2c54179860d12be))) (q (q (w 0x11407b85f108be 0x2a7600d8d6e84c3 0x2c56495822b05b1 0xc4c5cb869917b9) (w 0x986130891297bb 0x3e179800f0f85 0x1a2c1d2869b1761 0x2f744b84cbd971e)) (q (w 0x292c3fe8d6f8ff6 0x364e18787b90fee 0x312a6d4c5cf1b6d 0x33343de426184c2) (w 0x15fc16c81eb0f42 0xbcc31285530cc6 0x29fa666c4b70c1a 0x51c6db4a4f949e)))))) (q (q (q (q (q (w 0x36a46c5804301f6 0x2d42298307143e 0x33345274043896e 0x10b20a3c4530be2) (w 0x1ddc1aa84c917ba 0x1de43c287830f16 0x114c02181470f22 0x17c402280db04c2)) (q (w 0x285c431404381ee 0x1d52130c7c50ece 0x1d5a6c5ca1717ba 0x362c6d5c799082e) (w 0x132453989710782 0x105c3d34d8b84c2 0x36426c5cd8b0eca 0x17c4536847b1b52))) (q (q (w 0xd3c6d7c2f10c1a 0x1bd26dccd8b04c2 0xc841898dc1848a 0x1d944268dc382c2) (w 0x9842648db90f86 0x1d9c20b87a89b8b 0x372668e86f49b8f 0x13243aa87a30f4a)) (q (w 0x9b41378c8a9b97 0x274c645c28903b6 0x372c11d819b1192 0x36ae1898dc71b56) (w 0x15144e986cf1809 0x372e3e288510ece 0x1db46e6c3550ec1 0xd5468c84269b9f)))) (q (q (q (w 0x36c3b687611ba3 0x2b546e04dd38992 0x36c6e9816113a6 0x1b6a6e0c4c90626) (w 0x1664510868f073e 0x30bc1aa8d1d02c2 0x1f043e587bf0eae 0x132418983111b82)) (q (w 0x371420184531b96 0x10c07b804501b6 0xe7c2cc8b289b8b 0x347461783131146) (w 0x58426484530f06 0x1e143a9878b1036 0x1140218dc50f22 0xccc536404381ee))) (q (q (w 0x18243fe87fb060e 0xcce2f88d93061e 0x293c594c3071b6d 0x36c1998453096e) (w 0x370453f43338be2 0xd3c20184531b96 0x175c13d8dad0666 0x268402280f70086)) (q (w 0x1b6036816a8087 0x1ea2021c0431059 0xb640f583ad19f6 0xbcc00783130622) (w 0x1822007c1150c1a 0x36c0a3800f1b26 0x1b9c536871e801f 0x18343778a1f08f6))))) (q (q (q (q (w 0x1fea07bc30701b6 0x1ff4525814792e2 0x267a07bc0f7061e 0x3334199812f0c16) (w 0x3bc06885f1096e 0xc1c07b804301e6 0x34400e80c3001e 0xcca007c04301de)) (q (w 0x10c06885d704f6 0x1f0c22987be81df 0x1324216897106aa 0x3c07bc7cb0f8a) (w 0x344061804501de 0x3e4d089130086 0x362c20184531b55 0xc4c37a40ef81b6))) (q (q (w 0x10b44b883c10eca 0x372a199c2610992 0xeb620184531b82 0x231c38180650665) (w 0xeb41a7860d05e2 0x33400e80c301b6 0x10c068800f01de 0x30c02280f7008a)) (q (w 0x1e0a07bc04301a2 0x206c264845317de 0x11407b87910f16 0x3c02180d10186) (w 0x19cc265842c81ef 0x114c42586cf06aa 0x274c4388245046a 0x21fc3ba8a170a8a)))) (q (q (q (w 0x1f4c42f8797112e 0x30c022800f01ee 0x3e416804301a2 0x10e31285790cc5) (w 0x363c007c00f1015 0x26c6bd828281ef 0x17142fd85fd1476 0x212c59f848b144e)) (q (w 0x3c07b885f113e 0x2f844ef40f7888e 0x3dc38f433397ea 0x32dc31040f78882) (w 0x17142fd85fd1492 0x21fc59f848b144e 0xeb66c7885f113e 0x15e636c8697172d))) (q (q (w 0x123c23f84290b32 0x132468c83131516 0x218c42685f91456 0x10a2305c86910de) (w 0x1ecc2648d1917ba 0x13246e846f590fa 0xccc3d487a31037 0x1bd4515847f091e)) (q (w 0x365237ac3130622 0x1ebc11d819b19be 0x212237ac6f5108a 0x76a40dc87d1036) (w 0x240c0d1824517f2 0x319455585990716 0x1324373499f8bf2 0x123c23f899f143f)))))))) (q (q (q (q (q (q (q (w 0x25e451583110626 0x7ec08a80db1036 0xc443378c649037 0x2252337c9791456) (w 0x206c42288771b66 0xeb430584530dea 0x1bd606d8045022a 0x214440dcc2f1075)) (q (w 0x114c37a83c510ae 0xeb408a80db0c16 0x1bd6022800f01ee 0x1a2c0dc82250a61) (w 0x28042658b970d36 0x212c1aa84270856 0x21fc4388d1908a6 0xeb437a885f112e))) (q (q (w 0x45402280db01ee 0x1a645cb40f7801e 0x10b437acbe3075b 0x132454583550b32) (w 0x1104229878b0f06 0xc4c2fc8b410f12 0x1e5c3c887850f2a 0x3c02280db01ee)) (q (w 0x217e2458a6c81ef 0x1ef244bcba9152d 0x30cc43740f781ee 0x37244244a4f8eca) (w 0x1db25d4c4c90ee6 0x25e4247847f133e 0xc4c5d48c331456 0x215a5d4c4c90622)))) (q (q (q (w 0x7ec5d483c51036 0x110406d8dcb01de 0x2a1c2008a4f08a6 0x151436785e681df) (w 0x1dd40b0849313a6 0x2b7c0778797113e 0x20b4007804501ee 0x9ec6c8400f9016)) (q (w 0x363207bc60d01df 0x361414f481b801e 0x1834179827b05b2 0x100c22f85e30576) (w 0x3c02288291896 0x115443148299036 0x31cc621487b90f6 0x115456fc869107a))) (q (q (w 0x21ec4858615106a 0x3c022881b1052 0x20a650b87709037 0x347a5d4ca170ecd) (w 0x1324478876d18e6 0x112422e89ab1752 0x2b7c43d48299052 0x242c41a844908aa)) (q (w 0x3c022881b1052 0x227240dc9a10c2a 0x2d0443e48299682 0x22761aa8a7290f7) (w 0x2252485c44910f6 0x2d0442449ab9682 0x20a422e89ab1216 0x242e22a871e9053))))) (q (q (q (q (w 0x206c4d08829106a 0x1f4240dc00f008a 0x1f3432388299682 0x117422a8c850f86) (w 0x1f3c3e987cb0892 0x20b400780451036 0x31cc5a08c3c8fa7 0x1154409880d1022)) (q (w 0x205440c844908ba 0x3c3e9881d1042 0xab447c400f808a 0x206e18787fc8fa7) (w 0x105e30484170eb5 0x33e4674830305da 0x17bc474481d801e 0x3c5a0887d11d3))) (q (q (w 0x12343b948f9903a 0x2d046d88c5114da 0x23e4156827701b6 0x1c7a40ec00f103a) (w 0x33e438448f9816e 0x274c11d860895bf 0x23e4673830305da 0x23a40074adf95be)) (q (w 0x1d9c18087a89753 0x123c23f84930666 0xc446738a2b0626 0x21f44288863016e) (w 0x3c40e8adf1752 0x11fc5ef890297c3 0x31945158599091e 0x30f6434886f109a)))) (q (q (q (w 0x310e23f8a011205 0x32de18782eb1211 0xd542cc848f1885 0x1d8c3b08c651456) (w 0x310e26487730eda 0x232c3d982e91b61 0x32dc621816113be 0x30f422980b719ce)) (q (w 0x2f8426483110626 0x3c022881d15be 0x2ea43cf878a903b 0x20740078cf90ea6) (w 0x2b7e40e84031ad2 0x1df417682eb150d 0x1e2405b8ce7061e 0x20b440e800f15be))) (q (q (w 0x1a2c3008cae903b 0x1a5c34d84710db2 0x2ec40af8117073a 0x13b4207840d0266) (w 0x13241f7897109de 0x1d7424688e91026 0x57e40780db19f2 0x3c0af8b41103d)) (q (w 0x20420afc81d102a 0xab413b815f1176 0xa3a0afc81d001e 0x1234207808f0f6a) (w 0x9dc67c877502c2 0xbac14a47b5855a 0xab430e85ff1012 0x9145d14809913e)))))) (q (q (q (q (q (w 0x285446583210436 0x23c404877502c2 0x1ed444f848b13ea 0x3c5d4887f07de) (w 0x57c3cb88211112 0x1e5c45d88708f2f 0x57c00782ad04ee 0x57e2f789ac801f)) (q (w 0xc3c401479781a2 0x117c6b687968f6b 0x285c3b647978806 0x1e5c00748098f96) (w 0x35246af892a8f2f 0x5d440ec16d101f 0x369a410c00f056e 0xadc41080fb011e))) (q (q (w 0x208613d800f007e 0x20843848a1714fd 0x1e5c00789ad04f6 0x2dcc0918da89043) (w 0x7c1ca82d91aba 0x3ec17985cf0ba6 0xbcc49a880f02ea 0x2f6a091c2b71256)) (q (w 0x11ec20784ef011e 0x2f743ce83071b52 0x1fdc52583ef0852 0xc3c09187b90ffa) (w 0xfc22382b701b6 0x2086410800f0f2e 0x22263e48afd0a35 0x1c224d6cc550ead)))) (q (q (q (w 0x98426489ad142e 0x32421449ad8806 0x2a5c142869904de 0x3ec3ab8763011e) (w 0x26b40a6816902c2 0x98426483ef0626 0x100c15b80db1042 0x3c3cb803f088e)) (q (w 0x26b601f83b89043 0x2b3430086031789 0x21444d688791556 0x206a4fac06512e2) (w 0x27d4381897118f6 0xd5c29849f5856e 0x2a5c14f86cb0366 0x1944d688790b26))) (q (q (w 0xadc13d8c7b0e06 0x206c26483c306ca 0x21da1abc9f50992 0xa6c0f249ad99f6) (w 0x111c06189ad06ae 0x208400e80cd008a 0x3c15b8797007e 0x8bc50b882883cb)) (q (w 0x7960f28d8e86af 0x3ea3cbc4410e3d 0x30da410c03902ea 0x189433187030b7a) (w 0x16a430682f3126a 0xcbc3824829896e 0x27d61aa83708e0b 0x1fea40ec81d01f5))))) (q (q (q (q (w 0x2856220830f135e 0x1c24477c47b11dd 0x2a1e15b8d490e0a 0x288468e839f1781) (w 0x58461785990b36 0x1efc3ab87c506aa 0x166436d4adf8f82 0x2e3c34784810c5e)) (q (w 0x2bf61cf8ad50ece 0x1b9c0d9835517ed 0x285415b892b1046 0x20a25d1c1e5001e) (w 0x20a615b80b51042 0x1adc45b8bff1115 0x224c1888a5500ae 0xc845cf8313152e))) (q (q (w 0x20a43b681611a3a 0x215c43488450f6a 0x3c0228ba30f96 0xc3c52548b783ca) (w 0x1e5c22f88291747 0x1e5e45b81e5001e 0x2a4279849113ed 0x1724280828514f2)) (q (w 0x18b449581b30a5a 0x1d9c0b085450622 0x285443b87c5107e 0x132426283c3056e) (w 0x3c02288b70f2e 0x259448143c383ca 0x1e5e1888077171e 0xf0e0f2875f0785)))) (q (q (q (w 0x189433185bd03d1 0x16f625b860d05e6 0xc3c3fa8bef0ff9 0x20a65d1875f8f6a) (w 0x3474189831115f9 0x22de41f876702c2 0xc84278839f19c9 0xc440b083130b32)) (q (w 0xfd41e08dcf0c5e 0x22dc214842d0b86 0x2a462c824e942b 0x15c14282830d6e) (w 0x2e7c2e58311152e 0xc8421483131a3a 0x21dc3b681610a8a 0x28543e58857108a))) (q (q (w 0x20a42de8a1f049f 0x21aa2dec1cd08be 0x10a42e18aab0772 0x114c43188690992) (w 0x34406680f50b7a 0x1141e180c3003a 0x7960f2800f056e 0xb7c177839516e5)) (q (w 0xa8408689350b9e 0x20846a4892b101e 0x2d41e1c27b056e 0xde42cc86768b7b) (w 0x31945cb83a908fe 0xc4c4bc8a2b0bf2 0x1d7c3da8a7f1b62 0xd545f188488cef))))))) (q (q (q (q (q (q (w 0x2a2c1bc84270b32 0x23c14285c50b96 0x22dc5cb8699150e 0x1ade06d8adf0626) (w 0x1adc44a8c330ed9 0x36c33b85bd049e 0x5a463645bd839a 0x123c23f85991206)) (q (w 0x28ac63283110626 0x19de428887d107e 0xa0c1428693190d 0x18bc424859917c6) (w 0x170c1fb83c106aa 0x19dc214842d0b96 0xc4c657820e8cef 0x17e45158c6512f2))) (q (q (w 0x83e33b8857112a 0x1f2c3df8bef0f89 0x83e1278115041e 0x2a2a0f2c1e50cbd) (w 0xe7c36c465f8b32 0x2a2c06485990d2e 0x109c2e183f70626 0x13241aa842d1442)) (q (w 0x794405467782c2 0x171c6a1852e83cb 0x57c00746b7884e 0x22ec22f415f84ee) (w 0x57c13b800f056e 0x23c438f475f83ca 0x23c411748b78e12 0xadc6a888b6942b)))) (q (q (q (w 0x2cc410881c916f 0x23c43fd481d856e 0x22dc40e875b061e 0x57c50f803f08a6) (w 0x57e0f2875f001e 0x2dc13b82b70521 0xadc6c3815e8eb7 0x202c0f28277001e)) (q (w 0x19ac35481ba82bf 0x77e12b81de83cb 0x246a0afc15f1059 0xf0c625475f98e6) (w 0x1e7c38443c3801e 0x11241e186e70e3e 0x1f321e1c15f08aa 0xf0c405479f990a))) (q (q (w 0x112622486e68787 0x208c63983b91235 0x33400e845d056e 0x57c007844901ea) (w 0x3e02286e30786 0x2744323848b0009 0x1c7c4118c731236 0x115422e8449011e)) (q (w 0x57c022800f0dc6 0x167a007c9a1105a 0xcb450d40458dee 0x3442f7800f02bf) (w 0x17bc0688d9a8773 0xcb44e343c38a4e 0xf0c1dc44498bb2 0x2bb21dcc00f0892))))) (q (q (q (q (w 0xab43de43c3898a 0xee61dc86e6903b 0xc4c12283ad152d 0x6cc63a82a6875b) (w 0xc82410c02303b2 0xeb441080fd029a 0x13244b8830f001e 0x208606d8a730782)) (q (w 0x1e543be830701ed 0x36c5ee88210eee 0xc3c26489710a4e 0x208653983c11682) (w 0x1f4407bc2f301ed 0xc3c29388210f72 0x20861dc82ad1682 0x1a743638bb115a5))) (q (q (w 0x18bc3008a7b0daa 0x7640d181a10a52 0xd541e084c903b6 0x240a34ec47d0912) (w 0x1a745fc8cbd0cbe 0x29b41d6848908fa 0x25c41f783130622 0xeb653983c10992)) (q (w 0x25ca32fc0db1226 0x10c31287c90aa6 0x36bc536879908f6 0x1de43dc87d105e6) (w 0x20842e985cf0cbe 0x149c06d830f1682 0x197e41a83b9055a 0x23c413d8db90ea5)))) (q (q (q (w 0x100c2938357069e 0x1dc21a7c4c9084a 0x36c32f834f10da 0xee426482ad0806) (w 0xee426483ef1486 0x1841e48432869f 0x1860e485d50c26 0x72630682f101dd)) (q (w 0x202a1dcc2450ce5 0x149c07b434f869e 0x3b400286e70bde 0x36c1d68b41069e) (w 0x2074156834f0182 0x23c1568da71226 0x3332060c80b069e 0x3b638f827b055a))) (q (q (w 0xea423f8a25133d 0x17e4515861b07fa 0xc443d987a70f4a 0x53437d40f78626) (w 0x66c4ef8a0b069f 0x17bc07b865f8476 0xea423f899e81ef 0x17e4515861b0992)) (q (w 0xc443d987a50f52 0xd3c0ed469d8626 0xd3e11d819b13be 0x3de1a780f70d39) (w 0x17bc153806101dd 0x365a030c2ef04f6 0xbbc37dc005148e 0x17446df841c8ee3)))))) (q (q (q (q (q (w 0x3dc030860b0ee2 0x9ec293800f01b6 0x3040768061822a 0x107c1a58d3a81ef) (w 0x23f41fe8cb906c2 0x1d543d387a502c2 0x207629385ef0392 0x1d543d284c91b85)) (q (w 0x346c3b248219b8e 0x7246d488ef10db 0xab42938dcb0992 0x207441082f10182) (w 0x3c1a780c101b6 0xe7c4fb41c981ee 0x1c240b085450902 0xf142e482830342))) (q (q (w 0xa9c0d985310a5e 0xff41a984330982 0x12062f78a4f11fa 0x12043b384c9133d) (w 0x186c51583a908fe 0x29c43b187730bf2 0x3dc0e483110626 0x9ec060800f069e)) (q (w 0x66c64588c881ef 0x1dc434e41c98476 0x149c06d860b0392 0xbbc6cb4481822a) (w 0x3b4240469d8f52 0x120613d8d9e81db 0x34642144771803a 0x29c43b384c9103b)))) (q (q (q (w 0x34414b80ed0ee2 0x30406d80f70186 0x91421b8a9681db 0x1714137837913a6) (w 0x1c2407bc289050a 0x3b414bcdb5011e 0x1dc27840ed8182 0x240c0b483210ee3)) (q (w 0xc4463283130b32 0x1324515848f08fe 0x3b60768912916f 0x13c41cf88a30f2d) (w 0x58426483210626 0xab407687bc8f2f 0x182449e8b2881db 0x50c07e4609896e))) (q (q (w 0x107c23983770792 0xff41b08433083a 0x1ff20a1c5ef11fa 0x1c2418787f70f2e) (w 0x36ec304814306ef 0x304293800f069e 0xd3e0768dad01da 0x36c08a81c90c11)) (q (w 0x3446d68dbb06ee 0x3b4060800f069e 0x50e2938142869f 0xde418788b70ff9) (w 0x50a1bbcdb10bf2 0x3c6dd837701a2 0x29fc07680c1069e 0x3672060c0ed055a))))) (q (q (q (q (w 0x3b40608a7f011e 0xe9c60940c1855a 0x306060880a81db 0x50e06d83ad0dcd) (w 0x2a721a7c27b1366 0x30c3c18101162a 0x1324539897106aa 0x1d4c3c582f312be)) (q (w 0x9ec4d9860d069e 0x2c5403d8702869f 0x1ee13d810101fe 0x1c7c00780c1069d) (w 0x9844268796869f 0xdde08a827f142e 0x30413d89b3069e 0xf260688d7e869f))) (q (q (w 0xd3c62546098bde 0x6c0b6807a869f 0x1d5c08080ff05e6 0x13244b888f10186) (w 0x9ec4d9860d0f8a 0x5b613d8ce30f86 0xa3c18184171b59 0x5b453f827719f2)) (q (w 0x5b6060800f069e 0x2d0443d83ad0f29 0xd3c3058788869f 0x1f421a7c52706ee) (w 0x28521d6c7c510be 0x26cc43d84c918a2 0x26cc06d83ad04f6 0x22dc437441784f6)))) (q (q (q (w 0x105c305c84d10c6 0x26cc1a7827b1366 0x36c220bc0db04f6 0x5b420b8dbb1682) (w 0x17bc6bc416d8182 0x1ef40a18912882f 0x50e3e980c1082e 0xdde1bb8db50ec9)) (q (w 0x50c1bb88f90f85 0x50e060841702da 0x2cc43d84c91429 0xd3c30580db075a) (w 0x5b406080db082e 0x3c30441438286 0x50e0a18c4a82db 0xbc446380c30539))) (q (q (w 0x72468c88210852 0x372c264860d01b6 0x72613d8ce31366 0xa760b08ad50f2d) (w 0x338c4d98dcb0392 0x19dc67041c984f6 0xc4c0e487c10eae 0x33346e584c90622)) (q (w 0x26cc0a1840301b6 0x726060827b19c6 0x244a1a7c7970ea5 0x746aa41c98392) (w 0x21f43e280611456 0x20721bbc403001e 0x100c06d80610186 0x26cc1bb84c9022a)))))))))) (q (q (q (q (w 0x1f0445b406184f6 0xddc03083ad8fa2 0x22da030c27b1366 0x29c41bbc7730ec6) (w 0x1841d6cdcb075a 0x1d9a030c27b1366 0x1eca305c87d1866 0xddc0b088cb13be)) (q (w 0x3144174860b0992 0x9ec4d98061051e 0x1e543c288b680c3 0x724030878b06ef) (w 0x30413d89b30286 0x72627d8a9280c3 0x183413d85ef1a5d 0xa5e14b87568cef))) (q (q (w 0x100c14b80f70f79 0x23c0a180b7016a 0x1e141a740f780c2 0x30433b86e701ee) (w 0x3de0a18061016a 0x105c30583ad06ed 0x2d405b80c101ee 0x186625814300c2)) (q (w 0x3061cf88a31205 0xc82030c0611015 0x3de1888b93180a 0x3dc0a1c5450d9d) (w 0x186030882c81ef 0x257c2f780d102bd 0x1b9c179827b0c1a 0x11ec4a8871e852f)))) (q (w 0x3c0028b411456 0xea4199869c869f 0xc4c188847b08fe 0x17b443189791456) (w 0x21dc428887b10fa 0x1840078297069e 0x52f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,222653386473476),(2,2064508),(7,9371954915070881226905),(32,7969898772232433631384),(33,5152358512554417032524058875920572),(34,14462814868921438257198),(39,71334740861516989100040349),(43,1824000733125787664),(48,5152346125293940108693591097860199),(49,64986552030362043277246598),(54,237708063293524588113074257929),(61,340318259890380706870489704404074858971270),(62,118781131196211020866109476),(78,184665178854596613),(95,995364242830393397),(96,17614238570640713928133934973423165456),(103,8302007728899599098009),(105,628941247846624910751009652919),(106,74356907868130567932788888),(107,117658147291287),(108,534854781291855219797339046024),(110,4686035998007800537113),(118,32946327961800136819097604),(119,619044377066945490596765434006),(120,55617081717386495095152791),(123,4685824311230846017565),(137,122610177753243),(143,15287704167656407610447828717777584132),(145,23204159874496850393986892738070096069364779499656),(146,8191327264457341984921),(150,100617260425342),(152,9335178527112722604205),(153,53332488216599),(160,7969822189595405746312),(161,218256615219229),(162,103915996815404),(163,7822257208466426249238),(165,14832083003),(175,76775866352538295909728406),(181,237708063293524588113074257936),(182,76775054655253459823419545),(184,869290396399902854),(190,68725181423645),(206,216197523877076997),(226,69822587350213885338714246),(227,1121523314097307816),(228,563006585048506409),(229,100067236438119),(239,72844569794800139986075782),(241,92919873732657),(242,1697280620209132158980),(248,737829794609565677363315097612),(252,71335257280268613717442733),(262,2832539047512118631316706002060620541329899693),(263,23021215664974492418735455091552726038304725860374),(264,968375087236792479),(279,9297861644516982431772),(283,314470926044037348120745877545),(294,193137990749621265949394190352),(295,313095338473078259183174512230608499179542),(296,6789226074075802443912),(297,58337570702943275355152518),(298,609124836751509062139663032454),(299,1085464828318040198),(304,7896161325635206914134),(307,454892702778163205),(313,549493036313698323),(314,14499402079304820211730),(318,619044377214654560521313239220),(331,1557201065614808857554342160442331654178009388508544245801),(332,8191322751510859112615),(334,4685936918815998222365),(338,572019281996038182),(346,1121502422638190758),(363,103366643761306),(366,846773498579877997),(368,106115422945461),(380,139101174423733),(396,2877980337763766222864),(402,68725986992187),(405,1613958),(406,199),(407,1728646),(424,125358017413317),(427,9297969746852971290709),(428,179227241021511),(429,179227241136199),(431,14362935495),(432,15436677319),(433,15436792007),(444,8523825231),(447,972888033719287942),(453,277331515939669833294834925612),(454,1679494),(457,1794182),(458,1925254),(460,128657491853447),(463,53332622811168),(466,46734747738132),(475,125357748953229),(476,119686534126684703887269918),(477,88859811093664354722398216),(478,837765198806908986),(481,572010485097603104),(483,79),(484,628947897159993720094240202905),(485,1080995317913796782),(495,12396644407632368042000),(496,12396716465226405969936),(509,14942268070955837972498),(512,9297861644516982431797),(516,454910297178931221),(523,968376736571383961),(524,125908645748947),(535,9408852906269715611846),(536,1067482316921069746),(538,1108004270019068039),(539,1787958191875989522),(548,972895729294401689),(568,572010485097603098),(570,995415926790119602),(571,69827377856604),(576,1139545958205808774),(590,262472305979671137239970709532),(591,20605184107796781495969785073182670868),(593,41875022827804995269287327931516231704),(594,9335038908376978964628),(595,8634107672321068671133),(599,66498890031626623264399396),(605,7121289984300931088537),(609,32040113316027771239383056),(615,572019281995980887),(616,38387305910397901178519568),(617,12913153249393756520478),(618,12913288357932669026334),(619,12913288357382577635358),(621,59380406312996),(623,1008928926708973726),(624,136901480063126),(635,8892402629996791455920),(636,563017030879158357),(655,1062972670515904608),(668,9187518999530573209753),(669,1071983718196240550),(674,3557007379),(679,986391685037965469),(683,8389533803),(700,262470492037476325644487032855),(701,16175112365),(702,9335178533708785746077),(718,1148555360443678815),(719,13503584177088541573166),(720,13503584176538450182190),(723,140203773485158),(724,6899911046515867852950),(725,1144046262788374702),(734,188589798727488739901566746830910629513073367148380225),(750,16712130686),(755,1783478784927080480),(772,76775054659769703834509465),(773,9298122869240301887574),(783,563009333827960900),(800,17114734688),(815,334873741918211351145717589513859896811561),(819,213857293451268),(820,1751958535203831884),(821,216056316706820),(822,218255339962372),(823,2576175535504770980814620128190505),(824,1806001730732277836),(825,1783468336479453200),(826,224852409729028),(830,3252489),(832,3219725),(834,1751943139087859728),(835,1765453937969971216),(836,172883715272957970601425180759861584084996),(837,1805986334616305680),(838,3219781),(839,1842015131635269648),(840,25388696716618210033680388),(841,3252501),(842,3350805),(844,3252503),(847,3219739),(849,29319919527919614859747397),(853,3252519),(855,3350823),(856,3219755),(859,55617339886200494995726406),(860,3219805),(862,314473646385444452009498853417),(863,3350847),(864,1867876),(866,3219821),(867,3252549),(869,3252551),(870,35560013257612270426700933356793012248),(872,905329639786094745),(873,7121289989798959063200),(874,1783483732595425356),(875,4361195966466576045898066369446022),(876,1769972933713313868),(877,1837526928123871308),(880,869292046204256390),(881,1884262),(883,1753174),(887,75564763632451740893315206),(889,127006882062505),(890,2535603289866157675228364586287127),(893,41875671867406631456394635518359576703),(894,1652863947285708816),(896,1393944955634461165888939638461612006440058884),(897,95668115996806),(898,120960574455942),(900,1277980),(905,1058448729051603101),(907,990909028023566470),(910,990909029164671124),(911,1736788),(926,46733204037657),(929,549494685379813411),(941,959367338091946137),(943,8855009169164619931721),(952,436900844190040081),(960,218256615219220),(963,1148548761762881719),(971,38387195238940658310324253),(975,594275903767840261855075115060),(976,1409068),(986,1035930177400258625),(990,1474612),(1001,1139513522344337561),(1004,182),(1015,25691629174821564790792213),(1017,68725651447828),(1020,8855464068462991482920),(1028,8486313007608073298005),(1029,1572928),(1031,6789226070776260771984),(1037,963872583362199617),(1041,1638472),(1042,549494685379739683),(1043,135802304028826),(1044,5152301559453337568314025474269206),(1045,1148521271623344298),(1046,1835104),(1047,60480052568102),(1048,218256615301124),(1049,572019281996062758),(1050,2031736),(1051,1148520721598988442),(1052,505137873599138095433996525703),(1063,954858789118541908),(1069,139653010940059),(1072,16040427691),(1078,1139532212229275676),(1092,9334935305787561246772),(1099,314460346430180925860030332944),(1102,4685936918815998386249),(1104,1031445275377049801),(1106,508960089374457885),(1107,8523220017553987543176),(1108,1121502422235496621),(1109,17114603632),(1110,277322144661395775844646109200),(1111,8389492795),(1112,3763460089245669244944),(1113,32039854985043495507607556),(1114,103366241173525),(1116,824258249557745812),(1117,959367887847833753),(1118,117110270763161),(1119,828761849185149081),(1120,3959857172),(1121,55528894382121),(1122,108311895253074),(1123,9224218816401341014189),(1124,29140413947945),(1125,563003286043754525),(1126,3763523139640452431888),(1127,846776247090618516),(1128,619042866131027395395489865862),(1129,842272648067260564),(1130,193140408490553001469529890820),(1131,1013405584475758726),(1132,68727664713757),(1133,1108009218291196117),(1134,1126035161471426738),(1135,1108012515215204521),(1136,9335178530960543547549),(1137,35737349365785),(1138,572010485164728352),(1139,1139545959749345458),(1140,118209782390937),(1141,103366442541237),(1142,1121531561441165465),(1144,436900846606229533),(1145,116010826244244),(1146,136903694680247),(1147,1139513522411446450),(1149,9372067517708566831302),(1150,9076770979996407218326),(1151,8302007727800892956829),(1152,136901480063124),(1153,32039854985043496313012240),(1154,833265447134036008),(1155,129757741752521),(1156,1523770),(1157,136903761535060),(1158,8892344072204908544136),(1159,1697253593662491852804),(1160,8449581680389965529224),(1161,1376296),(1162,16980418604),(1163,9335115471767989559444),(1164,15369674953),(1165,1966192),(1166,436895897662758932),(1167,1040449724912951465),(1168,47834460618772),(1169,1876102),(1170,4645228937543838266731478532915352),(1171,65289927187904618030112904),(1172,1126002723327942810),(1173,101167352037526),(1174,869295345141883030),(1175,118760745795718),(1176,1245208),(1177,309519165997544756919428063262),(1178,56826413432934086005203094),(1179,8389361723),(1180,68727664844845),(1181,69827377799213),(1183,1139511872942653613),(1184,1040432130579177608),(1185,1148519072331612310),(1186,1085468676877262984),(1187,139104396026052),(1188,74355690216364324613652614),(1189,88521223381088),(1190,415961757322706005379592093700),(1191,454889953663721480),(1192,990910679707459732),(1193,1139528917520195737),(1194,15369666760),(1195,968375087236792470),(1196,4685981960860659884105),(1197,8892235973168326844569),(1198,508966136890007597),(1199,9224218816401005338781),(1200,508963389520060457),(1201,8389361715),(1202,572024230066839646),(1203,564565341201438951146995228737),(1204,46733808001044),(1205,46733808017428),(1206,46733808017433),(1207,40136872591377),(1208,51682885672982),(1209,486445391383207977),(1210,61030076817476),(1211,563000536660877337),(1212,8523849836),(1213,508966138030718993),(1214,69822218352253976737226839),(1215,59380540940324),(1216,3959857188),(1217,130857387614409),(1218,29140413816857),(1219,16980467941),(1220,1139531116543770772),(1221,68727664943205),(1222,4648930819234666364944),(1223,1126003273486491802),(1224,46732801245209),(1225,8389492835),(1226,68726725320740),(1227,32439150157865),(1228,67627213692964),(1229,563009333827960868),(1230,328785314464317460),(1232,2080894),(1233,128655344099495),(1234,869298094524858417),(1235,16980598910),(1236,382851052867067929),(1237,9298194910889743491157),(1238,69521130406317959513022486),(1239,968376736504160409),(1240,328785314934104084),(1241,968375087236792473),(1242,454914145604149284),(1243,454911396825079828),(1244,62126769381408),(1245,454910296172298260),(1246,1139547607002906676),(1247,3726679198787327729684),(1248,436884899660742676),(1249,486444290798067748),(1250,1121531560635736217),(1251,7969961829224420925593),(1252,9261238420732495978649),(1253,486445391383535689),(1254,328789163828871193),(1255,508960090381426720),(1256,50583374045204),(1257,53330676416541),(1258,9076838516946374115497),(1259,237708971168674597677295714320),(1260,277323052425806766474067689488),(1261,7859159753297432559773),(1262,7859159753297432559769),(1263,35737148137504),(1264,9999654962),(1265,60480052568134),(1266,4685981958111746515017),(1267,508960088569258013),(1268,62126769414176),(1269,463926292795432998),(1270,50583239565332),(1271,414377898519330836),(1272,508960089106317320),(1273,67626139820052),(1274,463918595274473480),(1275,31133492715770148257153028),(1276,842274297536200861),(1277,382835107532316680),(1278,116011094679700),(1279,7969952814327913685140),(1280,436889300727308305),(1281,8301994210404001357972),(1282,9335025395928627650708),(1283,1139548159443697773),(1284,34156065550755547924774942),(1286,454892702644117512),(1287,102816485318804),(1288,869298094323605652),(1289,68727664812061),(1291,53332018634781),(1292,136904701575352),(1294,140203907670214),(1296,53332421566534),(1297,4169419070954866581540),(1299,68725651185684),(1300,46732801359897),(1301,8523849820),(1302,563000534513328169),(1303,508966138030923824),(1304,100615582834774),(1305,68727060791341),(1306,47834460635158),(1307,905324691513983129),(1308,67626139820100),(1309,68725651447876),(1310,9224241334399477719194),(1311,1026913077574344741),(1312,1040432131384483990),(1314,9076626847213796319401),(1315,14832099453),(1316,50583374045252),(1317,9371954913421210411066),(1318,102266796220508),(1319,9298113862041047146580),(1320,8523395679932774949014),(1321,121508518609021),(1322,218256615178269),(1323,250093207523070283725406642212),(1324,16980582464),(1325,8892235968219786322073),(1326,8855464075062946955301),(1327,414377898519330841),(1328,50583239294995),(1329,1058449279075934381),(1330,65289410679062857581273236),(1331,184668477859241989),(1332,1071983719337238694),(1333,38387305919409498479771664),(1335,56631627399206),(1336,76167012545601261772546077),(1337,572010484829167686),(1338,136903627710648),(1339,137455463710854),(1340,38387305919409498815537198),(1341,15053020599040051159118),(1342,76170222797034077127712790),(1343,837768495260770356),(1344,136901815623861),(1345,136903694672053),(1346,1107986675685277719),(1348,436895898602283033),(1349,572024230268117079),(1350,508960088569225241),(1351,53330676416537),(1352,1008892082800304153),(1354,277330608654923736974124187664),(1355,1783495276662104080),(1356,84025030373112846296997906),(1357,29140078370836),(1358,905319193217540233),(1359,609121814251911550099962142728),(1360,1139539913710731452),(1361,106115490046133),(1362,572019282264498224),(1363,53332421550100),(1364,62129588445220),(1365,572024230469492830),(1366,9297969746852971290676),(1367,1121523315909402808),(1368,101167217917973),(1369,14610330273066020192334),(1370,16617074145268167293809603641897779204),(1371,3172993119559591542788),(1372,3136320309993406652420),(1373,84025030373112842538901522),(1374,2515256504055474295104290727034896),(1375,14462679751585358856222),(1376,9335178527112722612397),(1377,139101173956720),(1378,98961750958101),(1379,105784551419031454325391380),(1380,162180246945796),(1381,1328599825708761106),(1382,508960090515742797),(1383,802215371406646180177395392537),(1384,508962287860965417),(1386,6510207008),(1387,6571802793738510381642197017845764),(1388,166075409153982030377393636272170713890820),(1389,17594266624020),(1390,1126035159055220862),(1391,35560905814872796869900416630722666548),(1392,46734680629268),(1393,7583948848),(1394,292756517445337105),(1395,74960485212607560323104916),(1396,869298094457921684),(1397,16980123774),(1399,74960337607122625355743297),(1400,26391030841349),(1401,508960090381066257),(1402,74960485212607560323104789),(1403,59380406231075),(1404,32039854985043496782946308),(1405,99516339626008),(1407,139104127590512),(1408,12885942331),(1409,139104126632036),(1410,279807395833705592514379399193),(1411,14462814868371346866222),(1412,26391030816776),(1413,454889953395154949),(1414,663550369827195340507324743684),(1415,119686534126683053747322905),(1416,153824745646599008814665923678836573356036),(1417,7584186447),(1418,619026846056123071536842530966),(1419,563017031214661709),(1420,8456634464),(1421,8264992624863697272860),(1422,35736879570961),(1423,50583642480708),(1424,16174817376),(1425,193134666092914339429807702032),(1426,2877984841913619259417),(1427,454910294360227845),(1429,123153691680853),(1430,3911115109377417396240),(1431,30529029805962833669799940),(1432,1107986675685277735),(1433,463918595072901142),(1434,572015983461154886),(1435,59380809375812),(1436,61026049794084),(1437,58830650449961),(1438,46733807747091),(1439,68727664812117),(1440,69827377766485),(1441,2535571099495684619732056078008336),(1442,69827377668125),(1443,4612235519711112863829),(1444,549500184615862322),(1445,508942494772469785),(1446,75263454514756167123238956),(1447,101167352160404),(1448,1121520015763759285),(1449,68727664943149),(1450,68727664762965),(1451,486444291267928132),(1452,486444291267928137),(1453,68726725320772),(1454,4612194980717128228937),(1455,959369537115234457),(1456,9777152703221035737092),(1457,32039744327098153717481476),(1458,9076622342513851834518),(1459,68916889258322026468835528),(1460,1112512817314111641),(1461,38387305919409498479984711),(1462,1107988325019869334),(1463,842274297536200877),(1464,102816686710957),(1465,128654404575399),(1466,1121518367436087494),(1467,15838789732),(1468,7859258841836089974932),(1469,8412688192243150422164),(1470,436865108451442708),(1471,1139536612288839724),(1472,508967237810782253),(1473,4169459609948582846505),(1474,495452590436966473),(1475,4612194981816908029993),(1476,51682885394454),(1477,69826371108955),(1478,495452589698629654),(1479,38387933023129164310626320),(1480,990910679707459780),(1481,14610172622886114959389),(1482,14647169698224553762867),(1483,1252029835480596503),(1484,193141617416327579002919297028),(1485,76471421108182564437704748),(1486,5152341173534668555019712390946966),(1487,508960090515644448),(1488,106115154485421),(1490,25389988015727166691123218),(1491,136903694672025),(1493,14647106653324711231511),(1494,9187586552426478887065),(1495,463918595744276488),(1496,1252017190694215701),(1497,4169428079253632917521),(1498,136903627808952),(1499,91816603738182),(1500,563003286043729945),(1501,563003285574426644),(1502,38387564236874176417480720),(1503,1121531561441304760),(1505,309519165296514437823425028126),(1506,38387305887874955239497744),(1507,193134666277404300364533186576),(1508,454892702644117542),(1509,314473646348532946167048912972),(1510,14647264287561496305668),(1511,4612140924874262872093),(1512,59380406329380),(1513,193134666092882810383789850628),(1514,309521885785522509852304506905),(1515,218256615178265),(1516,29139474292761),(1517,6789090952341407989793),(1518,314466089307597083196411543575),(1519,53330676359185),(1521,14610384323408709820494),(1522,8389353501),(1523,8389402715),(1524,8302007727799416561821),(1525,1769961385082691605),(1526,9187446939738518765720),(1527,463922444504735766),(1528,55528894382115),(1529,2576140873485644118594852950884368),(1530,8389484589),(1532,53332622319625),(1533,62129654865929),(1534,869290396399935622),(1535,752701397534941437366261555216),(1536,14647169687227289714692),(1537,55529901039652),(1539,14648484764707834863645),(1540,55531981414441),(1541,56631425900591),(1542,65288746528717261757423752),(1543,38084041271172037202919433),(1544,68725651185700),(1545,25390246441303525124358148),(1546,572010485097562141),(1547,68726724927524),(1548,68726255165485),(1549,563003283292266521),(1550,968391031162069145),(1551,1130524467044843668),(1552,508960090515800137),(1553,486444290798026772),(1554,59380406329389),(1555,8389484645),(1556,454892702174224403),(1557,563009333223923732),(1558,16845856892),(1559,4685968447312595968073),(1560,135255433863337),(1561,69827377766429),(1562,828761848849604756),(1564,990910679573217414),(1565,16783227644741282626526855608829870089),(1567,8486367059600433004593),(1568,7896071249241727221809),(1570,1121519460839981152),(1571,1121499123834855581),(1572,139100771754138),(1573,12483289153),(1574,1139514621721305153),(1575,17114800224),(1576,6899911045416557453465),(1577,69827377897573),(1579,69827377897517),(1581,74356833941526190629281944),(1582,1107986675685277831),(1583,7896075762185391144988),(1584,486445391383273517),(1585,508963389520125997),(1586,69827377872990),(1587,262473817026211141840735059986),(1588,15368970365),(1589,14610384323408374276174),(1590,436900845800652817),(1591,436899746289295377),(1592,103366240927802),(1593,4685981958111478079561),(1595,136904701305001),(1596,9335178530961013301405),(1597,9076640358562769789097),(1598,6789226075724600008856),(1599,1107988325019869350),(1600,495452589698654230),(1601,1134960438115999769),(1604,454917443333562373),(1606,7969822186296669437973),(1607,463926292661215268),(1608,562996688168656921),(1609,119687235161515096971542558),(1610,99516339626068),(1611,139104126631980),(1612,32439150026777),(1613,8389353557),(1614,17114816570),(1615,15503646889),(1616,436889300727177233),(1617,1482931),(1618,314474552637028741923312222224),(1619,68726725288013),(1620,68726255525965),(1621,1108005919152103602),(1622,9371954914522669162683),(1623,69827176415279),(1624,486444290798067732),(1625,50583239335955),(1626,9335083946572678275229),(1627,851279845912469569),(1629,628946083992661255283329531944),(1631,563012082606833700),(1632,7969952822025031753883),(1633,8855247895676850700337),(1634,14499523677043374071812),(1635,328789163828887577),(1636,68726725288021),(1637,8117414157133011845148),(1638,2832539047179324785204163264728574588451561513),(1639,846777347407757481),(1640,103366375415977),(1641,2150158270771006113733280138633246),(1642,842273747780346025),(1643,220702223016165384),(1644,563005485268770889),(1645,123616244075262640916799518),(1646,1787984580960206852),(1650,262470492148165809931658051614),(1651,846777347407552660),(1652,103366375415961),(1653,117108257234972),(1654,100617461899412),(1655,210473382429250725664719544336),(1656,83019436843078),(1657,3726467505962992566307),(1658,291316934034042714088176630161861442445336),(1659,572019281996005459),(1662,8743972888462271741964),(1663,7121289989798958964889),(1664,508960090515283985),(1665,68727060668445),(1666,68727060791373),(1667,463922444504809545),(1668,15717659148632994053505028),(1669,101167352037399),(1670,101167350997015),(1671,62126769307665),(1672,62128917061649),(1673,136903694672041),(1674,1121523315103834265),(1675,3726625153942532038681),(1676,26297236003450476636110872),(1677,139103053717532),(1678,436900845800628241),(1679,1139547605392293916),(1680,139104127590444),(1681,1139545959749345463),(1682,1139545959749312570),(1683,42207532678108844387468964806379626630),(1684,16175194341),(1685,9187586551327168585897),(1686,1121514519010926761),(1688,3579051192005664382998),(1689,9224480051020600803506),(1690,619044377214668071320329609394),(1691,16845856894),(1692,15053110669932885622814),(1693,1026915284315185189),(1694,1139536612960370788),(1695,436884899660742664),(1696,508960088569258009),(1698,1121531562246709432),(1699,193134666203563274826047160324),(1700,12349530247),(1701,9335178527112722489501),(1702,1148553159004086455),(1703,83015275585544),(1705,55529297059881),(1707,128657491853509),(1708,1053968221517553861),(1709,128658230165717),(1710,9335178504020159602842),(1712,121510330073116),(1713,1107988324952621206),(1714,9335178522162772680816),(1715,9335119983065339117739),(1717,55528894308372),(1719,2364132182228697290795720982200666749957152792),(1720,972894631594459270),(1721,118211795673241),(1722,74355727132375419045748880),(1723,6420192104062886551686),(1724,9076766461001670779033),(1726,1040432130579177622),(1728,1108004270019092630),(1729,609131789255725586114845351968),(1730,126455314186407),(1732,79791797634489647120973828),(1735,138546988720213),(1740,1139537711868600470),(1742,12482682900),(1744,564564738362081343885424271388),(1745,116560313417825),(1746,1139537711868608695),(1747,12483723284),(1748,5152358511949917206708397830275245),(1755,5152358512554417010003859836731565),(1757,954865384107442241),(1758,16912474204),(1766,7379400247656378327068),(1767,8486403079599613861916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198a199c47b12a1 0xb6a106cda1041a 0x34413d8a5110b6 0xdde436841c869f) (w 0x8321d6c40307fa 0x18341d682f1069e 0x1d941998a2a869f 0x1d541a7822f0ee6)) (q (w 0x1d9c2f680d10cbe 0x3c14b876d0eae 0x1c7a14bc27b00c2 0x13246cc80c312e2) (w 0x18413d8ccd0dc6 0x14fc37a84288667 0x3194189834f9a32 0x22541d6c5f912f2))) (q (q (w 0x132442b87cb1356 0x25e41a78c648cef 0x1ecc3d285f91682 0x30c5c4434f8992) (w 0xd3c32fc65f1192 0xd3e26480db0626 0x21ba34ec0650ddd 0x128c6c7884d0cde)) (q (w 0x1bec21284c901b6 0x9ec1a782ef0bda 0x1ef406d86770bda 0xa5c030800f0666) (w 0xd3e20183768667 0xdde178860d05b5 0xddc088805d14ed 0x17b413d834f07fe)))) (q (q (q (w 0x1b321a7c7550c1a 0xd3c3b2820d06ca 0x1db4212860d05e2 0x1dca106c7550eae) (w 0x197c106822f075a 0x1db43ab87630bda 0x36c14b84c90666 0x83613d8061001e)) (q (w 0x3da117c85701ed 0xff44734297909a 0x3da199c5ed04f6 0x8bc14b833310a2) (w 0xce4444422f942e 0x1efc20689cf0662 0x13042198a5107da 0xcce0b088f1091a))) (q (q (w 0x3441998d830f85 0x8bc3e587c50bda 0x30cc3e8434f82c2 0xbc46b2437794e2) (w 0x3dc4ef89b90f32 0x13242778ad508f6 0x3c1bb860d069e 0x22e4030820d02c2)) (q (w 0x2e5a106cc4b04f6 0x1ff434589710d36 0x2f7c18787f71496 0xd3e6dd83130622) (w 0xeb61f786a31491 0x57a106c20d1225 0x17bc00782f312be 0x57e306827b01a2))))) (q (q (q (q (w 0xa141898bc70511 0x8bc3b1831117be 0xccc3ab422f884a 0x3c0af8809045e) (w 0x17bc106808f00c2 0x23c6d3871f01a2 0x17bc0688d81041a 0x35ac360415f801e)) (q (w 0x11ec02187bd011e 0x183404783ef081e 0x8be38f86e705e6 0xc4c5ef8bbd1705) (w 0x259c4a3876f19ea 0xe9419887571ad6 0x2a9c1f7892111e2 0x1d92130c2610992))) (q (q (w 0x8bc13087c3052e 0x834047806101b6 0x2b5407b422f82be 0x8bc3de8ceb02c2) (w 0x3dc384422f841a 0x23041a787f7016a 0x83404780db14fe 0x21a20afc22f02be)) (q (w 0x363c38f422f9356 0x57c1bb8ceb04c3 0x132443b415f841a 0x1db4434841711e2) (w 0xf22199c2ad1b4a 0x30c0a3434f8bda 0x1b9c52084c9061e 0xccc15687b5069e)))) (q (q (q (w 0xd3c5428a7c828f 0x2dc0a3822f0bda 0x57c13b82ad0166 0x244c1068061001e) (w 0x4e421440619016 0x186030882c828f 0x1ea43d18c730f61 0x8360688b9c82bf)) (q (w 0x178c15d800f0be9 0xfac1c0406180c2 0x1dbc6398760845f 0xbc43cc42bb8eda) (w 0x223c619876a8667 0xdde67886b6869f 0x21dc43a81c90f51 0x27aa20bc87d0f16))) (q (q (w 0x9dc2f1829f0366 0x57e0af87ae8867 0xdda251c79f0f95 0x19be264865f86aa) (w 0x19de43a888b1086 0xc3c3fb8d6f0f39 0xfc497469b8992 0x182615b86088d47)) (q (w 0x1ade2648adf0f95 0x21d20b6c2b702d9 0x222c42a876b0f2e 0x35242408c4a8d9b) (w 0x182240c061056e 0x3524351416d82da 0x13c41e683808d9f 0x40c58a8d768deb)))))) (q (q (q (q (q (w 0x1bee2e785d312be 0x25c421683551079 0x48e09180608f5f 0x48c09380431001) (w 0x30c08081030252 0x1b9c264830f0f5e 0x173c03082b7001e 0x13243d741278bde)) (q (w 0x1c0c2d480c30dce 0x174c15b82f312be 0xe400d85ef0b9e 0x1fec44e87f48253) (w 0x49c094881b061e 0x10a093c5ef00c2 0xeb4401847b05e6 0x21dc422830f0992))) (q (q (w 0x173c09388691116 0x2812093c4810bde 0x174409383ad816a 0x24ba093c00f0902) (w 0x18401f8123003a 0x2f745bf45a9801e 0x1fec40087f712e2 0xc3c26480db0b52)) (q (w 0x17441d685ef0dce 0x1c3c1bf45a9801e 0x3c093803f0b52 0x12042f7836300c2) (w 0xdfe2f786e6824f 0xd543fa81290245 0x1ebc18783770186 0x18415b837f0992)))) (q (q (q (w 0x1ec00d81008253 0x30c1798935011e 0xce44d688031242 0x21a443b8845061e) (w 0xadc2e7800f0252 0x21aa03dc5ef00c2 0x10a42e18aab03be 0x30c00e829b12e2)) (q (w 0xadc179812312be 0x18401f85cf0ba6 0x23c4e841238992 0x36a4061847b0202) (w 0x1fec34d8971060e 0xdfc264830f0246 0xfc15b800f01b6 0x1bea094c06100f6))) (q (q (w 0x200c06182f30e4e 0x4a4434830f135a 0x1ec01f82b7001e 0x29fa094c5ef00c2) (w 0x4a43e587c50246 0xeb4093807b0bde 0x1ee24085d1001e 0x373c1bb41239b46)) (q (w 0xdfc264829d024f 0xc4c44b4129856e 0x132468e824f0a8a 0x215c43b88450eda) (w 0x17bc0e680db0252 0x4a435b87c48253 0x244436641298bde 0x3c0918129007e))))) (q (q (q (q (w 0x12042f7836300c2 0xdfc240412380f6 0xf043cb87088253 0x77e26482b706ee) (w 0x1ad4545859117fd 0x2a5c3428b8f14aa 0xc8403b83110182 0x584278839f0626)) (q (w 0x13240ef88570eda 0x58401f86f48183 0x132406087570d6e 0xd8c030800f0252) (w 0x48c03d84810bde 0x17b415b83c880f7 0x18464f807a8183 0x170c685842880f7))) (q (q (w 0x18415b81c312fa 0x31fc3fe41238992 0x70c2f682b7061e 0x1ee03d880a8253) (w 0x35c20efc401149d 0x2d415b82a10bb2 0x31ec35188288537 0xadc08281750e06)) (q (w 0xa6c06680c3016a 0x1c0c63d8828853b 0x33414e8039007e 0x3524130829b0186) (w 0x5b403082b7001e 0x1ec130429b80f6 0x40400e832a84c3 0x174405a841f056e)))) (q (q (q (w 0xa7400d832a853b 0x174413080b5083e 0x986030800f0536 0x77e1ab81df0f85) (w 0xa8423d85d11871 0xa1413484ef1a92 0x404081808f029a 0x16c44ec429b856e)) (q (w 0xc84278839f00ca 0x23c082814d0306 0x170c1e082851516 0x10a421683650b96) (w 0xa6c06180cd049e 0xc4c0ef82b7039a 0x182c2648aad0622 0x16f4061820e849f))) (q (q (w 0x182c264824f007e 0x77c1ab81cd01b6 0x184007816d04c2 0x48c094407b80f6) (w 0x184007807b0182 0x197c351880c80f7 0x20b403d880a8183 0x48e67b842880f7)) (q (w 0x18415b88f500f5 0x1d7c371407b801e 0x22fa094c6e71046 0x26fa0b6c277056e) (w 0x20fc0b687671562 0x5b613b82b710c6 0x25c449080c31919 0x33415041df8672))))))) (q (q (q (q (q (q (w 0x9dc0f482b704ae 0x352403d8129056e 0x18415b8361041a 0x21d2094c82d001e) (w 0x5b62f7816d12aa 0x83e26482b70cbd 0x23c43fa8c51024d 0x132413b883d061e)) (q (w 0x83e15b820f024f 0x222c43481df1089 0x5b42648955041e 0x1ec094882d056e) (w 0x2aaa094c00f00c2 0x1b3a0b6c52d0b82 0x4a40078061056e 0x18415b88bb1282))) (q (q (w 0x2552094c07b04ee 0x197c41141df807e 0x1b9c37184c9056e 0xce41b8420f807e) (w 0x2104439888106aa 0x83c127c88310ca 0xd84106802303be 0x18415b8129007e)) (q (w 0x26fc3b3420d801e 0x20fc148808f0166 0x197c093420f90c6 0x9dc10786e30992) (w 0x77c12782b70cee 0x8342f7803f0046 0x49e030812900f6 0x22ec09385ed1291)))) (q (q (q (w 0xadc094801b0072 0x1ee03d827700c2 0x182440984c90181 0x1ec40c88150e2a) (w 0x327c0078061056e 0x2c8a007c9a100c2 0x6a414440618616 0x9b41378ba480f7)) (q (w 0x9b413786908183 0x1f52093c2891912 0xd0428a4129861e 0x3e00787d883bf) (w 0x239a039c0730ee1 0x1d40b5420d84f2 0x29241d4851882d7 0x55c66d420f867e))) (q (q (w 0x98613c88f6849f 0xa6e0ec8af10069 0x4a20efc1a503bd 0x26c530429d84c2) (w 0x5b62c9816c86af 0x1b021bfcaff0a39 0x132461043ad9582 0x20c40ca82828783)) (q (w 0x100604d8b3c8793 0xc1618280b3119d 0x1c22133c0af04cd 0xf5c4ae4305860a) (w 0x2cc38444818aca 0x19cc6038a548a8b 0xaec37345a98d0e 0xffe1ff84a48577))))) (q (q (q (q (w 0xee2252c2f11b6d 0x30d21dcc3210286 0x66455c45b18166 0x182600789308b7b) (w 0xdc0298abb17f1 0xd04335867b0d2e 0x9b41378d171352 0x29cc54c460b8b96)) (q (w 0xd141b6836909e2 0x19ac33386970d86 0x9b413789a9001a 0x29c49846778b96) (w 0x1a4638f800f13da 0xc840e8860b0ced 0x27ec51489911a62 0x1224304860b82ce))) (q (q (w 0x1bc0058bd28cef 0x1a4433b871e8d37 0x2a5c34e87aa8cef 0xbcc02188810352) (w 0x11ec306872310a6 0x3a40378a968d23 0x20c43488a910642 0x172c3f189a90032)) (q (w 0x1ffc142828913da 0x214c43280a70e7a 0x19de00786770e92 0x27b2348cb410e9d) (w 0x1a44053860b0912 0x1a4658e8a968c17 0x1b543528bf50362 0x6428788310cce)))) (q (q (q (w 0x125414489a912f2 0x172c136826f0906 0x221c053828512ee 0x3c305874910a6) (w 0x1892305c71f0cee 0x19de25c85858b0a 0x34ca34ec33f0829 0x9ec3898d5d021e)) (q (w 0x43e30686770bc6 0x16442a546a38fb2 0x1a8e35187a08b23 0x3504305830f1212) (w 0x164436a46b58c12 0x154c0f580191062 0x18943b182d91352 0x9a42e285c90b96))) (q (q (w 0x2a9c23d848d0912 0x29c4f68a291322 0xc3c48486b50c1a 0x2c0c31245918c12) (w 0x27b44c8847b0352 0x1ad6351860d014e 0x1ade4f6848d1a3d 0x242405385910d6a)) (q (w 0x16463058609061e 0x27b42468d410ea9 0xbc417986b7014e 0x29c18789090b22) (w 0x1c7c416860b0c12 0xa142418af88b23 0x94074460b944e 0x164464186088d6b)))))) (q (q (q (q (q (w 0x24841cf83448b23 0x2ad400080cb0992 0x182e5fa860a8003 0x1a422c8c5911059) (w 0x2fd4669469197ae 0x1b3600e80ee8d6f 0x164640585910e3d 0x14b2367c3411061)) (q (w 0xabc47b46f58442 0x83237dc90904ee 0xfbc3a387138bde 0x1d26047840f07da) (w 0x1d7e13b82ab11ed 0x23523b8c5910f79 0x32c07380e30012 0x13241ee8a970d32))) (q (q (w 0x13bc2798cb3139e 0x2618981670622 0x1e823cbc60114f5 0x8ec4a7457b8af6) (w 0x154c59785168f5f 0x145e6db86250f5a 0x1b7c456803107c1 0x26e400447b58d1e)) (q (w 0x171c0c7400982ce 0xe740f7840d0b96 0x22b43da81cf070e 0x39c1908beb0012) (w 0x1a6435980cb1382 0xc3c54b80570d0e 0x2b5465983110626 0x59c27784c909e6)))) (q (q (q (w 0x2403b83208013 0x24fa004c16709e6 0x182202bc2770556 0x3c57a40098012) (w 0x17320f7c1cd0ee2 0x26ec06584050116 0x13c400084c909fa 0x240c4d887b5004a)) (q (w 0x91c0f780e301d2 0x1a64363847d0912 0xc843478797152e 0x24189831115aa) (w 0x76a000c60902ce 0x182400082450056 0x9645683208003 0x145a0f7ca8f0c11))) (q (q (w 0x245a1c3c79d0c1a 0x102c2bd83870afe 0x3a404780a5012a 0x401281ef00de) (w 0x59c188831315aa 0x16b423e84890c12 0xc3c004847b0cc6 0x6f40c740018ee2)) (q (w 0x1034004c52b0b96 0xf84018836d06d6 0x7b428282070ab2 0xb620deca6b0092) (w 0x7ac484860d04f2 0x6f41d183a1040e 0x1aac31684f3061e 0x1a1433f868f0dbe))))) (q (q (q (q (w 0x2fac05280a101ce 0x2a5c34c80cb1382 0x1a1c65984ef0992 0x59c56a83130622) (w 0x7b42828008837b 0xdb453c836b081a 0x2fac0de823b11aa 0x32c4e080e7014a)) (q (w 0x2a5c34386990d56 0x2b5465983110626 0x13bc31684c909e6 0x89c2df400982ce) (w 0xb64331886103ee 0x154c484860d04f2 0x2fac29e81ed040e 0x39c06586970db2))) (q (q (w 0x8fc038806b01d2 0x13241e6800907aa 0x2b541e184ef09e6 0x59c189830f1966) (w 0x4304877103f6 0x18940f58cfc8013 0x2424306827905b2 0xc3c052804900e3)) (q (w 0xc44342867f08f6 0x1c5cc41bd8626 0x6f40748071000f 0x11ec1888313061e) (w 0x59c56a8489091a 0x7b62f782a6837b 0x1c20f7c30f18e1 0x7bc04780e900ce)))) (q (q (q (w 0x11ec1878167037a 0x7ac2a9820a80cf 0x183413c82d90c4a 0x9dc155828e80e3) (w 0x12403881290efa 0x6f6187808f014a 0x3a400380711211 0x8ec342867f037a)) (q (w 0x59c56a8067047e 0x11ec1888313061e 0x40048489091a 0x1f62000c6090ee2) (w 0x43b880079502 0x260e186e28003 0x20b43b88c4d0001 0x19e24f89f28003))) (q (q (w 0x363a038cafb0529 0x29435a40018002 0x70e5b887a0837b 0x100c00041eb9212) (w 0x1f62000c627063a 0x27020f7c9130556 0x1d3c3f684e10186 0xa44146808f05da)) (q (w 0xbb4003420784f2 0x242410382af0fda 0x9840024207861e 0x1cd2105c30f1212) (w 0x10c6db874b033e 0xa4c399874908f6 0x1ce4176860d0556 0x9e418e800f0e9e)))))))) (q (q (q (q (q (q (q (w 0x3a40e883208087 0x234c3b9422782ce 0x9e4113808f0142 0xa4c047822686d7) (w 0x10c13c836b05da 0xc7400782070416 0x631380011682 0x10e3f682ab0f29)) (q (w 0x2d04105800103dd 0x2b3a000c30f1212 0x100c3b841ef8d8e 0x20b40008627063a) (w 0x81e0b186868003 0x82e39d82e90e69 0x89e09482610fd9 0xa4e23783f30215))) (q (q (w 0x14c21b5c5ed13a9 0xe1e32f83550c5a 0x197c1aa862d1719 0xf6c28089028747) (w 0x16dc2da852b0742 0xf0e1aa8593099e 0x100c1488afb0179 0xfbc68343d584ee)) (q (w 0xf862a2829087b7 0xcba092c4430249 0x110c202c9c71a92 0x1bcc371446f865a) (w 0x4140668a9c893f 0x141622c88d701fe 0x41228bc2411701 0xd8c486457b8072)))) (q (q (q (w 0x18262b487a28aff 0x1d52331c40b0511 0x1ace13d8b6f188e 0x25e235ac1c91119) (w 0x275a36fc7950ff2 0x20c23a4c02b0062 0x2b843a4474b8032 0x31a4360477181c2)) (q (w 0xabc3de479798a6 0x143cb891a8f6b 0xeee58483ba8f2f 0x23ffc153161d) (w 0x75a3cbc7970ca6 0x1a1c13a81870316 0x1e8a0ebcb1d0622 0x19243cb427585e2))) (q (q (w 0x1ffc68747978002 0x81a400c83117a6 0x115c689420782a6 0x24ec17787a89013) (w 0xbb409448158ece 0x12542b586189033 0x1e5c18e865c9037 0x33bc55e465d8c4e)) (q (w 0x1d245848b1d1696 0xe8455583110626 0x164c12385b50b6e 0x207623d8a488e93) (w 0x16e40df877103b1 0x5ac2db477195ee 0x180c2e180669043 0x17b437140678c02))))) (q (q (q (q (w 0x1cc415580709053 0x23ac3de40718e6e 0x1cda42bc071056e 0x17b414f420b8416) (w 0x217e0618a3490b7 0x14b40dd8acb0821 0xa242e4826d04de 0x2002430c3ef050a)) (q (w 0x15e44b8480184da 0xc822bcc62d0a7e 0x140c2e648219042 0x92c54b88310cda) (w 0x2bc04d80ad1042 0xc4400084e310c2 0x21b62c983ef0626 0x18ac2968d0d0245))) (q (q (w 0x2072315c5930b82 0x284071481d8662 0x64208487b82b2 0xa144c885cb1002) (w 0x1d2c1424801814e 0x11ec098488994aa 0x22360ae83208263 0x15642da48978496)) (q (w 0xe942428bbd1206 0xd22acc3ef13a2 0x292451a8b0906d2 0x26408c8bb10cda) (w 0x1f4c3de41198156 0x46244ec65d1262 0x2e6a08cc6990cfa 0xc822acc7f70ab2)))) (q (q (q (w 0xc4454b85590232 0x1ff412387f70626 0x1cec13b82ad1366 0x277c5cd4119861e) (w 0x9dc156811902ba 0x22743be873b0f72 0x1cda08cc30f0cba 0xadc13045598ebe)) (q (w 0x46c009804a913b 0x4e1f78921074a 0x2ec428283a30f7d 0xb6c0838013011e) (w 0x9043cc82f1118e 0x9ec30680010642 0x1a0454b86991a92 0xc4c18887c10d0e))) (q (q (w 0x16dc1d083de8027 0x1b742c983c30b6a 0xc7c00943a38d0a 0xc4400084e30746) (w 0x1f2c44b87c10626 0x26bc1b5889d0f8a 0x4e13d8559056e 0x904190815d0745)) (q (w 0xdac3ce87fd1006 0xadc02b827708de 0x4c39d87f70f72 0x197400084e30232) (w 0x4e1898311061e 0x2b4142888912d1 0x46644b8741152e 0x1e3c20981310eed)))))) (q (q (q (q (q (w 0x25342d48889034e 0xc4c1888a9701ee 0x9b42e582890c1a 0x225c056828504de) (w 0x197414285c506f2 0xa9443b4131815a 0xa142e488891242 0x2a5c35581bb015a)) (q (w 0xde413681cd0622 0xdac05682850b8a 0x26bc44b8119056e 0x4c08c827b0262) (w 0x4e3ec830f1212 0x154c190816b0b71 0xbb425882470c4a 0x1cdc3a087310e66))) (q (q (w 0x16e2056c60d09c6 0xbcc306816b140e 0xc8425887c10eae 0x2b43e98cc30eae) (w 0xc4432e800109c6 0xa12056c0130626 0x4c604d811984de 0x164c0df81a11591)) (q (w 0x16dc58481d903b6 0x2b8c190816b00da 0x4c42718913048e 0x4c1898311015a) (w 0xeb43d040ad8002 0x766258870882bb 0x2b618780ad1211 0x22743ab82f310ad)))) (q (q (q (w 0x164c41042a58ab2 0x1d8c3aa876d0482 0x18921d1c2f105e6 0x164c2a9876d0962) (w 0xc840b585b70b72 0xadc1b5860d15c6 0x5ae13d84e31262 0x1d9c1d6c62b10d9)) (q (w 0x30fa1e1c7630eda 0xeb618e8c41075a 0x1b8c36089e51045 0x13403f86e707d2) (w 0x183456086ef0072 0x1e941d6407f82f2 0x9040ec83c300fe 0xdac1d1816b0462))) (q (q (w 0x24c415b89af1a92 0xc4c188800109c6 0x1fe152827b039a 0xadc0b5c36b0dc5) (w 0x4c03f865c854b 0x4e3ec8c4b015a 0x1fe39b80570e69 0x104a056c2ed0665)) (q (w 0x9ec3ec43338b8e 0xeb62f48b6c8747 0x20b21e1c5e91ac5 0x110c06743df8956) (w 0x104e2548cb4819f 0x35e2237c5e91a99 0x174c61844a98566 0x12c63068d5c8957))))) (q (q (q (q (w 0x19da01ec03d045d 0xadc6ba422f860e 0x43e179810e8a0b 0x1b5a2acc2f30d45) (w 0x10fc65645a99a92 0x19e2fc80668b8f 0x1412254c5ef0951 0x2bc662462b8bd2)) (q (w 0x1a8e11986b68cef 0x24fa35bc3ef1621 0x1d5236bc2ad04ee 0x4a36ec2f305e2) (w 0x14e468940138b5a 0x1bbe2d6865c8a73 0xe845c788b515c9 0x164c2da85b70e92))) (q (q (w 0x138c13b86ef0c2a 0x2b8c18883130002 0x2a5a39ac2470026 0x2b9420883a503de) (w 0x1cd437141ef95ea 0xc3c48486ef05da 0x1cd65a580128823 0x2a7c1dd86ab0ffd)) (q (w 0x76450387708777 0xc4c27180130642 0x1bbc176860d0622 0x91c5718a970d56) (w 0x8341f681ee83b3 0xeec018802b03b2 0xc741768ae30e6a 0x91c0e686ef01b6)))) (q (q (q (w 0x43cb82770026 0x10442f685270622 0x1faa0ecc30f1212 0xa720f7c1d90f2e) (w 0x7640f785f105a2 0x4c06d831d039a 0xc3c37d41d98dde 0x836155895683df)) (q (w 0x9e44898ccf0fb1 0x76637781d905da 0x312a14ec2ab06d5 0x1e5c3e741d983b2) (w 0x7660ec87bc85a3 0x28a440085c506f1 0xc4c18881d90026 0x7661748ce88027))) (q (q (w 0x1bfa1ddc56b0a21 0x2d1400243ed8d5e 0x104413b83e08823 0x2e45a743d587aa) (w 0x104601f8b7a87c3 0x28842cc8a011789 0x28aa377c355185e 0x3a377c6ef091e)) (q (w 0x189c18e8ba708b6 0x106a22dc9310fb2 0x175430886131ab2 0x116e22d88348df7) (w 0xf6c37fc62d0a55 0xdac2bf473586aa 0x116415b803f135e 0x1d262c9852a8aff))))))) (q (q (q (q (q (q (w 0x312a3b1c2451119 0xa523b8ca8105d2 0x1e5c3e147c1992a 0x16062c0804e8f9f) (w 0x2f123f5c7970e3d 0x121c24d852b0b32 0x56419082451456 0x109a243c35509f6)) (q (w 0x39a400c46507ea 0x2086018880382b2 0x178c22687b50be9 0x1ed606184e08beb) (w 0x208624388210f8a 0xf144288c2f10a5 0x276a410c82110af 0x9dc157886d8602))) (q (q (w 0x105e3e284170ece 0x2c6c13b82af13b5 0x2f1243bc7c70ed2 0x18742cc848f048a) (w 0x59c6178a210642 0x208420b835510ee 0x72429381cd10ae 0x11cc5b344178bf2)) (q (w 0xff45ba80d3071e 0x21b43b040d3887e 0x210413b82af1426 0x34c20b87bf0f46) (w 0x17e40e486270bea 0x1f32069c52706c2 0x34c3f544178ca6 0x121c3f040d388b6)))) (q (q (q (w 0x2e1442844738fba 0x11345f44487878a 0x1d6437783010fc6 0x11cc37387b70f36) (w 0x116c0e484fb090e 0xd840698bed0fb6 0x116c3f580db0a4e 0xc43da880281a7)) (q (w 0x194c55687c688e7 0x2d2c08a84730f9a 0x2e4480447388b6 0xabc2f18d44890f) (w 0x1ed665b89da8ddf 0x24043eec0b90e11 0x11ce3f584730f7a 0x2422401c43f1505))) (q (q (w 0x71a410c30f0b8e 0x71e1af87e7039a 0x1d6242bcb4b0fd1 0x194c42b87b711fe) (w 0x1f8a42bc43f07fa 0x2dea436c5f91426 0xb3c43687590172 0x2fb41b088571432)) (q (w 0x11cc0e3843f07fa 0x7343f580db063a 0x1d82069c0d308b6 0x194c4238b4b090e) (w 0x11ce3da8760838f 0x116c0e388411866 0x1f6c3f582af04ee 0x105a069c0d30f7e))))) (q (q (q (q (w 0x1dc43d541c78dde 0x1f1a3b8cc331276 0x1d9a3b8c7711866 0x10ce1578433090e) (w 0xdda243c073151d 0x1de41aa84c90572 0x1dc421987c50f8e 0x244a0e3cc53038e)) (q (w 0x1fac0e386e318ee 0x344c3bc41c781a6 0x11ca1bbc43f1006 0x17e437788411426) (w 0x1efc13b87830572 0x34c3f58377038e 0xdde32987e8838f 0xbac4ed443398a6))) (q (q (w 0x4a43ac827908e7 0x1dec3db886d058a 0x71c06987eb0866 0xcbc2568c3881a7) (w 0xf645108bc4838f 0x30bc2cc84f1079e 0x34c36046ef86aa 0x194c48d40d3800a)) (q (w 0x2144348477198a6 0x68c34847b58346 0x200c1df84f09007 0x20b40b387b50992) (w 0xefe069877108b6 0x1ed60ac809f01d1 0xc439281c70ed6 0x200e421844d08b6)))) (q (q (q (w 0x6840c88bdf17a5 0x220418983110d22 0x1fac1df88551006 0x1e4a0d0c0d308b6) (w 0x113432983bf9a26 0x200e0d087eb18a6 0x20b4428c5f917a9 0x220c15c836a90af)) (q (w 0xde442b486d8f1a 0x39a42bc45b0bf2 0x314c43c89450046 0xae40b382a10186) (w 0x178c3c588730f52 0xb404980e88f53 0x21ce36a8bc50cda 0x30bc30e8599091e))) (q (q (w 0xd5441681671442 0x309c43948778bf2 0x1874247847f10e7 0x17e443b886d02ce) (w 0x17e41bc486d84f6 0x9ec43687a890ef 0x116c43b830f1212 0x215c0d481ad0332)) (q (w 0x20c45b185cc8f53 0x31ac61381ad0332 0xdac42284fb17aa 0xc3c247890904f6) (w 0x20fc42082b90c3a 0x200c3d487831076 0x68406985f908b6 0x6b40cc88728f53)))))) (q (q (q (q (q (w 0x1874247847f10a2 0x21dc2fc87e302ce 0x116c3d484330fb6 0x1134689443381a6) (w 0x222c0618bee8f53 0x242413d836b0542 0x1ea444084c9061e 0x21d43c785e30572)) (q (w 0x68421987e51086 0x189c2e341a18fd6 0x68418789090ee2 0x3dc3b544338fd6) (w 0x17841fe8435038e 0x684219843f10aa 0x189c41080d30fd6 0x1e3a069c7eb0342))) (q (q (w 0x10cc3f280d31a26 0x34e3f581a1087e 0x6863b9872d038d 0x1e02069c0d30009) (w 0x10ce5eb84370126 0x34a21bcb1d152e 0xbac3b445c792aa 0xabc359476b9502)) (q (w 0x1dae3b587c68d67 0x171a3b8c35f11f5 0x10da2fac7d90bea 0x25e23d4c5f906f2) (w 0x2aaa401c4cf1266 0x200c3c58b750982 0x1e143a981590642 0x200e18985f90f52)))) (q (q (q (w 0x200c3c88b4b0ed9 0x1e9421b476d86c2 0x1b323d2cc570eee 0x1bec3d281c705de) (w 0x113422d876d095a 0x1b36329891b0bc6 0x1bec27ac4f511b5 0x1b343b883fd0bb6)) (q (w 0x189c2f1827b0ca6 0x71c40146cd889a 0x28641b087110fce 0x17d413f86cd059e) (w 0x34c18e845b01b6 0x194c3f485c7089a 0x17d42e380d30d9a 0x344c3ec41c79896))) (q (q (w 0x71e2e381c7089a 0x2a4407380311045 0x1e34073c4e10186 0x2a44190444d8f8e) (w 0x17d6619844c89c3 0x1acc366c23b09c1 0x1ace2fa87570ea6 0x11ce13d82af08e5)) (q (w 0x1f143e584c90ddd 0x1dac0b384730f7e 0x10fc43b86b3022a 0x1bbe2fc8a8a8d67) (w 0x1bbc3c580e70f89 0x1d4a226c115089a 0x1ef2073c75701ce 0x10fc22680e708e6))))) (q (q (q (q (w 0xd7c35985350b1a 0x1ed2073c5e3087e 0x1404295444d8062 0x259463689028d67) (w 0xd5430e8a21091e 0x1e2c3c881670992 0x17e43d487830f1a 0x1bbe188831310ee)) (q (w 0x1ea43c68a8b0f15 0x17e437785350b1a 0x39c21f85e306be 0xf3c1ec8bf281cf) (w 0xd5451084f1185e 0x184c6ac46fb8992 0x1064290854d0bb6 0x1f9c2ef85350a3a))) (q (q (w 0x1f8c13c81670df6 0xc443db87db0fc2 0x10fc43b835f0626 0x10dc3bd441981ce) (w 0x312c07388770832 0x71c2e380d308b6 0x1dac23985f481cf 0x4542fa44198f8e)) (q (w 0x1f1423987668a9b 0x1efc37d87ca88e7 0x21dc2a684731506 0xc44189841902ce) (w 0x32ac6ac44198dde 0x19842dd85a30a36 0x106413d85e30a6a 0x1066313831d06be)))) (q (q (q (w 0x176c30886131ab5 0x9ec20c83fd08e7 0x59c37d44198bc6 0x1f6c3f087e30fce) (w 0x153643b83130622 0x177c29a8d290cc1 0x189c18e835f0a9a 0x9e4239454d8832)) (q (w 0x2fb41b08a19059e 0x10642a683fd0bc2 0x2dd220cc0db063a 0x178c1fe84351a4e) (w 0x39c20c8c4a88e7 0x71c2e380d308b6 0x146c2a9897881cf 0x29dc30886131ab2))) (q (q (w 0x178c15c8d4904f6 0xcb45f641c78fb2 0x39c0e38c4a8833 0x34e00280d30b8e) (w 0xd542648cf10541 0x71e0eb85cc81cf 0xf82069c0d31069 0x157c36d43e18556)) (q (w 0xcec305451b8ae2 0x27e219dc0a712da 0x1f622a6c27b0556 0x19242c8455f83de) (w 0x189c18e87c30b47 0x19243e345bb8f2e 0x10c45b982a68b8f 0x12c431282d901ae))))))))) (q (q (q (q (q (q (q (q (w 0x9ec30684b705e6 0x1924366878c8963 0x178c2af85bb0962 0x1de22fac0db03f6) (w 0x2f643a9460b93be 0x59c3058a3f13be 0x157c2dd84b10bea 0x17d606d81fb0bc6)) (q (w 0x1f8a305cbd90ec1 0x1dec4ef81670c92 0x2d2c3e645f58bea 0x1e6408786470eae) (w 0x12c2366c7b70ef2 0x1c22087c5e3021e 0x1b342ac8913089a 0x68c087860a8963))) (q (q (w 0x1efc41e88430fb6 0x1e5c2fa84b10f06 0x26f2258c0db0abe 0xc742d187c30026) (w 0x168e69187b68ab3 0x13822fac4b71871 0x348c3bd44e1848e 0x1dba305c3fd0bc2)) (q (w 0x13843238a5d17b2 0x17d2305c6490c16 0x168a21ac3fd086a 0x10fc21a83fd0c16) (w 0x12c42af85e10b76 0xb140f78226886b 0x189c2ac81ef8c2a 0xdac25185c6844f)))) (q (q (q (w 0x1edc15c827b0c8e 0xbc40af87aa8947 0x327c15080d705b6 0x192430682b904f6) (w 0x13245cf415f8c8e 0x57a258c7e10fc6 0x36c4f484b10bc6 0x224a258c6491522)) (q (w 0xae413d8c9f01ce 0x21e462287e90bc6 0x185432486470962 0x43c3ec40e7886a) (w 0x10d411380db01ce 0x318c13a82da81cf 0xa84422884701ae 0xae413d8c9f0c8e))) (q (q (w 0x39c42187db0bc6 0x7bc30680db0946 0x6a45ec40e7886a 0xae419680d4844f) (w 0x17842dd843f176a 0x36c21a81ef01ce 0x39e04f8a9a81ab 0x9d631384e11975)) (q (w 0x9d4423844d0edd 0xd7c31388fb1976 0x36c08786490c8e 0x3542af85bb0f7a) (w 0x34c18789090fb2 0x1784691427588b6 0xd845f6443587fa 0x10fc21a82cf1432))))) (q (q (q (q (w 0xc7413a855f0b76 0x34c187890901b6 0x261c0fb427588b6 0x57c06b81fb05be) (w 0xae413d8c7b0542 0x1f6430680db0bc6 0x16ec21a841882bf 0x35413a81ef02be)) (q (w 0x116c06d830f1212 0x4c48d40d381a6 0x34e069883481ab 0x1d920afc0db15dd) (w 0x7be3e782eb0f2e 0x2d4413ac7970fbd 0x34c18e81150612 0x1d520f7c1ef03f6))) (q (q (w 0x1e6216fc2eb05d2 0xc2616f875705de 0x10d617487970f4d 0x7bc21a82d10f85) (w 0x7bc17687ce83df 0x1ad444941ef9896 0xabc4048aaf0f26 0x194c4f488990fd2)) (q (w 0x20243cd42af81a6 0xabc3d88b4b0eee 0x116c069865302b2 0x2a0c3ac42af85d2) (w 0x34c22b82eb055e 0xabe06989191896 0x1f442fc898b0f91 0x246406942d1882e)))) (q (q (q (w 0x7bc15782d105d7 0x10dc22d41ef8c92 0x1f7a20bc84d055f 0x34c20b87891012) (w 0x10da20bc1ef0f2e 0x1e3a21acc5310aa 0x10fe22d843518a6 0xa0c0ce826d0cd5)) (q (w 0xc4c34381a31852 0xbbc3d98b1d0622 0xc3c5ec89090ee6 0x223c3ca81a3048e) (w 0x116c0f7843f10ba 0x105c48c86531236 0x314c3f2419d81a6 0x7be069819d1012))) (q (q (w 0x34c0ce880906ed 0x105c48c800503de 0x1fb20cec64901a6 0x24220f7c7e518a6) (w 0x24e41878c3305be 0x17e43cb886710ca 0x1e5c43742df833a 0x1e5c16f87c286ef)) (q (w 0x2a0c13a42df86ee 0xc742c882de84eb 0x1e6a16fc19d0c4e 0x4a417485f91272) (w 0xb7c2288a830fca 0x30cc184441781a6 0x17e449c830f1212 0x105c3e4819d0f8e)))))) (q (q (q (q (q (w 0x1f4454187ec882f 0x34c16f8451082e 0x1e3442982ae85bf 0x21dc0d18850855f) (w 0x34ec348441788b6 0xd3c187890905de 0x116c157841710aa 0x1ddc1778752869f)) (q (w 0xc3c49d89091866 0xb7c157834f0f1e 0x3dc3b942af833a 0x21744ef87b305de) (w 0x116c0b3830f1212 0xb7c15788870f2a 0xabe3f582eb033a 0x1d643cd82ef0251))) (q (q (w 0x1f8c3f28c331276 0x1fac2288d13033a 0x1fac48c80d3055e 0x344c3f6412981a6) (w 0xabc094837708a2 0x16443e7412981a6 0x3134157c627063a 0xbae094819d05bf)) (q (w 0x34c17584511505 0x24241798768869f 0x1f1c0d1830f17b2 0x67422d878d1102) (w 0x277c05643778252 0x4a43bc830f1212 0xd3c1bb845b02ce 0x2f644ef86dc815b)))) (q (q (q (w 0x312c0b382f11a76 0x89c3a9441788b6 0x242417882f30eee 0x2b420b878f061e) (w 0x4a422d834f06ee 0xd3e40c8128815b 0xbcc3cd80e70eb1 0x1dec22d8c4b05e2)) (q (w 0x4a4056834f0f6e 0x2b606982eb1232 0x674689845105bd 0x2b606980ad0252) (w 0x1d62073cc4d0251 0xbc4179879b044e 0x246418789090fca 0x2b407382af0f6e))) (q (q (w 0x4a40ce80d308b6 0x246a073ca81015b 0xd2c020412983de 0x1e05680068083) (w 0x11ec0cec32f1871 0x10dc3c441ef8c3a 0x1f3c3cb845b109a 0x246a16fc007044f)) (q (w 0x1c16886df086a 0x116a175c45b0ca6 0xefa178c91b086a 0xb44178878f18a6) (w 0x34c3298457000e 0xb4606982df1232 0x116c0d18bd90341 0x223a0d0c0d308ae))))) (q (q (q (q (w 0x1c3e881a11232 0xb443ca80d305be 0xbac22b80408343 0xb3c55783630fda) (w 0x36c18e82df0342 0x10622d800701a6 0x17e4228870f03dd 0x1a420d0c2af01a6)) (q (w 0xb460d1845b10ee 0x684168872503dd 0xabc06985f908a2 0x16020d0c041000e) (w 0x244a0f7c34707ca 0x10415789190342 0x116a020c0d3000e 0x10400241a197b2))) (q (q (w 0x34c5a887de8083 0x13d445042d18f2e 0x39c09442f18bc2 0x194c02082d105e2) (w 0x4a611380e781a6 0xbac1fe84451249 0x116c06d80e70252 0x9d2073c0d30082)) (q (w 0x10640698041088a 0x111422d80db1506 0x11ca094c0d30082 0x29d41678445065a) (w 0x1040738627055e 0x116c06d812901a6 0x1924020c005063a 0x106c1a38d5681cf)))) (q (q (q (w 0x68c48c88808253 0x89e3e3876917b2 0x1f3452e81a10edd 0x24240878227151a) (w 0x10432380db061e 0x34c07382df000e 0x34c16f891908b6 0x3492003c7d91226)) (q (w 0xb7c1fe85e1061e 0x1e3ec8041000e 0x2b44048a81055d 0x1c2f182b9177e) (w 0x1e41a87d901a6 0x1d3a020c93b10dd 0xab41ea40ad9276 0x34c49d87ec81a7))) (q (q (w 0xdd2056c041015a 0x914017832100ea 0x156c0388bc50e66 0x186c5a28c9b0ad6) (w 0x1d3c39f85f90672 0x34c18787410416 0x7643d3407184fe 0x1c43a287fb01cf)) (q (w 0x1c63ec80ad061e 0x1d3c43780d30fd9 0xce40d48c02815b 0x10449d88490fa2) (w 0x13dc11487028083 0x18bc153858d003e 0x17bc06780d1024a 0x138c189881509a6))))))) (q (q (q (q (q (q (w 0x149c1b085f904f6 0x373c17787a2821f 0x1940878a350e6a 0x1bac29384fb178a) (w 0x43e2fc83790db2 0x26dc0578b2f1799 0x134c1f78a3506b2 0x1bac064810f1796)) (q (w 0x1b5409886c90d2e 0x154c24183090db2 0x28ac46c83791036 0xc4c2fc8c2712f2) (w 0x1974002801309c6 0x32240d18700821f 0x3ba0d0c4fb191e 0x26bc22180d11392))) (q (q (w 0xd840d0883f0bde 0x302428a40ef8a4e 0x2afc5e541a18346 0x138c07783790db2) (w 0x2182077c5f906f2 0x15e433a80af03be 0x13ec2e6826d0db6 0x7661f7813106f2)) (q (w 0x2cbc2e682810a29 0xfbc19c89b7015e 0xd64064842a8417 0x82c36c86c90d2e) (w 0x4c407783ef03b2 0xde440d84830f7a 0x17e461389791456 0x1400983110626)))) (q (q (q (w 0x33c40740ef821e 0x1df41a980d1056e 0x684032896f0ffa 0x12542ad89030416) (w 0x28ac2008c9b0c36 0x201c3dc83390bf2 0x24c407787f70fea 0x1041888313061e)) (q (w 0x49c141404180e2 0x1960d180f71812 0x33e1aa86ff0cbd 0xdac431886909f6) (w 0x1943c482b7135e 0x1fec41e87c304f6 0xc3c0208745109a 0x10636087d900e2))) (q (q (w 0x1f62032c2c314b5 0x15b4073407181a6 0x1c43fd87df0c36 0x2b42fc8931061e) (w 0x68c33181a080e3 0x9ec2bf8a2b1226 0x1418789090f7a 0xa0a056c7d90cba)) (q (w 0xa5c0d082890182 0x21ac2bf87890346 0x9ec2fc861b0ac2 0x1fec3ef886f0f86) (w 0x104498830f015a 0x1d12020c6c100e2 0x189c18e800f0002 0x25aa020c04100e3))))) (q (q (q (q (w 0x68c48940ad8672 0x34e32680d48183 0x10638f80710082 0x1c64e58201191d) (w 0x1f1206ac483163d 0x19b2073c7cb06ba 0x69c14440ef8792 0x49e077810f815e)) (q (w 0x6860028c690081 0x684009837f0081 0x8e0118d4e83b3 0x12a0afc5f102bd) (w 0x34c000420b8756 0x1bc0388c3a81a7 0x46c044810a80e3 0x1a8408f804b090a))) (q (q (w 0x12e342867f0d16 0x125c1d282930239 0x277c0de804a8113 0x1a2c350808910f6) (w 0xc4419080e900de 0xc4c0698b4510ba 0xd12025c1590142 0x24841c3800d00e2)) (q (w 0x24ac44a887d0366 0x10c456829d041a 0x1a84044804b0f2a 0x1fb454b868b0d8e) (w 0x30c189831100de 0x21ec19080e910ba 0x4c0ac80a1168a 0x25a40c7404381a6)))) (q (q (q (w 0x15042a18ab5068a 0x1b1c5aa8903184e 0x6f44d881d1039e 0x4c03388ad152e) (w 0xc44189800109c6 0x25e419080e900de 0x21dc025ca2b092a 0x9e402180d3000a)) (q (w 0x2cbc0e3406785aa 0x57c00340718626 0x226047827f0612 0x19a085cb2f0a29) (w 0xb5413c80430112 0x22658e891280cf 0xc4c06f80c503ad 0x394006834481bf))) (q (q (w 0x1ffc36380df133a 0x24842e689130622 0x1bb43178ac707de 0x1a2c61385410a7e) (w 0xc4c13f84e31206 0x25e42fc80890622 0x1451584950906 0x406982d500ce)) (q (w 0x62c0c381d28113 0x15cc2a0866d0b9a 0x1ffc10386c500e2 0x101c489831f0622) (w 0x22404a80a501c2 0x25e42fc827f0026 0x1451584950906 0xde406982d500ce)))))) (q (q (q (q (q (w 0x19e06980050bf2 0x1c65158b4312f1 0x277c11f87950f0a 0xc4418980d30642) (w 0x1c406980048113 0x2240b183110626 0x17e442e406780ce 0x15343cd407186f2)) (q (w 0x33543ec40898eaa 0x34c03880670112 0x10e16a82790086 0x240a033c6a30641) (w 0x37e033808982c6 0x28ac5fa8483092a 0x34c03883110626 0x10e06980050086))) (q (q (w 0x34c0388ac50095 0x1d2c4c8404b8086 0x24842e687bd01c3 0x1bb43178ac707de) (w 0x1ffc34585410a7e 0x12c0b18ac51206 0x34c038800109c6 0x17e402183110626)) (q (w 0x25e451584950906 0x34c03880668003 0x22451584950906 0x120c24a800117ea) (w 0xc4c06980711456 0x1bc4fd40018622 0x3845e987ff0642 0x28a44b5826d0032)))) (q (q (q (w 0x1c43e880a71322 0x10c000804b81a6 0x12c5a283130622 0x312c18983110086) (w 0x10e24a8d048003 0x12e46c85c31921 0x16d2033c5710c41 0x440244071844a)) (q (w 0x19a008c209040a 0x2eec3734049892a 0x2265fa80de80cf 0x34e13b829d0dc5) (w 0x17a413b800115b9 0x17fc595861c81bf 0x37e06f87d881c3 0x37c072c0011341))) (q (q (w 0x22ac0708c9d01bf 0x186c2a98b7681c3 0x1f644c58001025a 0x37c2fb85d701c2) (w 0x22ca06fc7bd01ca 0x39c37940e19936 0x2b6a073c7cb0f7e 0x331c0d8411f826a)) (q (w 0x154110821b0676 0x1a9c361831b068a 0x19ac00186670d76 0x25ac30d80190a1e) (w 0x9bc24a8991023e 0x289c2e2826b04da 0x37c0538001050a 0x122434e4003800a))))) (q (q (q (q (w 0x37e31a800480ab 0x20b20afc19f03a9 0x269c53b41878c6e 0x6c61f8840e831f) (w 0x63a0dec1631a1d 0x9dc000812d0bd2 0x63e3198834825b 0x71e2a8822d0795)) (q (w 0x1f620e7c22f1a65 0x4b600187bd025a 0x16dc278858d0b39 0x74e1ee84f283a3) (w 0x27ea0ebc48d13a1 0x9ac10d811f181e 0x81e0c38002840b 0x414282050641))) (q (q (w 0x81c0968ad5014e 0x154c287851e840b 0xcc431a888500e2 0x9ac4d4898d1322) (w 0x29c42982850b96 0x59c0b18153025a 0xc0008205063e 0x607280030c6e)) (q (w 0x9dc62e82ab0e15 0x1c609d84d48007 0x1b8a072c1930cd5 0xaac148412d943a) (w 0x9ac3ea413b84ee 0x58e2b0862082a7 0x122423e840b0215 0x1e7402b877c8217)))) (q (q (q (w 0x81e0d68c00840b 0x3ba104c0010e3d 0x11ba106c2850126 0x20c4106422787fa) (w 0x1b542fe8be2841b 0x20b46a0891a8453 0x1e8441a863b0c7a 0x107c253841c845b)) (q (w 0x52446e84de845f 0x20dc0fa83cb0f0e 0xeb41b5822701ae 0x36c307827b18f6) (w 0x189c2ee863d045a 0x8243ec82b90c76 0x34b43ec40d7906a 0x22020a4c8350412))) (q (q (w 0x1c8c44289231316 0x18ec31e89090bfe 0x59c01241f5906a 0x224c1aa8ca0804b) (w 0xc2c186802511be 0xd7c42c8879108e 0x24242ee8bbf03ea 0x7ec41a82b90c76)) (q (w 0xc82012c627045a 0x24dc30d847f1266 0x2b5418681670bfe 0x24240fa802502ce) (w 0x1f6406b8149000a 0x960c789130412 0x35e10681a717ad 0x5261e286fd0b3d)))))))) (q (q (q (q (q (q (w 0x9e013833706e9 0x1eb20c7c56d115d 0x27d20d3cc2717ea 0x36408041f58062) (w 0x4062b6899481b3 0x83622a8bbf16f5 0x3a2113c33914ad 0x4f467240918122)) (q (w 0x13cc56a83a10bf6 0x2f94310861d1772 0x59c2498a8f0436 0x9165fa8be2845b) (w 0x9d6317821b171d 0x162a0afc23d02bd 0x2e42140c38f072e 0x43a842938876))) (q (q (w 0x134214bc00710e2 0xa761aa842712de 0x1b52157c58f0d65 0x31e215cc621091e) (w 0x9ec42d42cf896e 0xb7e30684a485a3 0x1862175c4c90859 0x22ea178c5fb0ab6)) (q (w 0x6e42984309858e 0x174469941b98b2a 0x6761cc819c866f 0x2232181c3030f41) (w 0x2f9468189031786 0x319c1dd433b8aae 0xd3e1fb83f516c6 0x44a1acc4931465)))) (q (q (q (w 0x326c36a411388f2 0x1732024cbf50092 0x1274285835d88ce 0x24dc613861b0752) (w 0x9ac51485ff04d6 0xdde2b48c1686d7 0x462070c13101c1 0x66c1bb43798126)) (q (w 0xdfe1a58a0286ef 0x1732027c3e3009d 0x1dc0ed43a18a82 0xae0b2802b09e6) (w 0x2f5a1d2c5610a21 0xde454b83ab840e 0x1a6c07443bb837a 0xc4c188826d0512))) (q (q (w 0x56404f82850642 0x4060cf8100877f 0x76c09a822100d9 0x101c1d0406d83aa) (w 0x9ac30e83a901c2 0x40ec43c59182 0x305a1e5c4030793 0x15b45ad43d58ac2)) (q (w 0x1d7c6c28c7c87c7 0x1f4c3068c4905b2 0x11fc30c43e584ee 0x2c6a343f58bfa) (w 0x3a4190813900de 0x9b4144816701c6 0x10cc3394139850a 0x2f7c0304407915a))))) (q (q (q (q (w 0x35e06b824480c3 0x9161fe84410839 0xeae1bc83ab18d5 0x16da205c447124d) (w 0x9d42da4417844a 0x81c36a4419977a 0x10b61038aa88837 0xa22077c0ef0091)) (q (w 0x10ce057896b0032 0x104c5608d59183d 0x91c4e944139542 0x10de17e8ac0886b) (w 0x3ce0b880f31259 0x188424786d9160d 0x10fe1fa855712f2 0x5445de82750b6d))) (q (q (w 0x132424884f11a3a 0x5461eb8c150782 0xf06339842d1205 0x122c216c5611855) (w 0x11362458162888b 0x4c4141830d00c1 0x9ec16c445184d6 0x94c463817088ab)) (q (w 0x5c217ec2fd0c1a 0xfc068840b125a 0x115e2ff8b528817 0xa14057809b01dd) (w 0xfb61f685a081df 0x260430d81910789 0x12b442743c58bfe 0x163429d40bf817e)))) (q (q (q (w 0x7c555862f0e4e 0x7b4230445b8042 0x1c7c0008715056a 0x9ec06d801f003a) (w 0x28240b284f083db 0x88430086030632 0x48c0b6845b018e 0x13242f686e30e36)) (q (w 0x17c1de83c30e5e 0x7400f805d00b2 0x48e38885ef0e42 0x12d451688390f41) (w 0x7bc41c42b588f6 0x28f415a80d70f42 0x1cb42fc8bb90e12 0x1c3c09187290c9e))) (q (q (w 0xc7415882a90e16 0x1cbc26485cf0e36 0x16402f83bd0786 0x1c8400e801f00ba) (w 0x2a520f7c7110bde 0xe7c2cc847f090e 0x319455588e509e2 0x132438d872d0bf2)) (q (w 0x7da15ac80b02ce 0x11ec31282df0862 0x17c17682d911ca 0xf0c39785cf04f6) (w 0x1c842f1801d003e 0x20b440581670bde 0x153c218839883ef 0x1c2417988e10afa)))))) (q (q (q (q (q (w 0x1c344f483bf0e52 0x1c3c472847b05be 0x202c0b382b503ee 0x7b4231836503de) (w 0x1b8c2e7827b0e36 0xf0c3978d490bda 0x17402c805f077a 0x178c416801d003e)) (q (w 0x36c38885ef0e42 0x7be047813883db 0x59c472847b083a 0x20b438d880b0b22) (w 0x193c39442b58e5e 0xf0c15a831d0246 0x17402c805f077a 0x1c842e8801d003e))) (q (q (w 0x7b441687110bde 0x1c3c15481f68247 0x16402f83bd0246 0x48e3888d4900ba) (w 0x10740b3847b11c9 0x17441548c951016 0x17442785ef0e42 0xd3a0fbc05900be)) (q (w 0x13ec2578c890332 0xcc438c8725053a 0xe6c25a8347069a 0x209c2a783991982) (w 0x35c3d082ef14c6 0x166438481f70e1e 0x31946578bb9109e 0x48c39685f901ba)))) (q (q (q (w 0x174413d871b03da 0x13246a485ed0dc6 0xef41e1872f105a 0x7c02e805900be) (w 0x1c442f78721003a 0x1c1c159800e81bb 0x17c1de83c301ba 0x7400f805d00b2)) (q (w 0x1c7a06ec7111a92 0x1c245b4812383b2 0x202c387870b01ee 0x1c1c15982ad056e) (w 0x7c1e1872f0e36 0xe6207bcd49003a 0xb642a784311ace 0x76602f82f311c2))) (q (q (w 0x200424e85011669 0x1c920f6c71b06aa 0x243448887290776 0xea40f687190896) (w 0x76439689791456 0x8400d871b022a 0x174000884f09c6 0x202c387805900be)) (q (w 0x7641df870883b3 0x766405871b0e1e 0x193439682dd12f1 0x2d2c19087290462) (w 0x1440ac89df0f42 0xba44948111071e 0x1c240ac89df0f42 0x7d2028c05d00b2))))) (q (q (q (w 0x112c21087190662 0x14425688ff192a 0x213c0ec82ab0e16 0x17402c880b0002) (w 0xf0c397827b00be 0x173c2e8801d003e 0x3dc6a485ed0dc6 0x1342028c5ef0e42)) (q (w 0x2aac5d981b9055e 0x1cb432c85f90e52 0xdcc1b8839d0ca2 0x20e20dcc3550062) (w 0x1af43d08553009e 0x28f418e859306ee 0x1c3c0dc87190b9e 0x3524158870b0552))) (q (w 0x1c8406e80f700a2 0x17e42f686e30bde 0x17c1de83c30e5e 0x7400f805d00b2) (w 0x4f8e22 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5704785945),(1,1107986125794893864),(2,2064508),(3,8523808833),(4,100616656707686),(7,139653010686105),(8,663568504858214719061443706896),(9,69826572361793),(17,83022322073625),(18,1148483880039546905),(19,360330306286460933),(21,3579082704007775592465),(30,8892303531561723437201),(32,1026937271796375576),(33,68727060734029),(34,14462814868921438257198),(36,1783494177620344877),(37,68725181227033),(39,611608877558887476665842016314),(40,9113704987894343983239),(42,454916894383251476),(43,1139511323186798761),(48,1967586869847562073697512176467986),(49,64986552030362043277246598),(50,8892235966570518880409),(51,963839046244278292),(54,237708063367347596503801888792),(56,12913288357932669026327),(57,53332622581777),(61,55528894341140),(62,118781131196211020866109476),(63,76471310360148176395403288),(68,2535524053240387851786628578394137),(72,144131132672335880),(78,184665178854596613),(86,454910296507981844),(95,4564089382913093014977612993790005),(96,92365755162661),(103,55617339782617703834640457),(105,100617462030438),(106,68725584339012),(107,37783433305403195205722137),(108,65289890294415920385392776),(110,135804719521850),(111,17114734716),(112,309517049491862671484468346884),(114,14499595728040543535108),(115,55314997836400238071971892),(118,32946327961800136819097604),(119,4612068867280225058861),(120,55617081717386495095152791),(121,65591346981557735961862278),(123,9113704985145296085016),(128,68726255099945),(133,2048763558447101680425225299312644),(135,46732801318917),(137,14966800539),(140,3556933651),(143,2080579604),(145,116556755902488),(146,8302034750497363517593),(147,1787975784867405842),(148,70730277996751719241498825),(150,140203907399782),(152,5704687635),(153,53332488216599),(156,3579019666808272789524),(157,100617462030484),(160,7969822189595405746312),(161,218256615219229),(162,103915996815404),(163,51682885648415),(164,38085295888491165784457232),(165,14832083003),(168,38387564173822132501422109),(169,102266795630643),(174,9335178522162772082732),(175,508962286250303526),(177,68727060865116),(181,828762948696875110),(182,572019281996005414),(184,869290396399902854),(190,68725181423645),(195,17114832992),(199,68726255214637),(206,8634067138275356352716),(208,1135023662853267480),(211,125355869315179),(216,50583642480660),(220,4564020046482722351081294748000281),(222,62126769250321),(225,102816686710828),(226,69822587350213885338714246),(227,131957436235947),(228,563006585048506409),(229,100067236438119),(231,626473226818980379858994307229),(232,631424986975576898876647800864),(233,508960090381090833),(235,436896998315237396),(239,454917444138770437),(241,92919873732657),(242,1697280620209132158980),(245,101167216934956),(247,5497566626014617313305),(248,737829794609565677363315097612),(252,71335257280268613717442733),(258,76471421103678956757155880),(259,1787984580960362514),(260,14227611673),(261,9887873682463994781700),(262,616568496914700356387263946900),(263,454911396825112612),(264,968375087236792479),(275,30528955996468540493701156),(276,14610384314612012662860),(278,563003284097572889),(279,70730610029136197289484436),(283,314470926044037348120745877545),(290,990910129816936596),(294,193137990749621265949394190352),(295,15089873544343584096289),(296,6789226074075802443912),(297,58337570702943275355152518),(298,609124836751509062139663032454),(299,1085464828318040198),(304,139100771778741),(307,454910295165779973),(313,549493036313698323),(314,314470018906865200539743010832),(318,619044377214654560521313239220),(320,1135037413527871660),(329,1013430876867567812),(331,1144030863786180673),(332,8191322751510859112615),(333,79791760641907464358526992),(338,824256599686324326),(343,62129588461638),(348,119688268314313756066398286),(349,594280739987717642372718010396),(359,9335178530960543539357),(360,1040434330609311910),(363,103366643761306),(368,106115422945461),(373,572010484829044758),(376,68726658211932),(380,139101174423733),(382,76471679376111494430400646),(385,139100905971756),(386,1139510222869700636),(388,1121513417351774361),(396,2877980337763766222864),(402,68725986992187),(405,1613958),(406,199),(407,1728646),(409,445906946349367316),(411,9224425999028509573298),(413,37783101178434328218288157),(424,125358017413317),(427,50583239565331),(428,563012082338209821),(429,179227241136199),(430,549493036850831410),(431,14362935495),(432,15436677319),(433,15436792007),(437,2535551293361492078377052473098265),(443,563012079385419817),(444,3556974611),(447,8449622212786611527828),(451,55617339782617703096328230),(453,277331515939669833294834925612),(454,1679494),(457,1794182),(458,1925254),(464,549499085104234546),(465,1532083),(466,563012082607079492),(469,37783433323428040753455129),(470,1148520721666203798),(475,125357748953229),(476,193138293128650120546559967261),(478,837765198806908986),(479,4685824311230845919257),(480,18777394186684689452473843424472219664),(481,1148520721598955670),(482,37782068160762902418366468),(483,79),(484,116556756066369),(485,8523522113),(490,563012082606710820),(493,463922444504834121),(495,139103053717600),(496,959367338091946141),(497,68726255288365),(498,76473044439678748326289589),(502,10884146518071693852718),(506,68726725288027),(509,14942268070955837972498),(511,1139531116745236628),(512,46733808017427),(514,7969961822626411634841),(515,2271823010275190704807810636652560),(516,454910297178931221),(517,532374972536421128722632089734),(520,564565947767651419570452988041),(521,626466878999102119137745543316),(523,62127776071727),(524,2576145826757106162631125745516560),(525,262473817026211143488928784402),(534,4612194980716792684564),(535,9408852906269715611846),(537,5704687621),(538,508960088569225245),(539,9335178527112722653357),(543,309519166071412811203846193198),(546,4612194980717128228884),(548,972895729294401689),(550,563012082607071317),(552,29319587423463797133058089),(554,1126003273486491818),(555,68727060521005),(557,6752116386754567479390),(567,140201826934967),(568,572010485097603098),(570,995415926790119602),(571,69827377856604),(576,4169419077551936512045),(590,262472305979671137239970709532),(591,108863933456486),(596,968380035307593881),(597,127005875396777),(605,7121289984300931088537),(609,32040113316027771239383056),(615,572019281995980887),(619,12913288357382577635358),(621,59380406312996),(636,563017030879158357),(642,9076622340864785719440),(651,508967237810921517),(653,15053106174029839581229),(668,1121523313090568345),(674,99516071190556),(679,986391685037965469),(683,8389533803),(701,65288783422205408773832849),(706,9335178522163913654445),(719,13503584177088541573166),(723,140203773485158),(724,532372554500314458727791304864),(725,1144046262788374702),(728,828761848849604761),(734,250089580671711853758600372228),(750,16712130686),(755,1783478784927080480),(772,7379472317346789302344),(783,563009333827960900),(789,9408663734191557648528),(800,17114734688),(820,1751958535203831884),(821,216056316706820),(822,218255339962372),(823,55617339782617703767531593),(824,1806001730732277836),(825,1783468336479453200),(826,224852409729028),(827,1769961386357833749),(830,3252489),(832,3219725),(834,1751943139087859728),(835,1765453937969971216),(836,172883715272957970601425180759861584084996),(838,3219781),(839,1842015131635269648),(841,3252501),(842,3350805),(844,3252503),(847,3219739),(853,3252519),(855,3350823),(856,3219755),(859,18777434771313053262932124836527620100),(860,3219805),(863,3350847),(864,1867876),(867,3252549),(869,3252551),(871,14647169704821623529523),(872,905329639786094745),(873,7121289989798959063200),(874,1783483732595425356),(875,1139511323186798745),(876,1769972933713313868),(877,1837526928123871308),(880,869292046204256390),(881,1884262),(883,1753174),(889,127006882062505),(890,60480052543535),(897,95668115996806),(898,120960574455942),(900,1277980),(905,9335020890678189547701),(907,990909028023566470),(910,990909029164671124),(911,1736788),(926,46733204037657),(929,549494685379813411),(932,572019281996038214),(941,959367338091946137),(943,1139513522344337577),(945,35736879603729),(960,218256615219220),(963,1148548761762881719),(975,594275903767840261855075115060),(976,1409068),(983,454899299512557576),(990,1474612),(992,846777897163399252),(1004,182),(1006,117110136283164),(1015,25691629174821564790792213),(1017,68725651447828),(1020,8855464068462991482920),(1024,51133398310982),(1029,1572928),(1031,6789226070776260771984),(1037,563017030409297997),(1038,121509256028245),(1041,1638472),(1042,549494685379739683),(1043,135802304028826),(1044,16577388646),(1045,1148521271623344298),(1046,1835104),(1047,60480052568102),(1048,218256615301124),(1049,572019281996062758),(1050,2031736),(1052,505137873599138095433996525703),(1063,954858789118541908),(1071,83018967064646),(1106,508960089374457885),(1107,8523220017553987543176),(1108,1121502422235496621),(1110,277322144661395775844646109200),(1111,8389492795),(1112,3763460089245669244944),(1113,32039854985043495507607556),(1118,117110270763161),(1120,3959857172),(1121,55528894382121),(1122,108311895253074),(1123,9224218816401341014189),(1125,563003286043754525),(1126,3763523139640452431888),(1128,619042866131027395395489865862),(1137,35737349365785),(1138,572010485164728352),(1139,1139545959749345458),(1140,118209782390937),(1142,1121531561441165465),(1145,116010826244244),(1150,9076770979996407218326),(1152,136901480063124),(1153,32039854985043496313012240),(1154,833265447134036008),(1155,129757741752521),(1156,1523770),(1157,136903761535060),(1159,1697253593662491852804),(1161,1376296),(1162,16980418604),(1165,1966192),(1166,436895897662758932),(1167,1040449724912951465),(1169,1876102),(1173,101167352037526),(1174,869295345141883030),(1176,1245208),(1177,309519165997544756919428063262),(1179,8389361723),(1181,69827377799213),(1185,1148519072331612310),(1186,1085468676877262984),(1189,88521223381088),(1191,454889953663721480),(1193,1139528917520195737),(1194,15369666760),(1196,4685981960860659884105),(1197,8892235973168326844569),(1200,508963389520060457),(1201,8389361715),(1207,40136872591377),(1208,51682885672982),(1209,486445391383207977),(1210,61030076817476),(1212,8523849836),(1213,508966138030718993),(1215,59380540940324),(1216,3959857188),(1217,130857387614409),(1218,29140413816857),(1220,1139531116543770772),(1221,68727664943205),(1222,4648930819234666364944),(1223,1126003273486491802),(1224,46732801245209),(1225,8389492835),(1226,68726725320740),(1227,32439150157865),(1228,67627213692964),(1229,563009333827960868),(1232,2080894),(1233,128655344099495),(1234,869298094524858417),(1235,16980598910),(1236,382851052867067929),(1239,968376736504160409),(1241,968375087236792473),(1242,454914145604149284),(1243,454911396825079828),(1244,62126769381408),(1245,454910296172298260),(1249,486444290798067748),(1250,1121531560635736217),(1251,7969961829224420925593),(1254,328789163828871193),(1255,508960090381426720),(1256,50583374045204),(1257,53330676416541),(1262,7859159753297432559769),(1263,35737148137504),(1264,9999654962),(1265,60480052568134),(1266,4685981958111746515017),(1267,508960088569258013),(1268,62126769414176),(1269,463926292795432998),(1271,414377898519330836),(1272,508960089106317320),(1275,31133492715770148257153028),(1277,382835107532316680),(1278,116011094679700),(1279,7969952814327913685140),(1284,34156065550755547924774942),(1286,454892702644117512),(1287,102816485318804),(1288,869298094323605652),(1289,68727664812061),(1291,53332018634781),(1296,53332421566534),(1297,4169419070954866581540),(1300,46732801359897),(1301,8523849820),(1303,508966138030923824),(1304,100615582834774),(1306,47834460635158),(1307,905324691513983129),(1308,67626139820100),(1309,68725651447876),(1310,9224241334399477719194),(1314,9076626847213796319401),(1315,14832099453),(1318,102266796220508),(1321,121508518609021),(1324,16980582464),(1325,8892235968219786322073),(1327,414377898519330841),(1329,1058449279075934381),(1330,65289410679062857581273236),(1331,184668477859241989),(1332,1071983719337238694),(1333,38387305919409498479771664),(1335,56631627399206),(1339,137455463710854),(1341,15053020599040051159118),(1348,436895898602283033),(1351,53330676416537),(1354,277330608654923736974124187664),(1355,1783495276662104080),(1358,905319193217540233),(1360,1139539913710731452),(1361,106115490046133),(1362,572019282264498224),(1363,53332421550100),(1364,62129588445220),(1365,572024230469492830),(1369,14610330273066020192334),(1371,3172993119559591542788),(1377,139101173956720),(1382,508960090515742797),(1384,508962287860965417),(1387,6571802793738510381642197017845764),(1388,166075409153982030377393636272170713890820),(1395,74960485212607560323104916),(1396,869298094457921684),(1397,16980123774),(1401,508960090381066257),(1403,59380406231075),(1408,12885942331),(1410,279807395833705592514379399193),(1413,454889953395154949),(1414,663550369827195340507324743684),(1417,7584186447),(1419,563017031214661709),(1420,8456634464),(1422,35736879570961),(1424,16174817376),(1426,2877984841913619259417),(1427,454910294360227845),(1430,3911115109377417396240),(1431,30529029805962833669799940),(1432,1107986675685277735),(1433,463918595072901142),(1435,59380809375812),(1436,61026049794084),(1437,58830650449961),(1439,68727664812117),(1440,69827377766485),(1443,4612235519711112863829),(1444,549500184615862322),(1445,508942494772469785),(1446,75263454514756167123238956),(1451,486444291267928132),(1452,486444291267928137),(1453,68726725320772),(1454,4612194980717128228937),(1455,959369537115234457),(1456,9777152703221035737092),(1458,9076622342513851834518),(1461,38387305919409498479984711),(1465,128654404575399),(1468,7859258841836089974932),(1469,8412688192243150422164),(1470,436865108451442708),(1473,4169459609948582846505),(1474,495452590436966473),(1475,4612194981816908029993),(1477,69826371108955),(1478,495452589698629654),(1481,14610172622886114959389),(1482,14647169698224553762867),(1484,193141617416327579002919297028),(1487,508960090515644448),(1488,106115154485421),(1493,14647106653324711231511),(1494,9187586552426478887065),(1495,463918595744276488),(1499,91816603738182),(1502,38387564236874176417480720),(1506,38387305887874955239497744),(1508,454892702644117542),(1511,4612140924874262872093),(1512,59380406329380),(1517,6789090952341407989793),(1519,53330676359185),(1521,14610384323408709820494),(1522,8389353501),(1523,8389402715),(1528,55528894382115),(1530,8389484589),(1532,53332622319625),(1533,62129654865929),(1534,869290396399935622),(1537,55529901039652),(1541,56631425900591),(1542,65288746528717261757423752),(1544,68725651185700),(1545,25390246441303525124358148),(1547,68726724927524),(1548,68726255165485),(1549,563003283292266521),(1550,968391031162069145),(1552,508960090515800137),(1553,486444290798026772),(1554,59380406329389),(1555,8389484645),(1556,454892702174224403),(1558,16845856892),(1561,69827377766429),(1564,990910679573217414),(1572,139100771754138),(1575,17114800224),(1581,74356833941526190629281944),(1582,1107986675685277831),(1583,7896075762185391144988),(1584,486445391383273517),(1585,508963389520125997),(1589,14610384323408374276174),(1591,436899746289295377),(1597,9076640358562769789097),(1598,6789226075724600008856),(1600,495452589698654230),(1604,454917443333562373),(1607,463926292661215268),(1609,119687235161515096971542558),(1610,99516339626068),(1611,139104126631980),(1612,32439150026777),(1613,8389353557),(1617,1482931),(1618,314474552637028741923312222224),(1619,68726725288013),(1620,68726255525965),(1623,69827176415279),(1624,486444290798067732),(1625,50583239335955),(1631,563012082606833700),(1636,68726725288021),(1637,8117414157133011845148),(1640,103366375415977),(1643,220702223016165384),(1644,563005485268770889),(1646,1787984580960206852),(1651,846777347407552660),(1653,117108257234972),(1654,100617461899412),(1657,3726467505962992566307),(1663,7121289989798958964889),(1664,508960090515283985),(1665,68727060668445),(1668,15717659148632994053505028),(1669,101167352037399),(1670,101167350997015),(1672,62128917061649),(1674,1121523315103834265),(1677,139103053717532),(1680,139104127590444),(1685,9187586551327168585897),(1690,619044377214668071320329609394),(1691,16845856894),(1692,15053110669932885622814),(1694,1139536612960370788),(1695,436884899660742664),(1696,508960088569258009),(1700,12349530247),(1701,9335178527112722489501),(1705,55529297059881),(1712,121510330073116),(1717,55528894308372),(1721,118211795673241),(1726,1040432130579177622),(1732,79791797634489647120973828),(1742,12482682900),(1758,16912474204),(1766,7379400247656378327068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8439283491071 0x1ca40278377170e 0x1cbc0dc87190cb2 0x1c8407b82a90e1e) (w 0x1b8c6a482b10e16 0xf0c2e78a3d0bda 0x1cb42f7801d003e 0x37438880510ca2)) (q (w 0x17402c805f077a 0xc74328872d017e 0x37402882a90e1e 0x17402c805f077a) (w 0x1c62027c7111a92 0x1b542258599170a 0x11ec24d85c9083a 0x28ac3c0828517ca))) (q (q (w 0x16438d817d109e 0x1cb205fc05f00ba 0x1c2404f80bf0ca2 0x1c2c387804f0176) (w 0x36c02882b10552 0x1cbc6a480dd01ee 0x16402f83bd0786 0x174400e801f00ba)) (q (w 0x17bc39085ed0dc6 0xef413d82a70e22 0x17402c801f003a 0xa9a027c71100be) (w 0x7c00e80519946 0x1cc20340bf8e22 0xc3454789330616 0x11fc30d871b01ae)))) (q (q (q (w 0x7e2039c5ff0c3a 0x1ca41c5825f0a7a 0xbec097814d173e 0x11ec23f80730e2a) (w 0xeac3d085530752 0x23c06b861b0c3a 0x44c60d82850e12 0x10e441687190982)) (q (w 0xff421d843d1262 0x1c6c00e88fd183a 0xb54388805f0042 0x2fc387826b0bfe) (w 0x1cf43874073809e 0x1cc38f804f017e 0x1c1c159892a817f 0x1c4400f801d017e))) (q (q (w 0x1c8c26c8124817f 0x1c1c0d089a1167e 0x1c7c05f880b0002 0x17fc388802100e6) (w 0x1c2a039c04f0e5a 0x5e41e280fb056e 0xa14384808f015e 0x6c38d801d02fa)) (q (w 0x2fe027826b0e22 0xc3418583b90e11 0x23c07e814d02f2 0x6c38d801d050a) (w 0x24aa06bc44f04d6 0x35c06ec70b056e 0x2d9438780bf109e 0x13c00f8711003a))))) (q (q (q (q (w 0x16402f805d0e5a 0x240c04383a0817f 0x1c6c5ef80610616 0x374135830d050a) (w 0x186c30e83a908fe 0x17fc05f882d1302 0x745b2870f009e 0x186396801f0e22)) (q (w 0x14aa05fc71b1649 0x200424e89f70a7e 0xdfc371871906aa 0x138c1b587250de6) (w 0x213c38880210e36 0xea402c805f00ba 0x860278c990e12 0x8441681e3151d))) (q (q (w 0x2604385808f0146 0x9ac05f828506f2 0x186c000801f0036 0x17fc39089310c3a) (w 0x144387401b809e 0x7c00e80610036 0x6e039872d0e22 0x1c4465182a918b9)) (q (w 0x154c28e87248043 0x1c2c4c0861b0346 0x13c2ff87110562 0x1c4400f801d1256) (w 0x6c38a80210e1e 0x18cc395401b8e5a 0xb4a030c01b1342 0x1c4400f801d00a2)))) (q (q (q (w 0x1c3a028c0610be2 0x740288b651aa6 0x7340278711003e 0x1c3c228870a80c3) (w 0x43838b65056e 0x1c4400f871b003a 0x12dc6a54073809e 0x274c0cd87090f42)) (q (w 0x2d94387826b0506 0x184123872500a2 0x1c4400f801d039a 0x1cc4278607009e) (w 0x6c4d086350e52 0x16402f805d1016 0x19cc103872480a3 0x12dc18689811a96))) (q (q (w 0x24c19087090472 0x6f40b387a1013e 0x24c41358d41050a 0x1c2c00182b70e1e) (w 0x1ca4039884f00a2 0x17402c871b0c6a 0x202c027871100be 0xe00d89a10c0e)) (q (w 0x268400186370e45 0x7c00e892b0036 0x13c405830f0e22 0xacc51489308007) (w 0x9ac38f892b00a3 0xc010870f009e 0x186388801d003e 0x1c92039c1770e11)))))) (q (q (q (q (q (w 0x265c0d187a10826 0x9ac142808f0506 0x261438482ff096e 0xac4159870b1262) (w 0x6c38880611a92 0xc010870f04d6 0x132422d4003809e 0x1944327882d0e52)) (q (w 0x1cbc30285ef0e42 0x13c38880030bd2 0x1c641aa896e8037 0x243c39283310696) (w 0x68c0c8847b0842 0xde4427808f0146 0xa0c18b83151456 0x24c41358051050a))) (q (q (w 0xac4159870f0e16 0x17c02e80590552 0x1c842f686e30ba2 0x6c396804f0bde) (w 0x1c4400185e90e5e 0x1c4400f801d1256 0x6c580872e8037 0x1c4402780030bd2)) (q (w 0x6e17d87a08007 0x98200ec9fd0839 0x283c3d0401f857a 0x13e32289a08043) (w 0x1e82028c0011261 0x149c1b040599152 0x17e293836280bb 0x1b8a030c5a50dc5)))) (q (q (q (w 0x14dc37140938a6a 0x2fe2ef86e28147 0x1b8a06bc5eb0dc5 0x14cc37140dd8bca) (w 0x3f60e286e281ef 0x1b8a089c9830dc5 0x247c371412594d2 0x5de68a86e2825f)) (q (w 0x1b8a0bccd7d0dc5 0x149c15d417d8956 0x6e629c86e28343 0x1b8a0dec8a70dc5) (w 0x149c0e341c585a2 0x76629383e4838f 0x26820f1cd210a49 0xf7c6de41ed800e))) (q (q (w 0x26842718c3908f6 0xcb4197843b085e 0xf4401341f58006 0x6ec35486d90cd6) (w 0x32042988503018a 0x133c3a482af0622 0x792013c3550b26 0x109c2e583f717e2)) (q (w 0x3224295859b0c5a 0x3161aa89eb09f6 0x7de2c98d0b1901 0x23c04f8d610e09) (w 0xf1c09c41f98006 0x438f861503f2 0x20a40e742619016 0xe54360858713ca))))) (q (q (q (q (w 0xc48d838d0726 0x8f611e85b4853b 0x20a43d08593004e 0xe8c14e88e70b06) (w 0x1b9c4d088230fb2 0xa4c31b844b1236 0x154c130882d0c9a 0x358461c82f30c4a)) (q (w 0xcbc1e3832b0e12 0x30b440580010e3e 0x1f62013c0030c2a 0xefc4d0826188de) (w 0x202c19783c7004e 0x7e46ce80030f7a 0x185440580010e3e 0x7e631c80278f7a))) (q (q (w 0x29da14ec5e90fb1 0x181c0fc829d1946 0xf7c0ce41f98006 0x2ea157c4e3089e) (w 0xa143de40bb9946 0x9a404780bb0172 0x24c440580010e3e 0xcbc130404f809e)) (q (w 0x2ee00189a11212 0x35ac48980c5093d 0x112c29188230d82 0x1c140478139105a) (w 0x28ac3ec847b033a 0xe5419689790aa6 0xe341e3832b0726 0x31600180010e3e)))) (q (q (q (w 0xcec41180311159 0x31c037844b0112 0x38c074882d0436 0x56411688e317ca) (w 0x1c140478c950e12 0x25e423d83a91872 0x1c7c19783c71456 0xc06287bd0002)) (q (w 0x2e452387048113 0x7d4416822d0e12 0x22437380010e3e 0x20b2062c003000a) (w 0x11ec149870503de 0x1b9c06287bd1456 0x1c7c1e3832b0112 0x22600180050002))) (q (q (w 0x46c4ef809d0415 0x1a1c08389130d02 0x1bc62487d90ebe 0x3a4484821b0626) (w 0x1c240ac830f0642 0x11ec382808f192a 0x438f8027078e 0x3122062c003063a)) (q (w 0xc3c08e8909020e 0x23c64a870902b2 0x1c4c3ec40c78002 0x239418786e71212) (w 0x31c38283df02ce 0x1c7c013832f018a 0xc18e80890002 0x9c0fc89a0804f))))))) (q (q (q (q (q (q (w 0x23c46080ba8113 0x438f80270e0a 0x2ea062c00308f6 0x3160628027126e) (w 0x1c7c382814b0175 0x31e00180270002 0x1e844d1828b0429 0x154c28d82a70542)) (q (w 0xb542ff861b0fb2 0x13c05d829d0d1e 0x86c08f806f0186 0x3a4071882d0462) (w 0x5641168be50642 0x31c0478c950e12 0x406d83c7072a 0x9c4d080c50f7a))) (q (q (w 0x22400240278006 0x141c69e4027804e 0xabc38f80410026 0xe341958393072a) (w 0x9c4988627001e 0x2df2009c003063a 0x4d4277404f813e 0x124c310406f899a)) (q (w 0x2ee00187028113 0x94a062c0030725 0xc1c640c78006 0x476001832e820f) (w 0xcaa09cc0030729 0xc38b414b8006 0x6760018a7682b3 0x3f20f7c00304ad)))) (q (q (q (w 0xc5fe40fd8006 0x18e001806283eb 0x9520fcc0031871 0xc370420b8006) (w 0x5c60018170842b 0x2342116c0030e09 0xc49142318006 0x3ce00180f284a7)) (q (w 0x102a12ac00305f9 0x35c2ed40038006 0x2bc59740d787fa 0x33405d42578802) (w 0xadc0048a3684c3 0xb6c086821484d3 0x2edc0fb428b8652 0x24aa0fbc59306aa))) (q (q (w 0xa4e1648215019a 0x5c449681c101e1 0x240f040f18592 0xa9e01c8102853b) (w 0xe0a012c1cd0049 0x167a157c3b30762 0x5f415242b5844a 0x3f60bf80fc8577)) (q (w 0x107a0bfc17f0af5 0x68c60b42d18296 0x68c5e742d38ac2 0x9dc17a828e85ab) (w 0x106c1c5428f8552 0xb76013880a8553 0x3e00782df9262 0xc62174c62d09dd))))) (q (q (q (q (w 0x2adc2648bf9195e 0x1714136800b023e 0x56c14280e90512 0xde40278c99013e) (w 0xbce0f6880a8017 0xae217ec11d03f1 0x1dc26142b9984e 0x3a17fc4f309de)) (q (w 0xcae319864b0c92 0x3e31a864d001d 0x20b2197c6511059 0x195c416433b8c8a) (w 0xd26326882c868f 0x20b21a5c44f1059 0xf9c416434d895a 0xd861f4882c869f))) (q (q (w 0x20b21b1c4591059 0x5cc416436b8886 0x6060c0882c82e7 0x118a1b8c4e30cc9) (w 0x138c25e437389c6 0xde627184be86ef 0x117a0c1c4e30305 0x138c32d437f89c6)) (q (w 0xe3627186608717 0xa007c64f001d 0xb240bf40038566 0xe3e2b28c2482ff) (w 0x1062113c3c7044d 0x52c21143939626 0x202c0598050872b 0xd861b0837a8733)))) (q (q (q (w 0x202a1bdc0131015 0x24051439b800e 0xe860538286873f 0x19ca1d4c3c71319) (w 0xf1c36a43ab878e 0xece1e386848763 0x1a3a1dcc3c70d0d 0xf1c36d43bb878e)) (q (w 0xefe1e386d8877b 0x19a21e1c3c70ce1 0xf1c03e43c5878e 0xf461e38ad880fb) (w 0x2e621efc3c7152d 0xf1c5f143e5878e 0xfa61e38a7a87cf 0x31aa203c3c7179d))) (q (q (w 0xf1c652440b878e 0x10661e38c928827 0x2c12126c3c70499 0xf1c35b441b878e) (w 0x10be1e38b92883f 0x93a18cc3c70631 0xf1c456424f878e 0x10ee1e38bc48863)) (q (w 0x42a21ec3c71165 0xf1c54a410b878e 0x9d61e382748887 0x122225c3c71565) (w 0xf1c0704049878e 0xf061e383c081c3 0x1b221fc3c7087d 0xf1c0a8406d878e)))))) (q (q (q (q (q (w 0x95e1e3825682a3 0xb52077c3c701dd 0xf1c15442d5878e 0x2e1e3800a8553) (w 0xae2114c3c70451 0x91406c42b9878e 0xde5b0803681b3 0xd0c122c6c70761)) (q (w 0x17340438284878f 0x113e103850b04de 0x25fa1c0c34f0701 0xf1437244518ada) (w 0x15844cd44598942 0x117e64a80bc88b7 0x14c2230c1b30145 0x118e2c98b8d1a1a))) (q (q (w 0xaa2237c27b0339 0x17ec1d3828301de 0x187451d862112c6 0x49a077c1311936) (w 0x5c14441278262 0xefc02240198032 0x10240cb843c808b 0x10541f883f30156)) (q (w 0x2414f4415881a 0xd3c1c1447384ee 0x11e62b08c22869f 0x18a241c56d0c41) (w 0x31f2031c5ef148a 0x212a242c98f19fe 0x3dc2df4487807e 0x6960d28a6681ef)))) (q (q (q (w 0x2ac1a0833303bd 0xac400481c483bf 0x125e0d48a228667 0xa0c6018b950451) (w 0x13b224ecc170ab6 0x1ac278407580ea 0x2dc498406980d2 0xfc229810480d7)) (q (w 0x1296327891a8947 0x1e8203ac07509dd 0xcb404941f383e6 0x129e245871e8127) (w 0x2992255c36709d9 0xd2c1ca44ad86c6 0x8fc11983aa895f 0x65433684190963))) (q (q (w 0x269a25ac981061a 0x48e00084030246 0x122077c48b01dd 0x5cc05d4049824e) (w 0x113c1f341278302 0x123c30d855b093a 0x13040b641738c3a 0x34449584390366)) (q (w 0x174c15b81f70dce 0x208c15d805d0bb2 0xbec2c443e7807e 0x284c36087090a46) (w 0x18e400285ff1316 0x246c1f389a10676 0x242408381390296 0xadc078832904f6))))) (q (q (q (q (w 0x18746b984a681e3 0x268433785ff0dce 0x3c3218b21000a 0x208c15d82b701e2) (w 0x3c613d8909007e 0x174c07881dd0415 0x1e8463186c081e3 0x964132891b0f7a)) (q (w 0x9dc15d814b0a42 0x21240fb887c8417 0x7a2132c899113e 0x3c615b80f10416) (w 0x21c441e838710c5 0x24ac1c581b30696 0x82e4d985f11286 0x1b9c411866f1341))) (q (q (w 0x210c419884a870f 0xe1c15d43e7908e 0xadc07889431366 0xcbc10544398696) (w 0xaec21c837f1642 0x3c415b89b30be2 0x10e407a81e88873 0x1c221cc2b70646)) (q (w 0x155c1df8a350dd6 0x226c1ed83550086 0x246a021cc9b10fe 0xaec15b807183ee) (w 0x21e42b48c5e83ef 0x25e4515849903ee 0x26cc15d82650086 0xbec3044043856e)))) (q (q (q (w 0x118c24c8dcd12f2 0x212441f85f90c3a 0xcbc02188471096 0x100c1bf833b1642) (w 0x26cc15d85f10872 0x21d2021c0f1056e 0x1b4402142659066 0x99443f40438646)) (q (w 0x5b448d426590f2 0xaec0b6c9a10992 0xa4c31581b30dce 0xc07886d104c6) (w 0xe1a001c2b712b6 0xca202ec05d183a 0xbee02180f3056e 0x18ac031805d06fd))) (q (q (w 0xadc00182fb04c6 0xe2f880f10576 0x9944db81f71121 0x23c4aa82bb07ce) (w 0x6cc0ee80fb0416 0xadc10a8293019a 0xdac07980f10576 0xd2c1b18b210676)) (q (w 0x10c1948003065e 0x20d2001c0f3056e 0xadc00182a10bc6 0x8540f4400381e2) (w 0xc06680f50087 0x19bc1974003856e 0xadc14981e080bb 0x5fc13080fe81e7)))))))) (q (q (q (q (q (q (q (w 0x1b9a07ac171056e 0x28c4081803900c6 0x7040b880f1056e 0x1c207dc00301e6) (w 0x3ec15d866f1642 0x40c01f8823056e 0x3cc0e08171056e 0x3ac02140718006)) (q (w 0xadc0388043819a 0xc07981c101ea 0x3361aa8b3280e3 0x33406189431341) (w 0x3cc0d980f1056e 0x40a066c0710576 0x10c15b8943090e 0x5c407882b7019a))) (q (q (w 0xc07981c101ea 0x1014373404380e2 0xa9c0314071856e 0x1c2031c2b701a2) (w 0x5c4031805f0086 0x3c400180f30382 0x6843ba40038576 0x18e001880a8087)) (q (w 0x10cc00284b503c5 0x52c36083250262 0x26bc38f87bd1212 0x18c37388e91ae6) (w 0x1b9c6b9871e80e3 0x3c65ed84ee819b 0x23c40783e90072 0x66405684dd0cea)))) (q (q (q (w 0x1044d08c890802 0x323c14c84c101b6 0x208c066833912ea 0x14bc1a989c7088e) (w 0x141c29689b30bb2 0x24ac0d980631ae6 0x3440bc84fb056e 0x23a43de80710dce)) (q (w 0xdac22440398dce 0x1b9c15b89b30072 0x18e2c680a28073 0x1c601f83630701) (w 0x217a051c3b50c49 0x6041b0810306a6 0x209a056c0bb153a 0x6407640cd98fa))) (q (q (w 0x300c5e8826d04de 0x88c0dd40198506 0x22068c52b0a5e 0x932076c1b3105e) (w 0x8ac24240f380ee 0x115413d832703ea 0x2b4462810481eb 0xfbc1b1805b0076)) (q (w 0x16d407985b28077 0x17ec2fe83b0815b 0x3ee122834481e7 0x10207fc5ff02e5) (w 0xb0c25140418002 0x340744103816e 0x74a0bcc343002e 0x151c5a4417f82d2))))) (q (q (q (q (w 0x1de03b84428303 0x2d6a0a7c14f1659 0xd741d841a18ac2 0xa0c515844f0a16) (w 0x17e44bc855b0ad6 0x7760ad89ce83a7 0x32c20f0c3fd06e5 0xcbc40541e9814e)) (q (w 0x7de25b822c83eb 0xe8c06b420b8172 0xb3c48d855312b2 0x2304484860d001e) (w 0x4744d081f906e6 0x18e40fa84b706ca 0x192c05a808f1016 0x47421040d79016))) (q (q (w 0x35e06b81f683eb 0x78621081e10845 0x35e06b820b0f79 0xac407a827b0515) (w 0x35e06b871e81eb 0xefa0fbc24312f5 0x167c0a486f7098e 0x29bc295822314d6)) (q (w 0x80419041f989f6 0x80627d85110a2a 0x10f2105c2250de9 0x8ae20683f307e2) (w 0x1d1439b83e10e61 0x55c10583b88487 0xe4121426182d2 0x1d4c4a987888487)))) (q (q (q (w 0x98e3ca878b0e66 0x1c7c3f689530fc1 0x98c12187390eb2 0x98e23e840c8487) (w 0x98c12183551441 0x9841df866b07f2 0x15bc100816102ce 0x6ac0cb856d0aba)) (q (w 0x1454288819f0352 0x31bc21d420189f6 0x1bdc374859f0942 0x10aa130c3bf0786) (w 0x7941fb81810116 0x9842ae897f032e 0xcf419a83390902 0x14ac1118a210402))) (q (q (w 0xa2e4f584fb06aa 0x93c2cf84a105d1 0xf0c1de86f70dd2 0x2cec1454293877e) (w 0xcd419c84810526 0x14ac1118a210402 0xa2e4f584fb06aa 0xae40cb86ab01a1)) (q (w 0xa2c0e4856d12fe 0x72627d83551442 0x24ec1fa81a70089 0x1160fd85070ada) (w 0x3441b3813d09e1 0x1e2145c157034f 0x8fc0b483d917f2 0xa2c26b83b900d2)))))) (q (q (q (q (q (w 0x13ba034c6a90dd6 0xeec37884d7063e 0x13ba03ccc6f0b32 0x1e40ab828b827a) (w 0x1ae42508c6f0022 0x25fc0cb80690d02 0x9842a485990392 0x80419c8335008a)) (q (w 0x9842ae848109f6 0x80419a80450672 0x5a41dc40118902 0x1194278406982ae) (w 0x98663783d900f3 0xa4e37c83df0b3d 0xd9c2e6818b14dd 0x13bc278846908ce))) (q (q (w 0x69e27d84c7034e 0x1734537818b01a1 0x13bc278846706ce 0x69c0a4862d0c52) (w 0xe2427d82930d56 0x80424080d184c2 0x29bc23384aa834f 0x80c0c681890b9a)) (q (w 0x90a0c4c4fb03e2 0xc7c18781890352 0xf9435884c50c06 0x5a40b380690292) (w 0x441c481a702ae 0x1140e4833d0672 0x462408201066a 0xf94358830f03e1)))) (q (q (q (w 0x13c40ab80690292 0x6dc017836d03f2 0x8ec0ea894f0a52 0x1204008819f1676) (w 0x46100833d066a 0x13b2017c4c51715 0x6ea022c46d08d2 0x119c27641498316)) (q (w 0x93c69c418988d6 0x128427984ed02ae 0x1141df85fb0c02 0x2a3c12140458d72) (w 0x31844bf81fd17ea 0x6241df855d0a96 0x1ebc29681490b9a 0x14ac1b3804506d2))) (q (q (w 0xce419a81c90022 0x90a0a4c4fb0402 0x1ec0c6cbf51a7e 0xfec1df8087011a) (w 0x1e4279407b8312 0x55c0b483aa80f3 0x22c0c683bd00f2 0x17340c5866b04de)) (q (w 0x1ab435586af00f6 0xcd419c80450292 0xd9c29681c9067a 0x4429583690f5e) (w 0x6ea022c20109f6 0x15b44ca807b832e 0x157403d897e8117 0x128437483c300f7))))) (q (q (q (q (w 0x1a427980790116 0xda43d780450d52 0x44295852d06ce 0x80419a833909f6) (w 0x4427d820a8023 0x1161b3852a8023 0x135a045c9d30021 0xd9c0d384f10c5a)) (q (w 0x80453789eb0a5a 0x1bc4008816113be 0x22c11f82330776 0x1ec596408d89f6) (w 0x5844ef808d066a 0x8fc1d586ab0022 0x1ee100808b0466 0x13ec03c80d10089))) (q (q (w 0x21c0c083be808b 0x79408d86a9010a 0x2160cb81ff0376 0x15741df86f70569) (w 0x29bc295808512fe 0x4f409b84f106ce 0x13ec022807b0626 0x80419e83350902)) (q (w 0x8cc008816113be 0x30743c540118116 0xbb40ec40458072 0xca409f811080f7) (w 0x9ec4c780f508ea 0x21621b82590562 0x3d410880c50221 0xac413d860d131e)))) (q (q (q (w 0x21c0b68264810f 0x6cc31c8333065e 0x9ec306898f18fa 0x22e32780030562) (w 0x1d1a046c00b0e7d 0x1e7c046805d0016 0x212a02ec64f063a 0x1743a88ac303ba)) (q (w 0xddc04389070086 0xe5c2ba8aa108f6 0x22c0428b730722 0x11544c780f518fa) (w 0xccc306864f00f6 0xac431c800304f6 0xcfc20f4043865e 0xa3202ec4fb0672))) (q (q (w 0xb8c3d0407b9946 0x21e12f87a0810b 0x22e65780750771 0x9d2046c48f162d) (w 0x8dc1248b9f026a 0xdd428789cd0b5e 0x158c2aa83d70062 0x34626581468063)) (q (w 0x31608380c506f1 0x1f042f9814b13fd 0x31420183010172 0x94c36040b98f42) (w 0xe9c00b80fa818b 0x188451d87f30bf6 0x16ca07acc9b0c3a 0x206a07dc5b9043a))))))) (q (q (q (q (q (q (w 0x62083c33f1472 0xeaa088c0110352 0x344418684190472 0x10e17380428237) (w 0xd41dc8cd71419 0x2bc59341358cf6 0x19b456b8108826f 0x1a7c00b81170106)) (q (w 0x1d427783ab0d1a 0x22c55382631842 0x18bc2cb847100de 0xfc42628603070a) (w 0x1e246b9878a8107 0x84c3d041098072 0x4fe34a80b0822f 0x76a0a3cba10f41))) (q (q (w 0x13cc0348035046a 0x143c1a083bf0cfa 0x2f7c64d82290886 0x41c66c86211476) (w 0x1e820a4c48b05e2 0xbbc3d0416d85ea 0x62e12e87a08313 0x1e820c6c25b0f41)) (q (w 0x9643d041a7842e 0x6ee18387a0836f 0x1e820e4c5770f41 0x25143d0404d809a) (w 0x77646387a083b3 0x1e820f2ca630f41 0x12ec3d040c7818e 0x7e62d487a083e3)))) (q (q (q (w 0x1e820fecb5f0f41 0x16c43d0405780ae 0x80611887a083ff 0x1e82101c6d70f41) (w 0x73c3d0406580ca 0x7ee0fd8280839f 0x1e82105cd4b0f41 0xa3c3d0421184aa)) (q (w 0x85e2c287a08427 0x1e8210eca5b0f41 0x17c41cd422984a2 0x7b2118c9a1068e) (w 0x8c20f6c80b0be2 0x4745bd4235989e 0x90e31987ec846f 0x1ae013806b0459))) (q (q (w 0x1aa116c0271261 0x8d412186150172 0x9dc184822c80d7 0x17c400389a100d6) (w 0x328c02c406b9016 0x1d72035c06b00b3 0xc0c0a2881f0096 0x42c27f822a8097)) (q (w 0x14644dd85150ac6 0xd0402e40b99552 0x90e48087d880bb 0x19a104c2091261) (w 0x8d438f832d175a 0x1774121808f00d6 0x202c3ec85f1000e 0x19e195800500b2))))) (q (q (q (q (w 0x1f5c3ef80010e71 0x9402588108493 0x1ac2f88cd11262 0x2d345a58764804b) (w 0x12e03580010f12 0x1d143a7832503d5 0x924012880b0096 0x18fc319863b1236)) (q (w 0x96033806b046a 0x9414b80591015 0x9603585f100ce 0xb0412183990179) (w 0x12e0358025058e 0x9402582c708bd 0x1c22012c06b0486 0x1c7c04780b303ae))) (q (q (w 0x271c3ec404b816e 0x47402586e7088e 0x339c3ec404b865a 0x19e025830300b3) (w 0x1401083251211 0x12c5bc871f00ce 0x86411811d0296 0x12e1f98099081d)) (q (w 0x20f2033c1cb03cd 0x21ba035c73f0002 0x1f8204cc74f0002 0x195417940b38072) (w 0x3ca05ec63b0be2 0x1f620e5c40b1952 0x190c4d041d785f2 0x1314657831883d7)))) (q (q (q (w 0x31c13d80fc846b 0xaa452f868881fb 0x20c403783bf0116 0x1d418c408b8762) (w 0x22c262802f044a 0xab40e1408b80de 0xee01d80ba8387 0x8b20a4c0010291)) (q (w 0x304a121c291016e 0x144c28881ab032e 0x9dc15582428493 0x93e13581d28487) (w 0x6fa128cd531211 0x2ce459d8af707da 0x57e2b2819f02be 0x1c220dfc1f918b5))) (q (q (w 0x303401d41f9869a 0x34aa01dc363007e 0x2fec07442538bba 0x2fec4fd40e982ca) (w 0x6c384425582ca 0x9662b38ca68037 0x11ec2498ceb0845 0x17e4198861904b7)) (q (w 0x158427d85110ac2 0x4e411786c084bb 0x30cc38480b5023a 0x2f448d40b59342) (w 0x97405f88ec8273 0x2f41c682cb1342 0x2f448d80b50c2a 0x242c0f683470e3e)))))) (q (q (q (q (q (w 0x1c405864b000a 0x1c2205ac9a10be2 0x17e45a340bf9296 0x2d44d08231000a) (w 0x17c40038a59018a 0x1e05e891b1342 0x1a05ac4fb093d 0x313c00340c58c7e)) (q (w 0x4b609689a0800f 0x1b020f6c00f1235 0x8be0a581a303c6 0x1c2024c0490e9d) (w 0x1c61168913065a 0x144a118c0031225 0xf4212ec4fd0aba 0x97e19c833f0682))) (q (q (w 0x98640b804110cd 0x2032132c0410e3d 0x98402087bb03d2 0x26604c881e8083) (w 0x20a0f4c1ff0e11 0x35c384408388fa 0x268204fc09f014e 0x7cc16c40d78c82)) (q (w 0x6260c4870883ff 0xf5c18f841700d1 0x3d424580ef139e 0xefc3de82830a1e) (w 0x28ec4b185fb074e 0x122c30e8be71992 0x37c48d40ef8e3e 0x37e38f83c91342)))) (q (q (q (w 0x1b04105881d03c5 0x6640c889130072 0x260450b8709032a 0x3d600089310246) (w 0x4c407a866d0235 0x24543f241918866 0x64408d84b5040e 0x4c421980df000a)) (q (w 0x268206fc71f1302 0x105c1d4411b8796 0x904688813d09d2 0x6ec0ae419193d2) (w 0x91c152891282bb 0x9ec3c381d1038e 0x71e2d685e91056 0x16ca0f1c24703a1))) (q (q (w 0xf042aa826f0302 0x74411c824b0986 0x1df401c83ef0996 0x13940ae81c703c6) (w 0x11ec23e848909ce 0x24c40dd81230982 0x1c2408d80010bd2 0x33720c0c71f142e)) (q (w 0x71e11c83ab0866 0x19ac1f8846d1049 0x24220e8c3b9165a 0x71c2db858d0f0e) (w 0x5fc26084f302ae 0xe240e841c786ae 0x153c0e741d18782 0x46c2f4812304f6))))) (q (q (q (q (w 0x169c48481bb0e3e 0x8941108631105e 0x1304133813d03a2 0x71c1e9835702fe) (w 0x17a450b87090302 0x37c091811b0fb2 0x73e38f87bd01de 0xd0441885e70641)) (q (w 0x13a40e785cb081a 0x60438f811b038e 0x1ef407780df0fb2 0x9ec0f28d348303) (w 0x6040ae84b91212 0x17a409180ef01be 0x1c240dd811b0fb2 0x64438f87bd142e))) (q (q (w 0x46c31380ef01be 0x140f6871f0f7a 0x3bc00240df81de 0x1a410f8b0c8303) (w 0x1a0c258832102d2 0xa0c13688310cd6 0x1df41d1819c82d3 0x1a5c06489710072)) (q (w 0x5a40ca819b0cd6 0x24c40918a17096a 0x43c000811b0bd2 0x18d448d40c98262) (w 0x46c064815713d2 0xfbc06840c98e3e 0x283409b8034821f 0x43c01c8913048e)))) (q (q (q (w 0x24c40ae807d0cf6 0x48c23e80530002 0x11ec31a891b173e 0x46c50b870909de) (w 0x14e0ab871f0192 0xe2060c0c102b9 0x11ec02980c1021e 0x285c384815709de)) (q (w 0x1c7c00089310246 0xeb448440538192 0x449880c1856e 0x1fba087c71f0236) (w 0x408788c101ea 0xe44b880c30e3e 0x14c38f80011262 0x324117891281eb))) (q (q (w 0x1ef406f818101ea 0x2a9c0da867681eb 0x4d433c807d0766 0x28345fc8137006a) (w 0x43e000824703aa 0xa1c4dd86cf0761 0x42c0784131954e 0x4c404780af0136)) (q (w 0x30c1d687f5007e 0x244c15b803912e2 0x2b345548227021e 0x48c31a815d1236) (w 0x4498898100a6 0x285c38480c90236 0x30c06040f18e3e 0xeca060c03912e2))))))))) (q (q (q (q (q (q (q (q (w 0x19ec33c866b036a 0x91c0ea81db006a 0x242201ac00107ae 0xd448d8c970402) (w 0x27bc05780c11226 0x11ec03a84ed06ae 0x14c07a898101e2 0x1c2400089310192)) (q (w 0x46c09180df142e 0x1f6438f87bd0302 0x2a404b843c806b 0x1d60c389a080a7) (w 0x246a060c4b3042d 0xaac23940c38692 0x3600680368193 0x41a01bc3f104c5))) (q (q (w 0x9c00540df892a 0x3c62f489a08017 0x268206ec0dd1341 0x1844d040f58c6a) (w 0x41e19d89a080c3 0xe32085c6270b55 0x189c1c5410f8c4e 0x48609087088237)) (q (w 0x1c22086c10d0e11 0xb94384412385ee 0x4d60ba87088263 0x1c220abc17b0e11) (w 0x134384412b8256 0x5760b78708809b 0x1c220b4c1bb0e11 0x4541bc4145828a)))) (q (q (q (w 0x45608a818282df 0x2f44e2810f0bb9 0x9b421e4007800e 0x2be1448283015e) (w 0x43e67581f90845 0x17a051c0a306a1 0xcd41d74175888e 0x11e2b78491008e)) (q (w 0x24e03080dd0125 0xd2c05b811d05a1 0x5ee1db8cca823b 0x12009c0130009) (w 0x11045bd418386f6 0x6461ce83c6830f 0x31ea0bdc17b021d 0x33613d81c1019a))) (q (q (w 0x1d3a023c3cf008d 0x13405d4195804e 0x62408682da8337 0x6d669b81fe833b) (w 0xd2a0cecd370339 0x55c05d41bb93a6 0xb6c08680ba8383 0x73e0ab8328838f)) (q (w 0x28a0e8c2790369 0x5ea0edc98908a6 0x5ee0fc834b19d6 0x45a0f1c1b70da5) (w 0x2ec0f982d70242 0xd3a08bc15702ba 0xc82090c03f0296 0x66c665406d80da))))) (q (q (q (q (w 0x2ea0cdc19d036a 0x1ef20e8c1d1033a 0x79648d86c105a6 0x1662a2814500b1) (w 0x7920e8c14503a1 0x68c3de405980b2 0x16606b805883cb 0x95c1e286a5035d)) (q (w 0x5659b801509fe 0x1fe44e183a508f2 0x1b0419c80d51236 0x146400a851081ab) (w 0x35200ac3391962 0x1b043c180df01ae 0x17ec07040d580b2 0x6b4310861b092a))) (q (q (w 0x1de4070c3d50332 0xa54156877a835f 0x1fe40d78545028a 0x16406a80711236) (w 0x246a02cc80b0d82 0x43c19880d70342 0x1b0402c871f0696 0x67c11d806c80b3)) (q (w 0x36c40580591226 0xce41f140598d82 0x1c603a800480db 0x1c206ac5630455) (w 0x374230405980b2 0x16602c82de80e3 0x12087c49902c5 0x43c00240c38186)))) (q (q (q (w 0x16403a80d71236 0x53a0d7c6c10e3e 0x6844dc8d0315a2 0x2c646138be50ec6) (w 0x53e40580590d82 0x7b624d856b0c41 0x2f241908221085d 0x1d412387d10286)) (q (w 0x202c0a780590186 0x8b40d7811d0d82 0x14c08c40599016 0x6b45f28c27087a) (w 0x14e0f684070332 0xa5202cc0591225 0x74208cc545120a 0x17f421e414384f2))) (q (q (w 0xbc430c8341032e 0x15b46598b571336 0x3c4522414f81be 0x1ef42b080e0835f) (w 0x74616181e881c3 0x6240ce81b50175 0xe415b803a833b 0x43c0e8403b824e)) (q (w 0x246c498800501c2 0x202c38f800101ae 0x20d2000c6c100b2 0x1b43ed40d78272) (w 0x43c05f8545095a 0x2c641c787bd0586 0x1b041c78b1881c3 0x6bc01d8822821f)))))) (q (q (q (q (q (w 0x43c3de82b704ee 0x16436080e100da 0x824000871f000a 0xb0c03d40019016) (w 0x1d4000403b8606 0x1661a581208003 0x108a03dc11d0001 0xcc42e2847b13c2)) (q (w 0x3860d0898b02c6 0x41a586c11632 0x24c403d87bd000a 0x1ee12187368003) (w 0x2087c061073d 0x1ef2000c80b004e 0x1d4000411d871e 0x1d62ff898a8003))) (q (q (w 0x28624c80a10859 0x2090cc610f79 0x1a41454001820e 0x19f414d8223165a) (w 0x5fc2da80f3077e 0x37c17884f907ea 0x91c2458b5d0ac2 0x244c48d87ed00d3)) (q (w 0x52205ec71f017a 0x1c7c00080050b5a 0x2f41b8877b0d82 0x2f640586c10002) (w 0x52206fc48b0905 0x150c17f406980d2 0x2bdc1388cf3041e 0x19ac43e81b30326)))) (q (q (q (w 0x2f7c1dc88e9053e 0x201c186830b0642 0x5840ef804b0386 0x9dc07881e9091a) (w 0x2cc40ea4107855a 0xab4083823b033e 0xd413b80690132 0x3c438f80010d82)) (q (w 0x1a648980bd1016 0x4fa04cc1350339 0x258c00b83bd0926 0xa246018be704de) (w 0x305c2ad856b1186 0x1b0420187bd0346 0x7a205ec0690002 0x114c1db8ccb01f2))) (q (q (w 0x2dc4fe801d0842 0x40452980f9828a 0x124c52641078d82 0x1b0408081fd020e) (w 0x1ce405e80690002 0x40445e80688203 0x244c0028931017a 0x13f4122817880d3)) (q (w 0x266c28c8513091e 0x64430f40bd87ea 0x4061fa84f305e2 0x66a034c2dd00d1) (w 0x100c01a40998132 0x82083c80b0002 0x49e1238553145e 0x25d4014819301a9))))) (q (q (q (q (w 0x26d45ac8b8313e2 0x189423d80210672 0x246c4058303024e 0x1a44d3810701ea) (w 0x202c11686c10002 0x25fc03881d48053 0x91c2da858d03ca 0x189407a85531236)) (q (w 0x269c36081691a36 0x35621a800080e3 0x354083c0f51235 0xa438f880b00e2) (w 0x3e4573407180d2 0xc0c0128d1b0fba 0x11ec4e78020804b 0x188c0dd801c8043))) (q (q (w 0x7618180b7048e 0xc0c00e80210c49 0x24c40008161134e 0xa438f8071004a) (w 0x1fa200ec0691016 0x743a680b719ce 0x1c7c03880f50606 0x145a00ec0690052)) (q (w 0x15940cf897f02be 0x1b0400e880b020e 0x7648982dd00d2 0x1c7a010c61702e5) (w 0x2ebc05940259992 0x8e42d98033087e 0x19f451783d71a22 0x17ec0798441078e)))) (q (q (q (w 0x384247847f035a 0x58c0d083d50c36 0x73413f844d01de 0x7443de40298ac2) (w 0xcc24981628067 0x4ec39c40298052 0xa449840698fba 0x202c000801d0d82)) (q (w 0x13cc5f380768053 0x1c6245816113a6 0x1cec0d3804d0285 0x336403881d1028a) (w 0x15ac48d818d064a 0x60401285530ab6 0x86c18d40718e3e 0x10a427384cb0642))) (q (q (w 0x1afc05880810166 0x22bc1d883bd0d26 0x305c0d6848f07ea 0x186c2e282850b86) (w 0xcc412d8441184e 0x18843de89930a22 0x24c404481d10806 0x1341d1819c80ef)) (q (w 0xa72026c189034e 0x1f5415b803906aa 0x73433e8d89009a 0x322428781cb031a) (w 0x18744b185c10506 0x842a9891b126e 0x10c2040c0770f7a 0x232c637821b027a))))))) (q (q (q (q (q (q (w 0x2c6249816113a6 0x73405881d10101 0x2ce026873a8103 0x356058855301fe) (w 0x354070c0690e6d 0x73403b80b10102 0x144203bc91b031a 0x11fc2e085fb078e)) (q (w 0x188430d81ad091e 0x2240194081982e 0x1a2019c4030102 0x20401987370112) (w 0xadc10e40338806 0x24dc02687d50fea 0x1360198553031a 0x72c034c44f0031))) (q (q (w 0x7443de804d0c2e 0x1f6a026c0330806 0x1ef405b806519da 0x246c03b804d00a6) (w 0x113c2ff80b2809b 0x3842a980190396 0x1ec39c40658806 0xcc026806500a6)) (q (w 0x1c448d818d00ee 0x1360ac80988067 0x436080290065 0x9c002880b003a) (w 0x3c408740299016 0x1b2c22580fa8067 0xdbc016835b119a 0xce41eb803713e2)))) (q (q (q (w 0x2d5c2448014805b 0x13200ac339006e 0x76c1ff403799d6 0x744675803704fa) (w 0x346c31281c90182 0x108201bc169134e 0x1364c4871d066e 0x37401b82690145)) (q (w 0x134198851109f6 0x33ac31285530392 0x74401a8d1b0182 0x1b040b489a70002) (w 0x202c014801d045a 0x1f64078846e806b 0x243a01bc909134e 0x260405480970332))) (q (q (w 0x8e401b88c1061a 0x1ef40b083210496 0x1ce201bc22d0076 0xdc01a403b804e) (w 0xa400e80010d82 0xa601481071016 0xfc22e81350209 0x2124047827b0a0a)) (q (w 0xb3466482890fda 0x17740d48565106a 0x1fb201ac835092e 0x242463184570372) (w 0x9c0248835006a 0x1ef438f86c11016 0xd600e80010052 0x1cfa01bcc6302ed))))) (q (q (q (q (w 0xdc39c848104a6 0x1ef40138835006a 0xa400e80010d82 0x177410640279016) (w 0x1f6a01ac7dd11e6 0x1fb201bcb5d0276 0xd438f80370276 0x43608545000e)) (q (w 0x9c00e8835058a 0x61a003c80b045a 0x1c06b40278a8a 0x142b28024800f) (w 0xd65178822804b 0x1074651812b13b9 0xd401bc10308a6 0x942a282c311e6))) (q (q (w 0x202c1c782410f7a 0xa43608565003a 0x2a3c49840258002 0x4012880b0482) (w 0x71440340258052 0x1fb415b80091302 0x100c0d48c190222 0x4b201ac1810f7a)) (q (w 0x208c013801106be 0xb0c06f871f11e6 0x246c40580350a8a 0x1b040008029004a) (w 0x1c7c4798037003a 0xd4161854501be 0x1b0400080291016 0xca013c005003a)))) (q (q (q (w 0xce2b6803b0242 0xde38f806d00d5 0xf8c23d833103c1 0x1f7401b85f10906) (w 0x170c0684037806e 0x34c3f0861b0752 0x22bc1908233047e 0x184089893102ce)) (q (w 0x123c1e383e28077 0x18840d585fd0bf6 0x1262b684510c36 0xd9410484030076) (w 0x6542b68033006e 0x9448d880b004e 0x7400086c1000e 0x9607a80078052))) (q (q (w 0x246a013c4530729 0xa43608025023a 0xb7c003801d060a 0xd40198194800f) (w 0x1b044f3891b020e 0x1c014801d0002 0xe0c0ba837c804b 0xcc427983cd0067)) (q (w 0xcc4019403596ae 0x12342798415079a 0x32466487ec8067 0x584246803501ba) (w 0x3da01ac03f020e 0xfac01e81fb00ce 0x4540b781e700b6 0x50406c82af03de)))))) (q (q (q (q (q (w 0x2dc081875b08a6 0x1fb201bc03f0586 0x157401980dd0192 0x1c7c01a856f0ada) (w 0x246c0b0803f006e 0xa40038025020e 0xce3608001003a 0x1441b280490329)) (q (w 0x22406987ec806b 0x15b40ca4035806a 0x740838033006a 0x1b0401280070052) (w 0x1c01489e70002 0x4441140338002 0x3d404487ec8023 0x32201ac001000e))) (q (q (w 0x15b43f6403781ba 0x3d40088037006a 0x1b040128029003a 0x279c48d80330002) (w 0x202c00380290002 0x462b68088800f 0x24200ec05d1511 0x7dc00e8249001a)) (q (w 0x25fc0cb8511114a 0x3627d856502b6 0x1ef400ec1230231 0x7ac48d831d18c6) (w 0x2bac0034025839a 0xc00887ec8053 0x1b0400380250052 0x7ac00340258002)))) (q (q (q (w 0x9448940339236 0x25cc2b68004804b 0x1c360802515d6 0xd657487d8804b) (w 0x226201bc1eb1235 0xc7400e403b83d6 0x2584228803a803b 0x27c00c403d833e)) (q (w 0x6a449889910512 0x1b0401287bd063a 0x306401d403f800e 0x8540e7403b98c6) (w 0x263c13d810d038e 0x34dc07882b118f6 0xec3de40498262 0xee00386c1007e))) (q (q (w 0x284201fc48b029d 0x1ccc66487450fba 0x1243fd404d8246 0x284466487d90fba) (w 0x140c789130246 0xa40f5891b0aca 0x436080070076 0x163c09e8b2c8077)) (q (w 0x1e40fb85b301f6 0x341eb8047173e 0x442b2874f02b6 0x40f5891b0076) (w 0x1b040148025000e 0x1c3608029007a 0x246a008c093001b 0x1b04003864f071e))))) (q (q (q (q (w 0xee008891a804b 0x943608c190009 0xf60ae81c0804b 0x11e4cd84eb0179) (w 0xefc0aa80fb0771 0x97405e8047011a 0x15b40fb83f51332 0x9641e34047807e)) (q (w 0x11c0d581a1184e 0xfe01f856d07ea 0x8f2012c0250f79 0x92023c56d02be) (w 0x16ca00ec007003a 0xfc1eb80fb087e 0x159400e8005009a 0xa400081eb1236))) (q (q (w 0x1c00680250d82 0x246c1ac8004803b 0x7401480010022 0x7601480048023) (w 0x1b04006803b008e 0xb24489400d8022 0x6c08b4011800e 0x460088930804b)) (q (w 0x244c039801b03e1 0x6c01283288053 0x9403a873a804b 0x246c0148733036e) (w 0x1c360801103d6 0xda008c01d001a 0x1b04014c49302c6 0x4400e80070002)))) (q (q (q (w 0x1c15987d88023 0x2694517403b9262 0x17241438017078e 0x2aa41fa8513091e) (w 0x11342b0845b197e 0x6c0d18073006e 0x124c60840179262 0xec3de81a3002e)) (q (w 0x1c00086c10022 0x672008c01d001a 0x62c043880504f6 0xee03a87d4802f) (w 0x1c3ec82b11225 0x1b04003803705a6 0x6dc3bd403f803a 0x7ac48d803b004a))) (q (q (w 0x203c01182288077 0x5340ae81570176 0x1d400d877d03c6 0x6740ab81be8047) (w 0x8c69b827b131e 0x36c48d803b01e2 0x1f62011c1eb0036 0x7ac4028025002e)) (q (w 0x8c0d1898107aa 0x740068007007e 0x7460d80110d82 0x463de80110002) (w 0x84a00bc2bf03d1 0x5c49840238fba 0xa40068011000e 0x1c360801d0002)))))))) (q (q (q (q (q (q (w 0x9615e8912802f 0x158417088af1211 0x1b0401281eb1236 0x960038011003a) (w 0x23c3ee84450e3d 0x440b68033006a 0x1b0400e8007001a 0x273c080400d8002)) (q (w 0x27401b85610142 0x94006849302b6 0x4003801d002e 0x1e0c180018d82) (w 0x1c006c64f0009 0x24ec36040119236 0x460088001002f 0x24c200ec0cd0079))) (q (q (w 0x23cc208400b8016 0xe3c3604025816e 0xe82008c7bd0022 0x75c003402989b6) (w 0x12008c0050022 0x5c0084033865e 0x25e400040118002 0x2d0400040178ac2)) (q (w 0x246c006880a806b 0xd4006c00104ca 0xde590891a806b 0x33c411403b85be) (w 0xf615b80390002 0x5f415180eb046d 0xf441481bd0012 0x634360835f016a)))) (q (q (q (w 0xadc008834b1236 0x87401d8039084a 0xec008891b056e 0xf605f817a8073) (w 0x74c01e818902a5 0x400886c100a6 0x940ec403d8f7a 0x246c061803d0586)) (q (w 0xe401d834b0022 0x244c48d803b00b2 0x1b0400b8032804b 0x1a01cc0250067) (w 0x9401c86c1002e 0x17543098128802f 0xce0198036804b 0xde3de80b70425))) (q (q (w 0x202a003c033000d 0x291c17e40338066 0x10ea01cc0070002 0x2c740f68c2717ca) (w 0x24c401980010d82 0x1c00b80390696 0x5e1168032800f 0x12ba012c6110049)) (q (w 0x1c0fc801719d6 0x14f40858124800f 0x27440d8843d1026 0x2ac593401786ae) (w 0xee30681dc8073 0x172c4d4850f1321 0xca01ec6c10836 0x1e000800704ca))))) (q (q (q (q (w 0x1c3608b470069 0xce00085f90806 0x1201ac2f90f79 0x20d4325803f8066) (w 0x420182651016 0x2e419f80ae808f 0x436080831552 0x26c1434049800e)) (q (w 0x68c09b804904de 0x97c05c40498d82 0x8c2026caa90812 0x202c49887d90092) (w 0x146000840304ca 0x1f6400d8aa30f79 0x994405801100a2 0x1f2029c0010806))) (q (q (w 0x12c04183b901ca 0xc5401c848d15e6 0x43608007062e 0x4401f82111212) (w 0x99440587d900a6 0xe649880010806 0xfc00182030ef1 0xe43ec80510022)) (q (w 0x420182651016 0x1d3c03f8732807f 0x1443ec8039007e 0x201cc0330022) (w 0x11c2f880070236 0x1242d68035007f 0x100c132880b0fb2 0x7c48940478002)))) (q (q (q (w 0xfe2d6803e803f 0x4ba021c0431225 0x2b42da87fd1816 0x9941c98bbd0992) (w 0x1df404187d90806 0x402380150fea 0x5636080070022 0x2b2024c11f0071)) (q (w 0x1245de8015062a 0xa4611850d0086 0x29c01e805504aa 0xe420182650022) (w 0x404187d9008e 0x5601f80070d82 0x7e3de801f0409 0x1c36080830099))) (q (q (w 0x25405280010c0a 0xb4073404b8072 0x6143a1883307de 0x29404a804b1a12) (w 0x7c18b86050072 0x1c00887d9007e 0x11c3bc80010d82 0x9cc065402d802a)) (q (w 0x38c28484c90097 0x1a5c0b280e909e2 0x1f44dd8b2d1412 0x181404180391552) (w 0x1c02a8317062a 0x2cb2026c6c10002 0x994008824d154a 0xc5404180470806)))))) (q (q (q (q (q (w 0x43608007062e 0x132434c804a80a3 0x13c4071844b0a16 0x1441ee816501d2) (w 0xe40168055009a 0x7c18b86050106 0x11c3ec803f002a 0x436080070022)) (q (w 0x563ec803f05f2 0x16d42728c0b002d 0xe4c2d980ad01da 0x1fc4024803b177a) (w 0x1440cc81ad0a1a 0x95401480411846 0x20c2d68169007a 0x15c3dd80a700aa))) (q (q (w 0x54132881f0efe 0x100c01980470fb2 0x400380390022 0x4cc2de40178d82) (w 0x24740278a5f0682 0x29c00b848d1512 0x1dfc40f80570f76 0xe402387d9002a)) (q (w 0x100c13286c10022 0x3400380010066 0x1c7c006c4030066 0x33ac68d8026802b) (w 0x5c1db81f4802f 0x6c0398ceb1996 0xca200bcd1b0022 0xacc062811b010e)))) (q (q (q (w 0x6c003800100e6 0x7e3ec89310022 0x7c49880170029 0x7e23d8024802f) (w 0x11dc178856b0115 0x1c12785f90022 0x78a012c6c10002 0x76158801b003a)) (q (w 0x1f6400881470f79 0x4400e8908804f 0x1f64127891301b6 0x400b80270d82) (w 0x8403483b0803b 0x17e400686c10ab6 0x1c247847f0002 0x4401187bc8043))) (q (q (w 0x68c0108bd08047 0x8640d240298d82 0x15ac11a8b2d1616 0xbc4037802b004a) (w 0x26041ea80290c32 0x7401181a31852 0x1c36087d9063a 0x5400085f9002e)) (q (w 0x2f443604005800a 0x1f640218908802b 0xac40b5401d800a 0x6c31285d71226) (w 0x1468d87d90022 0x4403180ac8037 0x129418a831d0012 0x1f644148001062e))))) (q (q (q (q (w 0x1400e801b0aa6 0x5944e740099226 0x15545b58a6b08b2 0x2aac01780ad0ac6) (w 0xc5c004859313c6 0x129400e8605062a 0x4430a831d001a 0x1b0400b8007000a)) (q (w 0xc400c40098002 0xd448d81a3002a 0x1c002864f001a 0x5c00480010d82) (w 0x16006871f0fb2 0x4c40f400985be 0x1440540158002 0x244c3ad87bc802f))) (q (q (w 0x1f64006871f0012 0x2f7c18984128013 0x436080070622 0x1c47280008033) (w 0x5400c80088037 0x28aa004c017000a 0x5400480010042 0x400a8979000a)) (q (w 0x14000837b000a 0x26013880a800b 0x14003800b0001 0x2eac21340098012) (w 0x132445883ab05d6 0x2e6808001000e 0x1a00ac011006d 0x242400086051426)))) (q (w 0x5e002801101fa 0xc5418b81510015 0x35cc48d878b0992 0x242400b87950c9e) (w 0x1400880fd04a2 0x36c00380010d82 0x243ec80150006 0x17)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1867902),(1,106115154387097),(2,1867804),(3,1867872),(4,15302066240),(5,1026937825981677632),(6,1867861),(7,2072817),(8,1867821),(9,8523841601),(10,8412674670447339708468),(13,125350500294688),(15,9261238419633185710173),(34,7859204788742070648872),(47,14362927207),(66,106115557187628),(99,7121285486198257819692),(132,824242850220376104),(165,197),(184,106114550341785),(238,9224218816401341014060),(264,9334921798841734996012),(296,102261359812649),(362,563005482315620381),(596,968380035307593881),(823,55617339782617703767531593),(864,1867876),(911,1736788),(1004,182),(1029,1572928),(1156,1523770),(1165,1966192),(1365,572024230469492830),(1561,69827377766429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x109425482510211 0x21f200bc00d0d82 0x14360804505aa 0x6c00f81dc8033) (w 0x214063814d02e2 0x1e54424825108a6 0x4400c866f1866 0xacc0038001000a)) (q (w 0x5c02f86c10006 0x13245554019802a 0x3c3c586051236 0x6410882511212) (w 0xc00a800b002e 0x1c00086c10022 0x1c7c40587d90012 0x30cc0094003801a))) (w 0xc0038001000a 0x14b0a42 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h27 h28 h30 h31 h33 h44 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4059,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1089,(R u121 Z2102 121),(R u57 Z3116 57)⟩,⟨⟨(R u1 Z389 1),Z4147,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1296,Z2333,Z3373⟩,⟨Z596,Z1543,(R u57 Z2499 57),Z3854⟩,⟨Z802,(R Z1869 u116 116),Z2795,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u31 (R u7 Z1146 7) 31),(R Z2168 u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z453,(R Z1390 u95 95),Z2354,Z3446⟩,⟨Z680,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3924⟩,⟨Z878,(R u37 Z1908 37),Z2832,Z4004⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4107,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1197,Z2253,(R u128 Z3298 128)⟩,⟨(R (R Z491 u66 66) u73 73),Z1433,Z2382,Z3613⟩,⟨(R u71 Z736 71),Z1732,(R u37 Z2706 37),Z3949⟩,⟨Z948,(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),Z4023⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4131,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1224,Z2272,(R u128 Z3314 128)⟩,⟨Z557,Z1527,Z2432,Z3703⟩,⟨Z774,Z1814,Z2764,Z3968⟩,⟨(R (R Z1018 u82 82) u116 116),Z2034,(R u121 Z3028 121),(R Z4042 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4064,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1100 u30 30) u150 150),Z2126,(R u121 Z3136 121)⟩,⟨⟨(R u1 Z398 1),Z4152,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2340,Z3385⟩,⟨(R Z620 u5 5),Z1552,Z2547,Z3898⟩,⟨(R u1 Z823 1),(R u37 Z1885 37),Z2803,Z3990⟩⟩,⟨⟨⟨Z157,Z4086,Z157,Z157⟩,(R u71 Z1161 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u31 Z3226 31)⟩,⟨Z457,Z1421,Z2365,Z3500⟩,⟨Z691,(R Z1653 u95 95),Z2613,Z3932⟩,⟨Z882,(R u37 Z1913 37),Z2855,Z4009⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4112,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1201,Z2259,(R u128 Z3302 128)⟩,⟨(R (R Z514 u3 3) u27 27),Z1437,Z2388,Z3644⟩,⟨(R u71 Z749 71),Z1750,(R u37 Z2716 37),Z3953⟩,⟨(R Z966 u81 81),(R u101 (R u71 Z1999 71) 101),(R u57 Z2927 57),Z4028⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4135,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1235,(R u37 Z2284 37),Z3318⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1531,Z2444,Z3746⟩,⟨Z778,Z1822,Z2768,Z3973⟩,⟨(R (R Z1022 u82 82) u116 116),Z2055,(R u121 Z3038 121),(R Z4046 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4070,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1112,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨⟨Z441,Z4157,Z441,Z441⟩,(R (R Z1338 u82 82) u122 122),Z2344,Z3412⟩,⟨(R (R Z647 u69 69) u73 73),(R u31 Z1562 31),(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3906 u27 27)⟩,⟨Z866,(R u101 Z1892 101),Z2808,Z3994⟩⟩,⟨⟨⟨Z161,Z4094,Z161,Z161⟩,Z1182,Z2218,(R Z3263 u95 95)⟩,⟨Z462,Z1425,Z2371,Z3519⟩,⟨Z704,Z1712,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3939⟩,⟨Z887,(R u101 Z1933 101),Z2869,Z4013⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4116,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1209,Z2263,(R u128 Z3306 128)⟩,⟨Z529,Z1445,Z2401,Z3661⟩,⟨Z762,(R Z1761 u66 66),(R u101 Z2742 101),Z3959⟩,⟨Z982,Z2023,(R u121 Z2937 121),Z4032⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4139,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),(R Z2299 u173 173),Z3324⟩,⟨Z577,Z1535,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3757⟩,⟨Z790,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2773,Z3977⟩,⟨(R Z1049 u5 5),(R u57 Z2070 57),Z3052,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4074,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),Z2145,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z447,Z4163,Z447,Z447⟩,Z1381,Z2348,Z3425⟩,⟨Z665,(R u31 (R Z1574 u27 27) 31),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3916⟩,⟨Z873,(R u101 (R Z1904 u69 69) 101),Z2817,Z3999⟩⟩,⟨⟨⟨Z184,Z4102,Z184,Z184⟩,Z1191,Z2222,(R u128 Z3294 128)⟩,⟨Z485,Z1429,Z2375,Z3555⟩,⟨(R u31 (R u7 Z722 7) 31),Z1726,(R (R Z2644 u113 113) u116 116),(R Z3943 u27 27)⟩,⟨Z924,(R u101 Z1939 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4018⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4124,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1219,Z2267,(R u128 Z3310 128)⟩,⟨(R Z545 u73 73),(R Z1495 u95 95),Z2414,Z3668⟩,⟨Z770,(R (R Z1788 u3 3) u33 33),Z2757,(R Z3963 u27 27)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2029,(R u121 Z2944 121),(R Z4037 u27 27)⟩⟩,⟨⟨⟨(R Z360 u136 136),Z4143,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u121 Z1268 121),(R u101 Z2317 101),Z3351⟩,⟨Z591,Z1539,(R u128 Z2473 128),Z3821⟩,⟨Z797,(R Z1865 u116 116),Z2790,Z3981⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2083 57),(R u57 Z3106 57),Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4060,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R (R Z1097 u30 30) u150 150),Z2117,(R u57 Z3117 57)⟩,⟨⟨(R u1 Z392 1),Z4148,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2335,Z3375⟩,⟨Z597,Z1544,(R u57 Z2503 57),Z3866⟩,⟨Z808,(R Z1870 u116 116),Z2797,Z3987⟩⟩,⟨⟨⟨Z141,Z4080,Z141,Z141⟩,(R u7 Z1148 7),(R Z2169 u122 122),(R u128 Z3198 128)⟩,⟨Z454,Z1391,Z2359,Z3469⟩,⟨Z685,(R u128 Z1647 128),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3926⟩,⟨Z879,(R u37 Z1909 37),Z2833,Z4005⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4108,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1198,Z2256,(R u128 Z3299 128)⟩,⟨Z493,Z1434,Z2383,Z3632⟩,⟨(R u71 Z740 71),(R Z1734 u33 33),(R u37 Z2710 37),Z3950⟩,⟨Z952,(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),Z4025⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4132,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1225,Z2274,(R u128 Z3315 128)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1528,Z2435,Z3704⟩,⟨Z775,Z1817,Z2765,Z3969⟩,⟨(R (R Z1019 u82 82) u116 116),Z2048,(R u121 Z3029 121),(R Z4043 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4066,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1101 u30 30) u150 150),Z2135,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z401 1),Z4153,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1326,Z2341,Z3386⟩,⟨(R Z625 u5 5),(R u31 Z1555 31),Z2548,Z3900⟩,⟨(R u1 Z825 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2804,Z3991⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,(R u71 Z1167 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u31 Z3227 31)⟩,⟨Z458,Z1422,Z2367,Z3501⟩,⟨Z694,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3934⟩,⟨Z883,(R u37 Z1914 37),Z2856,Z4010⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4113,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1202,Z2260,(R u128 Z3303 128)⟩,⟨(R (R Z519 u3 3) u27 27),Z1439,Z2389,Z3645⟩,⟨(R Z754 u95 95),Z1752,(R Z2722 u181 181),Z3954⟩,⟨(R Z969 u81 81),(R u101 (R u71 Z2000 71) 101),(R u57 Z2928 57),Z4029⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4136,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u57 Z1242 57),(R u37 Z2287 37),Z3319⟩,⟨Z574,Z1532,Z2450,Z3752⟩,⟨Z780,Z1825,Z2770,Z3974⟩,⟨Z1023,Z2056,(R u121 Z3039 121),(R Z4047 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4071,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1123 u82 82),(R (R Z2142 u58 58) u170 170),(R u121 Z3150 121)⟩,⟨⟨Z443,Z4158,Z443,Z443⟩,(R (R Z1339 u82 82) u122 122),Z2345,Z3415⟩,⟨(R (R Z651 u69 69) u73 73),(R u31 Z1563 31),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3908⟩,⟨Z868,(R u101 Z1898 101),Z2811,Z3995⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4096,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1184,Z2219,(R u128 Z3291 128)⟩,⟨Z478,Z1426,Z2372,Z3524⟩,⟨(R u7 Z710 7),Z1723,Z2639,Z3940⟩,⟨Z917,(R u101 Z1936 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4015⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4118,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1210,Z2264,(R u128 Z3307 128)⟩,⟨Z538,Z1446,Z2404,Z3663⟩,⟨Z764,Z1765,Z2753,Z3960⟩,⟨(R (R Z991 u28 28) u148 148),Z2025,(R u121 Z2938 121),Z4033⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4140,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1254 57),(R u101 Z2304 101),Z3325⟩,⟨Z579,Z1536,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3811⟩,⟨Z791,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2776,Z3978⟩,⟨Z1051,(R u57 Z2074 57),(R u128 Z3097 128),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4075,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u31 (R u7 Z1137 7) 31),(R Z2164 u122 122),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z450,Z4164,Z450,Z450⟩,Z1387,Z2349,Z3427⟩,⟨(R (R Z673 u30 30) u142 142),(R u31 (R Z1579 u27 27) 31),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3919⟩,⟨Z875,Z1905,Z2824,(R Z4000 u27 27)⟩⟩,⟨⟨⟨Z185,Z4103,Z185,Z185⟩,Z1193,Z2250,(R u128 Z3295 128)⟩,⟨(R (R Z487 u66 66) u73 73),Z1430,Z2376,Z3608⟩,⟨(R u7 Z723 7),Z1727,(R Z2646 u113 113),Z3944⟩,⟨(R (R Z938 u3 3) u27 27),Z1957,(R u128 Z2887 128),Z4019⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4125,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1221,Z2268,(R u128 Z3311 128)⟩,⟨Z546,(R Z1496 u95 95),Z2415,Z3670⟩,⟨Z771,(R (R Z1791 u3 3) u33 33),Z2758,Z3964⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2030,(R (R u121 (R Z2945 u113 113) 121) u122 122),(R Z4038 u27 27)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4144,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1274 121),Z2329,Z3352⟩,⟨Z593,Z1540,(R u57 Z2490 57),Z3823⟩,⟨Z798,Z1866,Z2792,(R Z3982 u27 27)⟩,⟨Z1076,(R Z2086 u33 33),(R u57 Z3110 57),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4061,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R (R Z1098 u30 30) u150 150),Z2122,(R u57 Z3118 57)⟩,⟨⟨(R u1 Z395 1),Z4149,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2336,Z3382⟩,⟨Z598,Z1545,(R u57 Z2506 57),Z3868⟩,⟨(R u1 Z814 1),(R u37 Z1875 37),Z2799,Z3988⟩⟩,⟨⟨⟨Z155,Z4083,Z155,Z155⟩,(R u31 (R u7 Z1149 7) 31),Z2170,(R Z3209 u122 122)⟩,⟨Z455,(R Z1392 u95 95),Z2361,Z3488⟩,⟨Z687,(R u128 Z1650 128),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3928⟩,⟨Z880,(R u37 Z1910 37),Z2837,Z4006⟩⟩,⟨⟨⟨Z247,Z4109,Z247,Z247⟩,Z1199,Z2257,(R u128 Z3300 128)⟩,⟨Z497,Z1435,Z2385,Z3633⟩,⟨(R u71 Z742 71),(R Z1735 u33 33),(R u37 Z2712 37),Z3951⟩,⟨Z961,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),Z4026⟩⟩,⟨⟨⟨Z334,Z4133,Z334,Z334⟩,Z1226,(R u37 Z2278 37),(R u128 Z3316 128)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1529,Z2437,Z3742⟩,⟨Z776,Z1818,Z2766,Z3971⟩,⟨(R (R Z1020 u82 82) u116 116),Z2049,(R u121 Z3036 121),(R Z4044 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4067,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1102 u30 30) u150 150),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z402 1),Z4154,(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1336 u82 82) u122 122),Z2342,Z3388⟩,⟨Z628,(R u31 Z1556 31),Z2551,Z3902⟩,⟨(R u1 Z828 1),(R u101 Z1890 101),Z2806,Z3992⟩⟩,⟨⟨⟨Z159,Z4090,Z159,Z159⟩,(R u71 Z1171 71),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u31 Z3231 31)⟩,⟨Z459,Z1423,Z2368,Z3505⟩,⟨Z699,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3936⟩,⟨Z884,(R u37 Z1915 37),Z2859,Z4011⟩⟩,⟨⟨⟨Z287,Z4114,Z287,Z287⟩,Z1203,Z2261,(R u128 Z3304 128)⟩,⟨Z525,Z1440,Z2392,Z3647⟩,⟨Z758,Z1755,(R u101 Z2729 101),Z3956⟩,⟨Z970,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4030⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4137,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1244 57),(R u37 Z2290 37),Z3321⟩,⟨Z575,Z1533,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3754⟩,⟨Z785,Z1831,Z2771,Z3975⟩,⟨Z1030,Z2064,(R u121 Z3040 121),(R Z4048 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1124 u82 82),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3158⟩,⟨⟨Z444,Z4160,Z444,Z444⟩,(R (R Z1340 u82 82) u122 122),Z2346,Z3420⟩,⟨Z652,(R u31 Z1568 31),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3910⟩,⟨Z869,(R u101 Z1899 101),Z2813,Z3997⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4098,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1187,Z2220,(R u128 Z3292 128)⟩,⟨Z479,Z1427,Z2373,Z3545⟩,⟨(R u31 (R u7 Z713 7) 31),Z1724,(R (R Z2641 u113 113) u116 116),Z3941⟩,⟨Z918,(R u101 Z1937 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4016⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4120,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1213,Z2265,(R u128 Z3308 128)⟩,⟨(R Z540 u73 73),Z1447,Z2406,Z3665⟩,⟨Z765,Z1773,Z2754,Z3961⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2026,(R u121 Z2940 121),(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4141,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1256 u27 27),(R u101 Z2310 101),Z3327⟩,⟨Z581,Z1537,(R u128 Z2464 128),Z3816⟩,⟨Z795,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2784,Z3979⟩,⟨Z1058,(R u57 Z2076 57),(R (R Z3102 u116 116) u122 122),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4076,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),(R Z2166 u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z451,Z4165,Z451,Z451⟩,(R Z1388 u95 95),Z2351,Z3430⟩,⟨(R (R Z675 u30 30) u142 142),Z1606,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3920⟩,⟨Z876,(R u37 Z1906 37),Z2829,Z4001⟩⟩,⟨⟨⟨Z186,Z4105,Z186,Z186⟩,Z1195,Z2251,(R u128 Z3296 128)⟩,⟨(R (R Z488 u66 66) u73 73),Z1431,Z2377,Z3610⟩,⟨(R u31 (R u7 Z725 7) 31),Z1728,Z2700,Z3947⟩,⟨(R (R Z942 u3 3) u27 27),Z1958,(R u128 Z2900 128),Z4021⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4128,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1222,Z2269,(R u128 Z3312 128)⟩,⟨Z547,(R Z1497 u95 95),Z2427,Z3689⟩,⟨Z772,Z1799,Z2760,Z3965⟩,⟨Z1002,Z2031,(R u121 Z3026 121),(R Z4039 u27 27)⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4145,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1282 u73 73) u81 81),Z2330,Z3353⟩,⟨Z594,Z1541,(R u57 Z2493 57),Z3824⟩,⟨Z800,(R Z1867 u116 116),Z2793,Z3983⟩,⟨Z1077,(R u121 Z2093 121),(R u57 Z3111 57),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4063,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1099 u150 150),Z2124,(R u121 Z3132 121)⟩,⟨⟨(R u1 Z396 1),Z4151,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2339,Z3384⟩,⟨Z599,Z1546,Z2541,Z3896⟩,⟨(R u1 Z819 1),(R u37 Z1876 37),Z2802,Z3989⟩⟩,⟨⟨⟨Z156,Z4084,Z156,Z156⟩,(R u71 Z1158 71),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3211⟩,⟨Z456,(R Z1393 u95 95),Z2362,Z3495⟩,⟨Z690,(R u128 Z1652 128),Z2594,Z3930⟩,⟨Z881,(R u37 Z1911 37),Z2843,Z4008⟩⟩,⟨⟨⟨Z267,Z4110,Z267,Z267⟩,Z1200,Z2258,(R u128 Z3301 128)⟩,⟨Z500,Z1436,Z2386,Z3635⟩,⟨(R u71 Z746 71),Z1749,(R u37 Z2714 37),Z3952⟩,⟨(R Z964 u81 81),(R u101 (R u71 Z1997 71) 101),(R u57 Z2926 57),Z4027⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4134,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1227,(R u37 Z2281 37),Z3317⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1530,Z2439,Z3743⟩,⟨Z777,Z1819,Z2767,Z3972⟩,⟨(R Z1021 u116 116),Z2054,(R u121 Z3037 121),(R Z4045 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4068,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1105,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨⟨Z440,Z4156,Z440,Z440⟩,(R Z1337 u122 122),Z2343,Z3390⟩,⟨Z635,(R u31 Z1557 31),Z2560,Z3904⟩,⟨(R Z833 u145 145),(R u101 Z1891 101),Z2807,Z3993⟩⟩,⟨⟨⟨Z160,Z4092,Z160,Z160⟩,(R u71 Z1174 71),Z2217,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z460,Z1424,Z2370,Z3506⟩,⟨Z701,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3938⟩,⟨Z885,(R Z1931 u166 166),Z2863,Z4012⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,Z1205,Z2262,(R u128 Z3305 128)⟩,⟨Z526,Z1441,Z2394,Z3651⟩,⟨Z761,(R Z1760 u66 66),(R u101 Z2736 101),Z3958⟩,⟨Z976,Z2022,(R u121 Z2935 121),Z4031⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4138,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1245 57),(R u37 Z2294 37),Z3322⟩,⟨Z576,Z1534,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3756⟩,⟨Z787,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2772,Z3976⟩,⟨(R Z1047 u5 5),(R u57 Z2067 57),(R u121 Z3041 121),(R Z4049 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4073,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1128 u82 82),Z2144,Z3166⟩,⟨⟨Z446,Z4161,Z446,Z446⟩,Z1377,Z2347,Z3424⟩,⟨Z653,(R u31 Z1569 31),(R (R Z2566 u58 58) u178 178),Z3914⟩,⟨Z871,(R u101 Z1901 101),Z2815,Z3998⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4100,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1189,Z2221,(R u128 Z3293 128)⟩,⟨Z482,Z1428,Z2374,Z3550⟩,⟨(R u31 (R u7 Z719 7) 31),Z1725,(R (R Z2642 u113 113) u116 116),Z3942⟩,⟨Z921,(R u101 Z1938 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4017 u27 27)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4122,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1215,Z2266,(R u128 Z3309 128)⟩,⟨(R Z541 u73 73),(R Z1494 u95 95),Z2408,Z3666⟩,⟨Z768,(R (R Z1787 u3 3) u33 33),Z2755,Z3962⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2028,(R u121 Z2941 121),(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4142,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1265 121),(R u101 Z2311 101),Z3328⟩,⟨Z588,Z1538,(R u128 Z2469 128),Z3820⟩,⟨Z796,Z1848,Z2788,Z3980⟩,⟨(R (R Z1072 u69 69) u81 81),(R u57 Z2080 57),Z3105,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4077,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u31 (R u7 Z1143 7) 31),(R Z2167 u122 122),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z452,Z4167,Z452,Z452⟩,(R Z1389 u95 95),Z2353,Z3443⟩,⟨(R (R Z678 u30 30) u142 142),(R u31 Z1614 31),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3922⟩,⟨Z877,(R u37 Z1907 37),Z2830,Z4002⟩⟩,⟨⟨⟨Z187,Z4106,Z187,Z187⟩,Z1196,Z2252,(R u128 Z3297 128)⟩,⟨(R (R Z490 u66 66) u73 73),Z1432,Z2379,Z3612⟩,⟨(R u71 Z733 71),Z1729,(R u37 Z2703 37),Z3948⟩,⟨(R (R Z943 u3 3) u27 27),(R u37 (R u7 Z1962 7) 37),(R Z2908 u116 116),Z4022⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4130,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1223,Z2270,(R u128 Z3313 128)⟩,⟨Z551,(R Z1499 u95 95),Z2430,Z3696⟩,⟨Z773,Z1813,Z2762,Z3967⟩,⟨(R Z1017 u82 82),Z2033,(R u121 Z3027 121),(R Z4041 u27 27)⟩⟩,⟨⟨⟨Z386,Z4146,Z386,Z386⟩,Z1288,Z2332,Z3372⟩,⟨Z595,Z1542,(R u57 Z2497 57),Z3825⟩,⟨Z801,(R Z1868 u116 116),Z2794,Z3984⟩,⟨Z1088,(R u121 Z2096 121),(R u57 Z3112 57),Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
