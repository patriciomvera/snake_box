import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2458379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1695939) (lf 57349) (lf 57349)) (lf 10994736881380318601250) (lf 14832738445) (lf 1153052362330144976)) (node (lf 1433745) (lf 106114751783081) (lf 68725987057741) (lf 140204578824415)) (node (lf 88521223397525) (lf 1126004372998013082) (lf 15772459235) (lf 3244363)) (node (lf 29139809902597) (lf 8412634141899923931268) (lf 8255299691) (lf 94569274638376))) (node (node (node (lf 4630814725) (lf 138551887888456) (lf 4630814725) (lf 4630814725)) (lf 59926672416805) (lf 12396576851988690042896) (lf 1859763)) (node (lf 10805715081) (lf 3557187619) (lf 139103322218653) (lf 1157564759124213952)) (node (lf 6375858207) (lf 12953575599) (lf 130307497681093) (lf 3211615)) (node (lf 125905692598437) (lf 128106595147973) (lf 68726792478765) (lf 105564659515436))) (node (node (node (lf 2751537157) (lf 126459138850916) (lf 2751537157) (lf 2751537157)) (lf 3288719399) (lf 14564237461) (lf 16980599019)) (node (lf 3557007381) (lf 101716973740181) (lf 1144037465621479630) (lf 3260687)) (node (lf 87046201075363972919820304) (lf 141300197744801) (lf 1071984270166999238) (lf 3187075)) (node (lf 56628003282983) (lf 876623) (lf 16980484301) (lf 12080242740))) (node (node (lf 24740957888517) (lf 16040452263) (lf 1794139) (lf 141304224768221)) (node (lf 32437673631771) (lf 12953526441) (lf 123709622460577) (lf 3195179)) (node (lf 11476967587) (lf 1630403) (lf 15638257893) (lf 17046683655)) (node (lf 468400752277372964) (lf 5436448837) (lf 17114718439) (lf 138550948364346)))) (node (node (node (node (lf 548883) (lf 15302418532) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 663631) (lf 1153052362061512880)) (node (lf 1187857) (lf 97318390276241) (lf 12839366271999406604316) (lf 1153061708313116862)) (node (lf 121506840682637) (lf 35738356244527) (lf 15772442787) (lf 3178833)) (node (lf 55528894341157) (lf 15503794375) (lf 15906726115) (lf 11274838056))) (node (node (node (lf 13221568645) (lf 15301640271) (lf 13221568645) (lf 13221568645)) (lf 486415151055273996) (lf 114912724066449) (lf 8523800679)) (node (lf 14027071633) (lf 1482931) (lf 139103053652125) (lf 3227907)) (node (lf 6509830175) (lf 17114325179) (lf 1062977070778040516) (lf 3228003)) (node (lf 99517413499013) (lf 128107668906181) (lf 68726792233005) (lf 11543371820))) (node (node (node (lf 4899086345) (lf 139653412798566) (lf 4899086345) (lf 4899086345)) (lf 7449468971) (lf 14497120404) (lf 17114816731)) (node (lf 99516339626117) (lf 101167217918100) (lf 53332555735073) (lf 3277077)) (node (lf 123708011454609) (lf 869299194036617376) (lf 1071983720075411622) (lf 11543085063)) (node (lf 127004935774371) (lf 12175328519692063703106) (lf 139104127590573) (lf 126455917625396))) (node (node (lf 95117487743109) (lf 26941189365801) (lf 6241869851) (lf 140754468946140)) (node (lf 10404368998033204142098) (lf 279255615845777434) (lf 9445746397716005191840) (lf 3326257)) (node (lf 15235113123) (lf 55530236715013) (lf 15638257833) (lf 102265050841116)) (node (lf 128104447402149) (lf 7315497029) (lf 140203773485231) (lf 109964048269376)))) (node (node (node (node (lf 1597573) (lf 16913031292) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 1712335) (lf 974899)) (node (lf 3288473609) (lf 11879686289) (lf 16980353243) (lf 141304359002305)) (node (lf 990879889489084556) (lf 69823350956063) (lf 59930430971941) (lf 3227987)) (node (lf 95119098552483) (lf 40136939708425) (lf 16846282987) (lf 13892911144))) (node (node (node (lf 11074183301) (lf 16912449615) (lf 11074183301) (lf 11074183301)) (lf 792728653582860428) (lf 123709085524113) (lf 8389615707)) (node (lf 3422724115) (lf 1466531) (lf 53332690034719) (lf 3326211)) (node (lf 6509830173) (lf 1581121) (lf 1062977070777794724) (lf 3309933)) (node (lf 6641602578041397330052) (lf 8560226109437932765320) (lf 16980484331) (lf 126455380754476))) (node (node (lf 92918464454789) (lf 4058562945784431853606) (lf 1827033) (lf 2072701)) (node (lf 98966516703364) (lf 12416606375) (lf 53332488618016) (lf 3178785)) (node (lf 1335331) (lf 9445602264933327044768) (lf 57731273498665) (lf 548871)) (node (lf 11745419427) (lf 1925325) (lf 1957999) (lf 12482797626))) (node (node (lf 112711552966797) (lf 26941055115281) (lf 16846151899) (lf 69827243663455)) (node (lf 14631256219) (lf 549471593488007194) (lf 1859683) (lf 3178821)) (node (lf 29139809902627) (lf 125907840344261) (lf 128108474212521) (lf 109961632350236)) (node (lf 8560081976655523119240) (lf 14027432133) (lf 16040960177) (lf 125357211287616)))) (node (node (node (node (lf 2483101701) (lf 13893173320) (lf 2483101701) (lf 2483101701)) (lf 1053944579064422562) (lf 1712209) (lf 811059)) (node (lf 5436219409) (lf 12953460881) (lf 16980386013) (lf 17249050849)) (node (lf 4228128799) (lf 11732696719070832476190) (lf 468429893160960036) (lf 3195229)) (node (lf 125905692565667) (lf 468418346611163144) (lf 9224444023324234498218) (lf 138549740404776))) (node (node (node (lf 73735) (lf 125359358771296) (lf 73735) (lf 73735)) (lf 1062944631225090188) (lf 6107586579) (lf 8523833403)) (node (lf 1946329107) (lf 3557179428) (lf 15101321435) (lf 3244301)) (node (lf 4362346513) (lf 35738289045536) (lf 4353927054535982596134) (lf 3285391)) (node (lf 8412526040113556504708) (lf 647245) (lf 139104127639725) (lf 105565196386356))) (node (node (lf 109960827576452) (lf 11745452199) (lf 1843417) (lf 8389607516)) (node (lf 163848) (lf 1564839) (lf 123710025179297) (lf 3211559)) (node (lf 2886000675) (lf 581699) (lf 7047258185) (lf 15033171975)) (node (lf 1384489) (lf 1925315) (lf 13503584176538449985582) (lf 13893058618))) (node (node (lf 385055) (lf 11215908654132681342992) (lf 1810525) (lf 572024230805094462)) (node (lf 144131132739452940) (lf 138001260044443) (lf 7181492323) (lf 3227975)) (node (lf 55528894275619) (lf 125907571875973) (lf 7449976939) (lf 125354795368476)) (node (lf 32438747504683) (lf 14832738501) (lf 17248919761) (lf 13422362691))))) (node (node (node (node (node (lf 286725) (lf 15033172035) (lf 286725) (lf 286725)) (lf 96218878664867) (lf 15906480269) (lf 1153052362330144944)) (node (lf 1695889) (lf 11879702697) (lf 53332555702301) (lf 1153061709118554334)) (node (lf 88521223397517) (lf 1126002723126591642) (lf 15369789603) (lf 3260747)) (node (lf 55528894308389) (lf 1630279) (lf 7449960491) (lf 98967321215016))) (node (node (node (lf 2508919334607006007301) (lf 139651399532616) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 59926672416781) (lf 12396644407632502292496) (lf 16779067570)) (node (lf 11879456905) (lf 3557187603) (lf 16980353229) (lf 3162371)) (node (lf 1318945) (lf 17114341567) (lf 130307766132901) (lf 3244383)) (node (lf 99517145063557) (lf 119311039013063) (lf 68726792429645) (lf 11543273516))) (node (node (node (lf 4899020805) (lf 138553766936676) (lf 4899020805) (lf 4899020805)) (lf 4228259887) (lf 14832672917) (lf 16980599003)) (node (lf 3556941829) (lf 99517816152213) (lf 1843297) (lf 3293455)) (node (lf 106113677893777) (lf 141300197695665) (lf 1071984270166999206) (lf 3219847)) (node (lf 10846892702916925472774) (lf 745539) (lf 16980484269) (lf 13893009460))) (node (node (lf 42334217805837) (lf 16040583343) (lf 6376104027) (lf 139105067180253)) (node (lf 32437539397651) (lf 106115288703145) (lf 141302345441441) (lf 3309867)) (node (lf 12013838499) (lf 1859779) (lf 128108608659657) (lf 92369446043676)) (node (lf 468396903785332744) (lf 6241787981) (lf 16040911023) (lf 139650460008506)))) (node (node (node (node (lf 548899) (lf 15435874371) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 647239) (lf 1153051262549885104)) (node (lf 2214731789) (lf 11879686313) (lf 12839492372788972978204) (lf 1148555359906676926)) (node (lf 720662262378037388) (lf 35738356244511) (lf 8634112179769926238370) (lf 3244369)) (node (lf 55528357404677) (lf 1035941177416278210) (lf 16846266603) (lf 13087604776))) (node (node (node (lf 10000375941) (lf 15302516836) (lf 10000375941) (lf 10000375941)) (lf 97318390292645) (lf 15101206733) (lf 2056315)) (node (lf 14027202705) (lf 12550840499) (lf 9298167940976811278492) (lf 3252619)) (node (lf 53330676293663) (lf 140200551866543) (lf 1062977070778040484) (lf 3178861)) (node (lf 125906229502117) (lf 128107668906121) (lf 13429720636300764741676) (lf 13892943916))) (node (node (node (lf 40134926016521) (lf 139654889193596) (lf 40134926016521) (lf 40134926016521)) (lf 4228243495) (lf 14765555860) (lf 17114816699)) (node (lf 10537312389) (lf 828761849185206420) (lf 53332622934096) (lf 3326229)) (node (lf 105563922071696) (lf 1153027620231119024) (lf 1908841) (lf 12080021511)) (node (lf 11745435815) (lf 1695949) (lf 130307497500845) (lf 138550545711156))) (node (node (lf 95118293082253) (lf 35737416622125) (lf 14967087323) (lf 139105000063196)) (node (lf 120409073885339) (lf 549473243359494186) (lf 9445746397716005126304) (lf 3244351)) (node (lf 8338730055520019054755) (lf 11953832472922519257092) (lf 128108608430249) (lf 105563585773596)) (node (lf 128105521160357) (lf 7315628109) (lf 140203773452463) (lf 12885549120)))) (node (node (node (node (lf 1597603) (lf 17046683715) (lf 1597603) (lf 1597603)) (lf 837765199746654370) (lf 1695943) (lf 1007715)) (node (lf 5435957257) (lf 106114751733905) (lf 14832853149) (lf 17249067233)) (node (lf 990878240020267148) (lf 69823216705583) (lf 59930162274341) (lf 3277139)) (node (lf 99517145063587) (lf 44535120437257) (lf 16040943787) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 16913129596) (lf 13221666949) (lf 13221666949)) (lf 1062946280693907620) (lf 14027399313) (lf 8389615675)) (node (lf 5570207763) (lf 12550824099) (lf 69825498701855) (lf 3350935)) (node (lf 35736342732817) (lf 35738356162593) (lf 1892455) (lf 3342701)) (node (lf 8412526040113757855906) (lf 8560262138234951729288) (lf 15906726061) (lf 138550008840236))) (node (node (lf 110512261111941) (lf 11879702695) (lf 1777863) (lf 68727732019293)) (node (lf 2214764553) (lf 12819308711) (lf 123710025212113) (lf 3244321)) (node (lf 2617548835) (lf 1153027619828400288) (lf 7047274569) (lf 1597447)) (node (lf 15503515811) (lf 1794255) (lf 69826438324327) (lf 13087752250))) (node (node (lf 918820095555379332) (lf 35737416605713) (lf 14967070875) (lf 69827243663423)) (node (lf 1286173) (lf 105015911211163) (lf 6913040483) (lf 3227973)) (node (lf 55528088969251) (lf 112713432342661) (lf 15638012073) (lf 10469629980)) (node (lf 8560118005452542083208) (lf 14832771277) (lf 17248936169) (lf 126456722931776)))) (node (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 53331750395977) (lf 549504032302579762)) (node (lf 2951695242168969035784) (lf 7084346957107568115856) (lf 15101304989) (lf 17249050817)) (node (lf 6375612447) (lf 12953575611) (lf 486444291670442020) (lf 3244381)) (node (lf 125906229436579) (lf 468418346611146760) (lf 1941613) (lf 139649252048936))) (node (node (node (lf 319495) (lf 126458870415456) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 1522266157645053970) (lf 8255266875)) (node (lf 3556941843) (lf 3557179412) (lf 140202833862875) (lf 3162383)) (node (lf 6509830161) (lf 35738289045536) (lf 4353900032388126785574) (lf 3309935)) (node (lf 8412526040113757855876) (lf 630851) (lf 16980484325) (lf 12080144436))) (node (node (lf 109962438189188) (lf 12819226795) (lf 1777865) (lf 68727664902236)) (node (lf 262152) (lf 104465954128038) (lf 123710025113761) (lf 3227943)) (node (lf 3422871587) (lf 680003) (lf 7047258153) (lf 15301640199)) (node (lf 22542605918217) (lf 1925339) (lf 16040943847) (lf 123157785346106))) (node (node (lf 647199) (lf 97318524526761) (lf 68725987057755) (lf 572024230804963390)) (node (lf 414348759850500116) (lf 855786745484361882) (lf 6913024035) (lf 3342663)) (node (lf 29140078370853) (lf 15369609413) (lf 7315742819) (lf 126454307012636)) (node (lf 32438613270563) (lf 15906480325) (lf 17248886961) (lf 13423370312))))) (node (node (node (node (node (lf 548869) (lf 15033983072) (lf 548869) (lf 548869)) (lf 102816082665643) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (lf 1695919) (lf 12953460911) (lf 68725987057693) (lf 1153061709118554302)) (node (lf 121506840682651) (lf 9224227823600260169882) (lf 15772475619) (lf 3293515)) (node (lf 55528088969221) (lf 12027628456416746422278) (lf 4501501009324950700074) (lf 102265856147496))) (node (node (node (lf 10000343173) (lf 15033172047) (lf 10000343173) (lf 10000343173)) (lf 216197523944275980) (lf 123709085556937) (lf 1040503)) (node (lf 14026940553) (lf 3959840803) (lf 14832738461) (lf 3187075)) (node (lf 35736342749213) (lf 140200686117039) (lf 128108474179749) (lf 3318163)) (node (lf 125906229469349) (lf 114912455614601) (lf 68726792429613) (lf 13087637548))) (node (node (node (lf 40134925950981) (lf 139653278580836) (lf 40134925950981) (lf 40134925950981)) (lf 7449485359) (lf 14765719748) (lf 16980598971)) (node (lf 29139004465157) (lf 101716973625493) (lf 53332690051153) (lf 3326223)) (node (lf 123705863938193) (lf 141300197695649) (lf 1044962122311188646) (lf 10469212167)) (node (lf 10847144907794593103878) (lf 876611) (lf 15906480301) (lf 123157382692916))) (node (node (lf 9887797112474236461060) (lf 8781505959783715651750) (lf 6241869907) (lf 1153060609606910172)) (node (lf 50031738724379) (lf 105565532881064) (lf 9445746397716005191888) (lf 3244337)) (node (lf 15235063971) (lf 1613893) (lf 128108608659625) (lf 94568469331996)) (node (lf 468400752277372936) (lf 7315529805) (lf 17114718383) (lf 12885450816)))) (node (node (node (node (lf 9518817198302440767492) (lf 15436636262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 778319) (lf 1007735)) (node (lf 5435957261) (lf 106114751766673) (lf 15101305051) (lf 17249067261)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 1876069) (lf 3293521)) (node (lf 55528894275589) (lf 1646665) (lf 15906726059) (lf 109962437656616))) (node (node (node (lf 11074117765) (lf 15435874383) (lf 11074117765) (lf 11074117765)) (lf 95119232770189) (lf 14027432081) (lf 8523849851)) (node (lf 7674638256168252833928) (lf 12148170915) (lf 1826911) (lf 3285391)) (node (lf 2214830097) (lf 17114325167) (lf 1044961022799544484) (lf 3195245)) (node (lf 125905692565637) (lf 8560262142083443769540) (lf 13429788191944845393964) (lf 123156845821996))) (node (node (lf 4899282953) (lf 7449468967) (lf 120960776175764) (lf 16846250171)) (node (lf 12147990677) (lf 99517749035156) (lf 53332622934048) (lf 3244315)) (node (lf 123156108116112) (lf 1153027620231119008) (lf 7047274597) (lf 12482723847)) (node (lf 127005338443943) (lf 1679555) (lf 139104127393965) (lf 139650057355316))) (node (node (lf 112711552868493) (lf 35737416622121) (lf 16846135515) (lf 140754468831452)) (node (lf 12483526811) (lf 549473243359494170) (lf 9445746397715736690848) (lf 3277119)) (node (lf 1351717) (lf 11953940561512599404548) (lf 15638241481) (lf 10469531676)) (node (lf 6789194545579406164104) (lf 7315496973) (lf 9372022478413690945710) (lf 13893107776)))) (node (node (node (node (lf 13020446852) (lf 17047249022) (lf 13020446852) (lf 13020446852)) (lf 1053937981860438178) (lf 1827023) (lf 1007667)) (node (lf 3288604689) (lf 12953460905) (lf 139103053766813) (lf 17249067201)) (node (lf 990879889489035404) (lf 69823216705567) (lf 486445941139456068) (lf 3342675)) (node (lf 125905424130211) (lf 468418346611163204) (lf 15772442795) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 17046683727) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 15101206673) (lf 8523833451)) (node (lf 5570256915) (lf 1482805) (lf 12913153249393756454942) (lf 3178761)) (node (lf 53328528777233) (lf 4362584112) (lf 61029808136231) (lf 3211631)) (node (lf 8412490009117514285188) (lf 8560262142083443769480) (lf 139104127639781) (lf 139649520484396))) (node (node (lf 110512261177481) (lf 12819243183) (lf 1827015) (lf 68727664902236)) (node (lf 2147647496) (lf 1564857) (lf 141302345490653) (lf 3178789)) (node (lf 2885984291) (lf 1597507) (lf 7047274537) (lf 13422362631)) (node (lf 15503581351) (lf 1925327) (lf 69826438291503) (lf 109963645616186))) (node (node (lf 918828891648401540) (lf 35737416572945) (lf 16846119067) (lf 69826438225983)) (node (lf 51129237069845) (lf 138001528610971) (lf 7181475939) (lf 3342661)) (node (lf 29140078338083) (lf 15369576645) (lf 1049465172316979368) (lf 13892812828)) (node (lf 8560118009301034123400) (lf 15906513101) (lf 17248936113) (lf 138551351017536)))) (node (node (node (node (lf 2483200005) (lf 125357748158536) (lf 2483200005) (lf 2483200005)) (lf 59926403964965) (lf 53331750395921) (lf 2056419)) (node (lf 10805715085) (lf 1466419) (lf 139103322218701) (lf 141304224555201)) (node (lf 4228112411) (lf 106115691405487) (lf 486445941139210276) (lf 3277149)) (node (lf 99517413531813) (lf 114912455614661) (lf 68726792478821) (lf 98967589650476))) (node (node (node (lf 581639) (lf 138553498501216) (lf 581639) (lf 581639)) (lf 1433647) (lf 14832836805) (lf 8255135803)) (node (lf 29139004465171) (lf 29140413874196) (lf 17114603743) (lf 3211535)) (node (lf 6510092321) (lf 4362469408) (lf 4353927054535982366758) (lf 3342703)) (node (lf 1368103) (lf 745549) (lf 15906676941) (lf 13087703092))) (node (node (lf 109962438246537) (lf 16040452267) (lf 15101272265) (lf 8389492828)) (node (lf 2147647496) (lf 12953526453) (lf 141302345490593) (lf 3309863)) (node (lf 3615787041520735256611) (lf 811075) (lf 57731139051561) (lf 15435874311)) (node (lf 26940786647049) (lf 1053962173398220994) (lf 17114718443) (lf 125356808634426))) (node (node (lf 647215) (lf 106114751783085) (lf 53332555816989) (lf 572024230268092478)) (node (lf 414348759850500108) (lf 1126004372998078634) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 24741763391493) (lf 13758931077) (lf 7315742763) (lf 138548935098396)) (node (lf 58827831877675) (lf 13758931085) (lf 15638077617) (lf 1695811))))) (node (node (node (node (node (lf 286739) (lf 15301640259) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 1695823) (lf 1153052362329948336)) (node (lf 13825851536) (lf 106114751766697) (lf 68725718491165) (lf 1153061709118423230)) (node (lf 121506572230805) (lf 1564735) (lf 15504007331) (lf 3342667)) (node (lf 29140078338053) (lf 12027736546106338197510) (lf 16040960235) (lf 105564391079976))) (node (node (node (lf 11074084997) (lf 15034081376) (lf 11074084997) (lf 11074084997)) (lf 486415151055323172) (lf 14027432137) (lf 974951)) (node (lf 11879587985) (lf 3959840787) (lf 16980353181) (lf 3195139)) (node (lf 4362346527) (lf 12819325103) (lf 130307497435301) (lf 3342687)) (node (lf 125905424130181) (lf 119311039013061) (lf 59930162339885) (lf 109962706092076))) (node (node (node (lf 2751602697) (lf 138553901154406) (lf 2751602697) (lf 2751602697)) (lf 4228243499) (lf 14765719700) (lf 17114816747)) (node (lf 10182836931262867980292) (lf 101167217918116) (lf 53332690051105) (lf 3227925)) (node (lf 123708011454621) (lf 141300197630113) (lf 1071984270166769830) (lf 11274616839)) (node (lf 11342766243) (lf 876635) (lf 139104127590605) (lf 125356405981236))) (node (node (lf 9887797121271134789636) (lf 1450033) (lf 8255152219) (lf 140754468946156)) (node (lf 50031738707987) (lf 1531963) (lf 8302034753247350751392) (lf 3309873)) (node (lf 11476983971) (lf 55530505183301) (lf 15638257865) (lf 98966515908636)) (node (lf 468400752277356552) (lf 6241755205) (lf 140203773485287) (lf 13087801408)))) (node (node (node (node (lf 1335429) (lf 16912449603) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 909391) (lf 974947)) (node (lf 2214731785) (lf 12953460909) (lf 139103322218715) (lf 141304359002337)) (node (lf 990879889489084564) (lf 69823350956079) (lf 59930162520101) (lf 3342673)) (node (lf 88255274378863047984037892) (lf 44535120453701) (lf 16040943843) (lf 11274936360))) (node (node (node (lf 13221601413) (lf 15436734566) (lf 13221601413) (lf 13221601413)) (lf 130303739125925) (lf 15101206729) (lf 8389615723)) (node (lf 1812111379) (lf 1532083) (lf 69825498701915) (lf 3293443)) (node (lf 4362346525) (lf 1144019871287689390) (lf 1062975421309026468) (lf 3244397)) (node (lf 125906229436549) (lf 7969930299079227113608) (lf 15906726117) (lf 125355869110316))) (node (node (lf 79791760605864921497911300) (lf 7449600047) (lf 14967054535) (lf 16846119099)) (node (lf 12147925125) (lf 101167217803412) (lf 53332622835744) (lf 3326235)) (node (lf 123158188531856) (lf 1153027620231053472) (lf 57731273498697) (lf 12885426183)) (node (lf 15503532199) (lf 1794253) (lf 9298226494919463764140) (lf 105565599039546))) (node (node (lf 95118293049477) (lf 35737416605737) (lf 14832853147) (lf 2089087)) (node (lf 14631010459) (lf 549473243359428634) (lf 9445746396616225063072) (lf 3350935)) (node (lf 24741763391523) (lf 13758963909) (lf 15638241449) (lf 13087506460)) (node (lf 8560118009301034123428) (lf 3984911095072614285324) (lf 16040960233) (lf 123158187999296)))) (node (node (node (node (lf 1409359877) (lf 13422420040) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430763) (lf 1958095) (lf 811091)) (node (lf 5436088337) (lf 11879653521) (lf 15101305037) (lf 141304358772929)) (node (lf 2214846491) (lf 11732417495893935505438) (lf 486445941139456036) (lf 3178845)) (node (lf 99517413499043) (lf 468414498119122952) (lf 16846250155) (lf 126455112319016))) (node (node (node (lf 7231862348606289805445) (lf 17047347326) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1062946280693907596) (lf 8265082710607389065360) (lf 8523833435)) (node (lf 1220629) (lf 29140480991253) (lf 12913288357382577569822) (lf 3178765)) (node (lf 53330676293661) (lf 4362584096) (lf 4353927054535982596166) (lf 3244399)) (node (lf 8412526037914533249156) (lf 8560262142083443753096) (lf 130307900350637) (lf 102266661453876))) (node (node (lf 92368641532036) (lf 16040468655) (lf 14899937478) (lf 8389607532)) (node (lf 262164) (lf 1466535) (lf 123710025212065) (lf 3227941)) (node (lf 6644080675) (lf 565315) (lf 57731273269289) (lf 1695751)) (node (lf 1035923583082487970) (lf 1794243) (lf 13503516619794991923246) (lf 12482895930))) (node (node (lf 647185) (lf 11215841098488869093392) (lf 1126021967399051418) (lf 572024230805094494)) (node (lf 51129505521685) (lf 102816351084699) (lf 6778806307) (lf 3211591)) (node (lf 55528357404707) (lf 13490495621) (lf 1925227) (lf 123155772080156)) (node (lf 8560118009301034107016) (lf 14027432077) (lf 17248919785) (lf 139650862661696)))) (node (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 26941055082509) (lf 53331750363153) (lf 2056371)) (node (lf 14026940557) (lf 3959857203) (lf 123709890863261) (lf 17248821441)) (node (lf 6375596059) (lf 140200686117051) (lf 128108474425541) (lf 3342685)) (node (lf 95119098552453) (lf 119310502125765) (lf 59930565189677) (lf 102266124582956))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 3288719403) (lf 14832836757) (lf 17114833147)) (node (lf 1946329093) (lf 3557064724) (lf 17114587355) (lf 3244303)) (node (lf 53330676293649) (lf 106115691389105) (lf 4353927053985891008550) (lf 3252619)) (node (lf 56627600613411) (lf 745551) (lf 15906676909) (lf 109963242962996))) (node (node (lf 24740957921293) (lf 12819226791) (lf 15101272265) (lf 141304224768237)) (node (lf 1269787) (lf 12416622761) (lf 123709890896033) (lf 3326247)) (node (lf 11208532131) (lf 1614019) (lf 7047028777) (lf 16912449543)) (node (lf 216195324652584968) (lf 1679437) (lf 16040943791) (lf 126456320278586))) (node (node (lf 9961593105864873607174) (lf 11879702701) (lf 68725718605853) (lf 572022031244836926)) (node (lf 414348759850450956) (lf 1126004372998078618) (lf 15504023779) (lf 3195211)) (node (lf 55528357437477) (lf 15369543813) (lf 7449960547) (lf 139648446742556)) (node (lf 10994736874783114616866) (lf 15906611405) (lf 17248690353) (lf 1597519))))))
set_option maxRecDepth 524288 in
private def p2458379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa360c7390d810c062f0891c85f70c0430f82fa940b166c32a487f851e050c43f4a0383061eba500c46d08de0bfa43fc43310fd27be2e2860693c327844f749ff860e0d3a4fec31f069d27ee2b385e10c1127e6091834e93ef16cc30343b5807e0ed24fac479139527ce20b84130a8d27c60e582da93df182430583ff0b0e0f724f6c3070ba219e24f5c46b08ad259e312896693d30fe41f983ac93cf0c8404349e586361e124f1c18902f61e524efc9df0abe154c3cb49e186be0d841d649df8f1a155440f49dd852622fa4edc32d010d276605b82ba93af105c208860893ab0abc17f49d38526021a4e8c9050571273e4828880939b184415d49cb8c5a19624e4c4ff1369271e305860105320a1420b8086938b241415d49c389fe14042f645938b2608524e0c191040e08c24dfc20702d526f614b89bb80aa07d24dcc62d0cf526de3a086a300191bce39f86f2936b17842a049b3804a015a4d8c0a1004a01624d7c4a7089526b631989ab890a19624d4c2e3059d269e06080dc8e0f1c1c1e449a585560b324d1c59b0cd5268622d8446933f124423b499d8936117c226499b883e0e624cac31b05b5257e27c84fb10bd239e0c1884491730a3413e808690c704c4268485392be03343bf8403016e214c431882305be1e6c06b896d025e265441f48638806198440a883712a6239a429c63f102a20dc320886311ce22e431f895f102a187c429879b133302dc4a549958d3a1fda4afc63f12be1f3245cc9531045224e201865f0c7e20dc320881510c6239c32287e30c3a0dec297844b016e224c4ca46bd8d7a01fa201c63f080620dc320881510c622e42258997816e035a45cc63f102a20dc47383fb1171257e05b863f12bd265643887cc932713cc29b4971819a0b22201c63f0c82190c3228815106e239c4318403107e048c4c94403824620dc40a81310efe25c420180f10221264e22c899189de0fc4222498f8f6a2636137833c931717344aa498985be261e0e782da930b04dc19e4979833a25e24c1c81510a5239616e82c6909f20dc40a884f11c9260630f81a505c60b1a4bfc1ab059925f62b0852a8e031c041e4497b825e0cda4bcc2df058d25de0de81e092eb04f406b49738262035a4b8c84f0cd925be09e896892db04c44b4496b834214aa4b4c04d01b9259e313884892cb05b415e49638aca14aa4b0c16d10c9257e322895d90e21f8a4adc5cd0cd925660e382da92af0dec29747038e3a1ab61e486ad0e052556038823a92a70dbc22d844492a309640b38218929f04bc06b494d8d3220fa4a5c04d01b1218630e850110c219924a4c3790a59251e32d89458c26145a4a1c29f1101250628b86130cad24fe17e82fb0c9e03ba49ec8e50cce0fe4473493b8922112a0ddc2af06360bfa0d9c1b3001e06ea49cc46f01dd24de15582c6863301fc18c86ed8d821ce43764935814e021a499c37b088924c627f83750ac614b2497c1a706fe14b2496c4b909c924ae2ee85b10c0124a625c8456924f05b415c42838506021a492c5af1247140429449218bc2073c2a1491f864624762a0861d0d09246e2f088c291a318fc468491986de111248bc299050a021a37ec0a704ae021a352c6a50dfa0f2248ac4f30a2d244e316865691cb19b433485b10b822392488c1db02a6070a487c5790afe145233fc39701260e5233ec67f0c1a19f2486c63905d5242e30886150cf524262f282830c11241e2cd8236920b185432c4903810e23d610288f4920311e422548ff86ea14a247ec61d0cd523ee281852a91f31bfc1e448f7834a0b3247ac32705f923ce195808691e316ec3f848ef897a1a1a476c207060523ae253844691d31914325884a84b70c74043422985fe096c1814201844a08a42be820091cf1904472c64307b9238e103823291c30a2c0d081f684b7096c04348df89fe14a246ec1970599236e31383890f2d23660cb82c691af16ec29548d587f60fe433248d38c7e1992468c5e10d09233e3258304919b18b4465c5a50cad23263198658918f0dd429648c589e6153428c48c386461a1212ac255010d230614081cb03e922fe1408086917b064c16348bb855a0b1a45cc6670cda190443148b78712151245ac28b052a1e82459c5c90ccd1b863a186e09163187c33548af885e13ba3e9c7d300291a3e34787ee915b0a5430448ab85520b1a454c2a90599229e32085090c45229603f83c90d7a1d0c37f48a386ca1122450c49b088d227e2538668913b1264223485390a60b1a44dc6450c45226627f85650a85225e1378895825e0cf2449c19b035e0052448c4a70cd5223e2df82910476027c305488d8b36195a445c07f009e1aec3a086b4911303341664887814a07c2442c06b04751b1637d86b380fe1acc3624883890a1332440c17b057121fe03580ac90fb062415c487b8286021a43cc28f069d21de0a4808690eb16fc0d5852a90e7060c15c4871853e0aea437c23b046e058410c486d827a0cda435c2e3069521a62b7829703ee02943054867801a01fc35387430d791aae00686a98d561aa2432c29f0571218e24884a307b92186247849d07b9217e00683c90d521cfc380485d8932199242dc6330cad21660ce81ab0ae9215e179823690ab051404348538326068c00a48518ad2073c0fa43d987b20052427c49509520f72426c3750889) (ReplayFast.packedGroup 6 0x2dc5734b21837a2c7e15482dd06460b6a58ec833002600443d24b1b8c8619a258cc18310c92c5e186886c962b17043364b138c82190c53c4b118c82190c585c5bb16152c3e13881e6961b170453c412d808e04b406e4b0b9056170400980110e812c262dd87c6960f16ec3d74b058c82190c53d4b0384ce0d3a53aca750f412c063ce85cd0b7229ea57fca9706792bf6527870095f705cc28b48e58552239257cc16d03c12bde09b833695eb23740d4801495e70c345384af1809a078a577c64301e12bb601c80da95d7066c39f4ae980de1cfa573c2a905ba0b22572c4b109992b8e348869d107d1a3e34787f6929b1a344a64ae186c6188a56fc409081a133a56ec8350d221faa56dc6d903892b66093830b066d2b5e34c882495ab09b4184833495a71a6c34687f695a317243354acf8e4212d2566c63915972b1406b4ac9808e2b1e09d80da958b046408d867a8da31b440a04ac3881e103433b4ac186b60d7430d4ab58c7212cc55a48fd91fa14ba55ec79115792afe186867a957b0044009872c957710842674ab98f6606a40cb87a4956f0c3419a470d8e1a1b7255ac3150cf52ace25f868286e30dc42b18528956300fc06e4aaf8c8216d43354aad861a25ea086c0f1021929e63f68a7894d700445354a0382f6280a555c5bb0cc92aa601c80d8954f0c3c18886ae954b13cc2a88516954710843528708954304f419e4a9f8b8e16d453dc7c314f52a760bf851695370b2c54cc0b701b12a5e09e812f0eed2a5626084569527066c0d7878a952302dc4ba4a8f86ca1462546c41f08362a12545c4f30a752a260b2862294db00445364a878b8619b2542c4af09662292541c047027603720aec1fb09f60572540c04103c529fe3d585c114e700445394a7d8f8619b433485b10b82190c53dc01300221dba53cc01300221e2a53ac6690c8619b42e685b90fda29d4009878a94df1f645374a7780fe1cec2eb4a6f94ea29ba006c00d0dc607fa53ac6690cda190432185cd002129ce009872894e309bc19a4a6f8cd219b432086430b9a29b600987d294d7004c3a14a6989e2186a533c4ad0d0d299620586c5070d298e0bf81e694c3179c2a04a5f9072156c3c94a5d900620943ac886694b718b44dc8337066a196408d8463096a025452cc6b30e4d295e327847694ab140431148cf855e0ca44674a5385660f5a528c0eb0c9e06ea527c2a105461aaa526c3fd089527f61ff83fb08950eae312896703a61cfa02ec37f0a6200dc02e83ab0891267e157832911f3192c17e4815895e1c1c35686bf0d6213dc30d48118cba195c23f84870c5e1c02406c76303061de2404c2b3100b0d7c2254801840a081c38c80868fff00bc03946d5936e1aac36a87010b46063a3fdc237046216cc2df8013002206da3f3c7ed04160044103878a8f7b1a544fe43dd8c86267a1c5c41307150e1e2058386870b102c1c2438786b20e1a1c2c3590709004e00983dc802300441ee4015900a00523d2c81100291e2e3f380148edf1ef400a4753901a00523a1c76f00291d0640480148e7f205400a472d8f160052394c7a500291c963fd80148e33200400a47158ffe0052377c75300290f5e1eb801486c30d8400a435586aa00521e6c3cd00290d7e1af801486c70d8c00a46b18dde1ac2374c6ef0dd11b7e37786de8d9f1bbc36746cb8dde1b2a1e4c725079101fe392807e801b1c94006470d8e4a1c3227ec73f09f910ee39f843a8db71cfc36d46d78e7e1b5a363c73f0d8d1be639f86f88e271d0c47c46a78e861a9a388c7430e591c163a187188d771d0435d44fd8e5213f221dc71108751b0e38a843a8d7f1c4c21d43c98e0a0f2203fc6c300fd1aee35d807e8d5f1afc03f400d8d5e0032358c6b10019278627f862293af275c4f04a4b855e24fa481c2af12051bfe20786fe92bf0d744af493d86be24f2445c0391115264624b899090c30d8c43049bd8ae626f2488c039122124ae346892a947f153448a48f5855e23d246ec2ad11b923862b788e091830b8446041c5807607120e1c03b038510ee1ad843a89fb0d7427e45d9881e1762210c4090841175e20785d6896f103425b44b5881a12d21b6c35706d90dae1ab836a809f00e40274387807a0e1a1c2c03d0709108e20484229387105c4e14939865228fa37ec4170df9236615688d8886f104421b44c1882a13021c0c35f0701142e1b1850a8bdb105c2f6438b86c20e2a2c9c25d0b25214e31f8852820f041c49c44318862021a524c3230d2a0d42523c4f30a71291634b8a43897a13a2520c3890a811b06360807e947f192c3454a3d85460a840c086aa8ddb1bb418b43b187622062353c6a700190826104823284ab029c12a4a3b8a0605aa51cc7ed141d28de30e8542946b171411b4a338c32145a351c00d031e1a8c3a086d4946312f4517c42f08ba1392516c20705f928ae32682fc945308240b546a981d2003435486cc8dff0f242eb86ff0e861cd2513c46d08d61a1a512c3ff080208da511c61f05b5288634988ee943f192c3424a1d88f2232250dc2af1433193410582fc942f17743424a158c5a1952509c3f307fe181a508c27b0512021a507c29104fe021a506c5bf0a6127f648b89fc941703bc17f4a098d2a178430146d180fe1aec3a086d0940f16fc0d08530923b179c3424739882a104427646ed8dda)) (q (ReplayFast.packedGroup 6 0x12442518010974b15945d24cbf9182072c1408cbf004e07ba65fc08100b223020f9c0a300b207ca65ec2af03960c9c16d4cbb81961dba5d4c4451752111a65cc29300a207da65bc34b069a0a0443d4cb58a0e07242a14a8b8a9e2a2a2c2c1fd0b0932ce20f813f09a132c66338c08995f107c1cd4cad86ce0da442f4cab8c5a19da654c6030c120fd40548436994f192c1948684994b00a40f64ca38c1a195a650c3290695327e497837f191e1404252849300210fe6224844707f20e0264ec16d059507d60f7802703e9326e2c7862292b30ac44ac4c8f8196112a641cc83191d326616d81f500aa279a4e9c2af06360b6c0e589d31921325e314830f0baa19e264ac053034e07da45ec2ad1179324e32282ab05fd324643d8348991f0b6c15887a4991b0e241d94c8b86360d2a644c325190f17943424c85896619ea641c1c70f49320620b84150d0531fe02a81f690cf04fc19982eb02aa08fc4334c7d8186010c06e489d88b2227263dc4bb0c921a1a63cc2b106c1028e0f780a303e531de077830298eb18b44d54a6b89fe069c0ca83610a891dd63ba8a6a98e71a6c4564c7188b212645c64c278ad6309a637c6450c9e2c72636c6490c4522ee0cd88ba98d7004406848af88be22ba104c5b3041131a60c182a301760af2633c62f0b3a195a632c5a503122fda23ec47d095e1332631c16703d92d9627a8b6491a31a4419188d0975b2eb43ed8c61818225ca62fc48518bb03044e24bad8e9a1f443eb8bad0fc22fce62d8179031a2fcc15d80bd0d5620442d1859d0e02302e23f8c0a97e718544828a4f17e5316e15f82b9017a031430a82a1120a1aac5f9c65708fe121c5f94c598312169415c8c578c2a195a5d6cc450f9e1a7406082bf03122eb43cf4c558bba230a629c9b70de20daa628c121099d313e0488318989b2fa42234c4b84861344266809902421aba624c6db0d5d311e12282410a713116060894e98871a344684c418c3221ca61fc179031a293c3538c3d817a0aea61dc2b91873186428c4c35830630d261bc1790d5530d60c482769867158446f4b738ac22dca618c4a90b8219aa617c5db0a0a2902616c29505c607ba615c5db0a0a150a614c28b12a9309e1c48546984b116c22b496b89fe16fc4b546fd86460d3437e834a9847048c06b49c98ac22722601cc030cad308625e86930d05024e049808f099d2dde3ec8b76983f12f43444c1d8516180a60dc17517f130660a982b8982f18bc2d08656982b11e45f24c018576300432c4c13855a1f4a608c0cd1141303e05c86aa81ab02dc06a4c0d88f6302e31886589813196432b83eb180f11ec3804c0584ea2f32601c6130a29300605b8bff88f2111a5fec2bf05722fee0618a4e97f31af435786a7149e02ec15d4bf794660ae245cc14313ce22e25edcbdb0a292fd60b68a0c97e716743804bf1830614725f7c183057d2fb60b682be97d705b45f4c0b7057d2f9e187831111492f961b2844a97c70dd42984be1804a00c40f94bdf833e01bc11d82310b1a0862441c131110528f615d8a3d057d2f5e5eb879e97bb12b422b4bdb8c2619525ecc3650a292f5e0cc81ad0fa52f5630086fd0c1522e645c834a97a705ec0f34bd1895a133a032c6bb0d6e01925e7c369149d2f3609f833c979714143114bc98922111a5e3c6370ced2f161c58a9484af182c30082570bd92f0e060896c954b060c5524bc18c8612443344a6f94de1e7a5dfc0c1057d2ef609e833a977704f45d5c04d01b52c6e3ec8bab0b6217045d08b1b14d922fe5dc89e7117e0d2a5dcc14305260d4a5dbc6410ccd2ed60c482be97670dfc01885309763033c3e94baf88b621325d6cbab14de16e45d04bab8cce19b43208ba0975300cc1b14ba18fb212445d0493d8b76199c49e861d0a512e9e0cc81ad07b12e9627f85449747100c5554ba1894629b25cfc45b08912e76026839a9737112c293866a91af15bc46b4b9986fe0d7a5cbc12b066d2e562138404972309645c84b93831a0af2516c2b314592e460b3821485070a5c1414b8f833a24da362c5390a6e07043628384971b11142238b8b80660e02218c43109dd2e2622483f9088d2e1e02080bf01b92e1606082ba96df167c5b74b8385620d7a4f7c291085a27ba5c0c37508912dfe25e845696fb0a3c1a94b7b8b4a2a725bcc1ab141921d62818874967306bc59c457f8afe186a5bbc5bd0b5e29b25a4c82516912dd61c4881a96e713fc43a4b71851a22125b7c4f51539177e2ef8606822f0c2c08b833696db118c4dc4b6b849a09140f04117822e0bb25b4c2450dfd2d9e2ee86470d052d9638084f70d552d8e3a2876d11492d861378aa096bf09b4187833496bb1c0437c838496b71b8435e4b598ace2d5e28381d30a852d5635886c2964b1af403f86a70dce09e45924b53840608ca5a8c6e704f12d3e2d58b4d87921cc25a5c761102622925a4c759100622925a3c275168b04e419e4b4390721a4c4224b41809a0e5a381c70309112cfe16e82a9167b0b1c59dc1af03562ce60cd8728966f102420684ca95f713dc57d4b358f521d243d188a4966720a4403875b11492cc60cd872c965f19b433485c10b62190c55e4b2d861a0cda595c2dd122e0d4a594c1390d5d0fb62818362844f140c2974225844e08941f68064964f01040c281e6964b079c0a981e49647) (ReplayFast.packedGroup 6 0x9bc13a87ab1a9a0c4435987271a9e1dd460588a50af212d433b4d4f9112349c6a74d4d8eae101c52d4d3d8822105419e812308b2139a4d4c5f70822105420b86930c0e1a241338d4c8537105420b829b106e24e44d487d89a430c1c43649a99a6e0aa41e983d5079619644d684790eea0334292888890b304fc35945258896111c292803507520e0214dc4c312ee194419885f70822105c33786a10c0e099c19883d3010a020c1ea83cb135220ac2b7856d0ac20a6c42c89850eea0aa444449a984ce23343d5828b0f221ff43ab8407067a2d7c09f812b19dd25de2a585f70822105c3f689770f2215bc2b48573052a20ac41788190c0e1a5434f869b106e209c41987910fda0f4c1ea83cb1a7a26a43e18c6510e21eac5368c750eea3484682c19f1a0935663fe8757080e32c452782ba9a43020c38c8801032208ca4d4c2e3135222f46904d3d8c5a1e443f680b7139635143e189a985c626a445e8d3c9a8b11ec27986270ffa1d5c2038c65199232c46338657149e0ae430d817901661b5269cc19d13512bf60bd8afd1a57030c15f49f3819a2b9a4bbc54b0fda25dc4f98826990305ec15f49f38fda17dc3fe87570826101c2088415082e115c22d8819009a27cc4198d37129602dc56480db02522b9c3e180bb018632043038695106e189457e8b251a06131c4e54afd8ffa1d5c20389cf1102305c23d848115f93206133828f03ce05ec3d549f3809a17dc20884170d36181c133828f0f56252c0f380b702f62b9c3e14977882217dc20b869f0c0e25dc41984990cd925de2a5869f051e1eac4f9883704ce244c2d2882b0ada206402681e702da05ec6a245f78b3625dc2fb8d390b7620cc6958c810c56195a6abc413082a105c3128627106e20bc3448c810c3a0b642a44d4f83521c626a5c6251a9d34e641589770a9634e42cd83d307aa352c53f8d43105e159c0bf88190826105c54e84f10a9206f45784d4382fe28fa4f9c415082e350a4bbcd390b36104c20b8d571056156c4bb89f3105e35642a084f10a2d27ce41589f31ab305b40c18d4591ca1f0a4f9ca3f105525de69c8d570b360f4c4bb85c31a8a33924bbc7ed1056156c2cd87ab02fe09bc51f882f12ee27ca6abc59b0b7635144194d558352065c38c4d49826e2cb269bc3d307aa10541e584170c6618b469b8a6c9a870c8c3444d399a720f4c2e18d4919c934e63c88d390f56166c1e983d51a9220cc58581cf1a8628fc4174d5384e622926a8c59b1225353e6a388369a731eac69c8d4a9a9b0c1c19a4d4b906635262cd8d4587a60f5420a83cb082e244c32b88370c6624e45364d418ade06946164d3987a60f545858d39105e166c6a28d409a8f18fc3468c809a8b0b7c15482c9117a0b1c01887189a8705b40c487c311570b7c4554d418f8634fe0c48a3e9a7b068c38c4d3b81de06ea69cc56913e534de49c88369a57244c41b4d21819e1c6265bc2e311792ee65dc825b196d23b61038d2b11da28d65078a3491db081c6958d21001e23b42d980129a6b21040c187c8937f07244df4d33846e08c42cd8d3182da145a697c4a5080934b6322889e92af06642e589569a4b16dc6924d2b801e23b4038806b002619344814d298b9a16e400947fb846e17143fd4d27832e2222692c5cb0025348e32686229a43283c11b4d1f86de12942224d1d86ee032c2244d1b8a52346601a835e9a2f199c1ff8668916322c41664075821e044c04e80749a2b0aac1644d13818a293a476c0eb0c9e294c4764d1194660af256dc6a715b523e618f88f8863b0c7417d4d0f86fe112a686c02f0895342e3258c329a1318241fa86029a0f06ac444421d853e0bc415c821d0cad3416037823a9a0719ec12786769a0301fc39d420f863a083c17e4a178c8e285a67fc5af0a5533f6102823099f7193c07582fe945716345154cf98b62199a67bc1830da933d60c18cf38c2a0ae2678c5a309021972677c62d18ce244c32c85a308f622925fdc2bf05722fec6584ced830205c43554ceb8b7a16bc58e49bf8566141c0c889be94c715745314ce9971231ba673c5e50c0533962e285b31639338e075811299c3082c2d985db0b31337e326858d0609295e0758a5699bb100c248866499b7166c2e1851719b306243da4815958220525aec35916b932b632586470c9229b240ac40d1029312e56f8c4a951b0d5c6564739881a2a32218c73908612a162068a84916f0b8445b4b5d881a2d724e9c2e113a522fe17088be98a70d5c6294bdf801e2f7a5a5c83516952d8e3b98b6294d715945354cbf85c232fa614c5c51851325614f8b84965f1a6c597415d854a0572644c571192930ce34a8c8892fb13fc4be437189fe0dc2532c03d14c929fe2e18a7e985f159c6174ae38b7630ca347cae30d1d2c1e2e18b0699af1a6c5434a618a0a2982539c7ab14e529b63ec8a6c98df19346374c138556304a3ffc3fd0ffd335657481148a9f20dc008854e99a7059c0eb4cd183460b2a667c0a500ad33362dc86669997123424b801299930da40c685188a9f20dc009873e845f13cc2a78516845701a401a8027045608bc17f80ad080a04140774cc788aa11441d74cc58636326615782da916f27740e7856b193222da5aec4af16b9330e158876e993318840e7856b193133062b8852892470dd42b8892291fb0dfc29788fd0a02))) (q (q (ReplayFast.packedGroup 6 0x23fc6a7833d04de17da6a7c60d0ac613fc44688fe85af1f0c16b87870f2604f43138d4f0f2d349623c8d138576239e05b844a85af0ad430888e705ae189c69a82b885af239c16b87c30c7e189c3f9883b027a1a3455584a71a49239e3e188e71aae20e40c18bbf0eee1a346894d578f860b5c31f86251aae1fa40268ad30bc21a0c25f8b0d11a6129c041876a961b16c45864d57827a353e6a38c4291cf1a342b0893c91b71a3455542d78f860ad416b87870f26189c46d813d0f2e116c22b84bf11ce353c2a58a61157a1a342f085c1084e180216bc2b508b6189c16b87f31076355c4208d350ffa355425380c10ef5355e09e845b06ea265c22442d78f86116c15a86110712115c25f88e71aae0b5c6ac883903061ff4253877701820af216bc63f0fe2060c3fe84a314f2179c282854905ae188a6acc13d1a9d355e2a58c430bc20b642a34d4f8c1e035c05b80c111d611243bc880d151d239e1c4845b06ea2ebc2b184490946129c5308b8a8f8718943cd86251a9e11643e18d2910951f0e312845912ce126444e8445106e02dc4298b830c461f0c27f88e69a9f18943fb883f027a353c22d8c9e9aab18440c182bc9a9f18943fb883f027a327c31289670712115c54a846b109a21140c187fc90ab276c34285e5010d10c642a84308dfb1bf44614d4d8806227a6a5c0110029351e18383369a8b17842a14d3d894629e269bc13d01b534a630686111801349640f877b060303044b442d38602178416985469a2718fc44f4a0393c6280c3c04ce189a2118c25b4ccb8c3a0684295859b1945327e5d588229923214c33084469773126c5d74045808a2ee2476c04511d928d60228a34916f011445b4c6b808a34a2631c0451a491fee02287fa989301146654bcd808a324249ac045126923f602288fc9717011463549d3808a274a595c045193d22fe02288be9173011445c487b808a21ea49ec04512790a0e0228282964b01145954011808a0042508c0451421004e022801293cf01144f34255808a09524edc04513b523ce02288f28f7b01143de4a0f808a283a48bc045122d2186022886090ef011443b4229808a08a2481c0451205096e022825a810f01140434855808a215257ec4ff0b7e23fa1b9c05306e6323255bc10b022a11bc07849dd80e208c45128031022926ce065837d0899269e0228a0100222b824bbc365089900a60cf81f100520094226482b8aca20aa41bc4450066111a419c04513b920be222844711aa2e2a415c4ff14d624bc0f9482783ce078c1208ac901b604a4592447188e2188a40cc37d08951ff630887fd088d2006282864d19c11ff605b82bc8fdb02ec35847d98306184415c47c38c220af23d5c59b0f231a6c33647578c4611142238033170517de58385bf0f65105e32688470f66141467043e3899a0f8c26744158efa12942498b1c8827129c24884a30ee910462e1866a880f141c1c4845b08ae2a542358ba887ab00d41c043d3872203621e5c0bb01861ac21d8c2df059d0d0e62085168537060c68842159a260afa0e2cc490389059e322866a810704c44d3404582ce105c20885f7008a1804302882f0536020c10a429b904e099c1478aa10fd9020e41388330f56101c3f6829506861e4457e87c30f22104c1e9808307aa10441e582a9059227cc05b844113661dd44b683b0842b104c20a845682cf01142fb8411082e1814300869b0d32209c20387ec808b25dc0b38833008a10442fb84170d32181c13383d307aa0f2c6a38837156e29b4042c6450ccd01160b38977008a20cc6a588270bee0f4c1ea83cb1a8e20dc04287c3042a29b4322829b02da19ac1e983d50796129c5df877485370f541e983cb1a96209c6a38837042a29b415786450bee0f4c041829b060e0bf417f880101de01bc11d840784ce2a8214dc3d301060f541e58335066e099c09b829a842b1ff43ab8407053e2ad44328871061a18e4176801d066a0cdc0578866810b20cc6a38837104e021458b87d8810b17dc04186450cce17ec6aa89a5046608ec0158800808b25dc0b388331a961eac02287c3104e04f43d585f707a602141ea84110796105c19e833704ce09bc18386070f221a3441b830d14da191415582fd05be22f410a4045904e152c3fe8757080e0f4c1ea84150796105c022882b03120ae415f88650c2a18645198a6d0a32169c2cf8939003e20dc5278701095e19ec5538273179901162a587fd0eae101c2b7856d0f2220640bd888104de263419a81e103ce04fc095824b008a293c3574167905e059a4d4c0c301ba006415f482f8826105422c845685371dd4119823b00de20020b3cd370a96059c3e18827053626a43c8856f0ad215cc415882f103213cc6648d451ab126a64bb81670f86209c3fe8757080e26a44178c630ada20ac658818305720afc462801f149d318e4138bbb103126a62a588270ffa1d5c20385610ace20ac40c8cb1030631046648a4f05711c660c18bfa896b183432c429b9a6e19620b3c29b12ee34dc1548827135217dc04183cb096a1e442b7857305be20ac69e88cb0f5606741658c63019e0164039871903da059c11a4c63833a020c06480590e32318c1194d3d8ade20ac14588cb0f5526a63128d570d2620da25ac827135220dc5af8d370cae19641f584790552209c3fe8757080e0f4c1ea83cb1a7a) (ReplayFast.packedGroup 6 0x21543418297097e18243018d09014a170c00881b903e1359e22a89389acb1a343344d5f89460eaa6a7c0eb0755347e3118ba5839e31e45d24cdb8826105266cc3651275332e6aa852c97172e0c522c62311d3140c1af45f5892a19a208bc625107e17d43128117108a20d440987610c1a18446af466188b6347a2fac625022e21140418967039e212c522861d080623a432086430cbe198442985690fc6153c225854307fa17d42f1886f19b22192522c625022e2114041862512ce359c4118559039e183c2b48cdb185619ac4e6c4a3084b12442a741178c4a259c27f8083039e2e942b2892f18f2188c449884b0a861644665836114d605ac296825d1aaa193c10b40838c4a020c3cd81170c4e1e5c21286950bc2246c4e6864b0c921e1455e89171ae60fec468c3f10c0d109604186250f36045c19186270f2e310c3cc4083822e020c468842506461a5c63d84bd11de191c2f5c49708b23124008836108ad109608b88d10646045c04188d10d2e31ec15a84bd11de11643448647148a111c0a38b8b097a1a5c22c8757084a17ac43b49cd8c8e35a24e4c969104526466aa8444884b115c2728425071523460418625132223443bf49918c222e12468c459114202dc4e6475788b2264238cc497088912d624c84590ead0eae00880130029020e1d584b50c9618fc31386110e321f6404188d11392317c646c0c116ef21c43ed49c9901a0ae2468c3ab096a18fc38c864b0fc232543be47d99aca211a041c3ab096a191c3248d550e3218fc0418d4f1391020e41e877d010600fc02688210ac6116c64647198c4e234438c87d910811c6646883ab096a1c645bb4d7182462eaa38cc1170e321f64626864b0c1a1f7440e8d7312861a542f0804d0cae0d943d7859b07360a3c6abc4190c0d31362af855b10392dde46883ab096a18fc62648d1875612d432486470c9618fc3138d5511a2211c6b987de91a30eac25a86470c92192c31f861d11a2355c4e4c6470c923554325861d022e0ad46b88d730faa1a545bb804d139135ce43888c9016e24026b8c54b0a5a14a42f085bd0b7e2d5c6b6c011036123466aa80f30fc22c7420a844b01961e944ab89430f6512d631384b511a235b46b2c83b18be1dea468c8d1096a0eac31381171ada2104191855b18ca1ec434a8c331ac935b66b683aa9adf108426548d1896a0eac313811711a235bc48d883a9adf189c62f89b392361dea468c3ab0c4e045c6b683230d2a230c34385dd097e234440f89b3016e355422584a5123d35561bf837b1a97004c1af49b38c220af44b4817b024621e43d848d186461a5434384bf08b62ebc2b689b310a912d61d584b5189a189c08b8d4b11a220ea6a5c117080e189c6a58d6f11a2045a6a5c117080e189c38c88410ef603046aa491f802621ce00887528e33247c08b44b58756189c08b8719096a189c08b8d4b10e635c26a5c6911ad620ec27f83231186188c34385e7056212fc6a54d718c4e35b46b7c81f17861dea6b6c91b022d35ae25185c711a535a62f388c290e71a4431282b506ea230c2dd8aab08b6177466e84a3104f2e2c22447198c4e101c25ac91b108d101e348889e8757189430883ab080e12d44398844896b1894425871912cd101e30788930806198442988450896060c2ad8a8e8757189441f8967106a204c3b081170662183c6b4884b18be1dfc1d588230abe01346b58845030631946648c69104d0eae312883f022e35a44258c5f0efe259c203845b0712355c2b38a95108a15142498d55075602dc25a4d6b89fe188c15782b10fc61cfc464837f019624026b4c625107e259c6b38823009a1a6c041889f0efd359e203845b0712188c54a82b1092220dc39f4d6590f621e248dc69512352a661bd85cb0a61297654c8448923f1a541c485e10ace247a4d9c2990866275a3e1c44d06ee0d7a16cc4a51365045e08b87c305b212f4313879708b21a4c2f08c210d12191c32489db157a10d452e4d638c4631b4323801294bb125c27242d9822e0b643fec4591a510b6631381170f861a4c16c8a5d108e210c22c85e1030630845df8647082a1ff216cc693097a297442384ff0ac2178434482d90a85297631f84990cd127262f08561139218041c1841907310b5e2f085670c01045e306861105ae045c3c787890e8e1e643c98a5d0f2a357e15d80c30176328e5fd8c371961297631387970e33184465141178c22045c38c88730fe11c6608b82d70c221c6443988388e33183409e8a5d189a2eac40e87550ff2205c38c4c4d8c2221cc4214a5d8c1a189c52e82b5108e34d43ae880b105a2fec42049b58ace26d252eca5d08b634a252ec84303063554617845b0182105462644b586ee113208bc62705ae1f0c3068611096a1fbc41d84ff1aba1f6c15d80c30176045c5a38ad5057205c452e44b58c4e1f0c30884b50fea1fcc651c2b9194605b42cd897c9abb192c6ad4d5786ea158c22d838907660eb468e8cce896b189c09e8d57096a2eac40f44b5827a355c27f8d5f08f212d44108d5d009a188c04186470829357e09e8bab1042317c6af862318da191c4e680b708960dfc1bd8d6180261c926afc77105621c941bf8c8e9abb1434158898d0f4a1ecc1bf81ad0bee14ba6adc2af0c45355e31383751aae211c22d8baf0892356623c80b71389355e286856309fe)) (q (ReplayFast.packedGroup 6 0x207272cc03d007614ea70cc2df058e0b2445e8e189caf16540b4850a9cab38ac16748b18b3605b44584e53840e31da115c3cf0455008e05f8022843b18cc10e4e518d3624f26d2c1991b49101e31f84068e1f2cdc387402386d2008a20ec40f08392d362048b4c96cb0d745b24cd591da3352338c60d0ce10dce2b583729acb18fc6b24e4f8c8a0bfa4b5c56112d52bf62b08afc92af140c4ab4d5f8932357a648cc91080517de28685f699cb170c6724ceb8b7633aa693c2ad1a4d00be1fe802e9c9b0a8c15d413382660cf2725c27b010d39260ec82df1c560aac1654e478b860212722c5890a1538be0938e2e9c87171c5394d6180223582720c6410c861dd24adc49d12b538fe2508e089c7b06a44d24b29824e2ca263fc35706ba1452021c04d03c9008e030818b0086008a141c573050631fc0e581ee98ff15cc1418c7f010d38ee0e381ee97c32f840f94e39893a1992430c69910c138de0b2836291af0d641ae853690c316ec43088d69c6b1d8c0d18742966306945984e2b9c5638ce0ce819303461ca2715c781035238aa6a9c26b1aa538c616f89369c5f04e435e48fb833623ea712ce250ef938b616f87989c57065c3964e29835a36c2713c5bf0c15389606487a49c4701342af81e69c43167432a4e1f87ca1342512ca250802284c70ec25d10dd386e3d68af585522bd41664e1980622b8270bc2a905be0b2270ac6690c8a29ba4bcc2a912f1384e1378a629c2309742f64d6f89522c52387c6b3150a1c3c6b74e0f849614e2706c5cd14f1382e037878a9c1319143344d53982e354a703c09301b53816527843b0c35380e0c1817b169d221648182911109017e02f80f89c0316e410582329bff14042954dfd895237ee2e6866a8033024400c8bf89bf3024406d4df78c6e12bc33d4df587ce0fac28e4df386ee1cfa6f8c64f0c9a373261fc5c11bc9114e2808452921f156448742158d7a1abc61f8214932715344c94d91896636426f7c09909a137b60d182ce9bd7103c206867c9bd309ec67e4de7949e05d415c4de58b620eaa6f1c8c50fe53786407862d1581377e2838ddd8566226a20ec5d70dfe1cf420e86b2815702ac3014ddb892235525a6c3e516990de61bc85309bb306b43c54dd7835a06641af4dd580fe1b9c13b48e3832e238a6e9c19b035e1d4a5a6cb4d0b59357e2488d5e9ba319143ed4859825621626e7cdab155e190c6e6cd55089500be01783809b970aac6e482cd09e205b428c4dc98556226a6e3c5b1157937162e480849b7f02546df4a77881e29da598c1af16610fe61fc80350891368643887e311da32043da4d9f8a02166269ec4911a79219e438886710c936766cf8c3d1b39367e5af8d9f066e368419e4b7b89e615445bd4dc386ea15b41d64dc187d2314a6dfc099099d36f663782289b771cd42ec4a11832228440f64db98d4e1b640e14db78326068c3c54867803a0a7c186863905da2cb443383348ce3184c3388538957f18e455f4db5907236ce0d7819b002936c62df8a0f047536be15782fd1b5b0b6c669c25919a536ae2dd866a9b5309cc19e4da78b8229ea6d2c5c9044d368e5d687dc96b7186c17682f109ea0c245ad81fe9b4309d45534d9f824a04cc3574d9d99da085261ec2a31879366e1888b96842b085415c4d9984de26126cbc26d0675365624884a31b1a364e311801100260d8a6c8c12b0999363e68186ff0ced36363208bca96d3141c5b448eb819a23aa5d2c0cf15c1259e31089671749219e05788669b170e1c1cb4d898c8e19240094d87814a18120e2c03b038936162db852e822f192408b491d8c8e24726c1c4550d15360632484bf0d1535fe1bf81ad0a5d35f620c839a983b15a460e4ab38c922aca055c0ab086d07360e680869af712fc52b4d7986fe1e2a6bbc01100261d026bac4931aa935a63d685b9075534a63238d549a3f2154651c60118db02ac3014c218c9235525b4c1d30a8928de52a8d5490cf04ac43349678aca24ba37ec57916d1045e25f868681071bf408b8967097a020c22c845707161a4c2b9842f0506139424689d68fb317842b487d88bd712342f547fd8ad217842a346fd8dfa045c0418569039e17843ecca3718411bf637e862510961ff408b46fd822e189437e885311391bf608b84b50c42126422c86230c23141c5d441b98d2218fc37e4117822e020c0dc832305c21a542cbc2950695114e2da852e873f18840e7854503ea31e20dcc11701060764307860d0c22189c0dc84530fd61f943a787ef0fe60e7c3f485970fe215646328cc905760ae432b865918ce02ec0bc847b0da9165e0e7856509fe3512229c1b90ca2189c08b80830c1a114c3ae883b101620b43ec8975018602ec65188410ade2cac3a981c70562140c0ca816b0a5a188c63685971aa92e8e3238a5488a7045c2f080830ad206e40e7854708a634a21cfc1cf08b60e242b58c2708ae151453084bf0d0218842838ae106e6004214bc447073e112a0dcc627022e020c15a82970fe61fd40e7863f089e15a42f08c2b16ae06e2227c56509fe24bc68f42978c4e045c3128611052e211c3468d691746234c42085c3089d35a63138611094e2e143bd444f90fa1ec214bc083022e15a42f082b5039e2d5c61585430a8e187427f81b9107a04f406b80b70182336c19b8447060e113c34541b98d1a) (ReplayFast.packedGroup 6 0xc40b682c31b6e1e2c0cd819702c21e843c580cd0ed602dc62489730fdd31263f88f290fea16947988479091a312479987cf0c66196a799c64d18ed3cc63f885a50f0e156c7968f2f86ca1472796c45908893cae1e783db0b9d3ca634c84990cda19a43218b0c9e4f032c3c54f25982e3022508c1c71421389e2b78e26924315a4490401781ae036c00b80c7016602c430d4a59827a13340908adf15da2962790c13d090a272c550824315da26b444184d115be048404c831893ab129c079813d0ca218943d487a30e92219c3cf86450cd629fc23080eb14ae12b426683e309161c7435686350cf60c1c4ea4aef8c8a2bba78cce2b11c9398e31681331816398c32b4e378b4a25022cac7f10f4205fc3c3410d819a0aa4164810d0b2a0aa431f866b1e3238dc2c486229c6f18fc1548e371b253c662ca863f0cd603344fe4e378552222406683cf1e3224ea5cdc889019a2e6a086c595055203340868e370a063c6e2258ba3184330843114e37821a16540668b359732112a086cc1105be16544f980cd0896111c22d802f1c6e3c6c0078d2707020f3c7928b351e4e3c9459a826f067a048c0864f1b8b2a033422582a91e4200d44444b358f661e0478d8f1f16693c9e3ca87851e461e62792c7f50f421f3c3f88f238b4a216a790c595019a201271bc595019a112c74c8d5d006a38da78fcc67182e1eba59ac7ad0f661e7c56c8b47090211ec56a8b349e373c6c41e8f1d0f652b861548ae09a3b116c68e4cd185520b7c6684f199e32346278ecb610f313c6e32c86330f3e1f7455bc5a50cb9165615484a511123c6424984a708f23c6c6c9862314aa165455b899f0f4a23243e94f1b88f203cc31586471db7196466d4ab7894a124c00886470552222401680cd093627cc3118595133e3b6c1548889006a0334224845b156d3c666c48a88956f033470b82a9111212942498011005a191c5e586230aea16242c78595133e2adc05380a90c093c5e498819b035e0d826f1cde30fe13c5646287dc9797191c5e54f13834a3c462b781f69e1f057c0b182da9e1b0aa416e82da9e1700c4016810a9df3060c0f341198232036a751ce2d059534060d2845916fe3a8c1c54c1188b23042518c3e70a291f662078d010bb117ae77d818717f9073622c84bd16fe2d9c2f58a3109ca0e2c21a81cd0fb1397e09e833d04e609ac4368c171cbe1abc18c8efb018621c272fc13d02423b5c1f184cd1df2030c05d847b1cbd3c262de860a9e0f012404d4dff833e01bc6828c2919c616cc0084ce38926338a6bac4491aea111a5efc5b71bfd0a260a7808105122f7a521c459148510c62b9842f08be126c2184e4b8ae606841ba8a0c8147028c72581ee9d473a8c2b88621118d3a2e6aa8e8a8ffb073c3fe4f05932e111a781c19503dd3c06252849307553bfe34688d29dfb1c043188c089df7293c77d4ef985722ff430a870108f61962467c0eb1aba3be446748db8c7e236a77dc2bb0176379a77cc5030b253bde23c8bae845f06241174b7f88b22dfa218c909086130de0c68c369deb05b44424e19855e3862779c76312f21d92510c3291441144e1c385129de300fc06c4eef822602740874a7f8b6229fa028c22b110900de028819f006d3bb61208334990f021c4798c869dd703b423b4e398b8238e2513c329055e289a774c5b116153b9e2d88d9294631a4c51843a98752182a772c7df12061ec2771c32905b5260e15482df13053b8646e873e931f170c4c748d591aa171c46f4edf8b821dd276ec2fd040a021c67d8ce5141e10b4115895494b3296425b4a278d0a19a45138d170cce161c6c9415d82de06fc0ae4edb829e2ada76cccfb1b2539de21682911ced3b5e08c80d69dab33ec0084ed3816e308a768ca0f0c0d3b3e60b8d53168a2292766c13d15bd3b2e23980ee9d93157c0214ec79296206a064c0c90e7d3b162d1865c9d871ed43d6864b14413b0632589029d7f37e419e4ebd958618b44184ebb96ca14620fdc2a503f624326d4caa7165236a275cc5bb0ccd3ab62508eac9d6f06a44544eb58b621dd2759c2df05053ac60488dd49d5f01bc11c4dbd822601c40358dbc9d5b1a64543429b8b362c1c2ad829a9d57061c15f4de79bce1aaa567cac30e262b3c6c74ea98306310428c4ea78ada23fa752c4cf07c61082751c3750ae206942968b810c3a140c5d24ea1906e11146a5c36f1a95015e1ba83b3075a029402b802517012d262d18b4881c318e407084b312160bb225ac9910a0612d274fcddf06c12646320864313213a763208d5e8dfb244c4e583eb08c61bf274dc53108c2355274cc2ab1111306e60d8bfc9d2f11ec7494d078552341a74ac9131396305c1f587029d2716a42d087069d23193452a4e8f855e0b7c4b84e8d8d761c242114e8b8b7a14a2744c0cf00292e2e222883717153a1e222883714893a1632786229d07193c6aa4e819cfa2ca273fc57909f214da73ecbfd1cf733b405d8a3c9cf3032c08a4e778b8a182a73ac0cb002939ce0db8035191d39c63a988ed0f6139be017844c9cdb033c3d24e6b819e1d0a734c445106e0d7a733c02f0229399641b80d09cc7168c5f345138a260e5a2aec55d06ce168c5f84e618722036a67fc50119fd04ce13a81329cbf05d442f4e5d8c9a193c4c84977816e25da61cc2b906ca30e272dc5530a9a)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c51789a50c8a3d4c06784911ca61d4a7b2c7f31e860aa416f89710ef63dcc0678753032624dc7b24f7385520b7c4b8877b1a2a3d966a487de9e8721247a18f6508063dc633386691a2e12442d8891e9ecb1fcc4238ee7021a1dea7a1c10d0ef61fcc34688471dcf3c8457b4e798326068c3a94dd3945e1ec46388dd3108131c62ad8c1081c30c540704c23859a28be0d481970ea5217647687530eaf01bc73c44b59cd21d5c25a88408eaf143444e80b71e5a1a6442e8c7118461d5a42ec699145e12e46a586410b622172758c31d02213a5e3248647123d393e27e87970ade187472785290a5639ce0ca8d189c9f18ac4464b558c9e193448f44fd8ca23054315865908f213f415c82bf053e02dc6f887de89fb194460a862b0cae166c30e816d0a5e13f474187de89fb194460a80830c56195c0b8817b0cb20fac286880b0eba0a7c4388b550c3615ec27e8d358e5e16aa5aac171030202cc2328b54982b211c420855b056a34d43158ea9057e305432c4e4d8b5e16f40084c6398c6089a439c8ed06520abc50d8cfb10e5382e32c8e970cad30462d2817f128128860978a2110763c8419b4a21825e26343d88c1108f219644e5862b0c66212451087de982321046ec8c11105a202c3ae813318ce302c70587df1c9a033c3a9812f040e0cdc731899f109139364d288dd03522012705c84118ce20b4405875d0c662b5432b85a315b22292608cc110ef53766420855b0f9234d415c82bf1d52241460ac0b71829313e416880b0eba0304097801912f60aec19e8ed7053e090c62780dc803304bc060897b05760cf4188830f05420afc00c80dc9a5720b4405875d1a561dec060812f12f60c4418789cb067a121c23f8d9d1d9e3ac406e4827891a209a695c80b0dfa0c343ef830f0936130c4e589131a5635e618687df061e20b4405875d17fa0afc5538b29016e022419e8df104e63b92695c3eb0b3603cc286882d0eba05b4695871b0e5e2ca4244833d078e08842d54d2b90161d7473e85eb0f2e1ec42b78a071d06221210ac30d0fbe0c3c18887e7010620b4405875d042a1dec695883b1472211c31689131396319c2d1870308c619dc2eb89070e6d34ae3ae880b105a0c4418782150ef60c343ef82af060e1f9c5fd88470c8a393c25380eb0cd630c47734bfb8c5a2db66588c3717f50856060812f042a2a4e06e8091067928e634c8d2c920f30dc5fe46c38276011c268809903cd042608487b9019a1b0c3d08d271e8622a21d4c44708960e9c1d446c38fea076408487b9019a241c51c87f10ab61b0a51cc1090f7203344e8c375173d241e48387e889930d941cd84c901b5241e3fa81d902121ee42af80cd0d86033454988a88d87086c3f885950b4a251c60a851c821328e448381090fe21b0c4768dd911da3c9c4e88d790895274625284931eca2742361c7ef0fea1f3c7af829f0c6623240c081710cae120423d80830e9e1fac3f287e70d62217c361857b0c3528e648387f50f421fbc0bd874f0fd61f944e7848108f60ae415f8c1705420a8c061885e920f267448381811a5526760b882a10571241e26181090fe21fd407989070f4205ec7af82bf016e26743f4855f147126761ba899c947305ec15c829d03b20ad417280830e9e1fac3f2804d1c46078c1388241037a2fe477181190fee272c5b68e94920f228405b8f2710e223b43e748a188b222823f3c0bb1c9904260c1855b0fea31647af87a111da3c9c0848e0b08f2129424987e70f16251c037859b147208da084c55b18b21e8447681831e4e39cc23c8109020a129424987e705f6251c12a89069ce731643d088ed0f16156c62c87a100de044c07588ed0a1a0ad40ec844b1ce60d941be89d10b362fc2705c8ed1c160452757c633053e020c4648c670cae0fac381850f17c7119430d49d191da1f9c757878a92c713fc4b1437986f21fd42b987f106ea14c40b681a518921ee422588f188f227421bcc7f106ea2f8c4788c49124634f4225417d8ae20de20b7c16f02fa217a7b7c083053e18e430d4cb9834e32e21cfc569073e261a7b6c3f3086d243607581131b7a01bc52945838492007448682ed0cf2160c0aa80af0019326e3238c9b0d09352e1bb8d4a9c731ebc46287b0925b126422f8c910d32217471c85b1125a004c0088f6b86be1112496c45f0d321264217892c9ed3190c320844b13fa00441c04f67803a2fe27b2c5cb0b6e29e27b1c5dd194d3d862f08ca6958f01245634e0d8b7238320fbc16d031222d40fb4f5f90ca1f3a7a1c1a90f152f8e3f888f1127b15b45f145578ada24f2021c557008537fe3d088b511da3d0c6ff878a9ebb188c741c64d1d0538863178e209eb70c3437e42d991da0b641e646fd8c5a18944dc86790dfa0cd27acc623055a39a27abc47b090218b46cd8625182e354c6c784c706793d562ac8bf69ea719142084f519cba188a73fc6570cb20fac73f8b4e9e9f23b403788049e9b0c54176811f0cf53d2e60b865d09021c027a4c29f10f93d1e105828f046d0c7643d8205063923de15488f69e8b129c0b349bd85b626f44ed4f4391da3c9a7a0c4991e593cfe253866c9e7b084417e4f3b8182129c3b54f398422164a124c31305d6092433c4f3795a6353279ac5691a8931266248beb0f713cc6018878a98d719b4334864318d53ca601880d09893) (ReplayFast.packedGroup 6 0x3c942cd85a50f620a2c3a9877b018216742d187e705760afc150818d10be11fc4e2475391da34143a94f259ba6195c4234f03896a1f24013883b1a5734ac77d4e719af21fcc6e98847004e20ec7388efb90923bd634981cc9ce3202c7ad4dd3804e20ec430c699004e20ec24c8dd3096a1f24013883b192a21943bd816d1d5a21847384ecf828e0d4a6bcc4b50f92009c41d8d79016e0304450877a9af312d43e482bb1af212d43e4829f0fbe0c6c767829506a13b3e25a87c9053e1f7c013883b197a21da6e9ce090fbd3406013883b199a256c6804d79804e1a7c41d4d019a0219a26b7c63f06461a443434c8f8c72160a60ac31b055e0bf25f8c19f1bd1247e4198348920730dc380487f82020c7210ac353069a0a3412d420f8a0601461588622808b0a7c4ec4027896a1f24416880b0eba01443f98215008a1e5c0c1820f0d36211c62c8c5b0f621dec14788650fbe009c2cd85fd10ba23b425284930ea6247c0378f46804f1d7402887f3041e12d43e48215008a1e5c0c1882d004e207c2ad869b108e2fc457d85170dfe13d46348a8c804f12d43e48215008a1e5c0c180510fe6083c34d88470ab621943ef882d10161d7462d877b18b21ec434a88490c5a143460a887f057a02dc013859b0b66171432a891f08f203ac18e810e804f12d43e48215008a1e5c02887f3041e060c416869b108e202c3ae8c5b0ef631643d888650fbe23b42868c151dca009c5b8487f91da12d43e487970306143430c85170b3622144818027836e009c43f420f896a1f2410a80450f2e060c10788650fbd2db62538dd3113d0a16237814310f6096c142446f869a2db41a9420f80a21fcc6bc846f0c9a0abc107446f80a21fcc2378c8f08de0b9c02887f314a2247c6b780450f2e08542ad850d096a1f244238c1518ca3b926bcc0510fe611bc0438c8f8532050c611c31b069d2db614c825a88df1dec5b6884900a21fcc63a88470c8a19a468b86670b62247c23781ba96db192c3bd8d791ee2211a45cc49114fd011602887f3096a1f2410a882d10161d74022869b0d2a211c424862d0fce2db2022c0510fe60b8414a835300a21fcc10a80450ef601443f982e1052a12d43e48c9519161f7a022c2e1096a1f2402288b90fbe3d243d846cd838e3c0a2fec87b063a08140818236842b01443f98841042a1dec7278847096a1f24416880b0eba308c23d85fd0b3616fc3d885eb1e9517f602887f3042a1dec4208e4f108e12d43e48c2308f6120423c87e7010620b4405875d0bfa1a54424862d12263aac3d88b4f0aee15e42bd857d195612b425984c7175e207c63e8e050d9a03a473c87df11da295c3a98d55191d39e614f82f08bfb01443f98841042a1dec7278847184611ec2408479096a1f243f38083105a202c3ae85fd109218b44898e79060e3aac3d88b4f10f215e42bd812310f632ac11e84b3175e207c63e8e05158e1aba702c0831c093aae2f58f249d1f030c7554e798c5a11ec2408479108212d43e48083105a202c3ae89b90cf2131c2bc8baf169e1c0440f8c7d1df517f63bd80510fe60c8c02885fd0fe5308e02887f31396196432e88491846166c34a85fd922e17f2727c4a70b761e4210ac841042a12d43e48d79108e16ec0428c950fbd35e625a8c5f0f91085602887f30d361a544238c751091014625a87c9105a202c3ae8051003221b410a89750ef6210405b8d79108e129c6e74d7980a212d43e4886d042a21043ae880b105a00643bd88670fbe272c4898e4f08f23d5c2cd8d791dea1ec2028c4b50f9220b4405875d109204f44ba8337067a030418382430ef601443ef8ad910ca39e44238e5f144f37e4439cdd51cfa1aba028c849096a1f24416880b0eba192c0288e5f144d014632582af05ce1ec47728e5310e623b451a85c5085a01443a94a27908e1a345134e79896a1f2431f868d094e2a1c5558e718f6206244204e538f6201bc738473d879e338c075802d00e91bfe318847b0ca910762eb873d095e12cc20e86ff0902134409d86b28bfb0d3c43d85e50c06181c34484ad083217f44fc84ce9ba72c5464d4dad8b362852567cc17159d3406247891e9937190c320891e984718cc31687df063e2122142c2850695300e06782ce978b0aa432282fd1c3236b25d1c83306a528861a5834d050a21da25aca2105ba0aa425a845b103e0b2405b80cf0ea622f44a58796896b2e8c067875314420b7415482c711b222ec78781650f62210419186230c56232c42386430c82247c2518953096a2f125d1cae7144128be2d28c02944328bc3f982a9021a1dec5d18c23108e28843cb82df1cf20b2c63dc0b7129d308e517866f184620ec496838b16fd2e8e5178c23107634045178c2310760aa463d8459174531ee3f98797145e04343bd8c2310760aa40678753025e263419b87b1060e1a4c4ab8c9b18f6247a5d1cba3088e11242468d54945f1fcc51780b7019a253c3bd4a2f984620ec517889d108d28be3f98849105a202c3ae8f5b0fbe374c3bd812f13960cf419b8c0b12260fac12183111d9e1ec451789a498471fcc4058f431846211c7738f5b0ef61f7c6e9ce991d1e374c3cb4c239eca1e5c3f98f430552394c3bd80cd094e308c3d8826f15e62ef43ef83070c8a33ec0b38a2b1862247a729cf430fe63d943cb813d055203cc4c68aad0f62)) (q (ReplayFast.packedGroup 6 0x15bc46d8d6b1abe24ac2ee8923015532363ac8803104a0062493c5c30516249c0b38d5f1c0231de0cf81910029249e4938c8d0eed249e2e184a71122059c32186410fb60eac14f89271851243641e8c770b86326c41f808304361d64401882500321ddc48688910b071f6c315829f10ca0c342c1887099371a3431f8c2e98ef31dc3d687591006209464d83f31ba219aa64dcc770eb2200c4128d5f094e19043bb8cb50d1a30ba63bc759100620942e08de518ee1ddc64d8cb5803220fa64dc68d0bc22aca63bc7ad0b7620e40c48c7710ca1f6a63bc5c11bca16ec510894f1cea24ec6718377005d243641e86451122129c4ad8dfd0b7239d448683aa824b0c2c09283369887267c5ac8d5c985f17842b48d1e98571b3464480148f2f3bc43cb4c1d84b60bfa4d3c34d06a60a644f344018802269a4f6c1d3103e27b416d499b8092266a129c34d04a624d25a2c20711da31da588c4a7113e2c4433643f387e609cc5a248578c66195c464821d08d23a4a1f9c29f057205d415d8ad91ece0c24135833485f30fcc1ff806f020a0a3c4ee823b10ae081417c82f70456021a570c37d1a5d12ce2598ac50999253e4a787a5183e2b824a7cc2b0ede253c60f8805143a3072615cc2b183e232460e4c2b88f2307c40280b710e23072613cc670fce316448286590cba0ae427e863102f233da570c73f06622f2c31f8ae0983f0cc460f8bcb184e0d8c1e683d707b2104c5568dc914d9309e402894f816e03344a78742983f1e941af89cb08f23cb44028a910029307639f83d9079a0f5c53683631ab92f2e3b786511796307443887d2983b1dbc3c583630e2a1bbc1aa8c1d0032357439f4c1d8ca20d7c1ec8cdb183a3cb400a4c1d8f1619444ba8bcb87b202dc0608cdb10092f1648b834e972715a40e7854496eb0b8c1a94b738c5a3aaa477c5e5064a1a22299c53311dd2db62998e1096d314cc5e24b598a66395a013cf61004d258e4b18026873f0e7c0134b579e2e009a490c921004d2d5679a802695fb14cc6f14ae39796009a547c5331c7129ae6a280268ffb1ff401348d591aa009a530ce9f004d18463088026948732d40134a418a6639124c4c989004d261e4c380269443377c0134a1f8a6636ba504cd95004d27ee6c6802691332264013496792ce009a4f0cc1d004d25ae4b58026923b247401342d785ae009a227c44f004d26d64da80269237246c01342d385a6009a4efcb69004d0dce1b98026937f14cc669497d95fa009a415c82b004d22de45b802690032004013495b937e009a498cc27004d237e5358026915f2dcc01342578a66095a450ca41004d21de46f802690c330bc013485d9856009a428c97d004d21266218026908f2b8c013484196ea009a1b8c371004d20ee5048026905b2d64013481f96ae009a405ca61004d1fce29989de8fbf278401347c993f6009a3d8c931004d07560ea80268393072401341d383a6009a1c4c389004d178e2f180268bcf179c01345db8bb6009a283c507004d073e0e780268ad315a401345658aca009a2b5c56b004d15d629985748ac7158c01345678ace009a0ebc53303ad15262a480268a8f151c01345438a86009a2a2c545004d15062a080268bc31784013450b8a66142a282c505004d13fe27f80268bdb14cc2f6438b8a660e2a3cbc851004d15862b080268ef70c7c50f475d835614046c2469d8276381a2c9ca3f0042145227ec0c3172512d609d84d088631a54343428582da2a3a13fc64b0d0a1a1c13f85931d960bea13fc2b31d960bfa0e6c27f19cd009e013883b096a0a1427e82e5039a218442341cd896a13f43f987c9004e20ec416880b0eba10c43bd81cd0d261a720e6c75d101620b425a87c909fa1fcc218877b004e20ec14282e5039a1a7600c8848886312d427e87f3050a0b942188f03108110c621887b10f2e1a743ef479781e612d43e48027105a202c3a9c29f1d5e0ae2218c4b50f9213f414282e5004e20ec46681890b4a21244a086930862156440f469d85ce009c41d849b050a12d427e82e504360a2c42e8753028a17145aa8ee489fb009c41d88a1115e051c3bd828510ee12d43e482e10f2e1a7442384fd096a1f240608c95057e1f7c0bd88f50f6122864508849004e20ec23c84991396211a457c02710761a7c457881f050a1164277841905c21e5c4ef804d01b225dc1cd48ef84c617b2450c323004e20ec34f88a111de21dc2f28c1e9143009c41d869f092e2282477c02710761a7c52148a19d2e23ba142c4b50f9234ac3cb882d10161d7414287f31cfa2d1c45087df15aa2b6435748a19a561e5c25a87c9004e20ec4ad82850fe628843bd8b6d057e02dc4504b6d896a1f240b6817b0f62394c6d84a21896a1f24060812f057e0cf40ee80dc850b12d43e4802710761a7c142877b192a1f7c18d8a20850b009c41d869f1a561e5c25a87c9050a1f7c4a187b1051e3b3a4adc4b51a561a744238dd90f2d1a763cb802710761a6425a87c912b61fcc34e8b6d0f621dec627c17b177d256e013883b0d3212d43e4895b0f623ab4627877a92b712d43e48027107605ec4a182bf0fbe030471f877a8d3b009c41d869d1a02256c64d4d2b896a1f24013883b1ba6211c6bc87f31ce234ac4204e719ba6211c013883b1ce218b477d4e719ce21f7c6e98847096a1f24416880b0eba) (ReplayFast.packedGroup 6 0x3bbc11441f383be31dc19881f303be0a2c47487c504ae20e407980ab104a200c614828912021d4c3ed490183be23b400a428983be01bc0658d050462163478083ab0eae338c14448e983be03344448eb712991eb64bc81de84af095c0f943019e02112a11cc20b0b6e08e212bc1df034215bc2df8a0d0a562cac47441f38eee07cc3e280c1152e035a0f9ca9703be06744cb83b083bf077c3e282570f5a1e4c0f98b55060107ce0f987db04ae26c43f780ab10063d6c41f47ad83e61f6c4d887ef03be1f143d68aef15e63232465c4ff1d4d07ce4d887ef0f5a232c0f98aef0f2507ce0ef87c5055624040f989bd107d07ce12b85691202077c3e28d2b107213fc0d2892f163e0b7c0f948cb83be1f1474c810d107e36cc465425793621fbc0ef87c501561eb412b87930aaa30445778839021a20fc57987db1b663a6212bc90103be1f1405587ad04ae20e42d288cd0cae20fc31987db055226f616f8ee284af077c3e289b1015619440d2856f19fe26f441f86a11492166c298825706ea0dec21b80810bda328a4dec56f03be1f140d281d9120233dc15482df137a2f82480c1df0f8a24043c98bcd038e3a22480c0ab0f5a26c43f78901193a20fc46688390c5a06f4137855519a6195c1ba856d0b362be42984bcd83be1f1464e883f179a0ec264ec90103be1f1405587ad1a3e34bc3c98cf710720aa416f85a5193a28fa697c9b10fde077c3e287ad021a2bba67bc1df19ee1f1268fc9b10fde077c3e287ad1d12033457781c70f25240605587ad120220e46388d1e9a5702ac46687ac9203240468fc1cf0f2524064d887ef03be1f143d6826f120220fc19e8d01821a2a5a480c1bd03be1f1405581d31d12334c1ba89011395334e4d887ef0f5a09bc764881a985b272c41f4c2b82da0a0a54dcae70f89084634a8d0b042209fa165c2a905ba0b2a4d8c1df0f8a26c454d879301561eb42d2883905520b746158cd30596140c05b8b1f1d8d30ae0ef87c5136202ac3d685a51b692a6e05587ad0b4a20e42cd81df0f8a15bc47d8d009363077c3e28c2b13622a6c14a856f05c61b3254dc1df0f8a26c4615819b0a062c7c40d82ad0f26013416e8a9a963f15b446349b19362232c41f41c9832607242b48c2c9493244c05549b19856077c3e28b1f0326347c0e381df0f8a0b8c14a81ed185a15cc4d88a4896ab141c0e48b54963f20e40ef87c518561eb43c98d4303a62c7a68fc2ad03260b8c1654d0183be1f140d2856f05c6334c310892f129930ae0ef87c51d120b746154cf791ee1e4a669ce8905953236086883e926f0b8c49b4c5783a605aa615c0ab0cae18cc68a87da979b02ac0ef87c50f5a06944668838919702ac31687ad119620e2467c5a5031215344a048c1855e3b8a408cc5711011bae14e81bd1dc50c5e23c865c83bf1eb418b81df0f25084643d87bc83bf077c3f7817b015631c441c888112860afc14e89050fb602dc0608479063637c43bb8a510896323417e837f04220f620efc17b104a200c3ac826f067a29c42f582bf1652034c12581de862f02ac3d6831718b220e218bc0ab0f5a020c41288030eb215bc2f586eb102220fc31689cb1226305c2d487011816118c23487771372340c10e83071b521fbc18b82e1052a04645e6803f118120462b787ad01562094401875918561fbc1f987db1022334c05b8ce7119e3232673c56f0b5e140467f8e730a51233e19488cf1b01334e3f382bb057e1854150816d030e195c3588cff0b363a6c749481181561d6440185eb104a1ddc54b80c110220cf411082be985715bc17082950d9a30ac65f808719720052615c2e1052a15bc6154cb5849e176264dc56109fe29aa646c3ab1aaa12942254c6b86ea112a544c5e10d0925361568014924f3a24224483d8ac23942055c0ab107a249c3f786410c860eac6af869b162902ae05587c5124e1fbc57389270fde02ac3e28e89055a2a24472492799361f6c4938c8d01561f1441e87ad019a3a243bb894d18d6128c6af84911ad22eda4a6caad1299326e05587c5107a249c3d682ab0c8a32347448b4509223d4a646c0ab0f8a249c70d4c3f8b762142493cc3f191a2a5c493898d0f253236055810d0f8930fe4938793043602ac3e2883d107e2bcc3ed864515de3a6406684a711221cf461f4aef952e2632557c5e10d0524c60e78930924f02ac3e282df01561f1445e80ab0f8a0c067448cd1002902ae41e80ab06021fbc24886430d3619a2180c301015620f43d687ef124e2abc3c9428185c2322c18d834d050224d2557caef0eee129c4e987db053e3d2415d8839016e2abc6e64aef81e632543ed86451a75249e49387ee9457357c75049278d36249a495ce65088d249e4a188810fb60a7418d80851c1228ac6af490d8ad21a6c14a85b10bb6180a180c83d01560c02028c50700a1160e05b893a86031fbc34d85c319ae3a74333429195de044a055c83d01560a442cd85c30b7620e452f8a0317ed0a463c980830eb2200c412890d04360a446ce8777094e22440b385828523243441f894d0c7e3bfc79f8d5f0eee177442a82910c0e10cc40d8a97060124363d6826f12861f6c44a864511221dda055c83d121a249c3d680ab0eee24ac3ac8803104a0fcc7a287da9257166c2dd8d3f107102ae49387ad018232340558bb5107102ae4a6883f0b76))) (q (q (ReplayFast.packedGroup 6 0x77c147814100ae08d4035802f036e112a11ac1df00f20504021811502163c04249880101e101e60ef828f00ae050402180ab10f6050c2f18ca9036e112c01782350b3601e45598913107d08d611d860707e214920dbc1df1e023db44fb414183e6015c05b88390f262efc0a087db0086077c0678e891826141c0cb820718ad050605b804303e61e4c02287c51d1203340db883f0bc2050434a87ef152e20b44b4881a836f02ac02287c50086200c7ad8bf0828301143e280cd03be3a240cb80430a0e033c4a685e10c4636242e289ef028206dc3038257046a080c04341b783be099c1478aff0fdd050621382d680f3077c2d985c50755015e02181df0b7e15844288dd710ed010e0f98793036e206c02680db00f21f140f987930086070441288030eb2015c74087ee80af1d6441280ab03e61e4c02b81b71036013402181c100f21f1422887770aaa189c1988695107e18b456286d1012e02541cd8ef906ca20e42c8853c80f3015c03c814104f328345734141815619443f78d010d4101e60db881b03e62eac3c94043836e206c0f98793009a15540f1816d00861f1415488e51112147c3f7404383e61e4c0db881b009a15540f1804303be086c41288030eb2252c06080bb19da1b4c06d809503b601e4136814083b702543728b2904f106de22d81f30f26076c41c81b706ca23140b681830f8a23943f78b1f11e106de0ed883903be154418081b7032e249a0dbc839147e166c05581f303be209440187590f8a219462d87db0eee23b473a81b710d623c2180c5510156077c41288030eb20c043e2886518b61f6c3bb88ed1cea11222a8c1f30f2605b40c187c5060323942248b1f0fdd076e0ef856d06ea2fd449b405783e61e4c02b85510602076c42a8b49126f077c2b6837508922de405b82bf0f8921560f9879308b62d22180c55103be0c043e281ab11ca1fbc683851f952e036a180c1f30f2615442aa8057037e0c0452e855103e61e4c2aa8057037e0c040de81df06fe2e0c22880d9002a1ddc05b81990a0628a46ba430183be11443bb851f0b221f6c47682af1cea3a44180459183be16fc432887102da02dc297844b0a023c0229ec9370fb5147e22d881b06ca0e6c21e84410a3e025c06d451f81561f9c20c837f1706077c2df88030eb2036406189b70e12283c211860b07ca147c4898f1b107d114606080d880af07cc3c9805708b6206c02685510aaa189c05581e302da010c13381df0b7e114406c80b70a7a14e42e8860708320e6c1b2852f0896187423c8683185914f602b845b103607cc3c9804d0aa2155406c80b703c605b4021826703be16fc278852f06ca0dfc21e839b1706106478d8623002a181c2c88b6d0bda098451d405783e61e4c2a885550a7a0e0c0ef85bf00ae206c026804304ce29741b2837f07361064305851f01b202dc5c1844713d6188c6948a9480af15b402b453d8aa2189c0ef85bf0a7a206c75384f10a7514f60f98793009a077c2a885bf0a7a010c1cc85d104ce355a2a8cb77103620e427981f30f261544055882510061d64313857514b61f140c18865154a33243ed859b0b4616745e681e703c6099c0df86030c161744634885f08c218c442a883f0cee118c61348558c96177442a842d07552f360f9879316ee2d26026881a94b72ddc0f98627179a206c3c988390aa202ac4128759009a2b9c3f78b49168e20fc3168c971226272c2d184790896296c1b283111d1a0e6a5e6c839179a1f1458f8bf1941a1fba5e6c0b7107207cc5f7879296ef07cc3c98839179a02dc5bb87ef163e2efe5f787c4963f07cc3c980ab03be20944018759019a3a243bb812f067a319c19b826d060e398c58f883f0fb6192c5164b77979a28345e680b710721f145df8b7697db003c0684bcd907223c457387c511e22efc3ed81f316321e4a5dfc1df051e07cc3c9831b06960d3c16e89b10f8a1ddc5a9c183177d23c622d80ab0fde07cc3c988f10f8a2d2441f80ab17fe272a5a4c1f30f26077c0868777152e0cf419b826d060e2c7c3ed8a490c9628b400a4b1f815607cc3c98c67181604cc31981251692195a478c183118a0d94478844c95f3060c62d4aef83be0b3c16481a912992816310837f089614bc23c8a04941b077c5068e889493033c71e4a0d832e23924dec20b0c9a305249bc1df126e3c0410585b7174e0a3c119493783be23b473a8f4f022a24040d6893692a30e0c2a2493790f60a3c67e486b83be00c4147806f0bfa045478582f903be042c7a38d4e84af027c12b47ad9866021a1fbc28710d5095e1fb8436814b027c052823512a207c20f9c2570eee07cc3ed87ad192a1f120f9c1f30fde077c4de87c5033a24da4dec257137a05340f987ef03be0b84143831b0696095c3bb809d0182283434a883e941b02ac0ef81f30fde0a1c489859b17da08ea4dec1f30fde077c143828903e60c6c3f7425783e61fbc12b87db137a077c476887b063a040c5f88014937b077c47687ef050e00540cf806f0eae08c41058f009363077c2fe831d0b8a16cc6a7425783e61fbc12b88be91d306842df856f04660974301425784ae1eb43e2425783e61fbc02288e90682095a474c0ab10b6077c0f987ef050e0a240ef81f30fde0a1c2cd8d0510f600540c88b5285130b841a442578156077c12b806b13cd095e50e81148453) (ReplayFast.packedGroup 6 0x248207bc83505ae1e3c07b82790bc20a7c3eb8d670ff903de56f8123081a102426582d70f1e20d407b877305b20c0676687ea85b309e42b48295080e1ef441d88310fae166c42d42d788161024169c55f009a0e6213dcebd106903de07b82ba84f3102c20482790c3209ec00a82d3102e154c1ca8365081a102469284ca85a709e427988290c2613c4753859b0b76195c418427b84f213cc41482b505a615b413d42d385a620d41c58b7e85a7020c13c8613158509e604182791052153412f427984f21e3c2b7808304be154c40b82d30cde3af415a8e5104f6002a169c56f056a09ec00a8ecd0fd620d400a840d08122cdc267847902461ef43eb887106ea239a13dc27b06ea117c38c427b86ea117c4928baf1772209a13cc0830aaa097e205840f0a6d095e56f8c4b0902301a11ac76d0f4623b42d98d0506a9086609e8adf15da0cf443682190cba19642688c4b184e18c41f285eb169d086609e8aed15be0cf44368243090211ec77e83c90bd61b9c0f9cdf904ed077e4768e68829f106c24084d08283345c33485b90849015e20f8f068017053c00a800b03e60ae40ef80b700ae1fd4630876b094e0ad46e787f10312060c3d08787082219043218b131c1a01c40a0811504f624d20a7c015001607cc15c80570fea31843b584a7029d07ce0ef80b700ae002c3fa801518c21dac2538619053e0adc3e786451b5622443f8859b161a336428d41df80ae002c3fa801518c21dac25382bb057e0a7c3e7814f8c8a3d4c6d587a103121fc2053ced71909002e00a800b014e1dfc055c0c112e9029e0058015014e31843b640a7802a21b41838057027a2bb456f800b014e2cb400c8769014a1d947a98a1b0825029609e833d10da090c6cd8adf15da0292053c77d101e0062005c015027a2b7c57680570016212c40780a71b3621b419e8243014b02946d440a780ae002c4258015027a2cb43f087b311da307c065806f19c62bb40558011014e11e426884cd029e3474410414f8aee2cb43f0880f01061ce420b830f192e154c19a8613188d029e105806f0eae053c05385b3046d02ae06580aa836f032c63780ab894a2062005c015027a0ad400584a701561ed47a984110b861904321854f067a099c0a040ab8016129c4098015027a2b7c57683f3066e25d43f18307016e19146e7866b186221142d8854f10fa0a7467d400b802a04f456f8aed165a002c0558d9b10da0cf418382431b5202943e8864518620abc4fd8ed88157129c00a813d165a0ad40558f531c2a104432086430cbe29b450781408017129c00a813d165a03cc02b82b5001602ac7a98e150822187432086430cbe29b40388141051617ec2ff87851d1610143ee836503063c520a0c071094e262c11b886f02c202040a78757179502ae4ea8014801704f40418adf15da26346cd886d067a090c1398da90d7a1b6c38280a506b2002c1ae83bb0786070c245853f0cea1332052c13d067a09cc56f8aed12ea030c60d4079939611ec2408d9b1aa5015e00a808300f204f419e826710da090c18380570ca202941ad835d07760f0c1e288131ede37844e5831112261f4414e84790b3602ac4c6827318b208843c48b33057e15bc05b844b165637c452240ab86ae0d643d188ed143233ec60f801100de341416c8ae112aa1e2422d8419035a31341ca87f8814b005403c813d15be2bb419e886d048602941888b73144d029600a8079027a2b7c5768e5f014a005403c813d15da2b7c19e886d0486289a052c01500f204f456f8aed10da0c1c02b830b0242397c3f184cf055e1ed44768a1b083233ec4a7854f00de1714570407980ae194435087f70fd600543f2862d0e9e3aac3d0865102121e1c3f389cb122611ec1f5859b00f205b46ff88b5011215dc63387f106f215bc7138a99014a10da044c903169d01e632881090f0e37fc7af40578ca21a8400a8c5f0ed61dfc3b6801513961dcc55087451b3611e4133886d061e2dcc3f38bfb12ea1d943bc80b710e60224602844b0ec60dd41bd84371c4d00560a080ab0ca201e40db86a1002a2a6a021c519072e13c41c185490be6151200ac0ab03e6015c0db81df00f21944350828f1072010c3c9882510061d640c18af910ca1ddc3ed88ed136220047808757002906de03c86950432206c0f9805714be20e43c981b705ca01343e2818316320ae40f186eb0fb508660ef8a0f071a08d43e280430ace17840f9805714be050441c82190c0a166c42089b509e2188469882cc8433077c0a08079071a08d43e288dd0086159c2f085f90866109c12b89b51016151c30e83ab04320e9c225846b13b61a2a10cc0430bc205040ef844708923c0423587ff0d1608dc479825f0431095e1d182d680f301e412b82790f8901e612b87c50156015c41c804303e61e4c0ef882510061d643f78079107e3d6c3ed8a491202319c37e8e630eed01e60a082570f8a2bbc055804300f2159c169829708f2009c46487da84af095c03c42d7873a112212bc38d046b07cc3c980571072060c52f80ab0eb225042d18c3b05720afc00f82a10546314a03cc1f300ae297c41c879303be086c41288030eb2206c03c87ef009a06dc3e28e7d1df209b40ed80da836f050457a81de80f3050403c877700ae20e40f9879316a62a6a03cc0790282015c02181b70bb63c04733844a836f)) (q (ReplayFast.packedGroup 6 0x183404186250f8220d408689ab16c500ce205840902c620a412f8817006615643e0869f06ca0e5212fc37304be1a8422d84450c42187413c84ef0a0a0e242b3847713d2364a12fc37302c620a412f840d88b618441c4886113d6352a1b9c37306ca058c41486e70f8210343c7840f8ab63aa2206c27905ae20c4206840f1956248441a46e782c620a410686e70ab2205c59b820d05ae20c423c84850ee603344d046e786e60d940b1882905ae20c4206840f0816102412f8cab072a20d434988168da7159c450437386e6205c01986a086e70dcc13c86a18d3e1f021b9c373106a1a4e2b385e11141058e34987c10066205c77b86930f82058c019881706ea09e42b184ff0a52166c16b88310caa18ac31141638066205c13c87b102c61c54019881706ea09e43d882d71062069c0d680310f1e1ea42258479139d1a4e349869f85ae20c4106840d0812132c23c84850ee603342254693881610241b2837506fe205c1b988350d260e541ba88170aa61a7a349c2ad0e290836106869308ba20d234fcae309fe308213dc56704f5015602a808684f710bc1bc84b9071221846a583ac841b083413d849d06e620d223bc46b08890dce16b8ebc84f7189424e8834841b09ec40b80330f8211642fd8693106a08345b38372841b192424684e11cd2111c1d18477055a0334076814b010e083447c427b84f611642fd842f06ea15b426f8925091a0dca349c2d70c4a3af213dc27b0c4e20a412fc54d09e6097a13dc4590bf609ec21784df091a21841b9427b88b217ec13d8625106a2d9c2f08ab306e509ee22c82d70bf62e34246837316ce09ea2fdc42b092e137a1d9c56306f22d5c1ba87b107660eb40d281af199d13be0198279102e0eae1c48c248747138405484de85af0eac20383ab0bf612e456b869305ae11141b283a3102e154c34f43a389de0e8c2d886648d3f102c20483948bf70eac56b86930bf60b5c13c87c109c2137c05488eb02951a4e22c83ab85ae09e43e083ab1d9a1fac65b871505ae09e43e08ecd0fd60eac0d188e487571e3c16b86270d260eac1e083bf077201f403d8077081a103c204825f0cee132c279883508f2236c59946938aaa0b5a1d5c2d70c26183412f4301885e182a16bc2d70f1e0eac41a863f0d1a178461786830b8216c425f837285af0c0416b881687570c0440b869f0c4a0eac349469f80660aa43e046938602205c312869300661f041668ac30c721f5c180881700661f045108ba48d332c940a489170d2f279c1a546938602205c349816d0ab218941d58ac30c2618e428b87d70b36059c3338479166e0f12349c3c100ee01f41dc83bf00f62ccc349883d0fd51a4e18083c100ee01f41dc83bf00f62ccc40b80330f82211c61f80350336253a2ffc6250ced0c062ff83010f8117fe2b385fb0fd617fc22d866f0712115c34980cf13be253a349cbc9088e130420345ff8bfe20d232fc6111eb117fe22d863f0712277c1548457101639a45d2846b1a9611222fdc40d0bf6102434d85ff0cd211e426545ff881a1024320864306e6132c23c8b148bf71a6c2fc85fb0c860dcc22f8b148bf719a468b848f06e517e634d85f38c8233e22c8c4070cd115460a48087122e178c30442498c7209222a4c6391e9914fe249873c8a7b00ec6dc4525894e2e6a28fc3cf1d15084618f821089df0de451544ed85c22e8a1d1c379074513ae34a88ee89d3124c52b44e78ade281a005c69b0015130e26186a0829b130c0a644ab898612aa21bc4c3086d130626184c0802b13b400a44e589ce0052271c4eb00291386274801489bf139400a44dd89de00520a4c149002912e625c8014891f123c00a448d891a005226cc4d90029116622c801489b7138c00a44d789be005226ac4e1002910d621a801489a7136c00a442f885e005225ec4d7002912ee26980148943137400a449f8976005224ec4bd0029126e26a8014885710ac00a4497892e005224cc49f0029117e24e801488bb1a4c00a4451893600520a2c145002910962508014882f1a7c00a4407893200521e2c69900290e9e34b8014828f051c00a437988be00521a1c7bd1a1621ea180c033102e09e4180882909fe158c208837886030e9c3f583010f1e2c643eb800b1a5a391c3b987a904de0c043c780830ab60eac1d387eb00160d0c0c181e1037a0f144c28d5e8687156c0c1834280171a3400543c58066205c13c83a70106159c1d585050b62101c535866500171a6400543a78066205c13c85670066205c13c83c50c8214142088829080e0e9a208c5b511fd101e24c801508f22cda1e2c08306f220a41d583a7094612441b943ab881a103c315863f0cee20d21d3c3010f1e156c0c183a7068719942cd8342874f020c180878f03060cc456e8cf315850de61808033102e09e415a84ff06e21ec41ba88ff06e624ec2e48643006201440d843718b8e0dc21b9c01300221c52180c2790066205c45b8373060200521b9c2790066205c2b5808306f22b0c3158639039e1f5c157838908ba0e6449489df0a0a1c541b98d92874719043218a2a87330e242a24379806624b440b40f78342258a019c0f7002a0b5c3c780331dea20d2019c0f7002a020c15a8ebd158618e43eb8a391e82227401980d081ef0b5c3c78083098603dc337800b052a3af46f58adf0d360c1c4fc42d989fe) (q (ReplayFast.packedGroup 6 0x297622c844c94a70afc4eecc17030e202a38ac715031a05e44ee4a3584e609ac34f49dd94ba297a4dec379128310bc26e410982121daa47ec6f90d41025e04b84cc90ab13fc295408d8d362152045c08b011a133a04bc097099521fe23c8cb3080d153e46c854e909f002c7234597801637120cec2e10d3606742cb45fd85c20a542fe875d882e0d2a2fec4170339023e06b808f01b1153e3a181a918050fd64a0859d057230ec5e78032863b06242d28f5485f30b840e78cc4819322ec064873f035e0b3a11cc28d00d208ea116c20b0b6e140411c82330a5e0a343ff410b937a042c147822d10fe0be42a7864f01d63ac4035806f14a6307217cc8ed00e21cfc01889dd004a08ec10283f5015a021a116c10b19aa0c7443d810301d6081451a854e8217042c1ff8a510a9d042e085828f0eb9042e18d82f905f608b408542f981d60be42a7410b851e17f408542f991da0be439f410b91da042c018873e8ebb23b4574823a8283100c0a08666830b061454041ab835608342e488fd0cd627343ae84431dc10a46427800b0f9a260c148879a909f213c2d884030ccd29ae43287e294bf195c30a86130c5e18c415d85150cba02f41f3871918a529762d1859d181630f40444a5b8ae2231a4f8c9e713e2021a526c1a519fd2916228877e9473105c5be498b8ad2262a515c6d51b75289e010801f057d28860c48c3a941b101c3324a0785621cfa175c29f05d60cd419b886510e21f9c11f81550f8a007435549f98d0a10d44ed49f7886a021a4f4c5dd1da1277e0a2808693ab346443b49b586121c024d8c52907e21802450c2dd1141264612d82fc84c314ac30182611385263e24f8aae931714142ed81cf0a85257e14a869692ab062c1b48518833b279c0a484ec81cb038c072880a8147067416f81cf0ad2028a4a6c30b172d24de24e8456926b17844f0492d9c3a08da1fec3fd0a2d24a61c489ea924f0de426f4903902e25ea480c625137123e60a4808691e7083455548f189161a9438b48ef8b4a28fa475c147069d229648b834a9143245c64543018ae60c0244ec49d0d0d226600e81710f5215f473c82eb023a02bc3544893810630dc28782a30c3602cc15d488b8e6e175a439c3eb0af21baa40bcc67102d08a632780eb0451117e247845f0771166627f85db19fe24942d7864d0b32058468c447388e61302437c42f0aa3105c2a8486b99fe332a433c48d1099217e1ba8baf124a216624b848d0a9d09ee1c4827b1849215e5698855841a3ae21fec4f102250a4642a87cd094e03346a68f37078a04f442b86410c86112c2a783fd0521215e4c7889090ab002c42a8d4d0efd2156060800b1902325414d80850fc5044e154862280eb01d45268112908312b41d5483f86d620f637986a0823726e419a833708c6046c13a87008da31aac34f408f811e1b42019c0331df901e60198078811300cc044483b80662be20edc03303b51d4e0198752907300cc5f948358066382a20ec033083920c60198872803300cc00c482d8066215a414c03317f5209e0198b7287e700cc1f941c580660712412c0331e95206e0198e7e903300cc55148178066398a0b7c03302dd202e019885e900700cc74a47ef80663a323f5c0331d751f6e0198be68faf00cc71747c580662ca23e0c0331aa51ef60198dd48f5300cc7014793806636723c8c03316c91e3e01988588eef00cc5ad46ed80661bb23b9c03310cd1d660198cee8e7b00cc658471980662a3238ac03318b51c4e0198c088e0f00cc5fc406580660192362c0330d891b4601986d08e0700cc553470180662292375c033169d1b9e0198702879300cc1e446a580661a92356c0330d591b5601987128d8300cc38346b380661aca35ec0330d811aee01986bc80ff00cc03f46af80661aea350c0330e011a7e01986ae8c2300cc36a460d8066257a18cc0330631148e019888a88ef048c06d440b885613721dfc1cf11310b5e0a489e684a31a6c5738ed3164907e60fc826903820c4c2ea8250841b190c320861d1aaa0b5c29785c7002600444a78a79041a239454f42d785ae19043218d550c8a05b420483bf09de102c3c288650f05102e32086431aaa10241df84a309de11dc20585230f2113be0cd83cc88ef0efc25186410c8635542258c49016e05b415f83bf0c82190c6aa8409112619143db8af30f3a36941e643bf8c82190c6aa84090816148c1df82d700262af44a7878b041a29ec34d866d0826101c591896c881719043218d550c3a143420543bf8c82190c6aa861d0a1a0efc205cb0b0a510efe32086431aaa18741df852f081215b43928645077e15b43ea861d0c82190c6aa852f0336004c3df84a3053e344a204c6430c8200c400883c18946112a1dfc6430c82171c33180130022264422d8724877329e41b9c0130022253a16bc6410c86355430e82d70a5e171c0098011129e1e2c4c0820d153d0b5e0d38195034a190432282d709462e842098c9516090b5e32086431aaa112c5f5876e84f303cc068420d8c82190c6aa861d0a1a2c2c294856f1c9e19043218d550c8a187415a85bb0a5e05b4106844b19ae00c45f681b084bf004c6b6420d8c861904209820d10ca29b2106cc6108bd058e24e8aae80fb11d4311407b8ade21d203bc2e30d22165a019c20d05ae20c41e083bf077201f403d80770066) (ReplayFast.packedGroup 6 0x1d2404187e7120e1c6c2ac87150c5a244c4e588290b4612242318d0313721f1475f870292e325c40214a5588b211123e4c0430f921ecc4b8c3990f4225c4520c00b1a5925c662287648f930fe43d783990f021e8402187a30e9215cc3f3890712e228243e4833515420c1c18787b50cc3192c33047c98f46099c121886d0dfa10bc3da845d0f91282637287a10e921f140f9833c92e3020c3f389070e6e319c1c6854d09e60f040c681790d4e1b644b885390ba209143e285d9067a244c41482670b3610bc3024245849e091419a49718386092c77648db8d4e1bdc36c88a3870a1aa629b853b049a070a1fcc7a100860e641fc863d0f661e042b789130b361aa430e8e830a511aa61cc82af07f2010c3d0863d0f66272c23c86a9102f116474346a98f42010c1fc83990c7a1ecc48989cb08f21d243d180190eca18b428682af010611ec4ba8873016e19dc2568a57146e112a31ec7a30e92002c69680190ec917de3f3853d054230621fcc7b507320fe42818d5c87f3010c1cc87b50f020ca41fc894f0f4114963da800b0b7635ac66e8a7287f315bc0d38b2b06fe1d9429885f718be117413f43c1857230ec5fb82a10546289c6e043998732010c3cf87a10f461d241e083f910ca05e411f8307061a1ed431f868d141a1a1c24f8a7e847f2b6414f82bb0176030c4bd82eb0c7a0cdc19a81390e0e1aa411f43f987320f04203879f00861e843d783f90f5e1e7c14f80830f461d2415d8865191e236c3da43f9841a0c1c18687b50d1a2834343849f15ad0f061cc80430f3e1e843d18749027a1dcc19e87b515b20cdc18383090c7e1d243de800b14ce36fa1ccc0430f3e0a7c3d187490f6618cc1cc87a707f20aec32c80b708f231ac1e087ae87f31e9c3cf83f90f5e28745d743f98f4632543a943c1857205e415d86590796120423d8f1f0d810e663cf863310ca0a7c15d80c10f461d2432c84790176030c05b83990ea61ebc3518d0f02a21ca21ccc0830cb2195c2cd816d0f021e8c3a48a5f08f61ebc351896302a613ec43985530a71010e3ce804311461e02021c3990f4e010c3d987a1078219bc570879d07f201343d187490a4a205c3b28e9902da388c19980da8a4b1ebc45c879d0eca2ce474c43f992f61d941fc8e9887830f043da44b58486013413a811906310f063d0879d021a1d9409783990f4e228c1e0404387321e9c3ce87a1096a18fc10686450c82190c3da879f14e60c3445184a30f5e15641548781009a25ec3b28adf019a05b44fe844b03c619b41b281bd151e010a25ac79d0552188c3d08399096a1ed43d389711482282429285030eca2ab43cf8b3915c5290615480b7019a2e943b28165025e2ab44b4879f1c621e02504c79d055228240b282cc94132d643d0879d0552290428583db0cd6129c3b28aad1e661e7a4b8c2a90c4613c402887df174a28243d7844b0ab20d9428c8dcb02da1e7c5568ade896b1e9c0868765025e265c0868765096a38ac0868765117304bc5d544b5825e0ec41e0cbab0f010e663d0879d096a25c41cc82c5117219043218d4b078229ca45cc79d073222e40b2811291731e743d084b512e20e64162816d11461e0445c87b50f8604f45748a551a3224ea52ac651055229fc448866b0eca11e42518a730aee2bbc52a87ae95df1e8c2ad847d09a22d341fe4ae9841a190432181b51a9610223e1c40706f21f0a45cc63f11710e663ce84b50732116c5744ae38c8a2b8a574ce6909461244539864105522b8e5d282cc87331e843ce82a9096a2b7c4b8845b07322b8c3da8c9111731a346b288b90ccd0e660e9850707312b8e3ce82a9155a1e7c322889b0a062d6416a82fc95bf22243b2467d885e137a338c5d503820c3c64b86710cf925c615489710eca04bc4cb82c88733159c1cc4a5b8a06296a25ac79d096a228e16f88bd15ba385a25ac7a10f661e743c084b50eca3b9c09788a30f3e2b8431983790f421e8c3a4849d08ae0e0c1c486270aaa195c19b833d06160c2413a8c0b0cb2206c35d84870b3a1b52451cee706f21e041548ade896b1e74154810d019a22240b68ae3019a116c45184b495c711441bc844695c31ecc3da862d0c4a1e843d187490f3e0c347ad8ad515b22d1c48989cb0cf219ec35d846307d6174c36a4adf95be219c5d78e91092e29ca56fc7af025e3b9c3d18749066e0c1c4818ec28cc31174544453f992a1e7a25ac45b088e124c20ec3890982115a1fccb3907f219843d380cd0a7e0aac0b687a30e921ebc2ac8459021a1ed431284b515be29cc4fe84a50896059c1b287b30a3a18b44dc86790b3a10745b58e2a95bf141469144b58c4a1e8c3a488c5147e0d941b3844b08f2129c3d9862d137219e42ce84b3095e1754380873909690fe659c8661019a0fe2330c45b0cc203340b688a39702228c5474661819a14fc330845b0712115c56f84c108a12b7e06684468cc3033429f82ab0cc22b8c5394add819e1ca256bc5b51c852b0e203882e8c130e9c3044ab3882e182647c83508a67105c2b784350c12182c2c38532954f00d465249bb85c2279c41989ba954724ec7954a9f8b461c0254dc42f09c92a5e0b68f2e85d3186430982ec847f08fc174861505dd2a56242865c951b3b5c18c45838b060afa540c2e51931297e32c85590902195c2ce83f511261c4a49bc459126d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32cc20f833988c6133a049c1210126133a04dc12b027e1aea045c6270ab220ec1ab836710de13cc72c83390b3e189c2ac84f31cb220ec1ab836710de0ce42e98a3f02ee022c382848b013604ac38e84cc813732cc72c85d30d661a7c39386db096e132c049c38f0d51022e3138e590db21c8443d84b70d76022c139813f083e024c04d487b8c4e04ac354838f099e1c76090833686731b5435683390e6a1c7413985d909163644380486f843614342d288cd0dfe3c7c51543398daa1ab436087350e3a1e3c2ec848b067232cc3ed483b827a20ea433c33510c7093c707483b89e6156428a8519104b088419e424b8496070a126c4f31cb22a2c29b824d150a17643ec873509621b523dac8250cae379c30a87b3830e0ae23d7cc6d086d1eae32086431a96112a3d3c19514b503c66a1878281db0b84076831b123d01d603a80f1071a129c34d8a7d019a1e9a078c07501e20e3434d87a7894e23cc3368f69113d03c603a804301e201141c0869b113d0e06322820d0fb903c605b84a7031215643d58d1080eb010c03a87b901e202dc79383810fe215640c48f490f9e1914448859b1a210e0628187a681e301d43dc84a7135e03c4005889e81e32c4c1fd800b0cd901d625380cd089603341c688a9006a01d444883fb0a4e0e0203ac035094e191432180f100e91e9e4388ddd0f9d1e8e32682b31e7914fe1b2853e8f431214431479f885e16045d7856d13ad1e761bb80cf08911e0645a85730c051d9634d840710de26f23aec62d122616742d182b91396224c2878be30d411d2622c84468b030de4433457f8b0215fa00dc36b003e006c06e425584aa0052394c1330cba319c6058a9e8dd718cc52f46d182522b9231ec4c70e02174c655456b9c4219542d186c087ab112c4fe83d5059914fe1268559121e1ce41cd8395009214d453244e38a060acc311443989fe158429643f9801623ca1a1c62f0c621a82190c91713fd0a6e25684e484b3157c5784253841a1f7a0b2c4171149057e129834a81db3054157887b04b22652021c04302ca1e740768f0d02ca1e740218ae711ca057c56e40ed82ca1e7402183230f6a0c6c3cf86390c4a0c1c4f986790cf6174425680ed05361ecc1ee89e7122e1a6c53f8b250152181a14dc1650f3a010c4f9876506361e7c19089ad11f2105c5924165868605943da8043060e0c6c3cf829f01061e8c3a4828190ca323c43841b1839e15ac4dd416580860ad40b287b3001606c414088bf0eca3184203837912550a060b287b3001606c414088f30ada0dd42518491124a29ca140c78102ca1ecc0d8838d0e921ebc501855b078106c600580430f4e06c43c082811406138c44f876501822f0c14d8a0c85030834727863d17861d920d8c00b00860a0445f853e82cb0d0c3da8043066218b44618165116a06c43d3804305c225643ae872900861e8c3a48c5f0eca274c065879f1192297c23c83f88363010c19888b505c2166c2b981b118be1d944e989590f3e1ca44328c8900a607dc3d741b1882e0c020b2c8c306861ed402187a30e921e040b287af140620ec43287650f3e294421c86d10f4e06c420ec45b08391b4631687a30e92297c021841711d6099c711443986861ed4461816514061e043d7859b123610e450487a68873166c48d8749071a0f020d8c417028e11444de41658b361e0432882b50f4225c421c856d06ea3a9c298816503622ecc5cf44398a1a166c48d862d01061e8c3a487a7071601343688ad70dd616ac230872f151e1e7c5048e9102da06046768d55149e10e4534852e95af0fa41f2839a8da318b4041857b0af214e433c8677037e070409084ad08ae11644a58ac7018602ec3684a8f9cf62192504c7a30e92013471181e3037e07044a580db018602ec35581da92e313fc2b088510a5205b44328f5d0f3d246e2af855b0aaa1e9c46587ae91870d0c48987b48f431ecc14e82b1055e1ca43cf837f1a4a232231ec4070d36227c704853f8a7e1d92292c69b0b21138e30e861f113621943cf43f9966a1eba1a1c3f906850e6647c84e28687010c3d08a7307321ecc29287af1aaa246c31e804306861d94191839911861eca48dc64b0c7b35cc3cf452587be0e643d980430d2a18f448d80270c3a1e7c4908781188214923d0c6950c8e315231ec4f307321ecc1ef87a10c9618f23d0c04307321ecc19187a10eca230e62f869511391e861ef8695151213cc3d983430c7b1e7c292c633053e020c3d187490576195c2ce861b01662194464846501110fe602186950646045a1ccc0430d2a18fc6b788c30bba12fc53f8a7309461992021c39900861e841fc879f0f461d244b8830b06122d1c73e869e87f31e841fc87af008628243d9800b0c7a14947b187b494130b9c3d080430732076415a82e501061e8c3a48971168e39f438587030f6a282422e813d1542312c13684b5106212042108c5094130abc77181bd004e329c2aa85d10a7213c46ae49718f461d243e4c337066a39f413681da8e2b2d1c38343f980860e643d0855b03061e8c3a48ea907820ae4513804d1c46293c13681db01b50e661cc87a100860fe43d787c90f4e25c43d987150f6a192c19487a30e92020c3f389070e6e319c2ac87811052282453387fd0bc2360a533c4f30a72311c1258334948f06f452381ce905309142ec47158f46) (ReplayFast.packedGroup 6 0x319c2798e59118a0afc15c8357144e0a840588a4f0d4e1cdc1e0882914ce21bc3eb8e6095ff191c2584af98ade33fa2e4cb3b0b9214ba571c5b91a7906a60d4894e858706a416188049547190457143fb809a0352147c3fb07fe1112021c28f008525564aa8042896312c402143918722010a10dc21b154501d610d8074944b2894021410b8216010a57aced100852bc66fd80428a9f153c021422d845a010a496c92d00852bbe6bf80428283050402142398472010a2cbc5970085213e42780428147028c02141ab8356010a108c21b042124d649a804295d33b040214a499492010a03dc07b00852b965a2804291d323a402143f787ee010a12fc21b04bd03de07b804294332864021495b92b6010a571cccd008507360e680429003200402148af915e010a4bec97d008527864f080428eaf1d5c0214215842a010a13fc21b04fd2846508804293d327a40214ae19c4e010a2cac21b0b292b7e76e8042806f00dc0214add9bd2010a568ce4700852b0e5ef804289cf139c0214aab9c96010a54fcdbd00852a666828042910b22140214a8f9bfa010a545ce2900852a1e54c804292d725ac02148ed91da010a539cd39008525fe4bf8042805300a40214a6999ca010a532cd270085296e6998042945b28b4021422b8456010a4abc95700850826104804294a730a40214a39974e010a43cc879008521d643a804294572e3c0214a2996f2010a50dcb710085283e66b8042938327040214a09941e010a501ca1b008523d647a804291bb237402148e191c2010a035c06b008501a603480428407080c021427d84fa010a105c20b008516e62dc80428b6f16dc02145cf8436173a037c06f0085081e1038042850f0a1c02141b5843606d2109c21b0425085e10d8216846f08dc021407180e2010a036c06d0085172e2e580428b9b173402141b3843606ca119c233008508ee11d80428b6716cc02145c58b8a010a2e1c5c3008517262e48042833f067c02141918322010a0cbc197008506a60d48042835b06b4021428b8516010a146c28d0085011e0238b0e93ff013412c81e50442195a4fcc5a91bce0d0a4f7c2a114a5238e471804293d3142451447ed853e0ae4438882d02ea061c3f647278e4e010a102c205008508c6118804283bf077c0214321882e12b4190867a8d2318fc3488684938f0d641ae853a83bf11440ef49bb9472010a4d8c42f0ada182a4d7cc63008526565d7882093273384267497980fe2d42147c5cd0d360a3c5128cd692e319bc20e4721897213820d8c1b10e41259e25c8eea8aa310bc2b38550913b0d3c16a835284ab127444e837904a925561eb808700d238a24a4c54d009624ae0c483c09237120444c490f8ac216f44d8483593de010a0b1c45d02c5158e0d7856312911e3e2d885c1077101e637e862d00f220d43c7833c8dfb18b464b830f0df923ae27f811291b30f1455548c382fe231245fc8d9008522ce5438042913f118c373488f95a2010a2dfc5bf008521ee447804290df189c4c94867878a2832423c4a31dfd20ee4238ddb11e520be20b89c683330664021482b802600441b047fb8a0e0d8a393c20d116506860d080428e43259c4c3471d88f21d2214dc12305351c163e385590f7d0e762038445093a1a3422b839d09bd11d617d847501dd1b8668180970d7519ce5be80428bb3073c415457f971229ea29ec28f008512c62ee89f9096112de2d88da6896316cc4f44391941e1fea1c7ccbb0ecd0db673b804286d3025c681870e867325e4021431d83b222f471a8c030e8506ee64a8da2837301f417081b913061f8c3e68291192a1dfa03ec2e1055e0c6c3228c1505b606ec18e8b910a0201f20ddc645182a0be45ac807c81db03045da407d855e19140dd80ed00fa03ba18ecad1055e0c6c0dd80ed140203ba126c7f110861de434d8b1084030d5c41e836c8257263419e833700960e341c589370255056e22c845682570c1c133804b071a04ac10089830f9a0c747a4815a84030c1c025838d119a0c340adc15b0fc2101c4cb874882b70e2c22c820102b6115c24d8f048403265c674415b88b2086c2868ac3055e115c25c80d7016e111c24b84bb08a22c747658cdf060a3ce4303412b8a1a1e6c22c88cd061a1e643c28407078a191441740938b3e169c36a408b8ab22552025c04b15ee0934135804b026e189c2ac898d10760da41b3835709e6022c0958d9b02420474267838f151614dc0498a3f0b3e1b5439a8cb4812705dc10f81c30a7a03e436c80b1016615fc36a408b8c4e1564279808b01260802095c4f30ab2189c72c883b06ae093413582730d3e1b6c0258137131a056c1b3812b0e01056e27985590c4e3964126827304d61acc393804b026e263441d8a8b0a720e3c0ad84cf0cea12da126c985009508061c785368097189c2ac804b04d613cc433412b8b3e28fc0bb81c28097189c2ac883b09e6012c29b83911a6d022e19c84d080cb12bc5e3404b90760da41b3835709e615643138e59011605fc5b7826f03c2298c29a81bf00960e4c12684cf0256026c3ec80650dc22bcc100408b811604f40adc83b066e024e31385590e0a0f1c2798e590bb21b6c04987d90cea19cc26684cf08ca0e3c30d8a8b02b61aa2049c6270ab213cc2588093099a133c2338465071e186c0ad8a8a8bb31cdc38185d88e0b)) (q (ReplayFast.packedGroup 6 0x1d84111879b13061f343f38c590686042c61b8a6a84470224425811f008a04f4098877f0fee05043e689f30fed050660688da823f02244258045023e2114130879b0ab605043fb82230f9a060c5fb82bf10ca169406087e302161dfa111c0450112212c08f82610f3605043fb88450246088c23c855b05ba26ec142c17f0b4a251a111c045023e09843cd81410fee105c422855b024626f4411804d044505060978141050a1dfa130c11f108a022442580450246260c3e685fd0fee04bc0a0877f10261d4c3f18c5911da1d5c39f411f90be09843fb811f0f360a541708b3713ce14cc2ec43fd863621e208fc0450246047c42f882304c21fdc20b83e3809a0b2e2af822284c3047c022812f0efe09843cd8285850a2952148c199135d0a163a480b7088203347348da10f99098608f8261032a09c622c8e6884c315bc022812f0efe2cac503811f15f209841f6852c84c3260c3e68d550e92205c05b864f12b9088e22c8a5509ba0d946be41ab852a0b843cb411f808a05043fb811f0f9a216428085af035614bc22182ca835706bc5754141825e291208fc45110b21dfc0608c95057e1f8c0b6822d15f22ce2044c04505221dfc098812f0d1e0982022c813008a1f344c1879b0112047c0d58141077a09c442582910efe120c11188450ab60f8c26884ad169a0f8420d8515104613cc1d5427183560504044848109a20f9432e41ab808a1f3408f81ab04e2212a0d5c57713061e6c2e181ab139a2114335855b09ea187c42982cd050a112a138c22318ce2112111c11f0b7e01143e689830f3605bc39f88dd10ea02dc2b689c882df033c577862112fd05060228089023e05040b787cd1026260c3cd80d71592036c05b804d104620643d084d10efe11e45328df3089505be40980450f9a047c0a083c90e62260c3cd8761109616b414881ab0efe21145c3855b15f626a4405414181120504606884a8283047c02287cd02822b4c06b80b711ba06a4454411f808a1f344c1879b07fa21144c687f7023e1dfc064c2dd0191047e02287cd13061e6c20e884b011212143d088831816305c32e83e502de09c413482231696047c07e416f8112107442580450f9a260c3cd84850cba1e841f28c171026302c35287090b360ff442287610e1615540b78823084215b41ba804702da14c20b7c9691c4602e40b7470b90a2232c0b68e231045107602287cd07fa211404489830f360a4442b8d990efd0ff602287cd0e1601143e683fd0b4a212c04489971046260c3cd817f083926a605c80d6883b116c5e48449083a196e1b288c487fb01143e689830f36196c4258d4302fe156c38589a90c860ff24d4c823083a0222385c98317561e6a32dc98318e21e6a044c0450f9a260c3cd8089131a1fdc20b865b11421f8a32dc0450f9a260c3cd826d10960224319870b108a169432d84790ab605fc28e872986ca2952044c089109609b61e2826188061642044c0450f9a022457388e5019e065c39f40898fee01143e689830f3602243bf833d04da2d1c605897b060e1c2c4228c6704c22b6476b87e3016e1d2450188588e1701143e689830f36217c64f426190261d8439484871695022602287cd08a203343a44045808a1c2c3cd8abb1096317c3bf87e704c21fdc4d48c0d10261d843da810b0fc6216c4648865090202242ce88451556204c3b08823029e221c60b8de70065221e2b7829509ce06842df896b06f62be450d8233086e2db43024261808a2aec42587e70e161e6c409876106620cf4436873d12ea130c1338845018615bc12b8aab09ce068457085bf06f60984443843684af305c6f3825695770114148877f01822aec4ba87f695770a443bf870b0f36325403e87e28e170114385884b05221dfc0608abb10ae2fbc4224abb867a09bc15d884f053e1f8a385c8130ec2317c60688db0fee0cf4436826d04ea39f45918a590d3e1c2c2408121096a2aea46dc7e718be1dfc409876111b6030c48d87e302161ed63da8c171bce27e4389491b853e216c31988c91236219246dc2bf10e205ec08587e284ef10ac7844045964a2ccc3fb804504ee211446d882319021e6c14a8b34967332043cd4b37852a15bc1708cbf15652cd615f816d12d203743cd803f05c23c42599c04510261d8419e83f304e609ac19b8b330ec20c62599cb251dad011646d88230ec201143fb833d066e2ca4592c0b701821dfc2288748808b09dc42285bf082e14f4022877f018221c415f87e302da0c6c43c88f9040a08ca015c02b01a10116228810b0fc601140a3841710f22c9403589e690cf166c4334b29848625a406e8ed700921ef2592c147022909de46d88230ab21164592818304ee1e6c2fe87f6964b30ec59282be84ef204c3b087e7186e1b940c481830ab20cf419b824304ee0264048839b01ba2c961b28b2491b7020c4098761071a217c422827b0a9a13cc3f383c1030605e40c688da964b02dc0608a450899217e2b6885e9647303414f8b1f8c66219443888c91236216a588ca99129d1cf63f3873c961f280c67d83728e7b241c1a1446f84b6052423743438e7a33c41a149c393861812533c57d1cf102ce05986be812b020c2a684f30129289e0c18179031a13cc2a680831cb20a8c52786a70dca1cdc36c8829012b0cd419b8c47012a30d2414ccb5049614e2058c0830a9a) (ReplayFast.packedGroup 6 0x3460c080b701a61dac06885010a061e6c3b38743036620dc4ba8458836711e44e28cda81a32bbc068879b0552255c6b1418181a606043b38b3b115106063b581b30ec61db43a281d70ed205c6432818102e22b5456c871483af1dac0d98763168e06cc2838307055e0ad43b58763004e1db43a282e51cfa1c0c3bf864b118226fc182820f1d96075c2f289388a0f1d143b6876b03661d8c06987c889df049c418421b855e192c47a8a2d05fe255407741b381a606842df856f09ce14ac1bf83ec81a71dac0d98a9101a61d9c3b581b311ee2d843b141b384361df40698767004e06cc12ac77f04fe117449b8459071610bc12a879e84ff187431586490c8e195c6aa87750b3614bc0d784ee83671dac10d877d01a61d9c01386270eda272c401847908c626e4186876908b239740d9421b841a101c46c41b38e92083c3cd40d38ed606cc10d827f08f2146c66d850701a61d8a28dc76b004e189c3b68745182e303432c89050cba184c15c85a904421b5419a833d10c6026a283c3d107b6140457c84ab02da219415c8769053a226a13fc1b30ed61db41fc877d182e09fa069c26f01a509fe5b08218843706cc3b580270eda1d142a585530ee20dd449287e7027a0cdc19e89750186095c3be8cdb07f106ce3b5876d0e8a06cc10d8335060e17ac09c87c50e060c2413f43f58bd61a7a0d9c76b0eda1d1419b833d03660c1c185831104ff1da43bf845d04fd086e3b5876d0e8a049c0d9c5eb146901fe3468a0c804f1dac03f876703660fd4013817b03121d8c3bc856509fe24bc3a140278ece1db443282b9057e1da430c80b70a0e1df4322853f0016009c3bf821b014a283210dc7790b3617042d8851b0eea0d9410d453f8ece21943b485070efa191415c829d0fbd141e15c861518b2195c3bc859b09fe158468d885088e70d9452e43f580fe1d9c23988650ed2141c1fa877900fe1d9c239865105720afc30a8905016e195c23c859b088e112c1b28c3b0ab615643b1877105160a5c1d483790ffa130a1fac07f0ece11cc432876909fe0fd43be82b9057e0a7448280b708f237c431145078e761df2239c5070ec605b43b5807f0ece1db43a2868f0ef211cc3b482eb0efe248430e870b0efa1cf43a944738eda1d143f38c370e6e06340bc873b0efa319c39e84730efe0ca43304473810618b437e89131396175c23986108a0f05b403f876703b21a3c40643f580fe165c3b340d382f632044c680d303cd06ce03f87670a7e1d8c39887690eda1d143d0816d03661cec0cc877d0ef20ae415f855b0782157461d8905016e0fd41b2847914b906ce3d0807f0ece14fc3b187310ed20acc28381b30ac2166428f8e8504bd1e863b5807f0ece14fc3b187310ed21e84538830703a62a023d0c07f0ece14fc3b187310ed20acc28387cc8e63250c58c88650ef205b4347c5bf10a114fe2b4876b00fe1d9c40f85d10a0e2e4c5aa877f001e020c3b6874505d61da44ad8a610efa01e440189cb0c5a11ce231867685d718e418682ea80ff1e843f1853f08e60ab4283876b0d1e01fc44d877c80ff1db43a28a71182e0c1c5b08b470cc21dfc40183bd00fd1a3e3b487f714e21df4186885b0efe16940e98c9b0ef114fe23982ad0a0e1e843b5819705be1d8c0e989e902d6081c3b487310efa336c2e188dd0216359433580b7078a1dfc315896f061a1ea43b8447388e63bcc34784730e76042c1e2876b0ed21a343bf830d0c721ea43b88625156a19ec33c8651115e1de43cd876d0e8a0aa416689fb02da336c12c853f08951cee2e186511002336c0b3468f8f421f8c3be84730ed61cc4524874280ff18b431286fd13960c443ed807f08c61cec2eb867688e71dac3cd87a105be1d8c13784730efa263415482cd02da388c09e877107661de42ad8e3688e70b7c3b1826f0f361fdc15582cd02da11cc183868e88e71e6c16f87630fee0aac166816d08e51a3e19d879b1c4604f43e1877088e70b7c3b187f719261a3c137879b1c461dc43e1847307551fde3b48a71060e0c34424877e8fc70b7c3b147cd840e315a3d4c625108219ea3d0c7a10a9d1cc63b4876d1eb61dfc42d859b15aa22bc2f0877918ce1ea419a82750f9a1cc422e89db086a2bd23e6c6330cb2216c1f5894d181a2d8a3d4c76d1eb61dfc319865910b60fac56a8745060e0c2c3988c0d180a1c023d0c31d0ec61dac538830705520b6c154876b03a60b243cdc0cf129d1d8659f87668e7f1dfc18f83a704fd1cc622e85e11512247432487750b8a10ac57a468f8c8a1a3a385c00b0b8630ba0d8c1b10bb11a3e3468aaf1aca199c68b846b1d6914ce0948700887f0b740b244219a861d8a20fc5ad07921cc220ec1ad03321d0a209c2070e85055e0ab87910d45098620f82591c4609044bc424f810612cc1308df7095e019412780970dd909863508a4f010612cc36a88150dc1088e6fb84af1a061bb20a0c47907a23b6a08fc659120a197431787a90571042e2e186670c82190c45980c9880e104c09884a3002600441b083b908f2133457384ad087e115a044cdbf12f1011602280891096047c09e81310fee1dfc085884504461e6c0a080c90f99088e0858845008a047c098877f027a1fdc044884b10261d844c187cd04461fb44e987e284472aac443410b808a047c098877f027a1fdc044884b1026))) (q (q (ReplayFast.packedGroup 6 0x9c42d876900f6017400b89130e7d009e3b68745004e1d9c3f380e70cb224143d989f881cf1d143b6807b00ba16a42d080270ece039c3b484790ca61b9c230846302ca11646008e5d053a282a0b2c017060e0c7c4dc877e8237105c237816481cf2194464882d043a061c0ba86e701ce1ac2013c07b01a6017400b876d04aa272c4018463004e0c1c21f40d381a61dfc31684ff03ca046c31182ad1cd61d0c0d78a0482371d9c08d818f03cb01ec02e81e50ece046c326864f1d061dd4113c49714a9079603d805d002e0ecc5738771002e26044cc876282371da403d805d10e2232405b871c81a7034c08d864b0c92191c3b48d551ae5046e4d9801681a7005c3b3827f136501ee04186250c4e1d9c3bf84ff04fe044a02ec07b0b7e01ec00b80d300ba1d8c143811b0466081404fc2870476139c2b787ff10f614ac04f869513850176069811b00f6005c0f2818100ba1d9c73589a483cb01ec2df418f89fe356a069c7690c66223403d801701a601743b040d381a61dc403d850d002e1d8c07b818f0ece0b8c2a7418f8aa61da4319876d0e8a21c4432885b11920a7c606801d07d6063c30686a30c36054c29c80b30af21ab20c7c01d10b618cc00380af031e299c36b871280bb1db43a2805d16461da20c0c227040e0acc7418991051a08ca02ec2b50236034c3b8807b009a005c116855f03b206040de81e504ce08ec119802b040e01743a14181855e005c11681d9133201743a1820714750176157831b001e2bbc1bf82390c3a112c200805c823701ec20e40d380f6107449e859b062e2eba03dcc0d0eda1d1403d8767012b1f9c74787b480f7005c16e88bb1cd62b9a013c625002e26e433d877d0c56149200bc07b0ef2034c3bf8095119a1df400b8027078a0604313811b0cf618ac2c8411b81a61dfc00b811b024601ec3bc8095119a1df41e2840703af12b422c84e08303005c3b5807b0ef2034c3bf8095119a1df4013830d0ed219140c0876710ce34fa0c0c76b00f61de4069877f012a23343be830d0ed2191400b8407004e059c2cd8e190841046e3b5807b0ef2034c3bf8095119a1df400b8407066e0c341e28e090ed1005e3b580d30efe025403d8779004e13cc2a68745009604f408d80170b26060413582731b36148c06d418195421daa00bc76b027a025403d8779004e012c2d3801700362094462401780f61de404a859f0b4e1d143b5802701a61dfc09e894909e6189c3b686f10dea1a943658637002d046e09e804b09e615340bf8a9d04de230c5de80470b4e006c379870281a7025403d877901a62adc3be863f0236166c346866682371dac03d8779012a046c013804b0ee213cc2a6851506ca116c54884488237034c04a807b0ef2009c55b818081a711e4069811b03ad06060c0877c83af075c23c807b0ef2009c279854d0e5214520ebc09500f61de401384f30a9a1dac3b6804b0a2e14540c583e706d620fc379871b182e122a0c0c93708b20e741c540d388ce118423c811b01a6195c3be40d38d1a034a08dc09500f61de42cd85a51dfe1df2069c8d30b623b7a04ac09501a61da452482a90a9e0b54209893e81a7025419c87630ed606043be80d3004e18b464b807b0ef2075c2d1859d0c4e1db43a2830d0236272a069c77f03021df403d877903ae16743b580d3012a009c3a283390ec6310c3b48b4715b22b543ec886f070624da0ebc0950ed606043be807b0ef2009c51f885b02da1da44d2879b040e075c4cf877e83af06043be807b0ef2009c279854d0a2a0d94069862d0caa11e452a41818b86034c08fc407078a19b2069c09501a61df408f876b0f36153c1608ef30302229c66d41818ed6047c05b896f0ee2034c3be818112a639020c0c0d30efa170c335411f8ed6034c09e80950efa009c03d87790a9a1db43a282a91de60b340b68a3f118a166c1f48365089611e466d84cd0d8615dc3208667023e1a343bf411f8ce22a12069c76d01a601ec3bc876b012a047c32983430d8e0ad401384f30c4e04f400b411f8ed60254013807b0ef228fc32b816d0c5618cc3b489a50f36348451640d380f6009c4e586590efe18cc6218768812b1d9c0eb80950e8a1db403d873d0ef1025603d87790ece075c6338181004e13cc2a6876d01a6025428a865d07ce1b9a04ac7670302075c069807b0ef21dac633802709e61534313876d0b461b9c36086d51396047c36f86e90e6a02c404a81791051034e069807b0ef2009c27986270c62196423c84650c360adc23988c483af1d9c3be876b0eda1d142e1884f00161da4175877f08063bfc03f8cdb1a42285a0c0c0b710e21da4069884f0ef9034e013807b0ef21dac3b682bf0576319c5138745054630dc37280950e061bf4068c7c5152501ee06985bf030202dc069876b004e189c068877f060a075c3b38b3b0f360aa4297852b06ca0dd422184410a961dc47ae8769061a01ec31c867b095a1d8c026896f12d20e6c091841909c9141e489862d0cf22404231887283af0c143bf8181016e034c3b5850d004e189c3b6874505d61da42cb877d122618b44e582bf02da075c295856f0ec50c163bf8181016e034c3b5850d004e189c3b687450a02140c3cd876705d606cc3b481670efa244c31689cb03ae1d8c27384411751075e1f58a3d0e361cbc2d583c70af2122433c8c050e05) (ReplayFast.packedGroup 6 0x1e240f1812f12f60cf406e8ed7048602443de41e38516005c11a888514a6193c1b94163853e1f4414e8357016e030415b801718762314114855910020dcc1b687f881a302c40418c590ca20aec15c8de1158203040b68183008a18cc00b87890fa20a2c11a8a5306e6127c27440b181620aec0b180a08163319c62c861505420a7c48286570b36168c06882bf01821b9c230846303c60114058845d0bc22824303842b195a12c41b941e3857e030c32b86fd12020c441f38b470ab61c1c01cc0390076078a1f3c2bf0182005c2cd8c5907ce1d1c3a6828b11da2c421f3c6fd057e030c3f389070e0e1f1475f40d18c2a195c48282a118ce31643f38183031a0adc55489070c22118423183e7008a1bf448080d10e050f9e30a86570306166c6338c590cde117451385e1126a2bfc504860708562af20b1c08318ce31643f380f3057213f422f862b0c2618b4318804508ce197437383e70a2a15340b1446782f2060c04185110c2239640b1445f98ce196432b85a30a1e2f8c373444188a223b40ef864b129e1d5c26d84d90d0d10fe3ad880705d6011203ac0c100ea005a10dc329043510c63d78600822b045400b44278b3e1612210c5bf0d1e21dc0cc8d18883b0b7420b86988827140c0cd88c686db0dbc1b6440393e6005a200c5b715dd0fde2f189f7105d0f764468850878b0dd449287b104be23fc2cd885b062e1eda1dbc4b909c90ebe4ea8854873b125400b436d894a01c45ca431d8c86044a18bc2af1d090c1608f88208603124c00b42ef838e2f82174c2e113e10b9e24b893285ab0aec160c0b701820a660548748851b1f9c15f80c31bcd09fe24e804484ab10d40a284dc8473294400b422d8c16181c2ba85e2843b12e449341fd84d20712078c0f10f8d008e15382a500461aaa0fdc63908c207ec33d84ad07ba037c17682e905de0a9c28a81fd0e31047e1e2811f091e190c2fa8e0912cd047e08f83c5043a0ee422f8b14843b0f142f94211878a1094459411f8422047c2a583c5080e23cc10e8765189a1e342ac8794843b15342aa87948423047c1e2840711e608742a9854d1dd2084440e421d878a101c08f854b121a1d9433685c1161615646b0411f823e245c1e285b10cda227447c84d70bbd084614a8300840713d42cf8516836b102c26e842f1ac1047e08f82030b820044009836106c62c2c2e185bb0b362e4c55e81b502fe239451982b9096d080e2e08b0b0b86166c48a8d4302da062455e8a7b05c60b1c30f852483d71f2c5e9879883d304243c341cd833e2b72066c0cd002d04363cc810d039a0b7415487871dce07964448016839b073471541d184b60bea0e6c0450e8e1e2403c81cc821b1e640e68ee70219073616e878683630c443e0418f926e01120c3c3750b020a420baca1d0e910436086801682cb263c02241479a06222a006c57d0019050620d8700822f16e41b940e7841a223a069c2e1036102a622880168143030400b409f83a2080c51d407b816e03344b4812f002d01561bc85511281010e0a3801680572c645d64027882e23e443c4017802e027c29e80430efe028403d8769004e1d8c01585fd05f20b84501891f198a072c0a685ed013a02a46a8823b03d21812015c07b0ed20c6c00b4027804e1de402a87670306005c2ad809f0a7a039c0698117089602dc688859b005608ea08bc0270ef201543b381830ab630e2069c01700aa027c03d876906363ca40698d190895039e04f807b0ed2005c18d8a03055e010c3bf80a10c5a28040a0877481a7081c5254055813e015400b409f814201ec3b480270ef2005c62c8767013e0c6c16e88e515ce3c3c01881b480f701ec050c0170efa1a6c05086670cd216c466d40a1802e1df434d86411c82336c58a409f813e005a03dc7450eda009c3bc80430efe01dc3b38017119a015203bc625053e1d7202ac2dd0a9d010e00b832300aa009c3bc80430ec6156c00b869515121a1427985d100ee189c29c8b210ecd01de0138779002e1a5454486850ba221bc1c18a17022e1dd43d6842d0532010c3b1880d154a23142cd8365108e182c3be857516f6116c1d780a110f1015600b8695142e045c3ba80430ec6187402a85e10da61dc448b8a13129602dc22589fd11a1015631f877d0c96005c34a8a17022e1dd40218763004e1de45bd85c500aa15d41b681cd010d01562e2853d144a254a021c0170d2a010c0b28771142e045c02a87748087005c14a807b0d2a059450b80d301ce1a0425f87ad0eea010c3b48077194217141b6806d03d608ea03bc211002d010e0138779002e010c7a4876700ee3c8c3be41658646005a073c0170d2a2d9c0138779086218fc32586490efa1da43ba8f23008501562b9845b1a96109c4848055076d010e173807b002e1a5401387790eda1d141fb80430ece1bac3be40d3804e1de400b876d0e8a1a443bd877d0ed21bac79183f70ecd027e171831c80f7127403d80170646009c27584310c12192c17082dd0ed21d9c406886480f7245c00b4027804e1df4046801680bb1a6c5064027802e01ec02e8027082e14f42df80d3034223a404f40d381a6009c2df807b00ba005c20b853d13621dc42a9850d0eda1d143b180e70ed218cc59f876710e2219442d829f0fce013456b889919da0f1c69a40e7802e105c18d887911f2081423a88f4804f)) (q (ReplayFast.packedGroup 6 0x26c3f3813d15da3034068897501861ed405b8aa110da03a45fe8c4b08f2048434781ad03322012090c0830fce026c068813d15da25d406180e905720a8435386d907961bec027850d181a1ed44368aa117fa312c30a865710e618644328243103614e40e1836d096a0e12074c09b0fce04f45768c0d01a225d406187b5009e05b434780e90c2613ec27c86ab0e2503a604d80830fce04f45768c0d01a225d406187b5009e05b43478aa10a1a03a413a80990d4613440a9853910e6195c317821881d3026c04187e7027a2bb460680d112ea030c3da804f02da1a3c550886d048608a408c81dd0bee086429c862f0af2195a04dc08301a2013c286809b05822aa415d8871057e185430c816d07ba154c074833d066a04e40938863046a0c62074c09b0106013c16082bb0c2a0afc0b683dd0aa6195c30c8aa901a2088462380e9027213ba074c2c10576185432b82bf04422aa404d8b29066d02863558a3481370b0422c809b009e028443887d51cba0aec14e8e868163127c02240a18136013c1bc884c813711e422880a11389013e074819f10fa18645da80b7009e047c622801708a206240588459089a0d9428c88c50ab209ec410404f81d2067c0588c45002e3d24027880f14821f42027c0e9033e21f41508bb5018604f457687e7066e0cf413782730312311404d89b70232048435a804f099e15641c98a20833f03a462280170eb6201c0cf87dd036e04f419e83370fce25d406182571482210a0dbc459188a005c228819f0fba06dc11580e9042209cc403875b072908ae074821104d609cc403875b0711084619a819f0fba201c3ad80e9188a005c2f584510eb60cf409c8703036f01145a1864b04aa321a0cfc8070eb60fcc074cc45002e06dc17b82110eb6201c421819f0fce08ac3ee8633053e2b64438817110ca232442d80c30d460fac0aa82f108d2122407486cf0e3d08ae22888ed047e1d020cfc1b704221d6c3378c45002e04f4436833d060e099c4ba80b705d61f7432588ed05021d04194816d033e0ae43ca829d096a2ba44cf8b0f103a10cc115432980de08c411d858d0b8a35da175c2110eb6201c09e833d10da090c4a68df904510a0624988ed19c634343a04211836e311410882f701621d7c4078975018604f419e833704861f9c3378281129a21940bc8c370e0e1c8c04c8992850304f419b830705ee02c40624211816206dc17b8c45002e114410887e111da1e9411fc75713be0cac2204211853e06dc17b80b1101e1d7c15d80c301762b6443281790d4e08fc18487d71d7e1c1a0dbcc45002e011419480b1050206dc10880b10ebe203c17541b7988a005c19480b10502114421f87e111da1e943ab81b711ea277a21fcc45065202c41408211002d0a060228017027a0cdc5968307018a129c140800b14dd031600b87e112ea23b450182af016e105454f87a5036e031417e4329808a311400b875b100e0ca409e8773067a1f74133828111da210c1b689130f2a166c54c87408653201c3ad8045188a005c228846710860db43ca843f0651119e03f843f07010ca63ee88ed0e8201bc3ab81cd13bd0bde31f807e85e704bc060833d12f60fcc139826b15190a06322807e81cb356c3ee40ab891a2c7203fc0e50922170c4488167002e02ac03f82f281cb03941b985cd0946002c33240e5909e039400b828105e7011464a87d10e9a0062140c5b901ca005c055807e822f0ca402240fb89462bc2072c891151e045a062c8ed0f4a06dc17b82f315be286476a40bd818a02f4405406181f603fc03080e482bf0b740af8f0c844b0a7c0418280827f0f4428f409b85720a8452786a70d7228d419e8335027e026c123822488bb189455f442388322bd2036c06d080a2a5c11d43f5851601a40cf823a87cf1a3402243e5897e01121dec69300890ed62f0804486530ca450143a5865201121cac5eb0e050e261c48336846b18b432b865907d60e5418887030d5e08a42f587170e560cf411a812f09110e5631686250cb20cdc2838389824e0fd21b6c6fd168e39f43e28703066d0b9e263889e81ab05b40ee80d505990b661f083e50a390ade22e8044848b154c1cd4235877a0f1c2d5422987ea20c2068c0d1058202c440380d103c61fe404183bb06ae0d6415d82bf0c2a05b41ee85530cfe235c4e38397072a0914488870d0845078e2c0837906ea10bc2b68dc3124a0b9c41541df88b2077a0d9c0830c660a7c56040d1810604f419e826710da3c8400b80b1100e0d741ab835b06b2194419881b30ff2034402284c31bc2244c4e58f6f053a166c23c87d11d22078c2a5856f072e01343c441e38c1610642678395095a154c52b8d5510ed06ce1ba856d175e274449280b703650346041813d067a099c43683070162201c068855f0aa60b643c440d186ae0d641cb8395009a10643c4856f01a2360430285af0b7a0dca068c5d111ae1782058c0830ca203441ac875106ae0d741e180b110da04f419e8267048631640f187f90ab22ca433f8c3b0a2a0adc6f08ac10ca629620f1c35d06ae020c22d81630a9a231446b89c70a2a3aa40b685d1037a166c3c485730c0a07c420c83a517ba133a0b1c45b0ace0eac1c484ad099e036c20c83b481a302c409e8aed0e7902c662c80b10ea2034430a829f120a195c3e884790b36058c15f816d0306) (q (ReplayFast.packedGroup 6 0xb22117c8430a9a156c2ac8799104212d4066822f027a13661bc84d78152111a25ac12f045f0cdc062c3070189078608f879903c202a20c7ce23104104ce23c811f0b36063c24684b10ebe203c6758a69108604cc11787f5015204bc13d83ff947e0cdc19e817703160c3c1888273043e1a7c07e80ff015e1aaa117c0a9091a12c4534811f07fe2c742c38133096a1e640f0c41d189e1f2a099c11f07fe12342588b1d0b12162c675884314d2166c099811f1042262c11781130f9504ce08f859b091a12c467580a9108620842ac8a69031e18943cc817f1a862bec54e86190c2621f43e5841d0fea09bc5af898d0266078456281c48137026c3c344b1831e166c23c8a14895716bc726882b00260d7c1d6429d853a0ba20c7c48d095617c42f7818f085e0adc1bc89d689570adc1ff844104aa091425844a9825e02a2236c2f306590bde47c82f70955063e15b83ff031e16bc254846d096309fc19582d5077111b6254846b08da12c2254c4c30769063e24683ff095216cc415818e8953047c1ff84a90b9d130e1c5818e897b0bac1b644ab882e12f425588f8898309fc19544bf9a8e0db225bc2f7010d12d62b9842f082e22b2258c2b7071107be2b481cf03dd12ae140832a89530adc2c585870881129e12a82451aed129616a836c8933187412a824510561502126c69b002208d41da80c985aa0cb2008c011023e1a6c5e0897080231a6c5e0869b049a0fbc08f80c90b8216c46b0882b0022004c3fd84a5100a02dc066813112d21262252c7fb0cc6044a064c69b049a0fbc333866d0c8203221f7ca7d0946124458284b70ccd018e2d3848300c60d9c1f7424d8d36047c328824d141e2a8c6308cda893f047c106883b0b76158446a85db0861093624f869b0ca20cc42008e0911e62c6c7a4824c893f318408f449997262af21e5c3cb0cd90e7e1708295073d0f3e2488461079e1efc24c87c70e0a2e3418b84f1093b1eec3a58459027a21b4188830f01ae2b1c05b86bb0896024c5ec44998c8a12446d5449583422a1c5618a7b0c9e139c1bf84e306bd003e158800f0ff600644ad889b087f23343e54299819a0a62197c207087e11ca16dc2b1038e003c16f8a2b03da0b6c02c8081065d122608f87f4821301ac00b40e980d6045204dc09b0fe2156c0c180e90e9e0f02074c09b0fe2060c2ad87e50e9e0ae4026899d0c320a8c77c82591992090456d409b8212125446587e9009a026c24480e90f9d122627f8aef01b202dc06080a91be2202424444958b3612543f885bf0137042404d44958ab6060c5fb410989321254084449998be12543fa413983060ae414f87cf057e0304084813902cd125600584950016047c25184911a7a2c4c58685db0a0a12643f8818305720a7431144998ac23a9c218449591e61fc42ad818317ee166c3364493891a111a247c23f074a0cb2244c4730f1511d60ef851488e7081c0db80eb0605011611f83a500890a3e1478b8c88df29d45718666884f0f2c2134469840e1e2a233c0eb021d11461d28a1e888309fc1c4443f8c3a05aa029c0530f15109e1ce8a78884b0e8c04344218b662bd20a6c281065903ce079814c829703cc255411181e6052a039c0f300e503be07980ee802f044400b410f821e005a0a2c145002d104621280168813126400b406b80d6005a037c06f002d032e06580168203040400b41438286005a200c4a7002d01c6038801687e7129400b43cb8952005a075c0eb002d041608280168207040c00b43a78cde130a197c66f065d0e5633784c0872719bc2f640458d1601121c4c68300890db63438044865b1a14022432b8d120112194c3a700890c962f38044864717a4022431f8656011217bc32500890bce196804485d70c7c02242d586460112140c5e5008909d62ee804484af1a5402242558c920112122c647008908fe3258044846b18fc02240c989220322115c4b30dc1023e554808e84530ac44f6421b9cb21b1210cc4f30b25055e1ae8156842315842cc41f38c76109a0c0c1990301077e1ab883e83bb13fc48741c38c5a19e204fc199013d06de1598ae4833f13fc2b1417d8ade29320b8c5010821054e01a84088273006479d406985162b8201bc069006d029632080a4824f14042004121819e3342068c1a702f903161548988814b16d46cf409b85823202027c9df002d006600c80a508a22954062809b01a2203c3af804f06f6048463783f30fc1048602780a50032114422c8b8a814b031400c80f301360344407875f009e04f4052833d07e6011413787e10f3225d405b8ce7082a112c6bd8d54818b006407980d10136048409e8337060e0314090813d067a013c04d80d1066e090c407875f10ca25340b8816d0f321ef43478aab09ce0264048882106ca0912090c09b01a200640ef81208033026c068880f0ebe013c00b8019008a049c64a821b0fc1049e04d80d10ebe203c00b801905e50346027811f01a20fe409e8479094e0cf400b80c101fe087c15f41218fc203a614f82d481a3083403f409b81361f9c09e8aed181a03444ba80c30f6a013c28685bf01d2152c0908555024e05b4351853102a22e62093c0e90242155404d87e7027a2bb460680d112ea030c3da8aa110da090c5fe86e503e50486074854b009e026c3f3813d15da3034068897501861ed421040e9809e) (ReplayFast.packedGroup 6 0x5740d188970f2908b6116848d092e35dc184830b094e188c2c78b4308810c2e116840713ea210a116c1a3045a1e541848ee71086026424884a31aee08d431185090f36385a116c1a31b3205720d1c15d03461e5411684a9131908b60ae81a30f2a03345b08748834703340d183b083db04f4436885b181a0cf4121830b0b4216a413987008347068c0c9874082bb057471981ed019a0c2416641ed82ba38cc16f83b1016e1e6c0e3812f05162ac40f6415d855205740d4c0cd11ba06a41664165810e2824116415d82ca1f741b48ee7025e0aa422c897b067a0c1c1338a0302ea18ac316862311ea28b4285815c82eb196432b84790b36238c734416586d23b9c22c879502ea059423c8aad00f609fc5a1867d10390596464836882bb0adc11f83b5100205940ae8d7685fb08fc18f82fc86d3210c04c81f987ce042a0ebc0eb1aee1d04105806f046d057641a80868297218400c85db07a21fc40a587f5023e16c400584310ad2026a0a5c7e50e9e01dc62c88010f9d01ce47c8123071a32fc5d58782805b08dc119802d00e504d6312830703ae26e2070c4b306d1018616984cb070e12bc47e401f87b60f440a584790aee106c2d8869b0a82093404287b70a9e14fc1ed83d10296106c12685b10d3602143db854f0a92150423c8577071a1f1c0bf874b0f7605740708d43118a169c00f813503f21c3a00fc47d00c2007c0ef454f87b60f440a5841b0c821a6c2a7454987b60f440a585b10a023a9c20d869b010a1edc2a086410aee15242a7c2d504ea0cb22a4c24d08f214fe09887bf0e961eec26884cd03f21ce220dc3db07a2052c2d884790aee1d2c3dd87b9026e14fc2808ea70f7e32cc26884cd083617cc1f3847d0e721f6c6cb45418d362a8a29fc3db07a2052c2d886410ca21ee404c83e70ccd14961bf8b83146d148e18380190a461f2a277ca3f09de2312291c2df0242320a28fce3305be0ec44ac879a8a3b15b41ba8a288a370ed41c440638836018a184c2a9061112a609e84a88a1f09d41dc430980320abc3db8309023e04f419b830d07ce0fba1bbc38510dd0c2600c8cc3055e00643e5850f0e961eec3db830915b2216c319865908f20fac28d89ad181a032c687844b0f8e0d941bb8c670f7e1c143808049195d146e00c87cb0f6e18cc32c847908b220da288c3b50659143e4bd833710da032c09180a91a1e20dc25ac44b06f212d2283c04d14c513a61da82570659136616a832906a10bf610282fc893b22f4736409d908602643af809d07821fd4170833a87ff01ac037825b0a0d0cee0b681798506208204ec0990fea02740c681790571063614f849c82f30274407875f108606341c687e702f21ac437d838701321fd415d80b701820cec4cd83ff093b0be43f043ff810609242a48706867702a422c80431cde045204ec083108613cc66480990fea203c3af809d0fc20a7c1248549057205e43838ac70bf90276170831b055e0ba465e8293156631840a183488133027404c81fb80321f2a07dc6191991026604e86250662026400c87050f8e1d2c3df80fb0b36170c3c783cf0f6e0c340fd40fb8f7e047c3a587bb076e04dc23e83ff01f635243db40fb823e1894198864501ca03ec23c849110fe133426883b9083615dc4008a850fb613cc623833a87ff1efc08f813708fa0cc44c6804b1a921e0c3db8645079e0abc4c58623077213c43fd84a3093a20da1dbc40110da0c340b387b6851f11641474335880219a2199c6670cda2f0432084a30771026608f809d003204f43e3809904332cb43db409980321d2c3dd813d071a0cc4322809901f6039423c8491080213444b883b908fa15342798577169a145410c83e103bd026609e8331066611e42518491080213444b883b908fa261457b83ff0aee02642d387da8667265c4d040e58b86059a04ec09d01ca21b408f43038896111c01784db022903be57b811e81cb039404e8303066604bc4cb8333060e0cd4154864505fa324c16681611a3224ec077433586660c343ea88b90f090cce18683330faa1e145dd811e86670334154840107aa059a181c303061f033470b430381ca0274186830706720b7c154898716d21f543ee812f0255039607282ad85be0c0a117c2ad045d0c0e45e879b1bda253a117c1930599039604e811f013a0cc407286410c860ee4251895281cb039422d865f125225c2072c0e5027a116c4cb850e81cb047c117845b0f3a2c5c1c087950fba304c0728bbd04ce09bc583811311c60d8a072c7dd060e0bf45ac80e4845f04f40b1409d866a208411783330f32210c1878379085e09ec3ce84f309b204bc556898d0fc2304c274811311ea2d640438a0914b60c0c04e850f0f36041c1db81b68a1f22a4224816d0cb5136606684d889af033426b4507945a1e92274c37918de125c48c401b8036147428c857b0b590c3e436813d10421d7c0b184f315920c4418786250d5e086c38486751d490cd6199879900f60ccc3cc8843009a384c55c88a886670ccc19a44b5805e045219ac33d066a0c343f0812f09690cce27488211086141c062833302560ce2283c33710da04bc14c44fb819a1d22274c1d909d204bc19e82671c5a048427cc57309d61e92277c5a7003513ae0c98e3a89d312d43f0830d08ba0cdc43684ad02460de40548a9a896b03340ec82ab1c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1f3c256823f055601141d281170c4628b428583b483a30d0c449885a820b03ac17f40b184da041405881d0842b2eb43db41d1820a0ca410a81d104fe0b54252832b04aa091458e81e1050210ac1cc4215820a0ca400681d10b4a085416a815f0f06062413f832b147e0ed210ac00d03a21694082832905aa09fc1958d430769074608282d503a2041419482d510f1082e021834e83df0914192832c83af125c205402b80561eda0e8c32911f20a042604015885e09fc1bc84df05ee00520e6c23f0979042617e8086820b0adc08282b7015209fc22c81090849020e04187e50f9e0a7c319845f10c9067642d87cf047e06744a38bdb02da0d943c580cb00de00dc56e8086836f0ed44f040bd981602f20dac255048a0dca0b2c11f0f95057615b810482af2b5438041558fa21d343804111890e3b12084c2810211041613f84590bf604141dc848d09c20e8c088414d8b8a0ee20a2cb530f71043e191846c81bf237445484d5028a0b0c06f410985e60caa082c24504ea110206fc3d502c9021611f819c80ab08fc0ce876e802f08fc18f814c801b0214421800d002e057462f87c6802f037c0ae87c7001a1e54627805502ba1f1c0428843001a005c1bc8807085e12d420b862d010627d426f84ad1226317423f88730ced015600b8085108605743e3800d100e1d6c40e805509521fc406089cb187a0aec243847f053e0a843ee82bf13ba0c6c0ec86a30512048c63e4055801a05743e38795189e1d6c403815d0f8e003400b87950f261fc406082bb053e105c3ee831b00a9005e00b84a90fe202c6170836905aa0ca417088f90396288c16b4017801a05743e38795189e1e5425a82d5065201541c68379085e0c2c00b80b1050209d447c8d77092e06d202ac00d02ba1f1c060881d12d2048c43c401786520214421853d0c0e12c42d985c50702137a006c00d02ba1f1c0428843100e1d6c00b882700aa037e2fe84b480ab005c006815d0f8e021442188070eb6209c006815d0f8e278c3ca84b50086105c05489bd00aa20744a1804d0fba0c6c58181e6802f0034042884302ba1f1c403875b002e12d416a82e10fda1f7401accbd010e050c1498348802f005c0ae87c7010a210c00688070eb61e544f189cf09020a3460b8032802f12d419482d5083500360ae87c70032021442180350c5a1fc400b815d0f8e020c403875b001a037c3ee829f020a0d141a38143010e08f415c8659057630340b68481003a02ec48d885b0f2a17dc0ab887303de0a0c72d8538820b05743e380df0fba0a7c4ec80851086005c3f8803501be1f74082847b08f205743e3829f100e1d6c08a806b13ce0a2458f8794820b02144e5884281bf00343f8815d020a0d041a3814301be021a082c7f10a7a042406587410566081c239864f020a1714038823682131fc41b681050602119a082c53d1aee193410585b3036e08dc0eb806b03a10406326820b182900363f8801702ba1f1c0428843100e1d6c00687dd053e0aec606834d05c2246c3ca400d8fe200340a180870a7a057412d80df840a0bec0758103072207344e08740801b021442180350c5a05743e38083100e1d6c08087dd053e0ae44e582bb08f202dc05d80c30492244c08780df001a0bc2080c0350fe20214421821505ea042412d833f08f20c041f98d7700d6082c6d68236806b1fc412b87f10202050c043853d010a210c0ae87c7006a1f7414f82b902da216c2cd823b046601c412e84a701910406042884302ba1f1c01a87dd0c660a7c403875b0572196415d801d08f202dc05d810f01be216c17682f1048e00360aa800c806b1fc411f82eb145a0bd40a1853d010e081417d8105020604043a0844b006a08c217ac8790fe1005e0ae87c70032005c20b87f085130a1c144410984b6102417a8108802f05743e380190fe2010c43c87f10086005c3ee80a902ba1f1c14f89e700d6276408a40178fe2010c00b80a90812096c43c440980d6042408a80eb019606dc3a040178086193c3268d7700e2102400b82f510f112d63f884a982ba00643e3408582ba1f1c04280190fe10e060588d76810b1a6c042419d856611ca042c15d0f8e0674630808505c213b40a1895e833b0674042c15d0f8e1e5404289e305720a7c1c08c4f0669021604285b90b9a2f046bb4085976e02121e5c06b010d02160ae87c7010a1f7414f82511aee2e141e542d784fe1292128c6430ccd08b605884a4834719cc16b822c82171a6c085415d8346210c0ae82510fe1068e0ae87f105ba068a20dc04317890f6e06684d7015212d21e8c08702860d3a1b6c3f300e20452063c003000e031a181c0cd09ae02a41bc8302811f2b2c04741a382ba1fc40d1841702ba1fc4472815d0fe20db401883d105aa3c3c3a043d186da31d4066436d82ba2b9c3f840558aaa01546264369906613620d1c36d06d2068c0ae87f113ce31d40a189a686db057445287f086d305743f8815f85aa057a1a6c673028614f434b427d8286021a116c34b069a09f447c41a382ba10743f8415d82ba08b40d1836904fe0f947738843046a3ba41f3866486d305740d1812f045a0da43a48ee7108608d41f384be86d331ec0d1430b96860db42fd84a682bb068c04c8ee7025e0c2c116815d100e1d6c22c87491cd202dc0c98eb3171a272c19e83df08fe25ec76b87c08617) (ReplayFast.packedGroup 6 0x5e00d825701aa02c40108485002e2324064c8830f6e12b40e640218162005c010801b04ae14f416a834f0246050c043828101920cac12a8245095a29ec26785c50845011635e86be802f03ac010801b008a02c406a800d0042005c00d40ef82060bea00bc0ef0306219429e811d0246050c1a2808705aa005c140832b019212b412a8245099a2eac536847912a61f52077c25701de03f408e8143010e0a04170848f0f09047629e825705aa0d3a07ec1b3035103be1708746808b095c29e804481ab006c05080fd01de003407e801b01aa095c3e5818305aa047471182671ae20d3a08ec7cb0306156c08bc75f0781035600d82570036008406a80fd8042006c34d82350b86199a077c7cb01d7318405840d58f320a1c170804480430354077800d01d600842ad817f1c6e1f2a010c0ef0f06008407e801a81ff126406440fd85aa0e7a077c0eb001a008400d80fd0ab631947a480ef0fc103f6075800d0042006c0c480fd18ca1e640c682b881fb0ed412b854b0ab203e430e8499077a342414a878c81f30ed412b80c881df08fc17584e881d70084126801a8043008406ac0a10035031609087a48143095c0af404586960d4c0a184b68043006c058800d004202843e588ef008a3c8c0bf87b70f0602be175803585c200d2050c8cf1e921f840768055922e005a010c01b00aa0084042c69b07dd008600d8331001a05fc313854d09e6008202ac01b00aa003203ac60304a201d202ac05503721e0a03ac27514f50156313854d09e60cc40c48021857e396403a83c0802f095c175801707a1006e00d800d00420154058804500971fd41f3823504d901162d28a9480370214058804500aa008400d800d014202bc02580c515ed02be773882081430214058800d00aa008409b823507ce02bc02580a10eaa0cf419b859b0442199427784790de6312a057c3e7046a0154288830701dd028602580a0810b02c4006804500aa008400d80af0ae602141c6813701aa03aa057c573071a04dc11a83e7015e028419e859b04ce094433286030946143a057c573010b0ed4521879b0109028609b84f30a9a189c51f833d066e062c10f826b04e6028423c84831cb214541b583650de2112c35780b7023a03e2050c6270a9a13cc09b8337147e05dc0c5821f01fa03fc72c8c7f023a02bc05040458042006c058800d022e01140fd411787ce00641f7410989e62f9428a409185be385c45588bd1e61015602a823507ce0cd202ac021003602c40068055012204f4075c523066d0246048804481ab15342d288ef0cae19740c586310c5e12040ef8a2e8123033409083b10326253a042c45b0da6103422440458b4a01141c6808509e6153447786570cba062c318862f090211d2042c3b51262011600c813d0f7e04ac02240558036008400687f518b21ee40668db70761008600d81d901620034010823500aa07e42e183e7036e13cc04281370a9a189c5688665042a11e419b833d1cb204941218def0f7902161f3823501a901560108ad3046a11ba029caa70895012621389a2806f012438040218036008400c803706721f2a01bc021016204f400c801b03b2003477383390e961eec02284f30a9a189c01b87b715420cdc6338c0d06862b6462386c70db633c436a87010e6a024441480c701b900de1848019047e021408480eb048e045c53d805506fa00da022cee7003215a41da898b039e290c2a38247008a1efc0298296808b0e0c00c87bb0e9604f42ac814f133601143db833718ce303456c89b4808b1154022405387e60c041b94021803602c400683390fea1ee462f81d1004215342ac88010fd2014c036c3f306020ee2010c7b918be22d403687e9004211e4029c23f022e0abc075810914f2352c03585c5172900863f4823f0042166c08b82af01d6042453c8d4b00d60fcc5ca40218f7238843f480530ae608fc45a86ff17b6251c010816d03ee077c0f883df05a2045c07583b880a70214029406d8f72317c11f87e50e9e067423c827f022e0abc075810914f21714216806c84ff194c52f419d8f72317c042823f033a166c08b82af01d6042453c83f5079908be117878a83a31fd43f2874f0f9e06a631981d110c9006e00d823503520f9c118cbc10cce345c6e341a9803602c400681a916c208c2136c66717822c3209cc17f0ab604e42cd8bf684632b4c11a86670cd2166c5868d4308d6146a0d4c01b016200340d4801903f2041611a85c307ce0944332810501a906a60fc85c302721ee20abcbab0fd10416251801f14f503ae1d2810481ab199c334839d14fd006e058801b0f0e1e6400c83090f0604341648ee70199006e05880eb0fea08c46cc823101d61fd400c87cb016200342ad813d170e0c24407875f02ae1f84092833d168e2b5434f86b301aa1bcc39981a91756006c2418e1e8353156c56a81250d7625145198afb0a2e06a43534157847e055a118c0eb0fea02c409e898d0fea00643e580cd06122ae416640eb846203ac77380b08353183c30b80e30eed055e52483a50c4628b41b140eb846202c4184800d18e206a409e8aed18e2006417287bb01d61edc5a38c0d18ce33c456c815681d70c2400c823f021211441d2811705fe036c075803f009a0dcc3df842906de331c1d542478196253a118c00d016207a42428c5f0ab61ee414289ad1106)) (q (ReplayFast.packedGroup 6 0x1e7445f8f6a80c70124008806305ba23940d1869b15710126007800d16a60124006800f16a6060c43280a9002214f4021800f01e61f540758417016e082c08a80fd80d6279a079c31b082e082a075c00d0306096401d82bd001a156c0c186190a320d5c0088e2304b225a46648241149e076a062c64f1d4102ce3ce8f6a811f31bc1ff408381961e92031c7cb0d36101c5e08b010cd900a62f181d501d5003e0318379018a003c014878700321e0c26b812f002e18b4008833d066e099c18681750f09018e0078017018a00a43c3801913ea00dc3c1404f802e003442d830d08ba2ab44e585a305ce0cda01bc01108b211141478e69005e065c504823a8053105c008853d018a005c00787470f12003478c8783107201dc4f2820a801f003c2fe80c5002202cc006827b0a9a13cc2b98379085e0e3400b862500220a2c01b801906121eec4fa804f0052005c00689131816319c088859b0d42181437c85d106ed013e3db80f10536117201bc00d04f61534279857306f210bc00b862500220a2c3f2874f0f7220e405480770f9e0abc014c04f060e280c01b83830a7606f4014836103220cba027c0170c4a18b400881c30cf6174425684e5009e072c075403786f230941d684b91a95003e2fe80c500220a2c0078037039e004405185690516003422c806300321f943a780831072256c05480290f15018e22c81cf002e00443dc87bb1eb61edc4ad89f500521dba01bc063001a153400b862509e639641c5862d0022116422b84ad093612e42ff89b91a06174c18380fd01e600dc00c87e51072023c50180b706da0ee201bc307002e1894008800d0f721eec3df8311006e280c1dc807106da270412340378a9a13cc72c812f0222036c605803681e7005c04180f281fb004400b8e3305b639a2079c7b7061a1ee2031c38b09b6128422b400f8bfa0314031898b001e11640eb83b9091a1c82007c0c50bfa018c0e780110516003c008800d00321f943a780831072013c2f180eb864e03ca007c4590246018c0e78011014615a400b828b0c5a00343dc80f101d6003c4fa802906c1018e00b862d071603f400b801108b2075c22b84ad097217fc1dc85d1084212ec03140fd802e0e2c008828b0c5a03aa079c20504c9020e00680190376020a078c2190f7103b63cd878a81d7004400b845908ae12b426984b90bfe174430384210299038e2d985db13c1031608f8017013203f2059ce331d6502764e58016812327ac1ca8456811712b42ff407d997a09f4144405f88b2017c3a44063888a0fc45c6405f906e09e2008c00d01d60042024c417008602a44de40118022005c04c8489083a01f2008c017009231d4008402390821e32008c049002e04c4011808b0122017c00880631756208202fc00d02fe04c400b862509e6153472c847d170e23141ab805e81231e6459784910bf22cbc2518abc8117008c0248131002e026400687e50e9e16543c38b8708fa017c0ab80638262058a02fc55b16de350c46285a70d42077c12c896d037e303a011c07d0092005c04880230022072406240238262005c312800d09e6153472c847d0046203c04e87e1156a018c02f882080c7048414a82e309f1008e00b81310c4a00342a6847d09e6396434d8cb70116385c47288a102422ec40b6872506aa2ad4101806300450276171849d1a29022e2b9829505c61a6c0458b75086603ca048c07d002e02640484093916e2082045c2950d3631cc305834b0b0e098c1c94049813a01f4201801701321894006807d0fea0aa404980cd0802385c16687870ab6011c0458049063a2c3433581670f56054c3e787e90f162ad4283825902a207f2045cbe501150126278861d0a0a012428b409382da22ac2ca408b801a04244588afc80fb005c006807d0116047c21f408b811603b4006407d802e0034466807c80bf018c0928023802e18e400686a10d5a008c30d8249087602cc38080e300bd01f60068093002e02643dc87cb049a1534045813108fa01f43c180f102fe2dbc5c385a7118a2eac0ef407d801a005c04c87b90f960934312813108fa13cc3dd874b00fa085431c811700c60474092c5d303e5047627986a10d5a008c30d80b301ad045e00b80990f720b843df8c2b001a005c04c87b90f9609342a687bb147e080c27785a71079024e630808b802e024c0454103801a153445b870480af04ec02b408b8116005c04c87cb010a1ee2075c8cd002d022e045809d802e024e466800c8117005c0068099013a022c244804303b2047c0f08417137a20844a185070fc2099c611408b81d6022c00b8625001a250c2ad8099031200443af880f008e040c7118259175609a409481c50dda1aec57d8df70125040e00681890ab6005c075808b0022045a075c017013204e4006408b801a062400b88c506ae189455285a70ab613cc72c8b6f008e03ac7118259009a022c13481bf11022a143838119121503ae2ad84f31cb224aa04ec09d002e003408180110f320be40754103802e026400687f50296002c2138f491c121f3a07ec7f50bfa1e62075cf490fc10276006854d002e06240758a3f0b3603f404e879881fb1a6c200866c81d7005c00680990fea28fc005859b0665035600b800d09ea13dc3c888150d56051c03240b18636099c105401b819a395200bc01b0142005a010c0cd14e5) (ReplayFast.packedGroup 6 0x166c2bc867900521f847b78313008900b667a800c80571b54007800d0ab6005c361875f0c4a12cc1158701095a2dac33c83ab0486063a010c00d0006004420187cb000e060c2ad8017001e1d7c31283311bea00841e38637095e37dc232802b1a0613cc55285ad0082186c527872e8043003400b800f0306156c6fa8c69091623c438d84f50c6a145c2bc85ff098e0084702402b801a005c001801108061f2c00381830ab637d423c875f0c4a118431b846500561f84534802880570034634800f002e0a7c7b784fd01a900a6014802b022a14f40418207046d001e00b8003002218940068799050e0b8403187e10c72015c02480070aee174c20a8679148e0c1c4ac808300a61e92003c00d00061e6402484f3002e0b8402b802d0c4a023c0038061147e14540b6836702f101860088287001e00342cd8b4d07d21344462812302da0a2407e823a809301244c58cda80af15342ac8092800f004400b8625001e000c3cc84030f9600b4047800d00c61f8414f84fd05c218e4143875f0d4a0f2436a872b0dba08ac2d68815000e02ec3cb82bd09e6153419d851507a61aa2016c00d0006004420187cb002e1e6403187e1053e13f431c875f0c4a11e402484f30a9a3dbc232802d091623c438d85d30db614e433c824b000e3812016c3eb1461000e00b862d001e189400683310006156c02b818318d2219401c80610caa388425986c3005a168c1118701164e09040c24061801a156c0c18039009e2fda02bc09d0022100c00780170c4a1d2c19880610a7a18b423d848100e61a9435b80711372340c02080670112077c02681190e0236fc02b4089801e120423d83c90dc60034279874b0ab6005c3168625002223140b68173101607fc28a859b047608cc037876f040e1edc15382f1016a186a020c00d001e156c0088041164e04640444071801e131c35283c90de21b740108bab002e003c00684f30c4a156c5ae836b0a7623140e0891101b501863a580170c4a0034007862d00e2195471084b30b4601842ff8d03012e29da030c74b002e0034007855b002212b425780230d42013403086f90a260982038c00d18ce003c240847b002e189431686a10df2363c00784ad098a0e1c169802387561efa010c04101b5000e00b862d001e1894198800d0042008c279854d1cb201dc03884b30172000c25780970445000e006801709e618942a68e5900ee1e14316833100e219542d1859b1c42004429e856b0d421b7c37c8003005a293c05d82bd02da02ca05cc00d002e18b419880710caa168c2cd8e21002213cc312854d1cb214f403b82e100c6023c2b586a10dbe1be4001802d149e02ec15e816d01b208ec01f806f14221f4a001c4f3000633244514071801a005c27986250a9a39643168657009f003c240847b002e18b4006859d04fe1a8444983c080470044011874700c6012450e874c8047005c010862d0c4a0034008833100ee013c32a8e210b36168c29e80710f0a008c2ac807d005a02ec05982a312c902ce11d823300de081c396407d81f613f2011c00f002e008c07040718022018c024898b07e60c04536404f802e008423c80491226003c240847b002e18b4312800d0b3a09fc0118d8e80930044170834d073e06ac4f38341016e03a2010c0111e32005c316800f0c4a003401087830206013c03187b7156a0124039807d142a168c038808f801e004400b84af1bee13341838123051101f600b8625001e1e0c081801100c61edc0398049156a11ec240807080e7319c0064071801a13cc00b8625001e1c0435683c902761b2436e80d7158e1a740638b5d0d51018e170831b00f9013e00882e1050e005c31281cf0ad208a40fa876e80431d1c010874a805b003400b800f00ee18b450a8e210b46093a015c1430a7a096c043820501de08da014c071011d009e2e88af4801f116401584d7001a003c0158029004e00643a587bb002e156c054801112262d7c4e58c67168e166c2d186e7009e118423187b712020c1c1888a030fde0dcc038842b080a0d946a58b9d0f7d009e22c802b004e0034007802d0f7202a40c1840f12ee0afa016c00f03b200ac054801109ae03341bc83db0606037a015c459002e00a44fa802d001e009c0148017001a2d4c01580110166018c556812f12f6244c633811118162d1c5af833d0622166c13388e302a9018e008800f004e00a400b8625001a2d4c0158447005a03ac16280b3071a0aa42ad87e5085e244c63381111816166c36a86f704f613cc1c284450a6e28241b785d1041208cc53c860502d211c41d0815a8093189418985d5038500de4cc8748805b003c0138029001a2d4c01b802b802e00340a287bb0e96240a014c027002e02642444027883a003c006804900c601cc0148379002e00443dd874b0a7a105c2178027017200ac42d89f50b3611344de860706de23e40a4825d005902e618d8a03092615fa013c00f001a005c20b80110c4a02dc09680270056302c566811118ce27d438089bd047a23e2013c3790636280c013820511ea0bec08380c480e7004400b80a9008614f420b8135069d00a60318049083a003c00680170c5a1eec3a587bf01e602e405f80290056302c464811118ce202c07a8173054a0bc40ac82588053105c008853d0f7e003c0ec831b004e21e4014857500e503ce4a5800e81d7))) (q (q (ReplayFast.packedGroup 6 0x104c00141818302000a0d2caf90005068e347800282df05bc00141a1889e000a0cfc277000506764e88002830f061c001419b8b92000a04fc09f000506660d68002832f068400141959472000a0c9cb3b000506463938002831f2bbc001418d83ba000a0c5ca87000506260cc8002830b265400140e781ce000a0c1cb3d000505fe2ec800282fb067c001417992d6000a0bbc3f9000505d6107800282e7138c00141718872000a0b4c7a70005059e129800282c7232c0014005800a08020afc20d00050236046800282b336ac0014155877e000a0a9c00510e5053e4358002829b05f4001414b800a1a8a0a4c2110005051e0b88002828b249400141438766000a09dcce7000504e67538002826b155c001412b86e2000a094c9630005049627f8002824322bc001411d8f62000a08cc6cd0005045e2b08002822b0a44001411190a2000a085cdf100050346068800282133c4c001406980d2000a083ccb90005040e51b800281ff139c00140fd9556000a07dce91000503de545800281eb23ec00140f388a6000a077cd55000503ae5d7800281d3350400140e39246000a070cceb0005037e4ab800281b3330400140d7918e000a06ac8bb0005034e46f8002818f322400140c597ae000a05fc8f3000502e60028b08816b24bc00140b391c2000a055c5b50005028e2968002813b06540014099834e000a04bc1af0005024e0cd8002811f15b400140898b8e000a043c521000502161bd800280fb149c001407786fe000a039c529000501c6295800280df14bc00140678a62000a032c5030005018e280800280c316fc00140578ade000a029c5bb0005013e0d2800280930dd400140458ae2000a020c869000500be2f1821680570b7431280030ac218b411489130b360eba007c8e500172cc400140078f96003c3dc8309000e000c27f8561027e00ac3114007800e1ee4184874b1eb601e43db89f50015001e0178006801f003c3e5403386520954116400f800600b427f8561027e003c1da825701fd003e001856109fe04fc3c1862d0c4a00bc01987bf009a157c4ff81bd10ba15142a18a7b07061744230831705a60e5c33c87b7062a0f840078ace8067000c2b084ff027e0f12017c0030ac213fc4be85bf0d1e1efc43b816d009a157c1b28259072e06f44a8402d81a6000a015c255048a29ea014c97d0005008e00184ff0ac20ed409f84990c45006e001856119fd005e00188dd0f4a049c0b78d0f0b9602aa008c0031676006a007c0030cae305c2cd85a9006621dc37c83651b15003600184170ac216fc29e83f70c05002e00184ff08b23d42003c0030b7e03dc4578782800b1434001c007000a00443f2800b0f760d741ad8003001e005c62f880f1ede213c3e8400b85ba2b9c06788bf06a9001e007801700063b9c04c4005800a000c630800e800b002c3dc800f002e000c098800d0022001419c878708fa156c5c380231756003427980110fea170c007800302621fa4014802b000e120c28a83e109a100ae008800d083e11d2014c5771a7a19ac4a98b128047004400783390f0e000c0988bab001e000c098802280170044005810b0109002e00280110f962ae44724007801e000c098801708fa004420f8b4d07d61342002c00f002e31d4001c003000a1f941ae8357001a00643dd80cd055a22a43c4816d0ab61462002c003001e004400b8625000a1944200809901ca29d43a787cf0016170c3dc866b019a0ce422588a90f561e1c1b2816d0fd231340268ab504c20e6a002c003000a005c48980068047058c3f4401b819a22a2002c005003200342cd80050006001c00d854d09e6004400781e905161d3c2d1859d002e18b41d3807703a200a40278cc90022000c3a7859b001e005c006824f054602ec15e816d047608cc037846880370044001800f03d2005c1d389e10bc6000c00781e9002200340e8895b010e0fd43c540058006001c00680050a9a13cc01180170c5a189472c8c97001a003c00b813d1542366c6fc8758800b008c0018007000a005c006800f027a2bb45af8c051b361d62002c00f00220014051810d003500160078023002e04f4006862515da000c00385a30b3a166c1d380110f06278400285d10386019456387da805300342d1859d0b36005c312800f00221fa43c085d110de2d7465540238006166c00881e90f7222d40668e33045e01bc11d4007802e02643fa400580060044071806d002e189400880e3051627842e88cab095a008c066844b07523924017892c80070044003800306ae003440784030f760014014878903062312014c0030022100c3dd8063001306cc3e840058006100c3dd800d07860eec1ae8357001200143a8835b002e3dbc3e882f90f12156c0c187ea8007000c0088006804303341c740078802283a001c00f0022005c006862500061d7c20187cb000e156c0c180210d8600a455288c507d200ac1e38637095e16b4388822a8057003455284f318d2003c0088017005a12cc20f85d30a7207040df821b0d3e01f43554029801e0034003855b0006100c3e5801703060084361875f0c4a00ac01483c70c6e12bc03286d11a0629da015c00d0ab6003c16c84cb095a0eac410804d06ce0e6a014c00f001a001c2ad80030022100c3e58017030600843618c690ebe189401684b3005615dc27a84150a2e) (ReplayFast.packedGroup 6 0xcc044801d18c200cc000847907e60c040398b1d0f32250c3f082af01f500060198015012e00f40ba80010f32250c3f0899902150006000817b12860afc02e80b7021500063c48000807b025402c817b17d100760198089002a007463a8044803b00140198089002a1fcc030801d000a18a400a806107160cc4038805108f20fcc1808091007a10f40c7806f0e4a1e94377816d0c5a1b0c12c8e23096607044bc407180c214f40384051802a032c02c80b7027d00763cc801d012a11e41f983011192014200ec7890e8e05440c0878510e2219400e80bb02950256065872c8113001400a87bb0e961f2c3df87830fe618b4026808913fe07044e58479012a0d944738005090211ec3168629150625a4053863c812b00140268095073614d426285fe8113036c29e8061004201c61588189013e0f2c11d402180420fcc1808a7b024e0f62032c065031201c2010c02100b3032c40240338112318400a808905c2015c14a8cbf00b20464019809901361d3204cc09b0fa2026204dc29f057205b40d2809b08f2232420a409b81960d7c6894099904e1f8204bc8210ff21d540494059800a065c07f80b300c2069403b80590726361a044c05705c20a5408c876f020e02d431082e8808b20845e187988063170c067816f0371005600a869b026900b6024815f01d6067422d84910946024401e882b0c4603cc0188c78802b0054016808f082e10bc48b860b026608740704015808a0052041cc3d13de0aea00ac02d06520052022c9cb08f2023c0168417085e011426e891717aa08740cf81b2808b00b41bc403b81321dba016c02d033a02dc4b9402d805a00d6024837901521112019c31b006900b6201838d006600b43e587990076250c3f0831b033a020c3d18cdb030900ee024838d007604541808184805b00b4044804500e611e4075408980ca0224005831b04721e8c53d83f301d502262cd8138808b012408a830101d500b6016804480e7273c4e2865d0cb21e243a380bb018627e202ec7d10035014655e81010f090116010819c807b187431080631b2500ce0b480330077020c0ce40338066012401d8d73007a02bc3e8874d012500f60b480491226166c068836301b100ee0b48021134211e41f9830114f6038c2cd800b142a02ba019c2e102d201141438197018e0d8c06b402d81d635640ce402b8636010c20b8bc480471a6c0af84110cd1003604b82ce8017216c3db40078802039a002c00700e6001c092824d000a0224055805c800b001400381630251001e0028007101e008c3dd80190fca00b43c4802902c6166c4088007000a008c3dd80190fca00b43c48029023a002c0c3819906a9001e00380050032003404d83b502a900360068007056a001416a802d005600cc19481ef01de089c12f8170805700b40068007000a006c07c80ed02c5006e049803b0e8e05ec4e7825908f203ac3aa400d800e00640a18007001a002e002806102c603e4092818f018a188c1228255047e03bc08a8d730fa50016002800b02be006c0d0878900561eec0958028805700f4005402986ae0d64015400b800a002c00c87e5005a1e241ab8359005200ae04a87f88017001440787bb024200ac489859b0222002c051402b800a1eec015880e800b001402880738032057c0d0824d013501460028051023d01761dc831d02ce0c243dc4051800a006c0af81a1049a00f43c18b610f7100f60af81ae8037057c0d085c30036006401e805d013500f600d801902be068409285c302c600f40bb85c302be1244251840100062f0c03781951ac100f612687868037057c02881250b86063c067876e800b00f40038147003600643fa802d0f320ad4092800480370064039809b039e034c00d40739aa218b4092811707ee06ac039881f1a31051e0038019007a00340a1c179013504fe4a58724807b001c00c803d0fea1d3c62f809302f207a201ec00700520ad4092802d028600043cc800592861f8408b813f062e052412f814e8003209c489803d00021d1c3aa85a10b5230340028094828701840a140cb80ee032c2254143824a045c0d1807303123462062cb83055e01bc4b080c4805300a40b1859b0032050c09289130f32250c3f0831701c1050e45b89130fe904ae15a80490ace0474095814702da160c12f412987ce06ea08dc69b0321033e2e1818f019e066a07cc257076a045c0c6849908620e241f280e081db00643fa80e104aa03e2067c5c302be19ac1af844311b9028e1ab83590286013c3fc8789012b157c5a04093981a025200dcd510251003e3278172800f001c007801b00461fd40928117024204fc0be80930f3206bc6378af30fc1006e00d802281270b7c0bf402f819e03b200dc02f0242045c15481250126074c40f816b0036053c2f18317042d00be090800b139611e4138400b8016076463a8b6103d1002e154802f00160b1a017c2df0219003e00381bd001e100c092811702fa028c410811705520b740c18125034e046c3d2809303a6207c0b5801b005d028e03b80970145069e02680db8262036a0bec117034e05f43d241bd800e06f4011c2a9004506f601580068007149400141bb893e000a0dcc3ed000506de28e8002836712ac00141af91d6000a0d6c495000506ae1ee8002827f04fc0014127824e000a0d4c1e3000502960528002834f)) (q (ReplayFast.packedGroup 6 0x540108003001e006444a826704de1e0c05c805707ce007c2518074804300340118014803f0f9c05f400d80063b9c0038003001e006409e886d0f761d2c606898d067a07b43c1826b04e61edc09d831914b23b5c23c80b70896032c07781b9062d001e0008007001a004e007815c801b003400a800302be0c2403f85c3001e04141f3878319ba040c07f400d800e3b9c0014007800a003c0038003003204f40098783003e2eac006401f80020184001808f009201940a2824700da112a003c0350985000e002800f00360004007800700061fd4010801e800700040af8ad300a602fc1288d3d000609d408780f3091e02940b082128043000400280210f0e155409887e5090a26ac60684d10cba18bc2cd85a902ae0e3404780491032019c0b6804680430004025800100ae009c24280250cb9007e0008007001e00843fa801f03d100865698401017d007e1878026803b03d4033807707ae03ba003c001000e003c0ae80010026001c007801d0fea2b4c0fc8ad10f7232543e7401d800204c43c3802b032606dc00f40078002001c00981e8803706a4261401782be033420082cd0cd601f4225400f800a003c00d811f0352008418480290fe600b4182801d009a01ec00b826f03ce05b444b81e4805b008400d8029001e00b448985a9005e04bc4c6897b18160cf45768789036100be4fa84fa805b0004010801b035200a4007801100c204bc556833d04ce00b405b802f01ba238c3c2804d0fa900b64fa87488053000400d81a9001e013c02b82df00510086000801b0352047c3fa87e900421e1c4e58479006d0086000801b023e00843fa40299c2e0bbc01740258b3603d4016401b801e006c012802900663c740af8159000200cc012800f003600a478e802300a604f423c84a309220ee40318577027236644c287470f121e3413582731b3611f40a084d08067003c00d80250052064c0db803110421e6403d88a8805b00bc70b4029827a265c70b40258002006c00787f502be0564000815f1a7a018c089402382be10040ac401b801e006c09e8ee715da0c3c0088b610f1201e200dc0010ca2003c00d8c7503d1007e3f483fb1151006e63a830e801f003c00a811f0036006409e80250f062634000811f0032001c55687b701ca007c2518022804b003c00a811f0036014c02b8019004a0c240af802d076e05d455687b7079e040c01d8066804b006400381ad155a1eda00dc001001e005408f87b902ee3184200400f801e06a4006801b004a00644fa80370f05009600081a9001a1ee43c382c11295006e007802113ea001402b81a90716056c22c88370972253c0dc801a8043015c4e58479000a00040d4838b02b611643a48837097231240dc814e8027015c03080ff00ca00f2007c0010ca20e9c01480250056006409e8ee7061203c407d802101be003c009402b800219443dc8c5f03d100a601380190f761d2c03c402780021f943a780930f710096002805700c201a407f8197051603f404281a50c0610dc0408392804712441dc401580021f2c00c87f4801b00043df80190fd10006006841d0001003600080a10046003400a8001011a0b740d3879901d20a540848e17038e00943d2400d80020b74046800c804718b44d584030001003606a87a51c4a003200ac015011a208200ec11f0f310006000801d000a0054261401d803a009c00080290046313c0b24023800a00040148015060a01340ec855500461f2c4a184170fc202c40f54029802a0c140ec84170a7a00a4021820b13ce10d403580ad01ee016a014c11b0f96105c0608c9512d21f8409183fc804f001400a801d00521554000803f004e05ec4088943057200e415f85a10b520a8405e84170c5a0054021802b0cb211e41f187d4804f00fc00e8001006600143168627082e14f4013820b009a030462e896908f2048c165402780c2105c18389e70cf210d40134033800a00fc00e85550c4e000400a87f9082e14f401983070416030462e847f12260aec76b812d02a6186410d403f803a000400a87bf009a105c4e5847908ee0b2a019c005002a18b4313838b0cf612b40ad401d807e000408f8033003a01043cc87470f123174060847f090e020a020c0010bf900760028001082e047c3138043003a1e6431689cb08f2116419084e0807f00cc00280410002047c00a838b008a154c01f87990f1218b44e589131816054c22c808b08ad00fe20b80ff00d20d9420c839b007e0b840594045882e00543c680c100d20aec21a829c808314f400084170bfa082c3a38789060e0c6c1128784806700043c1811f0f9618b400e865908f2017a00ec417008613b200dc09d029d002e0af823080030234000400981de019a000c00100123184022400980020b5400e800b0012095c02a80330fc2250c3cc400980020b5412b80550066002400d400b800a000416a801d002a1eec3a587cb0f7e154c12b80330f06013402a87b7001618cc2d085a9181a19644ff84790382010405b84c9089501064b48a830a6500ce00a82e100ae0a541a88cbf04f9007600a803300020114028825700822f0c00e405198be2082020c061002a0b8402b819700d201040c58436808b1f2c12b89ad019100ce0008032807b01dc1af403385aa095c030853d069e048c13e82810c0e0cac20c8bd0803b317c3cc4001811a) (q (ReplayFast.packedGroup 3 0x1600182990009000e00380050006003c773800d1b32002c0278057029a00441f3805319ba0022008c003000e00346cc80051dce002c02b898504ce00443cd8e2d09d500460018005009e0c24751400b801e1e641f3800a801b000c0028031000e3b9c0068821026e0cdc183851f000604dc7738014801b06dc0024007800e00140668003061204f400b800d002100565d5879880230014001898d1c2e1e62006c00500060c2400b813d000e0334007886d181a263419e826b04e6296423c844b001a0434164400d801e000c04281b5000a013c02b814d003a021c3114007802200160028007001e006a003c007001a) (ReplayFast.packedGroup 0 0x400280030025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458379 : (runProg 6 (evenMask 217) (s2458379,get4 s2458379 0) p2458379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h28 h30 h44 h56 h58 h60 h64 h75 h91 h94 h106 h107 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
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
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4084,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1049 u5 5),(R u101 Z1940 101),(R u120 Z2906 120)⟩,⟨(R u71 Z321 71),Z1213,Z2343,Z3251⟩,⟨Z679,(R Z1497 u94 94),(R u121 Z2519 121),Z3665⟩,⟨Z878,Z1761,(R u37 Z2714 37),Z3980⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1089,(R Z2034 u56 56),(R u121 Z2943 121)⟩,⟨(R u71 Z365 71),(R u57 Z1244 57),Z2371,(R Z3313 u124 124)⟩,⟨(R u7 Z725 7),(R u91 Z1584 91),Z2573,Z3752⟩,⟨Z903,Z1847,Z2762,Z4002⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4153,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u7 Z1135 7),(R u106 Z2158 106),(R u121 Z3136 121)⟩,⟨(R u12 Z452 12),Z1317,(R Z2432 u79 79),Z3386⟩,⟨Z782,Z1642,(R Z2641 u123 123),Z3866⟩,⟨Z924,(R u37 Z1880 37),(R u120 Z2793 120),Z4023⟩⟩,⟨⟨Z264,(R u71 Z1174 71),Z2276,Z3187⟩,⟨Z602,(R u91 Z1425 91),Z2479,Z3519⟩,⟨(R u65 Z843 65),(R u101 (R u65 Z1698 65) 101),(R u120 Z2674 120),Z3937⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 Z1906 37),(R u120 Z2837 120),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4092,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1056,(R u37 (R u7 Z1962 7) 37),(R u120 Z2910 120)⟩,⟨Z334,Z1220,(R Z2351 u42 42),(R Z3262 u123 123)⟩,⟨Z693,Z1555,(R u121 Z2532 121),Z3689⟩,⟨Z882,(R u107 Z1799 107),(R u101 Z2732 101),Z3985⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4120,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1102 u30 30) u150 150),Z2050,(R u57 Z3010 57)⟩,⟨(R u71 Z369 71),(R u121 (R u91 Z1265 91) 121),Z2375,Z3321⟩,⟨(R u12 Z765 12),(R u91 Z1592 91),(R Z2588 u122 122),Z3769⟩,⟨Z907,Z1858,Z2773,Z4006⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4161,(R u12 Z159 12),(R u12 Z159 12)⟩,(R u7 Z1145 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R u121 Z3143 121)⟩,⟨Z483,(R (R Z1337 u94 94) u122 122),Z2450,Z3417⟩,⟨Z804,(R Z1653 u94 94),(R Z2646 u123 123),Z3901⟩,⟨Z947,(R u37 (R Z1888 u5 5) 37),Z2797,Z4029⟩⟩,⟨⟨Z285,Z1183,(R u37 Z2285 37),(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z621 u5 5),(R (R Z1468 u30 30) u157 157),Z2484,Z3551⟩,⟨(R u65 Z856 65),Z1728,(R u120 Z2680 120),Z3964⟩,⟨Z1000,(R u37 Z1911 37),Z2847,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1067,(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57)⟩,⟨(R u7 Z340 7),(R u120 Z1224 120),(R u106 Z2361 106),Z3294⟩,⟨(R Z702 u94 94),Z1563,Z2554,Z3701⟩,⟨Z891,Z1822,(R u101 Z2740 101),Z3989⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4128,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1123 u94 94),Z2055,(R u57 Z3111 57)⟩,⟨(R u1 Z395 1),(R u121 (R u91 Z1276 91) 121),Z2386,Z3327⟩,⟨(R u12 Z771 12),Z1606,(R Z2593 u122 122),Z3816⟩,⟨Z911,Z1867,(R u120 Z2781 120),Z4012⟩⟩,⟨⟨Z179,(R Z1151 u151 151),(R u107 (R u75 Z2203 75) 107),Z3158⟩,⟨(R (R Z487 u73 73) u76 76),(R u91 Z1369 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3469⟩,⟨Z811,Z1657,Z2651,Z3911⟩,⟨(R u91 Z954 91),(R u101 Z1892 101),Z2806,Z4051⟩⟩,⟨⟨Z293,Z1194,(R u101 Z2316 101),Z3225⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R Z1472 u30 30) u157 157),Z2488,Z3632⟩,⟨Z866,Z1750,Z2689,Z3968⟩,⟨Z1019,(R u101 Z1932 101),(R u120 Z2889 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4104,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1075 u69 69),Z2011,(R u57 Z2927 57)⟩,⟨(R u7 Z344 7),(R u120 Z1228 120),(R u106 Z2367 106),(R u120 Z3304 120)⟩,⟨(R u7 Z713 7),(R Z1579 u27 27),(R (R Z2565 u58 58) u178 178),Z3743⟩,⟨Z897,(R (R Z1843 u44 44) u164 164),Z2748,Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4147,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1127 u94 94),(R u57 Z2083 57),(R u57 Z3118 57)⟩,⟨(R u12 Z441 12),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u107 Z2409 107),Z3375⟩,⟨(R u12 Z775 12),(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2616 u179 179),Z3823⟩,⟨Z915,(R u37 Z1873 37),Z2788,Z4019⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u71 Z1167 71),(R u107 (R u106 Z2250 106) 107),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44) u140 140),(R u91 (R u75 Z1384 75) 91),Z2468,Z3500⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1672 1) 37),(R u60 Z2661 60),Z3925⟩,⟨Z970,(R u101 Z1899 101),(R Z2830 u56 56),Z4055⟩⟩,⟨⟨(R u7 Z314 7),(R Z1206 u56 56),Z2329,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z673 u30 30) u142 142),Z1493,(R u57 Z2499 57),Z3645⟩,⟨Z873,Z1754,(R u37 Z2703 37),Z3974⟩,⟨Z1025,(R u101 Z1936 101),(R u120 Z2899 120),Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4089,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1050,(R u101 Z1941 101),(R u120 Z2907 120)⟩,⟨(R u71 Z322 71),(R u120 Z1215 120),Z2344,(R Z3258 u123 123)⟩,⟨Z680,(R Z1498 u94 94),(R u121 Z2523 121),Z3666⟩,⟨Z879,Z1765,(R u37 Z2716 37),Z3981⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4113,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1092,(R Z2035 u56 56),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩,⟨(R u71 Z366 71),(R u57 Z1245 57),(R u106 Z2372 106),Z3317⟩,⟨Z758,(R u91 Z1586 91),Z2580,Z3753⟩,⟨Z904,Z1849,Z2770,Z4003⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4156,(R u12 Z156 12),(R u12 Z156 12)⟩,(R u7 Z1137 7),(R u106 Z2161 106),(R u121 Z3137 121)⟩,⟨(R u12 Z454 12),Z1322,Z2435,Z3388⟩,⟨Z798,Z1650,(R Z2642 u123 123),Z3868⟩,⟨(R Z938 u27 27),(R u37 Z1882 37),(R u120 Z2794 120),Z4024⟩⟩,⟨⟨Z267,(R u71 Z1175 71),(R u37 Z2278 37),Z3192⟩,⟨Z605,Z1431,Z2480,Z3524⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1704 65) 101),Z2676,Z3960⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 Z1907 37),(R u120 Z2839 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4093,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),(R u120 Z2911 120)⟩,⟨(R u7 Z336 7),(R u120 Z1221 120),(R Z2354 u42 42),(R Z3263 u123 123)⟩,⟨(R Z699 u94 94),Z1556,Z2537,Z3691⟩,⟨Z883,(R Z1814 u67 67),(R u101 Z2734 101),Z3986⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4121,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1103,(R u120 Z2051 120),Z3105⟩,⟨(R u71 Z370 71),(R u121 Z1268 121),Z2379,Z3322⟩,⟨Z768,Z1594,(R Z2589 u122 122),Z3810⟩,⟨Z908,Z1864,(R Z2776 u56 56),Z4007⟩⟩,⟨⟨⟨Z160,Z4167,Z160,Z160⟩,(R u7 Z1146 7),(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u121 Z3144 121)⟩,⟨(R u106 Z484 106),(R Z1338 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3420⟩,⟨(R (R Z805 u76 76) u79 79),(R Z1654 u94 94),Z2647,Z3903⟩,⟨(R u91 Z948 91),(R u101 Z1889 101),Z2798,Z4032⟩⟩,⟨⟨Z287,Z1184,(R u101 Z2304 101),(R (R Z3209 u94 94) u122 122)⟩,⟨Z635,(R (R Z1469 u30 30) u157 157),Z2485,Z3609⟩,⟨Z859,(R Z1734 u42 42),Z2683,Z3965⟩,⟨Z1011,(R u37 Z1913 37),Z2850,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1070 u69 69),(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨(R u7 Z341 7),Z1225,(R u106 Z2362 106),(R u120 Z3298 120)⟩,⟨(R Z703 u94 94),Z1568,Z2560,Z3703⟩,⟨Z892,Z1831,(R u101 Z2742 101),Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4129,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1124 u94 94),(R u120 Z2056 120),(R u57 Z3112 57)⟩,⟨(R u1 Z396 1),(R u121 Z1279 121),Z2392,Z3328⟩,⟨Z772,Z1614,Z2594,Z3817⟩,⟨Z912,Z1868,(R u120 Z2783 120),Z4015⟩⟩,⟨⟨Z183,(R u71 Z1161 71),(R u107 (R u75 Z2205 75) 107),Z3166⟩,⟨(R u12 Z557 12),(R u91 Z1372 91),Z2463,Z3471⟩,⟨(R u1 Z814 1),(R Z1658 u94 94),(R u60 Z2655 60),Z3912⟩,⟨(R u91 Z958 91),(R u101 Z1895 101),Z2817,Z4052⟩⟩,⟨⟨(R Z295 u69 69),Z1196,(R u101 Z2317 101),Z3226⟩,⟨Z652,Z1487,(R u57 Z2490 57),Z3635⟩,⟨Z868,Z1751,(R u120 Z2692 120),Z3969⟩,⟨Z1020,(R u101 Z1933 101),(R u120 Z2890 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,Z2022,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R Z360 u136 136),Z1229,(R u106 Z2368 106),(R u120 Z3305 120)⟩,⟨(R u7 Z714 7),(R u91 Z1580 91),(R (R Z2566 u58 58) u178 178),Z3745⟩,⟨Z899,(R (R Z1844 u44 44) u164 164),Z2753,Z3998⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4148,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),(R (R Z2086 u42 42) u43 43),(R u57 Z3123 57)⟩,⟨(R u12 Z443 12),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2411,Z3382⟩,⟨(R u12 Z776 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2618 u179 179),Z3824⟩,⟨Z916,(R u37 Z1874 37),(R u120 Z2790 120),Z4020⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u71 Z1169 71),(R u107 (R u106 Z2251 106) 107),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R (R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44) u140 140),(R (R u91 Z1389 91) u123 123),Z2470,Z3501⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1677 1) 37),(R u60 Z2662 60),Z3927⟩,⟨Z973,(R u101 Z1901 101),(R u120 Z2833 120),Z4058⟩⟩,⟨⟨(R u7 Z315 7),Z1209,Z2332,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z675 u30 30) u142 142),(R Z1494 u94 94),(R u57 Z2503 57),Z3651⟩,⟨Z875,(R u106 Z1755 106),(R u37 Z2706 37),Z3975⟩,⟨Z1028,(R u101 Z1937 101),(R u120 Z2903 120),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4090,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1051,Z1957,(R u120 Z2908 120)⟩,⟨(R u71 Z332 71),(R u120 Z1217 120),Z2345,(R Z3259 u123 123)⟩,⟨Z682,Z1499,(R u121 Z2525 121),Z3668⟩,⟨Z880,(R Z1787 u43 43),(R Z2722 u181 181),Z3983⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4118,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1097 u30 30) u150 150),Z2048,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z367 71),(R u57 Z1253 57),(R u106 Z2373 106),Z3318⟩,⟨Z761,Z1588,Z2583,Z3756⟩,⟨Z905,Z1851,Z2771,Z4004⟩⟩,⟨⟨⟨Z157,Z4157,Z157,Z157⟩,(R u7 Z1139 7),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u121 Z3138 121)⟩,⟨Z457,Z1328,Z2437,Z3390⟩,⟨Z799,Z1651,(R Z2644 u123 123),Z3897⟩,⟨(R Z943 u27 27),(R u37 Z1883 37),(R u120 Z2795 120),Z4027⟩⟩,⟨⟨(R Z269 u5 5),Z1177,(R u37 Z2281 37),(R Z3205 u122 122)⟩,⟨Z609,(R (R Z1446 u76 76) u124 124),Z2482,Z3547⟩,⟨(R u65 Z847 65),Z1712,Z2677,Z3961⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 Z1908 37),(R u120 Z2841 120),Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,(R u37 (R u7 Z1973 7) 37),(R u57 Z2919 57)⟩,⟨(R u7 Z338 7),Z1222,(R u106 Z2356 106),(R u120 Z3292 120)⟩,⟨Z700,Z1557,Z2541,Z3694⟩,⟨Z884,Z1818,(R u101 Z2736 101),Z3987⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1108,(R u120 Z2053 120),(R u57 Z3106 57)⟩,⟨Z386,(R u121 Z1270 121),Z2382,Z3324⟩,⟨(R u12 Z769 12),(R u91 Z1597 91),(R Z2591 u122 122),Z3811⟩,⟨Z909,Z1865,(R Z2777 u56 56),Z4010⟩⟩,⟨⟨(R u12 Z161 12),(R u7 Z1148 7),(R (R u106 Z2169 106) u122 122),(R u121 Z3149 121)⟩,⟨(R u106 Z485 106),(R (R Z1339 u94 94) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3445⟩,⟨(R (R Z806 u76 76) u79 79),(R Z1655 u94 94),(R u60 Z2649 60),Z3907⟩,⟨Z950,(R u101 Z1890 101),Z2799,Z4033⟩⟩,⟨⟨Z289,Z1187,(R u101 Z2310 101),(R (R Z3210 u94 94) u122 122)⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),(R (R Z1470 u30 30) u157 157),Z2486,Z3610⟩,⟨Z864,(R Z1737 u42 42),(R u120 Z2685 120),Z3966⟩,⟨Z1017,(R u37 Z1915 37),Z2858,Z4069⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4102,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57)⟩,⟨(R u7 Z342 7),(R u120 Z1226 120),Z2365,(R u120 Z3299 120)⟩,⟨(R Z704 u94 94),Z1569,(R (R Z2562 u58 58) u178 178),Z3706⟩,⟨Z894,(R (R Z1839 u44 44) u164 164),(R u101 Z2745 101),Z3993⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4130,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1125,(R u120 Z2057 120),(R u57 Z3116 57)⟩,⟨(R u1 Z405 1),Z1288,(R Z2404 u43 43),Z3351⟩,⟨Z773,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2613,Z3820⟩,⟨Z913,Z1869,Z2784,Z4016⟩⟩,⟨⟨Z186,(R u71 Z1163 71),(R u107 (R u75 Z2214 75) 107),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R (R u12 (R Z567 u11 11) 12) u28 28) u140 140),(R u91 (R u75 Z1373 75) 91),Z2464,Z3488⟩,⟨(R u1 Z817 1),Z1659,(R u60 Z2656 60),Z3915⟩,⟨(R u91 Z961 91),(R u101 Z1896 101),Z2824,Z4053⟩⟩,⟨⟨(R Z296 u69 69),Z1199,(R u101 Z2322 101),Z3231⟩,⟨Z659,Z1489,(R u57 Z2493 57),Z3641⟩,⟨Z869,(R u106 Z1752 106),(R Z2697 u124 124),Z3970⟩,⟨Z1021,(R u101 Z1934 101),(R u120 Z2894 120),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1083,Z2026,(R u121 Z2939 121)⟩,⟨(R u71 Z362 71),Z1235,Z2369,Z3306⟩,⟨(R u7 Z719 7),Z1581,(R (R Z2567 u58 58) u178 178),Z3746⟩,⟨Z901,Z1845,Z2758,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4151,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,(R u106 Z2154 106),(R u57 Z3124 57)⟩,⟨Z446,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u107 Z2414 107),Z3384⟩,⟨(R u12 Z777 12),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z2619 u179 179),Z3825⟩,⟨Z917,(R u37 Z1875 37),(R u120 Z2791 120),Z4021⟩⟩,⟨⟨(R (R Z192 u67 67) u76 76),(R u71 Z1171 71),(R u107 Z2254 107),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R u91 Z1421 91),Z2471,Z3505⟩,⟨(R Z833 u145 145),(R u37 (R u1 Z1678 1) 37),Z2663,Z3929⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),(R u120 Z2834 120),Z4059⟩⟩,⟨⟨(R u7 Z316 7),Z1210,Z2333,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1495 u94 94),Z2511,Z3661⟩,⟨Z876,(R u106 Z1756 106),(R u37 Z2710 37),Z3978⟩,⟨Z1032,(R u101 Z1938 101),(R u120 Z2904 120),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1054,Z1958,(R u120 Z2909 120)⟩,⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1219,Z2349,(R Z3260 u123 123)⟩,⟨Z685,Z1553,(R u121 Z2529 121),Z3670⟩,⟨Z881,(R Z1791 u43 43),(R u101 Z2729 101),Z3984⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4119,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1098 u30 30) u150 150),(R u120 Z2049 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z368 71),(R u57 Z1254 57),(R u106 Z2374 106),Z3319⟩,⟨(R u12 Z764 12),(R u91 Z1590 91),Z2586,Z3757⟩,⟨Z906,Z1855,Z2772,Z4005⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4160,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u7 Z1143 7),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u121 Z3142 121)⟩,⟨(R Z465 u42 42),(R (R Z1336 u94 94) u122 122),Z2439,Z3415⟩,⟨Z800,Z1652,(R Z2645 u123 123),Z3899⟩,⟨(R u91 Z945 91),(R u37 Z1885 37),Z2796,Z4028⟩⟩,⟨⟨(R Z272 u5 5),Z1182,(R u37 Z2284 37),(R (R Z3206 u94 94) u122 122)⟩,⟨Z618,Z1447,Z2483,Z3550⟩,⟨(R u65 Z849 65),Z1724,(R u120 Z2679 120),Z3962⟩,⟨(R (R Z996 u28 28) u148 148),(R u37 Z1910 37),Z2843,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4099,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1064,(R u37 (R u7 Z1974 7) 37),(R u57 Z2920 57)⟩,⟨(R u7 Z339 7),(R u120 Z1223 120),Z2358,Z3293⟩,⟨(R Z701 u94 94),Z1562,Z2548,Z3696⟩,⟨Z887,Z1819,(R u101 Z2738 101),Z3988⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1109,(R u120 Z2054 120),(R u57 Z3110 57)⟩,⟨(R u1 Z392 1),(R u121 (R u91 Z1274 91) 121),Z2385,Z3325⟩,⟨(R u12 Z770 12),(R Z1603 u79 79),(R Z2592 u122 122),Z3813⟩,⟨Z910,Z1866,(R u120 Z2780 120),Z4011⟩⟩,⟨⟨Z164,(R u7 Z1149 7),(R u107 Z2201 107),(R u121 Z3150 121)⟩,⟨(R u106 Z486 106),(R (R Z1340 u94 94) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3449⟩,⟨(R (R Z809 u76 76) u79 79),(R Z1656 u94 94),Z2650,Z3909⟩,⟨(R u91 Z952 91),(R u101 Z1891 101),Z2804,Z4050⟩⟩,⟨⟨Z290,Z1193,(R u101 Z2311 101),Z3211⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R Z1471 u30 30) u157 157),Z2487,Z3613⟩,⟨Z865,(R u106 Z1749 106),(R u120 Z2686 120),Z3967⟩,⟨Z1018,(R Z1931 u166 166),(R u120 Z2886 120),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1073 u69 69),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨(R u7 Z343 7),(R u120 Z1227 120),(R u106 Z2366 106),Z3300⟩,⟨(R u7 Z707 7),(R Z1574 u27 27),(R (R Z2563 u58 58) u178 178),Z3742⟩,⟨Z895,(R (R Z1842 u44 44) u164 164),(R u101 Z2746 101),Z3994⟩⟩,⟨⟨⟨Z87,Z4131,Z87,Z87⟩,(R Z1126 u94 94),Z2059,(R u57 Z3117 57)⟩,⟨Z440,Z1296,(R Z2408 u43 43),Z3372⟩,⟨Z774,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2615 u179 179),Z3821⟩,⟨Z914,Z1870,Z2786,Z4018⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u71 Z1165 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44) u140 140),(R u91 (R u75 Z1381 75) 91),Z2465,Z3491⟩,⟨(R u1 Z821 1),(R u37 (R u1 Z1666 1) 37),Z2657,Z3918⟩,⟨(R Z966 u67 67),(R u101 Z1898 101),(R Z2829 u56 56),Z4054⟩⟩,⟨⟨(R u7 Z306 7),(R Z1205 u56 56),(R Z2325 u105 105),(R (R Z3232 u64 64) u191 191)⟩,⟨Z665,Z1490,(R u57 Z2497 57),Z3644⟩,⟨Z871,(R u106 Z1753 106),Z2700,Z3973⟩,⟨Z1022,(R u101 Z1935 101),(R u120 Z2896 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4109,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1088,Z2029,(R u121 Z2941 121)⟩,⟨(R u71 Z364 71),(R u57 Z1242 57),Z2370,(R u120 Z3310 120)⟩,⟨(R u7 Z720 7),Z1583,Z2570,Z3749⟩,⟨Z902,Z1846,Z2760,Z4001⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,(R u7 Z1132 7),(R u106 Z2156 106),(R u121 Z3132 121)⟩,⟨(R u12 Z451 12),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u107 Z2420 107),Z3385⟩,⟨Z778,Z1637,(R Z2620 u179 179),Z3854⟩,⟨Z921,(R u37 Z1879 37),(R u120 Z2792 120),Z4022⟩⟩,⟨⟨Z261,(R u71 Z1172 71),(R u106 Z2260 106),Z3186⟩,⟨Z599,(R u91 Z1422 91),Z2476,Z3506⟩,⟨(R u65 Z840 65),(R u101 (R u65 Z1692 65) 101),(R u60 Z2667 60),Z3935⟩,⟨(R (R Z991 u28 28) u148 148),Z1905,(R u120 Z2836 120),Z4060⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1212 120),Z2339,(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z678 u30 30) u142 142),(R Z1496 u94 94),(R u121 Z2516 121),Z3663⟩,⟨Z877,(R u106 Z1758 106),(R u37 Z2712 37),Z3979⟩,⟨(R Z1046 u5 5),(R u101 Z1939 101),(R u120 Z2905 120),Z4083⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458379 ok2458379)
