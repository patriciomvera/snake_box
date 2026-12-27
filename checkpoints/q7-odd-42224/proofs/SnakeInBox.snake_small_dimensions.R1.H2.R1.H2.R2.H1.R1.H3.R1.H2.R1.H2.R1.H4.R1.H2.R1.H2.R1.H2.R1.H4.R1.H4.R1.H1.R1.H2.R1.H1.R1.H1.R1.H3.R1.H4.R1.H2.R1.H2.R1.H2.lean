import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3408231) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778298403) (lf 6778560517) (lf 108203214782563847118569510)) (node (node (lf 10805715081) (lf 15301640199) (lf 10805715081) (lf 10805715081)) (lf 1044931881915941000) (lf 6510223377) (lf 1657385142991847472)) (node (node (lf 7896026205551422750854) (lf 12214362166) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3288670225) (lf 6510288921) (lf 3293443)) (node (node (lf 2080595991) (lf 125358687682646) (lf 2080595991) (lf 2080595991)) (lf 105015911276715) (lf 123710025162911) (lf 3522871))) (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 125355869642914) (lf 12101532535098593296452) (lf 860263)) (node (node (lf 12013723795) (lf 116558433779736) (lf 12013723795) (lf 12013723795)) (lf 129205167038635) (lf 14430134419) (lf 1859795)) (node (node (lf 119307817394327) (lf 117660227125306) (lf 119307817394327) (lf 119307817394327)) (lf 3691405347) (lf 6241869907) (lf 3358995)) (node (lf 8191210140627843104918) (lf 4094124077) (lf 12986944728738332016672) (lf 3424585))) (node (node (node (lf 92369178402950) (lf 3383707) (lf 92369178402950) (lf 92369178402950)) (lf 100617059377319) (lf 1925339) (lf 7449960491)) (node (node (lf 83418980732527781374738436) (lf 123155772080156) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 130304007577765) (lf 121510330785989) (lf 16577650871)) (node (node (lf 102815008792731) (lf 1597519) (lf 102815008792731) (lf 102815008792731)) (lf 1387139474911428628) (lf 6241869909) (lf 3522847)) (node (lf 88521223381137) (lf 4228309039) (lf 106993846205060452603936802) (lf 3424597))) (node (node (node (lf 1433735) (lf 12482723847) (lf 1433735) (lf 1433735)) (lf 31339370061833) (lf 15906480269) (lf 7449960551)) (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 7449468967) (lf 9076798002144061571270) (lf 7449862207)) (node (node (lf 121506840682651) (lf 14362001487) (lf 121506840682651) (lf 121506840682651)) (lf 855784546461073558) (lf 123709890863261) (lf 3326251)) (node (lf 87650737709102135901454371) (lf 12953460897) (lf 130307766132933) (lf 3342687)))) (node (node (node (node (lf 1597587) (lf 3539303) (lf 1597587) (lf 1597587)) (lf 2751766533) (lf 125908377247941) (lf 131407277777063)) (node (node (lf 14027202705) (lf 2031623) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 114912791199888) (lf 974899)) (node (node (lf 18143619751945) (lf 116560447045686) (lf 18143619751945) (lf 18143619751945)) (lf 106114751783081) (lf 136904298930391) (lf 3482023)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 138001528610971) (lf 1004422578034032798) (lf 3522875))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (lf 56627600613411) (lf 12101532535098593296392) (lf 7047258153)) (node (node (lf 1677893651) (lf 126454038577176) (lf 1677893651) (lf 1677893651)) (lf 129205167022243) (lf 51133264076883) (lf 2023543)) (node (node (lf 972865490711134356) (lf 16644522042) (lf 972865490711134356) (lf 972865490711134356)) (lf 12282388643) (lf 12765570287955625000986) (lf 3277079)) (node (lf 53328528793625) (lf 499741) (lf 15101321377) (lf 3162443))) (node (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (lf 127005338427555) (lf 6241755205) (lf 16040943843)) (node (node (lf 117108525703317) (lf 94569274638376) (lf 117108525703317) (lf 117108525703317)) (lf 8707655931444491223180) (lf 972894631594852500) (lf 136905708339416)) (node (node (lf 120409073885339) (lf 14362001475) (lf 120409073885339) (lf 120409073885339)) (lf 34638441930791) (lf 53332555767837) (lf 3211559)) (node (lf 123708011454621) (lf 106115691405487) (lf 15772475619) (lf 3359063))) (node (node (node (lf 927837191354318982) (lf 1597447) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826477860678582280) (lf 647239) (lf 909359)) (node (node (lf 84023517546408279781031942) (lf 12886310956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11745452199) (lf 9076798002144061472918) (lf 210014103650366)) (node (node (lf 121508719730837) (lf 15301640271) (lf 121508719730837) (lf 121508719730837)) (lf 1107989974220062870) (lf 1008927827197264028) (lf 3178801)) (node (lf 15235063971) (lf 581699) (lf 1062977070778040516) (lf 3473761)))) (node (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (lf 6778363941) (lf 1630279) (lf 8781695141208057757862)) (node (node (lf 1812111379) (lf 94568200896536) (lf 1812111379) (lf 1812111379)) (lf 10994736874783114616866) (lf 5704933395) (lf 1666396739890462770)) (node (node (lf 31338296188937) (lf 126456051843126) (lf 31338296188937) (lf 31338296188937)) (lf 106114751733905) (lf 123709622493337) (lf 3178765)) (node (node (lf 10805829783) (lf 16644882534) (lf 10805829783) (lf 10805829783)) (lf 9224227824150619963546) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 1677795333) (lf 3375485) (lf 1677795333) (lf 1677795333)) (lf 56628540137507) (lf 1695949) (lf 128108608659625)) (node (node (lf 1946361877) (lf 100066027552796) (lf 1946361877) (lf 1946361877)) (lf 11068316686594672508964) (lf 51133264076869) (lf 7986798679)) (node (node (lf 1269787) (lf 1695936) (lf 1269787) (lf 1269787)) (lf 3825623061) (lf 14832853147) (lf 3473689)) (node (lf 10625473221738958618640) (lf 103916399599773) (lf 15101272225) (lf 3293515))) (node (node (node (lf 139271) (lf 10469212167) (lf 139271) (lf 139271)) (lf 8486285992611741450374) (lf 14027432133) (lf 9224444023324234498218)) (node (node (lf 116558702772373) (lf 11274838056) (lf 116558702772373) (lf 116558702772373)) (lf 1433647) (lf 52232641470535) (lf 3113052)) (node (node (lf 981886983952621714) (lf 15301640259) (lf 981886983952621714) (lf 981886983952621714)) (lf 93696104730989123407855654) (lf 6241820701) (lf 3408169)) (node (lf 123708011454609) (lf 105015911309487) (lf 55531981545509) (lf 3490135))) (node (node (node (lf 2214731785) (lf 1105999) (lf 2214731785) (lf 2214731785)) (lf 128104447402149) (lf 1695943) (lf 131407344877774)) (node (node (lf 100615985504407) (lf 116559775957036) (lf 100615985504407) (lf 100615985504407)) (lf 16040452263) (lf 5973401685) (lf 1835200)) (node (node (lf 8117414157133615939724) (lf 2031695) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 31339772715033) (lf 6510338139) (lf 3473717)) (node (lf 12013887651) (lf 1630403) (lf 1062975421309026468) (lf 3342691)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692565667) (lf 1035941177349128326) (lf 1908841)) (node (node (lf 10403094675) (lf 10201096216) (lf 10403094675) (lf 10403094675)) (lf 102816082665643) (lf 14430150867) (lf 2023603)) (node (node (lf 84628054252200188107194376) (lf 13087752250) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 483379) (lf 1008925627905638552) (lf 3244303)) (node (lf 14966579355) (lf 4094124077) (lf 53332555735073) (lf 3227975))) (node (node (node (lf 2751668233) (lf 3473789) (lf 2751668233) (lf 2751668233)) (lf 88859811120685952352403462) (lf 1794255) (lf 128108541542568)) (node (node (lf 5704458261) (lf 13087506460) (lf 5704458261) (lf 5704458261)) (lf 97318390292621) (lf 12544182333624451366932) (lf 16712130775)) (node (node (lf 10404368998033204142098) (lf 15302393956) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825508373) (lf 9224371956933029675162) (lf 3244315)) (node (lf 106113677910173) (lf 1564735) (lf 7181475939) (lf 3277139))) (node (node (node (lf 1302673) (lf 11543085063) (lf 1302673) (lf 1302673)) (lf 26940786663461) (lf 15906480325) (lf 130307833233580)) (node (node (lf 30238650343447) (lf 116559507521576) (lf 30238650343447) (lf 30238650343447)) (lf 3154468903) (lf 103367511405016791359471638) (lf 25502122044)) (node (node (lf 85837127663780156267462668) (lf 2031683) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105015642841239) (lf 123709890977949) (lf 3522857)) (node (lf 2617548835) (lf 860289795624386718) (lf 13134550210374361710628) (lf 3277149))) (node (node (node (lf 5436088337) (lf 14362001415) (lf 5436088337) (lf 5436088337)) (lf 1044931881915957412) (lf 663629) (lf 7449747505)) (node (node (lf 118209782145171) (lf 126455380754476) (lf 118209782145171) (lf 118209782145171)) (lf 3288719405) (lf 5973401625) (lf 3227907)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 6376087639) (lf 3408183)) (node (lf 24741763391523) (lf 5704884293) (lf 61029808136231) (lf 3457381))))) (node (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 3020234789) (lf 55531042086981) (lf 128108608643271)) (node (node (lf 11879456905) (lf 15301927012) (lf 11879456905) (lf 11879456905)) (lf 1400875) (lf 663569) (lf 202317119488048)) (node (node (lf 1253401) (lf 13087719478) (lf 1253401) (lf 1253401)) (lf 11215841098488869093392) (lf 123709622509781) (lf 3326211)) (node (node (lf 4228112411) (lf 126458199326806) (lf 4228112411) (lf 4228112411)) (lf 105015911276699) (lf 1008928926708973774) (lf 3211577))) (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 125355869667493) (lf 12101460473105837752328) (lf 7047274537)) (node (node (lf 14161207443) (lf 117657945423896) (lf 14161207443) (lf 14161207443)) (lf 102816082649251) (lf 14698569875) (lf 1859763)) (node (node (lf 119307280507017) (lf 123157785346106) (lf 119307280507017) (lf 119307280507017)) (lf 3691405331) (lf 6241869851) (lf 3490067)) (node (lf 1318945) (lf 4094124061) (lf 12986944727638820388896) (lf 3457353))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (lf 127005338443943) (lf 1053962173398220994) (lf 1630363545429098538)) (node (node (lf 86321931657363) (lf 125354795368476) (lf 86321931657363) (lf 86321931657363)) (lf 130303739076749) (lf 117112149942421) (lf 16712130793)) (node (node (lf 120407194837147) (lf 1695939) (lf 120407194837147) (lf 120407194837147)) (lf 1387141673934684180) (lf 6241869853) (lf 3178785)) (node (lf 106113677893785) (lf 4228309023) (lf 15504023779) (lf 3473749))) (node (node (node (lf 1433759) (lf 12483354682) (lf 1433759) (lf 1433759)) (lf 89464347826477860678582308) (lf 8707854109071898083468) (lf 909419)) (node (node (lf 47832447049751) (lf 16644374568) (lf 47832447049751) (lf 47832447049751)) (lf 7449600047) (lf 8191327264458147414166) (lf 210014640652382)) (node (node (lf 86322065875085) (lf 14362992726) (lf 86322065875085) (lf 86322065875085)) (lf 1107989974220161190) (lf 121510330736797) (lf 3440941)) (node (lf 11208532131) (lf 869299194305052832) (lf 130307766132901) (lf 3375457)))) (node (node (node (node (lf 1597603) (lf 3359083) (lf 1597603) (lf 1597603)) (lf 6778331173) (lf 116561924366530) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 2031751) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747488291) (lf 1728595) (lf 811091)) (node (node (lf 31338296188949) (lf 117659958689846) (lf 31338296188949) (lf 31338296188949)) (lf 106114751766697) (lf 123709622509721) (lf 3490053)) (node (node (lf 6375858207) (lf 16644833376) (lf 6375858207) (lf 6375858207)) (lf 7010609527555859234970) (lf 1843297) (lf 3244351))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (lf 30239724216359) (lf 12101532535098593280008) (lf 7047258153)) (node (node (lf 46730922074131) (lf 16644243480) (lf 46730922074131) (lf 46730922074131)) (lf 1053937981860438178) (lf 51132995625029) (lf 974951)) (node (node (lf 972861642219094152) (lf 1572931) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282388627) (lf 14967087323) (lf 3375385)) (node (lf 53328528777241) (lf 4094009373) (lf 15101305049) (lf 3195211))) (node (node (node (lf 112711552966797) (lf 3539327) (lf 112711552966797) (lf 112711552966797)) (lf 127005875298467) (lf 5167947789) (lf 16846282987)) (node (node (lf 85772108734610) (lf 100066832859176) (lf 85772108734610) (lf 85772108734610)) (lf 8707709976289488486540) (lf 990909030104334484) (lf 16846250171)) (node (node (lf 102815008776339) (lf 14362894422) (lf 102815008776339) (lf 102815008776339)) (lf 34638441930775) (lf 6510321741) (lf 3309863)) (node (lf 106113677861009) (lf 106115691405471) (lf 15504007331) (lf 3408215))) (node (node (node (lf 1187857) (lf 1105987) (lf 1187857) (lf 1187857)) (lf 89464347826477860678565896) (lf 778319) (lf 7449960551)) (node (node (lf 87421443301523) (lf 11543273516) (lf 87421443301523) (lf 87421443301523)) (lf 12819226795) (lf 9076798001593970114710) (lf 1720439936224313406)) (node (node (lf 6936696433977169445004) (lf 15302516836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 9076653868811560468630) (lf 1008927826794610844) (lf 3375413)) (node (lf 11476983971) (lf 680003) (lf 1062977070778040484) (lf 3490145)))) (node (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 6778298373) (lf 6912925767) (lf 9076843046387410583718)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 10994736881380318609451) (lf 6107619411) (lf 2056439)) (node (node (lf 84628054252200188107210772) (lf 16644489270) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 864788446912512144) (lf 136903762026649) (lf 3293453)) (node (lf 12819112095) (lf 9224218816401005428890) (lf 53332690018385) (lf 3547567))) (node (node (node (lf 22541666230281) (lf 3391869) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 1679555) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 102265050841116) (lf 46731190542357) (lf 46731190542357)) (lf 11068316684945203691532) (lf 51132995510293) (lf 7986798647)) (node (node (lf 32437673631771) (lf 14228652116) (lf 32437673631771) (lf 32437673631771)) (lf 4094058517) (lf 14967070931) (lf 3490073)) (node (lf 10625756950164884652048) (lf 106115557073053) (lf 8302034753247350751392) (lf 3342667))) (node (node (node (lf 385031) (lf 10470088732) (lf 385031) (lf 385031)) (lf 8486322024707362447494) (lf 14832771277) (lf 130307900350637)) (node (node (lf 1237015) (lf 13087604776) (lf 1237015) (lf 1237015)) (lf 3288719399) (lf 52232641372183) (lf 3113020)) (node (node (lf 1286173) (lf 15302418532) (lf 1286173) (lf 1286173)) (lf 93696104730989123407855638) (lf 6241755165) (lf 3424553)) (node (lf 8264866511433774596240) (lf 105015911309471) (lf 57731139018789) (lf 3539287))) (node (node (node (lf 3288473609) (lf 1695879) (lf 3288473609) (lf 3288473609)) (lf 128104447402121) (lf 1827023) (lf 131407344681134)) (node (node (lf 118208171548823) (lf 117659287601196) (lf 118208171548823) (lf 118208171548823)) (lf 16040583343) (lf 48934106603545) (lf 3162371)) (node (node (lf 8117414155484147122316) (lf 2031823) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 3825541145) (lf 6510338135) (lf 3506485)) (node (lf 15235113123) (lf 1728707) (lf 1062977070777794724) (lf 3375461)))) (node (node (node (node (lf 1105927) (lf 3506545) (lf 1105927) (lf 1105927)) (lf 125905692598437) (lf 5436399685) (lf 7047274597)) (node (node (lf 12013707411) (lf 13087473688) (lf 12013707411) (lf 12013707411)) (lf 129204361732267) (lf 14698586323) (lf 2056419)) (node (node (lf 88520954929301) (lf 12482895930) (lf 88520954929301) (lf 88520954929301)) (lf 417827) (lf 1117015867454570648) (lf 3260687)) (node (lf 12819095703) (lf 4094124061) (lf 12986944728738600517712) (lf 3342663))) (node (node (node (lf 92919001391241) (lf 3506557) (lf 92919001391241) (lf 92919001391241)) (lf 96218610196643) (lf 1925327) (lf 136355080093864)) (node (node (lf 1946329093) (lf 13892812828) (lf 1946329093) (lf 1946329093)) (lf 130303739125925) (lf 12544200348022960848916) (lf 16712130743)) (node (node (lf 10404369013426501156891) (lf 15436611686) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4093943829) (lf 1810525) (lf 3277083)) (node (lf 106113677910169) (lf 4228341815) (lf 6778806307) (lf 3342675))) (node (node (node (lf 1433745) (lf 11543830572) (lf 1433745) (lf 1433745)) (lf 22542605918217) (lf 13758931085) (lf 130307833036972)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 4228243499) (lf 103367511432038939215052822) (lf 25502122044)) (node (node (lf 85837127663781805736230924) (lf 2031811) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 100617327796375) (lf 121510733455517) (lf 3195179)) (node (lf 2885984291) (lf 12953575613) (lf 1603336999258325028) (lf 3211615))) (node (node (node (lf 5436219409) (lf 14362402902) (lf 5436219409) (lf 5436219409)) (lf 8560081976655523119240) (lf 6510223437) (lf 202317522337872)) (node (node (lf 118209782210711) (lf 16644407340) (lf 118209782210711) (lf 118209782210711)) (lf 3288719401) (lf 6510288981) (lf 3252619)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 6376054815) (lf 3424567)) (node (lf 2751766563) (lf 6778626117) (lf 108203214782563847118798918) (lf 3506533))))) (node (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 24741763391493) (lf 55531042021381) (lf 135805726957799)) (node (node (lf 14026940553) (lf 15435874311) (lf 14026940553) (lf 14026940553)) (lf 32438747504683) (lf 6510223377) (lf 974947)) (node (node (lf 18143619768341) (lf 12214460470) (lf 18143619768341) (lf 18143619768341)) (lf 97318524526761) (lf 136903762043093) (lf 3350935)) (node (node (lf 6375596059) (lf 16644751446) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 1008928926708908190) (lf 3359035))) (node (node (node (lf 1122439) (lf 3473779) (lf 1122439) (lf 1122439)) (lf 1368103) (lf 12101532530699875680264) (lf 7047274537)) (node (node (lf 7748434236364146507923) (lf 123155503644696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129204361715875) (lf 8043744303020015894674) (lf 1728691)) (node (node (lf 119307280490633) (lf 125356808634426) (lf 119307280490633) (lf 119307280490633)) (lf 3959840803) (lf 6376087635) (lf 3178773)) (node (lf 18144022470681) (lf 4094009373) (lf 15101321437) (lf 3490121))) (node (node (node (lf 42334217805837) (lf 3441023) (lf 42334217805837) (lf 42334217805837)) (lf 127005875314855) (lf 1679437) (lf 16040960235)) (node (node (lf 117108257235091) (lf 126454307012636) (lf 117108257235091) (lf 117108257235091)) (lf 6936768500368374268044) (lf 990910679573217476) (lf 16712130777)) (node (node (lf 102814874558611) (lf 14227767363) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674337337364) (lf 53332555767885) (lf 3277089)) (node (lf 123705863938201) (lf 11732412989545260630046) (lf 15772459235) (lf 3490133))) (node (node (node (lf 1695903) (lf 1572871) (lf 1695903) (lf 1695903)) (lf 89464347790445215167578120) (lf 1695823) (lf 909415)) (node (node (lf 84022336846697872777953286) (lf 100067101294636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819243183) (lf 9076798002144061571222) (lf 210014640652350)) (node (node (lf 121506572230805) (lf 15033172047) (lf 121506572230805) (lf 121506572230805)) (lf 1107989974220161174) (lf 1008927827197329612) (lf 3457325)) (node (lf 11476967587) (lf 1597507) (lf 128108474179749) (lf 3408225)))) (node (node (node (node (lf 106663500726406) (lf 3457387) (lf 106663500726406) (lf 106663500726406)) (lf 55528088969221) (lf 125358017388738) (lf 9076870068535266394310)) (node (node (lf 1204243) (lf 85772107743256) (lf 1204243) (lf 1204243)) (lf 58827831894059) (lf 5839167571) (lf 811059)) (node (node (lf 31337759285257) (lf 123157516910646) (lf 31337759285257) (lf 31337759285257)) (lf 97318390276241) (lf 136903762043033) (lf 3514795)) (node (node (lf 86441664369572614550798358) (lf 126459138850916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9224227824150620029098) (lf 53332690051161) (lf 3277119))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 56628003282983) (lf 745549) (lf 860201)) (node (node (lf 1946329107) (lf 92369446043676) (lf 1946329107) (lf 1946329107)) (lf 1053944579064422562) (lf 51132995624981) (lf 974935)) (node (node (lf 972865490711134344) (lf 1597632) (lf 972865490711134344) (lf 972865490711134344)) (lf 12550824099) (lf 14832853203) (lf 3408153)) (node (lf 53328528777233) (lf 106115557187757) (lf 15101305041) (lf 3244363))) (node (node (node (lf 112160656195725) (lf 10200743943) (lf 112160656195725) (lf 112160656195725)) (lf 127005875364007) (lf 6241755149) (lf 16040943787)) (node (node (lf 116558434312338) (lf 102265856147496) (lf 116558434312338) (lf 116558434312338)) (lf 8707709974640019669132) (lf 990910679573102740) (lf 16846119099)) (node (node (lf 120409073868947) (lf 15033172035) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 6510321693) (lf 3326247)) (node (lf 123705863905425) (lf 106115691372719) (lf 15772442787) (lf 3424599))) (node (node (node (lf 2214731789) (lf 1597575) (lf 2214731789) (lf 2214731789)) (lf 97318121824421) (lf 909391) (lf 7449927727)) (node (node (lf 100615582834835) (lf 13087637548) (lf 100615582834835) (lf 100615582834835)) (lf 16040452267) (lf 1777753) (lf 16711950529)) (node (node (lf 8117288054694580748428) (lf 15435874383) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 3825655849) (lf 1826911) (lf 3391797)) (node (lf 12013854883) (lf 811075) (lf 8707908163813707907236) (lf 3514795)))) (node (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 95119098552483) (lf 98531217821735768159698950) (lf 9076870068535266164902)) (node (node (lf 82814444134824463330082835) (lf 102264782405656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 10994736881380318601250) (lf 5839151123) (lf 2023651)) (node (node (lf 84628054252196339615170568) (lf 12886425658) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1466419) (lf 136904298930329) (lf 3162383)) (node (lf 10671579287) (lf 9224227823600260169882) (lf 53332689952801) (lf 3227973))) (node (node (node (lf 1677860873) (lf 3416479) (lf 1677860873) (lf 1677860873)) (lf 88858040197222780681601030) (lf 1794253) (lf 136904835899561)) (node (node (lf 1677893637) (lf 12886179868) (lf 1677893637) (lf 1677893637)) (lf 11068316686594672459788) (lf 12544200349672429731908) (lf 7986667575)) (node (node (lf 32437539397651) (lf 14362869846) (lf 32437539397651) (lf 32437539397651)) (lf 4094107685) (lf 16846151899) (lf 3522841)) (node (lf 10625756950164884619280) (lf 103916332482716) (lf 1859683) (lf 3490125))) (node (node (node (lf 9961593105864873607174) (lf 11274616839) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8486322024707295297670) (lf 15906513101) (lf 130307497500845)) (node (node (lf 30238247673875) (lf 11274936360) (lf 30238247673875) (lf 30238247673875)) (lf 4228259887) (lf 103367511432038939215151174) (lf 25502122044)) (node (node (lf 15944730714125) (lf 15435874371) (lf 15944730714125) (lf 15944730714125)) (lf 93696104703966975552176150) (lf 105180088500219139439820828) (lf 3457321)) (node (lf 8265006124671624741008) (lf 864796144299262110) (lf 1603338648727339076) (lf 3359067))) (node (node (node (lf 5435957257) (lf 14227767303) (lf 5435957257) (lf 5435957257)) (lf 128104447385737) (lf 1958095) (lf 131407076245678)) (node (node (lf 118209782161559) (lf 123156845821996) (lf 118209782161559) (lf 118209782161559)) (lf 8781505959783715651750) (lf 6510288983) (lf 3187075)) (node (node (lf 8117414157133615890572) (lf 117661971955796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1405154423445192728) (lf 53332690001951) (lf 3522869)) (node (lf 8338730055520019054755) (lf 1859779) (lf 1892455) (lf 3391845)))) (node (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (lf 94569275629730) (lf 5973352519) (lf 7047274597)) (node (node (lf 14161191059) (lf 10201194520) (lf 14161191059) (lf 14161191059)) (lf 102815948431523) (lf 14295916691) (lf 2056403)) (node (node (lf 84122774184073) (lf 13893058618) (lf 84122774184073) (lf 84122774184073)) (lf 417811) (lf 1794139) (lf 3293455)) (node (lf 14966579351) (lf 499771) (lf 12986944728738600517664) (lf 3375433))) (node (node (node (lf 83572548509830) (lf 3539325) (lf 83572548509830) (lf 83572548509830)) (lf 100616656707747) (lf 1794243) (lf 136355080077480)) (node (node (lf 5704491029) (lf 116558702215196) (lf 5704491029) (lf 5704491029)) (lf 130303739125901) (lf 12544200349672429617172) (lf 16577781975)) (node (node (lf 10404369013426501148690) (lf 2031808) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1387141674337452068) (lf 53332555817045) (lf 3293467)) (node (lf 123705863954585) (lf 4228341807) (lf 7181492323) (lf 3375445))) (node (node (node (lf 1695889) (lf 12214255623) (lf 1695889) (lf 1695889)) (lf 31339370061863) (lf 15906611405) (lf 130307430383788)) (node (node (lf 47832447000599) (lf 123156577386536) (lf 47832447000599) (lf 47832447000599)) (lf 7449468971) (lf 119311441649815) (lf 7986864223)) (node (node (lf 88521223397525) (lf 14227767375) (lf 88521223397525) (lf 88521223397525)) (lf 105015642742935) (lf 123709890928845) (lf 3244331)) (node (lf 2886000675) (lf 12953575601) (lf 1603338648727093284) (lf 3277151))) (node (node (node (lf 9731940489) (lf 15033171975) (lf 9731940489) (lf 9731940489)) (lf 1044928033423917192) (lf 5436448785) (lf 202317522337840)) (node (node (lf 6715326495144419672198) (lf 102266795671606) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3288703017) (lf 53332287332377) (lf 3260675)) (node (node (lf 4228128799) (lf 16644735060) (lf 4228128799) (lf 4228128799)) (lf 11584825526706189451290) (lf 105784551419033653416149022) (lf 3473719)) (node (lf 55528088969251) (lf 6778691653) (lf 108203214782563847118798886) (lf 3539301))))) (node (node (node (node (node (lf 1335443) (lf 3506535) (lf 1335443) (lf 1335443)) (lf 55528357437477) (lf 97926681115943859833552900) (lf 131407277777095)) (node (node (lf 11879587985) (lf 15436144742) (lf 11879587985) (lf 11879587985)) (lf 32438613270563) (lf 123159329751244) (lf 974931)) (node (node (lf 13745439023113) (lf 13893025846) (lf 13745439023113) (lf 13745439023113)) (lf 106114751783085) (lf 119311441764505) (lf 3449251)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 138001528610987) (lf 1008928926440472734) (lf 3391803))) (node (node (node (lf 1237127) (lf 3506547) (lf 1237127) (lf 1237127)) (lf 30239321546787) (lf 12101532535097922191368) (lf 860261)) (node (node (lf 1220629) (lf 125354526933016) (lf 1220629) (lf 1220629)) (lf 129205167055019) (lf 1744981) (lf 1126035161941164210)) (node (node (lf 720660063086346376) (lf 126456320278586) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550856883) (lf 6376087579) (lf 3211543)) (node (lf 53328528793629) (lf 499757) (lf 15101321433) (lf 3539273))) (node (node (node (lf 9887797112474236461060) (lf 3473791) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100617059360931) (lf 5436448837) (lf 15906726059)) (node (node (lf 117108525670547) (lf 16644276252) (lf 117108525670547) (lf 117108525670547)) (lf 8707709976289488486564) (lf 990910679573217428) (lf 16712016089)) (node (node (lf 120407060603027) (lf 14228676692) (lf 120407060603027) (lf 120407060603027)) (lf 1499191) (lf 6510321749) (lf 3359011)) (node (lf 106113677893777) (lf 106115691405495) (lf 15369789603) (lf 3539285))) (node (node (node (lf 1695919) (lf 1572999) (lf 1695919) (lf 1695919)) (lf 89464347826474012186542088) (lf 663631) (lf 7449927727)) (node (node (lf 84023517438318590189256710) (lf 102266124582956) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040468655) (lf 9076770979996205891734) (lf 210014640521278)) (node (node (lf 121506840682637) (lf 15034081376) (lf 121506840682637) (lf 121506840682637)) (lf 1107986125593821334) (lf 1008927827197329564) (lf 3522861)) (node (lf 12013838499) (lf 565315) (lf 130307497435301) (lf 3440993)))) (node (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (lf 3020201989) (lf 125358554259650) (lf 9076870068535266394278)) (node (node (lf 1543675923) (lf 92369177608216) (lf 1543675923) (lf 1543675923)) (lf 10994520702001000833058) (lf 6107603027) (lf 679987)) (node (node (lf 48929945329673) (lf 125356540198966) (lf 48929945329673) (lf 48929945329673)) (lf 106114751766673) (lf 136904298930389) (lf 3547567)) (node (node (lf 10805829787) (lf 16644866148) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029082) (lf 53332690051153) (lf 3309887))) (node (node (node (lf 22541666164741) (lf 3219847) (lf 22541666164741) (lf 22541666164741)) (lf 56628540153895) (lf 12175328519692063703106) (lf 136904835916005)) (node (node (lf 5704425491) (lf 94568469331996) (lf 5704425491) (lf 5704425491)) (lf 1417261) (lf 46734814781461) (lf 974903)) (node (node (lf 972865490711117960) (lf 1572943) (lf 972865490711117960) (lf 972865490711117960)) (lf 12550824083) (lf 16846135515) (lf 3424537)) (node (lf 53328528744465) (lf 106115557187741) (lf 15101304993) (lf 3260747))) (node (node (node (lf 112161729937549) (lf 10201653272) (lf 112161729937549) (lf 112161729937549)) (lf 6715398561535624495238) (lf 12249052440094493409292) (lf 16846250155)) (node (node (lf 116558702747794) (lf 12886278184) (lf 116558702747794) (lf 116558702747794)) (lf 8707709976289488437388) (lf 1761367) (lf 138004414546106)) (node (node (lf 981871590655615122) (lf 15033983072) (lf 981871590655615122) (lf 981871590655615122)) (lf 65425170161703) (lf 6241820749) (lf 3375401)) (node (lf 123708011454617) (lf 106115691372703) (lf 1876069) (lf 3473751))) (node (node (node (lf 5435957261) (lf 1695751) (lf 5435957261) (lf 5435957261)) (lf 92919941079177) (lf 1712335) (lf 131407411994799)) (node (node (lf 118207768879251) (lf 13892943916) (lf 118207768879251) (lf 118207768879251)) (lf 12819226791) (lf 53332287348821) (lf 2031840)) (node (node (lf 8117414157133615939732) (lf 15436734566) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655833) (lf 53332690034775) (lf 3424565)) (node (lf 15235080355) (lf 1614019) (lf 1044961022799544484) (lf 3539297)))) (node (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 125905424130211) (lf 963883583311200390) (lf 9076870067985174806694)) (node (node (lf 10134659219) (lf 12886147096) (lf 10134659219) (lf 10134659219)) (lf 96218878664867) (lf 102157552558725185994768402) (lf 2023635)) (node (node (lf 84628054252200188107210760) (lf 12482797626) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 450611) (lf 1117015867454570708) (lf 3211535)) (node (lf 12819095707) (lf 1548349) (lf 53332555800657) (lf 3211591))) (node (node (node (lf 2751602697) (lf 3441021) (lf 2751602697) (lf 2751602697)) (lf 88859811084653856798556166) (lf 1925325) (lf 136355080093924)) (node (node (lf 46730922074117) (lf 10469531676) (lf 46730922074117) (lf 46730922074117)) (lf 97318390292645) (lf 12544200349672429731860) (lf 16712130791)) (node (node (lf 50031738724379) (lf 15033958496) (lf 50031738724379) (lf 50031738724379)) (lf 4094107669) (lf 14967070875) (lf 3162395)) (node (lf 88521357631641) (lf 105565801250972) (lf 6913040483) (lf 3227987))) (node (node (node (lf 1187975) (lf 11275395112) (lf 1187975) (lf 1187975)) (lf 1384489) (lf 14832738501) (lf 130307833233612)) (node (node (lf 47830433718291) (lf 13892911144) (lf 47830433718291) (lf 47830433718291)) (lf 7449485359) (lf 103367511432038939215151126) (lf 25502122044)) (node (node (lf 85837127663781805736280084) (lf 15436636262) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93696104730988573316399126) (lf 123709890978005) (lf 3506473)) (node (lf 1335331) (lf 864796144030826654) (lf 1603338648727339044) (lf 3490139))) (node (node (node (lf 3288604689) (lf 14228185172) (lf 3288604689) (lf 3288604689)) (lf 792726454291169416) (lf 1712209) (lf 7449944113)) (node (node (lf 100615985488019) (lf 125355869110316) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 53332287348761) (lf 3195139)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (lf 1531963) (lf 6510338079) (lf 3359031)) (node (lf 1351717) (lf 1613893) (lf 61029808365639) (lf 3424613)))) (node (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 125355601207458) (lf 5436383241) (lf 57731273498665)) (node (node (lf 10403111059) (lf 13892780056) (lf 10403111059) (lf 10403111059)) (lf 129204227498147) (lf 14698602707) (lf 2056371)) (node (node (lf 88520954929289) (lf 116560715481146) (lf 88520954929289) (lf 88520954929289)) (lf 3959873587) (lf 6376104027) (lf 3326223)) (node (lf 14966841503) (lf 33539064438813) (lf 12986944728738600452128) (lf 3408201))) (node (node (node (lf 92368641532038) (lf 3359103) (lf 92368641532038) (lf 92368641532038)) (lf 127004935774371) (lf 1925315) (lf 1925227)) (node (node (lf 5704425477) (lf 117658213859356) (lf 5704425477) (lf 5704425477)) (lf 97318390243469) (lf 119311307530437) (lf 16577781943)) (node (node (lf 87421711769747) (lf 1695811) (lf 87421711769747) (lf 87421711769747)) (lf 1387141674337452052) (lf 6510321755) (lf 3522845)) (node (lf 123708011454623) (lf 4228341791) (lf 6913024035) (lf 3391829))) (node (node (node (lf 1302663) (lf 12214919222) (lf 1302663) (lf 1302663)) (lf 26940786647049) (lf 14832738445) (lf 1957999)) (node (node (lf 30238650327059) (lf 125355600674856) (lf 30238650327059) (lf 30238650327059)) (lf 4228243495) (lf 122609976533143) (lf 7986864191)) (node (node (lf 88521223397517) (lf 14228774996) (lf 88521223397517) (lf 88521223397517)) (lf 135802505322663) (lf 123709890928797) (lf 3309867)) (node (lf 6644129827) (lf 12953575585) (lf 128108474425541) (lf 3318163))) (node (node (node (lf 10805715085) (lf 15033491552) (lf 10805715085) (lf 10805715085)) (lf 1044931881915957384) (lf 794705) (lf 202317522141232)) (node (node (lf 7895918115861830975622) (lf 12886392886) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3288702993) (lf 5973385241) (lf 3285391)) (node (node (lf 6375612447) (lf 123159664394326) (lf 6375612447) (lf 6375612447)) (lf 138001394393259) (lf 123710025195735) (lf 3506487)) (node (lf 3020202019) (lf 5704818693) (lf 108203214755541699262988326) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a142eb4b4b864e0ebc1c74b49891a13625a3c4410ac92d1623f86828ad7170c30645678ad610d42b34b438d121a1c5964b4190c601a259fc0d30ada1392198c68f066212e259ec215053a0b1259dc29d03e92ce60a2816e966f0c641ce8342966b124c2b784d4966701240e081748f2b20a43ca4a2d81aa04523e6ca2d0f992cc627384e9093e1612597c9af10612cb619f89d3096d2cae2a686d48f671ecc2174b29841618a41354b2782321db419f4b25862e0d52591c69709891206240842894770d9c1b282ef14752c8658687c10da92c7e3658aa0963b0e7436a4b1b8d42185a58cc68d0db22c5e3fc85d6962b123427883fd09722c4e52185d4962318841ff8b0f0bfe17ec1188661133d2c3e2de85bf133d2c362a384b695fb00b457e4b0b81b203544d54b0984162c1e18b8340936b0e744da4a2787fa289a582c34116071a3c25b4a358ada13aa3aaca350ea92c0636c8aff8f8212da57ec22504d12bee3698af993fa1a0a57bc23d141d2bd606e86b506a52bce31a85ee95e3071c5224aef87c62bb6187830700d12666181899900a92bae3fc85d4949706ac2d14a3f8da21fe652587f88e6b140456e4733947e1cca397c82b0e5d1c3e38787348e2f1c5c02a4ae993361e7a573c41315cb16dc2fd419983320542571c04b05991c26384875495c309141b1475390561d4a56fc0d307720d9256ec47f0b45276607c83668f5b1eb421747bf93b21efa56dc5dd0fea1d42513c5b70ba9207e2db848d0d6212e451387bd1082207a56cc0f509cd2b5e1fe86270bb92ae604f8ab895ab14343644ad3817a1524567c4fb159d2b461fe8a2a959f0ff425e4acd81ea0d92565c3b906c52b261fb84bc958f13fc01c8118958b18c42f54ac3809605d2560c0b909712afe17b83e2823f047c13b4abd847a0d8a3ecc4090be10816102826a8f5f1f6437fc42f0dfe1eba55dc04b059d2ae60ca8150956f1fb43994a998b8618c454c4ab58c5a11fc2144ab381ea0d9a558c6b3045e0d42557c3bb0d5e29943694aad8c3217542ee85b70422082c47c863311912aae3188278954f1a9c1ca849b154d2aa61c6838b0d9a2a9e0ca814e954b08bc3128266954702e41a247c990821f22550c327078e0e3a392c3a706791bce38d880f0f19030600080c10de620b43924a9f8812131254ec57f093e138254dc0f100d127564ea87849533085c2f5483f907e21043b54a978c961a9a3d4c2450c1d1bd637a87a9085d2a5633285730dd12a4e41786f695230c641ce8343151f1f1436942ed8c8a19cc17982ed07192a360cc85370b092a2e24684d69513109c03a8420950f1a243734a858416263a541c1c3038a24da540c6930d9129fe17882e704fd1f0641b876f90561f02383c76f0e0e20dc36a4a7d861629c253dc6af07760d4a53cca7500d205041e9838e94eb0a6453a4a778cca19ea3d5c7ab085d29d61e8838c94e705040d04a71842a09da537c29d072529161e48a4494db15cc3734a6b831e29561c7839303262952534c30500d1148e29385230b3d299e1e783e294cb1b9c531c9f51061298613f81e3050128662a385a28fff28643ff4a5f862a0c5c18c8893112a1aec52ec3c706c9296e120806894b3274c25c4a578d761b2252ac2eb00d1294e2e185e894a31a542f54a4f86ca2936349838e8ecb0ad43b286d29497206441c427b842a0c1411d827a949308f41948366948f073c28a812c88c3269c2ec404d858a0b1c230804c948b0f2c0344a438ff220643e14a39848228e41e68a418d320da251fc7ed107528f61728a3b832601a251cc3cd06c128de184824104fd28d638487708e7f1c3c39f4765907220643b24a33861201a2518c8130feb20d43fa4a2f8936131a516c7070fcd28ae24684b894530ea44e74a0194021efa3adc82f0eb5251e4a3800c944f12343484a258d421312511c87712be01a23fbc82b0fed246648c8863001928863718a1f93ea1f8a50ec355143726b43a74a199082204250bc3bb0dcd285608987778eee21043954a1380aa10bc38b882f0f5528462208568941f0d8c1b3819b01fd28361fb84c894171a8425f85ee9413143c503c55f098d1fae3f687ea940b144c3644a038b3a20ce4198a01906a1f924ffc49909cd27f64d9881293f71b8c4fcc9f51021200e41588028f031c3c3c049f78fe627d6420883e93e7200c415884493e31ffc2fe49ef8b8618c430749ed832a027c07e49eb8cca19f24f4c56d0dc5279e422877b90561dea4f2c84513c720ac3e649e189361a9a4efc22f0bf91dd6387877493bb126427049db822a1db63b689d9906a1cb24ebc6910daa207c4eac8411061274e386877293a3031424e84c6939f154436a49cd903e1a424e5c6b30bfa1a341aa49c980920b3a38fc79b0e0b0154382871e938f012403449c58a9a16724e1c203067927061d389bf84220cf24dec1eb04a926ee1fb84b89373082c19e49b78db20cfc3e2c99d106d1c3638687c4936b0c6419f49b3906a20ca251c4a30d4d26c63f989af90821ffa4d6c8410eed26ae00080550dee20bc38b46fb80021be637d86f89353175c4d3c771134b20643fc49a3862e0cfa4d0c8350f7d267e000842f0df220a43d6499d8e0e1dba4cdc8350ed9266638a882d0ed1265e492891f07fa12d221fc43f0019265611986670bf9264e26b868f06a5) (ReplayFast.packedGroup 6 0x13625e9c2fd0d052f463418bcf8ea6205238fc4690e3e10525e6c6b70d72260a5e5c62f0b862f262f785eb178f11642054bc58d5e0d425c8c8d511a226aa5c5c195013e0402588c3b100920b12549c69d098d29ee4a6896510fa26aa379c2250de60d5253cc327053a085411e81f50d2a0d9c1b180f107a201a401d830d04ed29361e383ad14d60f8c1838aed01e22932535c30b07c52936193836106ca1a4c35f838d053a09424dec29d1752002a4adc32f172200224abc99b0ef1254e3668538870b0eb41c283dd0595253e27184e50d7a10624a5c5c50d4d251e197832d0879250e0a486cd14f5250618d831d0df524b64818b9d0596116c265490388ba116426543d382820f4c1c548ed875a0c1c187887e91a71a6452648b98ae215cc3d986ff0e321c0c2dd89cc91370cbc24e80eb0296029243fca4500d205041c5414d8a621b340a68877865a0e4a436c69d099121a635284ca90a722b410588c290830c5c1a94835862e0d420a6c6cd087a053419783928c23184434a8614829b053421e482f80122082416c3ef099520ae14c829d0f7601a2414c6b31621209e1d88a78904b017c53548238d6a2a4a006c87f0019203e427880e901b222c406480b90be202a402c8671009208643b89468fe321ec3f847ed910e1fb23efc8530fbd1f5e44187d68fab215c3ea47d190b61f42221c87308851eae43887aa8f23006c3c843f180560fc21f2c86b07c920661798b6e902f00a44de441788e2105a20cc47108311eee43987ba882b11a41f48414888721b4221400b8016110a004c009088500364a7800c901f226c006480d92b60032405c90300192016496800c8fe3252c00647ed92ae00323efc8b900191f5e4a9800c8fab234c00647d191da00323ddc94300191eae4a0800c8f2321a4006443d887a00321f8c3f100190f961f2800c87e70fcc0064433886600321f7c3ef00190fd61fa800c8e071e44381474d8f221d32217c7df085d01563ef805480031f7c000473d8fbe1cf2389c7df0e251bf640786fc892f20a424b479990521e623c9c82f0f551bde41786f68e1720b43854737905a1cda0c6c79303191d663c987588ecf1e4c3b3474790561d1a3d0c82b0f411d0641a87408e431fb4390444f8fda113a38ac7ed0e2900663f680188f731fb43e847a58fda1e92391c8190e451ede40c88168f6b206440247a390321e8a321c8410c8514a6420852883c321040f0409590820252348c8250d211ec641386908e8f208c348474190421a42321c80b0c851c8e40686428afb1fc42be45298faa14a2390c7d70a51125e3db84968e3b1eec24b47198f72125a227c7b5089d10be3d8842e83c31d1c0f0418d8e82063204ac72101291c56391809480ab1c7402a470b8e2a0152380c71900a90066385801880031c0400046fd8dfa0002381c70300012dbe322867296230fe4588441b89ea106a585c01f161529e61938a78961f0fb458742ed88ea0bb2535c06514d52a4e2798a92949f0c9c52749958d6626525a5c1b716dd29ee1e38b4a8bdb18c42f64a75864e29d22e0c31f14f508e60108238846b008411a40e5803e039211bc021046d125e1f584968afb0fb42e0448988d615f2203c3e7080d1056011841481d3007c07440e7803e039a205c3ef081500fe012803e807b009401e446f88de1222243c46f090d03fe01380fe8203009c08040fd804e03f24dec2e91379094e014825284a300a4128424f8052093a12ac02904a916162398584894b0fcc252440d87de1032207c3ef081d19c623a86708ce711d4339467588ea19d22c4c4730b11161e23985868b0711cc2c1441787e2105a20cc3f1083101060128040951b11cc54649ed804e27b23b0c46b052215f45c58760978719945e0c5b70bf92a4e24680dd09ad0e461c880548e4f0004549872696ff15445bf4bbf863a0c6c10486fa977b1b9433e82fb0dc619f40c583010d3f1a7c1e24bbb844a03741aa4bb981ba248237bc6f700011e1e3c38835108529f601d8a7c976f08bc1334bb58cf61a0c3318301142528f614f82c68f1320f41bd87930f111e164208784810f021c51e4bb38b8e07d25d8c68d0bad2ebe07c8364939b21044e64bad8002170438187910fe12eae14e838c97531b2c1c64ba7853e07d25d2c0bf0df304e400086f90e712e8e1c282c4974315b42704b9f8d8203ec1b24b0396060cfa5cec45d08be0b2a5cdc0f509c52d0648e8b4097332ae40944b97864e2e561d88b9097270c9c5c8c6cb05420e325c7c3a9073a22ca5c6c57b0af2284a5c4cb8900a92e2e3c887e08837166c20d84d4836301540d88b898e2a20b43a14b878d7a27ba5c2c21b0be52e0e02d805907b12e06332892696ff0ea405e89b68e3708bc274c6650c01138e271869709d11bce06981288d3f1bcc02a4391901e1c6a1c5c3910d3e0e2a5bec65f0c292dee10588f696f30eec4914b7788ba15925bac31715612dce491857312412dc6024816a93e321044f84b6f818603ac0944b6d86822dae3aa826296d303bc27245ed8436170c2f64b67891a12da52dc36506c603c452d4b6581ea04a25b1c24106c52d861e6836296bf070c0e7856696bb0ee432f86e496b714b429584e096b3034c26b4b57879e0f340344b558422080c46f4b53805200ac30a4b51862e270a519c31114652d3e01d808a969b)) (q (ReplayFast.packedGroup 6 0x67c5cf4d4988261802388c40b0bd11c2e3858711008d351e31385c31249351621a840c9a8713743094d418a8a0fe46348a01940212d269fc499098934f62b98c010e3e0fec2104a958cca248c4908b73152a104c42488470f721ed426a8d3b8d1617ea67cc4ed0a0213ec44a891f01ea33e4305836897d712145f54d3981ba34de27b8af50d1e135a615c20b185534d620884da9a6711fc316868093730c5c4dc4d318cca34be53b87ff0bf534b63328a209a5717ec401884519c934a630c8917123618bc4928b09041611fc01c85010ee61dc455b87a50e1204545ff842b04ce10045ec477786aa1ddc08a4d27891a12dc26a8d2593421f2a691c2fd17f91d563aa8bfc94b302e452c4d21891a129c27889969a3f188c117866506aa33fc2fe4d1d932a2c2a68dc27904fa020c01e4d199246345e37689149a2b1ee440347e98f461fa2689c219087d34462e186129a1f034c2b6894e9a1b1a9426346d78dae27f433f4d0b872a0e341d7814e8dfb1d1c41b40e786aa0d4437e81870e52039a57fc0b30aa22bfc4e74d09873a2452683c6b90a0a2772681c2e91a053416109834097570cb45d54ccd865e05141c7482395ea33344114d0383d60aaa680c5b7162930e61938a5c94b30dcc1058c390d1a1a2c52c83409873082c61c4cff8f6a1df267ec40d098933ee436845715252a6e5ab836306ca093454d4cf98d8203d44ff4cf7855207d267ac32906560fba190c32106461bda679c6a1099133c637189f90cf533be43086ed124613f42a38039198211fc492862f124e19943558a210ae63152676c6d313fa19f2675c72f0fcd33a66138ce7934a20e43694ce58d5a15cc3714ce38da633864fe867a99bf082c66ec6d30f8a0cf2616c6ad0f9227d426a8c2d0dc5336e27d84bd18860fe45094cd389f6151c36a88370fee1dbc6694cb9873a32e466cc7c51639335e35b86130c1a3356178824e8f7f1efc08a4cd387fa18ac668c5d50d1612d2656c48f0a8232b436a4ccf85fa2bea666c7b90efd2f1e60b8bc70bdd2886510859a999723d41d988c099931bb44c44a2b89e628aa657c4fd0a8e32bc3684cc78f461f0a662c4f316cd330e27e8485035e2862660c4fd0c5200e465fc3fd197532f62a3848d0d5a15cc58684d7020a16724f3c3bb063e29b44f38af498ab11fc31686d1106e20e441d87a10f6e1fac55a86830cf6166c17d83010cca315265dc54708fe1b4421587a1106d32e61b98c7e996f13f45864cb5863e0eec5588cb393ce302a658c3a711cd32be41b876f097932b641b876f0969272618789c89957124425c4ca98b72309a653c17b03121672652c1a9022d273e1d189ce994705ec08a4ca18b72175264fc68b0bfd32763d685bb0df5316e3c98c7d18b6284a64dc6bf0b96092c3074c9987761b9264bc48f096932560d480d9022d324e33186e48f5f0f8c5cf8aec8aab1ebc2aa4c918a9e1b42647c0790d053236233846b0b3531ee1f583e709690816233846d0cf507e62dd8c7a805f07e437d802f040907e60fc822704c5322e1a88bd906a532262e385f0990f09ac0ec8268990b08e41344c838ada1b9a417c95f105d320611285fc98ff0c645f74c7d87860f0438b4c7b83fa175a63cc1f717f931de0d685a298eb317c18f890098e714f42ce4c7188ce11b43404c6f8fd61682636c3f307ea1a9a635c2fb0d0531a623d85450b35319e244848f0a3e12da632c48d09221c9c0744c6382fa05fc3734b89971206ca630c46d08d61b8a62fc3eb07da273261fc577187d31761de8c5b8cd21b9262ccc470bba100c3c94c578cbe183a62ac5770e3d314e3328c12982306ac2a4847f1821314660583b907c5313e3168b44989b15b4625c6650d561b8a624c09901991ba62d086790dd1311e2dc85d6988b034c0894c43891e14f425b4c418cc619f261fc3bf0dcd118e23b84628627018c02c8312987b27e433e4c3b890a168261cc5d90ffa1fec3ba870d06821a3c5604c378772302a5fbc93117ed30d630b896e986724dc284893496f7080c5bd4c31803e007408a4c2f84062ff2602cc050dc5307660e84e6985b104432f860c985716dc30f85d698531fd43cf4c27840e175a612c36306ce066c611c09701fd308626b87c90e55307e3fa85d6896711fc340881d102a206c38784b2946328c433e4c1d81f616142704c1198221a0260dc2fd11d130661778250982f170c31785ea982b183430982f10ce5304e37189e509a9304640d87eb0b45303e3db8682981b0fdc208842094db1ab45364c0b8d5619943724c098f422052603c22504cd2a9605c837106821dc43848039154a02e41b883410ee61dc455b87a50e120dc427e8bff007218b45638267156a06a4115871e980b2ad4601c7a11089255e4ab8340980315c42bb8a1297ff00cc0d7811897fb00e4316826a96372c6c2754bfb805e099a04ac49101aa02525fcc491096d2fde005800910092fd63ac87a697db2fb408c4bf397da2ad25f8c6af045619a41a889e70dc92fbe05c833e97db1e8c3984beb88f6284a5f4c64117cf00043af829089671e843f584fd007218b423f8ac7085612cc2d14be593ea1b925f1c41117c300e455a4bdf801600243ef4bdd8072140455a482f801620ba5ecc22b17b12f6e005800910190a1614289aa97b3089c5854bd787fe12f25eac77f0f72) (ReplayFast.packedGroup 6 0x19dc2c584cf180635fc466862d022235aa0f0c4bf19ea1a9a088cd7f119a18b46168895007211fc2538d931236245c6c5842f0ebe1eb43ca8cef0c2a08940888c0310c2360433483a7015202d44a0833b05261bec133874f0eae07843d285bb080e10aa6c5c6631b02362a6cac6230cce1a026c9c58b0cee133c601854b08f61b4441d87eb16e6166a6c8c53f0cee15bc6018d8f88fe20ca6c6c9b30da133be6778d8b919a35fe33b8d7f0c2936265b98d878cca1b8a677c58b0cee133c61688950d7624546c3891f19de14643644d879236245c6c086630f5a1e5430a8225022230b444a8c0310c2129c01c847f0c5a361c39887090f46099c215820b002e101a6c3cbff023206a465e4d818cee15cc356847f0c5a33c265ec6690cc6284a5dfc345177e0cfa602c7eb1a9d2c86246854716412a5624680b91619280e50186d48c2b185465e88cd0b1619dc2678c2d112a300c35d88630c322dcc3568417007211fc54a89270c5e2494678865f0c2e16d43518d5906c61fcc1dc89f50dcd2a5635684cf1529185665e88cd0cee133c616889518061aec4318417007218543518613124e1ac454ac4130b162dcc3328c048c2b32f4466858b0cee133c60186bb06c60ee448a83cd0d5a18b454a89270c2618546b2c5c90ce532f635d858b0cee133c61688951806218c48a8b731b0e210c42489a10f721fac65e89c5123e22cc23f8d4f0b36068c29d8d65141e0d8c1b380c707b6027c0b741118cee30b444a89150dda248c1b988cd022218d45b0cd851249044660189150dda248c61688950cee133c5b98d810d76218c1b988cd1b0e21243f587a5082e11fc6a781111ae2249c48c86130c921a8c5b086729b0f1ab435d86e719ca0ee432f866506c6249c35186330c1d361635686190c66249c2db847f1a63104c6984d838c6a086c13c4d81922a1bb44918677185a22541b988cd1aff09144938d7d8cca33946bdc8471ae71edc6b7c47f198f188453b49c58356271248cc6330c291ea611286008cef24843d4891f0cee24543768923185a22546018861122e246c48c88cd0c5a27ea48ccc03185a225448a86ed1246043449286bb12321b246638621124e170c122861309ba35ba663c861122e246c4fd4cbb998e10aa4fdc47f0a8e1b4441b883910761dbc3db87eb0cf6330c2d186690cc6042c0d48cda821b0ff43138caf021a32ea48cc6351af224923d4c921122a1bb449186bb10c61414364861908fe1ea431989270832199435589dd14ee15b44fd47a99242245437689230d761414364847f0c32126461688951806218c46680390f5218bc49384190cca1aac4ee8c1d0ada14ac37184c510920fdc3d2842a8f532334490849910c6218431c8c550a76153426284c71166031c2068cf5123210d421b85cb0d9e1a9a33bc9150dda248c2a386d1185a225448a86ed124619dc1cb8d79124a1ea417b847f0a8e300c418883b1ae627d43f588cd0b4618d40d183e30772302c493824504f2086c6584d7987fa02e465747a9922a1bb4491847f0a8e1ea4492862715f21b423d4c9150dda248c23f8547185a225460186bb0da220e46b987b7119a1a0c33f86350f5135d631a830b04360a044e4803c8cef245437689230a8e30b444a8c030d761b5441c87b71ae6233433b847f1686249431a8b43124a2bec33f87a98c42197c49385c30f512d0e3138afa944f186c5134677980630b444a89150dda248c2a386d510761fac66188370f4220f43ba883113ea0d1c4308917123611fc2d1859b035215c45a183910f1a0f146ba8c0b0cc619dc38f8a131aef0fe42104d758dca1a245f74b438cd20b5437280b9168535ce37689230a8e218401c8c54985b345c6164c09806e120c6b88c090d0127ce60589f30c01354e5738b2f965e1b4a616cc030d76248c6a9850d0d8e144c490891f0a8e12345b986ad08fe166c51087e30fca19944d089271a42170c61640e5811e03926b8c621082610a26adc921091a248c2a38b730d5a1b54418883710761f243b787eb083612d26a9c6bb0d92356c48a80f50d7624740cf8d530c1635be6b283669ab71aec36486191246300c6ad89270c66233423f8d6d9ad60e5c48a8b731ada20ce36888330b3535b629d854d0a8e22cc48f80c9038604bc0ba807d007d35ae491847f1242218448b891b0da6338c57d8831107220ec16b89f50f6e1fac5b98a6d1a9e166c0be854b0a7e2ed23e6c7cd09a9356e35d86c91246356c48a4d698a76153426380c911652b9630d86ab0cca2b925e1c61b17852b9e356866515cd359619583291231300e48a86ed1246359444a84ed0d7613ec27a891f1242126407a8c030d9213946a983cf0b0a18bc6b3c4350a5633f26b2c9150dda14044914d638ada27726b0c0a7098d33e629d86d4980713b449186bb01ea1b2467c892718061bc26afc7f90db53576350869515b1356e2c58c030d56199406980f512422dcc20984f519ca279426d4d598416175a601c5f51aa6248460181a3039e070c49188b309ea11fc2a685a3171e355e3f28d5593661b52601c5f51aa6248430c86c7082604b4376802d124613d423f86650852300c6724d538a1a1aec48e88630dda10640cf4d5186521afc125836a9a9f11fc2d04a15942a21026a6c4e709c2067404b80fc9a971dec4228a6c833f138c2738b310d4a))) (q (q (ReplayFast.packedGroup 6 0x11fc6cb89170f4626943db842b03f2100463587170dee12546cf872b015204526cfc0dd0d6a1f246cec57309ad366e1b880dd007213e423f81170e561cc439789ad0f6e1f9c57a867b0dc2353a6cbc1af0602045c3418d958f6e1cc25bec11111fa1f3469480dd0d6a133c69684e9124e1adc48a837110c61bb45b989231b2a0d54112847f0c5a105c5be8cf09b2b044447e87cd06e224543768d291a6e0f0c1e08923099e2dcc06e86b510c2245c48d80391b2526ae11582271355364e27b877f0ef62adc3dc87eb108a045c26b8ce5035e124c3318cbd17d6152c2cd40fd833a03f2694c921122a1f3443086ed1246362401c8d290a0a247c2a38c549a531f342748927124200e448a86ed1246362435b811111fa0dc44308b350d922494660891f18aa126429d84c7014e34a26c4c5010f9934760fb85ee93d3044447e86b30dda3622274c11111fa1f341b8822f0c4a1f3c49080390d66218448b891b09d227a427685050a12247c491847f1a5a2a9405c81fb04121ddc6c98cc31a3a2c2c4d782fb102236526c9c3710fc61fbc4d7870f17fe3472696c111062e23f24f4c11111fa1f341b8822f0c4a1f3c49080390bea218c20c89e90e9e1ef4134826706020bec6c983171a59364e35c80d309ce122c0fd8d9a9a5b1f3408888fd06e213a468fc6b31a3d27a6274811111fa08bc31286b3100f26bc2fbc6650bf913a6274811111fa1f341b8822f0c4a1f3c49080390bea218c20c86b30d1a17dc40389e904d21d3c4d689f51b2527a608888fd0f9a17d443184190c4a0dc411787cf12421a3427485f7100e365c4d085bf0d161ae4359830105f6366c1aa877b108a34b448f89e913b934b608888fd0d1a08bc3e683710d660d543bd88450b7e00e44308917123613fc3bb8d2d18fa302a6cdc6b90f9a044447e89171236034c58589ff123e13fc05b8d9987fe12e26cbc22f0d660dc43bc88431b270d5406989e909c5201e2df868d022223f43e68371045e18943e7892100721acc48b891b09da1414284891f124611fc40387790ea21e7c3f28355156209a4133842b19860b5400b8b0a900f151c6c644e9822223f411786250d6613a408888fd062e18943e6811111fa0dc41178809100e1e943c087cf12421ae42fa886308321acc1aa80d31b2613b427f89ff123d364e3e68039122a10a423f88288f9f1acc06e84f908261f3c26c868f0d160d5467f85fe8f9f1acc3e987cf0f021ed41aa868d0bfd34de08888fd0f9a037435a84cf12462dcc536884b10921e043dc8d369b231c3c4254d858d1e136250fc6e7143e16726bfc4990a0a1ae468389ff1a9a06742638d698a56161261ecc3d0dc934c642187f50ba934b605580b70ded0c86190835499df302c3328c3c932f26cc3a847cd912a1f344cb88cc98a727d46054997932e3462531ca631815265e62989270c6634b4490899719de2cd24cbc6b7132e1b22696cc53124e2b5631986b715a9314e69886351b0a34c408888fd0d66162c49084f518a6247c2898d5b0d2e11fc6b48b731a59314e490841309ea044447e86b30b1612344908b7318a534c64928d7f124a34c44908d858d722b52698c47f0c3a16dc08888fd0d6634c26bfcd7f1b0a24826bfc47f0c3a14346bf8d809853175461484209ab718d43644cef822213b428685150a262484491891f0a8e356c24683971b2233bc25a863507ee24541d38b8f11ce070c185821b14d6360c2f782ef0b86171c12a4d918a26247c28a89230a8e29625c0c6331701362e0e180c9025133be28685150a2624844918cef123d35b612c833c8f9b22543e68d171246248435c850d0d9235fc6c58d91124a044447e836d1ad93646492861904ae044447e8861122e246c1cb89150c721abc23f85f50da220c441b8839107627d43d087f70f6e1fac341867b05ee0c0417d86631b2215dc600871f07f6109412f85dc9b231b9c2cf83b903460f8a6c5c7cd1242143468b89231afe1ae436486190c5e249c23f8d818da227f453b4d7f8a8e247c24c8d689adb0c5c66f47cd9a2e248c3e689270222095c43184cf082e35fc4cb892508fe13d43158d6c932f249427685150a26248c48f848d132d35fe35b862f0b862cd43098cd70a26078c5e44b358d6e18bc36447cd8f9a24524f9c66513e51f36209811111fa1ad42678b350f9a247c376892309ea2dcc6bf8d690916314a6bfc6ed124613d408888fd0d6a133c5b9847f1a5935ae4d786008f9b1f34414c6ed12451f36278848d0826189408888fd0d6a133c2c58547105212d41fc87cc966b13b428a89230a26247c2468625022223f435a84130a8e20a425a83f9099e1f363e687cf16e613523e6c9230826189408888fd045e1ad4430891712361e8c3da85ff0c0216f4209847f156a199c01b856f0f9a166a2b7c5750ade284a414c48d1246104c08888fd0d6a218448b891b0f7a1f0c3e489af0f46136459a80e108fe20a42104d218f6a1f0a57cc2fd15f133be2a38d20985b197c6724c038e2e1c0437b894101520cfa581cbb106792be657c86da932f173c2538547132e29663b78795906e1b4233bc0b90daa20f441b87750ede2c0a30ac4ed145612f449085470a12248a217c3fd14b1101e314820b04c504460888d188527124c2bc86ad0cca104c60941119b22364c616889519de044405c891e8223) (ReplayFast.packedGroup 6 0x1ab427a85731a561a2c6094c218072140408c4bb985d60bbc0fa4b81873e0dea5b9c20b063a02a41a04b6189721a2c2ea4b17844a09da56ec47f0b352a6e2dc8c9c86d30c441848b5700d203c41b449e981ea1b0428389fe92af2c5c369492987521b4a473c6bf1535218e09781910255208e16b82d30bf91f3610086fa8e6702b437b45f98416177203ac1c7037201a2039c07300ea1a0a115c07500e216820d2c9290223044447e87cd06de08ac46681a50c3218cc36186c7124e245411588cd0f9a040c08888630dda248c411847f124236043ab8547123d069608888fd034a00b411588cd0e6624544ab83a711ce0c5c185827f044a086c49286ed1246362435787cd0206218c4f489ad0bf20d543ab8107123e0ff465749e9822223f40d2802d04562334399891512ae0c5c0fb86ed124636243e6810310c61dac3f18341021202e448f875716e6353a4abc22b119a2454140830b1961218628286c88e67245411588cd034a00b439982f7050207dc369883d0eea20c43e681030222218c37689231b1217e43ab8861123d17e649187cd022223f44908b7301ba17e2430caa30f991cce36988390f6e20c44fa87cd122a1bb44918d890e661cbc48f482983b20cf230ac4990a0a131a0d2c1a5122917e635789ad0f9227d426b84db19ca1a3c208865f06aa08942fc8611124d069641481a5072e1b4c41e870f0f9a044447e8d89192a1852397c5470ced18566c481a5072e1b4c41e8775106226b408888fd0d5e1f3443089171236185439781af035622cc1d988e7062e0cfc19e80b5020a07fc42083c118051cbe41d87eb15b918566c4858b034a0e5c36988390f6e20f4387822b119a18543e68103022223f44318861122e246c2a3853f0a96247c3bf87571772045a0d2c22b119a1f34081811111fa24744318861122e246c0d28309062201a40bb86af0dda248c6c4872f123e1d5c4908b7301ba255c408881d10261f244fa870f1366135c67281170da2124c33181af0a96316a4abc11111fa1f34431810304562334376872f123e1d5c49080dd124636240d2891d06220c2403481770c2a218448b891b0e66212c42189b30da214fc2a58c210eff06bc2cc8cbd0cfd1cce43181110f9a040c11588cd0dda1d5c490892313d23394493865f17021adc20b847f0c1a351c341472f8dda248c6c4822b119a0694431891d022223f43578311061201a40bb86150f9a218448b891b0a8e1b44418883d106e20e441d89f50e1e1dbc3db87eb19861cbc05c8119188616543718c691979165637085950cfd1cbe11588cd034a1f34376892310c624742a386d110761fac66188370ede20c44fa8d89022223f43578311061201a40bb8861122e246c39786e70dca15c4334866317d628640828cda8e5f044447e8831135a21020d2c86302221f34081822b119a1bb4399891f0eae24840d288fd01ba1ad4491877f10c2245c48d85731a6e0ee41e083e30346045c395872f0f9227d43f384d719ca1684249866317d51cce37689230efe18543e6854712ae0f8c0d180b902321ccc3684957822223f4357822b119a1f3408183b916c22e0c6358225197e0a040fb83170172255c41a4d17874e19da65fc7cd020600f2635c03d04fd2df630d8cee96c3044447e86af0456233430c8b8118791dfe6c488288c2b1f343bf89150dda248c27e877f122a1bb4491854714b2245437689230efe185449287cd0172151c567461596c20e9c47387cd0efe02e408888fd062e08ac466891505ee18d46c1821b044a1abc3bb80dd12421ae43768d5b124618542a383f708fe1b442f788390b861edc663892696c334643bf87cd0fa7151c27e86768eff247c3bf8d188f9702d405486f68eff162c11588cd0f9a040c0888863122a1d5c3bf83970f9a248427b811111fa03742c582f716e634dc1dc83e30346045c395872f13ea1f9c67286790b411dfe43181110f9a040c11588cd0b161d5c17b858b0f9a248427b8b7d0d8a218c20b811111fa037435a877f045623340818861122e246c5b98d3705aa1f2c49386331b262d8426b868f06aa089413f861312321724339805b00791f2e27b841309b61f4c3e589e30e1e26cc42281170daa33940d7853f0a9619ac5094c218e1e045a5bec7cd124213dc08888fd01ba1ad42c588230d6e2dcc493841309b62d863e58a0993661b4a411c22b119a356c5b086c88eaf1ae428287568eff345c491877f09da06944908505123e044447e87cd01b206a408b872f0fce151c56e477f8f9a345c49181a512421ae411588cd1ab624943bf891f09fa1b2430c8cbe8eff1ae411588cd0f9a040c08888630eaf1b2431984191afd15d64d28730834b1f34635811111fa069434786b50f9a036468c81a90aea308408b41a5822223f435a87cd01b21d5c3958b7d15ea1dfc3dc8d29022a045c05381a9034a05fc49188b31046135c48f848b141134a63e68c6b89ee34625bec111078623f23abc11111fa1f344d683c315e913a606e874f0eae26b455b84e884572454115882889d3045c0be8af484572df43e68d2909f200e430c811111fa037435a8d2d06e2218448b891b08fe365c6cd81a909d21df441c835504561c5c2b98cf10da2198c29f854b0f2513a63e6891b10c2044447e8d2d1a522df430c84e9124e18bc4928d9b03520dc406e803909f2)) (q (ReplayFast.packedGroup 6 0xf441b14df58ae620ca6edc4c7012e0fd265dccbb0969371e1b18db78d4a13826bac2111b79359e1ee836098871aec43084990a0a18d431984191a0e359c60e49c5963e04420bfc17f0eff0dbc4894757835e284a0bfce110a020dbc482885d120205fc6fa86211afa36dc43089fb1b8d165601e805b04a905fe1b7885f0206383c2c5817f0a8e1dfc6e386ad0eae36da0bfc6d102fe0ee40818db11c220dbc23f8501107a20dc41c883b0eea1dbc3db87eb0b36168c2b981a3021636dc4308dc71c1a12dc25e890f0d1e0fdc2e185ef0b2a07dc17b8343072e0f8a3bfc36f12022174482885f020638246d88e1108fe1404707858b0a8e152c29f8dc70eae36dc20b85730efe20c441d89f50fd633942d081a9035e32f23bfc57306de14043bf8d4f0fc61f944fa87f519ca197c30685b50b86243c31385d7066a1b4a3bfc5730a9a22c429f854b1202217448281a9035e1dfc65e8dda82ff0dbc42f81031c1236c4708847f0a02383c2c5817f1b8e1d5c6db84170d5a35f42b98a6d1bea210c424884713661fac3db859b138a1684458877f920a24042a5885d035e14fc0d48cbd034611fc0818cf10da61dfc3138397074e0bdc48788e507c6170c6ba88190c1905fe1b7890110ba241423f85010172151c3688caf106220dc41d83f913ea1dbc3f58b0d1886330c50c86870dce05fc65e86e49c27151c6c0c47f0c423602708ce0f0206162c31a86331bea35f46db836f10be243c3ab8e0d1b8d383e1b7837311953836280810c9c17237c1b6890e9c131adc35c8df51afa36da703c5cb047e183a5e3c5c3178d3816504884290c31ae44304af7800e2bda701c3f70bdd380625080f909d532fe35d8cbf0d9137fe1d8814502e537f61fd8401133d37ee1b3819b06c537e64d885fa9bef0e5c3694df586de24423d8c4d90f721ec26f9c48d1ba537c61fe847f19762b3a6f7c50f126d37b63dc87fa99a30cac07f46d98db220dc3b787f719a137ae1d38211068537a631383fd0ede1fdc5b0833915ad379e26484c707ee14ec6af85d49bcb132426384570819378e001800510093786013802906cd355e23f8501035615346ab85a295ef0ca457b4abd86522af26efc49d012e132a64fcc9f09b137763ff867c9b9f373c580475b8632377204fc09f0eb5377605c85471a492c7e19383c7075e0d941b18241047a3744185831100d221fc0ca8b1f055536a635586650c362df433e83b910220d8c4d782251b5127f62a3867d13fa1b426edc9f919c937662a387949baf186c6764dd5877629b26e9c0b30aa22c023c7cce71b791cf633286ab035615341d486d5106220f44fa87750e7e302c371834302ae0b540c58571063a04f41e2873d0f1d37461d7807507c5373e3478d249b9b336459b4daf865236ba692c70706852a2e27e8573152a34945454dcb87c60bd403a4dc98776302a6e3c36f121137161b7890c9b870094014827e9b831abc63e87171b7f15dc3734dbd8b6e186c2eb4dbb8d5a15cc3e489f515160d2c5364db99b1a210a5e1c6ab178536961958da49b6f0dbc4854db58da236b63558dac9b670dbc4834da596ae36926d8cda711fd36be19588049b4b36940344dad8cca20c44d78da89b570c7c1dd83569b5316dc30d85fc9b4f0dbc44b4da581ee0d923adc19501fd00c605a803102310a363d6828d0e01165e2c6859719e1164e41c87b7106227d430d866514ee164c37142918eb613b414886c911c53686194824b06cd1d6e35c88e28523233c6d284ed10ae368447186ed11ba13ec46c849905221d6c4ff84e50832180c35385350b0a01640dd8cfd807e04b23adc29111961abc37683170eb61b4c36883a90a7622b4532c0c90c291d6e07787d501e6126446e847f0c32215c46b8831107a20dc41c89f50eea1fdc3db875b09c210646cf8b350c06237c353868305ee29941bf84c9098a029c08d811d019222b42b483a9086e117c22983430d9e022c0fb8069054607d21bfc61907ee103455685dd086e116c22c81f70d9e07d41bf82ce94cb10d42978cfc8eb715b42c286e30a6a199435385cb11c10a4646586af0dda237442b8da701a6028407982911a0e15b42c2852b0c2a03244a388ad171e233459583bb14c90a4637688dd1196186442b84190bea2cd446f83f10d5e11fc18b885511aa075c19688cd073a0eec5a186d319c62abc16b88310cc615dc4d6878506ae0de411b87490e961d6c02a82ff0521369e24c8d8b09ca22b42b683a9155e0444197832d0fa9369644788e30a021bb446e4da19b4203d4276885711ae0d9c6cf819f1b471bb44714da18d8213b4352832906560fc456c4d9f8c1610626c9c7f717620d0a6c4c8cf1a8f0dcc44b4d37919e34b61b688fe9a571544662442f89fe18ac2174d2984f2020c13e4b53848a18cc53f8b5306c60d843518027082e184a68cc0bd016222825a9c63316a609141798d6519b7184c64ec02b082d2d4e122863312322d4c20b4bdf86560d8c17983670146359454bca970ce529fe1228a7f13b30cac4ec4a7f8c661b2465f8bdf14fe09146b28c9d0c2532fe12286331232183c26e86a306cd32c62e1821707e2184a5efc6330d9209145ef8c9d89ba0d9c635c32907e12f7e01282450c66184c34d86a30b9631b245dc8bb17bd2806500859a94831adc31986c886c329041b04c698826) (ReplayFast.packedGroup 6 0x1f2424686ad0ae620dc3b784b510761fac20d46598cb210dc32e4d9b8c56366a45cc46b11712ef66308bbc98b7318462d4bb5840a2ed26cbc4851b2d12ce31684b2805f0dc40174c8b86e2322a552c317154930263168c0889b31ac426c4dfd87ce37f26f8c6271be136ee2778dba97bf1afc5ef4cbd88da32f25f5c46717d528561b78a148adf11ac2b749938d6a264a4d5c021135534e635a8d389a8313ec6a04b8d88d62e32609c6ad182530062358c009a771ac469d4ddb8d42376a6d2c0031b492c862778b209a0318846804c65803e319260ec6c1183921fe1d7887e972321545c849bd865a26f251dcde114752dce1b98b72996318c46584af7800a2bda716c3a316552b9e30d8ae6952b13f454a4b0986da2c2204ac323012928f63298a3c9b571abc6d54e2b820636c256cc6c115b1246635b891899ef0cb467b49c98766272238fc0230e3d209602c882493b31b044ec4e018d823802714c37311c52f6e4b98bda9137031444d4d9f8052367a20cc02b083128f610c8a3c9c4f1a4c34a82eb05e61942690c1eb04a112e62db848d082613c41fe85ff1a4212e226cc4f1082612342db861d07fa17643f987fb0f921e9438684d9084e12e4069802d014e04aa712c6951791388e4e687f29c43218c0804a0d814e283270fc2a10725370e1b88dc28843104c27a847f0c4210822bac5750bad370e1178dc29c3b016401d81010259386e2ab855d0015385e20082130bb13836094812b010200fa6e1c6250f9d11be31087ce88a311442374d6792fa12644c24d0b872a06546854d458c42104c69d4d3d80f201dc33f4d3b8f9226bc69d84d898df0cac4064c11848a1afc0bf4c0d821627ea5f2c6430fe52d6605c83fd097129761e3832706c527ee2c586ee87cb1b0404f437f84f20854406417f8c623442085c17f0b16040c35d850106e60f9446a885710aa23441bf810b14ba23843178b3503c221844fd88d894bb0dfc42b86bb0b1617d46be841911b6384c46c85050932271668389c50a5630724e2c6bb10c2141424c8d07183a131429a873d8bbe33d44f0437f88fe237c31389c511be234442a88d506fe14ec301c62708fe14043688833106e20e441d85770f421edc3f5867b0b46198c33481af1a790dfe46f873d0c4e11fc280858b14ba0dfc2cd857311b6180c53fcd8d0f3d297646f86270206362423f85010d76162c3f187e50fce1f243fa89b30f42180c46d86ad0ae61b4c19a839d0bae04443458b5918710dfe46f873d11c2189c468885511aa11fc280858b06fe1e8430188db0d5a15cc2d081a9035e1d5e2a5853f197a33c2301c50509321d5c60684c486ff237c313885708fe140435d858b102a211452e88610a0a12643ab84c50822180c6cf83f7084227643ea8cf5081a1e7c34186a7086a1fd417b837e94bb234442a88d511b61ab42b985a1035206bc2a5853f197a1b8a3abc6bb0a0a126460e8d4509891cf670688d887cb29740bf86bb0b1618841f28e170e7a1414621802710e600ac02f8b308e7b17d47098c1087cb1884332873d08fe05fc35d86350eae21844ec83e517ca0bdc3408a7f07722af44024be584f2085c4024a7f8cca1aac5f288108f57009c4338d671b851e462c586f087cb18d435d8a7f0a020f943d5879113f620824ddc5b50d1626ec2f74c1188fe25ec4bc862113891cf639e817f005211fc2c5810b0eae297462189c51c2625e239ec17f0a0218d4085875714ba218439e846510de24fc4fd895e8e7b199423f8cdb0d76199401486350b161bc4430823d0a020d1c0888b1f187203e43ef882107de0fd40588c110bde07dc39e4a7f957a085c1ee827894bb29fc3ab817f0b16221c621897b1c1a263431a8a5c94ff1d5c0bf86bb14fd1d5e0bf81030eae32746374757821605fc3ab89351c3335f449d4e1788fe35f44c089c58cca29dc6718813066a1fd46de475788fe1aec3ab86651afa258c43d8ce307520e744e288be8eaf1aec23f850112aa221c442896d130625bc35685731c2a231458f8111073a33c441986d30cc619a42a5853f106220ec4fa87eb187e1d5c6a74e15835638462a683a91405336e1ce8ce298df1aec5e3c633048a2d4e30986110d462f7c507cde1141d042e1b9817f0c42189c08588df131a2b2635d8b52821705fc35d86190d9218841b985010b16040c08588571b1223842e181e110c2236405c8547082e137461c81111b9a2c740fb88370bde1dbc56444178b86183460a84370c8a1c420f0c5c30a32105c3068c150c9619140f085e88217188430c817f0d76297408582450b86336a085c10302fe1aec30c86c90b1614043108a5d0a3211fc49d8887130625bc57b8573106614ec2a688c5163e04443f6839d018e28dc5e381f715221b4c0858c6f107528de02d803d146d2f1e19580751b4a0c44140807d02da05d404f83db06c929762c5810310c22f1c0148245048208f449d841912de25ec05c85471c2229742f783f7195d297635d81f71b9a1fb4088832b14b9384643086bb0d462e7c70881f71b9a0fd40888a5d81f22972708c31100b21a8c350828107ea020403e80f91c020d94546858507b60294295817101a12e7e5ab8b9f00d12f1e4308103178e24ec4bd80b90a8e346c35d81f7042e37343f6811106560f1c1b14bc790c21aec65f8bdf19622f1a704c3270482)))) (q (q (q (ReplayFast.packedGroup 6 0x20dc40a86d10d0614ec2314e578d76297272ac629146230aa728c45d02e13866346868506a12ee64d789f515ca312c2088ba093a7274c5844b7d8d9619ca59fcb3f0dcd0b9e1738672925b10bc44b472792ee10bc45245e38d762aca172c0b91155039605f80af0e4e0392044c29d05860ec40028a6f05ca2cec2f18b7d011213a41dc898f12b225c44448629127a0f1c522891300d6071c357836d062e2fc44138779108620d442086e70dca062433183910e0a1f7449686d1107a20dc3ba87f7161217e400a808f135524b60c4897112b214ec28f81750f6603242a588ab01ba1222413c99b13662c2436880a70a7605d22f1c005053a02242f1808907622eac0028a6f053a1a741c589bd125a0574413893c8587001453783b100960b0c4de4b3b847e2cea5bec08911c52c4647688ce95df19946764a69800a2cf41868a6890ff0b140fb85d6904f0a741d8838b0282001457742e5853a0ec41728bab000a29bc4de869d0112209c2f1892c904f02241d88005053a0e2c0a0815d15de24f2172c2c3104e0b941d8800514de0a74274808910fe0b140fb893d078e1bbc2af8175014e238c4c78991122636f4578c9a7161121fe002829d0112178e476893c85cb0b0c1d88005167a0c3404382e51cae178a413c3b1000a29bc14e82c309d2022404382c503ee2bc41dc89910b13302c42187f51b7a24e213dc98d161224420c9c8df16fa2382044c29d07620cb400281930a1e21fc350869d071a0e4c16181970112085459e830d177201a2044c3b1000a29bc14e832d0326143c43f869d071a0b0c27486a10abe2c44728808904f513a610c83d705990226196829d071a0e4c0cb80050b1213a404382e50b66022403444e9853a0cb416582c503c6209a13dc3b90dda24e4467893b181627dc61541939ca20cb414e800514de0ec40c980c90a2621fc350869d071a0e4c161819704f613a416582c507ae078c28988271b3718e436444e9832e021c1728069010604ba13dc2c3053a0ec40028b3d14f2271a0c9c3b1000a29bc0c989bd17561a6c7288b11053a0e2c04f869d028221fc27484ed0d9609ea3ecc2190caa1f6213dcc9d10ca24dc44b892f125624d470c847f0d5a15cc6be8d51182a23fc30c862f0c660c5c49c827b119e180c1808d9b03521d5a274caed125a05741f1427b993a219449b8897125e24ac49a88cf1b1200e470c847f0c5a1ab42b98d7d1aa2305447f862f062e037449c8b290c06365c274875683270a741d880050586064c17b808705ca23b42f1819700d20c3413d82cd03ee086449b88971272233c31383731ca72ff423f8bd084f7064c00282c3010e178c1c4829d11da2c4472883b104f6395419685cb0496209a13dc00514de0f5c0c982c3010e178c0cb82e500d20c3414e88ed05ee0ee4588893704f624d2588c4990a0a21fa13dc27b15c718b431388de8bc70a740028a6f076205c443b856300150f5e3298ae284f736c423f8683102226b444b88ff03ab0c5c57a419385863944196829d000a29bc1d8827b1622010416582c50bc6078c0f486391ca6002c2b184590326115402d8059011601d44138e51065a1a7443f84cb07ae1414611836683272914413838902e2064c0ea48278d4e0bb44134e538d96191435388278c2e126464e42c3853a001453783b1065a012c024800b148a173443b86cb032e209c1eb8bb905e60b0c3284b11853a001453783b1065a085459e8b110096002c2e688771772395a13dc29d000a29bc1d88e53042a2cf4588804b007a002c13d88771caf065c0344e55926a386670c89369ca7010414e80050de20ec41ef8a450092022c1658455090d394634b86c510fd2b8e32a800a938f0b944e34adb95b618a4311898c95b7237c30d88e0938f23b41eb487f853a001453783b1065a21fc56d82190b8e2ee457184090016194c43b82cd032e271a571c5c7043213142f885630ca6002a56dc87f053a001453783b11bca2b6c262856302ca21dc0054adb853a0ec41968005081a116422b845b15c60b2c0f4808705ca23b40b88389032e1a9c35d83d690ff0a740028a6f07622eac4de838b19f6158c0258141019213141fb845908122b8c16581f7042a0bdc5768249912e24e44678d890c562b6c5fe41eb83c607ac1248b1110fd393e2868c9c9c9b00dc24047cb9c6e04543e58716978b0eec5e24b47886e2d1a508c437142129be1d881490d9a251c5374e4b817212da724c0ab17f1391e18082fb180108e637b87490471391623f8cce9c870f241c54a318cca28c2720c6ed122532e62a38cb89c7f0aa443b4e3d8a8e12f271dc2070ec938e637382e30dc538de0d78033022d376e1e482a707192ea61fe86d890ef1b2c43b4b6985320b12546c6cd02920e3a394c64717510e562508b6881d30e4439480e883e70c9c360849913fe341c60e8027151a1b344f0852b072a07cc6ed4e358aa212342788b0085d737ec1b181f505d60f52367cc6d087e10f43674e33841207ec37d4b3b865a172c10a8b3a9c6312646a68de498af089462b4e2f8d4217a26f8c03b024d22e662f88b898b71abc62d4d978066365a2c9c6ab0b25105e35b841698130c046044c6589f637c21f5c3eb18c929e60028a78997f18cc65f49b986da26e204ac0ab012933de2e68cf68cbb11c423a86108837151c36a883109de) (ReplayFast.packedGroup 6 0x142464e418995ae189c3fb881517c9021e0f4808681bf061c089408787620a7404380050586037c1e984370ce206240c982f714de13a4534827b16210bb65188dbc858325e405c88a684f724e472a893a83270ec414e82c3010e064c1dc8bab0d260cb416281e306c5064e1d882c3053a021c1e98a6901be10dc0028a6f09d219c40c483d1076207dc16282c1032506261e382ec810f037c21b808907620014537829d058613a404388ed167a0b145ce81f70ce20bb41dc8a45038e05d4053818905e6243a0c4c18915b609ec705898d062e0d04629876a84f70db4584876b0ee226b44d28b7504f50bb614e83b10586001447682c503c6372a0c4cadb11be236447088cb0d5616dc3328dbd062e1fcc3fe87f7135e27d44e68775106e17f437286d1069212b4583408781be0ec4002829d05860bb40c48405010e103c10a8a69059a0504728440f85da233a202cb3d119d062617683b1053a0b0c1c581410311064e17b819285db0ec40028a6f053a0b0c27482c107620014537829d058613a412b8adb127224ec47f8dbd0b6e08bc35988070fe5062653488ce81bf0ec4161829d000a29bc0058877028229a44de83b909d2062446f88cf11da037c16288e103ee0bb20c4c3b105860a740028a6f001621dc0a08a69080a13a41608188880b0ec40028a6f053a0b0c2748adb0c52037c49c42c1876207dc16288ed058106261d8800514de26f41dc829d058613a40c481e907a3162449d4189800a29bc00583b105860a7443b814114d226f41dc808909d223b406f83c7148a0624705836d05e72444176cdbd18a61fca0c4c189121e26346598b748313071c03581891b7a09ee2ee83fd12f506263fe87750fe6314c488818904f50b9e105898c849318a410684050bb907a606f83b1000a29bc14e82c309d209240f482c1841624e20f4c24901be0ec40028a6f053a0b0c274893905820bdc16281e912790b061d8800514de0a7416184e901be24e41248205011224cc59d8d370b960cb449e81e903ea089420387510fea2b5a0f4c1e301be1adc0f4424981be2cec467420585ce0ec414e8005040a0cb42e5824b03ea0b0453782c309d21afc06f8b3b119e092449c42e787620a740028205065a172c12581f505820bdc53782c309d207dc06f8b3b0c7a326c173898f081e233a102c32d053a092c35f83b101be2cec044800514de0b0c27482cb05da18f41028c9a85db2cec1d8829d0b96092c16588cf0d7e0f4449c420585da2df4179836283d71afc070c24b06c5037e04482c3053a001453783b1000e23b439380df078e29344de80cd173a05d206fcb3b03d6368c102829d05860ec40028a6f09d2022447682c503d6162c39381f7084a075c22a8913160e0c5c4c7897d12b222244b8876b0ee61dc44ce86290d5e27d438489a5106e324462385dd0da212ac202853b0a8205c462c87b302621f6c381871501c2037c62d848906021b9c1a6840688ab0db448944258dda07aa102c29d05860ec40028a6f09d22cec47681eb0e4e029c0ba8b9d137a29140358425040a368a212c6ed131d08161dc83b11c82062618b836d0c52029c0ba853b058a07dc3688827106e1de440988430fee08142ee887f07ce00543428e1906a6023c3738189135507ae39380050112001c14e83b1058623b41628a6f13fa05d40668a4d014e05c41968b3b09d207dc16581eb0b962bc422a86ef0d6e0f8c1dc8a451032183c1c4808b0c321094353848b16de2c3433c88dc96df25e44848c470b720c5c3578e22961b151c36888370ede13ec5864af18e4e00140448007053a0ec416188ed058a29bc4fe8175019a293459d81f7059607ac2e584e9001626f431f864507722914212848701151096053802d0dde1adc30786170c3210445b7842511be236446e854718c9109633c8bcf084919e64c38977121a2bc456b442590861e7c6ca8679156a109427d83e710ea25e448483fb0d5e391c3734d9590262d125b7cb6f179e204c5f2c47f0cf52f3e4d986d10a8e25e446c87f5104e17741fe890896df261c46e890d104e1abc42186e493fb2e742b2472787620014537829d11da2cec16184e9011207ac1bb81d7034607240e1807505a20f2417a89bd0cbe11144fe89870e4e23724fec2c503ee27f446c888f181a2d324fec2c503ee0abc5b7884d114e228444c86290a8e27f43688831106e27d43fb8c4710fe391c34286e296df0dcc5a6897906e62d344ae8875128a18a45b7853f179e02d405487030df61ecc3ae8c470b720a3c5f24bcf88fe30846ca867a96df257443a89450bea180a5a6c0b90a8e13f4368883d106e1dd43b78b0486271db408941e9858602240fb81e904920f44189492d979e19f2189c313076224cc47f8ad70ffa1fdc3ba883716121b44053853b0a8e2a0c0ba43d1865a395c18985e306c632741e88b6f0c2d0c4e4968932849302241d8800514de0a7416182cb11da0c4c14e81f703d213a416582f7042a0cb420782e70c2e32742f18248938f20dc34687f70bad092649983fd0491103e31486cb172619441dc865f0cfa204c61e87f516990c4e10a829d05860ec4165800511da0c4c207829d05860ec4165800514de271c4de440f853a001416183b1059623b417b808914de13a40f481f7086e103a231c53b147d103e173860f081e18644998ad70fee)) (q (ReplayFast.packedGroup 6 0x11c430686ed12ce0f9448386af0d920f4c4b585b51232089449f886f08ca15cc02e86d10a96151c29f895f0a26227c1b780dd0c4e11fc18b835519e21de433187f50e821eb470b85d7092a1f3202ec4ab126218cc23a86b708e2183437689670ae60f9448386af0d9213b4351869b0b6a246411f805d072e24fc4378067087620c441d89f50fd61b9c6728e3907720f0c1dd8663123a0e341558317061627341f1849303462fac2d0405d895624c449f886f08e211942398475021601744b783d307ca246435b86330c1a25ac48382250d420c5c36486ed09da1abc3698967106220f441d89ad0eea1fac2b5883506aa268c4e0833d123a0ee4069808f002623bc10083ad09d61bdc18583e312c631f40d1857318750176255805d12d61b4c41889f51896197444f822b12ce15cc4b1872f8a1a1ae46ad465d92621b4c41889f50cca197435c896319ca14f232ec4ab126201744b586d3106227d4625810b08e211cc6ad84ed0dda259c2b989631a0e1cbc4af405d8c3616dc02e886f08ca1b4c35586650f1e2bbc4188ce3042226bc4fa807b1046312c605818b1331043631385d68217042c086896f09d33814605410b926214f42748349120e04344b7810b113e209c2c4cd7d12c513a6086896f126213a444f810b0a7913a649884e90a7b1bb44b344e9895611c42398d7d12c6341c28686b912be356c2a38db512d50436255893107ca1adc31989070d921bb43698967106204344b18dbb12be144c6d9889e895b340c1c6410d926212ac35b84710c661bb44b386c909da0f4c4b584731a0e14344af810d113d12ae02e88d6886300f413b43e580ba235c12286330cb90f4628684e280bb01744b9424f8aa61b6a06dc36307ca0d82032c1c307c5017649883d112de095c06d84ab07a625ac10586c70c3208ac4b38907062e0db421886af09d201743ed8355005a00e43bc889f1336070c09780a71611017606d8907095a0ee412b83d112de1adc18b83d312d60db466f839d034a093c1d388ef072e10c4439806500ba16241c68ccd105513a623f847108e6034c27189630ae6037427a8833113e151c6c5895e895b036c48386af07a225bc12b84ab0d8e0c5c1b6843100ba12b442084e901a6227c0e18cfc895b036c48386af0456259c1e8896f04ae12ac23f83d312d6082c30c893f10de1de43be877b0fea26cc3db88450bba311c36886830dce112472343d181b6241c1e88439996610921e8c439102224c421880db120e0db465a81a5075e199411786b30c4608ac4b38317127e21bc1e083c307a20d5468f877b0b7a2114625857117d629da1e8c3b9126208ac4b380db120e0db4238847301a614f444f84ad01ba0f4229ec22b12ce10c40e183e305ee34ca21cc66501b6241c11786b30456259c18b836d08e211cc4d689f518a60d5467280d312c6138c28684ad113d036e21c80db104e227c1b9847108e6341c4af80b90d7613f44988cb90a8e069461c818981a6363439680390229036e4b184390ae61ab40c4889f09ee14f41b9893f10de1194316847f1afa25bc1e9896b041614fc2a58cf10cd2198c3c980db0fde207442585a118c62ed206dc03909ee21bc232870f0eb22ff4180871701b6329229ec4390312227c2b984f71b1d10e64b3822b8dda24c20c4c6bb087213b436385130a2a257c4b3848d08fe18b449f886f08e2119423a86ad1afa15cc4b78d4107a618344b585b504160ff42ec8a010fe61fec29e87c90f4a1fac0c484d708561684334866302f608ac50944398d7610c421c8397073a24c40d286ed03860f1c61c8e57064e259c1f180ed05ee201c4b58da912de092c3dd44398d7624c421886ed12ce106c4af8d8b0d92034c403896b041610e2403c3d31afa25ba21cc6190ae61ab43698831106e1f243fb85d709ea1a2c26b4431887210ec21888bb075224c437689670ad2153436a8831107a20dc4fa87750fee201c1b9836d113e241c35d882712c63394332896f07a625ac105887f083618a42ee80a712be0fdc28984cc90ff2c844af85130d92186443bcb190685209e2388473103314345cd4807926210c421c843b11760ea437689670a9a1b5441e8775106227d44d7847108e6201c4b583d312de188c33286ab19ca258c683895f017a2dfc4d189b50d1a241c0d285fd044a395a403c431087210ec45d83a90c52082c5478929138e0cf23e5c49d07e515d6332862305fa33b2259c3fd14b212d2256c90707860f0401c89070d5e0c5c276893f10de11c4232847509660374256896f0d6e0f4c4b5862d04161f6c11282270c2e1f2c2da8574895b037418b84ed095a08bc4af80b90eed12ce357831709da24fc437847108ca11cc4b18d0712be02e4552842f041207ec4b583d312de1994117877716160c040d784b28edb04543b68b088fb70d5450d8266849f11c403384750d460cb4127861689d313a457a896287a718bc1e9472781a6136a38ac0ed06cd19e610183448ce31b0456645898d261a6c2388475044a08bc61a456b863e2f12274c47108e611d4558835106a625bc11280d304f512b62898dc3113d12ae238806708ea1adc306865d0b96093a244c20b06da099a212c36d16e9103e36089dc880b023c1aa43d388e211d435b856a87a3138c4b142f386da2d42161c32301aa0d5213dc6bd163507a64308c9c8327) (ReplayFast.packedGroup 6 0x6923d5c0a70162281c463477d88e21bba36fc6310ef911c635786df08e21ab44858505121202e4284890d0d0e14f236fc47109da05ec35686ab0dbe23844c185050a1225ec4c480b900ba1aac34386a90a8e2c041d4839d127623140d283271bc22c7a36fc47102f61ab408186a90dbe14240c98bc711b51b7e36f8807048a18cc23881030d5221bc65f87ab048a27643788a371aca19cc3df8329087d21be05c847109da1ab4343897f0a8e2c0449a839d1cae069236fc80708e2040c12286330d5a1aa436f86f112ea25dc72b8cbf13b2069432f877d073a11fc4bc862719c5201e02e847109da05ec35686870d52236c46e850511b202e42a38b01072e0ea41ce83a7119e22b446688c9064e395c1e38de1049a01d43d7477d9962346a36fc50503d22d4a29ec5470ef911c629e84710dda1aac49d44718d5614f44c4847112f613f40bd86a909561a1c34286c90c321b7a29ec17b0a7a2904437453d82f6290446e847111b213f434386850a7a186436e86df96b20ff4589453d8d521b22238c6ab0d5e1ab40bd84710dbe14f435586ad02f611c424c88070832341c29585a51839201e0bd8a41100e21be37688ce900f2904355817b0d5a11c429e88070a7605ec35588d511a2215430188dc900f1b74430453d8d561abc356817b08e214f436fc911100e232a29ec6ab0a7a1bb449d853d0dda05ec36f48078c66218236fca570c66233a29ec6a90d5605ec35684710a7a238420c89ff004e310a29ec6ab0d5a05ec2388499098a1b7c2e7840d086a3074208862707ee1a1429e863311ba1cf6280847f18511b7e0bd853d0dbb18cc31788de8a7b1aac356817b10c211c2255c8e11ab62632238c8db1482260a0bdc05d08e205ec4c78a850d5e244c49e83730d0a1a24314880719be029c05885d7073a0e9c46387f7034a23ec4a18837078e021c3688b970a762f6c0258dff1019125634484638e0e0cf20bdc47106e6095c35686ab0d0a05ec173898d15b6201c25584630bad05ee36f837302f611c412b86af0d0a2b8c29e890f0416125229ec25706e605ec23886ad0a7a1b7c57180390dda21bc4308969110225444c381f3034a0e7436e46e9873a337a36fc6ad06e605ec238853d0d5e242c4c08629007221ba29ec685126a24e41058629092b201c05385d708c618520f9c5051cae0f1c30581f288e314f429d8495034a0e743558471111225640bd83730d5a1a2458e883d106e1dd43d089b5067a02d405880a903f6231c37b855f0f2e262c280841517c114f61b9847102f61ab42538d67092a06941ce89850e7a262c2818a8f0a791b7623f850100721ab462a8ce30da62bec2a5853f0dba1b7c3318669106220ec1808a1313ea1fac0d486e890570f7c1b2473d8b1611c437745898346301224ac6ab08e226442e186ad02f6129c6b386af1226261449e83730d121aa41e383270d4e1b2c3668bdb092a14ec2b188c7075202c44db44958812170c1b98689098a132c2768503014e262c01c8495118e031c40687d91aa223ec069820313b61c9224ac689075206ac593447182f61ab43558495127611c449a449582f61ab435581030d52125437681e1130612642828861083227fc6838c1d004e14d4295873d098907862e1862f166a21840f481e10052184a24ac6ab0d5e1ab40bd8911121611c6317886082f71abc355858902f611c4488897b092a3322238c17b0b1211c441586ed12ed20ae0bd85890d5e11c44848373007218b4415897910df082c342868919be175c1ce87fd034a1d646038e56905711c42c486ad12ea1abc484817b0a021aa43178b35082e13742088c3917c21eee0d2879f073a2822238c3730f7616242e1862f105613f42388be3082d11c605c86870d1211c2415c58902f61bb435486af0b1205ec3dd862f082e327405c8373121a2cd426e8c39104f0694411c9b50fb70e7454747bb8f761f6a403c6850d12082c31489a906811f6e217817b0b121bb44c347bb817205ec1b986af0d121eec1a0820b121e125601c83730d52151c65c84948f7702e434387ba82f71624355893b126605ec217893882f724cc05c8865125e0dcc34485c30c5e1f6c20b803909fe18b42088b7f100e1dcc3b88ab70f4a1c245638115084e10a40bd83f709062e242f782fb18f1201e344834103ee2f2a3edc62f0b8624cc05c83730d0e1a2427e84170072104455a84718f4e1e7c3ba89a108e1125624a81a501a630e23dfcd4306cd1eee3b9870d196d16262c4897c8cbb1a1432e479b8346044a391c6290bad19763148c268b1324f42c48397073a0ea41d381a5118e23ec35789130e4602e4343865d13161df652c8cb68cbb01741e38b9712862f6c02580870392158432e472380ba0f1c5cb894317b6012c043853b0a8e262c0e4865d82ea05c404c880c8b131a241b98a8f17dd14f63448d61067d12ae05380b908e9125634380b909fe1efc7254475930618544bd4473864e0d9a238cac106820fdc68e44658c661adc502443b8cc61c8a1f2c48518ed0f4e1d289a285571c0c3cd422b838629aa02ec05d12e5042e24684b280bb24c402e853c80cf26c4513405d80ba162423884731a0e257c709805d895624c449f886f08e21194239896f07a61adc319896b0d921bb44b3805d12c6341c286895f113e151c301405d926212ac23a86330d6e))) (q (q (ReplayFast.packedGroup 6 0x310c45f4d779afa242a6b2c40d1a7d35860ec82369a8702fc6824cab815e32aa6a0c23f0c2534861828b689a3b18a436887f90bf1343e3e289a29a131ae430a84191a0e139c0ce8d6899ab15cc27a8adc967f26b44fa8b3f108133264a5832f100932de68786e68f9715b41ca408981121f2a0a7c38d029e0e4a060c00f018132ce3da860099631c7c6bb4ca5997a1b925fcc0af17f1053e0cb814e89470cbc2514c83993a319263cc32f028a387c0044c778d3236da639c0bd134531be52d84ca98cb1adc3178c6498d7184c30681e319a931962e18cd70c26078c5e54c598532348262ac9f5189526f62de8b8c8e4f1f2439389bc988735f4462419f81ea067a61dcd7d11e52c7e0a08b1e986b15346aa48bb8d8203d40958129010222ea614c57118e5309e3528a6f15b1306610a8277060a0c340344be38dee1d2411a49bd93ea26f25cbc0c3001926f63e489af09aa1a2c37389bd0bfd20b61f9882c838300ec0e0812694f328c453c836096f7122c5b8cc8309d5290e2a88a4288e70c9c2398c1906c92d66463851311792d4e4c2851312e92d46193838d06c60ba61748d20963f06dc0b54b1b800605145b8806894cb03245324b138b0a13aa578c6bf1b41105e3178416956b030c3f84a658186208252ac50d1279290e05e8b7f0d1e2c0251fc5cb172d201e35689748d53001c5214689883227a224ac47719c50da610888f4851b0fc44f44261875e06920f0c24506d105ee0f0817b0d56264212fc24506d209fa0e2c1cb03760484034824d06c1038651d80e1101905ee0bd81e11156222c444895912e2071434386890d521abc3568913130a03d456a81a504c2142c0e7825f025204b41dc88ef014e28ec1ce806b00760d9c471824b101a0314061897d118e273c2a88831107a20dc3c287750ede0de459b84bb03b608241fc828c84c30784377425f94760d920f9c1cb037601a20f0c1c502f61aa437681e1163e2cc45a88b7a83c305ec0e286ed03c207cc130850d0a0a097a130cb59156a144c3568975100e26020f9c1f30389097e4538495114907ce12f81e10dda1aa436486190c6607cc1308a55147e1abc4864a3f947e098252ac6ed01ea067c6cf8b5284c305ec4538261111d07ce376817b04be1aa41ce811103e622943578ad5121907ce0bd81e104be0e7408886a90d9218cc30c81f315aa28fe357890f14ca232c51f8a5495ab03d461c41f38dda2b5445381f3092b201c450425f84be078424a4ab58d5a25fa24ac6a90d92290430c86ad11b62604130cce714a9097e0bd8b5916260e741d381111cae0c9c01488e70396241c35688f283c305ec37686a90c5e2cd427681e10a1a218456a84171142104426e8af11872223c088839d114a18b42a38be308fe1e8c55a8c0f04c2097c24a41e1966a18bc3548b1316b2078458d4c07842e2032602c6550ca62f6a5f5c129025e03cc01d806897c720e43684be18012002c3eb4bcf8ab6296a5e3c62f1a212f160e08127173f030c406428d8d120dec1bc8135026e04cc37d828c94e30c34538880c972f092c3094b7d9296296a403c4fb100d2dd627d84f512e907160e28b7496f71aac357891096eb1abc47f4a658a76151c2a6890914ca22c2589c6af0d5a242a56ac6af112507160e2893d02f6225c35586ad12762b5449a42058c6610620e2c93d0de22c4c28a88cf0d561ab449d8935166a03d449c862d14aa1fdc41b86d31a121df43d58205038a04a45b7c0c310092d5e5ab886096b31ab44514b5793d2182c5a9ca6f0bc52d4628680f50832067a598c6ab0d5a260a58fc6ab11512c6e7278416962705ec44b41e1966a144c0f04b1194762ebc4064b0d848a0d8c19586de95e309144ec86de95db327430b4921873a248256dc39d123d258e4b1802914b92b364c286b113212ac6351824514de184a4d3c9a70bb52aae1228a6f02fd29e6120806894df0cac6354a698012002c0064a5b8812110c004800b07dd2966004800b0fd929563428d58949b10ac504879e948b025c0654a438496283a51dc32918dd28ce013802b09cd28c6013802906c1286e5138a43136d281e05389db87ee26c24e3c0d3137b08941dc8360936f13fc5ac49b18a7613324d4c0d313fd25ce5aa8b7b1191108e35084c10be1042608484228c9f0cbc00640fd81fa1382043c64f03e9017602e8086840b0174102496f80ba28ca1ebc05d07ad25ae02e8e1a81130174044496780ba37421b4c05d06d1258e02e8b1e92bf01746d2495b80ba2e7a0cfc05d033d01d602e807491cf017447347af80ba1eba004c05d001124fe02e895a92630174576491d80ba29e2476c05d11d9002e02e800a920f017452648ef80ba2d5a46bc05d14b522ee02e8a3a913f0174598487f80ba2952439c05d148901a602e806890df0e740d242ab85561052403c6870f7f151c259415182d605d429881508f570e9c474477d875222d2238ccb1155505ee357847112261aac4c8817b11c60914356898502061a1c34286890d52276436f898f0efa02e427f8b5907fa1f1c3e18775134a37ac47d893d06160dfc30c85d48efb1aa423886af12261aac4c8817b11c609143df81030d5a26143be89d90dbe263c342868912fa359c28187ab127a1b4c41e88370eea1fdc6f588fb06160dfc30c8de70baa0fdc065855f09891efe1ce893d14ba) (ReplayFast.packedGroup 6 0x62c37141e79b4224e411081e7018a03244028219076d079e0f38221072e029c0fb8ea49b43079c4678221072e029c0fb8e9c9b271b4c5478d93106d079e110839703ee368410b893903ce24f43198ea683cf24f41108da1042a029c1cb81f7000e078c0f38def068a1dc44d288e9042e24e40f48d411b4537be4308def01920eda6f7cdb10d76283a6d0c805012e031404d8ea31b6224f435d836704e236846f78a569d4708841cb80a703ee3a8a16ec3bd06f20b743724e9f874e3a8a111c6bb140908860fb82231d3e088410d8215100a031406388b5127a225c754893914823a9e3c7893a84433a7c11181f711d23a9c45a8221042e20140628897127a18d44308935014e13e475586b70d7624ec47f8e2b0cca03741a28d450ed53aae6ad8ea98a1e355c49b422191d23a9c74f82230442001c065893d1272119449d8ce71ae93a9e74f8223014e07dc0638805042e24e449e8ea7151e0d0c3468e789d4f186430d81e91a8224ea74fc2230f56085440280c70ef925ae04c809b1c3d088e4b5822303ee3a7c75388050b8e07940f3893d014e3aa435d86d311fe34dc6874ea9814e27843698a91107a24543ba814f068a03246c44ea79d3e029c0fb80c51d4b3624751ca8f06893a8635b86bb0d7224ec47f893501ba272a4b5c223127a25ac74fce9f0ef925ae05381f70da620f43ba8345166e362448a80c50a261b2c402896b1ca13a7e3d580c704322012111c8cf03ee24e4111821f1d3e032402e8d89122a0c644378cde9d3f029c3be8e9d8da62a3c41b8e9b86861fdc74cc68d0e4525ae4b586f09b8f141469f4ae5935e27d45e18ae51816312c1128411077215b46e349cb935e26b43328623045e272a710c31716fd306611e8c18825738840954e97832203fa135c20b04d53a5625f8e2e9d27091457086a30c252f3e2648bcf098d1f8632987e0975f0cac5d74e91963a1f144da4e8f842e09e2746c9770a0a25fa3e6c5630ab629a2189c31313450ffe10987cc80330ffc00c4e8b87ae17c20b9c17300fe05ba656c79d084d1f0627f83fd0c4e32b42ea868b0da61f043a14d2b816634aa744c987085e2372743c8f5130e3a161088ad69d070c5c18c88fc9b0b1ad46c24c05891e12da06fc17d01bd0c4e06e83128d7f301447d464d8c8a193416443258a821afa143c325050e0de211dc23b03e9191e36586469c3f1b2c70f4e8188b6102a6a5c05d11c934e602e87ec992f150464b43518006203a118c35106a608cc1188b0a8bb71a342ed49e58ae62792638cb2b016231c2698c61b1a6127966a58af513ca34e2323c647072539fe365894a9cfb15042478b009cf308444ab4c59864e31641b24ba3974605aa4e2c6bb093228cc4e24a0b8d6e18bc2e1860d18d6335c2f585ef14160cb473c4e7b8d9a1a9a73cc6450d4e39de3668a5a9ceb16f42fd4e738c4218b44704e718d7227fa6c2c0dd1b09315e3578c569b0b26b43e48d8498b3027c62c4e6f844a2f0a732ce65098d39b624e8de49cd7008c00e84289cd3031c0064cb793ea26b465b85c09ccf392c2664d859b0a2bd2732c4c5018e0fba4cbc9970da538c628286b91c61398e28284991a0e3074730c4350a56359272fc50109f225fa249c51f0926135272ec0c51019396e4e8880c9cb3199431085fa9cab126c1f987d90015177e26285df0d4d394634e86cb0d9a296c2624ddd8cca3772711c0c7101d354e2b1855b01ed34566be88a298eb1aec71145ff804600842ff4b7b828a033248bcc75122d2a1e0a287ec8e8713fc259854f0e8506064fa89ad030a060454383528d7f123c39042ed85fa0bb212fc6bf04bd1aa635f86a895ab1b0456a4b3f82f62cfa175c32905d52c363108d5293e71aac4f942ed8c3e0bb2343c68716f528c635f8b0c8f5f28c43d74bf187822fc2358c6b11a29290e1d48a4295370fb454d4b1b87622c6a070c6bf01c135163588d4495171ab4545475b873a1d6a50ac17b142930660028c1883c31afc0f046a986521aa2558c699156112ae35d84aa89731ac425c40a58656029207bc3b101ed2aae34c8aaa83d70ca40f54df1839637c23ecc5c70fb121060bd8840906b05ec41a4d418d6e350251fc6bf147d392e22d840c9c8300ec13b4e238d7e264218ec31d067d34c660585b71a612ace3608ab28e8713fc1fe862716c2175405580b715351cde09c87370e85386e18b8bee95a313c45684e1983ee36da681c7a5084d321e3a8826698b30c9c1b18b5107161b2c62c8d02990b321c6424e1797a22ca20eec1dd046d37861f383ed0ba9064e59a8193082d31e601c826898e31f141a249f998c227e463840f798f21b2c00440a581ee04fc0524b118d822af45884db78c4e36da6ebc3fd0da620dc3b787f716c1374623c8b8c9b6718d46d94dcb807604ba6dbc3fd19ce177225cc61d097136ce7128d5a9b5319946eb4d1589e2104c5a48d150c010bb610382ec95c31afc5704c57935a27d42b58c570dc903a600f80e893cb27945434da587da0f9c2ed895085b70b7c2fe428f85b60a3a6d1cd75127536866068896892f250424b89cc8a8b12444e6447b8a8a11ec2d14d9f8c66091413c47e18b8a17aa381c7030fc136562b886e69b1f11242ee413d8e7204f2637c69d0d9a1b2c6374d418c66172c6a047878f0e0de24e0ca8f13811c76381871c9887)) (q (ReplayFast.packedGroup 6 0x1744438eca832b01746ff87ec825704ac4548d39132201fc0f787d308ea255444286d3106227d4672883b0fd615cc66a8d4f0a9614fc0d781a9197904ae49d8991032a25ec03f8513098e1a5c24586a508ea34e40bd85c10256135c40cc8310da5135e2b987c913ea135c56f8a6c825701fc4c8819512f6144c26386970b82281430c84cd07ee274430a8d39025600b423f8a4c832b0654488807f127626442e085471a72106423f8d9b10761fac2cd856d083620644c14b339cae30e41e38327120e0eb417480ed03862aa20cac07f127626442e0819506da238469c8d9b106e2b143978de913191706443839707520e741d388c5124e23e40e18b3302de21cc0a0893107c506562a3893b132201fc63988c51c5a106c4c187790386143409480d3025e221c2e08841124e0ee41d783e3032a020c01f4e2d8a8e3552639c70718e5366e2a386d49a73264403f84fb09ea11d2590c7011642284a090c1f3024228e20cac16f07c606544b7407f80fe2642590c3ff188d2a9e65e86e281a32a9c4bd407f80fe25ec0688b2116a30e741d383a9124e2d4447c4b21814e151c27d847f1aaa1f942cd856d08322c845808983179a122c28684e096a32314582c0c31a7116561d38af881a301fc4bd80a7115203440f785470fa63a441d3892711f22a9c155c795179a0174454893b09fa07bc0538955110a26743d0876f097a2c145fc801703ee0ff44c682ab11c2258c31a830b0502165413c42ab83f60aac5ee4aa79bb21dbc54a407f80fe249c1ce8aa700fe249c18c80a716a207bc29b4b5180fe249c4c18991179a029c06488c5140a15347168e91106227d45a888e106da1a244884b51930614145e6817b0d12081448889dd0ada285a553c07f124e029c369883d10761dd43f589b503de0324462854d19a91bbe18c8537951e0cfa0f7cc0d115101fe03f891118ea07bc49d8c39012e14dc1d780ca8a6f31d461c80970fda31d44c883c7157a2d4462c850510c2394431c407f80fe23e41d381ef1152029c1b782e7951e268a0f7c07f11f2029c06488c503de0b9c48883a51a1e3a9a173c0c50fda032446280a70b160b9c29b88e085cf0e941018345133a20dc75341ef818a1fb419680c900fe029c2c582e7122214dc49d899118ea0f1c2898e5706ca0ba40f78aa71ca2366a29bc23d0de2395c37742e7918a23e418b836d11c22644289854d1d4e20f441d87750fd637ac4c685371ab501fe0bd8ed5118a3b5c3f680cb053a0b9c1d489910a263b64488831706da24ec47083ad0616085459e804d00fe01f45958a7d14d604b441882250772034c4d683569db3264414e832d0d7624ec1d68c39078e2aa2173c9911daa231476b80cb0a9a0ea428987ed065a029c4438d550fca0b9c4c68219052a171c72886a70a6f33545e642e78b9e1b6c41e8775068a268c17385369daf24ec76a88c5018a22a404b8099014e0eb460683a9165620f43ba89a312220f1c5274ed5818e34e2769c05d1aa61fb2768c319073a0cf2638c3a918e13b3e6a9816e9d9b0ebc1e380649d1f08f47474ecb8092012c43987ed0e263332759c0751b460a640af82ca9d3b126428384c69d170c641be449782f6125a701c53f0da12d2625a85b51c0526264c48b491321364e4b68955110a144c30188a89753189c5d44b6f87421b4a14ac49b09860a525a4c6ed12752b1620d8982953b1fdc0c949d586f62754369491d8752255a3afc3b11b4605c2389c6cd0d96296229bc8e1123a244221dc02d08550ac61eb8c88852b1a8424e8e8b07e5064e31385d4808f095c432892b04060bf41d386d30eca20f441b88390de21d9c3fb87b70562064c49c86291b263a7462381f91ac23acc667800f0cd20ddc03782950eba1d7c37d8713015a011a0c9c193127639cc4f5431d81520c7216fc86f0f5601745b783b105bd0d563668bf685bf01740b7814510090a262e18ac484b72a7437841d5851210ea0ccc5370331015606e80b9062e05ec3de87c7135a1f243ba870f03aa0d545a48341022a044c06f82df00e20154209874b04b53b260bd831913993b1e25080ef09cd3a9e2a68ea6850b0dec1bc8133026a0a12762ce0514d92fa60648de483b70b74009837906f61b9432081db01222f9a0ecc2dd00260eec2e0856b06f21b9404781d917d13b0e741833c9d83078c57644618b6e118275fc443001600241f783f30989358615a844b0bb9096e12d8d6099bb004c19d8c0292af337434689568bc714342f186a515b13af6333822d0c013aee01b8eb9860209a275bc3bb196d3ad632a865317ed098e10182629aff27146bf4eb39d6624cc3148915063221bc105825710ca24bc3c786d319be2a4449d8837107634dc6c480a716ae1fdc2898935188e17740fc85d707ee1a2c266853b0de2157c45a80ad1bfa04dc2bc87209d6721bc758c20b1b6d064e59a850f03253abe2a886d1107602cc38684bc9d5b00d40d7811697af0e9c4e040b7816e2f5a63cc62518f137e60bd85b70c3e37e46154eab936a2452230c46106853aa604c838e9cef1b2c73b4aeb95d61b42753c3ab0db53a9636586a69d4701744484b6b84060c5c1b6822f16d61c9274ec62919d939d6546893e9c870efc1bd81850dcd37be3308e749b470ec403a82991c852e1631a8b84985f23a460d8c2e9b430aa41c642218dca) (q (ReplayFast.packedGroup 6 0x2084006858508fe13ac350848b0a8e32ec1fb85f103ee2a922e8c88b066e370c43d86b900be00ac01385d08b83018421b86730a6210d4445833700be00ac0148005004e184402083d106a2370c2c1887b11061ae42e085d18dda227a2e0c88b066e370c43d86b900720dc402f802b000a009c00184ed0a1200342c2847f09d61a8471785eb07ee07dc2158bf508bd0f46445805f0056009400280270006291c00685851afa0f4443d4583866e159e1178bc310021fd46154531805600a430c86230c22221a268c619111600ac01486250c56221c44186b71a2112be2a08c048957120c340427b805600a4013827a88eb156c2b1844288bf00e45db4453816a341219bc85f066e117c43d888b10ce217c013802906c20ee4229839d000a000c3768ec50019117e0028003100a217c015802908be213c2f1888a88bf0014001845f11161bb4606800c88bf0014001845f1042114c1ce817b10be00ac014802718fe1dac4fa836706c21a941dc8b7088bf00ac01389ff0a0a222a229c85f00c2017c02b8029000a009c0018b41064e114c1b583c71009114e42f83378d76222a155cdef171907be3c289f50eea034622f89b480ff0e9c3694041931201040f7804101a224441b688e1132201fc29d82ab12f60cdc4c6872f130633546dd87e2866f13ec020807f0a7637a43ca42ab88320aac4c8851300fe162c4c18bcd1a0e27fc0798d68855711fc03f853b09ea37d2068c99100fe034428689830a760aac3f28cd4855701fc068851312f614344c1848d09da010429d89a1136612dc19b86d481a30aac255845308ea24ec06884af0fca2314260c9b3125112be15588e102f61aec255845308ea1a244c184f51ab617045f487e30d4a122c26b447588fe010403f853b0b1625ec2b384fb1bd220dc40a8b1d0d06249c49d82f71d99114e35d845285571aec15584538c321b22155c47f083224ec12b86bb00fe14ec2c588870b2a23e45998927073a2c7441d87eb01a225ec0cf8ac481a3106403f853b08a5010603f853b110e010445482ab11c2264425780d1122231d4739847f0b2a23e4599893a81a324ec18b80d100fe14ec38382ab01a226444708041115201fc29d858b13860cf419f88f903ee029c23a85130daa20ec3f58cd5130612646844475895e0eb402088a900fe162c443856716be11d40b58b1f0a6224c45bb82ce895f0aac47080d100fe14ec0bd8955110a249c18c8b1d1d2220c441e89ad0f0a27d43ba89c3067a0764493807f0a762c7441d87eb008222a448884af0832114e4f48452895f0104454899101a2249c03f853b1d22029c4bd893b16be106c4c1850d16c9121e1f182f7126203c40938afd06c1117e0ed833c857726fc1088bb085570aac243897a85570aec155892700fe14ec58e883b0fd60104454858b13221cbc22f852b0b05121e15d82ab124e01fc29d8b1d107a1dd476881f7106e1dbc18c80d1008222a40bd84fb13221cbc31a8983091a2d244eb42bb80fe14ec02088a9131a264415d84ed0a2614344bd810b13050aee03f853b0556249c58e8837131a20f43ba80d106323b443fb8e91014e189c25785d1090e25ec15d86971bc9121e27d86d8857701fc29d82ab124e3a440538b1d107a1dd47688319131a20dc4c8883b0fd61e8415d84c11bc90aee02088a9140a189c23f80d100fe14ec0bd84c90932260c27a8487005a0aea257c0a700fe14ec0bd89d70326122c25783f7099225ea243c4f50b3610a421584d10ba2275a155c47f0556121c03f853b01a223e436d883b0fd620dc3fb804111522644389897b09f63a142cd898d0e5e15cc4c14713932224ec2e0c51300fe156c2c5845f1b1606742c2448780fe14ec06886db10761fac02088a90b16159c4c8851308be10642958585033a39c42c1445f80fe14ec20c8d0708a733544c142ab855624ea15dc5a303461b1c09742ab81a2010445482ab057607dc10d898d0c4e255a15dc30b075a01fc2c58887059e0aec163845f0ad20a64389853103e62a8453588171c8221ca155c30b075a0104454807f0b16221c22e871305560aec2b48a110a62195c55089911b06205c0a642bb86160eb40e1822b160a11d45d142ab80fe11742c588870576086c10a8657029a1fb407b8a1081a30104454893b16a20ea4462839703860e7449383a711f211d40b5805d150d022e03885a280831404045897b008201fc29d89910daa20ec3f5807f0a76106456e8cd50ada341c4c1408b8fa6010603f888707520e741d388c5124e23e402e804108ba022c4bd855b1aa62964329898d07de264476a807f0a76221c6c980890991022e03f804112760e5c1ce8927074e23e41d488c508ea040c29d858b110e129c5bb89910a6203446d182ab02d5010603f893b072e0e7449383a711f20ea446284750206162c4438ed3132203442e0808b0e2615942988943128e0e3c1c983dd102e360c2438040811701fc49d83a711f20ea4462839d124e3b4c4bd899113060e5c23a81030b16221c442843508ae114c5c288e1083201044b6869b0d3a17c42f481f70d8e2a9460e891080830f7c1ee88730082022a4b6c05d199a1fb22e0c07f0a7625b44aa88850b8129361e383270719065624283010d0504ae41d86d080ff01fc49d812b072e0ea41ce83a7118a249c47c847503291706301898c88eb) (ReplayFast.packedGroup 6 0x256e0018cb6929f000c72a408980060222416c0031059078600181e083e7000c0f9494780062faa0e2c0030389097e001825e9263000c4b746cf80061b3a483c00312cd23be001895a80eb000c03a48ed800633d246bc0031a251a260018688913f000c636488b8006251a43fc00312610fbe00183ee87eb000c1fa443d800610f221fc003087d0fce00183f2829b000c0a64873800623b2219c003086521c6001894e90d7000c483481b800623ba389c00311ad19e6001887e8c93000c4394069800601a2142c39f050917061b689a289a313ac31785ee88eb0e9433c4443847e183a19bc0f10a2604a208bc8fd1a9622c207ec57718c61672030c6c7102d017e282802880af1b0456c80f50a162c4a020c0b100570ea44d1402981fa139a013c551017a006e1d48dce800b151c31383fd0e261a2c57540038006222c363801a80070014001888b09a211d4006805f0056009c6be889f0fe1006e2688005000611d4006888b00be00ac013801b1afa28ca00dc005000611d4006888b09a2006c35c80259afa1fc200dc0050006203c0208029004a222c13f8475001a134433282f7066e1acc08b806100be015c4358871003611fc6be86211ade17043f88cef19e2204c40d844310c20f0c1e0857113661fac31f8a231922330c50945c1800a000c23a800d09a2199419b86b30056009c23f8d7d0c421fc4678849f14691346020888b00c200ac01486170c661db430286490ce501062e08a31000a000c3ea84d1147e1fc44458475001a045c19b802b005211fc3578d7d0ae618cc020840d106614ec678865f0c1e18443638a24947f222c01580270a0a39c2518c005000611d4006888b0056009c27684f51ce21fc22e0c00500061f54030805f00ae288c23a888b00be00ac0028027000628c440785c114671fc4286889f8d72227a2e0c005000611d4006854709f612346be84b30b8128c6002800308ea00342a38cc11b0217024e9c9d315a1220e17e8b6a8b83220c020c5c1008117d62fa8b3294173b04020428985120102500ce93008127be2fa8c5893af2e1c02049bf941601024c8cc5700812636703804093132b840204983982201024bdcd9f008125b66a0804092ab17d462144738bea11ca4a1cc6b008124ee6418040882f105c020492998ca0102493caf1008107860f080408d531aa402049198bea2b32488c9ef008123e6555804091cf28c402048e195620102462c5f5166103860708040838b071402048a9947e010212fc25f0081221e5768040910b2d5c02041eb83d60102232c46500811b7636e804085d317d4174447188e2010243dca4100811b7e36f804090cf2cec020485f997e01020bfc17f0081216e5e5804090af2f7c020484f9592010240bcc1500811fb652980408f7f3544020476d9232010235ecb3500811ade66b80408d13239c0204675982e0102337cc9b008117b62f680408cb32a64020424d849a0102121c2430081182e3058040847f08fc020424b84960102304c609008118ee33780408b97172c0204245848a010231cc5f50c71181e30380408c5f18bc02046378d7a0102319c6b7008118c631880408c2f18cc02046138bea205a129c5f504a509462fa825084ab17d412a46118c2e0102307c6110081183630780408c0b184c02045d18c1a01022e4c6050081170e2fa86748b07172402044eb8b86010220cc5f50c6d0f462fa841884f717d431d4117800a000c40284eb1bc60014001800d08fe0f4419b888b00ae018402f8583144609ec22e84591b8e21ec06e8501086e00ac0148689110619643138d7d110e1adc2e8885706e200e408b872d0e621fd43db867b0cbe185c2da8d588d1317046be80408b83222c01580290d6e2f1a2c1c005000600341e885831af2220a2c1c005000600341e8850104f60cdc32a885b0a8e0dbc68b43d1800a000c006843511160cdc1a3802b109e170434488211bc6160c286887b0eda220c63283d08edb1234389c4fb0f7d160e4278005000600343448de3086a017c01580270b0a138c43d8573000a000c41084fb08fe160a344c0050006003413d845908ba222c2898dc7099a21ec06484f50fbe222c2898005000600340128027025a068c2b98e1087a30f4402045c1911610dc21a8061005600a43448de284f70014001880508ea170443d827b10ae0014001800d086e17464458061005600a43398d7d0ba11a2633983d10ba3246444345c191161ae413d8857000a000c23a800d086e018402f802b005200940138673113e246402086210cca11fc363827f05ee0c2c340885b102614c61d38a0889d71bb4445447591161bb4433427b800a000c13d8804822f10dc0028003022e04540d181ab014e1f7c23a83b315850d461b8876c84f710dc21a888b00c200ac01480050ce614c42e084eb110e1adc30b862f0d42220c2e883510d1228cc43d84f90dda09ea344c6c7111509ee19b8005110e17441a883710a621abc02f886b10e2006c001800d0b0a11fc13d887b01ba15cc4f283c30c06365c3ab45d19116017c0128005004e000c523800d0b0a11fc13d887b0ae613d42c1851310420ff424685471401160e00280031116009c0128a47001a04b40e187df0a9a20ca275c4eb07a2213a275c88b066e017c015801b000a009c00185831106370c01c887b0d72174427685050a12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e4c584ed11ea08dc452890d074e05ec4a6887d0c42009c0fb820311ba1b4c3328aef055620c441b82f71d1a26bc3b78279017226ec64040279316188427686bb114a0e9c23e8e8d0172009c54889371182248c577896305fa237223ec3a702f6253443e82ab88261884369866515de20c467182f905fe26bc393847905550e0605e8551165908de18b88f5074e08dc452836f13160e044e08986870322941b78317074e0e045478724870322941b78317074e05ec0fb820311ba18d43698831107a26b43ba8bef12ee21844bf8bbb1a3508de4c588f5074e08dc46e8a8f05e50da62e383f4846f23d411b83b9062e0e9c0bd896510fa24dc1b489870c6a1cbc1dd86d307860f044bf8923106220f441b89f50eea10943328c4b0c8615e41c08725067e07dc10781ff014e12a44bb848d015e1d1c5878a7b0a9e0bfc23e86d689532814289869714a2131c481865b14220ebc394438186d2261c397897f074e1b4c41884250cca26bc0bd83490701109623283878d7a393c20b43818c42352211bc8f5074e05ec11b836f06da229446e898b04fa261c1b4c211074e1e3c1d38aa084fb18d4369883113ea1b94605865f0c6621ec2758e4f0ba108de47a827d062e05ec1a98835046e0a0e4ce883700fd08de1d3817b129a21f439289c3067e083c0ff808f00021d2c369883113ea1b946058669046d09f647a85310ef105364608649038e0f2c1e4805d029a2c6c006414d84fa14ec460805d0c920f1c48683b9075e2e5c73488a5168e0c5c1b7898b029a0e041c38283139211745bb86570da214b441889ad13ea2bd46058bcd09d61a9a141c36f062e029c0fb8341133a1e520a6c14d13f909f64608649009201740e383af02ea1d7c5cb8e6916f5094e439887f057205043af41258d7a0da446e8125014e05ec311825312ee032406288c1001a0ea413e890d0d761a4447a829507a22b644bf86f10bea044418c8425044a2ecc1b1828307721e1c60544258cca104c4f9860107720d946ee811b157d09f635e8623062e0db413e822f0b8206943b58771133a26b43848837084a098c1dc88f5175633e4728425386d2237435e80a704a61b0c1e884a91182207c486831706da2dfa40fc3a9033e1ea671a897e89530f4446e8623014e05ec5cb84a9121a1a4447a805d02220e74332819f12fe104c54886d315de1c1e41882591ad51b660788cfc8d23188c1d38a868953188c18b827d034a017444188f484a71af41b488dd0d922a0434a86bb14a217bc378890d08b20c5c1b6827d16fe06944608b9700ba094c32d436986d225dc2548b9711820ea42a88db3158621ea254c977014e001c0678ac5130e21ec2db861b09521b241028b15144e25fc3fe87f7134a1dd441b869101ea243418b8deb11ea01740888699873a1b4a348c17b1492139c486848b062e1a42254c6b9162a25fa1b4c87b024a05ec06488c107520da44c386350e5e25fc36984130c421994577883105ee26bc3d4827886d321ec06488c10752031400680a70f1e084447a8369121a0c5c0f843698d7608f45248dfb023a30620f8c6d3106220f44d789f50eea0cfc60583491785049605383150d321a9404d800d0c860ca40f88111121a0e7409289770a261c1c13e853b11ba13142328d5b081a392c4c384590f1e0b341b441258c8604441ce809b001a0ca44868699062a029c0bd86d9024a1b2430c827d11ba356c43d89871bae16dc36984a90df909f61b686e9130e32d435e4125894e026c0068329121a07b418a86a3014e13b4286812512fe09f446e89d3130e1b1c5e4427d84fa185c31a898707fa207a36cc4a70c8604441ce809b001a0ca448686a3014e1c1c55586d90f8e261c3ba8bc90c6a170446e4707963a3a44418836d13ea23746e4887a8db30c541fe87070686082c46e8627156213b436c4ab1956221ea564cd5f0bb92b162e3863517912b0e4c38ab19abe289a555c4ed0a1a2d9c4bf4aa188ca36dc4bb49e18c460bf43328c3c8e8718cc2e589e1029d099617e8a0919da33a43a8865f0b6a1d0c1324a9991ba2a1e17e8aee94b30ca4195800c94a70a1c1424a47807604b2520c6970d4a07cc0e583cd0e2528ae2e58c7506521a9a3d1c3d113d11d76324838e8e870894308426385fa098a327c3dd126203c41b04643865a193a2eac0f100d10cd615785cf1d0d0a3e5ae836281af0ff4313887d129a259427f828f0baa035c345883709661dbc2a08742851f13fc1fe8eaf118221f44b2894d0f821fcc3fe87fb0fee27d43ba870d106e325c648817b01723a241d3839d136e32ac51581a50d1e1a2c4bf86b912c624346e28d43160e08041ff899f0eba198c321828f0dc9035e27f86d10da6150464883fd10fa25344b28627144e2b5c2ea8ca103ee1a2c3c987ad0e861e5c3e387c30e1e1e8c5208427082a02e419a83ff01ae0452520c02d0072237430b828106163a1a3e0cce70f811fa639a87e917b9120601a8480947f1ae42828861040a27fa51ac3a916550a8e3e489af193d08ee19682a304750c461888b4e84a70cb46ed825319ed053e003829d00ba053a519c3a90162343c5954a318ae63852412cc7506d5121e3248069104a0f8a001c003090d17d600185f48243000c0904a2580063aca14ac00305291d7e001875e9447000c6d1496f80063ada4b3c0031cc9) (ReplayFast.packedGroup 6 0x253443e83b9103601ac0858a050c3206dc4c3820b0da61e3c4188837110a1e144fa87f712fe0b7437385dd188e0fec5c641b7800223744c58373114a0db448686bb140a0e74132862e8217000446e898b126e0db44868373114a009c4358923073a25dc085898704ca0e1a085c00111ba24dc1b6890d06e62294013886b12460e7475840d79316000446e836d121a1aec49b8373114a009c43f830f060e03c41e7895f06c20d940f6800c809b104468140019316013408588a50002009c6e289370d760c2c72b8d831246261c06b839d12ee06dc30b88e103d2218450788570ed906de4c383d10ebd0136013898b03de042c452804d1182000401382af1b8a24dc12082450d76332c03a896307c6248c0cbc3b9073a13a2085c04d1182009c157830d036e262c49b8a8319960f8c0a68b8304fa00345cb81f105de01a412a819716961194212816f09da14344bb89870a76042c4bf41f1809a2304013830d000206dc4868a83055e24dc66583e3029a248c1ce898b1b06261c0f884650c2e25dc70c827884fb01344608027061a00040db890d15060abc49b8ccb07c60534491839d1316085413e82791b06185c0f8898684fb009c02688c1061a00040db890d15060abc49b8ccb07c60534491839d0772262c0bd823f03e209f44c341b7926e01344608027036e0ce418682af1996070c1f1881b001a08f453e433981da030c0e0806914f20f3437841b7861a01344608027055e06dc3788ccb14cd0c360f78026860b0c341828068809b0ce44c3804d1316213c1e887270dae25dc2898e630e2a25fa19cc98b07520134393872f044625fc19c8976823f07cc120811f147101364c58727009a11944bb8425130e1b5e2a883a90dae2ea2026c027121a24dc185872702a61d2c4c3821b0c6a1cbc6c1828112fe089430986210076104c02689f3075a2de23a5c001075207c219cc0bd1c6907c618b81f106721e3a393c001114a3714452802713161aec427893707a20ea418586210cca1c9c4bb874b130e1d7e7318b0d12fd1d2e0bd80271ab6360c746822508261ca659786008e4f19943108027126e0c2c1d4817b0dae25944a6887d0aa21f046e98d55130e1a2c4008c811b051b5e4c586d712ee13b4000887b07a21c9c4528e5f1b8a2714731472789da1b5c4bb887b07521c544bf84990d721cbc4c386d3177220c238ac87b0c420ea40bd84130e2a2c344c34715800221ec111890d0da6199413e8831069235aa36bc4ed13161b5c278897e8daf02f42a883a90d72356c4c382e78db6063e41b876f0fee063a0f7c30b126d063e1fe84bb0d16064a000c0011182063c49183a3004e095c157894d10fa0c645bf897703de20c441e81d3135e1dd41dd83bd136a3b4448680b1017602b445282e7130e08045f18bc308ca262a173c98b044718d411141ef831e1a6449141d3863205ec41881ef1079063e49b8027075a000436b82e7078e0c9c38a818f03a601a4389869314e9063e0c8818f149d1c5649b800111820ea40e588a50162262c49b83c7064e26240d186bb1cae20ac11280d30da620c441e89af0e1e2f0c089898709da356a173c6d7000223041d4890d0e2a229405882e68e2b000446083a9126e07cc0e58a8f004e0a6449b83ad062e000446083a906160cf40fb804c8daf262c49b8027075a0004460830b07c60f1c324890d1c4225dc36b80a70162229428982628daf0ea41734001804e24dc18581530766000449186d7029a0f8a36bc02700ba288c0a2800c8cf30514767400180021e1411ac8310d31000649b852d00020f7c23e4001873a19e4452894d10fa1a64418883d135a26bc4fa8775063a26d476880b503ee1b5c4c3820100021d2c4c5820103ee0c641ce817b004e24dc1858257055e253443e8c5d03b208d44868bc312f51b5e33c8027126e0ecc185898b0c6a0f8c14081c7007919e601389370766054c1858a8304560534491847d0a5b029c411447d86320e741dc802707660abc4a6887d08fa012440d890d095214ec0b7813113a912a618c839d02f62c747488463106226b43c289f503b111f618c839d02ea05ac29d81310f122c720b9c02707620174321800d028a354c0b9867902dd107e1958714866b0a8432982cc857731d452e402f805e09a4019870084cb0ee427442638396372a11bc1cb0d11009e4c58027046e243435d88f5074e05ec4a6887d04c6261c13284ed1c9e14342898417055625fa132c3a70d92356c35e86191531098e47a8237121a009c31382110d760e9c3c786d31b6e20dc41c89770fee1edc5028465110a2ab446e8c9d17a6107c1324027846e243447a83a71316009c15d89870422098c4c388a506e623743c7887a857724344c586bb114a0aec1b98d5b11b90aee4c588a5074e0aec31a88dd0663080c17e899717f90aee4c58a571219098e10883a712ae18a430d88dd048a24dc72b89c10632248a013c98b0d8e13b447a82371316229448683a7004e261c108828304c625dc19a80b907fa2a8c3fd8deb0e1a0cc2131c6bb114a0e9c2828c9d19ce189c10883a71aea175c15d85b506e6181412288dc804f262c47a8237114a243401384eb0d7611f42678c9d1306174430288dd0cbe08941b982fd0c5a24b4131447d8d760e9c4bf8e8d0a0a02e449b86d3082e20f426e87751872248c59b81f710b5)) (q (ReplayFast.packedGroup 6 0x2f720d0c25311aa06840bd827d12d218a4235846d08ce33c213ec6330c5e09a6502838684a706840bd8253113a07b4000826912ba13f413e426983da185c319846b08d207a443089611cbe09a426d80d301ba24141228367056f1a8c302426993c609a213ec1ed0002151c64687e313ea3182129c1a108ca25740bd81ed0002151c6dc8c6083430684129896884d3211463041f18dda00020d0c1a112e207c444e892f04bb1bb4606800083e324bc0d0846d08d205ec0f888d50c4631844fc884704ba32ca0f8c9710e5e09a44b041a192e207c40d088d504a625a43978961125e09a63768d7d0001094e236846908ce05ec2db861b1a5d06864b8892f0c4a11b4234817b18c2212c42387750f6a1804112822f120a395c48d839d034227e20f8c1ed00022274235846d08d2119c0bd81f111aa140431280390852087e3ce89f50dc507c60bd89710002094c0f8821f12b9094e236846908ce186431a89690b6e34ba10fc8611afa25820f8c0010a0211ac236846702f6151c51041ed92e21bb449741a188da11a40bd81a10c021a346b641a188d211b42fd414d862a0c6435386cd0349042e2e888170c8a1fb2044c05d0112259a06bc8150cf5009e1dd89908027037c6df400d8dca1b8c1e08b8c8007001c0654001926e000c000802700260e5c1d4839d1182248c02e8e6901ae190c10f800d0216053433c4173862e082c0bd8b7317fa1bdc1808c7d1915035e001802702e61f346a982a10ca6235c43982c68027035c00088dd024a004c4c341258c52082c4ab4013824a24dc013801312460eb40bd800309d607b44608a090e5a204c421898b0c6618bc50288a50162094c13481f112d60682134c0030c6618bc50288a509d6035c00088dd10fa18544bf8e5f193a18b401c81150ba2037432f8bbc84a7000c3198a1103e307a440b41ed800604940098923004e262c31781730f9a354c0d0c8d70fc105ce001802700ba39a46378172824b262c09289370026248c0d0800111ba188c0bd8665038a261c3948003094e1044209897f1d1a35fa092c00111ba04944c381c584161e3a092c9370006199400989230342000446e8623004e0eb40bd81250a761b5441889af13ea312c2b686010822341c209897e8343000446e8225045e395c48641258006144c01389d11ca200343218219029e04945174013951e004a03ac4f91ae1004e4c5800111ba035c76881f700060c6466f8987002613ac4da80a7004e18cc31787e1140a229405888c10f9a185464e88168027000446e80d71da207ec4da801302f6188c03a8a09015a204c421866518ba302c1df8a7b060212aa03ac98b1182000446e862301ae26d4053831902f624dc0018027038a0b4417d822d00ea068443f81ed0e9e31e413488a5005a144c43141ed8f0a27d416e41c581ae009c157894d10fa07141df81d383a61b4a0e2c0d7000223740e28cb51219071606b89b5014e000c00088dd1da2230449b802712ca253443e81c5114a070c19b887f0341071631181fb19ba0c0457741a1804e0abc49b8ccb1182035c23e83e2829b0eb40dc807510fe2da2001c0031246009c49b83ad03da07c4460814d0342071451283e2838b0adc43941a18006248c4bb893703e2009c460805d03da262c1d68001038a21fc43983e102820ae40b58b97114a068433a8e88834307c446080270006248c02e8977126e0f841d68873057221fc0a0816b172e2294053817705ee05344c580d7000223744b2894d10fa188c1748e57121a0c5c5f8822f16da08240fd81a083e3262c0bd8977126e000c49180d7000207c446e41ed931605ec4bb89370006248c06b800111ba07b446081f18aa22dfc1d480bd1c4228a4346868f1aaa243441e88371002395c3ba876f044a0d1425d81f704160fdc4c384d10c4617da0f6c0031246190c001892312ee24dc0a98027029a0eb40008b95151a2ddc53482530caa0f8c5418e891149053601383dd0299042e01383ad0096042a0e2c027075a0b3c55d8643021506860e2803304d21d3c4e58c5501a615b40d041c597122c2c4e5872b158d000e4c581c5114a25dc49b80d70002237401382af129a21f418c839d0dd22dfc4c388c11996070c1c386990c5a32d441e81d3121a1dd43ac83b9136a029c00141c592ee035c0dbc39d0fb631fa085c02700ba012400686491ce9035e4c5800111ba0db448686bb126e0dcc452802701ae2a0c0e581f31182206c0858977036e248c72b85f50499042e00088dd06e6229406b8a8311820ea42a880bd0216261c1058629033f2c64692410b800223744c5836d121a24dc1b988a501ae072c40d810b038a1af2085c98b000223741b6890d06e6229406b8a83118202f41d483d10f521aec286819e81af035c4c5800111ba0db448686bb126e0dcc4528027055e21ac491810b07c6332c0db8977139e154405e883d106e1dd43b78b371556082c4c386bd07a2207a0dbc98b073a000446e836d121a1aec1b988a502f6281430c81b7130e18bc1e8866513d225fc20981ed06c607be112872883db000446e836d14b224320dbc619073a0c640bd800111ba009c1578965129a21f410586d3151e2cdc4188837017602b43c289f50fee0b742ee8c4703f22f9c6fe81371d15042e4c5800111ba0db4486893706e62294013886b12460e7418c86bb02f6) (ReplayFast.packedGroup 6 0x3afa136c80d042e106208fca3903e608ec09680a5147207cc11d8127014e0784276811f12b222244c2891904de0c344be827306c2089413684b907c6263c1cb821b055623ea139c11f130a09bc186897d091a029451c81f30476049c444895909da029c0fb81e10772206c1e3806b034a34044c7821b042e23ec5e283190732231c1a1876b0ee61e143868d990b5d09be08f825f854a261208fc4ed0476144c08f82d084770294137803b10360d8208fca3903e6049c0f0811f034335f44ba411f8d7630e40d28a4903c206844aa8549118a029c08f84130ae6349a0d0cd7d1569047e2a480a50d7607dc0f087f1013618840d040a5814a047c112823d048208ec12f81f304e60a8c053835d03e224bc5cf88c7075238d21aec0a5023e089411e82410476097c0f9827305460a966be81e0854707844c28ab50d7607c46ad88bf130215346da427381ea291c0e0423b83e6098c2ea8128823f193c13b803b10360d840788069023a097c38980ed0d761a5c34a811f07c6078455988c5014a2614406823b03ea0a5c15288fb072e07841da812112fa2f3c6f241219112256427882aa814b13b40f083d1014a04841dc881b078e0f7401d81a504ee0a0411e835d06be1b1c5e28df1118e029c72e892f0a92145c1cd84a51602210c34341218242097c0f0867112ba089413980d301e2048c2768931050218643638919130a104c15188311bee0f8a139c25f0ce202940f083650d7635f44c240a5824213b412f81e105a2136c18688c5130a25f420986210cca081c3de893712ba0894120823d0d62034c1b2869704e602f440680a5118d09ce4be848d15a212dc4c78551118e2e7c09382731c4925763278361024609da49bc1e10772206c1ee89f300762c5a497ce5d12f912962a88d5484bf0cac19481e104be1fc4613850d1475097e332862118d207c451d41e1848a078412f897b04ee00ec496425f84be00ec13a88e10d11097e49781cb00b607dc1228c75126e2acc1b380ed12ba172c50586730882192c12f84a492c32a44492425f84be185c15d89fb061a04bc053895f95220692252c4a5145525761228937156631d41b380ed125e016c4adc43f07ea25363398886926f24bc02c86a506560ca449b8a6f087a015a49bcc750d460914443832b065224bc02d843f0ce524be12f8617125b1a2440d832b01c111462668451010a04ba0dec1cd037a01a21f9c49d07e5248e71986f0910701744414895912a22347518e228b3b026c754407980f2167248dc225069a34d4307407980f2166a42bc11310ae0452486cceb1a9d0aee12282ba91df082405a8b0682970cbc3ae814b00d11b861d387d2841b08345fd465d8422255a2a1c17b16490a160198eb883831b0440d8b6311dd029607680c3038202940344017802e00541a242078cca26bc69d8c53138e1802037c649071900464fa87850742081c17e8629199e33a471d865d195207e46b085dd19da1a34345806f18ba00447218cbd0e160a1448285430dc214a2482c135026e1ed247acc9d0ba123763608ae4837f06fc0e8806891ab0cdc09748c1862e05ec50e8488801f0e641088a9116861d94007847909061c2a452c3a90a9a118a44ec2531939220e53288828bf731d42fd488380ba05bc0a2882083cb07941f746d980b21b6223ac0b108e921f65fe8bf517b921ce180879290c71bec378485780e21e1a40fc48d09e212da3e6c3711969068618c817b073602f41a1876b0ee626bc4fa870d096e1a2c33285fd0aca302c1128acb1aed05ce0d08172805f068401745af834216ba3e0c1a1164101560d08054850b068414247b58342267a118c1a1046103a60d080e88f67068454d469f83421a7a0d8c1a103611eb60d089988f5306846fe46038342180a3abc1a10ead1e560d08dc08f2706844d547898342300a385c1a10e151e1e0d08b888ebf06846454755834231f23a5c1a1142515560d085548deb068437a46ff83421bfa394c1a10f251c9e0d087b28e0b0684382439183420e4238bc1a10e2d1c560d08bd88e0306843d646f183421c02376c1a1161d1b5e0d08b0a85cb0b944be425186ce0d941e681e383c60942321c983048a276464e45fb848a24422d9c36501da0382065c153019511d61b982fd04061d5423a41a1834225c22d8c1cf025114ce29585330989076635781d8801b1abc00645af873e294a118c6b3046116b6357895a80ab0dbc02a45ab8c4e375a2d4c373185d169e31089ea86270dbc189438187520e0222fc62508bd16960108be28b170e9c73c41818d5e06022c3c6ab13c1120628084808b0b188c75e45818c5a3aea2bfc5011d5915a63558e588623072c18845658d5e32622b0c6af142d157e1b78e1a8a2f162c28b455d8b1615a22acc58b0ac9146e2c5851a8a33162c28c45578b16161228ac58b0b0d00062d98000839b073400041d183a200020dec1bd000106fe0df80008a2315fc000450f8ab20002285c5af000114262ab8000839f073c00045038a060002274c5b10001136e2858000897716b400044ab8b02000223ec5a9000111b62d2800088d7157400044698ac20002233c55f00010ce62d38000866f16ac000430d8a220002168c5150001094e2848000843f143c00041c9839200020f6c21b051106860bd81a1113a07b4000825311aa11ac236821f08d2))) (q (q (ReplayFast.packedGroup 6 0x255c67188c905ee07dc332897a843b23ec35d8197043a30ec1e88505093221844ff8d0701f6155c29a853316b623b42ef421d8d7618bc27586bd03d201844c185d11152191410e867486bb065c0168c0d0fa50d4e27e805515290a9601683730c5a00e412b819708fe140447d88eb10b223dc4b98125073a0694151872d0ea21e7c133842b044a100472b88e5192a1e4c054871506a10a8e316899b0fea26cc5b981f90bf2311c70187a884ff08bc2a142758c5e1fb20dfc055136d049e3308cec805b23ec093802d11e2224447d81bf11ee08ee7098386837f00b400288f0805b224411d88fb037e00b447442718da609966b98838805b07c4016826503e2144c36183d1187627744ff8e9d033a2d6c2ab402d82f6144c46486330d7a281447b89730c3211fc13888e506da0c5c092891d072e22bc0e18d8b025e034c0168273135a0d4c1dc83e305ee385a139c7f3106217e44ed86d084e318cc50285130d7a23dc0bd888511e615cc27a88330a76131c26686a509160fdc26b87f3155908ee06488af0752029c47d8513037e232447481f10a9a2cac418883d13ea1dd42e088e50d76281430c823b0d7a23dc4b98876847719943d18ce511e506fe0df88fb047618d447b82050c3223a40f886650d5611fc61d86b90a1a00144788d6319e108ee47d8197037e08ec00288f104cb218461d423b91ee06fc47d872f1876065a0dfc8fb037e109447b41bf91f611944788005032f23ec093c1f111d102062678d7d0d5100461d086d3106220f441b87670fee0042007c30d0b61000e4718127001e020449e8003032e090411281be83831a9434b849d09323a5c1b241bf82f622ac11d83c7120e231c1d481bf075a23ec369883112fa22244ac83d10382355c4c28d670d82140c5d08c54837f0f8c4fd81be847705ec0d2839d0da620c41e8823a84c3140c4ff423b8c4219944be89af18aa18042b68413130a359c4fd86c10a0613820eacdad0da5065e1208225115627ec0df8121032e13fc05c888912b239f411d88c7076623ec1308665017207845b783bd077e2a4441888371072083c0ff89f50ede1edc62582650a9e07543a582ff0c4219f20eac5bd03a909966628e490e06319a11dc66502f612946e988010d1618842fe4197824209941f14121872e0e741f183c70349000e040893d024e003c001897d1476065c455836106c6034c360898509e612340908215034a2a2c1ce823b07662bfc463423b87c607246e988c682430d8c360898511f60e9c0bd81208007238c49e8081001e049c0018197878e028e0cb81a48007000c51d83628007028c47d8215034a0e7418c836102f622ac34b86c1130a08ec1d988c70162097c0018275066e13241fb827107ee00b445584f904e509d61b080031156231c0588985042a069418c817b04da132c1fb8271005a13b4139c6210826081c656427184ee09fc0fb821b0c3211844c740038006025c406426d948a131a12fc4f7146108ee34b83e303460644611823b09ee15cc501853b0a36131a11dc69709d2142c2634215864e0eb452e80db81b6234a0f0ca6316dd028e05183a702f62614455888912b2070627c82aa81471b0452e81a50d3220c44fa8c371621021e2e680870d4d020617b800f11c624f418588fb0c420e9c577400f927a238c093808111f6028c15d88ab034a0e644c78211063220644fa8785034a0e644c7817b0c4e22240e08a8f1bd60b7472182ff0162003a0e6c5830ca107064c781a5063205ec444895903c21b4c4af85bb106202d4054878513ea1bec16e8e430de1028e12288e70c62190c40d8c071a5102163b987710e1a26945b040818102206c51d898881030704318830b18ea091402d8a3b06ce0d8c05189d9101a29c410a85cb174e020403e80850ce6184426f84dd039a195c4fd845d000107361ed82ce81470aec1228c7514760d9c02d81c10c62186418588ab15ee256c61280a3039a09dc11d8a97110d08ee0fb81a50b6a07864c785d70ff21a620e6c98509f2016c318830b04ea01f40e688870b060ab416482c5072e0ecc32b88c71be6240c4be41cd8c9a19ca0e0c30b18ea09141bf88e113b20d8c1e68c9d0267181430785830ce5049e47180251279048e53288bc823f0914443411b8076073409640a5804a029436080f51492201401280a513b2091425083d114aa2b62052c025126902760f983df05e9015e20d88be804b02940fb81e107a200943d180f50d822b5451c823b149206940f9812d024e13b428684db014e2564444897d173e28ec4068b11118e070404e8e0107720f3c0bd83190736152403580570ada0d0c28e876b0ee61e144fa870d06f61bac25e81330cd619b41fc874a804b02940f0811f01da03c4498811b024609b408f811b01da02940f082d104be085c012425f823607841688d7d0236047c078893105a202940fb81e116a626041fe85b70c3a17643fd87f70e1a20dc56988bf1d9a24846cd411b823e07841398271039e290408d825f0d76356c6f28d7d12ea00144c0425f84e609c412f81ce84e7047c07680a503ee078401d8275023a206c52b8a3b130a203438982170d2e263c6f284d912f909c6052811f01e224c407681e104e209b6406826d14c109c6052812f014e07dc0f086bb1ab6295c1388e57034a0e743c7896084df10fc21e84330aba) (ReplayFast.packedGroup 6 0xaf40164297852e00b215fc2bf00590ae615c802c860f0c1c01642a1854200b214fc29f0059196e157865a8ca7194c016429d853a00b2185c30b0059013e157804e859b0b3401642c9859200b2165c2cb0059012e025802c8cab195401642c7858e00b2167c2cf00590c3e187802c87670ecc01643b1876200b21dbc2af076d02ae0558a2c8ce317345d3422b876608aa336c5471d2119ae1dc8a6c837719241f140af815e2e92031c0630376251a14cc29900590b8e100821317cd0b8617082e310690b16162802c8caf2e2c08080590eb90226044802c81cf0c5c07381fb067911ee0968097025d0226233808881cf0c5c19e89a30412039a158c2b100590c8e0d8847a81cf0c8c073464f8a3e1552326c6c10b050b5e34182d70cf506d61c887450369190e1f7886909961a74037418d93ea15dc1e18ca70302318c0c640f7950621bc16f805d0a1e11a407b88048b97123406e8af509e62f52277c7db1da112f618b8bd6896f0c5c452428385061c9225acc9d0c1d086610c802c87eb002c00483f0851f3364768421b8b960fd2106c6b9126907f631480dd12920dc4142820d0dae07f401c826680e30bf4729406d843600b200cc547094e05ec036888d0c86006445184ef091a106c1d3802d043637643b784b7096a0ccc1fb87470b6a2bca036c547094e34641d486d5106e1dbc0368acf114d01b62a383a90daa20e43db88370ede106c45186b9094e34646ad84ed08fe373c25e81f707ee331c268401982f61ae44508547112e21340a986431ab613b423f88331c261b442b685770ae216bc20b8831106e20e441d802d09ba1e144fa876f0f6e1fac52f828f17f228644498019034a01b433f8d3d05f206c2036c1a302a6197c33489110362090c035864914e601a200cc3a702f6226442683bb18ba0a1c4ea81b10df201b4038820f017e0062321c005114d081610288608c3b093403445fb886610f42ac428f8bf631d412288f9051d17f62a586d08bef0c7c1dd8378845316fc11485f68bb3190c12286de8bab151c53f8bdc897f12fc363863309d601842e888ed0c96252a085c4eb021516c632285d084d718cc317826a821313fc0848e3c8b5f086c42d45a58a8e1b42190c6af07861d543c9832089670ff425986d10d162a7441b43ad875a00b22d0c34d050a083436b458784960d8a28ac19d0a2a39842ab419d80b206ec0ce8cfc8587204435c8499177100be3328623045e1acc17e85870cfa0f041e18811103a26b43ac82c3005d15860f882650d31076600288bc8273231c46186270d3220dc3fb81d9027200b46ba884f11620dbc44684651d0a22f209cc1d9055e1a6441c87b7106e1fdc41889f50f0a0e7418c817b116e214412b8e4318ba0d9c32f86650cc6213c30b8633116226341dd856106de0dec293888d08ca22f43ef808d02721ce439d83ff0dfe100c2ee41d98d3220e43db883d0eea20c44fa8785135a0e7418c817b116e214412b865d1da20cfc7218c5d03b20d9c4588665109d145e24c85168b07140c4ee454591b6223c4f488d88a37146c2d145218a4a14842cd45338ae21b8a28dc51f0b410b6e17182da8a2f140c4b7450b873e2e04143890489d338a445544df8efe22aa26cc501115512e60018912895b08442ee44a589061a0a230c6cb065a36821eec1a907860f7220cc54d149506b624e84990201069e0d681a70f59101624c8503098d0f7606c81810aee06321e7c67b05ae1eb21dfc0350dad0ef64f68870876b07647684323864610121b3c67d06ce19ea03bc077191d0e8619185448323064403443998c7a23d21c6cbbd0cfa19ec16a836780f61eb21afc9891cde0d8a18dc2251782091210ec5031a7d079618e85a5063620a203cc571185238e403c80fd0361065e2c18ea48313131c54984cd093a07941c6402d831223940cb802d06de23a410e8a33115d0a96311871a84d713ac2e888171286191433a421d83122394016836f032e040c47d821d119209ac47882a506be30ec1e88e3086bf0624472802d06de09ac47882a511ee189c47d819708fe05ec319887b0c2e14140f488f30ae627944f38cf10772069432f83af0ba2183c34d86a30b0612b2152c8fb031223940cb802d0c6a07a443088f3187627944f3863309d625b42e88817077206943e8864b075e3332135c8fb03122394016836f032e151c05c800511ee2d346578d8103ee0fdc268421d91f60624472802d06de0c5c12b8bf1043a23c4135835f0d720d9a135c18911ca00b41b78257032e216447b89730c5200e415282a306021d44135435f91f606244728317005a0dbc5f8821d11e2095c0cb850100720d9c282849906be1af405383d1179e27fc683844106ff06742ab4367831223940cb802d11f623cc61d8c9d13ce1af44df81a486bf0dbc18b817b0a0a1af411783d113521dda10ec18911ca00b41b7819711d6216427e80b906a611fc55281fb0412087436b835d97fe33ac661421d807218b41b7831702f604543bb873104b2303a0c4c197005a23ec35d835d043a23c447484fd0a8e0e7460680b907520694457896318720624464421d832e00b447d835d0f56303435d83a9115e0e740d289631192395c42c821d11ee25cc1518225078e20043a88bc3080e093417b890686bb0d744788197005a23ec606847f043a23dc31381251686)) (q (ReplayFast.packedGroup 6 0x14da123c247052e2eca136c8390f6e09a617e8c4e8393072402b421d87461b520f5c3a30da5015e02b88c683630b8433e82d305aa20d2037c3ad19120a741968e7700de0c3c1634173839e1aa209cc71f17ba06c2085c21f113a105a02bc10b118622d402b88ad10a604e40b9834704e604941378db7117905ce08588c3116a04e402b88ad11620db409281f1171e0e5c0f58005117a2d643e3853b13a23a746868a930cae383209cc21d00ae22b408588c30c52214c446837304d222c40b98139117909a602b88ad0216230c1b98125171e22d4314885310a2395c11281f100720a8c643421d8216230c45a805710a622b43c78567072e09cc5c788b10d760872085c057115a22dc428810b04d222d413688bf0d7214341e881f104fa034c16180f511610b0e332817b06da0c5c4e5827f1a3e2044418877b0b7a34cc2fe88451c8e1b8a13ec4e709c6127c0ce855684db042c26788b512aa07c2134c8b504d207c2135c2fb0f0d09a60858269117a1994446817b07a2255423f85010d7214144ee849913fe15b4136853b144109a6709810a843b395c1e3832718720ba44f780f91551042e02b88ad0c5e042c13e888d116a04240f8841103d2175445e410b8c5e18cc134888d116a13ac31786bd043a18cc13588bd03d212fc085426b83e2015c456837304bb07dc5a6421d8c66015c4a18e4f03d205cc45e41d983f61b5a0b9c88d116a015c456842f118609ac20885d503e104e602b88ad00720c5c45b88510272087c0ec87790ea22ff41338301044e097429d821d0bf21ff43ba88ef02e5087601c88b707ee100410e84cd0e2a22fc05384f906a1097668e86d1080220f43ba817283b3266c3fa89b3068217e450386d082730c5c5f8803908fe140415186030e5a204c29f854b192a2ed202bc8b503e2015c09c88b31186076445886bb109e0f1c193835f046f1ffc6b741d980ae230c00288bd03b222345ac846512aa0b0c6b741d9868e015c09c88c3000a22f40bd88b3116e21440818c0d03960c2c1d681d9117e081471841d98c4e11fc2678d7d0ae6279464e86330c2e180c67883c30cbe1d5c3b685d100d6090c34d86a3090d015e45a81f103b222f402b83a70b5e076470988bc83b318d40ec886103d22554084c63309d61af403085b10ce9015e0ec84a70a8e015c36a872f106e20ec446847f0f421dbc3f587351c26105c268841107ee04220ecc8b503b2044418c806d03ee08dc14188b1004a097444641d9842e1f7c03688b5074e08dc36988b110621aec42783c7175e27d40ec4237862e01b40fb88b5074e0a0c369836f106222344fa84250e5e076662588bf0ae607c20e5cc0d097905f602e8b9f167220320a8ccd30c5a2dd41f686850d1a21d44ba86d308fe15cc4188afb10661e144fa83010a9614fc7218aa680cb1b4c3fc8722802b18cc364861900ca20f441b87750fee175c00a868d152237ac0d280f18d520c9c11b40658c6607c434c81a5064e395c61c8689049603c407681cb025e1aa40a88ea70fbd005631986c90c3207c401285dd0bae0fdc2da8015038604a409786d901da03d464e817d02a20d64193835b022218441ce865f19da0bdc17e83b300c905460e18689010601f476681510d9e0f6c2c3417d91b6001423f857309ea23644d88832802b18cc36486190bae16ec34685dd002a173c6d2834703e20094081817d10aa22b405688a50dee1e0c1ba417d8c661b2430c85d70b761a142da85dd002a0fdc2e78da5188e0d1c0f88273024a1b4c0ec8831107220ec2a680ad017a27d43db87eb08fe2d141fd867b05ae0c0432f84d710ea1bec3d48e470de236540be859e89af18cc0f88885099a132464e849b093a18442ae824b0865076613781d884e70ea41d38b8f1162395c3548273049a07ca0f5c1eb117a00140f841eb84de07c446380c50fbe029c1058851116e18a40928397074e2e3c3be832d04e61d0c36686cb001611140f588b1062e2c245f8876b0ee226744fa89a50f6e20dc6238b451c061ca4180879483d70f1c0f5427384ae159c45886bb0be909be1058257094e0db44638b59116a22c435d81f104e6029c0628a9104de22cc1e381eb05da17d2139c8c7116a0db4458862903e21aec2538b5902f609cc3e3853b1a1a3a7426388bf091613d426b47c79a3a04ac1fb87eb0992126466a88be8ca3082c15142b184320ac22edc3f309950b261fe80b904220b244db868f0d16269c6f542c984221f1c3e18775134a176c6f541bf89f212340df41e383c60b222e6c5cd053e1942433cc5f0f7a31ea42cc73519d63082414c5b503250f5e1eb85ea902f10dc206422b88b21174262402d845600b207bc0f7005916be2d7802c842b085401647ed910600b219ac33500591d0e3a1802c829f053c0164305860a00b233cc679005907b60f6802c8bdb17b40164295852a00b23f0c867005917d62fa802c8b533ad401642af855e16a23edcc19005919c6338802c8fb3348401647d18fc200b23d7ce1f00591eae4a7802c8f270abc3d5405d80ba00b21ebc3d700591dde51e802c8e8b2eac01647398fb200b2392cd8300591c6e46b802c8e271ebc0164703855e306a375c93f00591b7e535802c8d8721fc0164385870a00b2358cb9d00591aa6435802c8d0f2cf4016467f972600b2024c04900590a6e14d802c857b) (q (ReplayFast.packedGroup 6 0x24ac47f8d37001a32d402e8934813b1884332820d091a104c609856d092a0002045c6210cca0f4400a84a701161aec0f8892b10ca083447f8413062e003446786351c4a1b440fb806d10620a0c69d834b18a50036209866518120032045c1f11ab600544678047011624d4763809d11fe34b4064ce21196a015c02ec05d122902762538ad917361a942b688bb1896033c42180f71aa9022e46788651256188433286ab0206123420982931812304c2bd800d11fe081c3de883117f2207c64886d5017e0ccc37687b101ca21bc06981d708e5003624686650d560c5c1528801100626cc3a08845192216f4006405d80ba3b1c4024059802a129c02c838710f622044a88ae311be022c33484fb08fe151c3688833106e20e42bb85730ae21e843db8bb5032a32c2045c47f0a8e338436840599c260052016cd7d11b5005600a84ed0a26143472782d112662d4c403847f0ae635f4319838712f2189c4198cf10a76153432f80570386016446c80250c2e25b43b685d114ca090c2da858b076600b43f6816f07b204fc10d4059802a144c49982d109da14345a98d7d070e15cc23f88330a9a015c0e1853b12f2251443a8059072e2b6c1d387ec80b3082c3698065011605440d24015802a0164499809d08ce032454189d105be131c2668a2f1a1a2a4c34b83f7020224e452d8d5b07e6233c02385a90e3619c42e6867505e2170a080c6d3106220dc41c89af13ea1fdc3db81010c5217e204ec17b10ca24ac02b877d013a24e43698831107a20dc41c89af13ea1dd43fb87b70202082c3148125137230ac39185dd03f234b4346868b07ee22141a1893507f6100405380ad099a1ecc37d853b0af214a43c586e71c7204dc0c183c4820305ec43288cf08ca19942db861b1896302c6ba82db01e7062c1b3409d8efa05ec432892b013a233c11184651ab623fc332820d0c42104c3698ce31062120c23c89af13ea37bc006409d8d7a027448a80f311fe0eec21c40f38c46199404e80470efa05ec35d87a3126a104c07989d1100a171c10c81ef05d503ce332853b0daa20c44d78c530c020ee41128363083e0ca4402409d808e027469686bd0d760c9c50280f308d614245fb85a91cfe108c10c83f281e70c9c35d89d11ca2177c402849b0f56086412385a90b86173204ec05709821de440088430d7a05ec33286231896302c2b683b9013a03cc47f86bb064e0d8c1128d4881e705ec13f84d3054902760bd820d126a12642c184e5082203d415288fe811321bc044877c80b300540f8403f9afa083200ac791007e00540d28059013a109439781a0813b0094484825710ea25e404e8831106e20e44d789f50fee1edc43d86650c3616dc6258d75132a15dc1b340598f2200fc00a81a500b223644a288750d7a25e4045809d8da628d43688397074e015c29d81c30fd9022e23f8629041605ec4188837107220ec4fa87f70f6e1fac62385f904d22d141fd83ad05ee391c37383b907c6068c0e184170b3d00563c8856110f600fc46c801512f21af402cc03f11b2251443a879107a235f44ba86b904fa034c07a82c3121100561ce803f0f2204941058a8f06da09c459b8909014e0052027c121074e1b0a01fc09d0f22013c21d810307461b44319883b140a1fac30c803f068e221464e80590416005405380c904e6067a02cccd50a8900fe3c8804f074618cc502861908761b4441b87f71bc220ec3f588390f6e20f43ba803f0346070c02b83a919aa11fc5a28ce30b3e168c2bb857101e60a4446d403f8f22013c2e783a30c66281430c843b0da220ec3f588390f6e20dc3fb87a1107a1dd428a8831007e01641ce83a9074e069402b80c91b16017433c87d50bf20fdc264886d0d4a126432b405982f637844fa8cd508fe2d1467182d705ee0f8c1dc86e71b2a15dc079885511b6016468382910f5a1044045842881e726e42fc830110ba0fec65e403f8f22013c1d18633140a186421d86d110761fac41c87b7106e1fdc41889f5072e040424c803f01e604a4053819e82030e5c080820b0bf228340cf4101872e05ec4fa885519aa11fc5a288db05ae01641d683b3034a015c61f87ad05220f9202cc47f19c6198c66a88db10aa378425682ff05220fec6008adc807f0e5c24c81ad00b203cc0cf80a7007e04ba079c5cf16aa082c1d688cb119a375446d409d82021e44430861909321ae4027843b02da237c44089510a2a18e44388d0708fe2214079860b0c0e243c705859509521b0c0d283ad013a0f8c1dc8b3f1062379451a835a813b07cc14c809c82db1ae402786bd07a2341c2b6819d1896155c4218b5b136605b451a805682031e440278101009e0f6c21dc53b02da105e2a6805682db03240e18d8b025e131c517803f00b2020c03e81ad02da3b3455c43db8da20dd641d87eb19a9040646d89810d7a04046bd8c4a82031af4311866502021b4441c87b717c904062a683750b1e163402b83f714ee03240e18815025e1e8421d404f809e0402102c2051a0d0406368826508c9013e012853b0a9a0dd44e880570192070c6c5861504c604045c5819b02da00b422d804e874716dc6b788130fea26cc0c986d107ee0dd629d854d099a0d6e064805686b3015c1f9896686a30ecc02b40e7906220f44d6877501cd0b860d7807302310a8e2338056852f0b4443d426f8d1e) (ReplayFast.packedGroup 6 0x8ac6b2422d8f9226b406e857313ca0d3c2a141bd835621620c5c37f09cd060e3c98574826300346c440298556384c01488cf05560f440c588ff1a5a0edc49a83db04a608341af899b030626cc11783170c4605ec49588650cca10e40de8bf10786324450483b9122a0e5c17585bd04fe034c11684e709c6212c42486a50d3a15b43ac838f0b0204c4192874a84ff10e41dc866502f609fc3bd88450dc615b4270869d09421d1440243db82f620244018781108a09fc069822c876f0d7c4d98317055600a4467817b12562194246841309e219945f88c09182632444de874086bf0aac01488cf07a205ec3bc8801108609fc069822d126a104c152422d84a6138c2b68d8683171e441a38029119e0aac311817b1256219400688971b12199405c803909fe290c0c5886f073a0884116835f022a034c1db83b919dd0ede19386bb06c90d7e395873113ea1edc5de422184d61cac4fa822084d713fc01c8ca3158d08b617d83010d3e1e1c6058d91158d062e27f8a43017219940bd8819141239f433b89f50e5a1d44409854f0dc61b94563818b045a0c04135422d8c4631e40938681045a120c3a54339828a1eba155c2ab12720b2635e879102150aae20b8029085e233a0dfc6d71082037c1da406787860ed2014c00d112e00a449c8005005224e40df85b700ce1ae41fe82530326286c3f9848b177106fe03386b9005224e430b800504a61b22033c067005224e44328935037e105a033c8ff082e1aec014893907fa02e40338935193a2b4468087c30c2e09144d288290c09019e014893900ce0ee427f80b907fa0b2469885ab048a21bc4ec87e11009019e05c84ff0d7600a449c85ab10de0c9c4c4806706bd0346418883d0eea0342014c3b70f221e4c43783a9001a225c15583db0c6a188427f802914ae094c19c8337126a123420982070f7a2b041fb85ef0be61a842d4814912a500a61e8839710de0ea444b88ff083e16d434a86a1084624d41298d4d005213840a2846d08fa05ba211c31709fe05ec24680dd08261ec21dbc6d30f22003444b80b905560f6c31a8831107a20dc4d787750ede157c47f8a5709da094c4dd83b71269107e2538bc88557105c15586bb00da07dc05c8e2b1d3d0aae03681f707b618d40bd892b10ca1e4c0068897017213fc74f8e131b621b241558c3287b70f6c20bc00d112d0f6e27586330c6a129c35e80a5021638ac5a681f7179107861dd81e0876f104c2b4415382a60eda0b5c1530ab9015e0b5805682e305c402b416f82de015a1ecc46900ad0f5e2878056837306e402b40498092015a0b3c16700ad05960b2805682bb057402b416982d2015a0e3c1c700ad070e0e18056875f0ebc02b40c38186015a063c0c700ad012e0258056877b158c02b41498292015a0b0c16100ad058e0b180568287050c02b41418282015a09fc13f00ad057e0af8056828f051c02b4145828a015a09cc1390f0d0d2e1a585a081cf0db4073418d8d5e0632017c371005d081e3568206876b30c442b43b38d5e145a1a7c34f123502be05e80ae85c7084417141899a1a06221d8c3a918690e8e1f68bac81131e4c044438d8d6a172a1c3c32d0e85029605285d886670db44604251804a094202fc6b900bd0186362806080ab13cc02a432986321ba2020c36f008103de63a80f680df086403741098c5e0422179c627168908a6355822885e308641eb42eb8d66277a10ac3c704290a9635582a485d30dcc47742df874e197216dc37108bd0b6663a8a0083030f0c0c042d18d9a128a0e6c6cb039909fe1b6827e848f0864123414f865a053a05bc4ff016d0a5e0128a3683bb0b640ee42938d822eba052c0a51306133c64e4047818a011a148c06d15e5039e0bd80e681f71b0407d84ab09c907ce0f985071cba251a068c9f50f0a0c641ce817b01a109f600f80210a862172139c3b100ad09a62c8864e839b0a840e6425b8dfa1b4a11dc01d0042099a111c00d131d086e489877f134507be24d830d0a12131a0f1ca8d00ad04862a3853b0aa2048402b417582ea015a0dec56b073a26b440c41ad8f8a3b420d0c203050506761938e7a8323156c02b4183874e0bca0bec317073a0ed44da416d8a220ef429c412f936a04bc3b5415188d62a7a097c3bb0b5904b605380b105461012090c3b1150605f2080c97501ba242207bc36306ca09340c840e5931a110c31b8c9c819f06f426d894681930c241f1409d91be001446c408b9aae07c2023c0ed1c19005616a867c801b011c00680050029011e0f88015001a011c432808b0da620c441b88390fee1edc04e88ff0192233c1058ad6819327d4006817b002a0a5c05285b70c3619946258c0b091a3b242bd838c813b0034369883d0eea26e4467883705a2003400a87f7144e21ea045c0f70ef9011e00683a704221e3c0f88047052e233a02cca8300ad003600a84a7001a13b428682d10476260423f85730a8e20ca006c015094e003402c83871271016602c81f0801b0164006808383e224e202ec03b08f63872006c3d1002a003427881f1041a24d46ad88cf008e020c02e847d1735020e46788ff1a6e0322006c1f1002a022c2a88057150614ec31083d10d560b7c04e8d5b119e011c006805d126a104c103881880bb356c1e8825b01ea178c2d4812d19fa0ba402d807d0106078a006c8cf10ca))))) (q (q (q (ReplayFast.packedGroup 6 0x23c003803d0c7e00c43658a9310da245429d83f70daa0f4418c8831106e18843c289f50f420b74625856d1a0e24d42098b8d001a2a2427c8896807b001c01e8939043e00a4499803f099a1324679853b09362fdc235845d0bd2186431a847f119e165439c83f2807f001c00b803d127205ec10f8029126624ac43283f714b60f44517803f010e188429d852b08fe341c49a8413084213d43ce87a104a626bc3f38def07ca15bc2cd4031811e005c01e8939005224cc4958865001a225c04c88cf1b12011405083d100be24d46e188ff0d7600c2050c007011e087c014893319f21332018c4f9082600e4311863f02f60fdc47680cb12961e743d3879f09160fcc3e487750e1e130426a81d71aaa0c74134849300621ed202fc00d007a24e410f802912661ae424c84e71296028402f4045824e011202fcdaf00bd049e41e87590eea003404c8d89112e233c4188ea1011e00f449c8029126607dc19e831512961274157871a808b20dc3d0883d0eb2003404c8d89112e233c4188ea10c4600f449c85c5088200a44998039055e16a42f883f7008a36bc4a58499126a032e20984f9084d011641c87b7107a1d643ba8831135a233c311808f11fe08bc0d88581008902660068897007a24e4047821f1256219431a8a5711fe36c418b8099106220f441c89ad0eea1edc4d1833d016a07dc3e881ff0c42169c0d882ff0f120f0c1184099805224cc01e89390c6a087c52b88ff000e023c36d86990a76245430a84c7126a0fcc10b832519ed025e5478040810f14245174007801a021c4678621000e1474053808f002e24ac4328d89151e05ec1a2833f177e1a3438086d3024e1984418825913e1021e053808f02b1001e003862108fe023c09e4007805224cc04b80c7100a00f449c80070b8a079c0438af30562060c4674087807a24e40148933012e031c402835b000e18fc0f380a7002e24ac1fb84c3013223fc35d8daf010e39fc11e89151b1226d43b58c550c9e3a4204cc62107a2225c0478029126621941a383171b4e017c19f89350ed61dcc20984f90f9e2adc3d283131b0a2a2406f82330f0d025e01e8939000e1714014893303ce05a41fb84c3001a00f449c80291266079c04c87d10c6a233c31083d1014e225c0658d8902b600e404d809702a6104c6e184f911fe109c35d87a71cfe1dd47554153805224cc49a820d04c1026601e89390b8a00a449981e7043e054c0068897019611d404d8099119e18d452b85eb11fe191c0f0891482d300f449c85f115e616a44678475082d001e0148933007a24e45fb8a5b000d056e2a688cf112e36240de400782b6023c01e8939043e00a4499800707e620140a880c504dd001e0ad8007001a032a0b2c47f0b29056e014893303ce00f449c835b018e0ef444b88050b8e1ce457988cf1b12066c0b2408f807a24e40148933075221bc3c9808f018e201439c8178811f1e4c43783a9072e00f449c821f005224cc14a803f011e2fdc52d83bd0999005e01e8939043e00a4499844502d2005c1cb83a910de1e4c14a803f17ee023e365814f07e6332201fc191145d005e0b48445007a24e410f80291266005c0ad863500da1f445fb8a2f0a1200fc6ad4045919e24ac43288ff1a6e0c5c1178543106a170419e8187011e248a00bc017119e080c38181c5089a0ad40068763112e1d4c1574017805224cc10f8169002e11e4022824f052b1a5c263803f0545093e10f803d1ab624e20e2c4790c462be2022c553008a113c41d86d282d300340b480a70f2605644678203112e36241a2819b8ee21c241574169888a00a44998169075221bc063880502f30cb41a786cb06a905a6053815902b7233c31184790279056601e8939043e18d452b88ff062e1b4c41e8775067e00346d3413d8cca338a079c35b0546133200bc417007a24e410f8103002e38ac6c486bb1ab5005e2258449085a24ac43280f3075202c47488017107a05a200bc0b10eea1cfc18e8017067e05640ad894102f204f20b4c3a9049d03ce22483f7007a24e410f8029126603cc4ce883702d213142648191018e1b6c4028793056105a64ce883708920fdc01e8939005224cc24d86db0f260ac41f940f3888e11241fb803d1272087c014893302ca0a8c079839702d21b6c264883b09321fac49a84f70ae6166a0b2c21f005224cc26684c5014e079c3508af3052a233c1018793068903ce1fb8445043e00a449982a303222fdc07984c9093224d427b8447089237d2079c0291266029c0638165136a201471f8914811319944188839135e27d43db8995189603cc605403d8b9e087c0148933007a233c31c81c5011200fc364403d807a047447f83170b6e186c0bd821f005224cc0cd8de70916096a0cdc8ff062e066a1a7c273069d047610f8029023a24ca1a7c29d029e05241c94305843e00a4499880507e6031c6f2419b814e066a137cd57112d066e0bd825b001a36c4137403d843e00a4499803d023b1e44044403d843e00a449985b70c3600f46f38499023900f601489330f1e084401e8097147e04765868934807b201435d8a49157a066c18287db023a032c01e805b00920f541398686864b089423742ab8752355a13fc64b0ce5087e01489330f22087a129c6670f3a1e844d788150c020b4c340422d93ea05ec2b984f7045a197c371422b8932) (ReplayFast.packedGroup 6 0x21b412c850908d606941548bda854f0c2412182a70c760bd2154c01704c619247368de5101a1a941548d0a856312e4093888912b208c623f808304220e9c2c583170da62a3c5a1868b0b7216ec41888371bd60be417f89f50fee1e542ee83fb0802300439486f70a7e08c214ac083052a25f2157c6af0eaa1b9a14ac211074e36da139c98515aa0692137c1f1002d09b64ce8e9a84d3020c26f84bc84c333dc33941cb8396020a12ec55307f62b2212cc39f063e0eec2fb82590ac904ee37f87b50e7604ec04a42598c82142a06dc0db0279066e0d481af0b32066a129c119022600d406e80d507221c62127c15f071509061b98811102626b413e865082970d4418783070296203209ec1b9027908f646c8025121108c6048852884470014041420d8972137c1728b06840b003425c41e781a608941ab41db865e0ce20e8c0c31019070616782c70092184c218419b879e1a0a0cbc6a10932221a0c3c14917b5060e1b18cd106c1059e0228c4902e901564448985122601544be405d83a20c3402e40ab8c4e020e05580830752088c6ab88a681ff0ea42a884ff0ced02ae0b380ab0306020c49c802501fd02ae041818304ae059c05583a7131e088c03f88a7106220e43e989f50f6e25e46b786dd10c207a416c866b1301060e04180ab11be09b403f4167921e059c041890f0156060c0c38223114e263c03f883113ea065c3328c4b19ca15b4102419784ae21ec36e8505045a26020c3c0ab01060e9c4bc87d303cd060e18b81a111bd059e1b781e68157020c055898f001a03fe60688a6815702ac49c808301fe24940c181c3038e06e40348167032e263c49c83df030d065e07f852d1249061e45386151302279c48786bb0382131c36381e91afa03dc12682b682cf24e40c181c7037201a41f080ff02ce24920c1c98f01fe249429680ab1272003445380ff124a0d440418153030605d40b786150092260404f89e7121e1aec40d836511da21a20c1c0ab1272003445380ff124a0e7418c8351010605ec4a888810a76064458e8e91051e2f84418883d107602a405a863f0f0a27d43ba87eb1c86076c62e83b90dbe237c0fd80a117ce12140d7837d0a461be207fc0ab12720d4404181830346070c1ef83e1038e06e4453806905320e2c0a2816102be0574162818909da27ec30a86c70d8a260407f8573187235f46a7820d121d060e04189fb015624e41a88183030e06441de8be10d960a84526890f0336065a0c1c0ab12720d44196834f0d9a1b2c5f0804b077a05c40c18230832f02ac49c835102a6065c0c3818302de11840a48be0832f24e41a880ab02a606445f082a1032e0e2c118c141043f1b0c1f14197815624e400688a701060ee41e5819713ca155c46f8205840a26020b3c0ab06a214ec0c883bd02ce0a3c5f081f705360b12106c22d0fc5065e49c83510156054c04183b90306192421c89e503220124319898117c2015c24c8383032d079e11188a68157020c4bc854712720d444c78223114e0b046068e91034a02ac1ef83e1038e06e403482990716057c12e82c48157088c453897906a2020c0f380ab0d760c9c61c871301a62a2c4c040ab83ce020c4bc8223114e3034160835112a2220448783e306161b0c46f8177015613f41ae40ab862e2fc41a984fd1c2600e4055871f17e50716024817500ae05240a28559038a1ac20f3c2230582229c4bc808312a222041dc864902f6151c27e820d00d6079a106c1a90aee287a0f3c5470a7a3634657848f10860fe465240ab89fa02aa0e2c29d0bf502ae01c826b154a02ac4914187830e066e06387d683070d44324818307120112018c1410061061e139816f028a1f5a04cc2a3061a0d6c04c4183808a05240a2814f0fad020e041898e82f30ee440d806b064632920b5c32d069d05a60a4804502e2192415e838a80ab02e402a8cc482b7073c40d83c700fa015c0ba83d7066e2e620acc74b0f6a035471b4153877a012c0ba413d838e01a2098cb8b00ad049e313898e823b1744322806081b70c9c12080db1c1103ae3cd83e2814305ec16e8e430f11026e15185030392399c0ba409981e6392c0ba408f847e33da043c83d106e1dd43fb8b0280bf04a407580ef00d23274121860e808b01240b8403f809205d2018c17105720e2a014c30d06b60a8c2634017927a001e0148933000e005c08e803103ce134449c803f010d00f63198044806300a44998017043e132424c8c9d093633cc26680070c6600f4047846b17ee017c10f811d000e00c4092800d1a8d023e0148933002e087c2648499126a126c266853b023a001c495886502d611fc27a844508ba09d449c86271aae1b6c44b8837107220ec23287f70f6e1fac46782d707ca166c1058c470add017e49c80458c5e16c413a403d805224cc00b821f099213341518499126a14ec08e83750db5005e04783f7005224cc00b89390c4e00f429d845717ee06441d4805e807b005c72583f7081a116401e8045043e00a44998397075221bc3c98305053a0d3c16681e719f5011649c8627008a1b4a01ec007043e00a44998d0d013623b40538805007a0cb448a886f0ddd023e00b8816810f233c098812480bf1b6c022c007043e20dc3fb85f9006100fe003821f10f500f643d8d36806321ec46740178592001e0bd821f005224cc4958865002e)) (q (ReplayFast.packedGroup 6 0x27d42fb82dd192637a46db84f104021d82042c1cf11c60d4436f830b0006062c1e4864903a2033c02481311be101ee0088017039e01cc22a86a9034a0e745428db7010501ce039800d002201cc041807b010a04841fe8d1c810b0044039801700f605cc4898317075a073c471830b0dbe19245bf804903160c440e884bb023101ee0d2807b150a13ba03dc88912b2004425c83bb01a21a62039c26f00e501de04186d1107a20dc3ba87f71d320d02039c073097222ac217808280630d4401886c280e725644558077010602e403d862916121dac3b98771133a26b455b89a50f6e20dc12485f903f21b44258807280f7016403b818f062e22ac05c8377068e22244ac8083024e0ff427f811f096602142a0854f041a350c03d87bd0fe62d8203dc08304021abc04a85b919420e843fb881500f502563da813b030202520c7c8ab02c706dc0d2411982ea05bc025814502922f6c09b880c816701240b34077802e07c445580b30aa2020c0c786d080e706c40df807300ee046203dc08304021bdc3da86631926310433d807b0ea902663da86f719263104180875480b3005c0088163039e01641a8809880b3058c0e7805900220ea40bd800d1112256454280830f1e1b4c0328125106220dc34685bb08aa1e144fa826d0d5202ec05681a5125a1bec62e8e4300d61bc20cbc3a91371053e34e849b029d061e4d683b315ea26120b1c1f302f60164316808303960e740d28197068e058c61580238cca1fcc3fb8df913ea20540118bbc82c700441a883c70cfe0724151805904ae07c431e816302a6061c0b7416380220d441e3867f034e0a743df866f11520e2c3398c9d09ba058c11583070595065e02c81cb073a06940f98011040a029c44a80c704220dcc0cb4211822e202a102c1c906a20a8c0ba816f00920504324821e832f020c02c8567062e2fc4151820b02f618b42538b090ed61dcc3b8899d135a27d462f8ab70e12269441b8c470bba07e436883f71b1e155428f86e70dc60f0c1a5865f0a860ed411284ed1646065c26241f38752072e041805904ae04940f884e8826f1b2c0a74123904a04fc30e40ed86021292062c0491035016602c8123119d003e06280ed001d0176549816b00b9048e02c81f111c5026e18583ad0316069c02e40978752025a02ec4cd02de05141f740598136003449e809b001a049c041805902f6256444484b9062e0ea43698831106e1e144fa87f700ba06941dd85f718ba27546498135026e0b8c4af825d0bae02ec3d9405d8022073c0068025075a1b7c1dc83c90c92302c02e87e103e5026e00b8123013607c426f409b80220c2c04d839707520e7415181c9034a07c40e2c18b034e05bc0a2880c834f031c406418b82d61a1c36686cb00962f6a04dc1230022020c3698831107a26bc3ba818b03e20eb425c88ab1346010405382a3039205d40a9809b02de01244c28149028219240348ae7054e2f6a0c5c9ad04fa27d43c2817b0022069448b817d03e212e2091c1f1000503ae4768d3e813b031c405405980220d4402c8098807f00fc324408796b600560c584e08027020c04e801511a2215446c888f0b4a13f460680b902f620c441e8839169a32bc29e89f50e1e1edc10982010ba6100c247849100260b843da8b9119260b546204015813a005c0088083061627ec00a88a1181a03ac484862702460aec4bd81a515b607dc0438698824711fc041862702f600443328d6f19c6204456d89af06360852075c9fb0022027400b8015114230344a2887501060c2c313847f0202185c301853f0a9603ac05a80a90f66044c331870107fe175c3f9822d092d044e33d8ce310260cec60f40eb90ea020c4a286030a9614fc280862701d6133c08986690cc61c9c3948797082a00d43aa87050352036450a40358a0200d40d78bed0901044e280847f0106189c18b817b19e219ec2c88811103a27d43ba870f0dca114c583811302320f0410083be8203140423f80830c4e0c5c0bd80110b6e19946b7808919e2338c408881d10261b447018577135e273438787f50b2226546de833b04a503ae1a38011020225d412f89e5045a0d441dc872b01d500560bd80830032169427e8c0d017220c441e883710722d34657853d13ea1c3c3fb87b70ba60f9c201848f092230c400982e1197a1f0400a86e4823f02e442189a10fea2d82079c06905320e2a04ec09d0022005c04189fb01e618cc102822310ea189c23f811f0fc2048c41083a9146a15346718b43107619a40d387eb0b46167c27687cb16e9047e30b8633034a2b6c557857312ea143408f412383860d4436f830b0fc2192441080c30389047e0d28adb155e338c2b6865f072a263441040f38106005c008830b0b6e186c1118875047a022451a86d306a2070c56d86df0c9201240e286870245004600b801103e2020c0798629074e3912079c011002e07c4008808304220e9c3c78633001a03cc313847f05be162c6718c0d0b6a197c449888f10be047a079c08304220e9c36988370fee36940e5884d0c4e08c2008c88912b2020c0798011034a0bf41768257024e005c1d381250b1633b422a84e90b6a197c63a8ad5073103ce15888e30972000c0418295024e22244ac801704d208441d38317061a2a3c3698deb106220dc053878513ea1fdc00785dd07ee0fec20080f3099a) (ReplayFast.packedGroup 6 0x198c62386e30fee163c06b404f803a020c01a803706e6016419481a5078e0c9c092817b0a9614fc1a386ff0f1a014c3738e39078a05dc059804e80a701642a5853f0e021e6400e8083006a00dc1b98329034a0f1c193820b00a200441a885730b1e10540298e57044a027417b83e30167071c07b409d97a2101a029c0591112391c43e40518c5a00d60bd803500b21b4441d87eb10721edc41b87a1106227d401b80ab0a0203f423f80590022168c16b8683035e39ac3d640358106007402c817b006e00d430d86650b2e1994041861b0b6e01640bd8050806b020c00e805902f600dc0558501006a16e4331805180a211fc678405180b2000c60680830d76163c2c8867b19c6044c40e839d01a100d602c8037003a000c28080ab0a9614fc08186f5006a1da4028403580b214fc2a586f50ed2000c055853b0022303435d80351096210c42488470e1e26cc3dc87b70da61a6404e819b034a0cec059405180b20044028805310aa0c0c04c847f02220e7457d403580b214fc2a586f50ed21c04055853b010600d405480b507fe1ecc04e8ded0bad00d602c854b0a7e1bfc3c68c0d02f600d43738e3910460d1c1e281a9121a037a01ac7010f32000c02c80ab181a05ec35d85730aee163c2c8841501b600d43a540db85ae317440e80d1834a1c3c059cc45187102760018059002602ac0088c0d010605ec35d8957073a069415d8c3901a611fc04e87fd0fee1c3c40a857f05e60b5c181409d8106016408685dd0d160fdc6e38d9d11b502661a883c701b61b7a040c3510166192200ec083002200dc04c801d02f60d4402c80811226232c60680d1013a23f41ce86990f1e04060ea8da9107a084c169877503c90276008830b06a20ddc08b809d020206e40e383df00d20a641c58145101504060088351020e0f8c29d83b914c61b42068c08300b218cc43d861709da14140f4847f0c4e242c4b68573013a33c432f85d10b6a1a840904081806e00740bd8081010616dc1b7861b01a209f467f85fe81a30dbc02c80050201020601b8011013200741b7817b00e602040888699106220f44d6878513ea1dd413e817c810300dc1b7805900220d4404081a30372071c361864900d20a641c5815d02be05840a282c50c2a0624276812710aa236c2b989e501ba0f0c06841278fc220b2068c059010602ac301847f1a9e1d5c3f7870f0afd020601b801101a2031c04081270266236c3f087f0826700441a885051b8e392c11583ef02e20a740a086c30595049e1b7801106a201644f283b900620f8a040c083006e0dbc040805881a3020c01b836f00b200441a88107010314ec3688831135a09f4301401d803a020c30f86ab0b6e016401b83730416020442e82410652199439189f7177902062b38082803b00dc04c801d00e5007e1a881b9038e1b0c32480690532093c165401d806e0dcc008835101060ca40d2801d10ba045c04e801f0a76041c0dc81c700d2192414c838b028a190a00fc0830c06016200ec059010618a4120819504160dcc18b8bf1010214fc2a580d11612029c0718127003e00740108332824f020c5b982e900b20dcc18b8bf102f619443bc87510ebe0c841a681fc81a31dac06889ad04f9041e008816f02ea0514725882d029e132a040c0830c52082c1b980811b1a1d4411d4099800a016404188751212004c3578371041618a418b824117e20654040853f0a96034432882e916122dcc3bc8751108602643af8321044e041c24440d180b2020c3b5877113ea26943ca8c470e5102061b8831717e2020c314820b0d5e01dc3688d8d015202d441b87790ea21fdc3af832103f20d2a01bc081006e034402c80051142020c4558d7d1ade228c408850511b9020601b808101a2224c02c8083109a16dc00888ab0ace186c04486d10d3214ec44a86151a290206002890900b2020c2b38012806f00dc09380d118ea22ac040888f0263091430b829703d204ca040c0830022082c04080a715222252040c8ab002231d41a8808301c6228c04081b9038e0f7c30e81828103016423f8573010213d4419853b02ea392c2ed4127806e0d1c0088351000a228411e81c301e2001448f8059010621d40bd820b15b618ac23f86d300ca338c57d8831106e16e433482f7060227d43fb83e3187e17741dc871707f636543944037802200dc0bd835100b2020c00980d11156223c319861710f621840f484ed114625b423f86270ae633c432f85d10b6a1a8409080c7101d0486041805908fe20cc29d84cb07ee392c0c981750b121fea08fc191099500fe1a8803f07c500de01b809591120034426403780f60db4041820b00b213bc01b80950022001404188a11156228c44a80e38a0a126430a84c90a760fdc68e403780b201ec27a803681a3016404ac00d13f501ee489800d112500de02c808306da0c5c2b9817b0c522fc423f883319e214fc2a586630e5200dc157874b0eaa212c42480e30f021ee44c94037810618a402c8301032a00dc40e8759165100ce3a4871700660c0464240058106001402c407393f6016602c801700e607c44be4073802e07c403d8073012a000c26f409580f622ac03982571c5101ee03d83a90aa202f4173808280f7004403d84b9062e238c0bd8017039e01cc04183510dbe0ee404281a5073a275434c8aaf106220dc29381850f0a))) (q (q (ReplayFast.packedGroup 6 0xd1c25c862d06e622240bd8c75022e017c0ae8033034a0e7434c8831107a20e44fa87750f6e317461f8ed100e70c740ca892280bf0d1c25c862d06e624f463a81171476140401c847f00be07dc09983f30d4e31c40d38073099603bc1fb81a508562ba476840738a7614bc1de828f17b61b2c0d2405f88fe0d1c25c862d022e01641fb842b0f3e26cc010804f8d320692010c11700b201cc02e8a3b18ea00cc0108bda805731d408b805907de05fc125804e80272564009402380fa0b12009c0170026244c4fd830d039e00ac22a88e300460ea4369883113ea020c02f865f0aca0694055807b025639741f9889b03de098c0a880690c762f6a055c125022e0484044864500e6196a02fc12501ca203472e826300bd020e036813e8057073c186831702f6045c01583a703420a0c36988e303ee20c441e8125004604844d6877501120f4c03980a70cb61bcc3228123096900ae1868317003a0ea401581f70266118c29d8e5a80570ea404180a7151e00aa041c30d1112045c0f7815d0106016405581870a7612a40d283ad026e0084197880c830f045c72d8d0d15260a7c0fa86090b9904fe08b81250616020c13c81ef047e397208fc14b058d020e04480d7015501be3c081e680c7080c691401380c6137c00981f712260c5c141401380c6244c455806f0082267441b801280df137c0318913062e22ac44483a702f6045c25381a105061b4c47181ff041e20c441e883b024a04843ba87eb01120c74039865b0c7e191400880e5139a0fbc037811f034a051419783af0c8d01be26c847f045a148438e4065875e05240b84063922622ac037809702660fcc0d3806300ca020a031c13307e6069c1a8880d00da045c4fd82a303921014265816f02ea3274031813e8107132c0c8815c80df244c45580971156244c26f808300de27ec0ae819106a20c5c0e48169030e0692037c317115601bc0d289fb030f08d408fc3bb030d020e0d38189031e0574041849b023d063e0d38351022e016440689fb031d04fe0a3813f00920afc4a180ab00d2389c1f1418f854607240b78175028e04fc02480ab0d8601a414d82c683130d4408b80d7011202ac1f78191028e031c0b789fb0391060e63a81170c0a1744126827e800b0da4002403d807a00120a8c15100090606148800480df01bc002410b82160012008c01107450426084800482ff091c002406d80da00120bec725000905de2d7800482c31c6c002415d8d7e00120acc5ed0009053e0f6800482770bc4002413384320012098c275000904ae603800482530cd4002412792520012092c6310009048e4eb800482430a24002411789d60012089c6590009043e7478004821b216c00241078cea0012080c93b000903f6317800481ef134400240ef98de0012071ce770009037e5be800481b73a5400240d78fa20012068c711000902ce2ef8004815b2f2400240ab94b60012052c7770009027e39c8004813b00442be40958ca60012044c5ef0009020e2f0800480f7085c00240778caa0012039c409000901962f3800480c71794002405d8bd6001202cc5f10009014e2e3800480a318d4002404f8ce219cc3084047880a0d440e4816f02ea027c024881b0f7e20b419581228067126c0ce4029800a31d40524023800a00a4011869707e6327411f817e8047001431b850706b6070c0318129128e24c4077824308e1008600284eb00de073473b83f30b921a9a00ec1cf061a0d6c1a882a302de274402e819908a20002009c3ab0da500462e7800580660014041802100b20144009400580220014010817b01060164009820b0c5221d40238017003a15341d48a35004604ac0328b19106222840cf868b0b7216ec07880bb015a069412e87b3117224143904021809e020c023802100a3082c00e808307521e3a011c0230105013e02380510156003404180210416007402c804f0a9a0ea46c6819f0fca029c66a80e3114501460088017008e020c00e804f115603c40d2831907362224010820b02f6016451a8831107a20e43c289f50eea1edc16e8c3f068602ec056862900ca16ec0ca8862809f011c04180210047082c00e805906e631c2010c01102f6007402c80830046199430d854d075228d46d481d5106220e441d802105a6164c4fa87b70fd603f41b34023802e000c0068023111e00741558058808f0014023801d12120164009836d00a1011e00e80590106011c027807b181a0ea40928083003a01641d48a35020231c2027c047009e00741b6805900a3020c10584b6809f020c30d80590b6e0074008804f012a022451a404f812e0072023c01d00b2020c023807b181a013c1058c70809f244c03d801d00b2232c30b886104be242a023c083003a01642a68a35107a20ec3ba87eb032e01040398059001a223c30b8cd510c2228a01bc0250a0e03d40238927051900d63a58159044e0a1200ec017003a00ce4ac8083001a22641f683e707d20164055873c80471aec098401d810600d4019861f0d5600741a3803706e630ac19480228067013c01a8059010600741a3803702f60dcc105828f0c5204ac03b86d11b1a1fac05480b5106e1d4440988430fee08ec5de81f90cd21bdc11c803304ce043c07e404f80a2016401a803701060dcc105804f1096210c3ac823b0ca1013e0418035041605ec0288059009e) (ReplayFast.packedGroup 6 0xdb42548008808b0044003801302ee383c05c866d001306941a8801101fa002402d8077009610cc098801f028a115c0b84027802600440bb81270822242445088d906de2f743ce87a707ba1dd4174801300222f743d38759007218b44a280fd021a016c0fb882104ce21f404688728013004407e811700120cbc19683ef07e20112004c0110c66045c013833905a20022013c01101fa045c01386cb0d9a04ec1fa83ef008b060435b4027802218cc0b5889e802324f402283a70022000c101801312fa015c01380bd0aa2373471a8272804f01141d380110006080c0bd801312fa222401383b9078e206c0d2806b063218b417e86d3199e30f45488765106211e433480bf0f0a27d4721870a804f01140138057874e0044001820304ae004c4be88ab09d22a8c3b8870900c501563168164808b24f44fd817b00260044001897d12b2222402280f1034a0c641ce8055017a154401383b9103601ac10e8831107a1e144fa877505ba390c1bd8b370de204d47194055802231d408b8351004e206c1e6804900aa074451d824b026619c4559894c80ab073c0ad88d502e9009e0088c75004d01160088003115600e4009897d09fe095c27482e513f60d1c02283b9078e206c0d2806b06320e7463f8b270ed61dcc3c28ab70e1a0de41bd826b022a12bc04980550aa20e0469580b701d20a2c1f540558e6e06ca022c011000622ac009897d09fe095c2748a43002625f445580110006095c27489fb02c6010e0e48351004219fc5ed83d9009605c408c81450199008619383c7075e078a008c91312b2222418b801111c60db402180211226238c1b68317127a004c4be89fb03422dfc1d6815d0392011402683d917b60a843658137029601ec163404d875a046401881d1053a04cc163404593f624f448988e306da004c4be831716fe072401081a102ba2fc4357811711560b9427f80450a760f6419b846d00aa2f6c0e6865f044203446c686070e5a138c06983b4808b0eb401883e30c9201241c280448043244c471836d062e25644448021008706941ce83bb0342074a010c91311c60db418b893d002625f44fd86cd03422dfc1d681c907ae01940a4804911161d72008c913002625f44ac888900fa00440d2839d0042273c3e2809480430eec1ce8257062e1abc0398b6f155e2754418883d0a4e06144d6878513ea1dd42fb8287192602bc1a1820f0df2024c1d08dab013a1d340ee401192260c5c009897d0d5e24f444489fb0106073c01083a70da620f441b87750ece1dbc04a83af00be01c429d83d917b618fc04780cf130a1234278881f04b62fe405f801103ae07fc0ef82b30086013402b408f81860744095808e812b04944898317002625f408b80bd068602460fb80ac80bf27ec49e81cf024a0ebc038805f01860744095823f04c2039202fc1cf075e01c4067805e80430eb40ae80208107244c009897d1156020c1d386d30f8a157a041c15d029d01f60928013022e10d422080730cb6034203dc1db02c1016e009811700b500c61878649006101ce0928013022e01b405640718792032202fc3af02de05045c589311be206ea02dc1330159016631b84cf08fe18b427d836d1c42151c36a88191412039c41e879f0fca204c112818d1432045c302860d0822197c7268d3305f604e2026c145087d0086009806d061600840ac4047829205a401bc1c70372192407940219d020b3a009c021001a004a019c53b051d009e51d85b2802724f400980210206129c44489590006009c1d382030066003c070880d07720f1c0eb81a506320bf44ea8a910eca02440aa80c08067000c3168e44804f0084009803718ea045c4fd800f147624b4406805b049604cc338894c804300840238021000e016401380fd0c6607c408b8033074e1b4c418886103d227d44518c2d0ba100ce010810701fa18cc02c8117009a00ca02cc63301fa045c0f486c90ba201840c184410c8a00f406d88ed01bd009e0108027008f18cc07e811703d204743644027804e008431980fd022e041c0198107026207dc07e8633000e07c408b811303d21b2460683f30ba20184220864b01be0c541414027804203f43198007022e011c03b8095009a009c02c80e30d9a03dc1fa8942804f3a0c0d28007009a383c0f8817b0d320e740138831107a20e442e890111961e144fa87750f6e18b416e8e4300e63b0a02cc04d0c6603f408b83ad070e1adc1f882d107e9009e31980fd022e1a640138830809b03f403681e90211011e07e8633022e041c0a7803383d2250a015c62d00e100864ac8013115600841d3834709720dcc198402180260d1c25c862d11560dcc4448c75022e00840ae849b006605340d2839d0d3220c441e88390f0a27d43ba87b71da203b410481fb0141008649e80131156017c1a384b906e631d42538117147600e401584f9130a359c096802103ee04cc406804d12bd008649e834709720dcc0108826805722ac0098347097200e408b8a3b127a017c1b98c75005607dc09983f3101a01340d28ed1051e267429d883703d6069c023404d8d4e0d1c25c862d00660f1c1d680e30dd611ac2658ddf034e0dac2608225190d00ae4558013068e12e401c8a3b127a017c31683730042069401580b1136a267441b81ea8057045c02c83f70546011c05380c7136a00ac026877280bf)) (q (ReplayFast.packedGroup 6 0x1a00dc099003324846714015878e27ba008c6bb1a0e12642828861002a021c29a80eb0165000e001800b8a6200ca001c00700020f44001800b1afa11fc4518501006d002e003800107a2000c6bb83171afa1884451894910f2140460680111242002c004802d08722fc416183c301aa004c002872b0e9e2ffc49182da800b001c1178665062e26bc00285bd05d5004e00382650bf900160038c5502f60014723820916d90026003835100a20c2c036800902fa0f8c140861300461922005c007000235f4008892110f218843328d7702f6029c05a80a90676002c01682db0e9e1d444d789f513660bac29985fd0dd9002e003835100a20c2c0368009008a00fc0be83e301ae0644177800b04a900461388006801f03540bd80b5020a0014395874f0fc6146c01a4005800e19944d789f5045214cc3da40038d72126428280871a9a131a000c9fb000a00040018013000e009413d8665000618940bd83d102e606941ce801913d2004400789850826006c05381eb19da1c1c548401b83de0574018880c8033001c012827b000618944be8019130a104c27882071031006600383d109b61b0407a8c271aba0944056400193f600140e789130032006c00383a50c421994081817b111201fc0178831106e33b42418479135e27d43b782f918161b8c1e181b507221f74000897d1c4202f471a8c670692010a000c007111201fc41889f518161d541e1817b0cca1b8c41e873f106e0e9418b8959061a000429d846b0a122f6c31f8c5b0a4a149c3a381570b7e02ec399401b800e0064489810312b222241d4801b045e130440082a50826039c369401b87520c5c0bd88e3003a25f42a880bd1c6a1b544c2883109b627d400d80270349007600388e30cca0c3400d81a51c0a159200dc00700da0c2c0e783ad0dbe0ee43248c0b0076046c425806f04ed00660038913039e1994310801900fe0e9c0f08831034a33b44fa83af05ee314200cc007039e0d4401488e30dbe02140514011800e073c18682a30c42000400e400591560044001837313f6004c002897d05ca03fc00d8826800b001c33288ab000600e4312817b12b222241e88005098220043cf88430dc615b43268985082613e4023807480271a440034005800e0724001825704f622ac01c83730c4a0d4400989850032031c0d380050266022409d83f700421eec0654019808a0a8c0ba811902de01240d28a3b00322f6c06b869903ee06b200cc147028610f40bf806880270d442818499007a03ec3614011800e244c4558959111227ec00888e31b862614009809700560062009c8ab025a0b92008c913115627ec00880970391004600389fb0c421994489831709be22ac008898508261f3c06e84f904663514395876b1062010403f830b06a2004c4be82e500ce0e32009c2a3038a013a008c00713f6137c48988ab012e01341728013034a0ebc025830b00da004404081c107ae0572025c07f074e20f43ba821a8023001c1d789fb07a200441ec83d708da0cdc5ed86eb18ee138c36582a11a15004e009802680230d44036830b03160464008815d059e203402586ea809b025c09685030932013409781a4809b001c31082a30002026a023cc091bde16146e84045813e054c0638432808710743004001800e19941d3802f0da611dc418800113ea313201ec00707a2140c24c82a302a20d640528ebf0a22160c207869302d900de1d887e5083100ce4098d6f000d00c6029813300b900be1d38ce2801301b409e800902be1f62008c0110d9a1672014c00706a207244898455005210e40d283b9005e0f641eb8bdb02ba1bac36584610542058408f402f86a20134023815c805700bc0034029996a001a013cdc9000d006e1e38042803322ac4898007045e0c5c311837306a2072421c87cd077206941f182f70d8600c45b6814107b20f5c0fb838b17b60ae40944013907e26d2008c149075e03340b74009875e00da003c011000e004431980fd0026045c364802b002203f431980190d9213b408580290012004c68c80270a92004451a801b106e07dc3b780f707ee38f2013c0090026346445088d90a9a30340de4019802207c40138033007a009c00c403d80120e94008801301162282019c027002600440048177024e10440f88033002203f40098177020207c401383a9007a224c4478899109a016201ece0f0fa500ce0048013114223642a681ab0fd10026008863301fa004c08b86c9001200ae72785d100c210dc32280d080130044003800903e200a4019802b0a8e011402a888e8057004c45088d9181a080c01540338022001c0048033002203f40f880130c661b2428c835100ae044418c84ed02f6151c01e81f702660e7458e875b10ce20c441d884d101e1e144fa87eb18ba0a4c721807902f1015e00880fd0c661b2408b83c70cfe30e426e8060806700440038351001203f40f880130c661b2428c88a1181a00f40fb813310420cac07c8293105630e440d8111009200cc0b3403d802203f40098117015900260088007004e00240f84027802218cc07e8013022e1b247278061086e102c01e40098012009c00cc01101fa0e9c20d8045112622644268019114601644474045981a1b82013c013002203f408b890911420c5c1b78091050500260088013000e05dc013804511262264426888f0a8e) (q (ReplayFast.packedGroup 3 0xd440048015001e02e42a38cb910b204440d18327078e002a007c007006e19944ba800f15b6338a007c351064e0f1c010867f0e260044417400986a2014404c830b00da0a5c08780d7027a0ab436f80c5058900160038c0d0a020004310847f0cca00dc00480151c26001c009800f0a0218844a2887512120b0c18b8bf101aa0014395874f0ed62ffc16d82e903b1003e00385010c4211fc33280b9128a21d448482c3062e2fc406c800f0b7a08dc1754015800e384c46c40098012336c088401180ee007a005c7130029000e005800707a2000400180110d7619946be847f0c42228c280803706a2006c00c8015802a) (ReplayFast.packedGroup 1 0x5c001800d0001000e00081f1000e11fc3108003000e19940174003800e000c0028e131141001600380010006001435d8c0d0a02188423f8d7d006e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h26 h32 h36 h54 h56 h58 h60 h62 h63 h66 h92 h100 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3786,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u26 Z873 26),(R u36 Z1728 36),Z2619⟩,⟨⟨(R u71 Z365 71),Z3927,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1022 u92 92),(R u36 Z2029 36),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z545,Z4036,Z545,Z545⟩,(R u56 Z1201 56),(R u36 Z2241 36),Z3325⟩,⟨⟨(R u7 Z716 7),Z4141,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1484,Z2415,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z915 u66 66) u90 90),(R u36 Z1839 36),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨(R u65 Z427 65),Z3951,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1058,(R u121 Z2106 121),(R u121 Z2942 121)⟩,⟨⟨Z579,Z4057,Z579,Z579⟩,(R u57 Z1250 57),(R u37 Z2281 37),Z3401⟩,⟨Z754,(R u62 Z1509 62),(R Z2460 u64 64),Z3654⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3881,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z948,(R u101 Z1901 101),(R u37 Z2716 37)⟩,⟨⟨Z462,Z3973,Z462,Z462⟩,Z1115,Z2148,(R u121 Z3041 121)⟩,⟨⟨Z628,Z4083,Z628,Z628⟩,(R (R u26 Z1312 26) u58 58),(R u62 Z2335 62),Z3467⟩,⟨Z795,(R u63 Z1571 63),Z2511,Z3710⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3907,(R u71 Z328 71),(R u71 Z328 71)⟩,Z987,(R u101 Z1941 101),(R u56 Z2807 56)⟩,⟨⟨Z509,Z3994,Z509,Z509⟩,(R u7 Z1148 7),Z2217,(R u63 Z3231 63)⟩,⟨⟨Z682,Z4116,Z682,Z682⟩,(R Z1388 u92 92),Z2370,Z3525⟩,⟨Z833,(R u128 Z1652 128),Z2579,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3792,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u26 Z878 26),Z1755,Z2627⟩,⟨⟨(R u71 Z370 71),(R Z3933 u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,(R (R Z2060 u100 100) u120 120),(R u57 Z2922 57)⟩,⟨⟨Z557,Z4041,Z557,Z557⟩,Z1213,Z2255,Z3335⟩,⟨⟨(R u7 Z723 7),Z4148,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1489,(R Z2434 u127 127),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z921,(R u36 Z1843 36),(R u56 Z2660 56)⟩,⟨⟨(R u26 Z443 26),Z3955,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1067,Z2118,Z2999⟩,⟨⟨(R Z595 u92 92),(R Z4062 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1276 121),(R Z2299 u61 61),Z3427⟩,⟨Z765,(R u62 (R u26 Z1519 26) 62),(R u128 Z2471 128),Z3661⟩⟩,⟨⟨⟨Z287,Z3885,Z287,Z287⟩,Z956,(R u37 Z1910 37),(R u101 Z2738 101)⟩,⟨⟨Z479,Z3980,Z479,Z479⟩,Z1125,(R Z2167 u122 122),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨Z635,Z4087,Z635,Z635⟩,Z1346,Z2342,Z3500⟩,⟨Z800,Z1581,(R u121 Z2525 121),Z3716⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3912,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z995,(R u37 (R u7 Z1971 7) 37),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z519,(R Z4002 u32 32),Z519,Z519⟩,(R u71 Z1167 71),Z2221,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z697,Z4120,Z697,Z697⟩,(R Z1392 u92 92),(R Z2379 u126 126),Z3545⟩,⟨(R u65 Z847 65),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u26 Z882 26),Z1765,Z2643⟩,⟨⟨(R u1 Z392 1),Z3941,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1046 u5 5),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z563,Z4045,Z563,Z563⟩,Z1225,Z2262,Z3372⟩,⟨⟨(R u71 Z736 71),(R Z4159 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1497,Z2439,Z3613⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3873,(R u36 Z156 36),(R u36 Z156 36)⟩,Z932,(R u101 Z1889 101),Z2677⟩,⟨⟨(R u26 Z452 26),Z3963,(R u26 Z452 26),(R u26 Z452 26)⟩,(R Z1098 u54 54),Z2128,(R u57 Z3013 57)⟩,⟨⟨Z599,(R Z4069 u32 32),Z599,Z599⟩,(R u26 Z1291 26),(R u101 Z2311 101),Z3436⟩,⟨(R Z779 u32 32),Z1534,(R u128 Z2480 128),Z3668⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3897,(R u7 Z303 7),(R u7 Z303 7)⟩,Z966,(R u101 Z1932 101),Z2748⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z3985,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,Z1129,Z2181,(R (R u62 (R (R (R Z3179 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R Z651 u69 69),Z4091,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1363,(R u62 Z2348 62),Z3509⟩,⟨Z804,Z1590,Z2551,Z3722⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3919,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z525,Z4008,Z525,Z525⟩,(R u71 Z1174 71),(R u36 Z2225 36),(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z702,(R Z4126 u60 60),Z702,Z702⟩,Z1402,(R u63 Z2385 63),Z3568⟩,⟨(R u65 Z854 65),(R u101 (R u65 Z1698 65) 101),(R Z2592 u122 122),Z3774⟩⟩⟩,⟨⟨⟨⟨Z61,Z3830,Z61,Z61⟩,Z897,(R Z1814 u100 100),Z2647⟩,⟨⟨(R u65 Z418 65),Z3946,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1051,(R u121 Z2093 121),(R u121 Z2938 121)⟩,⟨⟨Z572,Z4052,Z572,Z572⟩,(R u57 (R u26 Z1242 26) 57),(R Z2271 u100 100),Z3385⟩,⟨(R u71 Z746 71),(R u26 Z1505 26),Z2450,Z3645⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3877,(R u36 Z161 36),(R u36 Z161 36)⟩,Z943,(R u101 Z1895 101),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u26 Z456 26),Z3967,(R u26 Z456 26),(R u26 Z456 26)⟩,Z1105,(R Z2141 u58 58),(R u121 Z3028 121)⟩,⟨⟨(R Z621 u5 5),(R Z4073 u32 32),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u26 Z1302 26),Z2325,Z3445⟩,⟨Z787,Z1553,(R u57 Z2493 57),Z3703⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3901,(R u71 Z320 71),(R u71 Z320 71)⟩,Z971,(R u101 Z1937 101),(R (R Z2801 u120 120) u126 126)⟩,⟨⟨Z499,Z3990,Z499,Z499⟩,(R u7 Z1141 7),Z2194,(R u62 (R (R (R Z3183 u54 54) u58 58) u61 61) 62)⟩,⟨⟨Z677,(R Z4097 u60 60),Z677,Z677⟩,Z1379,Z2359,Z3515⟩,⟨(R u1 Z814 1),(R Z1605 u127 127),(R Z2565 u58 58),Z3746⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3923,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1018 u92 92),(R u56 (R u36 Z2023 36) 56),(R u56 Z2869 56)⟩,⟨⟨Z535,Z4012,Z535,Z535⟩,(R u56 Z1186 56),(R u36 Z2232 36),Z3321⟩,⟨⟨(R u7 Z707 7),Z4134,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1469 u61 61),(R u63 Z2394 63),Z3574⟩,⟨Z865,(R u36 Z1723 36),Z2613,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u26 Z875 26),Z1729,Z2623⟩,⟨⟨(R u71 Z366 71),Z3928,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1023,(R u56 (R u36 Z2030 36) 56),(R (R u56 (R Z2885 u54 54) 56) u64 64)⟩,⟨⟨Z546,Z4037,Z546,Z546⟩,(R Z1203 u32 32),Z2250,Z3327⟩,⟨⟨(R u7 Z719 7),Z4142,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1485,(R Z2429 u127 127),Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z916 u66 66) u90 90),(R u36 Z1840 36),(R u56 Z2654 56)⟩,⟨⟨(R u65 Z428 65),Z3952,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1060,(R u121 Z2109 121),(R u121 Z2943 121)⟩,⟨⟨Z581,Z4058,Z581,Z581⟩,(R u57 Z1251 57),(R u37 Z2285 37),Z3408⟩,⟨Z758,(R u62 Z1510 62),(R Z2461 u64 64),Z3656⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R (R Z2722 u54 54) u61 61)⟩,⟨⟨Z467,Z3974,Z467,Z467⟩,Z1121,Z2152,(R u128 Z3083 128)⟩,⟨⟨Z629,Z4084,Z629,Z629⟩,(R (R u26 Z1313 26) u58 58),(R u62 Z2339 62),Z3469⟩,⟨Z796,(R u63 Z1572 63),(R u121 Z2516 121),Z3712⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3908,(R u71 Z330 71),(R u71 Z330 71)⟩,Z992,Z1957,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z512,(R Z3996 u60 60),Z512,Z512⟩,(R u7 Z1149 7),Z2218,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z683,Z4117,Z683,Z683⟩,(R Z1389 u92 92),Z2373,Z3530⟩,⟨(R u65 Z840 65),(R Z1653 u92 92),Z2580,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3801,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u26 Z879 26),(R (R Z1760 u66 66) u100 100),Z2630⟩,⟨⟨Z386,(R Z3934 u60 60),Z386,Z386⟩,Z1034,Z2064,(R u57 Z2926 57)⟩,⟨⟨Z558,Z4042,Z558,Z558⟩,Z1219,Z2256,Z3336⟩,⟨⟨(R u7 Z725 7),(R Z4150 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1494,Z2435,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z922,(R u36 Z1844 36),(R u36 Z2663 36)⟩,⟨⟨Z444,(R Z3957 u60 60),Z444,Z444⟩,(R Z1072 u69 69),Z2122,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z596 u92 92),(R Z4065 u32 32),(R Z596 u92 92),(R Z596 u92 92)⟩,(R u121 Z1277 121),(R u101 Z2304 101),Z3432⟩,⟨Z771,(R u62 Z1520 62),(R u128 Z2473 128),Z3663⟩⟩,⟨⟨⟨Z293,Z3886,Z293,Z293⟩,Z958,(R u37 Z1912 37),(R u101 Z2740 101)⟩,⟨⟨(R (R Z487 u66 66) u90 90),Z3982,(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,Z1126,(R Z2168 u122 122),(R u121 Z3149 121)⟩,⟨⟨Z637,Z4088,Z637,Z637⟩,Z1347,(R u62 Z2343 62),Z3505⟩,⟨Z801,Z1582,(R u121 Z2529 121),Z3718⟩⟩,⟨⟨⟨Z334,Z3913,Z334,Z334⟩,Z996,(R u37 (R u7 Z1973 7) 37),(R u63 Z2817 63)⟩,⟨⟨Z520,Z4003,Z520,Z520⟩,(R u71 Z1169 71),Z2222,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z699,Z4121,Z699,Z699⟩,Z1393,(R Z2381 u126 126),Z3563⟩,⟨(R u65 Z849 65),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z884 26),(R u36 Z1773 36),Z2644⟩,⟨⟨(R u1 Z398 1),Z3943,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1047 u5 5),(R u57 Z2076 57),(R u121 Z2935 121)⟩,⟨⟨Z569,(R Z4047 u60 60),Z569,Z569⟩,(R Z1233 u120 120),Z2265,Z3378⟩,⟨(R u71 Z739 71),Z1498,Z2440,Z3620⟩⟩,⟨⟨⟨Z158,Z3874,Z158,Z158⟩,Z935,(R u101 Z1890 101),Z2682⟩,⟨⟨Z453,Z3964,Z453,Z453⟩,(R Z1101 u54 54),Z2135,(R u57 Z3014 57)⟩,⟨⟨Z602,(R Z4070 u32 32),Z602,Z602⟩,(R u26 Z1294 26),(R u101 Z2313 101),Z3437⟩,⟨(R Z782 u32 32),Z1540,Z2483,Z3670⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3898,(R u7 Z312 7),(R u7 Z312 7)⟩,Z968,(R u101 Z1933 101),Z2786⟩,⟨⟨Z493,Z3986,Z493,Z493⟩,(R u7 Z1135 7),Z2188,(R (R u62 (R (R (R Z3180 u54 54) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z652,Z4092,Z652,Z652⟩,Z1364,(R u62 Z2349 62),Z3510⟩,⟨Z806,Z1591,Z2557,Z3724⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3920,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1006,(R u101 (R u71 Z1999 71) 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z526,Z4009,Z526,Z526⟩,(R u71 Z1175 71),Z2227,Z3317⟩,⟨⟨Z703,(R Z4127 u60 60),Z703,Z703⟩,(R u26 Z1408 26),(R u63 Z2388 63),Z3569⟩,⟨(R u65 Z856 65),(R u101 (R u65 Z1703 65) 101),(R Z2593 u122 122),Z3775⟩⟩⟩,⟨⟨⟨⟨Z88,Z3831,Z88,Z88⟩,Z903,(R u36 Z1819 36),(R u56 Z2648 56)⟩,⟨⟨(R u65 Z421 65),Z3947,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1053,(R u121 Z2096 121),(R u121 Z2939 121)⟩,⟨⟨Z573,Z4054,Z573,Z573⟩,(R u57 (R u26 Z1244 26) 57),(R Z2274 u100 100),Z3386⟩,⟨(R u71 Z748 71),(R u26 Z1506 26),(R Z2456 u64 64),Z3651⟩⟩,⟨⟨⟨Z184,Z3878,Z184,Z184⟩,Z944,(R u101 Z1896 101),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u26 Z457 26),Z3970,(R u26 Z457 26),(R u26 Z457 26)⟩,Z1109,(R Z2142 u58 58),(R u121 Z3029 121)⟩,⟨⟨(R Z623 u5 5),(R Z4074 u32 32),(R Z623 u5 5),(R Z623 u5 5)⟩,(R u26 Z1305 26),Z2329,Z3446⟩,⟨Z790,(R u63 Z1566 63),(R u57 Z2497 57),Z3706⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3902,(R u71 Z321 71),(R u71 Z321 71)⟩,Z973,(R u101 Z1938 101),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z500,Z3991,Z500,Z500⟩,(R u7 Z1143 7),Z2195,(R (R u62 (R (R Z3184 u54 54) u58 58) 62) u64 64)⟩,⟨⟨Z678,(R Z4098 u60 60),Z678,Z678⟩,Z1381,Z2362,Z3519⟩,⟨(R u1 Z817 1),(R u128 Z1636 128),(R (R Z2566 u54 54) u58 58),Z3752⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3924,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1019,(R u56 Z2025 56),(R (R u56 (R Z2880 u54 54) 56) u64 64)⟩,⟨⟨Z538,(R Z4014 u60 60),Z538,Z538⟩,(R u56 Z1189 56),(R u36 Z2234 36),Z3322⟩,⟨⟨(R u7 Z710 7),Z4135,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1470 u61 61),(R u63 Z2401 63),Z3575⟩,⟨(R u26 Z866 26),(R u36 Z1724 36),Z2615,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,Z876,Z1732,Z2625⟩,⟨⟨(R u71 Z367 71),Z3929,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1025,(R u56 Z2031 56),(R u57 Z2920 57)⟩,⟨⟨Z547,Z4039,Z547,Z547⟩,Z1209,Z2252,Z3328⟩,⟨⟨(R u7 Z720 7),(R Z4144 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1487,(R Z2432 u127 127),Z3589⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z917,(R u36 Z1841 36),(R u36 Z2657 36)⟩,⟨⟨Z436,Z3953,Z436,Z436⟩,Z1062,Z2112,(R u121 Z2944 121)⟩,⟨⟨Z587,Z4059,Z587,Z587⟩,(R u57 Z1253 57),(R u37 Z2287 37),Z3412⟩,⟨Z759,(R u26 Z1517 26),(R u128 Z2464 128),Z3658⟩⟩,⟨⟨⟨Z267,Z3883,Z267,Z267⟩,Z952,Z1905,(R u101 Z2729 101)⟩,⟨⟨Z470,Z3975,Z470,Z470⟩,Z1123,(R Z2164 u122 122),(R u128 Z3084 128)⟩,⟨⟨Z631,Z4085,Z631,Z631⟩,(R (R u26 Z1314 26) u58 58),Z2340,Z3472⟩,⟨Z797,(R Z1574 u32 32),(R u121 Z2519 121),Z3713⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3909 u32 32),(R u71 Z331 71),(R u71 Z331 71)⟩,Z993,Z1958,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z514,Z4000,Z514,Z514⟩,(R u71 Z1163 71),Z2219,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z685,Z4118,Z685,Z685⟩,(R Z1390 u92 92),(R Z2376 u126 126),Z3531⟩,⟨(R u65 Z843 65),Z1659,Z2583,Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3806,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z880,(R (R Z1761 u66 66) u100 100),Z2641⟩,⟨⟨Z387,Z3939,Z387,Z387⟩,Z1038,(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨⟨Z560,Z4043,Z560,Z560⟩,Z1220,Z2259,Z3337⟩,⟨⟨Z728,Z4153,Z728,Z728⟩,Z1495,Z2436,Z3610⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z924,(R u37 Z1875 37),(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨(R u26 Z446 26),Z3960,(R u26 Z446 26),(R u26 Z446 26)⟩,(R Z1075 u69 69),Z2124,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨(R Z597 u92 92),(R Z4066 u32 32),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u121 Z1279 121),(R u101 Z2307 101),Z3433⟩,⟨Z773,Z1528,(R u128 Z2475 128),Z3665⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3895,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z961,(R u37 Z1914 37),(R u101 Z2742 101)⟩,⟨⟨(R (R Z490 u66 66) u90 90),Z3983,(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,Z1127,(R Z2169 u122 122),(R u121 Z3150 121)⟩,⟨⟨Z644,Z4089,Z644,Z644⟩,Z1358,(R u62 Z2345 62),Z3506⟩,⟨Z802,Z1584,(R u121 Z2532 121),Z3719⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3914,(R u7 Z336 7),(R u7 Z336 7)⟩,Z997,(R u37 (R u7 Z1974 7) 37),(R u63 Z2824 63)⟩,⟨⟨Z522,Z4004,Z522,Z522⟩,(R u71 Z1171 71),Z2223,(R u128 Z3309 128)⟩,⟨⟨Z700,Z4122,Z700,Z700⟩,(R u26 Z1396 26),Z2382,Z3564⟩,⟨(R u65 Z851 65),(R u37 (R u1 Z1678 1) 37),Z2590,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,Z891,Z1791,Z2645⟩,⟨⟨Z410,Z3944,Z410,Z410⟩,(R Z1049 u5 5),(R u57 Z2080 57),(R u121 Z2936 121)⟩,⟨⟨Z570,(R Z4050 u32 32),Z570,Z570⟩,Z1235,Z2268,Z3382⟩,⟨(R u71 Z742 71),Z1499,Z2444,Z3635⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3875,(R u36 Z159 36),(R u36 Z159 36)⟩,Z938,(R u101 Z1891 101),Z2688⟩,⟨⟨(R u26 Z454 26),(R Z3965 u32 32),(R u26 Z454 26),(R u26 Z454 26)⟩,(R Z1102 u54 54),(R Z2138 u58 58),(R u57 Z3015 57)⟩,⟨⟨Z605,(R Z4071 u32 32),Z605,Z605⟩,(R u26 Z1299 26),(R u101 Z2316 101),Z3439⟩,⟨(R Z783 u32 32),(R (R Z1551 u90 90) u126 126),Z2488,Z3677⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3899,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z969,(R u101 Z1934 101),Z2798⟩,⟨⟨Z496,Z3988,Z496,Z496⟩,(R u7 Z1137 7),Z2191,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z657,Z4093,Z657,Z657⟩,Z1365,Z2351,Z3512⟩,⟨Z809,(R Z1603 u127 127),(R (R Z2562 u54 54) u58 58),Z3733⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3921,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1012,(R u101 (R u71 Z2000 71) 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z529,Z4010,Z529,Z529⟩,Z1177,(R u36 Z2228 36),Z3318⟩,⟨⟨Z704,Z4132,Z704,Z704⟩,(R (R Z1419 u32 32) u60 60),Z2389,Z3570⟩,⟨Z859,(R u101 (R u65 Z1704 65) 101),Z2594,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z911 u66 66) u90 90),(R u36 Z1823 36),(R u36 Z2650 36)⟩,⟨⟨(R u65 Z422 65),Z3949,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1054,(R u121 Z2100 121),(R u121 Z2940 121)⟩,⟨⟨Z574,Z4055,Z574,Z574⟩,(R u57 (R u26 Z1245 26) 57),Z2276,Z3388⟩,⟨(R u71 Z749 71),(R u62 (R u26 Z1507 26) 62),(R Z2458 u64 64),Z3652⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3879,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,Z945,(R u101 Z1898 101),(R (R Z2699 u100 100) u120 120)⟩,⟨⟨(R u26 Z459 26),Z3971,(R u26 Z459 26),(R u26 Z459 26)⟩,Z1112,(R Z2143 u58 58),(R u121 Z3039 121)⟩,⟨⟨(R Z625 u5 5),(R (R Z4076 u32 32) u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R u26 Z1310 26) u58 58),Z2330,Z3447⟩,⟨Z791,(R u63 Z1568 63),(R u57 Z2499 57),Z3707⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3905,(R u71 Z322 71),(R u71 Z322 71)⟩,Z975,(R u101 Z1939 101),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,(R u7 Z1145 7),Z2205,(R u63 Z3228 63)⟩,⟨⟨Z679,Z4114,Z679,Z679⟩,Z1384,Z2366,Z3521⟩,⟨(R u1 Z823 1),(R u128 Z1641 128),(R (R Z2567 u54 54) u58 58),Z3754⟩⟩,⟨⟨⟨(R u71 Z361 71),Z3925,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1020 u92 92),(R u56 Z2027 56),(R (R u56 (R Z2881 u54 54) 56) u64 64)⟩,⟨⟨Z540,Z4034,Z540,Z540⟩,(R u56 Z1195 56),Z2236,Z3323⟩,⟨⟨(R u7 Z713 7),(R Z4137 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1472 u61 61),Z2404,Z3577⟩,⟨Z868,(R u36 Z1726 36),Z2616,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3791,(R u65 Z31 65),(R u65 Z31 65)⟩,Z877,Z1737,Z2626⟩,⟨⟨(R u71 Z368 71),Z3930,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1028,(R (R Z2058 u100 100) u120 120),(R u57 Z2921 57)⟩,⟨⟨Z548,Z4040,Z548,Z548⟩,Z1210,Z2253,Z3333⟩,⟨⟨(R u7 Z722 7),Z4147,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1488,(R Z2433 u127 127),Z3591⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R u36 Z1842 36),(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z440,Z3954,Z440,Z440⟩,Z1064,Z2117,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z593 u92 92),Z4060,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1274 121),(R u37 Z2291 37),Z3424⟩,⟨Z762,(R u62 (R u26 Z1518 26) 62),(R u128 Z2467 128),Z3660⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3884,(R Z269 u5 5),(R Z269 u5 5)⟩,Z954,(R u37 Z1906 37),(R u101 Z2736 101)⟩,⟨⟨Z473,(R Z3977 u60 60),Z473,Z473⟩,Z1124,(R Z2166 u122 122),(R u128 Z3095 128)⟩,⟨⟨Z632,Z4086,Z632,Z632⟩,Z1341,(R u62 Z2341 62),Z3477⟩,⟨Z798,Z1580,(R u121 Z2523 121),Z3715⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z3910 u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,Z994,(R u37 (R u7 Z1962 7) 37),(R u56 Z2813 56)⟩,⟨⟨Z515,Z4001,Z515,Z515⟩,(R u71 Z1165 71),Z2220,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z693,Z4119,Z693,Z693⟩,(R Z1391 u92 92),(R Z2378 u126 126),Z3534⟩,⟨(R u65 Z845 65),(R u37 (R u1 Z1666 1) 37),Z2586,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u26 Z881 26),(R (R Z1762 u66 66) u100 100),Z2642⟩,⟨⟨(R u1 Z389 1),Z3940,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1044 u5 5),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨⟨Z561,Z4044,Z561,Z561⟩,Z1222,Z2261,Z3339⟩,⟨⟨(R u71 Z733 71),(R Z4155 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1496,Z2437,Z3611⟩⟩,⟨⟨⟨Z155,Z3868,Z155,Z155⟩,Z926,(R u37 (R Z1888 u5 5) 37),Z2675⟩,⟨⟨(R u26 Z450 26),Z3961,(R u26 Z450 26),(R u26 Z450 26)⟩,Z1076,Z2126,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R Z598 u92 92),(R Z4068 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,(R u121 Z1280 121),(R u101 Z2310 101),Z3434⟩,⟨Z776,Z1529,(R u128 Z2477 128),Z3666⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3896,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z964,(R Z1931 u54 54),(R u101 Z2746 101)⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z3984 u32 32),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,Z1128,Z2170,(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R Z647 u69 69),Z4090,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1359,(R u62 Z2346 62),Z3508⟩,⟨Z803,Z1585,Z2541,Z3721⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3918,(R u7 Z338 7),(R u7 Z338 7)⟩,Z999,(R u101 (R u71 Z1988 71) 101),Z2845⟩,⟨⟨Z523,Z4007,Z523,Z523⟩,(R u71 Z1172 71),Z2224,(R u128 (R (R (R Z3311 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z701,Z4123,Z701,Z701⟩,(R u26 Z1397 26),Z2383,Z3566⟩,⟨(R u65 Z853 65),(R u101 (R u65 Z1692 65) 101),(R Z2591 u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,Z894,(R Z1813 u100 100),Z2646⟩,⟨⟨(R u65 Z415 65),(R Z3945 u32 32),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1050,Z2086,(R u121 Z2937 121)⟩,⟨⟨Z571,Z4051,Z571,Z571⟩,(R u57 (R u26 Z1239 26) 57),(R Z2270 u100 100),Z3384⟩,⟨(R u71 Z745 71),Z1500,Z2446,Z3644⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3876,(R u36 Z160 36),(R u36 Z160 36)⟩,Z940,(R u101 Z1892 101),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨Z455,Z3966,Z455,Z455⟩,Z1103,(R Z2140 u58 58),(R u121 Z3027 121)⟩,⟨⟨Z609,(R Z4072 u32 32),Z609,Z609⟩,(R u26 Z1300 26),(R u101 Z2317 101),Z3441⟩,⟨Z785,(R (R Z1552 u90 90) u126 126),(R u57 Z2490 57),Z3701⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3900,(R u71 Z319 71),(R u71 Z319 71)⟩,Z970,(R u101 Z1936 101),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z497,Z3989,Z497,Z497⟩,(R u7 Z1139 7),Z2193,(R (R u62 (R (R Z3182 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z675,Z4094,Z675,Z675⟩,Z1367,Z2356,Z3514⟩,⟨Z811,(R Z1604 u127 127),(R (R Z2563 u54 54) u58 58),Z3739⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3922,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1017 u92 92),Z2011,(R u56 Z2866 56)⟩,⟨⟨Z531,Z4011,Z531,Z531⟩,Z1182,Z2230,Z3319⟩,⟨⟨Z705,Z4133,Z705,Z705⟩,Z1447,(R u63 Z2392 63),Z3572⟩,⟨Z864,Z1712,Z2606,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z914 u66 66) u90 90),(R u36 Z1831 36),Z2651⟩,⟨⟨(R u65 Z424 65),Z3950,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1056,(R u121 Z2102 121),(R u121 Z2941 121)⟩,⟨⟨Z577,Z4056,Z577,Z577⟩,(R u57 Z1248 57),(R u37 Z2278 37),Z3390⟩,⟨(R u71 Z751 71),Z1508,(R Z2459 u64 64),Z3653⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3880,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z947,(R u101 Z1899 101),Z2700⟩,⟨⟨(R u26 Z460 26),Z3972,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1114,Z2145,(R u121 Z3040 121)⟩,⟨⟨Z626,Z4082,Z626,Z626⟩,(R (R u26 Z1311 26) u58 58),(R u62 Z2332 62),Z3458⟩,⟨Z794,(R u63 Z1569 63),(R u57 Z2503 57),Z3708⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3906,(R u71 Z327 71),(R u71 Z327 71)⟩,Z982,(R u101 Z1940 101),Z2806⟩,⟨⟨Z505,Z3993,Z505,Z505⟩,(R u7 Z1146 7),Z2214,(R u63 Z3229 63)⟩,⟨⟨Z680,Z4115,Z680,Z680⟩,Z1385,Z2368,Z3524⟩,⟨(R u1 Z830 1),(R u128 Z1642 128),Z2570,Z3756⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3926,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1021 u92 92),(R u56 (R u36 Z2028 36) 56),(R (R u56 (R Z2883 u54 54) 56) u64 64)⟩,⟨⟨Z541,(R Z4035 u32 32),Z541,Z541⟩,(R u56 Z1198 56),(R u36 Z2238 36),Z3324⟩,⟨⟨(R u7 Z714 7),Z4140,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1482,Z2409,Z3578⟩,⟨(R u26 Z869 26),(R u36 Z1727 36),Z2618,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
