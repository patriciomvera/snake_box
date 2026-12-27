import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2327664 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3318163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123708011454623) (lf 106115691372719) (lf 1062977070778040484)) (node (node (lf 42334217805837) (lf 13422362631) (lf 42334217805837) (lf 42334217805837)) (lf 1368103) (lf 7969930299079227113608) (lf 1957999)) (node (node (lf 86321931657363) (lf 109962706092076) (lf 86321931657363) (lf 86321931657363)) (lf 1062946280693907620) (lf 1728659) (lf 140754468946140)) (node (node (lf 981871590655615122) (lf 125357748158536) (lf 981871590655615122) (lf 981871590655615122)) (lf 12282388643) (lf 15101304989) (lf 3457321))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (lf 2617548835) (lf 141300197630113) (lf 128108608659657)) (node (node (lf 1433735) (lf 98966247473176) (lf 1433735) (lf 1433735)) (lf 8486322024707295297670) (lf 1679437) (lf 1657385143260282928)) (node (node (lf 6641530511650192507012) (lf 125356405981236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 6376071239) (lf 3187075)) (node (node (lf 8117288054694580748428) (lf 16913318012) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12148048020) (lf 123160269275294) (lf 3522869))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 29140078338083) (lf 55530505183301) (lf 15906726115)) (node (node (lf 11879456909) (lf 100066027552796) (lf 11879456909) (lf 11879456909)) (lf 1044928033423917192) (lf 14832738445) (lf 137454121795762)) (node (node (lf 1253401) (lf 13087752250) (lf 1253401) (lf 1253401)) (lf 35737416605713) (lf 14564270233) (lf 3244303)) (node (lf 10805829787) (lf 855784546461073558) (lf 8302034753247350751392) (lf 3473729))) (node (node (node (lf 79791760533807327459983364) (lf 10470088732) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 99517413531813) (lf 44535120453701) (lf 8389500973)) (node (node (lf 12013707411) (lf 105564391079976) (lf 12013707411) (lf 12013707411)) (lf 129205167055019) (lf 5436448785) (lf 16980599003)) (node (node (lf 720660063086346376) (lf 138551351017536) (lf 720660063086346376) (lf 720660063086346376)) (lf 864788446912544912) (lf 68725987057755) (lf 3244315)) (node (lf 35736342732825) (lf 4362592315) (lf 59930162520133) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3473761) (lf 1597573) (lf 1597573)) (lf 106113677893777) (lf 864796144299262110) (lf 128108608643239)) (node (node (lf 112711552966797) (lf 1695879) (lf 112711552966797) (lf 112711552966797)) (lf 10846928735012479320070) (lf 8560262142083443753096) (lf 131407411994799)) (node (node (lf 10537312403) (lf 125355869110316) (lf 10537312403) (lf 10537312403)) (lf 3288719403) (lf 14832787653) (lf 8255299647)) (node (node (lf 51129237069845) (lf 15034081376) (lf 51129237069845) (lf 51129237069845)) (lf 6863008549520194945170) (lf 14832738461) (lf 3244331))) (node (node (node (lf 10000343173) (lf 3457393) (lf 10000343173) (lf 10000343173)) (lf 11208532131) (lf 1153027620231053472) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 10201096216) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920688686960707141640) (lf 6241755205) (lf 1007699)) (node (node (lf 30238650343447) (lf 105565330604086) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 1540279456575832086) (lf 3285391)) (node (lf 990879889489035404) (lf 1396149973036711958) (lf 53332690051105) (lf 3473719))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (lf 55528357437477) (lf 13758963909) (lf 9224444023324234498218)) (node (node (lf 11879587985) (lf 13087506460) (lf 11879587985) (lf 11879587985)) (lf 32438747504683) (lf 663631) (lf 2097368)) (node (node (lf 10330320810210796666888) (lf 123157785346106) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4362477609) (lf 14564270233) (lf 3457297)) (node (lf 10671579287) (lf 11585104751532957909018) (lf 1859683) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 11543830572) (lf 92919001391241) (lf 92919001391241)) (lf 125906229469349) (lf 57729259986953) (lf 139104127639781)) (node (node (lf 14161240211) (lf 11274936360) (lf 14161240211) (lf 14161240211)) (lf 1053944578930204834) (lf 6510223377) (lf 1135045110511911098)) (node (node (lf 972865490711117960) (lf 1695939) (lf 972865490711117960) (lf 972865490711117960)) (lf 3959857203) (lf 53332555702301) (lf 3522845)) (node (lf 53330676293661) (lf 4362592287) (lf 13134568226422340206628) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3228003) (lf 1597587) (lf 1597587)) (lf 123705863905425) (lf 35738356162593) (lf 1071984270166769830)) (node (node (lf 139271) (lf 15301927012) (lf 139271) (lf 139271)) (lf 100617059377319) (lf 1794253) (lf 7449976937)) (node (node (lf 10537345173) (lf 102266661453876) (lf 10537345173) (lf 10537345173)) (lf 7449468971) (lf 14832836757) (lf 210014908956734)) (node (node (lf 10478164982626875768844) (lf 1884367) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 1387137825643986964) (lf 1826911) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (lf 11476983971) (lf 581699) (lf 15638012073)) (node (node (lf 2214731785) (lf 13892780056) (lf 2214731785) (lf 2214731785)) (lf 10920940892388331929608) (lf 100344827939109294114897932) (lf 679987)) (node (node (lf 2080563219) (lf 12214460470) (lf 2080563219) (lf 2080563219)) (lf 26941189365801) (lf 6510288969) (lf 3449251)) (node (lf 6375612447) (lf 105015642841239) (lf 12986944728738600517664) (lf 3440955))) (node (node (node (lf 22541666164741) (lf 3408255) (lf 22541666164741) (lf 22541666164741)) (lf 55528894341157) (lf 13758931077) (lf 7315742765)) (node (node (lf 1204243) (lf 123155772080156) (lf 1204243) (lf 1204243)) (lf 10994736874783114616866) (lf 1712335) (lf 1024123)) (node (node (lf 10330573015638421454856) (lf 12885450816) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 97318524526761) (lf 6376087579) (lf 3227925)) (node (lf 8191210140627843104918) (lf 855786745484361882) (lf 13060772240729089523746) (lf 3342663))) (node (node (node (lf 7379382255801213173892) (lf 12214919222) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 125905692565637) (lf 99135754527527676485877828) (lf 139104127590573)) (node (node (lf 29138736029715) (lf 15436415016) (lf 29138736029715) (lf 29138736029715)) (lf 11068532859376786243596) (lf 1008921229322191048) (lf 208915598884956)) (node (node (lf 50031738724379) (lf 15302418532) (lf 50031738724379) (lf 50031738724379)) (lf 3691405347) (lf 12839492372788972978204) (lf 3277089)) (node (lf 53330676293649) (lf 4228341807) (lf 130307766132963) (lf 3408215)))) (node (node (node (node (lf 872488965) (lf 3457381) (lf 872488965) (lf 872488965)) (lf 8264866511433774596240) (lf 1441187619047604256) (lf 7047258153)) (node (node (lf 1302673) (lf 16912539772) (lf 1302673) (lf 1302673)) (lf 127005875298467) (lf 1794243) (lf 7315529777)) (node (node (lf 99516339626117) (lf 109963242962996) (lf 99516339626117) (lf 99516339626117)) (lf 11879702699) (lf 120960776290452) (lf 141304224555201)) (node (node (lf 121506572230805) (lf 15436873824) (lf 121506572230805) (lf 121506572230805)) (lf 12148162724) (lf 6510338079) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 1351717) (lf 1630403) (lf 7315742763)) (node (node (lf 5436219409) (lf 138548666662936) (lf 5436219409) (lf 5436219409)) (lf 128104447385737) (lf 14832738501) (lf 2056371)) (node (node (lf 100615582834835) (lf 15436529718) (lf 100615582834835) (lf 100615582834835)) (lf 4362477615) (lf 15101272265) (lf 3227913)) (node (lf 4228112407) (lf 104465887019174) (lf 141302345474265) (lf 3350935))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130211) (lf 12027628456416746422278) (lf 8389501029)) (node (node (lf 3422740499) (lf 94569274638376) (lf 3422740499) (lf 3422740499)) (lf 129204361732267) (lf 1712209) (lf 1007723)) (node (node (lf 119307280507029) (lf 13893107776) (lf 119307280507029) (lf 119307280507029)) (lf 97318390276241) (lf 14832853147) (lf 3424537)) (node (lf 53328528793629) (lf 1126002723126591642) (lf 15772475619) (lf 3457353))) (node (node (node (lf 15944059559941) (lf 12886007872) (lf 15944059559941) (lf 15944059559941)) (lf 8412490009117514285188) (lf 128107132035271) (lf 1135037413930598572)) (node (node (lf 29138736029701) (lf 102266124582956) (lf 29138736029701) (lf 29138736029701)) (lf 97318390243469) (lf 745555) (lf 141304224768221)) (node (node (lf 102814874558611) (lf 16913031292) (lf 102814874558611) (lf 102814874558611)) (lf 12550840499) (lf 14832853149) (lf 3260711)) (node (lf 106113677910173) (lf 96111964126363120197550110) (lf 130307766132901) (lf 3539287))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 106115691372703) (lf 1044961022799544484)) (node (node (lf 9887797112474236461060) (lf 13422878792) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239321546787) (lf 8560226109437932765320) (lf 909419)) (node (node (lf 99516071190675) (lf 11543371820) (lf 99516071190675) (lf 99516071190675)) (lf 1062946280693907596) (lf 14698569875) (lf 139105000063196)) (node (node (lf 981886983952621714) (lf 15436677192) (lf 981886983952621714) (lf 981886983952621714)) (lf 12282388627) (lf 139103322218701) (lf 3506473))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (lf 2885984291) (lf 106115624206496) (lf 128108608659625)) (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 5436448837) (lf 1657385142991847472)) (node (node (lf 1237015) (lf 15436513332) (lf 1237015) (lf 1237015)) (lf 12819226795) (lf 5570617367) (lf 3195139)) (node (lf 990879889489084564) (lf 1499191) (lf 122610177917086) (lf 3359031))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 55528894275619) (lf 55530236715013) (lf 15906726059)) (node (node (lf 10805715081) (lf 102265050841116) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957384) (lf 15906480269) (lf 17248887001)) (node (node (lf 18143619768341) (lf 109963645616186) (lf 18143619768341) (lf 18143619768341)) (lf 4362477613) (lf 1777817) (lf 3260687)) (node (lf 10805829783) (lf 1531963) (lf 9445746397716005191840) (lf 3506497))) (node (node (node (lf 84122371432581) (lf 11274616839) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552453) (lf 57729259987013) (lf 7315497005)) (node (node (lf 14161191059) (lf 11274838056) (lf 14161191059) (lf 14161191059)) (lf 129205167022243) (lf 6510223433) (lf 16980598971)) (node (node (lf 972865490711134356) (lf 13422362691) (lf 972865490711134356) (lf 972865490711134356)) (lf 864788446912512144) (lf 53332555816989) (lf 3277083)) (node (lf 53328528777241) (lf 35738356211759) (lf 59930162520101) (lf 3244363)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (lf 123705863938193) (lf 864796144030826654) (lf 1071984270166999238)) (node (node (lf 774704907479523460) (lf 15033171975) (lf 774704907479523460) (lf 774704907479523460)) (lf 96218610196643) (lf 12175328519692063703106) (lf 131407344877774)) (node (node (lf 12147925139) (lf 15436447788) (lf 12147925139) (lf 12147925139)) (lf 3288719399) (lf 14832787605) (lf 7449862207)) (node (node (lf 51129505521685) (lf 15301640271) (lf 51129505521685) (lf 51129505521685)) (lf 1482805) (lf 16980353181) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (lf 11476967587) (lf 140750441808032) (lf 15638241481)) (node (node (lf 1187857) (lf 13087473688) (lf 1187857) (lf 1187857)) (lf 10920940892388331929636) (lf 7315497029) (lf 1007667)) (node (node (lf 2080579607) (lf 12214362166) (lf 2080579607) (lf 2080579607)) (lf 16040583343) (lf 1540282755513368598) (lf 3293443)) (node (lf 1302559) (lf 1396146124410372118) (lf 53332555735073) (lf 3506487))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (lf 29139809902597) (lf 15369576645) (lf 1941613)) (node (node (lf 14027071633) (lf 109961632350236) (lf 14027071633) (lf 14027071633)) (lf 32438613270563) (lf 647239) (lf 1900760)) (node (node (lf 84628054144109948558278664) (lf 125356808634426) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3288670225) (lf 6376104027) (lf 3490065)) (node (lf 12819095707) (lf 11585104749883086422042) (lf 7181475939) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 12080021511) (lf 110511187435657) (lf 110511187435657)) (lf 125905424130181) (lf 48933703852101) (lf 130307900350637)) (node (node (lf 7748434236364146507923) (lf 13892911144) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 2072701)) (node (node (lf 1269787) (lf 15033172035) (lf 1269787) (lf 1269787)) (lf 3557187619) (lf 68725987057693) (lf 3440927)) (node (lf 35736342700049) (lf 34638576148527) (lf 13134550210374361710628) (lf 3539277)))) (node (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (lf 123708011454617) (lf 175926223028272) (lf 1071983720075411622)) (node (node (lf 385031) (lf 1884167) (lf 385031) (lf 385031)) (lf 127005338443943) (lf 1925325) (lf 7449976881)) (node (node (lf 99516071190661) (lf 105565196386356) (lf 99516071190661) (lf 99516071190661)) (lf 4228243495) (lf 14564237461) (lf 210014103650366)) (node (node (lf 88521223397525) (lf 16912449615) (lf 88521223397525) (lf 88521223397525)) (lf 1387137825643986964) (lf 6510338139) (lf 3522861))) (node (node (node (lf 13221601413) (lf 3391859) (lf 13221601413) (lf 13221601413)) (lf 12013854883) (lf 680003) (lf 1049465172316979368)) (node (node (lf 5435957257) (lf 123155503644696) (lf 5435957257) (lf 5435957257)) (lf 10920940892388331913224) (lf 14027432133) (lf 1666398938913718322)) (node (node (lf 3691175955) (lf 13893025846) (lf 3691175955) (lf 3691175955)) (lf 3288719405) (lf 6510288921) (lf 3482023)) (node (lf 2080595991) (lf 100617327796375) (lf 12986944728738600452128) (lf 3522875))) (node (node (node (lf 40133852209157) (lf 3441023) (lf 40133852209157) (lf 40133852209157)) (lf 55528894275589) (lf 15369543813) (lf 68726792478821)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (lf 10994736881380318601250) (lf 1695943) (lf 8389615723)) (node (node (lf 10330573015638421438472) (lf 13087801408) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106114751783085) (lf 104576584825608357357961242) (lf 3227927)) (node (lf 1318945) (lf 1126004372998078634) (lf 15504023779) (lf 3375433))) (node (node (node (lf 7379454313395251101828) (lf 12482723847) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 125906229436549) (lf 99135754491495030974873608) (lf 130307497500845)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (lf 97318390292621) (lf 941365585509941392) (lf 1711436586065690716)) (node (node (lf 50029859659795) (lf 1884227) (lf 50029859659795) (lf 50029859659795)) (lf 3691405331) (lf 15101305051) (lf 3359011)) (node (lf 87045020344130017658339344) (lf 4228341791) (lf 128108474425541) (lf 3424599)))) (node (node (node (node (lf 1409359877) (lf 3506533) (lf 1409359877) (lf 1409359877)) (lf 8265006124671624773776) (lf 175926222913568) (lf 57731139051561)) (node (node (lf 1433745) (lf 85772107743256) (lf 1433745) (lf 1433745)) (lf 127005875364007) (lf 1925315) (lf 1657385143260479568)) (node (node (lf 10537312389) (lf 12080242740) (lf 10537312389) (lf 10537312389)) (lf 11879702695) (lf 118761350267028) (lf 17248821441)) (node (node (lf 88521223348365) (lf 138553498501216) (lf 88521223348365) (lf 88521223348365)) (lf 12148162708) (lf 6510338079) (lf 3424565))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 24741763391523) (lf 1728707) (lf 7449960491)) (node (node (lf 82209907429036952849055752) (lf 92369446043676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 792726454291169416) (lf 15906480325) (lf 1859795)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 35737416605737) (lf 1843417) (lf 3178765)) (node (lf 6375596055) (lf 104465887019158) (lf 141302345474257) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 10200743943) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499043) (lf 927851487757353094) (lf 7315693645)) (node (node (lf 82814444134824463330082835) (lf 98967321215016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 5436448841) (lf 1007707)) (node (node (lf 119307280507017) (lf 123158187999296) (lf 119307280507017) (lf 119307280507017)) (lf 106114751766673) (lf 14698569883) (lf 3473689)) (node (lf 35736342749209) (lf 9224227823600260169882) (lf 15504007331) (lf 3490121))) (node (node (node (lf 24740957921293) (lf 1597447) (lf 24740957921293) (lf 24740957921293)) (lf 8412526037914533249156) (lf 119310502125705) (lf 1067481769849749676)) (node (node (lf 29139004465157) (lf 105564659515436) (lf 29139004465157) (lf 29139004465157)) (lf 130304007577765) (lf 679955) (lf 141304224653533)) (node (node (lf 120409073885339) (lf 13422420040) (lf 120409073885339) (lf 120409073885339)) (lf 12148170915) (lf 139103053766813) (lf 3375401)) (node (lf 123705863954589) (lf 106115691405495) (lf 128108474179749) (lf 3359067))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 105015911309487) (lf 1062975421309026468)) (node (node (lf 95118293082253) (lf 1695751) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 8560262138234951729288) (lf 909359)) (node (node (lf 10268876947) (lf 13892943916) (lf 10268876947) (lf 10268876947)) (lf 1062944631225090188) (lf 14832836819) (lf 140754468831452)) (node (node (lf 1286173) (lf 138551887888456) (lf 1286173) (lf 1286173)) (lf 12550824099) (lf 139103322218653) (lf 3522857))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (lf 2886000675) (lf 140750441922736) (lf 15638257865)) (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 26940786663461) (lf 6241787981) (lf 1657384043480219696)) (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 16040452267) (lf 1540282755513466950) (lf 3227907)) (node (lf 990879889489084556) (lf 34638307581975) (lf 1843297) (lf 3408183))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (lf 29140078370853) (lf 55530505150469) (lf 16846282987)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 1044931881915941000) (lf 8707854109071898083468) (lf 17181769944)) (node (node (lf 18143619768329) (lf 12482895930) (lf 18143619768329) (lf 18143619768329)) (lf 3288702993) (lf 15101272265) (lf 3293455)) (node (lf 12819112095) (lf 34638576050203) (lf 9445746397715736690848) (lf 3522881))) (node (node (node (lf 92919001325701) (lf 11275395112) (lf 92919001325701) (lf 92919001325701)) (lf 125905692598437) (lf 40136939708425) (lf 68726792429613)) (node (node (lf 10403111059) (lf 13087604776) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 53331750363153) (lf 16846250171)) (node (node (lf 972861642219094152) (lf 13423370312) (lf 972861642219094152) (lf 972861642219094152)) (lf 1466419) (lf 68725718605853) (lf 3326235)) (node (lf 35736342732817) (lf 4362592311) (lf 59930162274341) (lf 3260747)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (lf 123708011454621) (lf 860289795624386718) (lf 1071984270166999206)) (node (node (lf 918820095555379332) (lf 15033491552) (lf 918820095555379332) (lf 918820095555379332)) (lf 100616656707747) (lf 1695949) (lf 131407344681134)) (node (node (lf 86321931657349) (lf 138550008840236) (lf 86321931657349) (lf 86321931657349)) (lf 4228259887) (lf 14161584277) (lf 210014909087838)) (node (node (lf 51129505521677) (lf 15302516836) (lf 51129505521677) (lf 51129505521677)) (lf 169328347856932) (lf 139103053652125) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3506545) (lf 13221568645) (lf 13221568645)) (lf 12013838499) (lf 1597507) (lf 15638241449)) (node (node (lf 1140957193) (lf 109961363914776) (lf 1140957193) (lf 1140957193)) (lf 89464347790445215167578120) (lf 5167947789) (lf 811091)) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (lf 8781505959783715651750) (lf 1540282755110715414) (lf 3326211)) (node (lf 2214846487) (lf 1396149973036613654) (lf 53332287299617) (lf 3522871))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (lf 55528894308389) (lf 13490495621) (lf 7315742821)) (node (node (lf 14027202705) (lf 10469629980) (lf 14027202705) (lf 14027202705)) (lf 58827831877675) (lf 778319) (lf 17181769944)) (node (node (lf 10330573015638421454868) (lf 15436562490) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4362477585) (lf 6241869907) (lf 3358995)) (node (lf 12819095703) (lf 105015911211163) (lf 6778806307) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 12080701492) (lf 110512261243017) (lf 110512261243017)) (lf 99517413499013) (lf 44535120437257) (lf 139104127639725)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (lf 1417261) (lf 123709085556937) (lf 1711436586065690716)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 3557187603) (lf 68725718491165) (lf 3522847)) (node (lf 53328528744465) (lf 34638576148511) (lf 13134568224772871192612) (lf 3244369)))) (node (node (node (node (lf 873787397950718084) (lf 3391845) (lf 873787397950718084) (lf 873787397950718084)) (lf 123708011454609) (lf 175926223028256) (lf 1908841)) (node (node (lf 9961593105864873607174) (lf 1884295) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875314855) (lf 1794255) (lf 7449944113)) (node (node (lf 10268876933) (lf 12080144436) (lf 10268876933) (lf 10268876933)) (lf 7449468967) (lf 14832672917) (lf 17249050849)) (node (node (lf 88521223397517) (lf 16913129596) (lf 88521223397517) (lf 88521223397517)) (lf 169328347742228) (lf 6510338139) (lf 3178801))) (node (node (node (lf 11074183301) (lf 3539315) (lf 11074183301) (lf 11074183301)) (lf 15235080355) (lf 811075) (lf 1925227)) (node (node (lf 3288604689) (lf 125354526933016) (lf 3288604689) (lf 3288604689)) (lf 128104447402121) (lf 14832771277) (lf 2056419)) (node (node (lf 3691241495) (lf 123157516910646) (lf 3691241495) (lf 3691241495)) (lf 35737416622121) (lf 5973286937) (lf 3547567)) (node (lf 4228112411) (lf 105015642742935) (lf 12986944728738332016672) (lf 3244351))) (node (node (node (lf 40134925950981) (lf 3473791) (lf 40134925950981) (lf 40134925950981)) (lf 95119098552483) (lf 8412634141899923931268) (lf 59930565189677)) (node (node (lf 1812111379) (lf 15436316700) (lf 1812111379) (lf 1812111379)) (lf 96218878664867) (lf 1827023) (lf 8389615707)) (node (node (lf 88520954929301) (lf 109964048269376) (lf 88520954929301) (lf 88520954929301)) (lf 106114751783081) (lf 14832853203) (lf 3375385)) (node (lf 18144022470681) (lf 1126004372998078618) (lf 15772459235) (lf 3408201))) (node (node (node (lf 7379454317793297612932) (lf 12483354682) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 6641602578041397330052) (lf 99135754527527676485877768) (lf 139104127393965)) (node (node (lf 15944596496389) (lf 98967589650476) (lf 15944596496389) (lf 15944596496389)) (lf 130303739125925) (lf 1008921229322190992) (lf 208915598770268)) (node (node (lf 10404368998033204142098) (lf 1884355) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840803) (lf 139103322218715) (lf 3211559)) (node (lf 87046200935750735069642768) (lf 4228309039) (lf 130307497681061) (lf 3473751)))) (node (node (node (node (lf 2483101701) (lf 3539301) (lf 2483101701) (lf 2483101701)) (lf 8265006124671624741008) (lf 141300197744817) (lf 7047028777)) (node (node (lf 1695889) (lf 92369177608216) (lf 1695889) (lf 1695889)) (lf 6715398561535624495238) (lf 1925339) (lf 1657385143260479536)) (node (node (lf 12147990677) (lf 13893009460) (lf 12147990677) (lf 12147990677)) (lf 12819243183) (lf 120960373522580) (lf 141304157438144)) (node (node (lf 121506840682637) (lf 15436906596) (lf 121506840682637) (lf 121506840682637)) (lf 99517749035156) (lf 778331) (lf 3473717))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 29139809902627) (lf 1859779) (lf 109412288176133265261609002)) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (lf 1044931881915957412) (lf 13758931085) (lf 1859763)) (node (node (lf 711652314142883974) (lf 105565599039546) (lf 711652314142883974) (lf 711652314142883974)) (lf 26941055115281) (lf 15101272217) (lf 3162383)) (node (lf 6375858207) (lf 100617260679318) (lf 141302345474209) (lf 3408193))) (node (node (node (lf 40134926082057) (lf 10201653272) (lf 40134926082057) (lf 40134926082057)) (lf 125905692565667) (lf 1035941177349128326) (lf 7315693613)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 129205167038635) (lf 6510223437) (lf 1007675)) (node (node (lf 119307817394325) (lf 125357211287616) (lf 119307817394325) (lf 119307817394325)) (lf 106114751733905) (lf 9224371956933029675162) (lf 3490073)) (node (lf 53328528793625) (lf 1564735) (lf 15772442787) (lf 3539273))) (node (node (node (lf 24740957888517) (lf 1105987) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113556504708) (lf 128106595131529) (lf 1135037413930401964)) (node (node (lf 10182728842672787832836) (lf 11543273516) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 130303739076749) (lf 6107586579) (lf 1153060609606910172)) (node (node (lf 120409073868947) (lf 13893173320) (lf 120409073868947) (lf 120409073868947)) (lf 12148170899) (lf 15101305037) (lf 3408169)) (node (lf 106113677910169) (lf 106115691405487) (lf 130307497435301) (lf 3178845))))) (node (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 105015911309471) (lf 1062977070777794724)) (node (node (lf 95118293049477) (lf 1105999) (lf 95118293049477) (lf 95118293049477)) (lf 10846892702916925472774) (lf 8560262142083443769480) (lf 7449960495)) (node (node (lf 99516339626131) (lf 123156845821996) (lf 99516339626131) (lf 99516339626131)) (lf 1062946280693858444) (lf 14564352197) (lf 8255299679)) (node (node (lf 18143888236565) (lf 15033172047) (lf 18143888236565) (lf 18143888236565)) (lf 12550824083) (lf 16980353229) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (lf 87650737709102135901454371) (lf 140750441922720) (lf 15638257833)) (node (node (lf 1695919) (lf 105563317338136) (lf 1695919) (lf 1695919)) (lf 22542605918217) (lf 7315529805) (lf 1007715)) (node (node (lf 1677910035) (lf 102266795671606) (lf 1677910035) (lf 1677910035)) (lf 12819226791) (lf 1540282755513466902) (lf 3252619)) (node (lf 990878240020267148) (lf 1396149973036711974) (lf 53332690051153) (lf 3424567))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (lf 24741763391493) (lf 11953832472922519257092) (lf 16040943787)) (node (node (lf 14026940553) (lf 10469531676) (lf 14026940553) (lf 14026940553)) (lf 1400875) (lf 1695823) (lf 2097384)) (node (node (lf 18143619751945) (lf 13893058618) (lf 18143619751945) (lf 18143619751945)) (lf 35737416572945) (lf 15101272217) (lf 3326223)) (node (lf 14966595743) (lf 11585104751532957909034) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 110511187370117) (lf 11543085063) (lf 110511187370117) (lf 110511187370117)) (lf 99517145063557) (lf 48933703852103) (lf 59930162339885)) (node (node (lf 14161207443) (lf 109962437656616) (lf 14161207443) (lf 14161207443)) (lf 1053944579064430763) (lf 5436416017) (lf 16846119099)) (node (node (lf 972865490711134344) (lf 1695811) (lf 972865490711134344) (lf 972865490711134344)) (lf 3691421747) (lf 68725987057741) (lf 3490077)) (node (lf 53328528777233) (lf 4362592303) (lf 13134568226422340206660) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3539297) (lf 1335443) (lf 1335443)) (lf 106113677861009) (lf 1581121) (lf 1044962122311188646)) (node (node (lf 918828891648401540) (lf 15301640199) (lf 918828891648401540) (lf 918828891648401540)) (lf 127004935774371) (lf 1679555) (lf 131407076245678)) (node (node (lf 99516339658901) (lf 100067638165556) (lf 99516339658901) (lf 99516339658901)) (lf 7449485359) (lf 14832836805) (lf 210014909087806)) (node (node (lf 10478164982626875818004) (lf 1884239) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 169328347856916) (lf 9298167940976811278492) (lf 3440941))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (lf 15235063971) (lf 565315) (lf 128108474212521)) (node (node (lf 5435957261) (lf 10201194520) (lf 5435957261) (lf 5435957261)) (lf 10920940888539839889416) (lf 7315628109) (lf 811059)) (node (node (lf 30238650327059) (lf 109963377180726) (lf 30238650327059) (lf 30238650327059)) (lf 1450033) (lf 1777753) (lf 3350935)) (node (lf 4228128799) (lf 11437260579116744491030) (lf 12986944728738600517712) (lf 3359035))) (node (node (node (lf 22541129293829) (lf 3383707) (lf 22541129293829) (lf 22541129293829)) (lf 55528088969221) (lf 15369609413) (lf 8389501035)) (node (node (lf 7674638256168252833928) (lf 13892812828) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831861283) (lf 909391) (lf 2056315)) (node (node (lf 10330573011789929414664) (lf 138550948364346) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 91880723694654925561987088) (lf 6241869851) (lf 3178773)) (node (lf 14966841503) (lf 138001528610971) (lf 7181459491) (lf 3227975))) (node (node (node (lf 6198790635083801870468) (lf 12214255623) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 125906229502117) (lf 57729796874249) (lf 139104127590605)) (node (node (lf 15944596496403) (lf 125355600674856) (lf 15944596496403) (lf 15944596496403)) (lf 11068532859376786292772) (lf 123709085524113) (lf 208915598884972)) (node (node (lf 32437539397651) (lf 15301640259) (lf 32437539397651) (lf 32437539397651)) (lf 3959873587) (lf 12839366271999406604316) (lf 3178785)) (node (lf 53330676293657) (lf 4228341815) (lf 13134568226422339960868) (lf 3359063)))) (node (node (node (node (lf 1089541) (lf 3424613) (lf 1089541) (lf 1089541)) (lf 7084274890716363292816) (lf 1441187619047604256) (lf 7047258185)) (node (node (lf 1187975) (lf 16912449543) (lf 1187975) (lf 1187975)) (lf 100617059360931) (lf 1925327) (lf 7449747505)) (node (node (lf 12147957909) (lf 13087703092) (lf 12147957909) (lf 12147957909)) (lf 7449600047) (lf 120960776290500) (lf 17249050817)) (node (node (lf 121506840682651) (lf 125359358771296) (lf 121506840682651) (lf 121506840682651)) (lf 99517816152213) (lf 794719) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 8338730055520019054755) (lf 1614019) (lf 7449976939)) (node (node (lf 5436088337) (lf 15436283928) (lf 5436088337) (lf 5436088337)) (lf 128104984289445) (lf 15906513101) (lf 2056403)) (node (node (lf 84022336846697872777953286) (lf 125356540198966) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3288719401) (lf 53332287234073) (lf 3383707)) (node (lf 6375596059) (lf 855784546461073558) (lf 12986944727638820388896) (lf 3277119))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 99517145063587) (lf 1630279) (lf 68726792478765)) (node (node (lf 1812127763) (lf 138548935098396) (lf 1812127763) (lf 1812127763)) (lf 102816082665643) (lf 1958095) (lf 8389615675)) (node (node (lf 84122774184073) (lf 12885549120) (lf 84122774184073) (lf 84122774184073)) (lf 106114751766697) (lf 16846135515) (lf 3408153)) (node (lf 35736342749213) (lf 1126004372998013082) (lf 15369789603) (lf 3424585))) (node (node (node (lf 1155085) (lf 12885426183) (lf 1155085) (lf 1155085)) (lf 8412526040113757855906) (lf 99135754527527676485861384) (lf 1135037413930598604)) (node (node (lf 29139004497941) (lf 100067101294636) (lf 29139004497941) (lf 29139004497941)) (lf 130303739125901) (lf 1728595) (lf 141304224768237)) (node (node (lf 102815008792731) (lf 16912449603) (lf 102815008792731) (lf 102815008792731)) (lf 12282405043) (lf 16980353243) (lf 3227943)) (node (lf 88521357631641) (lf 4228309023) (lf 130307766132933) (lf 3490135)))) (node (node (node (node (lf 4630585349) (lf 3359083) (lf 4630585349) (lf 4630585349)) (lf 1335331) (lf 141300197744801) (lf 15638257893)) (node (node (lf 1302663) (lf 94568200896536) (lf 1302663) (lf 1302663)) (lf 8486285992611741450374) (lf 1053962173398220994) (lf 13577299093589848621104)) (node (node (lf 12147925125) (lf 123157382692916) (lf 12147925125) (lf 12147925125)) (lf 16040468655) (lf 120960776175764) (lf 3162371)) (node (node (lf 720662262378037388) (lf 138553766936676) (lf 720662262378037388) (lf 720662262378037388)) (lf 99517749035156) (lf 778271) (lf 3506485))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (lf 55528088969251) (lf 1613893) (lf 16040960235)) (node (node (lf 10805715085) (lf 98966515908636) (lf 10805715085) (lf 10805715085)) (lf 8560081976655523119240) (lf 15906611405) (lf 1728691)) (node (node (lf 819742003734659206) (lf 12482797626) (lf 819742003734659206) (lf 819742003734659206)) (lf 3288703017) (lf 1777865) (lf 3211535)) (node (lf 86441664369572614550798358) (lf 104465886920854) (lf 9445746397716005191888) (lf 3440961))) (node (node (node (lf 79790579942186610048679940) (lf 10469212167) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125906229436579) (lf 1646665) (lf 8389501005)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 102816082649251) (lf 53331750395921) (lf 16980599019)) (node (node (lf 119307280490633) (lf 15436611648) (lf 119307280490633) (lf 119307280490633)) (lf 797232803100295312) (lf 1810525) (lf 3522841)) (node (lf 53330676293663) (lf 35738356244535) (lf 1876069) (lf 3162443))) (node (node (node (lf 42333143932933) (lf 1597575) (lf 42333143932933) (lf 42333143932933)) (lf 8412526040113757855876) (lf 8560262142083443769540) (lf 1135037413527748780)) (node (node (lf 10182836931262867980292) (lf 13087637548) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 792728653582860428) (lf 1794259) (lf 140754468946156)) (node (node (lf 837756402579759250) (lf 123158724870216) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550856883) (lf 16980386013) (lf 3424553)) (node (lf 123705863954585) (lf 106115691405471) (lf 1062977070778040516) (lf 3277149))))))
set_option maxRecDepth 524288 in
private def p2327664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28ea5b8c12d07512dbe1ad8353015126be1a789af01292a360f185b690332a3440c4b4d8a6e2d325b6c53b16d71c6c3644b358a6e2cd23afc6590ddd1d6641c87588e6b1cd43af473f8e7e02525b4c79902a52d9e08b839a96cb04741cd47378e6e04b44d94b638c4a1b125b0c08906091cce399878096bf1f1420b42e786320b9a5aec29507712d6e38b86c696b3074c1ee842696af03741cd4b5593920aca3bfc8390efd2d4e0918b5187ba0eea5a7c2b3083227264e4877e969b138c2db47e38fc6122a5a5c1e108292d260f78b47869201741598b4582a62d0e3c0882b0eb52d062f788150ef92cfe33a8b30965f1b7c35a860b165e183a59ec5490d952cee30c804d05652c860728b20966b078c59a4b398a8a2cde31586c4966b01740a94b338a8e1b22598c7170e092cbe194868c965b188c3004b2b811206a2594c28d07712c9e2278604848f091c15947e58ffe1ca624587290fc92c96044830696470c8411882ea964307240c1475d901a1d724dec6b50baa26f437e4b1f93921d62398c79b0f3a1cc4399884510322c7637986a70bd12c6e16e830493e30da44f441ff83fe27c258cc61d09c611d255ac6d707de2ad43774b178c2a17bc128824d1216189c46c4b1593b2104a589c5e90d4e1bba588c6ab14a127461b389d0961b1b041ed84ff16192c3e1e983d10dce2c360e48180961707bc51686ee95ff15dc57f4b098afe14ec28f47ef909e1fba13fc37f07f60f5213bc277000e09fa583c4bf0c86127a582c0df160715640c04b018e8620843db474f8c5a09ac16040fd800203f438f883b0e9d2bfe27f851c95fb174c22586210c052bee13584530c052be609d80a895ef0f9420949f593ea1eba57ac9df15d52136426884f0f2d2bce32286c08fbf045428d47218e421f7c2454af186d20e32577c4e90d492bb622e862908b52bae36886ee95d30da41c989df0ddd2b9e41c8844864b18fc346832b064a0f4a572c6dd078d2b8e355871095c31a9c35585eb15bf270c1c64add840a081c4ad4adb86520c7c1614ad987de0ea256bc6ab0de12b5656580a915a705dc20383d495970b5c5654ad1889617fa567c17914a92b362eb86008fc31f842454acb880a0f4a564c53f0d952b1e1bb839a958b0a0411b4ac385b60f62540c3fd15012b062cb8710957f0704552c3d507b207145524abd8b2e1cdc42687109577112c28f4ab98d76146255bc5510a9e16ca55ac711142e20fa559c5970b692ac6161822905892abe1fd83ba955b18c43654aab852202a2554c54302220592553c26505892a9619180a89547297c20d4aa18ba617fa54fc25b073d2a7633886009537106c54cca5f07292a5e25d84b90df92a5614a82c0952709a41cc4a918da219943774a8f8dae1bc23c8c2f10f221bba546c82b108d0afe12a835105160afa545c28d07020ef2544c487090a112427a4a878dc60f52542c2130a8e059a541c2ff0602130c0464a8187fe02a253fc29108020efa1dbc28d07020eda3b3c767101a212253ec31d14f707140544a7986aa0a441614a778e661e7253ac4d109a6121a3b4c7350ed11e46423882b0f2129ce1aa80a894e31a942f78825102b210c40a4a6f84ae0e62536c37b073129ae1bd825b073129a627f851894cf1cc4403478d90861e32532c37d02060e6a531c6e30ce21bfa530c62b0d95297e4d887bc8f0f20f43c34a5d8c621b3252dc3790731296622585ff14af1aec28b4a558a0203aa40bc839102d25064a088750029294e489871712491de6410877894a3286c2094a4f8c3e1b12526c70d1497285c4014a4986fa0e6a523c3ab148b27343bd4a4387de1c42520c14d0f471e8c4278754947f0254245873f107a1f8251ec49d0b1d28ee1dc83bd039a04f251bca370f4528e635d85070c0528de39b87bb082928d62c0851894671b8c518c58b0e0128be30f86c6945b276420d49d187ca27442094a2b8f86202e406880a94531b0c2fd851a944f150c3654a258b62210642088431009288e1f284149443275c4124a1f942e208a50ec37d02160e6a50dc70f13ef27dc42647ad8e6a1eb250cc62d0c01285e427884c942b047c1d04a1386ee0eea508c6e30d81283e2cb8a0d8e6e1fbc2934a0b8b2e16c2504c1e10835281e2c58702940b214c3d3c8390f4d280e1bb82950772183c30885d906561a32500c52713ff214c4fec8390fe527ee27f86c093f3192c37f49f7909e1eea3d0c7350f411e663cc88430ead27d6427883e93e70414280851893e30844054483190621aca4f7c11d073d1d1e04283068e5f0254397874693db021405449eb8ad616c24f4c2450719279e128838c93cb08c415042158402085405449e381da0e6a4f0c24d0719277e4db884493bb0da41c749db882a27663de89d7908621024eac5430d91274e28186c093a30e9c4e7c7bb139b213c3d149cb800a003c13c49c990721efa0c7c191031e01f40b7816d138f000404a8723107a1cfa393c0010e4b1c9c39249c58bd2270e3ce89c1905620624dfc367071d1f1639a87c4937b15d42c1849e937700042458725106e1f8a4dcc57f0df926de398879a936b1b5c37749b38f460ea24d8c8430f3126be39e883b0f2926b61e6830283f7082c0fd80a88937126c00a49ab825a14cc29449a98a4e1ac41d449a78ac6164c2d849a58896145a4d1c3430825) (ReplayFast.packedGroup 6 0x307e1b78b70983b0cec2094c1b957a1eea60cc0130022204260bcbb50b61305638087050dbe1b8433a8c13802600444a04c11802600443f54c0f80ba14dc58c4c09850a30225fcc3eb17f1303638b871512b5302e16489c698130a0c5bd4c07825a273456c4c05867e1a92601c77f104d273e4e7841298030b2c5724bff963e054a5fec09906bd2fee12482b297f30dbc14283a697ef23a447189c697eb0724072813e97e7021417f4bf18d6e14625f7c997048625ac4c3888b138d2fb61bf8255051a0ef41dc813b080a02a4034835905752f8e1fd842316de04ec5f14beb86ae108a5f4c2db0ec2004a5e1c38717860042277c4ef019d2f9e1b388ff071e26c43d24be58dce15725a4c5d50d8113b61c383850931131622484ed0afa1312576c36b06da1c9a574ca5517920c0c55fc4bd0a39295625f84bb0a3927960bb840707a10d4e1a9835b12e125e61c38a5492eb19644774971950202a40bb83d092db1bd437785650ada1b4c3f148ab8ab21b9c4558969870a0f624b2c6b70a35254e09f8160925b1afc28e49179176093446948ff86ce0ea2472c367074d22ae3738499115623261c383d8915705f424c488d87ba21fe2cb8b9a90f71afc1c28861886e1472427c2d705b61f5c05448438066023241ec95905ba00244ac82db05ba20ee0088800907314dc5a448378dae2ba241ac09f157d00564468014903f226440f481190ba2042406c8711019200643c88008ff721b43fd47f7912a1fda3f5c8610fd51f9e44887e68fc321943f047db90d21f6a3ecc8830fb120ce2698aec893f222424f47b980761ee221cc04b087110b643e842c90570cac5f248298092279222ec4d308b9116e269845a8faf22243eb4459899610c422c449f90fe127a009c013093d0026004849e8023004424f401592da005240fc979002920464558014901b24b400a480192a600523fdc91700291fde4ba80148fd7232400a47e792e200523f0c8e500291f6e47f80148fb3259400a47d792d200523dcc87b0029126624c8014887310e400a442d885a005221dc43b0029123e2478014886f10dc00a443d887a0052396c7b90e591d963dc876489172004245409590020252000c8010001174641b85d08eef20dc3bb4753906e1d4a3a8c8370ea11f3e41b87ce8f9720f43f04723907a1c8a3e3c83d0f951cf641d873c837f1f1c0df47858f8e1e123c9c7c70f251dce41c87d68e93210c3a44741901a1d023b6c80d0fed1dae40687da817720ac05d474d905620a23a5c82b0fb118f6427863c8aa7213c2a94227909e089a06dc84f01b51ace41a86b28e9320cc359463d903e18f22e8c8110ba1154e3fd855289631fac258448b8fce122a113c773044d06fe3b681be8e8b1dac0df40db8e9a036a05dc74901751d063a580ba812b1d1404a473d8e7a0252395c7410129000639580008e5b1cb40004be58c7e1a325a4c61d16912dee01f8b7a968f18745a34ad586fe2b52192c4d706492afe0528abe937b10f44de4be386fe0eea58dc66d16352bb621c8aec95970dfc5654a9f86f62a7a56cc36f15b10a260208288826f00fc09b428780820a1a2e8c4350ba1111e217844680c300f4030405f807a017a22cc04308b113ae26484ea80e70114039406f808a01ba038c04500e113ce26884f289eb134427a44f189a213c209ec047027904fe023813e93cb0c844f2429f80920a7a14ec04905390a8602482a088ab10dc22a468b89ae1a2a346c4d70d191a3e26b868e8b4713542d145a189aa168222ec43908b9116e21c845a80eb011403a4b0583322c125ecc4d509a22f621ebc3d701292f861b6836b04961c9a5efc70f0d3a0cdc386869d037a0d2c3a1c74307f12f76140812d07551c8e391800097b70b1c325830097b317044c44bd78d361a94341834b147d2f5642583c90f671f1c3d947af909e1eba53ec0c914f92f4e35785e897a31abc1c84bcf86b202a2418c84f10612f3616d83d28ec31b941e9472582ea0004392876097970f3417f4bc9897e13041814bc793be0e52573c94715cd2f161bf8bc38dca0b741e94bc1913a093445a423384661b025dfc18107a92ef62cf859d147d1dbe04a873d10761dba5ddc2650c0d103604d8099081926ce1ee884f1365171626a84d10b892c0636886f090431c843e44743960202521ebc8210e850f461eb86b907a12ee63408610976f09344844bb58b2e25225d9c085033d2ec61c8878105552ebe26b84d30c212aae1dd83b902762aaa3cdc6d10f3512d625c84b508fd2eb6201840101512eae128824511dd2ea6024804b0c212e9e1b389e894e70d745394ba589c61a925d1c5d30c152b9e43a80a88f371e6c57386f09743095416d82fe973f0b6c11b4b9d86d20e4a2c9c4f90b2614925cdc6d10e211c7e41d871f00011f3641b87cc8e7320dc39c4a6788e214943f787d28fe7299c3f94b078d6e10ec38086ff0aaa2c1a5ccc6d70ad61bc23f4c7e909152e5e1bc839e972b1c743644b93849a18641594b9182a22c7c20d4b8f82a61e641c74b8d86ce0eaa5c5c58b0a3129ee1de83bb064e29ea5c4c6e504fd2e1e35f839e970b0e7435f851a97071aac35786f3170320642f44b7f8a9218c40368484939f273c5b84b7d86ce0e325bdc129024a271a5bcc24d14ef0d9c1c8478194ee1e025bbc6ef16eb28843524b73851a)) (q (ReplayFast.packedGroup 6 0x5326cac9470dc21b7c6c18b2709f9364e1bd8b729b2308d436582bd058214fc06280709afb251c2bb8d7c9b1f078c0a64abd87ba2af44014d8d8afe1c543804b438c3601741598b4302a1362e1338257128136263a588089b0f0d241654d8584ba09c424d4d83928e19a433784fc939327241584d79873a2e141be837b1af136062e9860e96ab2d5420d4c17929214bc60b4d7f8d7e14626bec58709f935ee02e84769af3114c21b4d77924e1b5c49d4d7583a605a262ec4170d4a1d343e04bff98ba23ea00ec0f91536106c00e8bfe9adf0c846b74d7384a60e425e6c385179935c61c3817907a935be11882e49adb0d9c1f283a89ad7098452d4d6984c231626b3c37707712abe1bf8aae9acb044428c4d638a2e14646b0c03708a9357e4b284b917e103d602880f502a53576355870e95f32eb41dc83bb05362be268dc6551a35356e27c84fb137535661c08383086d355e0958127138d35561b883730e45354e22586031aa31aec28d4d4f8dda1b4c36a87e8945b28b437a4d4d8cb235026a5cc5704de0e8435e837d06f6181401b89409a9331f423b4d478e1a351650f869a9a872bac510ca210d393506640894a9a7f1d644034cdb86ee31641cd825b19b534f669686651a77270442386ee9a731bbc510869a9a6f19641268d358dde277c1c64c838fde285c2928c830e1934ce1bb815102a6048c07683bd1a3e0a0411c82a89a6309bc62c4d2f93be2a3a696c66518e134ae307860b1a530ca414e40d78792035c3b2c3c7079218e40bac1750eca1fa2693c661067e2dda692c62b0a8a1b2a691ca1f0d45293652685ae9a3b235408c8d1c9a43230408c880c9a3f0ddc1ce4ccb8992132c6658c4108e928261a48a08986f0fbc61b4c5d86ee31641cd803504b6317263dcc7b1231347646a81070fed1d1e1ad87469a37172c6384d1983ba054268bc3750b9a1d221f6c36f02520fb268ac7e31a2717343934cbb8f96337c65d8a3e9a2305ac0d14335866a0f9c2094d0f8f0e1cfa686c5db05321832685c2990c2534261be88109a0f0d1c0f5841a9a0b077409481508fcb1f942b74d0383660f22680c8d1020e046400a4cff86ee2b1c1cc827304de097c3ed8107117933f61be880c99f71324267869a99bb173466e424780a2091a67cc23b05060aaa67bc3a718120ea267ac1eb0e5533ce2eb860499e3014412782b299df0acc11082b099ab33543064c8f991e0ac21f6c3ed075133b64ca80130012004440f4ceb83de1052674c3e11859306637086df1162002460c4ce78dbe1b8461c483b907623ea672c1230775338e33a866d1875338619f834911f5337e1fb83f50e7d337611f85e899b7041c08c894099b31b6c3884c1991621b7c3708c1899af079c2db4cd5850208e41554c478d4a311c274873e99a707a420a4cd1820e04644084ccf80ba0aba666c03f007a0542665c4c9099e1a8a664c43b087a1b02663c3370d461a9418a85e50555331626484cd0b69330e33887028e8307b43a04cc1835e06c43884cbf899e1334386474180ae0d2c2748740994f1b742cd8ca6988f1a9434e84dd188d32f636e83f119771a14387477991d632ea3b1c6810c190f7e13683a0844b1b741ef836f082a1eec4e687af142e2b641d38ae507921c44387812502520c54112855102ea0a1c3bc87629977002400980110fc132e636e883098bf317c3514cb78a8a311265ac5970e1932ce30e8ba499631ddc1444caf8e9a1e72656c5b50d2e1c4a655c64d0b9617a2654c6830c9a1a72653c3f30e21329618a8288994717a415585c9050218321b1c0a301320d8a650ca1f0d39327e195868c993b1b7c334870299370f8460e4c9987c22d2a410c821088d325e215842708062dba64ac943192718944a64c91848a242a647c28102460f0261cc959187132363098990991727744d887bd19130f8420a4c11801230425dbc245176d321e3c082b2990b09141654aa395462772641c4570d02182a640c61f129931fe1f383e90e552d165a28b9298fb20543ea4c7b8c4a248a63cc7850e6a31ba63bc66f0cd230ea63ac7bb142e31ce36e83e1158130ee48e8c3a98e309242f44c6f86ee0acc158823905020e741de80ed0246053a636c3b9077a0734635c0dd027931a60f781e111a1319e4998013001200444064c658a4e318e3f7875498c308a414f4c5f901620b262ec1071001316e2e9861f0c0131661bb839898af09bc1cc4c558c16183c194868c98a710fc2f54c4f8692313a628c33f0cba138c5384c4f95e226c43de83e1082531363258c4b8d021a7254ec5d30c3e2a72624ca2f116d311e34187ca988b18943654c438e561f3c22c4c418ee6209a61fc281055d304e1f78c1e89fb002460943eb8c4a18321e2c5950b3628fa166c05703da054a165c05d0c3a0aca06dc3ed07d61cbc395836f05e20bbc040807d078a0b2c16687e90e4e2dec27e80da987b0144157433d867a01ec1784c238012308a61dc013002200243fd4c39802600440048800986f0dbc36e8b71186b1e9c4298ac090771c0437087050cea19b44ac8c25002620ea619c2850d0a0e9c618ca050e1d30564a38c14985f1ef44d889e8985b0d242094c15984a3052615c37d020e0e6a614c4dd147d309e31d800180021e2c1684c258e021c1436f86e10cea0022611c01100261f6a610c6dd1581) (ReplayFast.packedGroup 6 0x1cec04144fd8c2e174c4a541378a62250a06ccd7d127a13f44a48ddf01b204dc64185e50ca20fa42cd81df0d2a2acc2da46959006203c50b87c50e261a5420c45e589fa2ed427e894909ba03646ef8d7d127a336409b8d8301b21b0c6be893d10ea200c4e68a170a7e250c22d86170c3a252c4a688df0ba617943074c839b0603643618ddf09fa35f449e89490b2a2acc66c8c831005336666c85b4990713e42ca86db0fde285c2938ac102460f741f2894d124e320c35e83ba8ca3036462f81371b0603643618ddf09fa35f449e894909c6185c30e894b129a237c66d86d90d06194438388f906861a844118a1719691c1e33887068ca3192c3288c5b04ca23e266dc94d1292138c22f893f128a1f2c5da894b0ba621d4439894519b61cfc0f885b51006273450b85e508b6183a66dc3e70d0a0ce46f68712826f360c06c86c31bbe13f46be893d129236e409b8cd983de36a264ac3e70d0a0ce46918712826f04dc559c4e318bd1c2636c8de6826f16d4401880f1012273450b87c50f0a1d3409b8681129a1c2414085e511be0d2415584190d4a08e41f2864b124e316462d8911049a252a384c8750c2214fc22d45e585020a5449383e515c60e9a09bc5b5101e1f142f288090e9a201c3b98803142e04dc38986a307ca0fa41978349124e237c559804d0e12317e29f89428e131a8c1a488df0d3621cc49f894508ee10fc25587091296193451f86db19692ace1618753852a2532384c6a30d360d0c3258bbb11f11c1e1328c5a8bcb0f9c19c841881b31b2c06c8c948bc70d941dc413789d2317a06cc4fd1afa24f436586151bbe2524271894d0c3e189c4a588df0692165c06c81f100b616d4407880710121e143b9874d056611dc2f286a481b313f44a48d7d127a377c3658615129a189c46f85970692138c06c8805104a16d42d786a50abe192c38186b71ac903666be893d10e62acc4a28c7f09fa25246ef86cb0c2a253430f894b0c4e237c38389270b2e3364341834909c60f9c1f4893f1362205406c86a50cba196c47c8a3f026e178c2da8803101e1fbc3c28dc50bd60acc23285928bc713f46be893d0d96253431388df0c3e252c38389270c2a2524439893f03d2230c66d8911049a17ac1c6844315d904de3bb86ad0b9a17842f1828905561dec3c187ef0ed6202c23b85b5009a01740e98527114a048c0b340d99afa24f44398ab3128a31fc3bb875309fa25246ef86cb0c2a253430f894b0c4e237c383859719b21a0c384834909c60f9c1f48823105e20b43f78785101616d42d781d303de229406c86ad0b9a149c1448123056201340b340d9902a249c439893f128a371c32d8a3f0a9a1d2429380d9026d33661a484e307ce0fa4439893f128a370466c8c5f104a205465a86a70db21b6c51f865b1be1317e0f8834d18be16d266cc85710aa202c3a685b508221a8a559c6cb1b7a1b2c6a08d7d127a0d2427e86cb1bbe25244a686251286138c66c84190f86202c5594de78db628fa66cc9451afa24f427e894903be377c3658def1bce1a1443981f1129a18944a184e30d060d2430a893f1be61a9432d8cd89beb1b6c5604df39afa24f427e894903be21cc4a281f109c624fc412882d102a202c2cb85af0abe2b0436786a70db61c0c51f864b1be311042f34def869237b642c87c508251c1e27e8d7d127a1b2c30a8ddf129a187c312862711be0d2438388591bd31f1457b4707869225244a184e312960f94439893f128a37a434286830e0e1ea44e6874d0f761a9420c865b03be07c466cc3c519b228fa383c4e307ca1c1c5604deb821e0e6a383c6830d0a0d241f28873127e251435587070db60ea40918deb101e20bc2da86a503be07c432d8a3e9bd71f143d08dc3083222940e981e902c6230c076810f16f224426f4c3e51bcf2ed43894ddf89fa14bc6ef86ca9bcb17643604de3822a146c01681649bc315dc28c4ddf929214c464a4ddd889a1f7a614c4e91851376e0968dd98a662dc435885269baf03dc59a4dd58a6633ac3dd87ef142e374e29386a9158127de4fb8dc29ba3115c2954d839b06373e46f894d1b9b189c3634dcb945610626e0c4e30c3a1a8a6ceca5f071d366e32e869c93c30d9c4f04d6583de07a445288c30a8635926c1cd7d127a13f44a48d9d1b36192c6e0894b1b06372637085770e01370647c83490c3209244a68b631286138c352882f0f0a37025b1c53f16c5305660a88f89b8f17a46e2c239049a31644884dc383de10626e0cd8713aa22926bec4fd12921c5c5ad86151b7622946ce8d9b11f2192c6be894b129a189c31288df12860cfc1248dbf89c636963528da5105d35f66cd85f11af936f66db88de9b77150c6da4db989fa2ed26dbc627129936d638b86c89b67127433d4db184120d742154daf8dbe1bfa6d5c3671b56053c14087570c1e26c42e98b79129536b60e984269b570eac3d1814e9b53150c4524da78ba631526d0c781059513f66d087150a7615fc38089470d6e1b8436f8517097613f26d2c7850595368638a8da09b470d2457b4da1928e1bfc38286e10dbe160c27e4d9f8216047c4a04d998a761b226cac5371b3135f66cd85f90cd236546be87009b3b366c60a866d1af9366e37f87050dbe35f26ccc1ef06920174271861d02a61d6c3ac874d0f7e201c35184190e1616d26cbc52718c6))) (q (q (ReplayFast.packedGroup 6 0x24fc4a289490a662ed42938dd90ff21cd44f1805100ae355466f49e393c6053a6e9c2390c0503be09b892707ca03bc4a18dd31bb303644a786d1026e249c63e812d12922ed4560885910ae1eb43b68dd881df0d240774e3983de2b040a8873510b129463888a4b0b6103be22f80ef14a2186c4a6894b0ba631f409b892701b2253c43a845b025a183c30582810d021b441f28c098e1e28141d64a51826e249c1f28c7d00ba117c0778137124e03644a7887508b604b46048281129a184434086d114a138de08e8a349c6b31f409b89270d96104c29d87bf12921d640f78e33825a05426cfc43f1aa13286650870e98130ac452283ac81df04dc49383e501dd25b63528c4108ed03be4a6834901b2253c30f894b0cb231f4312894300ba185409b892710e624fc4a28e2f0562361c6778cf11b3e08e44888c2d0f7a1efc3e089d70eb21d3435284e309ce2524604853b1c62230c0f0896d029203bc3934e31823a2e1c51a4e2f86921dfc3df84129c5735541d542a586ce1f143d087ad054a104a618c60f0c160a043408c3111c93716088851e9927275c3be4c7d98fa250c64988a518fa2cf44a14c7d914a371471588de88e3179c63e84709c57150c7154e2d8c5a1b2a715cdb70d9538a6102811102c5389e36a86f09c471bc437784af0ac21f8a152c3a7054a0e322d4c6d10f4a1e9c4eb88530de216a45cd4dc5914a2534711894b0a86371471386c89b8b25244a6845f0546388c2a1894b09c603644a7865913aa14c45da871d0da23712713c71b127a04dc49380d9129e3896368865906921bbc4ec8af69c47150c710c61f0d9511ae23585ae9c3f0cfc5ba4e1d8d0232d270dc0f703c22da65b483949c3303b42af85189c2f0e541c68e1581f22bb2709c73f0e561c8c57680f1071d383e32c824d17261df44d88c81902a305e5e9838c826f305c49e81370d921b1c4ea853f0a7622944a1894909c632041a48dce990307bc30a80d9129e106c3e08c810e9a252c32c86a4982f04dc4a38875182e384c7074c17982e23e4709c1370d9214ec4a4853f12861b1c06c894f0da218542718db71a4e237a60bc1d3026e1b2429d894901b2253c4a388751aca230c2b5853b182d359610481f9175a3592708c62d0d8d2dd65ba86f49c1f325c47c4e018d4e1bb26a6c6530fc534ee40b884515d52b8612685ef15c234ea6a0c619049a0aaa200c44b15fa147c11c80ed072904de20089490a7604da52cc6d10de22bac2af864b0cb229644a5413781b2253c20089490e3624f46a088a5026e1b2c30a8dd31286253430f894b0cb22bac4258d4d0c4e237a6a6c7850692017463c8b931221100606c894f0da2169409b88750802237c700894308b618744a68d4d0c9619644a5861f0ba6316c365860b18aa17fc01c86450a0e35643604e0d87ce0fa451f4e0b8a7e3112703c631159137f632786d30ddd1d4e06c894f0b62336c4a1853f1bf910063a984009bfb157c2b588c31bfa147c28c844d0a022502700cc931591371e3428683147d2f861ca8be1071d289651286f08803100470088df0b4a03644a788750c2a2ed43688c931286116c271894d0c3e252c32c8d470d02184c2e486bd1b8e0ee440983dd1c0b285c5cd440190ea1b2c29f894308b6381470088df1a82229402e813707720ef41ee81231c0e24f4200894d0c1e1844704c5d90d19381e0f78b1f882a2c7c0a84c1781b2253c3688c1710821bc2701c029006a0b02700cdb70d9616946a088a5026e03644a78875176a380442b880b1bf6230c29f894308b6138c66d85af03a6157c7018e058d7a183c4a64e0394760ef408480e50345380606c894f0da22e6c65a83dd0d020ee44a686bd0c4e18326ffc62d04ca0af26fec109023625026fdc1e313d5352e06c894f0c96198432c88f91a96252a6fcc6270c2137de19584089be7194c57546078c5a0d5c13282c50e8e181c01680709be3196430b8b769b07210437a4d41929a350438d893d0a8e1b2c6e989430c2a03644a786d1026e21cc49f89450c3e189c4a588df0cb20d245758d4316ee20fc42286850d06139c26d87ef142e205c5de8b9b07ba0fa451f84f90a4a149c23081230bde35f46c14d418a861b2c30a813701b2253c4a686250c3e189c4a1894b11be19646a08d4c9b8b37146f3c6ed1bbf21042d74dc58abe15ac4618111040a147c0b481a9005a02f40394d4d9292138c06c894f10e624fc4a286ef1a722ddc41f884710920c3c50b874d10162ed45608cdb0b5e06bc2b3856117ad350606c86d1129d11ae3f98524826f04dc6e289490a5e1b2c6e9894301b2253c43a845b1a9a11aa685c11704de35e2235cd4101b2253c5758845102e1854368894d0c4e237c1a48d4316ee1a0423585ef0bce360c2e48d0a9ba732dc4a64dc581b204dc2078db98b4a1c7209bc93d1b721c6c09b89489b7314bc64986ca9b5318c429a89429b3f2e4c6a04d9d8ad62c026c1c239049a24446cf8d1e93b72bac1f289da9afb0e0414c83c09acb2dbc2124d238e061ad43004cdb89c616d2520ca4111fd33666ce8cea9907203c3e2841a943f1c4c50f8dc0988f1eb44074ab385020d0c4e84a2b8f7e201c413885308321c4c56081df03e21a1434186db147e311c61484af0b5d1cf63d587a70eda214c6e9473b8836194651585b48bcb045c56340838e7a) (ReplayFast.packedGroup 6 0x2ef43884d4f8c4e1b2a6a6c6a90e19352e02e853702a5345637186e719d932ee1918327046d31f612f8a6c8713004c1c44c658a06037c2ae4c5f8022002409043898022002424f838919912f46126836d01e20e425dac36507212a9e27185ae8b97172c68a4a5986ba0d545d680a902760efa511c5651c4d283e1ca838d01e603ec355836b15ae1c9c37785650ada35324f1c6ab0ddd25162b185950b5d1f2628b8519087e03b45e885ea8e3f1c7c3e48446928705a40e18164927f1ddc39548758486094c576872310e703cc1c7472f871a1a8635785ea8b57090c39344fd849a17ba0d5c20903f202a2058c0b3016216d209bc6ab16e103be34186a081b303bc46f8db70356013407788df01b2253c27e8137127a198432c88f912960d5c553413798fa04dc49383e50b561eec6758c648b5704dc49383e509fa06ac02680ef11be2734397832f15ee1ef44d8887305020b0411c85ab16fa24422d5c0ef11be03642d5894e90e704dc4938c7d025a0eb2397c137124e06ac02680ef11be03644a782c505860a0447289110b5709a41308d4e89fb04dc49380d9129e1b440d5804d01de237c63e86ef107e273427e832f05860a042d5893d07ca276c0a283ac8b5703644a78da90da21bbc41f871b129236ac4a480d9129e1b4463e8137124e2ed409685aa89fb03644a78da90da21bbc423874d10961f1441f8a17026e249c57b84fd12791b4e19384248caf1b4c32b86ee8d6307bc20d41ab81b2253c07788df035624f44f18c7d026e249c358852f0a6a250c31883e508261ef44eb8a588d6304dc49389e3035624f41f28c5f1c6916ae4e687ef142e149c2958cb50d62115c34083ab050218444a641ab81de237c63e8137124e03644a7894710ea21cc49f89450e5e0d5c1aa835d11f202a433081ab0da2283c38d89491b562ed409685ab104620bc41287ef142e1cd44eb8527196a054437684f90d0607b42b38cba8b5704dc4938c7d10ea03bc46f8a0f0e3604b44a48dab01b2253c39789470da20d741aa80a903560d5c47c866113c621cc49f894509fa216442889d70dda15842b38a2303da16ac6e386a089fb21d407788df0e36252406c894f0da232d44a686811b6e381c4a1845b09c6182c27e86a4941f283c06c894f01de237c3978137124e0d5c47c866118fa109c1ee8c5f0d9a14bc0968aeb18fa04dc493883f1096273439a88ff029e352c4884a0f81b2253c07788df0e5e21d44a386d106ba0d5405481d3040207e44a488c31b5615ac5da8a248e5f04dc63e8b6d0e5e249c0968949141e03644a78873127e251436885971bb20f741fa842303a605443aa87590fde285c4038527196a16d427c8683185136a60778dce941f03bc46f8c7d0a5e36ac4a48da9141d36ae2998c7c9b1719645754d4f91f219944a54d4b81de237c07683a107360df46c549e393c63192663c0f901e21c8a632c9490a761b2c62fc0ef1b791e9e1b386d1025a2dc45f387a50f4e03dc4eb885315d61bc45cd870f0a9612bc31b87e493c7278c49e8c7d0a6604dc493812d0b4a0cbc06c894f176a1b446ec83dd0846074c0a887550eb2285c4038cb50d2e16d2511c73502a1278e07788df1c0e250c63e853703de04dc493812d02a21d643df8a228e5f03bc46f8c7d0e5e14d470389428e5f04dc49389e30d6231f409485990e5e25222ccc1dd0b3231940a8472f826e249c4f186b118fa04a462f81510eaa1fbc3974c5f98fa074c0ed893d0e3610aa4f1c137124e31f44f18b710f4e214c06c894f0b3e2e6a507c71b0d99278e09b83f7124d0a9e096877b0f0627343ae82a68e5f167c29342a782a206bc5b840ef81de24f41538b6d12910a9e06c894f129a0a9c30f894b0cb231f431289430a6a017430a8137124e04b471d8873127e251427187cf1772077439787a9108e0eac142873f0da2165c6a386ed0d0615842b387ca8e5f31f44a28873026e249c71d82a70c2a253431289430c3e252c06c894f0cb22ee40ee812d00ba14d427187cf127e1ccc3a589c10e9a11dc66e843f0886331c220873f0e5e1c8c27d8a0f0eaa20fc0a78d4f01da03c42af8911125a278a507c12d141d2ee6096805d0a6a138c0a887550eb61d644e6874d100e2dc434d870b19b51f3e0f6834b02a21a943a6875a854f04dc4938c7d025a38ec4a680ef127a03644a78875054e2444363871b176a25243688d4b0f9e0eac1408c5f08be138c30e845b1772351a62fcc5f0d951f3e09b892718fa03bc49e86c70e3637641fb83f512922ed4365812d01b2253c439893f128a1f3c02e8c5e8ea70a1414189c6854f31f4077893d1c7a25242998137124e04b471d80d9129e21cc49f8945176a37641fa83f7054e03e407887530f9e0eac141872319be13a40f685b5188f34fc0a847cf8da214cc3d587a70eba1db4405885302a2149c65a81ed09f21a0c6e38c290ace16ba3a9cc7d0a6604dc493812d1c7621cc49f894500ae051c66f8723043e0a0c3a98c4707550a9e09b892718fa03bc49e8e3d1bb20fdc1fa8bb5129214cc0968e3b10e625146d5805d00ae1cac3e784590a561fe43d087ad07220a9c1d54dab98fa03bc49e894d1c7a25242998137124e04b46d5814f08ae1d543f7852a9c7b1c6c29d86c49c330e3c70c86f09c7703bc49e8b6d026e249c63e812d06ce2444358836510e6)) (q (ReplayFast.packedGroup 6 0xe544904f058cb217ba5a0c8a712aa25844ae88e10c3619645a082ca907323cc45c883913093c0e22485890a2d3c061ee8bc49dff03dc0f08a9a9dfb152422d4efb8826297c4f04ef98dfe12fc3804cc79dbe053c663873e811f068c0d380bf011d3bde1f783a695af26c44eb8ad7071d3bd61bc839a947b124c51e4ef381f62bb2561c17b0dce13b45614ef18a7e2692777c34b066e0f12776c6e3193a1c0c3378c669aef1c8c690c775051118a60c28a1d023a34841cd86bf06f233f413682730072099c47b8937125a146c46e86190b02162c49a893b1aee349c271853f125d0d561478629046e0af430683550c8e1a32775c3fd07a13ba6413869c9dcf0d7c2114d2187420e641bd8d2094a3165c5284e4f936e393a772caf507293b8e33282490f213b86043830699fb0dec67e43178e220c5c3864edf83da015c0a84edd8f0a0aca4b4c6e512d13b6e2c4857918cd3b6616b82fe9daf1b9c0bd83d48ec3190c3b04ed586f60e6a769c3e512713a1e1f289369c0b33ac70287ba9c2b26c44eb8395071a38547434ed19d020ee411b832308111ba6664849b09321ba23b7c24b047a1c9a0fac76f03e93b3e114881e9d9b0f9449d4ecb84b609b440f4b9f870a176c12a8b9e97f7186c5fd47a382a21e8c1d64ec99abe34523b1c2810ec53b1e0bd81a697cb05ec5f24ec58d7617fa707cad1089615046a847cf80ae1f3a6c9c6191c1d36460038d9098a309246284bed801a364a33fc00d17d919e633c84930cfd2ee630d8bb89457165c5154bdf997e2f7a5ebccfb17ad1f3e27487ce9bab165c6ea4d91845e3642628c61d18a13a162178e849b8f133c6e34c29899230a23a9c0410ea5355e01f8d56977b13345de43c5899a0f12544ca75151130d636e8c348e3f10bc38f4d93801e364a6adc4331ab52fde4318bf697d30e145f44a7b9ce229ea5b9c00d16e521ee1c3887a906b026441a4cd1821e3342611c905184511ee025847a9a2b1b9468a4843897a210a419c04b10651176025845c89df02142774ec384620a7a359cb710f5a1aca6bac7ef0b250aa63bd87bb0552106c0268d748e9f01943a782c506360a82760c83110253afe089826707393af616e83d89d77031c0374eb98cda1bfa6c7c12d0a66363a51bca3711c93ade04c8069027e059a75ac44304a617aa759c7bf08313ac632c8ae09d5f0a547544ead87f60dfc1dc4d459a8a1c4a755c11b02121fea754c6231b013a9e1fd84269d3f138c29b86d10cb23a7a752c6d10cb2159c2b08dc71a8d3a5e0ee8cda94ff0fec3718e9694f3028c53f8a79000a04f251dce711475116e025845a94f3026c0388a78979f2f3c03882c085230dfc148840507713a8e37187029d43202c66d4e9f8b2e379a74ec80b03a63a6e2cb8cda9d33161c5984e9786fe09fc74ac0e507753a4e212842706aa06aa748c0070052380c01b82c50c060c6c2e982a09d1f176c147860c882310444284b73801e2dca746c4e50b693a2e0bc81a69d131fcc2954e879be6388a742c441088626ea741c59715821aa42924e81877a07341dc4e7f8da21c3273ec8d30232041a62ec1ef09c6317273dc3830279360e29b84e31b0539e61288392970f14045c38e7784ae099c21d4e6995f6114c73485d50b1215e40044e7593ae157c37a4e738a36146425c84549ce3011c02483bc9b07078c2b58d830b6d0d8615e8bcf06c139be11c839c9cdb0af401582c29cd7099447d4b7387022dca594c381165139a657d811b1ccf1aec28e4e538a02037428e4e3f8cc22baa072c0e51c7d07261bf83fb07760ee4148828d1ca60d5c1ae80a912e207245c482e49ccb214465a4e6383a610aa730c4b709e934261d0839b04ae099c6844e5f91a230ac72f801514df0dec5374e5f8232396272ec3ef1841396e32c8d42820f1f9c08388d298231b8c6084e57918230ac72b837b101a348472cc2670741395e4608c2b07320e6c12b8d209cab257c1a1890a9ca706ac2114e518a32145c08584369c9f21145484e4d981a266a725ccdf0e7e39262cd87109c8f2ac41504e458da2165c7228cb50d2e1a4c6f34e4590a2215c4eb880b0dda1a642d74e438d96390c3634c35825a0fbc61a83ae9c87151438e441193ae2a421d7c36f07de0eba184c1f108220f1c1118309138d39060f78d4a9c7f072409e4e3d8222150428f4e3b81f2014c0a94e3587020a641de4e2780e6059a6fbc1630052059a6ecc3810871373e002800f04f52f3e15e80c505811076330883682b70a54313815b083a0ee41df86bd008e183c703845a883b189c3658bcf1b9a0a541958e090c1e012c22d847b0a920b04161841d14752f3e14a86271bf218345d4845b0d7a152451d415b82b6189c3658295175e0014005800f07060ef41dc81cd1b9e37e4306847b0ba60b04161827d063a2f3a6e7c29501cd36f60f48b578b2e2bce368856b1449039e1c183b906560ef40738e09152b2bcc346441d87020dfc20e84391bee098c04c836082b72d5c14a8377077a011c31386cb14762cf40ad845b152a183c13382570d6a332223dc47b08b52d5e1bb829516ae0ef2608c37907a9233e4678c109b6f1c1438186c3165d36ae1bf85d30c3e183c62a860b05321b9431f86470d82316c2ff83db01d236a601c843a99431b4432c861719421a0c34286ef1be220fc26d84e7142e) (q (ReplayFast.packedGroup 6 0x192434483d302ee102a70ac41313b22a420dcc1b9029932c60e981a8973f2b844784b4194be26fa2d6c4190b5a1a92570c99d049a248a561c785056127be3ce89b71382211458949e58da2286c61644ef8f32053226ccc030d3911e642286af102e17a218ec60d0c26189422d43058a8e170217ec31f0d190afe6588c7e854f0a3c5cf419986060bfc32582390bd101d603a800d070a27bc78782db0a7e3c0c35b83d30d760bf470382bf04520f640e582a706060c740cc8ac9032e064c28f843f000e2b0c18289c30c96117c47889a1133a2b8463d431d8c4a20ac306419980ea381c47880750a7e00340038ac3070a27bc7878f030d6e0b6c1e983d903960bf41828e07057e08e4153830303320c7423c85a31072013432583dd09de0fec26c48398b02170223cc9c3018e11e2277c9c307ba257c1a48e2f056512e63df8c2c863b01d429f8f03070a0b6c35b83d305fa066400683d903960a9c181864b057e08a435d8e07000e2b0c18289ef1e1e120425b80130c7e0c7424286130c2a11e4277883909722792593ca1710fd20e61ee84d991e226844cc86d11582216442887a113ae1bb42af81a901da26744918b79127111e626c864b07ba2a047308ad50b4a160471e895f08f22fa41a488e911c62d0223cc8f10d4a20bc3e28c2c863b11e4306845c854f14fc53e831d054d120624484810c4a117215fc0750a7e3c0c35d838505b61adc1e982fd07b2072c00682ff197629f4153c0a9018a0334564862508ba12040ccc50d0a1206a203ac2db070a003403a853b03321aec35b83d307b20bf40e582a704aa2e841ac8cbb01510a9e006800715860b6c1c280750a76066435b83d305fa0c1435d8581057e0a9a182c25d1e0e0c1215fc38505b60f4c1ec81cb001a168c15f8a7d063a170406680a8857f0b6c1c2830305fe08a478842a78a7620e203ac38505b600340038ac300ea04442a181990d761adc1e983d905fa072c15382bf06060bfc7838229164d2fa61a488da964f150c78888398c661b2a25cc9d507f61c7215fc1cb14fa0c7405480c502d10a9e17e82db001a2e8433f84b880eb00340038ac3057e2fa45e686b515d20e144f782db07a2039435b81771e063c4c29786e50d9e3c3c1538075077620e2574c25d0ce62c9a41cc83915d23a1c1f2893b125e306e2718df095d3306c2094839926a0f9478a4075870a27bc78782bf179a1ad437282db07a2039435b8f030a5e00340038ac317d205dc78982a701121b3c1978ae917420c0c17f80ed032601d478384b7047208a406780a9065a1a047328e15107139961a488ec9c2b0d2447488e311b623bc431889d1c2a3992153c45b10ee256c453895712a22554489896112be138c2cb8d7d18aa24a430a861f0c4e0d9c4ae82a711c2196474f834b177207747524f1396de2ba40c98422854f116c43b895b114e255c4a889551226238402e895f09c618742cb8d7d18aa24a430f8367025a257432c8b931d3e1f3c1538ea4857f0bf416d8f13060a08a415f800d14fa3c6c0e5831d06a60e1478b4f1f9142246416588da9e2f003c51d840a9e270afc00682fd14fa3c6c0e5831d01520d641e782db06a63c3c0038ac31e0e3c4c38e8f170c661b1a78bc3850bb60a647884f15911625ac4c3897f133632844cb4f13801a001c5618f070c960afc17e8a7d1e36072c18e80a906b20b6c1a9832f07ba0e144f78f131e2a3c5a789cf1312b53c5620987c10e9a3c542718f1d0d493c4e78a8f131e3b3c2430b88ee9e370b6c0068007158606944b4858900253c1e3358f069e273c4c78a4f17932e23b448f89351df6256a78acf1b11cd3c4e27186a5104620bc4e687c50826229c48989291e170d9c5b842bf85fa0e1416d800d000e2b0c15f8f0b00ea0c0c17f85f9045208bc3198f130026162425d8f15096e026c04c80cf03563c5c7884f1b9232260449789551e330d2477d4f17870a1adc28e840b18d60ef278aca811e220f3c0d281c504393c461928f109e2718fc788c45b0c250bf616d800d000e2b0c1c28089010a004c54085dd12d21b940e58ad5081632ec19582fd0c913c2e16d800d000e2b0c1c2825517422fcc04480130bba25a465d8f10857f0b6c006800715863c2c12a8ba117e602240388013057e25a4788c1cb01513c2e7858f0f801a001c56186e30b161c0c786c6750cda004a4f2c2db070a003400789e5147610141148bf301513c2e363800700ea0b6c006871d083e2a0404280cf060612dc27849ef84b627ba783c67300253c0e006800715860e140cc8f03002617746afc6e50d812d0647988dd0f4e22724f6cac1126912e618e84b8938723c430c899c89730d4c205419985b600340038ac3070a270c0cc825d0bae32ec25c844f002619ac4b48305039627b225cc5d704ba145c30285890cd6004a0ccc9c305b600340038ac31ce612e428b8589033225a400944b985b60e14006800708aa12ec25c84bd16c20c0c1178a7d034a0f3c36049c385b600340038ac3179a2fa41e886e31abe1624044817701da044408e8517087e12ec2278b61060608e412a832f16de2d044e188f311722614492899f1e12361c3be89b1102a1f224e1cf0711b6239c47786171e0a270c1ca4f079e0e3c2630c861d13013c1e78388a11d6222d2783cf070efa361c48c8eb113013c1e4d888151e0a) (ReplayFast.packedGroup 6 0x10ea00fc0b312b20d24151801f160a265463c8933132232a45a34b059ab6006c38a8989003e2414059895906920a8c4c686190cba2c1449989911cc218944be84e30d4a37a44174b05892e123433d80a7014a0ddc62c839b006a09e411582290772102437183d9160a1c0a00fc01f1322006c64689950e2a262405989590546134c05384d71cc21894535897d053a184c35e839907363a0407681031b2a22c2646cc8d1ab732a44c84c8d8166256400f893306922d1e4c6865915b502ce5a380b312660a8c63cc377014e3164563803518f232a463e829f1b2131e626984d704f208a41178c8c968f02cc00f8932842f0de45b240b387460a8c26980a709ae02cc35e8c788233044c1d040b38746006c38b89950da21c6c4c482a3132232a473086251e1225f42718d27120a0e6450e8e80803704644ac801b12660f941a480b31312165c7298e2e816704646ad80a5013a2ccc10b80b2803704644ac848d092a125c6ad88cf003624744ea88b103c21b2429783770d8e0a8c05380a518b20e6c5a38c6b12fa0ef46d6c62518c1356e3648d5b131204644ac83491b5a24cc2cb83e50a8622c4729cdc30f7627343f78dda9b5b006c48e8dad021e2b1a6d6c6c71b26356c4c4811912b222c40f7801b123a0ddc2978b4712f9356e08c89590036247405982071162356c4be85450d91356e29a8d5b03a62d1e1cc839b047203b45a34d5b8546134c05384d70d7a0ddc63cc37b053a323208ccd9913aa22c408c89330036247415180a7014a02744c48c3701b2296c1bc8a1d16ca3a0410c835f08550466717801b123a1b1c24a8497091a05045b689890232233c6c981e30036247436386c916da2624297861512fa017400f8597120a336c19f8c79101d04661bb8c2b158e316408c87d71a4308a451d47ab821e0e8200fcc59158e042c740401b9c5e007c364801b0f5614ec4c44cc7932232a44c647ab92660fdc1fa87ab00ba14fc4be47ab92660d9c29782a312ce221426984c709ae04b42cb899119523984312898d1e1225f412687ab05020a0c3098cc70b921d543ab87ef102a149c65585e91d6a17ac2558d5a8037006c4ac86c90a5e050400f83dd0546029c05286c70c2a34841c08383027a0efc140829f195218944c6897d049a017415787830a76202c4c485971b5a336a113c5cd044d348630a82a3028214bc05380a5091a0eec1dc813d05020014007829f195218944c6845512fa093402e82af0f0614ec729880b1312157c2cb8aa68f33053c3cc8b788f570eac52282ae8b8b08c414e401f9c5e007c4c48967098e14cc2e2897d0c3a01744c88ca9131a3484499836716e204b43d287a90f5626c4399875d16f22f4471e8d051dbe03e43a94d21803e26242e2897d132232a44c6805d0a6605042cb801b12b2348442c88570f0a202c5c98cdb1e370cbc7314eb181e21dba6c9c6251321348643f8c21132a29fc06c45c596c62642059c53b0b89007e00d8b6d12b1006e78b834912ce221426389911952263430c8d210da23ac432c8d931a6e2ddc00d801f15da02cc63f4d21932232a44c6824d0692125424b848d132a34841f080d91a2a28c44678eff1c5f27544584d21932232a44c68f17003709341a48967110a104c3de87bf13621dfc1c68395172635041b5836d1622006c39186851a4132a630f8e2e8fd30d2420987c10e9a1efc3bf87bd102a26c43dd8a1712ce2214263824d172632a41c683950d5e2b8c1b5836d003617a42ca872d0cb61fa278bc34905460e8c1f289911cc2187c77d898c93930a044e44f1587ca3812789c24507293c3e371894712ce22142638369194e2bc44ee83e10dba0f240128413082a0354184439f86f2029c052849707a60f541728b0504560e7a5cbc26f172d3b861318ee094333c3c50e8a6f14313c3e50e83a114de099c3eb4ef786de3bda781c76f1c453bf608e8ac69d03096c13687d69cc3134c05384d70c162ebc2ed829c9c7b09341574a7589a60274268853f08fe29d4226806e8543134c05384d70d7a0ddc1bd860b054138be26984d7174536c61b383e5074d36461de80dd0fad2b6e57b8a7193b22baa50cc11f0fad1a261b9812507550d860f789da86ab0d5450c8361001a26444af87170d110d8650c8355081e1b8c1c28a710e0616344c883610bba0b8c324832b07a515562eb855494e31b8c347899114e11a3e38a85850e010cae195868e94e3103c6c883610cd20e1437185dd0d82192c03a840f14de2b6c703899d1216248c72a89991306094426e8617088229c26c8c0750dc60e142508ef90b1a1c54381864b0cde12ec56d86c10a2e1b0c2a18d9095b729bc0c28e0709ee103c4ce898f1126242c4918e551332260c12885970c2e138c29886a5192a208c4178825105a1fbc3c988151016149c17885ef19b606b422181f101050d8603a86e3070a004c0bd857b07b21c0c11882df06c219ea50cc35513410d8612c862d06c11a266d88a811d25155612c8a1886ab0d542ed828f0c4e183c3068baf070a003c34486e30d961b0477e8a3b064a1552558cac908b51a2614785db0c4e183c34489690d9525c67408291015125a62a2845a8d130d5423dc71d1b990d5631386cb0bb60a3c307860d175e0e14006845b08f60d545588adb04560d744b845558bb60e1435b87030aaa163400982e312d2))))) (q (q (q (ReplayFast.packedGroup 6 0x525e1c64b0cc2316c1328906975f1aec325860092e3112c7628ef08037006c4b84a73803629ca5d6c01b1e192dbe00d8f0680eb006c03a4a59803629625a3c01b1d252cbe00d8c5e8713006c1c441c980360722583c01b1cd12be600d8db695ab006c6b241ab803606aa555c01b15f12a9600d8c968013006c004401180360042540c01b184929f600d8bc294f7006c5b7467f803619fa1a9c01b06a5004e00d801294eb006c5f14a2d80362eb250cc01b14f9283e00d8aaa9407006c59749c7803629ea4e2c01b160d26f600d89bc83ff006c0ff4215803608524cac01b1549264600d8ad4931b006c54049898036280a054c01b015107ee00d81fa92fb27141c64967833e06a42ac818288a3046c228851e92b3006c5e28bc3001233224a3c58b014a0b7445e4933887e147a48ec0290a3d24160558c7e806f145c01b851891d7145c28c8a971ac122c606380cd05852226313861f11dd2216478884f9c0e260a41cce2d13391fa6313862511cd1f5e3cd838c8e83074c750473d8092183a26bc6190bd1134e3718cc2894b24ec2c588c0892f14fc55d43af8b6212942da40a791ae16242bc8cec814b162c2bb8587119d02761bf83bc803702744ca801b13121c54053401b80362644052839f116102964c88741126614cc09680a4873f189c51340a5873e25644c8874112660f9400d84d309ae37e4140848d014a0ebc4a3448d8b2e1cf21cfc09d132a1c5c053c01b1b9a2642052c933013a123468a89950036029c0528959081636c448e8d6b092e0e7c38147d18e2e1bfa396c7150d91125e1bc801b092e12346b5839904d219ea2e0c2431c2507c60f885a9869a106a263c4e919ad0b0639687d0854308145f5411984ce046204ec991013a256400d84d70c4e134c3058dcd0e3626243a089330da21b2c654898d0cb217246fc828112ce2214263859705421bb42b385610a8614fc50c88b112fa2474096861709c60d9c1d58d470f4a1a0c40a87490fc63ad42f484fb0b550a8600d809d12b2189c26b84d30c16373438d89890b2e1d0449986d10d9614bc35e86b50b9237e41478967110a029c24b883f1092285c4058b9b196a0c5c1ee83f707de1a0c4a382a107a62474172836706ae20c421184f903a630a42da42a18036125c6b5815f9ade0f4a04ec6d1013a263432c86ef10961f140af89050686170457b893282bf16a400d85c1126602744c6865909a6135c6b589470dae20e204ec40f0dd6006c04e862d0b8216a43eb82691d221b2c15082c102be390c03842a1803618b413482a10731006e00d88ea8faf16a43f4898d003623ac134862d073a1af41bd837d15f61f5a3f4c7e9128e1b5c2e08933003623ac26984d70cb220e6377883f139a26446fc82811ded1fa677a85a88c4714fc6a945e38e3a38422d4c5a907ca188a2d4c91d003623ac2d489910e8224cc4ed8a370cb20a042f1898c8b5316a448e4741803623ac14a8627175d16a62d486238b8224ca2f1c623175d170600d88eb09a6135c4c882951bf116a60e986d10b5226242e086f10abe14ec5ec45c18da220fc42589cd142e1f143d088e50e1e2bdc5be89bf062a0d342e045a98b522394140801b11d6134c26b8df9132117060128967110a131c20a88ff11ca034c0d68221138d15b611083aa89c3138435244d58cbe15b437a44958cc21bba154c0770e810a261028422840f3bcc1ca401f927e0a2200dc01b003e247410389330552265438b8f1712b10aa610389331322007c48e8367195226343688d36840f081c15182a912fa364c53a42a9892a165c10388b10a660aa400f891d0036259c44284c70c3a138c268899112b232a438b898d132a093436885610ace19646a386850d061f2c26a880f105e21642da8cc117ad135602e8533110a131c39a878505960d2c39f812b1a3113460f783491906336a24ac2a9131214ec00d89890e2a265438d89590692157c26884d50b82074c20d87bd13ae2bac32c8cc68553125400d84d109aa0aa42f189890e2a1c6c4ca8959069228b40e9853b1071178e66382071162165c29982a9003e247426b8619049a178c4ca86d11c8a1bb46f3884b108a138c4c88785102e25f43128ca28bc7081c45885970a66006c38b8959069207bc64185b08553007c48e82071162125400d8d5b131a19644ca87150e2e26244ac853303de165c2d88803101e1ebc50b87c50f423c3c2c582a8840f150c10342a98c9619643818994840f125400f891d00360a8c44480a7014a027424b8207132a1c5438b86cb1312256430a8d5b0b2e0d244c6824d0fd20f741f080d90dc60dfc6b883d307720eec6b7884f05023b0c091810d0c4a1824154897d0d821fbc298830589ee149a103c01f123a1bac24a801b09a213542f189590e3a0d2410383050abe2c0442587c50f0a30b467483dd01b20dfc1dc82811a82331a2f1c01f123a125400d871b131238a436581231ab6263412686150b2e19645758991107e211431287ef102e25f42f485310d5a149a24accc7003e24742468495092e233c2f1899512ce22142638619049a19644f78a0f08f20e322f1c48d092a125c467801f123a006c38a8717131225640f4834908361ef43df89b10efe2644654898d0c3209344f08d410fd20e34499828107ba178a514c1170a86289c6bc8a29160b097c13980b38a02) (ReplayFast.packedGroup 6 0x1bec11346f990b2215c3d0880b07262a9c0c58cda8c13215436e8597194e32f4610870d07ba1a0c1dd83b90c1204e414c86b70df1215635f838307021be601b88008c131b2c31289550a6221e443b895112ae0eec1dc8123027204ec14d82990c12200405486c1022a02ac03184f702d2149c0e987ef10063daa113c3690dba138c126887712a2255c2af85770b0e1be45538a4d1872200c40788070d021a1434185d90f5e285c3d087730c92184c6538393058e0a0407980fb0796089c39181711d0a3ddc39f45f792aa25742c58dc5087e314447d88551ed10636365862512aa14c4710895d049a165c30a86c9076a23142fb86fb031a215633a866d187213fc6b145f7918a1b8c1bf824d031a17dc381418d89c623ec670865d0d4a20bc416879310160bc4553818d19b517de2bb8587187220f45e28de507b2101c2808b02860b257c10dc9d50e3a289c10d88db0b2e17dc3f48531060a036436e83e106d2308442c88570f66202c1e48cdb154e05ac0e981e90abe3d5445d43058a86165c51386150fd2138c64a85311112218c47188e906fe1b8c1da88bb03d2336c401880f100a1fbc50b87c5102a04c41ee83b90776182409183050d8104c63898711082e1a0c35386a90db61a4c1a685270bce17a42208243147e04c474245f791e2086e2a18a270c2a086c2fb8c7b17d2165c29884e315a63db442b885510161d3466d86a503d2192c7b488be95a7289c63d84e30a62388449086150dc60ed445f81e919b620243a68dc10d4a1a04325865d11ea3a8c2bb8587187617647a745f78bee3cd239dc24d189d17de2a1821b0a860ed47108a270c4a165c371837f08b60d2439d824d0bee07a420d89050f7e0f743bf83b9050235022fbc24d0692165c30a885f119a231c46585310bee0f741dc83bb050218240918d410d821dec27b8a0c8e77260446985310e751f261dc83bb07aa182409c813b13f606022fbc5310692165c50f8a2b0d021dfc4db88171a820a0430986bb0bb202943e443b586fe39c43718a270c4a3884088858b1b8a2b4c28c8ab91d463d2c27f84bb1e2211541da87610011086e4918f35144e17dc31586151ef6086a482c4150f761ef450b89b115c60e3210dc5970692224c4b9898f15c223540f48f3f08362a6c5aa88590f7a03b402689b102d2250c1a3838d043624145714f7b86fe39c4371811115a601ac7a98405015117de51386330bee3cd27b4c1111ed117de2fb8f7a8e77138c0f4873a9ef7260c2cb853111aa07a479f8f7a8bef1b8c2c58dc50bee1c0a60dc34918353dee4078cda9ef3379428c8c8d8aee32327bbc05b08ed3dd64258f738f8a1e844394f71848a2a6460e4f6f8d021c4a7b6cc7312213cfe3d087c5112625cc4c7887383ca0d1e79f836d10e5079619a81e5082a0d1c20d4f6b875e269c51f4f4b86fe05940b18f4b018602a27b4c58b1ecf2fc438140b9817216d214fc37f053d3d9668a89949e6f3cdc6444f6384aa0aec1a8835901513d8612b826700293d7e081811300293d760868f5c9eb33d5c7ac4f5d820200527adc25704ce20027acc1f70151218621d88609eaf01a410181609eab04440d14f3386763cca7a9c37f07a60ee47a8c3211d853d3e16e86489e9310c421985970a490a7e7a4829e9e9b00fc021852a9e9710141df832107a52ece0058179176602a27a4c3c104620f4a7a3c57b03450a7e1e083d306420a7a7a2c26d00293d0e19d89069e830cec20d4e8d8ba625720f3c1e71d190d1e1a38c7e83cb075c0f2872a9e7f1dbc1034c438996310a741ca170fde10c47414207840e0e3279ec5770b0e14146f286c1093e002400980110879253e639894e83bf077c2094f3b813207140b0802b00e53ce637186fe85fb183c30885d905f91cbe42c88510f4220543974f3794be2bc279acd0301b13cce20987bb0f7a285c4d88ae313d13cc61c689b7108a38fa797c3e11e5b31d46694f2b9d421f0a6f7c3490835344663988590f8a1ecc64483c903a63442681c3e11bde31ca06bcd0301ad3ca61ce82671ce5379636f8de49d6b176c75a4d6b801e35aa793c10b023e3322787c58714b300240098f0e803f010400f4959893e25623efc4530fbd198e14a8a588103198c04082f085870a5452c82c29e4b114c13886049e47083c0fe80a89e43146c78bc02d1ce53c3e008881087c70f8c19c84129e1b002400880130fcd3c1e2bc8de89e0719b41c44ef38c3e3602238c4e308e137162c58dc49d6b0a643074e93969237a2184c06302d101ae0358e9283bf077c1844e93840605a2510ca210ddd37061a48dc09d231b7c3708de89a3326c468c45c18b820e320e4c1c900923ab26ecc6bd052a183c7368dd89d03161c73440a7814a029a735c1a3034e070c05f821c9bb30e0c6ec4e698022002400980149cc319d45d6801100121f9a721c00904e938be6fe8f029bd3114c2278db7893e36c60088013086d364e008801300121fda228c58908a136464f7838c9ad70a6451d4d6580261f626b0c04700920efa6adcad51549346662f838c99af19b43bc4c79887e31e2663c43f08ed32a6114829c99470d0c3584c978cde30e2646c5871871320e2bf88ea98f3157c28f4ac5958a0ac2328c1ef0ca2105262fcbab176e2362284c6bb0a121812612c51f0bee1bf25f1c64b0cc239ac62d4bd9870e)) (q (ReplayFast.packedGroup 6 0x192c2f745638a0213fc35b86bf0b16161c4f488fb107a219a26fc6bb139a285c472871305021a0418e4033887e377401c803312aa2c6c62888fa88a317747bd440b8aee219a1d3cef50f91013e2a1804f172903be38e8a4e80f301d435f86b709fe140421d83d308a20b74004404f8036013c46e83e50a8601e446d84a501b23cb445d84170d7e37aa03cc59711ba0f9443188e311d201e445d81e919a628dc3dd87bd0f86273450b89b1101635b45608713026604d436c86db062a2df44df8221004a1c9c5fb87e30ad2137c2d9407991ba0d9c1f281110b1601e406c86dd1a2101e620b84ff0d6e162c6e288dd06ce158c38188d909761de44d18c9d1a321ef2027c543003603bc02780d90f9201e41d38f2d117e045c54f83a1143a09b43f543a798e63cb442c88bd0f8a326a03cc0d9082e1afc27f8deb1eda21643e28c9b11ea338c7b4404f894a243c43589151236165c1f2840b1efe22fc3dd87c10f8607a44e68a1710162b8c5608713074e0ea436c86db0d0a0d241418133026a30a42d985691b8e1f8c3938079009d102e25286e3082e37142c585630d761afc27f870318ee0c9425d867b12461d8432183d90396102c19385ad87d63c42252c1171de903be2a1801b01de129406c83e5054a3b42252c4a506ce0f9460e85ad128e07a46698a37054a1eec3de8041050a203c42c89cd136235b44df838d13c203b411c89c50a32157c2cb87110b6616c436c86db026a14c4614896312e62bf44b749c58dc61afc27f850110ce0b744e28def0e06330c7304def89fe161c37d85091e19251e1f28597069223545158f7d128e146401b81050fd5251e5158f7d0dc602944a385d91bca19b432483870d021fac50f8ddd119528ae37186bf09fe1404433894705ba1c0c33a88ce90cf0f4c7a383d88b5b0d9c1f28c1d117a07a42cb8905121608e462f857b95fa116c7bb44a58dc60d9c1f284171b8a162c27f843f0e06192c25d8563183a12922b1cdc50dc6162c38184bb082e13fc2bd866d093d129643388fd1206308c1a48c9d18be242430c85ef103a205c3e288270b5a28aa077c5430036165c25283dd0f923bb446081e91bde1ef43e087c30e9a202c1a489b103d21f243718931125621bc1a38c7f09d216cc2af85630ad21c0c3f1864b01dd3bb63718871082e37142c5857b0d7e13fc3818eed0ec22a7625d867a894b165c438838b0dd63ccc47b8939153a23042528111082e3da42bd8bf109fe19d47814a9d8b2e07a454e457b882e3da403a857b09fe10ec33a866d00113e063dd8a1713d93dfe45f81e917d210627bec5db1ef52a76799890511ee08e41268a9d126d3dee1c28a109eef187c2e98b5f18aa19a462d4f63891a23fa7abcdc70e121c3a7aac7130e221b6c6e34cad995a10627a5c9d71b393d1e0e581809e7f08ac40649d3870e274a79ac3e5054a21645cd4ed190b231ca612c625167915ee3718101070e05e46b883d905ba0b5c612819f034602242bd80109d870e1c0bc8ebd002102ee6ae83a6809f013c05d4b4196821052740cef501b139de12f82730fed39562bb8e809bc7165c0f38a170fde27344d48ac115c61c4c5538135074e0c542b487089b97165c6e0c3491b96336a6d1c39b07421af435c8b5f0d861c0262bc37918ad2f5e2718bd69a5321fc42c87c51b45215612f8854985f37a428e445980661152160c2c108b130766178c1c984b07142054b8b82f63d1a5afc60f0c1608a46944ad384e60052545c3791421280642c887e817319b400880090fb102d605a80b8938f0e9c1d481330ea525f634082810c212216139825f0fc12156139880c8f930f941f08926851b39cc01c851a831b0b5c761401b8a86063400d83770c120a3415a460980da01940228117073a095c13480b31ce50ad608b8165073a3afc02382571cee10dc28d428d8206055e09c8164803706342a1801b0263353c4af401b8a8606346a789991246063404e85431c5a006c032806900da289c15a82b9026204e409d8157015239cc14886bb0d7e3b4421d4131951621541de401b831a1f2400d818d013a150c15189d50e3a182409c813b0b2e04c444288d50fee138c0f4828d165216d47b183dd101e39545af41319c5a289c30a899d0c1204e409d859702460a8c08a816903a6224c4b9898f110a138c66d8c951006203c40287ef142e1f1440a852718e604c427b80d907ba14641bf86e316060f52304c1651516080e08281150fed006e0c68543040601b40348065013a38b451381110c1239cc15a82b902721aec35f843b00363b4242ac3830fed080e0c682030f93381c37cc5311305080e2a1818d013a27540888609128605a4091871d0406105c05484f7052203642cb8a0118e51826088816502c63d5c03289c70d7e356428d45f7822a200220bc111171510261a18416813b011c024809f0142358404e8408876b2fc4612418d843617940c685430d960ed43128998876b0634476895b123e150c36586151116261c4bf89991c42265c1268c4f12921b8c1da85f707ba30b43dd87bd142e26c440a838d19561abc1b5836d15c617ac2ce8e848bef0dfc3e443058d561a9c4be42278246378c739418d8bca063410dc71d13a9063610d891311c2150c36486cb0c2a165c1828e210c4a25744aa845b049a14c40c6893d06d217dc46286f90c12) (ReplayFast.packedGroup 6 0x151c1a48899132625dc44b83dd07c20f9406c893b06fe0ee46f783bb05020a6c14c899f027604e46a081ff103e02a43be877f00c626c43df816910e6043446b4ec3885e10d42f3410798b22b1c136825b020d07d679a893083631b4441f884b142e1f143878b9b0826105434281b1069a07d266ac3490da2104c3dd87bd0f7e285c4eb877f0e1e2bac340864b0cb21a4445a8c8f8c3e174c66a8c5a829307ac68380570f7e1d643bf8c8f02913ace76186e5002139ae3308ada9a3b0ddc62c8ac71a3a097c12d8229133a242c1dc83dd1c2933fe67f88d3121201d473e8ac69cc30d2419a8c2d08360fa40fa4e4f869238fc1228edd1095380e7018bce9c8f01a40b44d9b8686366a707c5471a9d37be2a38e209bd734944c14de18e2a2cca6e2c5470e5a35b671089a08f5709843d54969852a189c6a789691bf20bf40738dd9147535863138d4f12d226225dfc49d0dca2efa6aac7fb0532248a507c8bb04ce1faa442c269110908466b08a0f00d208440b44d0f8492346c66e82ad05de0b4c01e8d0e959b2b34130825704ce1f6a566c8d904da096c3f04763939a285c77b87630e1d140e12f8acc81d705e47358e8b01d6022435b85031d85348e5258cda9813202c662430b86160c3c60449ff93fe2b8a68cc3dd07ca0f8449a8c8981b20ddc3718c111a320f4a2c6c58d1911346656380df18b2027401a822b199134463ac8eb29a13355467b40198032020a60ac7010dc630525ddc62d0ce22eea60ec2651839338e12b8267102133466848a6f19a12f8e5f1895e995b197c6e34c9b8cea30e264bcdc7196932263378702985f0b2c4aa4c1d8c5a19c46914bf786460f522bdc62d0af52dfe371870096cf011c14f4b3b81620542582cdcd13412a7e4768dcd133128de0968f628d0f1f0c40587bb142e0ebc34385b090431a9c36d85eb0bd2196c41049c5939a3c2a4acc66d05ba0c024a3c6e312870dfc74a83d491931b8c40c807506fe2f141ea817b12b122c60ad88d490eb090c6ab484d8c4e0a5415e40cd86d20332419c5d50c0120662c687df8cea1c0a17bc6e300ea1c0c33a866d14b205ec0d2808705ee2324408474f8dc61c0c33a866d14b205ec5c581a7010a0bdc10e81c507a11cbe3dd8a1715c51be63aa8759142e1efc4038cac8d0f37d42b887ff0e521b64388870f0b361a1c1eb4609895212bc2f745f78d6e1b9c3728c2e8bbb112c5c28b050a350a3e31385db051d13d602d875285c31af41ce4007800e0b8200dc01b0066121e1cf899883af075c103410386fa040c1ce42e18c5a1d3a15ace4f13cd006e00d803304370e7c4af41f789fe378204dc66d05ba2c6c18083590119006e10d8033003607dc2a1839f09ea026c4918117056a1afc71682e0856b045c30482b50a020e741348f2883ef00cc00d8543073e13d404d893907ca0d9c0fb841703d2334c51b87bb0f7a1f0c02089cd142e26c44058d6d0b2e2b0409986d90db624144df822101f61be450b84a51d060ebc4dd4417873e23520fbc5430222105c2c584870a022fd409f81f70345121e2a18111082e162c55481630d761afc280804500ca074c7ac8a2710c2105414582b9046e1eec16382df0f5e2b9406c409b8a8601b43188b7f090e112404d41df87ca3d8c09a859703bd081e39f872b10ea081a2e2c55f0b65077e0f481de89eb20cc36541df99a628dc3dd87c3142e202c560871303ce1b6418a8f6a819b1f143d087b303bd026e27a809b019a391c45845ad8c2e179a2bdc5d50cd218020efc6dd1912077c578454b95e2213463944a5899e1334389428f851e183a0b2c943027e0592228c3511db100ce019854b123e045c4ad88ed003624d42a184a51292158c483833b08a2265c64d82490f761efc4e6877f15b2048c59d81648ac72a7c1d08a1d1e89152e019895b11da006c49a83e5111625ac4c3856313361b4479a82a5109621645758b010e1e18dc257854b0fc61f9425cc347136e12e22b1c0330036266449a88ed12b639942b1890707ca15ec77d89968af719c430f85d31eee2b4422d456386ce0f9460e44519c422662019c54300662e52118c6590c321bb440c84fc809f277c4df4033809e150c11880331226045c4af8e21144e1894170c28d074100ce118804f11c2006c494854305c20fbc49e84511efa00cc08285f680671b8c7be856312ba146428d8f790aee161c0198c388ac71f7c2e9880109bf0e1c3604451809e257a170c8e11252257c17080ed020a04544008f7d127a308442c87a113c20e544ae82390af50b86470895f0a32146c7bc85dd0aee161c21f895d1872093430c8033127a1cbc610403388a20e1c019880084631afc027823116ce244a118c5010d6e1afc35d804f003624a42a184df07ba0fbc49e82e1022a142c400895f07a61c0c19282310b590b8649483ef127a0f7427f86b70d7e257c170851f0e0612ec3b08c3885c324a41b384ff0d6e1afc35d88e10abe161c2b18c390f3e202c2d989550c4a0f4c32382e10b8a18322d9c5970a622a9a26fc01b09fe013c2cb88e1125216cc076850d128e25745bc879709be257a4a3c95f0c3e2a843348c968b67006c027859711c224a42a185dd12ba16cc49e8c2110b21e844f045dd92be293c30f8f7708b6112c70786fb0a3d16ce1b3824d12be186426f87971026158c28f8ea3087e))) (q (q (ReplayFast.packedGroup 6 0x289c5f4861518f61964368891b122a21ac72d86ef16ee3284341870b107e136c27383dd07c21fbc706891109f20dfc1dd81230a5a119c29342f7849a2e020efc547003502ce01980b2819b0d9c3688797107e2df470c8aeb04722eba059c0cd01663e0c44e40cd8166227445082f71172033445a83a7114614fc22d88b70e0e3aa4559889e819b216c45488af0a5e14ec459853f115a0e9c45183e51ec604cc30b81df114a31cc2a5885904a603320efc85b115222bc297853b116614fc45683a71146077c44d845b116e0a3c1ed84e30b160f942cb840f15f21d3c325889f1a8a0d0c34089d1050237e21d3c53f08b62dcc45b8627052a37e417e80e71cda204217bc0b3113a1bac29d840f08f622da059c8a105ee312445c83a7116a02cc45183e51e3102ce05983a79c4222da059c3a711660a8c45a8bc1116e0d2462788a506fe02cc2c385770b16296444d8de503d2142c20d8cd10b2e227c7808904816722d41518bc1116e313c45286e306fe18641a483a7116622bc454885b192622b431286a111361c0c1928d0d17520f6c28f8519089a02ca350c1e91ee6106c54d881d0f7a03b44d8851f071a10fc3504c93989e22943718619069222cc27187030c961a94640c82f104a1e8464043a78e2a15fc1d340198c3a0d243688661048a349c727879109b600625c0c6d10c3234dc32c86af17022baa624c6eb05ee103c6248f85172931266248cd5116d312645082f705460f741f088a506fe0ee41dd8281189222d4710818d81ca0632624c3490cb2350450fcc9315d51cf639e8daa87b7042408d881085ef228417b8c4911720a8c29f845b07b614ec45985970a7e22b422d8349143e22dc34085d30c3e182a1edc40f07ba0f841f288a511460dfc371809d07720eec07283db1b563d42624c8a105ee103c3758c489a33114c13a4c498a761c7462442f785462f0429d88b3116a152c45285970a7e22b42978d19117234a46e08f3303a607a444f889b0b160bda694c3dd07ca251c4514d198da2306a668c7bd102a1864124865d19a2367c2f74d0b975a1c0a668c7c10e9a1efc3bf8619069209246858d9b055622b45c3c68105020faa1d3c7010e0a1adc60c84bb0a2d03ae07580658b1215e4759403399a2103c01983a70036150c08b8de1113223cc5c38e2d00c90e9e207801b0dd6150c20783a71ac238b447843a7874e150c08b839f112a2e1c032c51900ca05a42de8b3280cb01b40328e72874f045c2a183a711e1089e1f288dd073e24e2019ccd1081e0a8c11380330a86045c6f089a11bde0e9e65b89d5074e0e6a685c65d04921ef43df87c1102a1dfc3a685ef056611b435243a998223b32113c2a319a2103c0198cd1022e1bac2a18f7f081e089c6b08939112a0f946bc8d0b069209cc12f890b08261fdc33087bd1cea27ca1d3c6bf0a32146c73985bd1a31089e08b83a70a860d246948e2515ee26743dd8cb7139a0e6c1b286bf044e0ea2694c931125621bc49b8939196e32844974d19805a05a2668cf7f1a3222747c18d19113a14bc29d853f116622b42cb8cd1113607a469488a51b47348c6394d2994b63bd40858ce29a33228c1f288af1152216c69488b9116e0d246d186cb0e5a189445988ad1f0e226c0f484190f761f0c4058d189f0f04742c585190d7e0e6a6d1cd29117222dc45182a307ca14bc29d853f1166116c45685971b8207a444d811d0b16368a694c8a307ca3e1469488b29f0b228c29d88b71c42389445a4f839a9e22da7bfc5e5116e0ddc6b5839b1ed7047c08588109eaf14ec3964f3f82f21fda6aec9cd142e35745b84c89881e0f741f08c8898230f741f287c918220de43718a5b1dea0f4c01a80df1e7d3cee0048013199135865178def0e3906ce6b0847a835b06b466086ab075102ee50b89cd0d0a0a1405d409b942e27340db81b315c60ea2017cb1b005e026a6f1c0ed171534662988de28b33103c68c44d18a6e1342135c5330b31006601e8018800f09ac0034bd78c3a2f5a662ccc51ed538e62528f56986714cc71c459982561662056c3f51865026e249809a803302b400c45cb886a172a0e6c1cd1e7535ae1c08d6a9887010c6214ddd8a8237724b8c62b12e12ba62eb8ae89cab15fc72a47d18dc61f4278ec45f1e39116625e845899fb0ddc67e4f7d80d20aea7bdc36d071d16a61b585a89ef307ac1a68418962b0d0c58a8e3e9c07198479442e18c5a09a45e78e0305c22bea7b4cd4f13053d664e68a17075a1c3c14086811bf10c2e332830a83af1b4432c8aeb107e285c65f884b112625cc49c83e50363075c0d84f4792d226727a2cd4f13393cb62a28aac8b532bb47098cf50b510ce66a789a083af1f143d08413082a0d3419c81d69c1f228470789228617276c0ed830a9e53268456d89389e23293c4784f038dc63ce4730866d0e0215d43bc4efb993a1c14370866f1b25359600880091ac902e64808bad01713bb64e68c1301b139862c186750e09319e33a8c669c2b0f743e486e306f230441e987010dfe3be42ac864318cd2a461a487c50f0a3dcc730805b172516162c28b7e83eb13340fa430b825a0f943688e1515220c2c1a0883f0e5627343bb8b71075a0dc41434edd98de1efa0c6c37f07723d4c1e886e5031a35ba768c099027d33d60ed8cf498df1d643bf8c6e989b316c626860c90e7) (ReplayFast.packedGroup 6 0x4dc47984f512760ea409681891baa266a0d9ca6f0365062629d8338826f041c4c280330a6a249402e84f512760f94096852d1336062424681368a5b261409683e500ba14d429d83490a42074c0f088d7023a16040d484590a3d1486688815089eb041c492803302820ddc1cd8399143a047c7678c6c86170cec5aa41b3943a047c40f410786162484019810711de13d44cb859703663a1c70241b3820e23bc20781b3133913d629d8f44820f2604019805d0a6a1b4427a899703de165c0c48e05126e0f74509812302a22e443ac833b100e24244f5810689eb2604019805d0a6a14ec27a88d3023a160428f84591dfa24dc743812d19622c7a27ac1e109ea24dc743812d163d13d629d86cb0c2a0d2476e8a0889b701d41d644b9806e3942200c5b51b1211d21d6c581146a0d8628b8037021210da185c401075a00cc22d830b0912103c01986590e3a373449c83611331122647688dd08f7165c78a430b8da211ec185890f12460f940968f59107e1d7a185c53b1a9e224c4c789390cb20c2c4ed890b03c2098471888d488f714ec46d88e910c62374185897513b6078445d8e371c621404566446787ca04b46ea4401875a1004473815b130510061d68033080214d4233847b0a6a103c32c871d15d6373442488ed101607bc74d447b92463bf446a446788ce056c6de88ec88cf36f44cc4401828210044b488db06ee35ac1cd811f02161f82200c14111e2248c5b983770736047c08587f6875b10044c18919075a389449743ad86ee00cc0a08d6b075a25fc2998dbd16ca232a1d6c8830a760eb423d88ca880300cc20084670da2306c712893488cf0eb429d8e2508ce243c46082391c6110062008489122a3bf4463448980660e8c02e848908ce08fc48d886b0c360a8c3688be90cb232845bb8aeb09ce212c02a8ac2891300cc0a08377091208e468f811f0216047463687eb05322352244c467006511ee08e8581146a347c28f85011b51119e32c8a1f1b0d100601983ad8cb229c4504432b923e3bf446843098b2e381215fc3e50f4d077e08e83a083130f940968c32826704b44e68d5d12fa0eb2066cc4f01b102ce3688f731096216457586f114461c3c257863709721f8a02fc039086d01561f382be8067103c05981df00be38b402f840f006602cc0ef83090036062402a88dd11e20f94527861f0ba61c5447986d1019a30c44e68a1708b623945c3870e80ab103c184801b03be0cac38a8467149e263c4b9893913060f941a48af70c3a1eec3df89cd0efe239447f8133026a01541598239048a242c33889b9137a3a44302432b881e0c2400d81df06920cac315844b0802268449d8a4f0ba62bf4550823908f615cc2be85bb19da1224335863f005609d4114860c88f7147c0768a9915ed10061a485a508f625c432581f515d6277c200447b8abe11ec57b89d916010cae207801b065637bc4d0432b881e006c2d2845b03ea0a9630f85d318aa182c5af863f18b507d60fa86d10692224c4b989391e520f9479a8af70c9e197c152859d0f7a1f8c394884b13621ffc37883470add0626184840f0036077c5138dc51bde23c4449898f12e606242af858116023dd446a418991e225cc4c786d1081e027400d85a509b627946168b150d061eec3de890b0f5e285c4d889d706562e6c57586f101b2167432f836913ba0f240c487e489b70f741f080d9074e3d4a233c71516710cae4f9837f074e13d426d868b0656191c23383ba89eb27cc1bf83a709b61aec27a866b1e9d13d627f8de90a3e045421d8ae90025136e28b85f30d810e9e35b86e50dce0c566f485168613103c00d8def124503f636883e515ee1eec3df8a170efe1c3c3408adb0c961a44647405f81fa02cc207801b00be37844cf40fd80be02cc207801b03be03f41cf872d134103f601980b3074e017c07e4211942e0c5a101c57f0e2a07dc5848bf1152e335c4dc41d79346297c5be405580aa13d20d8c7150afe2dfa07ec40f003616944ea8a270e2a18544c98977112e23cc4d08cb710e626141a4824d08262a443de87bf10b226c43bf838d072a2e4c155836b06da2b8c588805500b60c5407e859f040d017e05981b1073e267401980b3074e103c00d81b1073e16940eb80b3073e103c00d865915d6211440b8773107e285c4b9898f11260a8c0ef8f2d0d96260c30a805f07ba0f8459480d906fe080c108422788b206820ffc0ed126506c601980b3074e103c0ef81b111de26744c5896f111e103c00d85a5069207fc49b8e871e6a0a9457b8adb13ca212c3de86370cbe2c042ce89b1044d07fe4c5896f111e103c00d85a503fe279461686830f761ef450b89b113ae2e6c5758b010b3a197c113c7e3068e1f920ffc89107ba0f8406c837f07760ee409d813905320a6c0ff87e6836300cc05983a7081e006c2d281df061223a443188e312ea23c4575883f1096211450b8773102e136c11381b089b7238c43188e910ca103c00d8cb7144e239c30a805f07ba0f8446f837f07760ee409d813905320a6c0ff87e080bf1b445cd870f1942167c2ce86850d2e0d3471c872b08821ce4782825300be11cc290847686130bdc1d341ff83fe02a408a830888f721bc49581f50da2157c2c086f11eea2302233c6bb0d6e01e458643a79242103c00d83a71bc224921d3ce0f11b60e9c712890e874f)) (q (ReplayFast.packedGroup 6 0xafe63a8cea84770f8411d40fd88b603f40fa8489047626641f28547125d07d630f85d30c162d7c69586010c0628e41c2863f0d82041e3738de881fb116c29786d101fa1a5c0fa82bf0476187c2e9860b0d021c3c42c87c50f4233ac19a8415111625ac0838cf4857f0c24476423b861226620fac45b07ba082c07fc8f11332151c4c140fd88b603f430f85d31d6a182c34080ff08f6079636881e11436105207fc37f0a5e1b441ee823b03ca07bc0fa82bf10d6246c48c88db00ba165c65a885910ae1cd44058e4102a216d407680d30246139463f875101fe005c56787fa83eb14bc45f88bb18ae284c0fa88bc847706141d3823a83eb048c0fa43a78da2165c65a8a4b1bf503f61d380fd0a5e31a41d6447b861207921d6c4150f761efc3ac877f164e23b44bf891f00ba315c7a18d3281fb03f41d3c923057f0dfc5b240fd87ba14bc2ef82bf117e22ec67f833b01f90afe1ee8dbd047503f607e81231426248a11dc91f11da284c62b8123120e07d619d80fd98d2106c5c887bd00ba275c4bf8d9d119502ce1478c55101a1b9411d401980f214ec71680fd0a7601e4019801901b238841b483e10da202cc0c288f112e6224c6168c4f0f761ef411e824b0f5e285c4d883c9173627740db855101e21c9200cc53b00f203f400c8e210b4a07d447840198a76388400c420b8ba6187c39e40198a76006458a80b30b020e9c44a890b00ea26441d68085041614040d4811b087502ce478898f12e6224c05988d4803310141bf853b00660fa41f382bf030a16041d3847b11e2260c4c78019121511ee1ee8b6706991016478861d13050afe1ee88f1131e25cc44988d5069203dc50481490f7a31fc4d8834681fb14ec03c8e2d01f908ee28084de81fb14ec03c80330476036415f840507c214ec36880fd11ba23c430f85d30ec61eec57b8c99068622ec26d88d881fb0f8407e847a89b709bc71840fd8692104c3df87c10efe1d341b080fd125d0d861a485d30c3e017430e83611b0d11ee1f0893906de0d244e742bf847603641f0853b00f200cc0a082bf1232236c5f4805d0c3a104c49187bf0f82187c2e9877f0e9a3c7c1b0c2b104720a0462642bf80f2388406c82bf1a62242a15fc3e105da0d8211dc07900660afc29d84050a7611ec30f85d309b608ec46c88dd068639aa11dc53b0c3e174c26d8349047603f447b44db86f209bc5cb86030a1a14541d386c08477198458a834907ca24bc498886f00ba187426d88c103c228245aa87bf0f8208ec3bf874d05621a94273805489b738dc718850110a911ee4788379069211ec4c1890b1272017430e826f172e2bdc08f810b0f7e1fdc3bf82db0bae2b1223dc3491c050afe03c82bf0a7610167108922857f14ec1bf86cb1c42315c30a88f1057e0a041dc83dd06c32c5448542bf80660afc02e8dea857f0d24158877f0f7e282468e41e5923e23446158c5918fa2b4a083ce170ede03c45f040b583c203dc70d8b8f02a6092c0f24079816a01e447981070313103c38e8b04820f02d403c818911e503360f080f7168101e608380b5133e26140198079019907ee1b08518819b151c4cd40798a7600cc02e824d113214d470d88d70b020afc1a680cd00f224ec1b38b710f521ccc6c340cd849a033203cc581113201e403a8407080a0eb40fd80a90a02021440f83a9823606a21a6c3dd07c201e406c42bf8c360934486833b17f61df44d88815072a0e3407686af18a6147a05ac10700660ea405a896f1316152c01988ef057e265c18483dd07c203641bf8b5d13390afe01981411e8d02d608380330be60afc05a892f08f625fa05ac6d10a6a1a5c05a864709b502d629a86970da20f941f483e7125621bc49a81ef0b2e28942b385610ae6094c12180b4857f16941a6897b12c60afc497434d8ae609441298243069a18da323c433086a24ac1b386b2869b14ec36883dd07ca0fa41f387c9126224ac437887111ee01e44608659069a2bac4ef82068be70ea408380330be6191c473897f06120f741f080d906fe2d744c14647806615cc12982430c6e00cc29a869707ba0f8406c837f0d22191a34bc6d1197e261c42b81ef1811191e1bf83e707d20f74368864703de165c27a8a250ace158405ac6971be6194c425884916161e8440580b51c251a5e3f18e0d15da1c9c02c80f1171d1a464718b5d12e5191e4768b5d133117ce1d481070a7617cc7b488e68be700cc2b98253048617cc31bc5350da2196430b834d15d620fc4258845142e1f143d08773102e1294387871108263b0c34286970b3e384c021c043007a11d22f9c24304a600cc29d83e707d21b4432c861715d620fc4258845142e1e8440b8cbf1d860d3470988931a9e218a1a6c34d09ce37c22b9c6590adf185c23ccaeb08f236422a5c9371d0e0c243d344db86121e9c49a43a9820e00cc1d4898109b6265c2a3c59709a1136e4c080330a6a262c4b7888f0da2169426d80b313ca30b434187bb0f7a285c4eb871115d61bc42ce865f0fc9136e29d803300ba22444c5896f111e0a8c1ee83e107d20f9c06c84db0496317c03c88d303c203dc0a98b8f03cb1d6457687bf03c9136e29d805d1122262c70d88d300f20064484407980f2136a296c1090236005227acccd18c63d321d4c2f7020d0ce60f080f71532105209bcecb1219041e08389250066) (q (ReplayFast.packedGroup 6 0x25fc2cb83491b86260c3dd861f0ba6182c0a9ca171edd00760a481e50dc600740a981d303de31a42c5858d09a632744838e691bc63dc20a9c3490c3a01740f286e3169e148420c8239048a04b43df87c10eb21dfc3a6815306c203dc49c837f121619c42698509169202920a4c7150b0a14ec5318a4f029224644658901048a0ce20a4c34908261efc3bf8d871922248a04ec6e30282103c1bc8d8d029225fc2cb809d0692394c49741499b1a116c0a0840f013a3ddc0c440cb802e0064019814901b208ec06588e712321cec4c04203849a2bc2065c23b0196079410188ed0613138c2cb86508407017400e834919d21eec3df8a170efe31cc5c98996819708ec36e87150196236c29d857f0612074c2e185910e2221643e287a11346277446c80ed04050c2629d8c8b1e6e03b41018c5e8197017429a857f0a761c5436e83490196074c2e185911bda1c4211dc23b11ce0d247ab897f13ee31ca11dcf5703ca0c247ab81e500ba3c2411d811d158e077c11c8349169e0acc0f7877b126a273460f423b80ba1b746348349083214843dd87bf142e1d643bf8d33025a27b2065c57f0a761c5420c87bb0f7e285c3ac871102a6164407685c30b7e2c2425980cb09e5082e07b8b68831b165c07b8cd30e5e33620a4c14903620794375818d11ce24644bd8963110226044bf8f09069209342cb81ef1b863bfc5a780570d0d06363718f1d031a23bc47488e311b623b42cb81ef09c61be466d8c951c76200c40788050fde285c3e2881515821c4c20c8f790d4e1aa4103c6930bd221d4293418d9e3a0d2402e818d0b161c0c325801d040e076c0f581ef132e222c4b5824d17261dec3be877f142e205441384fd19561a742208685177a3d52103c05d06922d3c1268c5d132d007600e891e831b0d2463484190f86202c0c681f19d36247a0a4c6e31b1a103c0a08379013a05240f888e712fe0d242cb8e5283e31b8c6c6840f02820de404e814903ca07c44768e6500ba04b42908b6518d107c60f7812d0b2e12346ed87f319b506260f288f1003a26620a4c1e511ba24bc00e8934813b3164563809d18da08a4793401d83de372a00bc01900660f741f083e501b2005c00e814908b618b449c85d315f602ca0a4c141128d0076019801907c203641f2801d11ba24bc0a4854712690526019801907c2036400e83e5002e1c5429d8a4f127100761ee83e5002e06240f886e302820dfc185820706fe116c1ee820b11e231a40f283e707ba0d24202823b12f6258c46580f71dfe282400e8149047a1efc6ab8759029908ee4cc88d501ee3652103c7150a7615fc4dc86c50cde19a42f883b513f62cba0f8c90f08b6082c49140b599560f1200bc6e307ca0f740a08017128624ba00bc3dd07ca02d40c4823b0dc60f9c1f486eb0282081c6b8868f0616079449b8931125621bc49a835503de165c4068cdb002e203c3e287a103e216a42e0420787ba0f9405a818904760f9c1f48f57040d014e2cb80f716d20e54029879f0f3a1d7440589c1029a0ebc4d385b5024e172c237846d0bd5081e63481e50dc605041528943126e24c4495886f126a165c10342a59162230211dc90f06fe2d74491418d9e3a0d2402e8c6908362d543df824d122e1d644cb80f71c8106266448c10816b0f9c1f483e507ba05040c68189016a239c48c8981125e093418588cb06923bfa05ac6e3028208ec05a868f061624d42a388dc816b02d429b81ef0b2e13d426888ef11d2238c45d820799b6203c3e287a103e2081a05ac535065602d4152430b91920c2a195c8ed11b21c5478140b580ba02d2152c6e3117a234451587150a76320a05ace1b049a223c4b7898b016908ee3718141121e236c49088f506fe017430d88c907aa22fc5f480e5141227241e04189831a1b8c1f2823b126e2374497890f04a2186c02e85350312386c0f788c10d1e24d211dc2ed031a0f740a0823b11ce246419d8bb706163bfc465423b82820f74176818d0a6a0c2c1f383e9047607bc2cb84f5054a2eac19588ef11d2238c45d80f71dfe386c1ca834100a61e7c3ce875d101627040a683af0b6a269c66281270b9611b432a85ec8657017419d8e1b16aa186c46942a591b6248430d805d031108ee0a083dd05da0634185823b054a265c476861b00ba31a40c4430b86fe1b8c2c58a870e060f4c07287611ade0f02152c6e30e2a14ec2bf858513721b14475861509fe0a9446988bb00ba06240e985c30b8e168c25b809909e50a965d583431dfd08ee46d8921123e186c02e8715031216140f088be831b0f9464488dd125e385429a87150b3207bc2cb83491e561ac20c4c249061503be1bf818d077501e65e5819e803300640778189003223cc019801901de266c03c823b01b2253c1f088590f8a33aa11dc99b0b2e116c4c2805d0a6e07bc4d0861f0ba6183c140823b12760f9409687a28477266c10583dd1b8103be00c80790a7635b200cc079003203bc20785e281ff18b436582691a3e144c08f810b087a180a07ec11f02160052077c01900f200cc07e840f01de03fa0f2c5350a6625fa07ec01900f200cc297845b01fa03640f282a5047507960f288e7061323b40f785971b4507961f0845b0da208ec30f85d30c161a040f283090d2e1c3c42c87c50f4233ac19a841513ba2bc4445896b1d6233d2184c3e10656) (ReplayFast.packedGroup 6 0x514494833907ba3d5420484a90ba611dc30b895c86730ce46be88e10c3a11dc21f851d082b046c08488008827257c2cb880f0a66336c0f681dd0b66138c3fc887712a21aec35f84f70a4e048c096814512522d44204c8590fba1c4c7aa86810952182c30a847687d3256c00d88a703c6203c02a43e78a3e14bc29f859719b62552075c10901d50f9600b871711f50f8e37186e103050f863328b12876b257447d824911c10eb6139825f08750e9e0d481c103050dd657e825f04e610e21b9c1c302790dc608b853d02d10d861fd801712c10d360dd88fe86830934159433b8a0e3b1219cc627066b0a545ae86bd0c1d03ae1c380ea865715e476343158a363c1c28c430b8cd620ca167c73f147e1c8c36b8dfd0c9e173c167863d107d0c2632c8d8285c30e543ce89c10f2e1fbc29a8b690a4a119423485ee857f2a3c14fc9df13b9094e25f867c848316242bc8e68818f19841a18ca316161ef435586d51362275c1c780f90cae1bbc37a86ab0ace1f8c1c780f1018d076e0ed89be8477094c2d5422596de181205fc1a7017e068a10ec6ed0d4e135a103c9010cea02e20f8c36706d2249a0f7c0c9043907ae40c849f00223cea0f0c61904920aaa0dcc1af0371076e09684ee83af32fc3688992838f0dd4600418d8dc200420c4c6e51d7904ce0d381a3011202147b240cd80ea23da065c0750fed031e3938aed04820e3205dc00b0006204202ac55f006714cc5054019825a14cc2cb8018802f00cc70380168067005c29f8c45002e00cc0a080bb00aa031c066845d00523b4c0994055802e382c063801700aa00cc05d814108ba00a406588f10267270c4cc801708be00cc1a48dc30f761ef43df87ef142e20543bf84a50a662b047a48ae1133a1b646788820819700cc0a083dd07c20364371837f07aa039414f40bb802e14fc06380330282032c0668e0b01750336476846711b902ee00b853f00aa3e1c0198141002e1174014853f0196031c02a8c690266033449c83491b86263c4b9889301762672099c88b12d6261c2cc8e65132e24d405d8418805314fc3158028819b304402a40cb98b20ddc56386cb18da032c6d640c780aa005c2a2857f1b1a1adc36f86e100df00dc28b84491b6d00a6225848508fe031c037802b0052354a02ac01700aa14fc2078b9480ab00cc00b8141196e11744d080550a8a18ac2258b39090a11fc063806f0b76247202ac0cd00aa23c417b899c819b103c00b853f172a005c65b80cc817718643dd87bf0f82273450b8d5d01761dfc3a68b710d0633c41b88ae306e61c9c2ce859f0e561f8c32d84e0819b00cc0a08017019a14fc22e81330c56112c242847f008a031c2ee811f00dd04ce4d088f1127238944ce40cd98b20ddc5638cb718da3184065c37718da028c1938c6b142502ce5068802813b367407b8bc680ab249400b85451e5a1b44490875f108a205c42587850f261f1432c886b123621b401988db17d2282430c8e251a0e0cd420988bf19ba0f841f4834d00aa343c47a401d8dba05b42cd8ae3079100662468b7113fe376a00bc0cb003a005c00c8033019a062404e80d9013a07940f080b3038e0c241b4893516e227343dd89a3120e1c1c4cc40b383ca18b422d8eaf0d96076c4858bbb0a1e307204ec18d0c5a04cc0f2862d08b602742e9870715f63154059857b146e08e40eb8906813b079449c81db146e04b4483809d04ca134c2bd80a48267071c0f2845b123e243c49181ef0266200c0f8418d83ca18b422d8eaf0d96063448581db93461f0c405899903de165c66d8982831b2eec28784d2819b032c00e8017003200cc0c480cd01b2081c36e81e508b60a8c0f0818d030a076c0f78ceb044a3e020edc6dd054624d4096822517ce26647ac81db03d603c407c87970f762df41f18bee840f05045b982bf08b6266431382951bf20bf473680e7002907860f28919123e07bc7b68a4b03e106360c6812d146e0274468418d921e24d40c688c0819b079422d81e105c203340e3c23b125d0336170828f0c4e03340f784e30b2e336c37c8803101e201434a87ef142e04cc74187c5102a325425289ed0e26243c49b8f7908321a9c3548e3b040d0336371891f126a04cc06687bb11a2268c2c5852d120e1c0c40c866d18aa39a435d8be51716071c2d042e18dc60dfc14a8d4f16ba3cf46fc882b0e0508ee0f28919146e25fa0f0c98303ca0c244cc41899eae006207fc6270d89032e00c801d002e00cc0a0845b019618b41708269050201242bd8a5b03be036407f8da712723bdc4e687bb1696235207fcbed01fd054e77a85110e01032e00c801d1eae005c01980cb01b2054c4bf8c7303de21643e281891ad210244804189986e24ba0a9cf5708b606240a981e11e5e30dc72b41e18c4e24d409987bb1696397a0a9c15304c229ac50e81b18742047c3fb418988b635a40a986271311054e4ce890b0c2e19741a18c5d1331032e7ab81e514de296c50e82671ec20c243ec409d83c203dc520401d802e006401980cb003a03640a9809d0e2a14ec788409d91ce14d404e415382a60624681897e83131b7467487bb0f7e1f0450b877f0e9a2b041b0899882a714ec2bf8d8d02931adc36f86e10629007600e88e70a6a06c404ec8ed03de23b42cb88e708b623c466d861f0ba6182c0a98802803b116c04e8149003a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dd432e8619194a2f7a160c65d0c32051c638881d0f0a07841408245114e0cfc16589550f4227c449e8817104e17b41c886e301da0fa438082430d3a2ae423341478cba186419f88a7048a1abc2f682c10ef61e5c401881305660e442f780ed07d2051c21f83e68bdb36444b042c18fde257c2e4865d0c320cfc453824505821e74399874d059607844aa828118960faa160c5cd0d5a1abc453824510ee25444f88391127a03b407c83e90dc61c04121851f0a66165c21f8c510a4e149409382c08bd720544eb8b1c8bcf03c47bd45e58ba62cb22f1c3691971137e2b584de8b9f10ac212820f131913b636e83c915ca05b40b78c0a89cb37dc7134411882221fa111ce730a360014272422190fe3d2c42841338a862ab206ac17b034e04cc04384ec804b086c0128ae507921c3c31d822301aa0002069c21b004a0fbc56c8ef715ca1c3c0698221184d171e0f8838c889311342248db08b83152c47d45bd893e004c0048011086e10ec28b44ad8cce0bc425685ee8b77162c17eca310e0a1adc37086df0a3a2954004845485cb009470942438b4a14fc4af845b114e21e4361871d048625742e98c550cd20cec5508de508a6143c2898d5910f6142a121c5a50a7e116c361895512be1c7450188a7028a1e143d687350f4214bc12185bb0c961c0c79e83e91769090e4af88a710ee255c11c824d0486238417e892906ce006409683f707ea0eac2bd82e485fb0a5417e82bc8b77257c2cb861709c616f46a385bb0d0224f4308825905020a5466788e08b7b185c35586a70d520e442f4881310361fbc40585270286336a2ddc61709c6351c34086110c16172435e85d90bd2204c40d8a1710161c4466d83dd03c60f4c1ea88c51ade05ec0f542b186960ac22d5c785187d16a6339866b1871167e47d8ce105570914155447b86d211ea2ccc11b08a6147a13ec5a50e3a09f22c2c367056915ee02c81ed02a115ce07b8d8e8aa30dfc51d454b8cda326a2a3c38d072a0da41f48b7f127914f657a89be8a4326fc26dc9b709b514561ee80188a17096449e4509986e24f227acab1005113ce39a8d8e89df0e6c029839887db078c57941078dca041a081c3ed020625721f6c54306e338844af410380360fb44b085e51b16211440b8b33144e18544af85df0a86045c1cf8c2506e210fc782823902060e740b286bf1e2d0dc608b8b850a3e146c2de850106e2058c0158ed100e5139e2718d2689cb00b40b244e19452275226fc6610de9136e4228d9c89a71f343f644b580ea227a259c5970a5512a62468700894b01d40448085010e2634430887b1dae29f20dbc3f3079206dc388448d8aee3c3a244c36913cd11a64c6876086a70b741a98302883b06ac16b8eea883707a420d40eb80ea03ac08d880087e323ec6708c8485c70b8c1e943e981ee162c46243118a7e2cda174c8451b150b9649f828684b330dc494421b87e20f1c188870e830730346c5896082631c1438086e11759038e38a801a80a70c7448980350472060c071826504aa20040828109118a381c4aa88a712ba21dc4ab81310a5e14ec4ad81e300a5038e0c1803507d2231410d82591002038c06f810501c2229c316827d1562107417282e912aa14fc5688ef1096a190c37d867c85d318b471685130a7611a44ad42e58d6a17541748bf705c9107611c80ed063a244c01a81830436096440080e3020a229c316827d01c2037c47d83e9118a381c71689550a26144429d895b08d21ad42fa83d90e0624f420e896088d31b042ff864b0dee360c4b0427d945e257a10dc3e903060c7401a827d001e086c09043e9830600d4084880112be353c147853f08b509d606f80e10311060e2348489030608e4076831d1b1a244c01a83950f420fa464e8cc30e0609d433785f5045a27ec61c43e98b160fa4462446983060c74489803504722584234880104ba23ec33086d101da2f1c377446992c20c7448980ed0472038c1ca89b7108a1b44234448983060d8c4b086cf0d6e0c7448980ed04722f1c234c0350de21bbc2448661118a11a447d44898abe15ac4ad853b0d9617ec28b44698212097440043638d6a1b7c3708de91872161c33781490bfe07be36187048307238418e8913006a08e44ae827704f6373c115822f045a11a4088807509121b3c24686df0dc22eb42c58c390e0a022438a830306c6060c0f781a4891b24f41b48d3712c1122649e83690d8227ec2858d0b12c211ee36b8d3688d3244c234812088df0e4c40b86af09ad11a630c80ed072a0fb44b0865913dd0fb66f0801a867312446d940db8ef61df44e6878d17f20fb419e82f10e7e036c03e8d08863b08e408b8339006a042c400825f04b608a411788fb11c233844ae865d063a229a233c68107d6257a18ec61912be0c74340869d105e1e141658e0b12a911960f1843d8ad60cc220cc8490827202c01943318cca1b5c379884b0ed21e4c19e818f05920cc417744098dca219a19cc10b1eb5078619f81e0861b1c34389830d0e1105162998597101e1fe44aa845b0b66138c66d895f03ba07b419c85270826051219cc859103a1f7443b89510d521ab42a6870d0d02371c25484af067211dc2f3805d12ba22245d143398c2a185c746860a828b165c407853312aa336c0f188c512be07b40ee85b30abe138c22d88590fba21dc4a88123025a) (ReplayFast.packedGroup 6 0x31e2a185df1071013e08a89390116248c112890b020a268402788b7131e25cc44980c712be2abc06e8ead07f60dfc07787f702362c3c6b780e5171103be1fd8b2901dd04560458923044a242c08289a10cc203b429e410586ba119a027c225121603b404589230222041408a88d502aa24e402789a1051623c41228395136e1efc1ae895f03d23d021aec6e3065b1c5c380404f809e137a145c08b124624e41b387f70b4a2254145801a82ab045408287f70222235407685a5112a0cb40aa88f0865b022c491833f048a0e544db87bf108a137c4d089d50e2e106c4af415580360fec1db813b02aa29cc211428b86da0e14485808b1246235444a828b14e60d740fe84270e2e268426f884b0f4239e41c9899d0472175c31685550c0611a425d867c85170e142118f2303fa0a2c16f8bbf0d160cb21b6c54307fa26347918eb6844b10f446a808b1246136c23281210a7226842b585430fee03b444a8ad7100a0db44ce825d044a26942aec5b313050db604589230bbe196437a884b0f420e544df8ae106d914e617683c301c6305226dc43d11aa0bb41e180ed022a22dc26d89a1182a143638b846689b7078c2b5853308ce1316045892315ae076c3ab8939029a0fec1bf8ce488cb119c21e88d501ba0bb41e180ed08ca268438b8c1488cb022c4918d9d10961e844df8aaf127110f608d810901950cc603a889500ca16242bc87f71b26021c1a9431f80ea068c1d48f3e856f136c1c64261872227143cb422f80ca068a10ac3fb0511084e042808701122634105c7f707c235c2100c1ab083a0b5c0ca830283a304b468283671dbe053c1d580f901e21d4a0e6c369079506c629b805d0415022e045846682331b542b086ec82271984602410f8dba290a045c08b133a31f450e8e770361022e089808b1b322662045c10f01160f742f680191271044e045811312161c5c4d0871b13320f742084113943a167c53581b0821f22dc0458a65021e107c089410f916e299408c810f0bbe1b2436385490c65046653781190fed044e2f681d1022e0e841cd86bf06f61fdc0158ddd039a254a087c99d14ca044a045c2610bda225450e81d111e2022c1d0839b1cee167c35f837b1216017c28d833f0a7e260c0e9893904021e0c3ae810f02fd08064ce88f117f601740bfc543116d043e478898300ba14bc719408b83a223c450e826103a6043c2f68939131e25cc44a889301da047c08e81170fee235445b821f06f631f45358399133a242c11c822b045e0f4c4a68213084a0cbc064808b056e26843328465066226642af8215040219e418f817f0c92036c1658983098a364c27f855d0b222ad215bc0c90a1a0864051835e842717d410f898f12e6224c1094261821e263c4b98893084e07444788261043e0dec63e8a6b07360e645b2899d121603b408b822b11aa22dc1e982b71299098650e88950fee047c1d0839b1cee017c35f899d0a3a146c2af85b913321c5c2a1853f134222dc74f898283a3287453787f702bb099c50a41139cee31f4089410f8bda24e444a86b907320e6c01a85f1129a043c213842302ba23c45498a6f04c229cc4ce87f71216037c06e865d03a2164455a85f482bb05744a686b907320e6c01a80ed131e25cc4498a1d022e39dc2cf87f7116e2674485821f056f1c5c4d0821388ca17ca0aec6b90c01043e35c86010c46108435c8399056e061431185f1129a043c4d0815d116e1b7c3708d930bda108449c86b907320e6c19780ed04721adc4c78973112623c410985831cc21c14485864b0976036c16589830a72145a109c0c90432028c50e859f06bd057635c839b08420574364410f83a61ae41cc839b006a03b411c898f12e6224c31b88b714ca043c1098e770b3e1fdc2d688d513322674485821f087a23c231bc6b907320e6c064803501da18dc478863b16da05045b282188c77074c11c898f12e6224c0fc820111aa26642b58a1d1cee167c3fb899d1216087c1984637806a29bc50e87f6856f0adc36346238d720e6c2f8894d073200d42128a1d1cee167c3fb899d1216087c12b88f10e2e2684076871b1332188c08b88b68c47263c4b9889308ca18065b288d48beb1c5c4d045f1943a1b9c35c8399073600d42cf87f704ae08ac1e88b650be117ce38d89988be30604051809903823b9a286c7190afe1c02201c42b084e100c539446584921192112c4ff0a1a08922f6c37707320e6c01a8a1d022e34843fb401d87e600722d6cebf04ae1fda089c3a102261fda2cfc26d04b61fda2b6c3c913ea1bba1d4c0870751151e32c847888cf005c4af43e7883a06921f0c6e70dca364a1b6c8f10cfe24e2071c71701c50dae315862284231b445808211107d0b965b78cf2844b1aec280822508750b064eb881504920f82123c367137e0b940a1856c830719642d6402192c2198436886ef10961e143d08245067e1e44176887712a20e341ca8b7d06d60db40c180210e4625743ba82471a4a255430e8a21194a167a123c961048a198436886ef10961e841c6818312ba1e1419f801b0e3a229c1888c2e8307197430c82450d5e31c440e88170f4221140c181e18b4a006c0a341838cba256c0c18aeb12c2151c59988a6828f197430c833f114e21dc4a8814718e2204c40e8817142e1e843c2882717a227c40f0824705821aac1b583670e46)) (q (ReplayFast.packedGroup 6 0x163c16b83e10ab23c8c13f8beb10523df44c6400786ae013c45b86eb009a169444a84bf07c2045403c858f147a156433b827f000e37fc41488aa80f30d5c10282a10196041403c4115809a12fc2d2889505ea099413182550cee22ac3fb8eb3147901562d2822513a9013e2338533009a157c027811513422c0441f88490fde202c02a81ed03ba050c0a6845f0b2e12cc1088c42829b01342af855c80ab0154026404f809e01342af808b12461c5c4d08ad7057e2c043ab894d10961e844df893907f62abc091814d03c623542c481c907c23d4a0e8c3fb06fe0f4a0e0c4e906961a920b2c8491036087208ac08b124603dc0b24067969a34fc6eb404f88ce14cc02789a100ce23540f1808b124603dc0a081db127229fc364894d0a7e0da408a898282cb162c46a4067809e26842c5804c809f119c0458923009a157c027898300ce235407b81e315ae01ae4028b4c80cf013c4c185a503ca01342af89731126019c485866105161bd2033c4e30116248c026855f131e25cc44a88931ab624e41b3812d00ce20fc4258849139a1e8439a880b1e160eac1c6857b169a16bc0de8313048d019e2af8a8f0dea25343258330809f14fc36686310c560702026c06b02ca23c402689830a7e2972026c0671342013c4a686d703a226743af804d116e0a7c4b98893051507460b288f100d638420b2c01712be019c4d0804f129a1b5c045892306d2013445b845d00d60a7c4c78973112a224c1518d37133a00a44c1840509c60174693890b02ca1e943ab8dd711aa356c0e8893882cb1b5c4d889d70bce38bc578404f88ce013445b80671342022c491829f009e23542b580f703c61312027c31f00ce2684035804f02ca242c33082cf04020b7c14b84bd04150c7e02688b70116248c14f83dd07f628dc49c42df870a080476b84bd07c20b8c6c942cf80ce2684027804d00d622dc0b2890b0cc20a7c4b988951126069c0d4832b02f208240d5898d04020a5c43d87f705be0f4c3728aeb08920a2c4c142978cc2022c491844d08a6260c4ce821384a215ba100c04d116e019c4d0804f053e25cc449851f0a7e260c1458aea82cb22540b241c182aa26720b2c10507ce06a40e0820914f62634212410580ea2254109406b80ce2684368808b1246013445b829f12e6224c22e806b11e205540b2899d005204144c1894d00ba0da415f89dd171e159c2b0879703da077450b8c9680d7019c4d0804d116e0a7c035859707da2354368897311260804377884f05171b4441f8a17196a212440585970b66336c2b3856103da07746e342018c961964330899d121625c43034165809a22dc045892301e203e403389a108ba165c14f898f12e6224c1518155133a00a40828983080a2534271805d02ca197c3278201051615846ef8b0085171f8c4dd876f19de1e0457842018cbe165c3688337069639143498561196a0b3c42b81dd1d41059627186d10dde2ddc69c8de7107e211c18785670ac2285c3a68ca717ad055632c828a820b019c4d0804d116e0a7c035804f0b2e0fb446a82a308ba1b4444a8029130610142718d2712160c7c252842104020cac33586731b2501ae6dc80678a1a022c491804d116e013c033853f002e257c03588d501ee0d744a6836913060a7c0aa406b820a16ea033c0171b6a257a026c5a50036013c2a1851909ee1afc28f829f0b4a2754513822513420134035883f1b3a2bac6c588d50c9619844ce820500ce242c31685990bf605a43a3807280d7165c3f78a170a4e2d4c43f404d809e022c49185a50a8614644ea822513421b44513861509ee147c21f89f3053e263c4b9893902ca0d9c026847d005a260c3fb84e3043e11dc3e987d51062275c6fe8d8b0ba2388a033c895040a01ac0b48163145a019c09c813b0fee02a41c0829686b73ab455783fb06fe29d47a88139040a2c3a14fc533053e22da14bc29707710a7e2d2829f0c960d6c4ce865913422cc400d435b8a5e14c44c1804f15750a7e29785311306013c14f8abb13390a7e2d2801b0a62260c297804f0b4a0a7c1458db513410a7e318806d02d211741078a888517177c045892311e2270c570847883d707ac3368a0683cf098c22841d989c625142d985970ad216d40f381d91b8e0c3435141018856109c1ad898c8197040408680ca818f198470f404f818e0a2c14f80c7009e253407685a50116248c08888d5044a26845cc884b0a621e844c18e07173a2e7c1a4c62b15910a7e4ea80c7051714cc45b42258e2e006a063c467018e260c027894d01da022c49180ef13421b5c4ee89b7108a1bbc3af864b12e22672077c53f1b69031e027894d01da022c49180c7133a03bc4d086d7053e1d7a0f4c7a113b9055638b811513aa22da08ac08b1246078c1c7879f10163a6a077c08b1246013c4a6836901da0e3c3cb879f142e202c00b895f0e2e165c61080dd96b2336a063c4e3009e253407680c7116e037446a811b02121fdc07789a108ce041638b8efb0e0103be22f808b12460da436b838f0f3e26dc3b588450dde1254325890b0aaa0974478840519e6017466340dd916e078c23380dd134215ac5cc88411699037645b81e30e2e165c66d880f0e6a2cd470888f0818f013c4a680ed0116248c08888d5018e23c406e895f069207a455140dd8b2e03746dd89a081bb15ac5cc8841154d) (ReplayFast.packedGroup 6 0xede001887a8403000c21b4199800612620abc00309350556001843a8267000c24740cd800629d2054c003145902860018a18813f000c4ca409780062632026c0030151012e0ff828b0c05012649380cd1181011e2cd8cc10b61011629f851a80771b0c1ad400d81ee26fa001c0030142012c024821d00170cac1db82248007130404b804b008a0034001800b00761f6429f8167151100ee006800b0006130400a804d103e138c02384c50fc20804099887d110e00ec36885970332275432c88111bce351c09680190ac2159c34186850f9e0fdc51f404d808e04cc006800b0006130400a809f002e20044ea8811003230dc1ee80d91e720d7451981551606190c1e84047801a002c0018047103e1c5c0ab4047898a000c006800b0fc2080422f84c1002a011c025804909c61b442cb804d0332115432c8de70abe351c340821102fe1b0c52b44c5801a000c00584c10a620052260c53b16d6055a003c5e5000d0dd61ba8006866b0cd400340ff81fe001a0fac1f5000d12de3b18006893f3a3c003449396ba001a248ceaf000d120e4268006851f0a3c00344819e7a001a234cb5f000d119e71a800688cb198c003445d9ad6001a21ecbc3000d10a66ec800688373ad400342c38586001a202c7e9000d0e7e1cf800687d7222400343e787d6001a1f0cd4f000d0a9e1538006876f382400340e781ce001a1b6caf9000d056e0ad800686bf30c4003435b98aa001a1a3caa1000d0cc65b18006865737e4003431f9c42001a189cd2b000d0bd6555800685d7316c00342df9a1a001a167cafd000d0a7e527800685370a6c00342938526001a14cc299000d0a5e2ed8006852b0a54003428b8c3e001a13fc621000d091e3068006844b183c00342218c16001a105c5d9000d07fe2e98006817728bc0034047808e02ea0ccc04d1121011e29d804681770034001800b020a027c2488047017612dc25f871b0b4616fa023c0bb096e12ec0258045008e220c24181678c4a001a023c047001a000c0058015017612fc249813302ae059c33a871706ba25041b78199044221920ccc157009a224429b820a82cf0034001800b002a138c0238133014202ec09685370986192c249804b0092013444886790c2e2254110886500ba07fc3ab875b102a1d34352869b065e1a0430985c9033217a417582f5049a296c436404d800e012c0248ef2808f217400680030016005405d84b7097612fc02285430a3e120408888830a621fac2a1800d0006002c00a8045008e059c02681d316ae226205dc0bb10ca124c110c0a1009601243468df911290876313800681770034001800b017604120ffc493001a000c0058151029e074c0f180ed0fd607fc595420b826604b402e861d0546028404b886906be092419f8b430566074c3bd89b3085102ee24980a1001a1a3410e88950c4a187c4418891044202ec112853516d6082a112c8950c4a220c30f88910a5e1b0c6cc820b8266003411080bb0416028404f809710fa221c01d800300160054271812d0b2e30dc00c8ae707ee1f4444c86591d3e1f3c7524221808a0034001804700162a1400a84e30b2e14c42a1800d0006002c0238045150a00540b3804d040a22643f586d10cb215ac6f3421d8142124c346804b0092084630880068417012c02486150c222252100c6150096012430d88951b0222420aac57702a907fe2bc8589093d061e0f68b3a829b03e46b941438cb21a6a099c14d02661b740ab814310da0da44388049001a000c023800b0e2e2db43648015077e14bc29f83dd0b2e2b04441885910ae1e843d9880b0792336c0ff8895030e03b451785bb0fd507fe1c7886c83d31c5c0e4cdcd000d055e006800b000604120aac587093d053644c8017028621b40a686bf02aa055a0bfc613000d055e43c8871008e01241df83dd02660da436b804510fa221c006800300162db400a82211582165c3f5885910a2215c55487b313ae1db440580bb07921bbc37885330a9e12bc06b855f0a4e146427d853f0eca3a5c441415590f221c40238049077e0f74099886d0dae0034001800b01da2db400a8ac103d221620a6ce7110e1050e438800319fa39c2099c8710142027c04b8049001a000c023800b15ce0dfc1e083fb020b005c4004055944637f426a89b100a9032e36b8494811707fc23b4055868e1f8a003c467000e2db44cc404f900a16ca026c2250d91001e026855f0b4a225402788b7000e23c408280551272032c4d08155133a022c09986cb0c56260c27180c712160d6c00d4133809e05fa045c615167a101202ac08b12460d9c02788b700aa01342af89a10f3626840038155133a022c491804d0abe0e341c7823901da0dac4c18b01022b212440585b2820b001c0458923129a0da406589a1009a157c547884b0f420e3411c884910160afc0768155133a0dac2ae40cb809e015445b40798dba034a012c6dd004901b64f382510cba2f4a003c04f116e001c02a89a0800f013402788b70abe001c4a68a8f0266260c424880b0b8a0132003c007009a157c48586610dea2124405804f116e01342af81330ab9001e02788b70b4a006c04589230dd6013c45b804d0abe001c03c823904ca098c12a899d0fee196423c86f50c2e212c4c187a10a9201b41c6839506ce03b40ab893880f30d5c02685a5112a0c1c03c83010982))) (q (q (ReplayFast.packedGroup 6 0xd5c3258ee101a606ac104817502d6265a0bac26506020c8415e82bb0c5e01c20b5c65901b503461b480db0dae01b400b895b030a0d5c4c3896b01da277415f89b7108a26d432584af1dc205ac150819b060e0c0c12a8265058e00544cb83c7039a034432981b50a9e05d2150c06d002e2fac4ad416b895e0da406d86d7030a261c4b583dd078e0f2431c854f0fc9034e036801712b606141ab80db15ba1eac150891f07ba033c4a486d706d202fc0768f5d13ba09543cb89b70f5e21141e38bdb136902fe1b480db0dae0f7403682ed12d6222c05f8085015224d4069855f034605ac0e5856d0792013432587b1064626dc180823915e1034e1b486d7151e0afc3eb883f139a1ebc50b80d2817f0da436b81a9033e157c0b58bd5151d027e0368075068200540bc8065017e027c0d143e780da0994225862f0c060c2c35d85d7048214b428e406d80da0f7e07e891e86d7128c22384d309d50ad61078e4685570c6c6544261841e0bd2036c06d04c2265c14ec543063d0986483806d04c225fc30b825101b619843688aeb108a211c40b874d144e0e7c58b88ed08b6044c236846684c31524109c1670d9501b613080db120e1984036829d12fe0aac109899685570a744bf80db0cc222cc365862d11da091419f82cb0efa26c44eb89e313d10a7614e8a61132d0a7649a825101b6198423c861911da0a5400b895b1d5a0ad41b4894880db241c14e806d0a7e25fa036c06d0516265a036c45f0c2a0aac03680db0cc234ea14ec907053a265c29f82ab0a7e25fc06d86611a76185c03642ab92fe185c12880db0cc227ba14ec53f120e098449a81ff12fe036c330845b0922088411288ed0d020a0419f861d09b20aaa130c36701b6241c3308261053a265c57a89e6853b036c3308367053a2bd41c6429d9166036c330836704720914476862d15d620fc42589cd0f420e3c07680f706d623445838bdd179d098606d89070cc20e7c4768af5174d033e468809704120fec1ff83fd00ea02141ef8261033e2ecc1e689ad0ab200545f98bc9105600ac1318009019e0a7432083e709e109861ef855f11a201d406d86d1012e0fec49a83dd1a023d7448f88b306ce09843a3864b0dda118639b883e84c30d9c076823904c10f7e4688097010a01d4104852d03510dd609d84e486231cc41c940fd81fa22cc0c6ca65022e150c1cd83a10d7e0dec02f851a81fb0c44483846106f6063407e83de86230dd41f088ed0d960cfc188899702ce25fc02e80db0c2a1256160877d17f50dd629f845b06ea0a3c2d143ab852e27ec2ae437587560dd4230ca6b0ac50eae4768907067e241c1d58311132e23b406d86650a7e25fc30d837508b6158c14b849504421dfc3408ee887570dd429f845b12fe14bc06d8311132e050430a821d11da196402e8563052e117449a812d14d6241c19f8bfb0ef61df43bf89cd0fde20544138c710d5e1ab41d58529050205fc34082490bde118434f456381fa0e6a24ac05d17f5119e19f86590582288469e877d0d0217242cc82ac86eb0ddc1bc837b031a24d406c80fd025a036c36b8ad90f4a275c24a83df120d0c4618f853f08b60a2c0ff822101760dd41d686c106ee063457d8310875b14041d68a3886eb191401d431183fe0a2c29f845b08d20c4c025837b0a260e720c6c37b06fa00520acc375021614d206dc0db002e256a06dc99b0e2e27544cd87170d9222cc06d8311123e144429f8ac70b5a158c77a83a112fe24d4476890701b208e4096833f0596291456c40db8b762344188891f13361c5c445896b130e0d74380870501b21ae436f8b5b0c960e6c1cc86c9031a17e40768239120e265c0ac893508ce22cc50e853f1ec225fc476805d067e036c5fd44679b76266a0acc99b0622247c38b87010d721b241cd85c502b2119c2dc45c593360c4448f87170e0a1c0435c839916b617e436f818d0b7e29bc2d145bf87320e6c01a89cb1a4209e22ddc311123e266c38b85bb0e021ae45b245bb8b16266a2dcc3111ebe247a2d6c311123e0e6c1d0837d1ec1168e50e80151ec228520e3c1c709d9167e04b83d48b330a040bf42ab867e0aaa1a0c38517b10c464cd801712b639341a08e55031a241c2cc89d511663844476831112fe167c35a86e11cd237a4337828b0bfd167e02e82451462234407b833f0c3a321c7894599932e2a7c00b895b068239540c6890706ba036419889d512fe1664459418d82622a045988701002a19d40c6459980ba12243ce8733067e2fea1a0c6df1d7228c448388d1066225fc2cc86fd0cd2265c0e488ed13aa22cc07b805d068116664bf86df1d72241c51888d113aa22cc07b81c911da01741a089970cd20a7c145850f068d0d0612883950f3a1ccc30d833f068115be213831b03860324026455d801e0b6c03a88668a4303dc29043ed8b2e0fb2201c097009a20d421140038006100a080c003020114f60018d5a89c3000c270435380060d4a1d6c0030759035600180d4883b000c20e44a580061292224c0030891017e001805e8a73000c2e741fb800607ea25cc003097114d600185dc8a1b000c43044658006119227dc0031e450b0e00182c289b7000c79344d580061ba2262c003168d13060018ad48357000c0d5449b8006356224cc0031b090bd600182f4891f000c664443b80062a9221bc00314f5) (ReplayFast.packedGroup 6 0x151400a40df819223a405d898b049a036c45784cd0996059c4bd8d99002a07942688c0f12ae1f4c3ee87ef0e6a1e142958dd7059604b4466833f126214f448140db81b6264c6f0806d13a9036e06488e9053a262c32c861901ab133426784c90da2351a064c21d0192264c00dcb5b0d8e1c5400d40c9873e22bc0e486eb011b027c10e84cd09962b2455881e5011a14ac091812d12620a541de80b18d7a0892046c9fd011902863e98a171cfd027e38d8076811b214c0eb4077802e255a036c717003500de198845a805f08841ad863f068d006e00b8015005e006c13e895c803700bc4b082f7002a006c036402f802a006c017803706c625740a3806d91c20f8412181c8806f005400d802f0dc6036401b86e1014100be00a801b005e036401b858b114e02341b8895d00da03b428c81f70d7e07ac47d8489028e1e8406488e080db229c03681dd03da01da046c243146101de2cb853304b2162c36e8369071e1e5c3d087ef142e051465e8cb508be059c3408c4305be149427b81fa80db165c45385330dba0da44a88877071e2e3c3cb879f0fde285c4058ca7197a32d466d85b501621a0c6148c430b2500de46288a712a221dc07b8369071e1e5c50b8ca70f3e202c0f186dd0a66165c65a8b8f134e0ebc0588dc6805f006c00a88a700da1afc1c3838506fe20044948077118a03dc04680d5006e23ec646866d005d023629f84f3028901de2c58a33048607ea036c6eb0036005403b806d0b1628cc121809f06e207ec47d895d06aa0784470406d81b601dc1e1801b07160054462806d0b8215dc60a824303ee00dc046406d8036229c07b801501aa14fc0a287a114220e540ff806c81b7006c00a802f11f6281c46280d50486120437e40d58036229c00a837112ba078412888e101ee0e543d080c9955a0512017ca07005d01de00a801b114e13dc27f85330b2e032446280f703c60354751855f191a14142d88371101e25743d08769072a064411c825100ee2c6c47d40d58a66231407b859703c6365c09689290c96170406a853f028a1e840ad8f1311c103561b8895d03c2094417088e1155a2552064c015003613fc28086bb0dd6162c51981eb1d460f94121832506e225740f088e106aa1054400851f089a116c10e82208143006c47d809f01b2162c00a88a70b82281c38286b90d6e1b7c6738243011214640298109164a2d8418c8b23018202840d28b2103960322050c0150142070c064c3c104b103061f1804d0192069204fc58b0dd603ac75180d50a9502360908c6501be0f540e785a0805f1b8c00d838b002a3a8c79c85870aee3234121883d06e200bc4ac830300a600c40468387070a2002046c1890aba1024074827b155a39ca017c01500363ce4121837112ba3a8c2bb8587107a32342af88a7118a078c07b802f011a104c3cf408d8dc60e2c1c88a7706ca24a42ae83d308122b2c203800500e2013413d80c1163500be41e86e30472093458d88e10182210c046802f000a146c35f886680db09444ae40658372392202ac3ef096d00561ef801511da036c17b899700da05d44a480db002a23b44c3896b111607fc03288d100aa1d5c3be87d5104a21441458a27116603dc0dd8181013e09d40b54181802e0a2c51388b303fe036c368801511da222c24b897f03ca116c30e818100ba053c110812d0d022f7a0ddc0db0dd628f404fcab106b501960ba8949002e256c036828b013e0904032816b89320c2a04fc06d00ea14b425285f70352027c138816a82eb036c00a88ed0dae0da469b899702ea1e7c3ce89b70ed61ccc42286f10dde157c325897112fe060600a88ed0c3a192c0ff82eb051608e41a38a27087e22cc02e82cb055e1a64140847308ae08920bac01511da036c57882390dae0da469b8997059e07fc036828b0616116c1ad405593ae01520b5c1f9035610dc76c40fd8f2e273477b40e797060c42069c4291562034651d80e7065501c61ac83510099005600a88d100e2252407e891f01a2212c3d089dd01ee121c459400784ca001a038c3df00e2005c4ad80cf87f60dfc249407180e200544688935019e22cc07b89bf136e2114068c0db1b162bac21e8996819f036c00b895b00da0d5c29c81fd09f6083c20f82d70da20f4406789b7108a1d7c57589970c96099418040cf80da0b5c00b895b06ce00541ab89bf071a03b411c84511506210c00281811606156c28e4071802e256c036801511a20d5c06d896b1116108c1ee83fb012e24d4055807101da03dc4598543056901c636889bf17ce1e5c4db8a17108a1c443878a230dde06ec656401580da005c4ad8357030a01c44a48015019e108a00ac06d00ea06ac20e8179032a079c00a40bf82f208ba038c01712b602fc262806d01b603f448f8071047209945788997136e0ba2038c0d1002e256c03680bf01a60d5c17f8087010a10ac0d58327057a0aec318807081a3005c4ad806d017e0d5c19181ab085502fe1ef806d002e256c1ab80db01a21ec43d789b7107e277457889b501da08e405f816b039a265a068c06d002e256c1ab80d102ea02fe20f80be82eb036c0ba89b5107e212c4e68a170f422774578823906d201b400b895b06ae0bb44b5888b00f2120c49a41cd81a601b400b895b06ae0f9c3168423160e0b14104807082eb01b400b895b06ae108c036801712b6)) (q (ReplayFast.packedGroup 6 0x205408c84d70bde337438f86af0299052e03b890d02b63bf447a814b1592381c315827511b1052e03b890d02b63bf447a83c10da22404271814b1212196430b82f71be211e446c832f045b08e4241414b9dfa052c14581ff063e2ac401d84910442106c31f82eb1a320d1a0adc077121a0f041b588bd0ad6078c06a89010a6e138c1848b4d1b062424403864b0ee6056c145834711b210fc30e8d7a8297052c198890082970e5413f83d7002e23ec30e836b00ba0f0429b8077121a23f4116880f100a202439a88150e9a02ec484865919ba110c5d2832f066e0d2c1178e63029509fe1eb8363002e23ec30e836b00ba0f0429b8077121a23f40768027045a200c4078809139a1cd43a680bb121219645d2832f06962b1c1cd842511ee0d941ee8d0504fd0f5e30e836b00ba0f04271853708ee1dcc403822d86c601dc48683c107ae157c2b588bd023a30ac5b281df045a017c49643d78b660f021b1c0bb06b323d403b890d04eb0bdc48441198cb218744d8881513ae2f4466e84fd1956046413a408385160d1a03bc0770dd60d8c041839483b7287408f87da81070dac1e08359117a078c0ed88f507ae2424375836302820f7c1f289010a6e047c56383a11dea23dc11c812d16860cbc212842b081a020a1f2c6eb06c60cc21f1cc3711f10f7e15181db11ea0f5c375836307820dac0a086c907be1b8c1ea88f9186e23da1efc701143a144476a87da86b3076c47a811d03b623d4375836307361ae451841db83b623dc1ac86eb06c60dac0a08a310b161adc36f86e10e0a308c52a845d0212046c0994359878222f41b581e307ae0d6462f88d90dd60d8c364853f036224020edc1db117a0dac37583630782162c61b8c1487b72de43cf875d0ae5076e1b580f70782078c29981da87af1bac1b180ba8783037c1e043d586ee16fa1e0c077077b048436443af81be1b221cac1c911b10dd609081c886e7037c362436b913e275444f8363073e0dac0c688f486d7150c18f8a271212317c30a854686c70f94486435987ca0722011cd8b107e212c4228793102e008a03dc07d00f601b61b7806c86a31afc280837307750b0e29983ec82db05c40b6820c8573055c0cc8133032216f2034c465090611941618069057210a417a42c3843a0b0a0aac50102a90d06280844d02a90c9e3b78148864b229444d84b507b50c8e46f8217117502de05b85b086430a041d28dd1042102de05b85ae8633042c08f8132862329ac50e87eb04da2852186c62911810c063328300861734fc66d43078d86006a125c24b01f229da127c24f18790c061288478848f0a2c0ff82468563015c158429f881a06ea14ec561041905be3a689c10bde0dac35240af812e0f4a041c1c50375008e50b87af0da21974124833f0c32349c69e8ee31a36337425685ef1a861abc35680af197a008c0d78dc701060a7c0b785650e16154a0b7c16f02e20a72174c3ef14a10b862b881ef0ff90b7e1b38a471c790b1e70e8220857b08ac02f42bb81320dd204fc0f7013d069e1bb86c0811f023c55f81a6856b1f1c22341c78cda319a036c06d038d076603681d8803f01b400f42a180da0c3214fc06d09d90a7603689ba851b01b42e5427f80da271a13ec06d0e8509ee03689ae84eb01b4742427380da3a9212ac06d1c95090e0368752848301b4709408380da020a06bc06d01ad08be0368d56843701b467b421980da337a106c06d147d07f6036848a83df01b439041eb80da1ca20f3c06d0f95075e03683d6831f01b439f409580da02520acc06d0fc50526036872a822f01b45bd40eb80da063a051c0a317f9023637086df0d721ad46f480eb0c0a02341cc8c7681d703ac2c38149022e17e40f740eb8dbe1b846f480eb022e17e435c80110026005c400808d18761c5c382839b0287144436441178dbe1b846f486b50bfe1bdc36340eb8dc21b7c35b80350012161c28e408d8dbe1b846f4838b01d60a2c04640eb8dbe1b846f486b5051617fc37b8e10813f0cfc1228da11e25023637086df0d6a17fc301866f0ce2004c7214077802e23ea036c0d512f601dc0eb899300da22bc08b86c7013e023407588e8811b22bc0eb808c822f01b4457807701aa25ec29881d71326133c26584c90c2a0874474805d08ea0a2c3b9898b104e050a036c07701aa25ec298806d1236133426584c90a86045c51384e10c2a056427b8a6718f211aa0acc1170a86088c1468d1e81ab14fc109407781aa048403b40d583ae264c0ac898b01be1b3430a865903ae03544c940e984fe03a20acc0df053d03a6074815908960b3c29a848508fe09a413981171d75079613f81ff15a1075e0eb897b099a132c264801712ae1c5c0e486c916b623a4297861501be2754457805d19963c6c20041e18e2e02ea0ebc0ef00ed073e0a2870082cb19640b241b78dba086a0d7c6dd036d06b60d781ac839b14dc2bd41bb8b4a08620c8c5a50b1d00562e18014831315d400a41818afa00520bac583002905ae2c08014828b15fc00a41218e36005206fc53b0029036e106801481931c5400a40a18c9626d204fc4cd099e0282036c0db115e032447484cb01be027c00a806d1326048430a8167051625ec4c58659181e310467d412181b622bc06f809f00da264c00a80c911d213342678ac912f60284075c4cb181d037e06f86c681d3) (q (ReplayFast.packedGroup 6 0x72e14d804c820b287408241438abe29ac0a18121031a28740e5826d04de3b2c09981570fce066440886590da206443768efd042e3b6c776883e839728741d081df0425050e0e58a6b031a28740a180db0982085c31481df01b209b461b88108287050c50e8a6b074209b4099819903220eba0e5c42b0202109c21b80d90396063410883af143a29ac10983a1073609b44088c3719f9084e08f85110571084608e83a105f2067a0d5c36f07de2b9205bc317016e063a07ac0171226016409080bb00b2037c113408b887601da02cc059114203d42a1808a81eb01644ea88a080b3084c29b84e3002e244c48a859700b2243c0d580bb0d8e0724490861511b6017410889110dba093c492825f117e078c2da8803101e285c39a8785062e1c440a880f507ba048c1df828105620abc11f822e84bf14f4047424f8422244400b89130426016448781ab0392236c05d8921122a21ac74f80230ad60d6a108c0171226016448781ab07f62abc12f8eac80b304b461b805901b106ae00b8a530da2165c109845f08b60504271891308ba022c361836b0a26143c04d892108b2185c74f86590ad6351c45f868104220a6c0d581a88137141c36181ff08a600ec110849b0c8a2d22045c31f0115016602c821309c614dc1d1845f122a21ac22d80190b2e07241fb88db04ea017430e892101361d543ad87590fde285c3a588070a4e11dc66d86a909f211040f68c968137084c0e488db0c3a01742718537122a21ac0e6815103c622fc519892504e63a7a02cc213002e24544358a530da201643e987dd0ee6285c04d8735100e073400c8cb50b660fd434185670539016636882130a6e245443580590032165c25983f7049e1fbc4fe81ed1006214c2d98cb50ace15846e3405988ae0d8c46d84570426245443583e1051e087400c859707ee0e3c1b585070a26143c02c892103fe2bec08383b70d81016627185370c2e3a7c23b805904e50dae109802f1242185c1b5438f88ae084c21f846306d62484017c1ff005d0e2e31f822086d71b4410984e30cb23a7c6a3855f0ad61a0445f82211d56399a1b1c21309c614dc1d1891510d60a8c30e80190b2e09d41fb89210cb23a7c3e7827284eb0a2c13a435987ee08641218e2a8427246429f821286ab078c62381be849f3a2466d422781161b2208bc3a50562093c08b408b86aa084c4908359044e228448a886b1d3e157c271861707c2236c2cb808b03ba07b4139408b80ba14dc2718cdb101e201c39a87730116352a113c921044e084c364835906aa138c32c86eb0d96185422f8db90da2116c29885971bce351c2af856b0d0227cc45f820502222ae46bf816902fe0bd40318d5486b701dc29e88be844f1b24113835582420d52113c21312421b241ac84e30cb21bac22f8db90da214c42cb8de70abe15ac45f82051c5204445fa82270a3d0d6600b8a5286ab005c4894213842624621a4c121075d01e603c82e7854629bc173407991a601e418dc1e911ad01e645f80790c2e381c46540798cb226d442587a1107e285c3d789cd06d2231c42f830115e20e3c03c82a485cf28745078a150fd502963808eb9014908de1a28aee81471adc36f86e108921472047c2e7011e0bf41c580a280df14fc03740a38e2e0cc411b811b0212028c3ec42e7811e0c6c29f82e712a90c6e7c38db512250bf606a89548183087400d408f88be023c06082e78e2e08dc08e810901463aaa13bc65d1b490306047845f01821c5c11bc58b04fe0bf2060c38b011e162c084871704fe1c1451886df0692028e2c5871714621c1436f86e10026130c35c86b504fe0d740e4827706aa0b9c0518237063603021aac42b084a32ec0d543498212046c099867a868f1b8c046894a811f0d1c03b808f12260d2420a811106b2257430b86eb09c619740a388e1043a0d5424f893d0d021224657869a86b3162c13f830706e10d260478913068e162c1ad83490a320d6467384bb060e1c121a4c43f0b16117c03b86b709fe281c1a4864b12ba1164298861704a217bc0d48e9d10350d6e2c5851d0a3e1adc1acc30714610d262c68c9d1871023e2c5811d011e24b45b2408f823a117c1a481df0072023c50384bb0bfa1152047c0390b161adc3718ce7011a1b8404784bd13960e9a1a4cb65023a0df47ad83a080ab1b7402a4347868e032451843478b16023406480df039d0b8e372838505c5082e35a820b0dfe3be433d409b83ba0fdc04d41bf8ad62a32094c501027d026e094809b0b3606fa1a0c7770291073e0e787050d6e1b7c54e8516857b01e4578427f811a1c0212fc56f0849070e0e1804c82b719640ad41db8682147a0afc20b1abd052e28c8bf10a3e140415e83d280ef057c1e0814b11ee0dac03b88bd042e0f8a03bc1db06d60f040f18077121a15ac20c41db878201dc486856b02be1b445cc86ed01b219641bc8a5b12120e6c12f81da82bf052c47b8077121a0f041b588f502be148445e427583fe08841ad84690c7e0baa0afc27511b2381c480814b11ee0dac13f89090c2e01dc48686590782138c368821d1562165c00c8c371a8e0f7406c86810442084435a86bd0416057a13fc14b11ee0f041b5862d160e2ac400c8c3703fe0a3c110835b07ba03643ed86451ae109d61ac83490546052c47b83c106d6116c61b831f03ea03620adcbd10c32) (ReplayFast.packedGroup 6 0x29c0cc80a48363026c46b87170361026e0f0809b11a500be05d831f05162ac4017827483c3078407a825b031a226a12dc25b01aa232a12dc0791176078407a80330492186419f82cb049f0b043be41e180f222ec04d82f711a5026e14581e103fe0a2c18f824f01762ac4017c09b005d093e03c8235956211a20ccc6e116620dac17288ce80f306c41ba831b054a01e420b889a80f3066403c80d51196234c17388c3118e217c09d832d0da2196430b84e30b2e006422d821d1d3e351c1fb868104e60cac11080ab05261ad435e8402833318b40cc81e19562077e0ff831f017600ec1c582ea8363005c462419984d203d431681990036235a0ccc2a504d203d41b3821304723cc209dc58501e904e62f484d700c7185c47340598cb2018c422881700b10336066837f04c1018e3648121136a03641bf8ead155e0bd414c813b0272083c0b480cd00c6066426f87ea80b31b2c30a865900d217a42e486a700b208140b18169057604e422d819907620ecc0bf868114420cbc1444199840a0bd406280bd042a259a02cc6cb0c2a19642f486af0d920484563805900d20bdc15b88ba82b709340ad417d84ba07820b2c1550a39050e07b83da826f09140f181b08267041c1c3897902fa3a4a085c03301e904164aa8717130902e65a68d3f1a9500ce0198363020a047c13683a0806700cc0c6871705da0d8c50e80b90aee161c00484390d9214fc2888ac7049e203205cc033046a1c5c1768363143a0634598870107a6143417286b90d6e1b3c00e86e1023a0e6403785970a660c4417d80b903c6109455e8cda806708d4085823904de09b412d81df0286063450e836f026e2b343f381990266055c4088b65119e078c2b58033101605920efc10b072e096c136826f002e08d41088961063a0be44008db903be157c2b585190a3a231429f845917fe3a2c28541df86623a7c4aa410b94b608d406c8a6d0216050c1cc81df143a06341d083110d7e047c7b581e30972207c67e852f0dba15ac174410b94da005c085823484b3115c3e98b188217084406c810b06ee0962085c39d023e042c26a439784da096c0aa436f86fa09b41cb850c83b7076c28c424f8d8e18541b183a107363bd411c826d0d7a0df406c8acd02ae20443ec805d180e1dec1274235846a0eba176c6df07f908d6090823501b20de41764235802e1054090810306de24a41bb83b70216047c209848f0d8208d4636436f819204844b086d106de1d7c20882f886df04841f7836f08c2084220ac017074209b412d812114922002209c1210d7e0bb2208c0df063d0ede09086b905db005c2774077876e01da0a1c14300ed073e17681ce86730bb419c420b85da082a047c2ed011d02960528076838f071c03b44098fbe01da188c31100ed101e792807687570eac03b44018aba01da038c07100ed0f5617683d4817f02fc03b4007800e01da153c2a700ed0ff675c807687530ea403b4101820201da129c2ed04a50d4e1a9807687e316a403b43ed85da0fc21f3cd0b00ed04c60988076876b0bb41da43e588a201da03ac07500ed0f8e5e6807687bf126403b43d785da33821e9ca8100ed0f165f58076878310dc03b40cd819a01da1d2cba100ed0e565e28076810b021403b42d985b201da16ac2d500ed0bce179807685bb0b7403b437385da19f217dc2fb00ed0dae336807686af19ac03b434d85da19ea043c08700ed0b6e16d8076865b0d5c03b427985da09e2181c30300ed0226044807685ff19cc03b42e58cea01da131c26300ed096e12d807684db09b403b427184e201da16bc2d700ed06f60de834c85570bfc03b413f97ea04fc04c859e84bf07dc2e041e185ca01da03dc25f00f6078212fc01d0aee0cb20f0c01d065901ee0eb801d0e2e3be437f8a590c7e19046da853f00f614441d0845b02fe32a415586d280f729bc50e8f6b19c60e8200ec6df091a023445a81e100ee19741b5825f1136075c45186e3114a0fbc60c84a10d9e1adc207885b11520e9c0e4889d0c32092403d85ef066210fc45685170a5e165c00e425f83c2103c04741e1983219d436f848d1661075e1d2889d074e0dcc6da86c703c214bc0b388b5072a22b41e086cf0dbe1b8c60c88a509420e9c3638615081e0dac42d88a9091a097c44d8597003a2cfc03b401d89c619740f98d47104620bc41686830d0a1ebc50b87931016007419e81d687830dac1d383731b6a1b1c0b388ad09c60e940f08395116a1854297840f113a216c45489f904be226c53f8597114a1b746a386830d0a0edc03b833f03e6208c4178825105a1ebc50b8793102a202c00e833d095a075a1dbceb909510e9e38b8372874b005c0f488a6872b08e45e08c59114107ce32e8c0483af138c0eb83c5041a1dc466d894503e50e3e054842480f70dbc409881d0f5e285c3c983c9035e06dc03d81711c720d14178436b86d60dce00b88a686d7037c6da426f84de01da1b1ca6b00ed0c3e352830f0d3502be02f892d0a3a1adc057435b82420dca17cc01712b90ae61f7841081af26dc42287970f5e27341b386d107de2a3c4da8ad90ace035a158c6611a69097612e8076853b277c4da427780260024008843884cb34bc578424f855e0acc140832f02fe327c212423f81aa2612117c2490c360cfc2718276844f30dc06c421384ca01da108c103114d))))) (q (q (q (ReplayFast.packedGroup 6 0x81406482110206116c0fd88e101a2082449440d186ee0a5406841fb85fa07ec4ae4205840a0cc44aa4209986e24f41bc84ee840b25740e488e103f70844019822f03e507e61bb84ee83e703241d741bb8042229a0cfc1ff05160894110831306521a3431f8502830b06140dd4191830a064203cc19f00f106960d2807883cb07e403c4085810a01e20cec19d00f1021e0438078821b043403c411b823601e20c9c19300f1066e0cd807883bf082403c41d9840a01e20e7c58b00f1042608480788113022403c41c38b1201e20bdc17b00f1065e0cb807882ef05dc03c4195832a01e20bcc17900f102de02380b681c3159c070414b9afe052a0dac27f039d04ce2808132835b0e141d541a9802e0fb20d1c28b03bd068630c81f283331b9c4e9418d870a10020c5c01707d101a60348a78823b175408e41898d461a742718661130905d62c3840882e300fc0208b8d10dd05b610e82c482d7128c25385ee82d300f402082ae82c7267c29f8f090332260209fc1a900f104e63308ee482530a744ee40fd834601e2070c4ab0946379a022c0fd13c100a6225802903fe0b3c0f2825d04e20bfc1ab8155087209dc778804501c2155c4fd411f8c3a255208ec357080d04462bc807881d70d9c15e89dc80eb0f1c1e482d102e201d2073c94b182624da071c3b907760a6c0e140cd878e0f24164816c818b091415840bd848a3cc204cc95503622582038c07104c60aaa047c26307c901ae08e8078805f00cc04c818d113a00bc1e1832300d6005c4708717024223cc6c180d511cd01ae0178379143a3bd410b8399023e1f84115806b11e62dfc371840a80d700bc1e18323031a227416183ae805f063444e803301b200bc197834306660d144708a1d018a0334212842b00d6047408f80790fc20dec1cc8229011e23cc1d784df0ece02f2047c1c5011e06ec06f8145039d023e636840c80d700cc06c802f0686238419780cd0856074c21281c5018a23bc50e818d113a02641d0839b158e08e435f837b075e1b1c364805f0c2a14fc28e88e70abe01ac479808f053d01ae2f5806a819b00cc017834311c203144778a1d068a0ccc0c6889d0e2e04844798d8b10961da405e8ac70572237205ec86311c603b408e811f00f21f840f1856b043e03aa017c0330132005c47080bd11e600bc09080c511de362c42380d50e9a239c78e8ba4818b287463e8885142a1f82017c0bd11e61b7406a802f11ce23bc3648df109c6037a05ec01711c2063444e8033011e1c5c03c802f1b6a0ebc1ea852f0a7e165c0f188dd11ce348c72e40998c96198432e88f311de023437f8717013102ce3308ab50b2e0d2204cc01711c101d60fe878a80e720ec0ba818919ce170437f4059837a06b466d402d85ee2382010c05900ea0a8c0108017017a03142ef80e312c201cc04c801712c2117c2a1802d040a38a4088855f02d2048c79084f70b2e14c405985b28133008407180bd00ea005c4b08073018a01e406680d90dba138c00b896112ee225c30d824d0bbe117c2a1845b0b2e14c409489e1173a24ec076809902c605a40918f2109ee149c3fa87ef13fa1d34401885303b102662cb81d309f6083c2da829b05ea200c35e8a170131033603c80bd08be150c03a80170042038c4b0807312ee225c062861b01ce04a409c80cd127504e62ef83a316f203b41118ec90d7e13fc2808867027e0b5c27d8162825314c43cb879f0f3a285c405874d03b1039e271861b049a0a8c32e80e703e5038e07189d481cf14c42cb84e308be20bc412882d0f42205440581390b6616d4357818b072503162a180c51b6a150c010831f133d031600b837105f102f6010801713aa03540824075802e02f40108dbb073e23ca02cc18d01e900862a186eb002e016403a81031226039c0b5811113e6147c534843f018a0be46f48e2d11c200841f883df05d5031600b8103122619646c58845102e031430c84fc81cf005c081891310ee25443688079063e257432c8d8b107e212c4228a170f42205c062824d0c32278426b8f0519ba035435786ad087e25541c98441088603b4079851f051a1c9c2af859d0aa61ed45cd831702e206d41fc40c5802e02f61cf88e080eb01641de40738242275202cc6c900ea1bac6dc839f00e61b4432c86ed01aa2124513880b0c2a063407a80c5017a093402c80ed01cd03163758db9073e063407a86d100e6196437688491016212c3d080d50b66239c4f0892e817b16cc47340999c3a05fa03ac6eb1b720e7c039807503f500b6088802d0a3d01ce2af8261005a15ac03c402d8222081471481690a3229a40168a2708fa01cc04c80c5017a04a40d08215164107ee36881fb0dd901d61cf866104da07ec6ce807500f107ee424880b0b6600bc05fc0d5130101d6330864b02220814714816903f616242bc8075010e00240cf8353164101d60fd857904de01d405f815502ae0c543f3426f9642067c04280d500e509b62af856b00f204441028e2903f70ea46bf8a6917e2068c0fd8401164109862af856b0a3e096e088807883f705540fd420382d601e20f0c3690dae0ac20d8c33f0cc232ca0ccc4e3018d020619f82450101036e06d80788177080c06c40a589b639ba04dc9d7102a34b43328e0080f306c405d88d30136235c03c88bb01aa232c1d789d51136005c11788c505da) (ReplayFast.packedGroup 6 0x1ae41bb837d06f62d6c37f8e7d0fce192c1d08e59047200ac01888ef067e049c45a81d902c22fd403c41278c2a36fc0b38980824701ac1cd411f8232257438b8033023b051406f81b48233103c17c411584ce095c3f3410d844218fc01d4103810e043409f40cd810a021c04b83e3103e0e1c0bc859e819705e440f40c7836e06bc12040b5839e1c0204cc25b03ee0f9a036c3ef00da11140664065936e205c60b405383fe069a028c2970465006e1ae801a805b02140d2400f834a0bcc1e8400580362584007891300ca0144029804b12ba00b400283e080a303544aa806500362584002895110ee259428f851b0abe1afc27f845b00a2055414788e1023e032c2718531016a031c0e1817d00ae30e44ae893d0c6a196436b809916ea379c2208eee8197035403280050a36116c0288155051e238427f851f1aa2003c489801b12c2060461c80e905ee2572028c0d500ca001428d845b09fe354428f80cb016a060461c810300362584002800f12260bdc02840b580ca001428d84ff0a3e157c06a895500362584007891312a221dc0c884e30a62128425f808312ba196430b83090dea229c422884710920e7c40b874d1016238418784c70b5e093405a410392ba03a6145838b0105032e03280050a3613fc28f855f01aa255400d89610406070c2718531187203a408e895d0cb2185c06540e980ca001428f801b12c2080c06a855f12aa198408a86f4819739145ba409992aa257430b801b12c2196404c89b48193093456f84fc80cb01944ae843f0036258406a89550c2e362c04cc01b12c219640078913000a211440b84fd00a10196002831e80af0b6c0c6817b07b1003e002800f00a30f84470400f8546040c0078615023e186427a895c801f0a8c081800f00a2257414581ff09ea00cc1eb801b12c219841088955013201742718537105e25b43c2843f1ba60b2a028c03307ae006c4b0821100a2255402e849480a3003c00d8db90661003e01983d70546006c4b086610422003c02e805700a22554074895d076a1b440b788470ebd003e01983d70546006c4b0800f12aa03a44ae83b5049e0aca007c1f900660f5c151801b12c2117c24a895d08b6067a002c01b0a5e14fc2a180df12aa229c002812d12520194470861d00ba003c07a803301320f5c6378826801f006c06f806511c22584064847b001e2572064c01b01be001403288e10246258449e80c90c9619644ae81a9028e020c4008513026503262a188a7000a04b400d80df00ca2384095896110ee050c065834b04fa280400d896101be14fc4aa8543114e0014096806511c21874271887712a204ac093814301960d2c0a7869b0d0205243b7805d0f0a0abc064828110a2091c08c895c829f208c50b80c88197150c453853f12aa006c06f806511c2017430e84e30a5e25b40658ba48287150c453853f12aa006c06f806511c2017430e84e30a5e0cdc0c5896d019720bc21f87850285032613e887e800b037c00d80050375026e06584df004d001600d8961019225740f980df0a7e001407a803301320b04412402780d63a02002c0050a86229c29f895500ba006c4b080c912ba19640f980df09c614bc4a8887708f609343e7893d02321d5c3be87d5029e05441578477004e03c40ee82810486154449440058a86229c29f895500ba006c4b080c912ba19640f980df09c614bc43b80050a0207d404d851d087e115423b8c5109421f743ea80330f42056c489409b80362584064895d03e6037c29f855f02be03d40198099013620920afc5010a86229c29f895500ba03244ae80df09c6006c4b0852f08f60d5449e81c302220e1c0af8c3883eb150c453853f12aa037c00d89611b060422064c0c911c2003e0d48147001e20020a3c453028e014c02541a98a7e116c14580df0a86229c20d892903ea14220a3c543114e14fc4aa80df0036114c025814704e2244c04c8c030351003e145853f08b607fc11082250652003c280831307062a520fdc6450d1907ce29f80df0036047c0ddc06511c1062e0c5895d051614fc22d81ff04421a0406f895509c6006c4b0830f0d462f8c19b88e08317037c29f895509c6006c4b086170cb20c3a0a3c0330a7e116c14581ff075a020c110851d0c7e094a0a1c543114e14fc4aa805d0c3a2e4c159895d0472012a064c01b01be01966dc81c8803707ec4898065003502e650b87ef025a165c29980b90a4e1a046a640b98fde2734096859700320c845c6409f87ce0552039c53700ba093430c80f703c6375c5a280b90eae1d642b48815100e32ac7778cda80cb08144ae81fb122608740b388e112aa0084453807300ca1704172857709fe358c183883a80e7027c11781cf01be03240da406580ca0324039406582ce255410e88e10286008445383a303f6244c102895d0c2a051c751893d08b6007c076836d1ecd007e36e83690a6e017412683910f2e1e7c3ce8a170eba1dac3998065197a053c1668c0f055e148c00f85cd0bc5051e2af81cf0316078c05c4143925207cc0b3821d11c208144ae81bb028e255429881fb122601740a1812d186e08bc0e78799127a3a8c076825e828f07ec4898543060e229c0a38143186e073c60a420583f6244c145801a83f708440fd8371011a14fc06f845b051607fc1d682251516069c140893d186a24a20fdc2fd08be)) (q (ReplayFast.packedGroup 6 0x5c0028021115a02cc1618026812b01640178017000a0dd402c802f002e001406a80030cba008404a86170142072410e87171562034449d40a1802e001404a84e30042116c0e48717016222e406c85970dba30d46a382810d020caa04aca6f143a05743ec40598006016407a825101aa02fc04a86170601025607a8017000a239c49780cf03c2036202cc017000a016406f8121023a03fc479405981aa005c0028059012a23cc49d8069843a002e14a8ab100d2002a04ac017000a035407a80950006094432e8717014214c42cb8065060a201c42980dd0e21028600b80050e2e035405040598042035407a80950006094432e836700b2225c4bb88f3130a22e429b821d0b2e02e409680190eaa1e5c4018813030e0fd41fb8391029a17a40a480f11a25016600b80050042035407a80950e2e030c0e488e310c6016444e40c381aa005c08280a18392239a04ac0030c2e0054060898481032b0452585b280b3000c271836704a2197429b838d00ca0c143cb879f0f3a201c4138853139a1d744e08237061e01642f785e904aa110c2e680a10e4501f610c8b9a80db089c49d40618006186419f82490cba2e9c1b3806100ca03243ce80fb01e61e3c399808119f21c7a030c0030cba092419f80c30f1e0bc403e82ef067a02043d88619174e0d9c5d8830501921e5c3ce82850506273439989c11726346c03682d30f121e2c3c387390e4e02540fe821900c204bc0b981d5037a1d12061c9b708dd02fe09d8002817b059c05c8796816306cc77a40ab885610940ef809680db01b400140a99cba0362018c291006102863448125050e07341a0408b832a0f42042c6590c320934411882f104a27343d085eb02e2159c0ad406f9172261402e8537000604b43cc403183ca00c2015c1750dfe37240154063877239ec1df40578dfe3be431f834c805b3be41c4402b86d61de2012c017000900560018f0900c5000e001806f133e015c01082c31169000e001802b05460094037899f002a00b441f8a1707d62ac44468334800700ac012801712ba036c0908002805700ac00a88ef00de267c05f802c80570054015892117560be406d8025002a00ac490806f133e04840f08ea71295009602b8937002a009401088b5005a20fc151802b12420fac05c4025805600944904057802e0d244ae402d80de38fc4cf402586ce01bc4cf80bd11dd005600b895d002a022c016894b004a07640ef81e5009a015c050895d083e0212050c95d004a077c0f2804d01161084016894b00de267c015892101da042408d819b13ba1f9c4db82d5108a02841814085916a30dc49b83510a321b0c55880e3053602c202bc95d004a077c0f2804d01161084016812b12950096037899f00562484016894b06d2257400a896f111e008445a802501da042408d89dd057e1f9c3cb879f136e157c2b385610f5e285c42280d7035e32f46fe8937041a0e0405580a9078a3a5447782a9034900964ae8021116a00b44a58015022a009409f80fd010a021c0728c37126e02a41dd849b125900964ae8021116a01bc4cf802b124200b44a583690da200544b7888f0abe044454782bf04ca3c3441f884b109203c407c86350f5e285c3d0880b035e009465e83dd078a23bc11e80c7000213a40f683cb156e1c92016c08b12ba00540158921005a074c0ec841f0842077c0f288b5009a0b5c1e88179032e06540c982ab029614bc361853f027a26042cb8aaf19b6040449b402d92ba00b4061811103863c3437282dd03a224dc073810e805b25741c280570dce1b947868089038606940168122821f257408a810f018600b407e82e302f63c32087c95d022a044478682dd021e0f44091c1770782108a087c021024622d2045c10f1296257404581d9116a00540358126825701bc4cf802b1242157c08881c3033a0994786823905b20aaa087c95d021e022a080c0b91005022e080894b004222d44ae80150116049e61b89368247145400a410f83be079404b83c108490406080895c8187030c073c10902361f9a016c09701ce0f3c016400f82ee003a061c0fd027e05e406140e7810a00b409f817b02f2046c0c687e6802b005409082f8802b048c17c894b01b6022c49b802101be080c45a80150b22043c50280e68247005c4ae80db020101be17c871700dd047e1c2805680df07240938123023e0ce4010864b00de23bc1988f0880df23bc19f802b124222d45d58133039e1c0435b86df00de04aa099c02b124204dc1988980824f0474091c11f05da0b946e48f0c823f36bc08f8f0d0b0e1c1208fc6e10dfd046650e827900be00d4496839a822b070c044813e8187021c3f3406b811607940ef83c1071d00c60ef804c805704644ae8349006223bc015803301862874035839b07421afc1bd805f125a146c2af8162818700ac4cf8033006223bc26f80bf908e1d340d880be806329bc50e815d0fcd00ae08c895d00661c5c08f802b004200c4197833f084a10ac47781c5030a030c0b68a1d022900c608c895d0e2e072408c895d0042048c32588ef116a047c38b81270e0200c41d0823916b636d430a853f025736fc4c04031823200c44ae412782322574019802102460ce445a811f0d721b7c1a3839b186e3c3449b845d0631048e38b86ff0e0a1ae41cd80318a2236d2015c11f0232257438b80330246) (ReplayFast.packedGroup 6 0x1e5401740358a5e14dc03740158006005442889d71b1500be001865900b21b4420780050122024c440834f09c62dda00ac0590ac2159c0ac8003000a00cc07a802f01e208ec00a402f80b2159c2b081eb0f6e035400280330006196407a86d100ca2e6c18b81290746103c06c83f9019e07740dc830b11cd005600580050066000c32c847901e9002e06a861500160052007c02f007e04fc007802705b60c0a018c059000a16546fa85b107ba074c1e2402387f600c41e2401980f6016401e8019127623cc1138005065a00bc05583a5004e008c0f281df083e013416b808f01960f42011c005065a0e9401a842300f2029c1ff8179079a01c40ab4019807a006446e80030cb2016436880d507c20874497852f1562138c30b828f0b2e008c6a386810442172435d807c8033001401e803301ea000c32c801901b226d441f884b139a1ebc50b87a102e203aa00cc07b00b2001403081d303ca077c1e08097009a0b5c1e88193032a065c0bc82ab029614bc29f804910c6165c00c812d07ee0212024c2a70091021602c800311ce005474f84e319b609cc40787350399018603d8061010a001402c801907ba003c2114085800601ec02c855f0a223a7c037c4050d950186001865900f6016436880350abe1bb441f8e9f080a02e2024c08f0a1900f603d803d00b224ec61b893b000a00cc07a836700b2000c06c802f00c201240e981e503be00fc1e08097009a192c16b82ab07a2065c0a58bb90a7e2612030c005006603d449d814100b2000c076805796f202f40374049800a00bc02c807902ee0f0428a8422807b001401e810a807f07940ef83c1012e013416b808b060500f603d8059000a000c23d80d9007a21bc02480230a66165c01f855f006a07940ef83c1009a025c16b83d1032a05e405782aa807f000c30c8659049a0164368806104621bb474f80f101f20384422871f102e337201ec0590006196430c8085038209343688367015a02542b0856700ae021c01f803d00820b7a043c00317a2092c02c80950ace0d9c0ad87a5043604b41ac40578da21e5c04c89cd02e100d6002803501fa04fc29f8179010e116428680570a39025600186190cb2093404a85eb0efa05a204cc05900061e5c3ce8a171382095465581e6812b1b441b380ad00061864126865900c21bb42f580f101f221143d2877d102e086c1ac8cdd022d01ee03d80950132075a04ac07b004222e406a809500d2227204ac0030cb2001401980f5049a025407688370649025606a88ad000a01ac04a81e503be107c0e58062812b016427180030cb21b44002859708ba14c46f3855f027e021c22c816480f7025403d4099839e00140ec825b027e040c04c845915fe147435b809e8133096c0e78541014602640ed409580420e9c00e80b480f701ec02c800300ea1b44010889d043a035432c83e1156222b4297828f09c6185c2cb8d470d0208842e486bb00fa046c084881080fb000c32c80590da2138c6f3855f0a3a10fc22c8183027e1d0440d407b80f6008442d407b80b2022403e853100f5022601088a280fb01d40028059006603d400183670b2e1b4430c807b0cb202b42718de71a8e15842b3868303ce016c03e820d0432216442b81350f5a1db44d4405b8006186402c834b0382016c417807f8f0a2e4a03dc02101aa22b203ac021117101962cb805880c31b4400186590dda212c42287a108dd003e00783c0805f022401740598692009202bc6b709fe0632000c003049a32ac36e800507de2b6477b81ab17f20494141800100ea196c222860902d601fc258403597e2047c09f851f01fa021c0bc8200805f345406640278212046c40f40238212046c4064005802e00141a4802f0da2000c013861909ce016400b800500ae009c001802f054603544408963125e008c06c8a5b1d5a3bd401a829904f101660178003004e186418080f480af00bc36880030dd6009c30c833f0492035432e830101ea008404d883f109621144238a170f0a205c3a68f050362044c11b8189110222b426e868504aa33c415a402f802e00141a48003004e186419f8249002e001401780590042018427181a1104620bc50b878500ae22e449d805d055a0a046b38ead07ba308406c40578006009c27181a1105e1e144118a17002e00140108619067e092406a871708b6082c03d805d055a0a040bf868100ae1b3c65a4061802e008402c802f004e0a8c06a8105125e1b2462c8ac708ba144408c4059804e000c07a805909c6068441380030c32092432e806480b3005c0028021004e000c07a802f0c32092406a865d130a22044b18105125e1b242978065060a29fc41388530b2e32d456080d9034208dc18b83f3091213746e38c431aea1e5a017c027002e001401780f500420164030807b11710186117800280b3005c010802f01ea03544c28105115a1b2461b80d90dc6054a017c003004e1864124865d005e138c64081a0805f009c00186190492035400b80050cba2614440896300c2073c032835d10a602a2013c017000a01640178375012a016401780d50042026c41f8849142e202c01380a109c60f8410e852f1562034445181bf061902864978377111a124a013c003012a016404d88470e9a211440b802f01aa197422d80270c2e138c34d821d051e1a0411085c90d6a1af405285e8804f))) (q (q (ReplayFast.packedGroup 5 0x36044800f00b2237406082c31275000601380f5004a003c002800306ce003400f802100561c5c6e482ed06623c2400b80bb01b200b43cb879d0f42011400e89cd0f5e27040208000802f001401287171b92008400b800f00b21b8c00d87d100ee157c10381e300cd00ae010800f00b2000c45c80f700ad007e01380f5001a00ac06c8021003e01d4060889c8057009c07a800d004200ac01788b88057009400287170dc60304015402f801e0164479821d0ae602e43aa400d801e01642b58d9d109621243d0880b001a016401080d50b6622b2013c0050065003e01280050006003c010802712ee005432c8003004222a421a842f0862016400580d512c614dc2384027839e1c5c5988dc902620f4c17682e5004700442164015800a00cc07a892b06ce22a402c8435086610c44bb86d10e921fc44d5400f800a003c00a871700d500661af80550a6e017412c4015801e001400c8015038e1c5c6e4401580f6003c00a801f986e016200cc00f039e2cc200ac1cf081e006c06c400f8006001400c8015006603d403d801f006223cc126861900b2050406a898500ba003c6df832f0046036436e80030c32016404085b307ba203c2d58034801f016400a807b0032001401980f5003e00c4479805d0a6e192c00780d90dba016427180030b2e16cc526880f0d2601fa007c361001e0e54053401f8006001400c8015006603d4017803111e6093430c855f00f6016444b83a3028203544c2853700ba138c02d8dbf065e0cdc01180d90dba0da422e801f004e03c407c803d09ee1ab428e84d7087e352201ec059000609ac0c787230b9a3b0466e402386c20dfc01140319c0e01a2017c55f0006001400c8015006603d403d80590282192c257864d05c21b6c2ca854d005e23cc00780d90006093430c8059112e0e8c06a89850a6e0174271801f04d603c407c803105960abc19b834b0d2635dc1508d1710a100d621181e500c500c6001877b0f06178c3b585e108ed003e1b0800e805f0014196821d052a034a00ac003000a00cc07a82f70029008e21181df01c5005600c80150006196402c86d10dda212440588470e9a211440b8773107e285c03d8005081e03540058035008e00bc01884dd09c6008c4738cab065a08b2018c059000a16dc18786a503da09ec0218880805f01642ca8031154e239a011c05900f600d400580d50006196436886ed1092202c41f8a1703de079c3ca802f0b2e02da00ac0030032196400280590da2035400580150d0600f473f8d4710a2138c4eb88e7136a008c06c403d80b2000c32c86d10b4e34e200ac05900f6006401a800b01aa159c2b081ef002a) (ReplayFast.packedGroup 4 0x8c0d683130872066413b4005800a00cc00b40318036008c4da8055107d00ae00d8031156200d2003c01b0046007400382348007006c00186cb156200ac020803e807b179c0e083268007006c5588035000600f2020c023044a088414d81fa800303a4000403f80a6000201ec19f000100a60148000806b068c000403384e20002018c2130001001e0038000805f020c000402d811a0002015c3ad0001009e24b8000804707fc000401f8aaa000200ec2eb0001006e1458000802f012c0004015820e0002009ce930001004619d8000801f28e4000400d86ae0002005c2ff000100262278000800b114c000400384d2000600280250002000c38b800d1b920bb400980090045000e00080211152001401980f512ee005400b8003049a003c04e80588003000400b8005004a00cc07a800f00b2000c01080d500161c5c00681d71b920bb40098009002235943dc807280170094000800b01aa00840018005006603d400b824d001e016400d88ad00ea19642b585eb009d006e0018005000200cc07a8017049a003c02c809d112e01cc4c24017804a0084002803101aa2274473801711e61c5c0068dc905da1de200bc00f00b20c24001400d804a00141728e988003009c07a8025001e0164001800110de0224006824d00e6027449780ef1275)) (q (ReplayFast.packedGroup 3 0xcfc11f861d1b7d002600d8023001218fc55882208013000c07a801b0032008c1b982530012005c11c84690272116c07680268033006c01181c9156204343654015800e006c011801d046a007401780390472006c001802506b603d401181c9003e2ac4365815500be088401d849d0c8a004c1b283871e6201b2003c01b0046001c005800d005600a400c8005002a1b9c00b827708d1006606c86dd000603d4012802b000e006c1ad8023006624ec4c288f307de0062019c0f503e20364012802b0c96006c1ad89b5006220fc425884710de24ac49788dd0f5e285c3d0874d0c3a06dc0d7803d0b8d0016002802b0036) (q (ReplayFast.packedGroup 2 0x192c00c889d018a00c4005800d01b22964373800480130094000800711721b4400d835b004600243308aeb107e2ac450b82c68013007400d8001004600ac11a40018036008c3638ab10d9600d4110803b0082127431f8001002200e424d8012800f001c00a80090006009400c864b00360d6c07a88f3048a) (ReplayFast.packedGroup 1 0x21004a000c016801b004607a400087170d8a00dc2348313044a003c0284003800603d4000800711460d9c45c86d10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2327664 : (runProg 6 (evenMask 217) (s2327664,get4 s2327664 0) p2327664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  intro h28 h30 h43 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2327664 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3756,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z794,Z1584,(R Z2589 u122 122)⟩,⟨⟨Z267,Z3915,Z267,Z267⟩,Z917,Z1866,Z2806⟩,⟨⟨Z467,Z4005,Z467,Z467⟩,(R Z1124 u94 94),(R u121 (R u106 Z2100 106) 121),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R Z647 u69 69),Z4108,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u121 Z1276 121),(R u106 Z2368 106),Z3512⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u1 Z814 1),Z1652,Z2676⟩,⟨⟨(R u71 Z328 71),Z3942,(R u71 Z328 71),(R u71 Z328 71)⟩,Z969,Z1905,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z487,Z4028,Z487,Z487⟩,(R u71 Z1167 71),(R u43 Z2175 43),Z3318⟩,⟨⟨Z700,(R Z4160 u51 51),Z700,Z700⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2433 u107 107) u127 127),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z869,Z1724,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z363 71),Z3963,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1020 u92 92),(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z546,Z4052,Z546,Z546⟩,Z1196,(R u106 Z2264 106),Z3385⟩,⟨(R u71 Z733 71),(R Z1393 u123 123),Z2483,Z3617⟩⟩,⟨⟨⟨Z163,Z3898,Z163,Z163⟩,Z901,Z1819,(R u56 Z2768 56)⟩,⟨⟨(R u65 Z421 65),Z3984,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1064,(R u56 Z2027 56),(R u121 Z3137 121)⟩,⟨⟨(R Z593 u92 92),Z4077,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1232 u120 120),Z2332,Z3445⟩,⟨Z770,(R u63 Z1557 63),Z2547,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3761,(R u65 Z23 65),(R u65 Z23 65)⟩,Z798,(R Z1603 u127 127),Z2624⟩,⟨⟨Z293,Z3920,Z293,Z293⟩,(R Z943 u51 51),Z1870,Z2845⟩,⟨⟨(R u106 Z473 106),Z4011,(R u106 Z473 106),(R u106 Z473 106)⟩,(R u7 Z1132 7),(R u106 Z2148 106),(R u63 Z3226 63)⟩,⟨⟨Z659,Z4119,Z659,Z659⟩,Z1282,(R u106 Z2373 106),Z3521⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z840 65),(R Z1657 u92 92),Z2683⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3946,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z991 u28 28),(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨Z499,Z4035,Z499,Z499⟩,(R u71 Z1174 71),(R (R u43 Z2194 43) u59 59),Z3324⟩,⟨(R Z704 u94 94),(R (R Z1364 u28 28) u59 59),Z2439,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z877,(R u106 Z1749 106),Z2748⟩,⟨⟨(R u71 Z368 71),Z3967,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1025,(R u37 (R u7 Z1962 7) 37),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨(R Z567 u28 28),Z4058,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u56 Z1200 56),(R u124 Z2269 124),Z3395⟩,⟨(R u71 Z742 71),(R Z1470 u30 30),Z2488,Z3632⟩⟩,⟨⟨⟨Z184,Z3902,Z184,Z184⟩,Z905,Z1828,Z2784⟩,⟨⟨(R u65 Z431 65),Z3988,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1074 u69 69),(R u56 Z2031 56),(R Z3155 u127 127)⟩,⟨⟨(R Z598 u92 92),Z4084,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1242 57),Z2344,Z3458⟩,⟨Z774,(R u63 Z1563 63),(R Z2563 u58 58),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3769,(R u65 Z32 65),(R u65 Z32 65)⟩,Z802,Z1614,(R Z2645 u123 123)⟩,⟨⟨(R u7 Z303 7),Z3928,(R u7 Z303 7),(R u7 Z303 7)⟩,Z948,(R u101 Z1891 101),(R u56 Z2860 56)⟩,⟨⟨(R u106 Z479 106),Z4018,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u7 Z1145 7),(R u106 Z2156 106),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨⟨(R Z678 u30 30),(R Z4123 u51 51),(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1312 u28 28) u58 58),Z2382,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z849 65),(R u37 (R u1 Z1672 1) 37),(R u124 Z2693 124)⟩,⟨⟨(R u7 Z339 7),Z3950,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z995 u28 28),Z1931,(R u57 Z2928 57)⟩,⟨⟨(R u43 Z506 43),Z4039,(R u43 Z506 43),(R u43 Z506 43)⟩,Z1183,(R u43 Z2228 43),Z3333⟩,⟨(R u7 Z714 7),Z1379,(R Z2458 u64 64),Z3593⟩⟩,⟨⟨⟨Z155,Z3882,Z155,Z155⟩,Z882,(R u106 Z1756 106),(R u56 Z2757 56)⟩,⟨⟨Z387,Z3973,Z387,Z387⟩,(R Z1046 u5 5),(R u101 (R u71 Z1988 71) 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R Z571 u28 28),Z4065,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1209,(R u37 Z2291 37),Z3415⟩,⟨Z754,(R Z1494 u94 94),(R Z2511 u51 51),Z3651⟩⟩,⟨⟨⟨Z189,Z3906,Z189,Z189⟩,Z909,Z1839,Z2797⟩,⟨⟨Z443,(R Z3994 u51 51),Z443,Z443⟩,(R Z1102 u30 30),(R Z2058 u120 120),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z609,Z4092,Z609,Z609⟩,(R u57 Z1250 57),(R Z2354 u42 42),Z3472⟩,⟨Z778,(R u63 Z1568 63),Z2568,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3780,(R u1 Z36 1),(R u1 Z36 1)⟩,Z806,(R (R Z1631 u28 28) u64 64),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z320 71),Z3936,(R u71 Z320 71),(R u71 Z320 71)⟩,Z958,(R u101 Z1898 101),(R u56 Z2875 56)⟩,⟨⟨Z483,Z4022,Z483,Z483⟩,(R u71 Z1158 71),(R (R u106 Z2166 106) u122 122),Z3306⟩,⟨⟨Z685,(R Z4148 u51 51),Z685,Z685⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u43 Z2389 43),Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,Z864,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z344 7),Z3958,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1012,(R u101 Z1936 101),(R u121 Z2941 121)⟩,⟨⟨Z522,(R Z4045 u51 51),Z522,Z522⟩,(R u56 Z1191 56),(R u106 Z2260 106),Z3353⟩,⟨(R u7 Z722 7),(R (R Z1389 u92 92) u123 123),Z2473,Z3613⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,Z894,(R Z1788 u51 51),(R u56 Z2764 56)⟩,⟨⟨(R u1 Z401 1),Z3980,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1053,Z2011,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨Z576,Z4069,Z576,Z576⟩,Z1220,(R u101 Z2311 101),Z3434⟩,⟨Z762,(R Z1498 u94 94),(R u121 Z2525 121),Z3656⟩⟩,⟨⟨⟨Z258,Z3910,Z258,Z258⟩,Z913,Z1850,(R Z2801 u120 120)⟩,⟨⟨Z454,Z4001,Z454,Z454⟩,Z1114,(R u57 (R u43 Z2076 43) 57),Z3187⟩,⟨⟨Z631,Z4100,Z631,Z631⟩,(R u121 Z1268 121),(R u106 Z2362 106),Z3503⟩,⟨Z787,Z1574,Z2580,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,Z795,Z1585,(R Z2591 u122 122)⟩,⟨⟨(R Z269 u5 5),Z3916,(R Z269 u5 5),(R Z269 u5 5)⟩,Z919,Z1867,(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z469,Z4006,Z469,Z469⟩,(R Z1126 u94 94),(R u121 Z2109 121),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R Z651 u69 69),(R Z4109 u51 51),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u121 Z1277 121),Z2369,Z3514⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u1 Z817 1),(R (R Z1653 u92 92) u94 94),Z2677⟩,⟨⟨(R u71 Z330 71),Z3943,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,(R u37 Z1906 37),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z493,(R Z4029 u51 51),Z493,Z493⟩,(R u71 Z1169 71),(R u43 Z2185 43),Z3319⟩,⟨(R Z701 u94 94),Z1341,(R (R Z2434 u107 107) u127 127),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z873,Z1728,(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3964,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1021 u92 92),(R u101 Z1941 101),(R u124 Z3095 124)⟩,⟨⟨Z547,Z4053,Z547,Z547⟩,(R u56 Z1197 56),(R u124 (R u106 Z2265 106) 124),Z3386⟩,⟨(R u71 Z736 71),Z1447,Z2484,Z3618⟩⟩,⟨⟨⟨Z178,Z3899,Z178,Z178⟩,Z902,Z1821,(R u56 Z2769 56)⟩,⟨⟨(R u65 Z422 65),Z3985,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1067,(R u56 Z2028 56),(R u121 Z3138 121)⟩,⟨⟨(R Z595 u92 92),Z4079,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1233 u120 120),Z2333,Z3446⟩,⟨Z771,Z1558,Z2548,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,Z799,(R Z1604 u127 127),(R Z2641 u123 123)⟩,⟨⟨(R Z294 u69 69),Z3925,(R Z294 u69 69),(R Z294 u69 69)⟩,Z944,(R u37 (R Z1888 u5 5) 37),(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u106 Z476 106),(R Z4012 u51 51),(R u106 Z476 106),(R u106 Z476 106)⟩,(R u7 Z1135 7),(R u106 Z2150 106),(R u63 Z3231 63)⟩,⟨⟨Z665,Z4120,Z665,Z665⟩,Z1288,(R u106 Z2374 106),Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z843 65),(R (R Z1658 u92 92) u94 94),(R u124 Z2687 124)⟩,⟨⟨Z334,Z3947,Z334,Z334⟩,(R Z992 u28 28),(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨(R u43 Z500 43),Z4036,(R u43 Z500 43),(R u43 Z500 43)⟩,(R u71 Z1175 71),(R (R u43 Z2195 43) u59 59),Z3325⟩,⟨Z705,(R (R Z1365 u28 28) u59 59),Z2450,Z3578⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z878,(R u106 Z1752 106),Z2753⟩,⟨⟨(R u71 Z369 71),Z3968,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1028,(R u37 (R u7 Z1971 7) 37),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z568,Z4059,Z568,Z568⟩,(R u56 Z1201 56),(R u37 Z2278 37),Z3397⟩,⟨(R u71 Z745 71),(R Z1472 u30 30),(R u57 Z2493 57),Z3633⟩⟩,⟨⟨⟨Z185,Z3903,Z185,Z185⟩,Z906,Z1829,Z2786⟩,⟨⟨Z436,Z3989,Z436,Z436⟩,(R Z1075 u69 69),Z2033,Z3158⟩,⟨⟨Z599,Z4089,Z599,Z599⟩,(R u57 Z1244 57),Z2345,Z3463⟩,⟨Z775,Z1564,(R Z2565 u58 58),Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,Z803,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z312 7),(R Z3929 u51 51),(R u7 Z312 7),(R u7 Z312 7)⟩,Z950,(R u101 Z1892 101),(R u56 Z2863 56)⟩,⟨⟨Z480,Z4019,Z480,Z480⟩,(R u7 Z1146 7),(R u106 Z2158 106),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z679,Z4128,Z679,Z679⟩,(R (R Z1313 u30 30) u58 58),(R u43 Z2383 43),Z3534⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3835,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z851 65),(R u37 (R u1 Z1677 1) 37),(R Z2696 u120 120)⟩,⟨⟨(R u7 Z341 7),Z3953,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z996 u28 28),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u43 Z509 43),Z4040,(R u43 Z509 43),(R u43 Z509 43)⟩,(R u56 Z1186 56),(R u43 Z2230 43),Z3335⟩,⟨(R u7 Z716 7),Z1381,(R Z2459 u64 64),Z3596⟩⟩,⟨⟨⟨Z156,Z3883,Z156,Z156⟩,Z884,(R u106 Z1758 106),Z2758⟩,⟨⟨(R u1 Z389 1),Z3974,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1049 u5 5),(R u101 (R u71 Z1997 71) 101),(R u57 Z3110 57)⟩,⟨⟨(R Z572 u28 28),Z4066,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1210,Z2299,Z3425⟩,⟨Z758,(R Z1495 u94 94),(R u121 Z2516 121),Z3652⟩⟩,⟨⟨⟨Z190,Z3907,Z190,Z190⟩,Z910,Z1841,Z2798⟩,⟨⟨Z446,Z3997,Z446,Z446⟩,Z1105,(R Z2060 u120 120),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z612,(R Z4093 u51 51),Z612,Z612⟩,(R u57 Z1251 57),(R u106 Z2356 106),Z3477⟩,⟨Z779,(R u63 Z1569 63),Z2570,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3782,(R u1 Z37 1),(R u1 Z37 1)⟩,Z808,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2663⟩,⟨⟨(R u71 Z321 71),Z3939,(R u71 Z321 71),(R u71 Z321 71)⟩,Z961,(R u101 Z1899 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u106 Z484 106),Z4023,(R u106 Z484 106),(R u106 Z484 106)⟩,(R u71 Z1161 71),(R (R u106 Z2167 106) u122 122),(R u124 Z3309 124)⟩,⟨⟨Z689,Z4151,Z689,Z689⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u63 Z2392 63),Z3566⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,Z865,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37)⟩,⟨⟨Z360,Z3960,Z360,Z360⟩,(R Z1017 u92 92),(R u101 Z1937 101),(R u121 Z2942 121)⟩,⟨⟨Z525,Z4048,Z525,Z525⟩,Z1193,(R u124 (R u106 Z2261 106) 124),Z3372⟩,⟨(R u7 Z723 7),(R (R Z1390 u92 92) u123 123),Z2475,Z3614⟩⟩,⟨⟨⟨Z160,Z3895,Z160,Z160⟩,Z895,(R Z1813 u107 107),(R u56 Z2765 56)⟩,⟨⟨Z410,Z3981,Z410,Z410⟩,Z1054,(R u56 Z2023 56),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z581,Z4072,Z581,Z581⟩,Z1222,(R u101 Z2320 101),Z3436⟩,⟨Z764,Z1499,(R u121 Z2529 121),Z3658⟩⟩,⟨⟨⟨Z261,Z3912,Z261,Z261⟩,Z914,Z1853,(R Z2802 u120 120)⟩,⟨⟨Z457,Z4002,Z457,Z457⟩,Z1115,(R u57 (R u43 Z2080 43) 57),Z3198⟩,⟨⟨Z635,Z4103,Z635,Z635⟩,(R u121 Z1270 121),Z2365,Z3508⟩,⟨Z788,Z1580,Z2583,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1590,(R Z2592 u122 122)⟩,⟨⟨Z287,Z3918,Z287,Z287⟩,Z922,Z1868,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u106 Z470 106),Z4007,(R u106 Z470 106),(R u106 Z470 106)⟩,(R Z1127 u94 94),(R u106 Z2144 106),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z652,Z4112,Z652,Z652⟩,(R u121 Z1279 121),Z2371,Z3515⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u1 Z823 1),(R (R Z1654 u92 92) u94 94),(R u124 Z2681 124)⟩,⟨⟨(R u71 Z331 71),Z3944,(R u71 Z331 71),(R u71 Z331 71)⟩,Z971,(R u37 Z1907 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z496,Z4032,Z496,Z496⟩,(R u71 Z1171 71),(R (R u43 Z2191 43) u59 59),Z3321⟩,⟨(R Z702 u94 94),Z1358,Z2435,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z875,Z1731,(R u101 Z2740 101)⟩,⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1022 u92 92),Z1957,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z551,Z4054,Z551,Z551⟩,(R u56 Z1198 56),(R u124 Z2266 124),Z3388⟩,⟨(R u71 Z739 71),Z1461,Z2486,Z3619⟩⟩,⟨⟨⟨Z181,Z3900,Z181,Z181⟩,Z903,Z1822,Z2771⟩,⟨⟨(R u65 Z424 65),Z3986,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),Z2029,(R u121 Z3149 121)⟩,⟨⟨(R Z596 u92 92),Z4080,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1235,Z2339,Z3449⟩,⟨Z772,(R u63 Z1560 63),Z2560,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,Z800,(R Z1605 u127 127),(R Z2642 u123 123)⟩,⟨⟨(R Z295 u69 69),Z3926,(R Z295 u69 69),(R Z295 u69 69)⟩,Z945,(R u101 Z1889 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z477,Z4015,Z477,Z477⟩,(R u7 Z1137 7),(R u106 Z2152 106),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨Z667,Z4121,Z667,Z667⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2375,Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z845 65),Z1659,(R u124 Z2688 124)⟩,⟨⟨(R u7 Z335 7),Z3948,(R u7 Z335 7),(R u7 Z335 7)⟩,Z993,(R u37 Z1912 37),(R u57 Z2926 57)⟩,⟨⟨(R u43 Z503 43),Z4037,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1177,(R (R u43 Z2196 43) u59 59),Z3327⟩,⟨(R u7 Z710 7),(R (R Z1366 u28 28) u59 59),Z2453,Z3579⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,Z879,(R u106 Z1753 106),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z370 71),Z3969,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1032,(R u37 (R u7 Z1973 7) 37),(R u124 (R (R Z3104 u92 92) u122 122) 124)⟩,⟨⟨(R Z569 u28 28),(R Z4060 u51 51),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u56 Z1202 56),(R u37 Z2281 37),Z3401⟩,⟨(R u71 Z748 71),Z1487,(R u57 Z2497 57),Z3635⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,Z907,Z1831,Z2788⟩,⟨⟨Z440,Z3992,Z440,Z440⟩,Z1076,Z2048,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z602,Z4090,Z602,Z602⟩,(R u57 Z1245 57),Z2349,Z3467⟩,⟨Z776,Z1565,(R Z2566 u58 58),Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3776,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z804,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2647⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3930 u51 51),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z952,(R u101 Z1895 101),(R u56 Z2866 56)⟩,⟨⟨(R u106 Z481 106),Z4020,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u7 Z1148 7),(R u106 Z2161 106),(R u124 Z3302 124)⟩,⟨⟨Z680,Z4129,Z680,Z680⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2385 63),Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3841,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u65 Z853 65),(R u37 (R u1 Z1678 1) 37),Z2700⟩,⟨⟨(R u7 Z342 7),Z3954,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1006,(R u101 Z1933 101),(R u121 Z2939 121)⟩,⟨⟨(R u43 Z512 43),Z4043,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1187,(R u43 Z2232 43),Z3339⟩,⟨(R u7 Z719 7),Z1384,(R Z2460 u64 64),Z3609⟩⟩,⟨⟨⟨Z157,Z3884,Z157,Z157⟩,Z891,Z1761,Z2760⟩,⟨⟨(R u1 Z392 1),(R Z3975 u51 51),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1050,(R u101 (R u71 Z1999 71) 101),(R u57 Z3111 57)⟩,⟨⟨Z573,Z4067,Z573,Z573⟩,Z1213,(R u101 Z2307 101),Z3432⟩,⟨Z759,(R Z1496 u94 94),(R u121 Z2519 121),Z3653⟩⟩,⟨⟨⟨Z191,Z3908,Z191,Z191⟩,Z911,Z1843,Z2799⟩,⟨⟨Z451,Z3999,Z451,Z451⟩,Z1109,(R Z2061 u120 120),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z621 u5 5),(R Z4094 u51 51),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u57 Z1253 57),Z2358,Z3500⟩,⟨Z780,(R u63 Z1571 63),Z2574,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3783,(R u1 Z38 1),(R u1 Z38 1)⟩,Z809,Z1641,(R u56 Z2666 56)⟩,⟨⟨(R u71 Z322 71),Z3940,(R u71 Z322 71),(R u71 Z322 71)⟩,Z964,(R u101 Z1901 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨(R u106 Z485 106),Z4024,(R u106 Z485 106),(R u106 Z485 106)⟩,(R u71 Z1163 71),(R (R u106 Z2168 106) u122 122),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z693,(R Z4153 u51 51),Z693,Z693⟩,(R (R Z1338 u92 92) u122 122),(R u63 (R u43 Z2394 43) 63),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z866,(R u101 (R u65 Z1704 65) 101),Z2722⟩,⟨⟨(R u71 Z361 71),Z3961,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1018 u92 92),(R u101 Z1938 101),(R u121 Z2943 121)⟩,⟨⟨(R Z541 u107 107),Z4050,(R Z541 u107 107),(R Z541 u107 107)⟩,Z1194,(R u106 Z2262 106),Z3382⟩,⟨(R u7 Z725 7),(R (R Z1391 u92 92) u123 123),Z2477,Z3615⟩⟩,⟨⟨⟨Z161,Z3896,Z161,Z161⟩,Z897,(R Z1817 u107 107),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z415 65),Z3982,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1058,(R u56 Z2025 56),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z585,Z4073,Z585,Z585⟩,Z1225,Z2325,Z3437⟩,⟨Z765,Z1553,(R u121 Z2532 121),Z3660⟩⟩,⟨⟨⟨Z264,Z3913,Z264,Z264⟩,Z915,Z1860,(R Z2803 u120 120)⟩,⟨⟨(R Z462 u42 42),Z4003,(R Z462 u42 42),(R Z462 u42 42)⟩,Z1121,(R u57 Z2083 57),(R Z3205 u122 122)⟩,⟨⟨Z644,Z4104,Z644,Z644⟩,(R u121 Z1271 121),(R u106 Z2366 106),Z3509⟩,⟨Z790,Z1581,Z2586,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1591,(R Z2593 u122 122)⟩,⟨⟨Z290,Z3919,Z290,Z290⟩,(R Z940 u51 51),Z1869,(R u63 Z2821 63)⟩,⟨⟨Z472,Z4010,Z472,Z472⟩,(R Z1128 u94 94),(R u106 Z2145 106),(R u63 Z3225 63)⟩,⟨⟨Z653,Z4118,Z653,Z653⟩,(R u121 Z1280 121),(R u106 Z2372 106),Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,Z833,(R (R Z1655 u92 92) u94 94),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z332 71),Z3945,(R u71 Z332 71),(R u71 Z332 71)⟩,Z973,(R u37 Z1908 37),(R u57 Z2923 57)⟩,⟨⟨(R u43 Z497 43),Z4034,(R u43 Z497 43),(R u43 Z497 43)⟩,(R u71 Z1172 71),(R (R u43 Z2193 43) u59 59),Z3322⟩,⟨(R Z703 u94 94),(R (R Z1363 u28 28) u59 59),Z2437,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z876,(R Z1734 u42 42),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z367 71),Z3966,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1023,Z1958,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z557,Z4055,Z557,Z557⟩,Z1199,(R u124 Z2268 124),Z3390⟩,⟨(R u71 Z740 71),(R Z1469 u30 30),Z2487,Z3620⟩⟩,⟨⟨⟨Z182,Z3901,Z182,Z182⟩,Z904,Z1823,Z2772⟩,⟨⟨(R u65 Z428 65),Z3987,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1073 u69 69),(R u56 Z2030 56),(R u121 Z3150 121)⟩,⟨⟨(R Z597 u92 92),Z4082,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1239 57),Z2343,Z3456⟩,⟨Z773,(R u63 Z1562 63),(R Z2562 u58 58),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3764,(R u65 Z31 65),(R u65 Z31 65)⟩,Z801,Z1606,(R Z2644 u123 123)⟩,⟨⟨(R Z296 u69 69),Z3927,(R Z296 u69 69),(R Z296 u69 69)⟩,Z947,(R u101 Z1890 101),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z478,Z4017,Z478,Z478⟩,(R u7 Z1139 7),(R u106 Z2154 106),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z675 u30 30),(R Z4122 u51 51),(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2379,Z3530⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z847 65),(R u37 (R u1 Z1666 1) 37),Z2689⟩,⟨⟨(R u7 Z338 7),Z3949,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z994 u28 28),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨Z505,Z4038,Z505,Z505⟩,Z1182,Z2223,Z3328⟩,⟨(R u7 Z713 7),(R Z1367 u59 59),(R Z2456 u64 64),Z3589⟩⟩,⟨⟨⟨Z153,Z3881,Z153,Z153⟩,Z880,(R u106 Z1755 106),(R u56 Z2755 56)⟩,⟨⟨Z386,Z3970,Z386,Z386⟩,Z1041,(R u37 (R u7 Z1974 7) 37),Z3105⟩,⟨⟨(R Z570 u28 28),Z4063,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1203,(R u37 Z2285 37),Z3412⟩,⟨(R u71 Z751 71),Z1489,(R u57 Z2506 57),Z3645⟩⟩,⟨⟨⟨Z188,Z3905,Z188,Z188⟩,Z908,Z1837,Z2796⟩,⟨⟨Z441,Z3993,Z441,Z441⟩,(R Z1098 u30 30),Z2055,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z605,Z4091,Z605,Z605⟩,(R u57 Z1248 57),(R Z2351 u42 42),Z3469⟩,⟨Z777,(R u63 Z1566 63),(R Z2567 u58 58),Z3716⟩⟩⟩,⟨⟨⟨⟨Z35,Z3778,Z35,Z35⟩,Z805,(R (R Z1630 u30 30) u64 64),(R u56 Z2659 56)⟩,⟨⟨(R u71 Z319 71),Z3935,(R u71 Z319 71),(R u71 Z319 71)⟩,Z954,(R u101 Z1896 101),(R u56 Z2869 56)⟩,⟨⟨(R u106 Z482 106),Z4021,(R u106 Z482 106),(R u106 Z482 106)⟩,(R u7 Z1149 7),(R (R u106 Z2164 106) u122 122),(R u124 Z3303 124)⟩,⟨⟨Z682,Z4147,Z682,Z682⟩,Z1322,(R u63 (R u43 Z2388 43) 63),Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z859,(R u101 (R u65 Z1692 65) 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z343 7),(R Z3955 u51 51),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1009,(R u101 Z1934 101),(R u121 Z2940 121)⟩,⟨⟨Z514,Z4044,Z514,Z514⟩,(R u56 Z1189 56),Z2241,Z3341⟩,⟨(R u7 Z720 7),(R Z1388 u92 92),(R Z2461 u64 64),Z3610⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,Z892,Z1765,Z2762⟩,⟨⟨(R u1 Z398 1),Z3978,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1051,(R u101 (R u71 Z2000 71) 101),(R u57 Z3112 57)⟩,⟨⟨Z574,Z4068,Z574,Z574⟩,Z1219,(R u101 Z2310 101),Z3433⟩,⟨Z761,(R Z1497 u94 94),(R u121 Z2523 121),Z3654⟩⟩,⟨⟨⟨Z247,Z3909,Z247,Z247⟩,Z912,Z1844,(R Z2800 u120 120)⟩,⟨⟨Z452,Z4000,Z452,Z452⟩,Z1112,Z2064,Z3186⟩,⟨⟨Z628,Z4099,Z628,Z628⟩,(R u121 Z1265 121),(R u106 Z2361 106),Z3501⟩,⟨Z785,(R u63 Z1572 63),Z2579,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3801,(R u1 Z39 1),(R u1 Z39 1)⟩,Z811,Z1642,(R u124 Z2675 124)⟩,⟨⟨(R u71 Z327 71),Z3941,(R u71 Z327 71),(R u71 Z327 71)⟩,Z966,(R u101 (R Z1904 u69 69) 101),(R u56 Z2882 56)⟩,⟨⟨(R u106 Z486 106),Z4027,(R u106 Z486 106),(R u106 Z486 106)⟩,(R u71 Z1165 71),(R (R u106 Z2169 106) u122 122),Z3317⟩,⟨⟨(R Z699 u94 94),Z4156,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1339 u94 94) u122 122),(R u63 (R u43 Z2401 43) 63),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z868,Z1712,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z362 71),Z3962,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1019,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨⟨(R Z545 u107 107),Z4051,(R Z545 u107 107),(R Z545 u107 107)⟩,(R u56 Z1195 56),(R u124 (R u106 Z2263 106) 124),Z3384⟩,⟨Z728,(R (R Z1392 u92 92) u123 123),Z2482,Z3616⟩⟩,⟨⟨⟨Z162,Z3897,Z162,Z162⟩,Z899,Z1818,(R u56 Z2767 56)⟩,⟨⟨(R u65 Z418 65),Z3983,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1060,Z2026,(R u121 Z3136 121)⟩,⟨⟨Z587,(R Z4074 u51 51),Z587,Z587⟩,(R Z1231 u120 120),Z2329,Z3439⟩,⟨Z768,Z1554,Z2541,Z3661⟩⟩,⟨⟨⟨Z265,Z3914,Z265,Z265⟩,Z916,Z1865,(R Z2805 u120 120)⟩,⟨⟨(R Z465 u42 42),Z4004,(R Z465 u42 42),(R Z465 u42 42)⟩,(R Z1123 u94 94),(R u121 (R u106 Z2096 106) 121),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z646 u69 69),Z4107,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u121 Z1274 121),(R u106 Z2367 106),Z3510⟩,⟨Z791,Z1582,(R Z2588 u122 122),Z3746⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2327664 ok2327664)
