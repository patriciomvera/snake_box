import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2451640 : Store4 := (node (node (node (node (node (lf 286725) (lf 1400875) (lf 51682885648406) (lf 8523833435)) (node (lf 5436088337) (lf 303125) (lf 1008927827197329564) (lf 3211583)) (node (lf 13745439023113) (lf 680003) (lf 495453140528414790) (lf 94568200896536)) (node (lf 87045020344130017658339344) (lf 5436448837) (lf 132507057823917) (lf 13087801408))) (node (node (lf 10000343173) (lf 1062946280693907620) (lf 136903762043081) (lf 140754602934462)) (node (lf 3025491222364862709779) (lf 8254873627) (lf 122610245099679) (lf 3293515)) (node (lf 972861642219094152) (lf 125907840344261) (lf 66528037642341) (lf 13087506460)) (node (lf 123708011454617) (lf 647239) (lf 132507192090855) (lf 15435874371))) (node (node (lf 40133852209157) (lf 16040452267) (lf 6376104027) (lf 3252619)) (node (lf 86321931657363) (lf 11658900736126495326236) (lf 141302345474265) (lf 3244397)) (node (lf 121506572181645) (lf 8486430125394151096454) (lf 136905372803273) (lf 109962706092076)) (node (lf 11611185315) (lf 132506252353741) (lf 508966138500743216) (lf 16644694136))) (node (node (lf 918828892453707908) (lf 106114751766673) (lf 68725987057741) (lf 3195163)) (node (lf 84023517546408279781031942) (lf 140200686117023) (lf 57731139264549) (lf 475143)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 62129722712109) (lf 12885426234)) (node (lf 12282355879) (lf 1744981) (lf 811091) (lf 136354743648356)))) (node (node (node (lf 1204357) (lf 129204361732267) (lf 122610110881943) (lf 8389501021)) (node (lf 10805715085) (lf 34638307581975) (lf 69825498701915) (lf 3178821)) (node (lf 13745371906056) (lf 1613893) (lf 130857454854342) (lf 10201096216)) (node (lf 123705863954589) (lf 7315497029) (lf 1080994218401956012) (lf 117660629778496))) (node (node (lf 13221601413) (lf 1433647) (lf 136904298930389) (lf 141304358969537)) (node (lf 84672462880915) (lf 483357) (lf 9371950412022486253726) (lf 3277139)) (node (lf 10404224882845128286226) (lf 125908377247941) (lf 128108608659657) (lf 117658213859356)) (node (lf 3615787041520735256611) (lf 1695943) (lf 140203907735727) (lf 1597564))) (node (node (lf 9731907717) (lf 8781505959783715651750) (lf 14967087323) (lf 3326211)) (node (lf 117108525703317) (lf 34638576148511) (lf 9445746397716005191888) (lf 3285391)) (node (lf 990879889489084556) (lf 44535120437257) (lf 9150666052579048063176) (lf 117659287601196)) (node (lf 15369347237) (lf 132506252353681) (lf 141303419363561) (lf 125358553464916))) (node (node (lf 1187975) (lf 16174686353) (lf 68725718556701) (lf 3178785)) (node (lf 100615985504407) (lf 1581121) (lf 57731139018789) (lf 13422362631)) (node (lf 12819095707) (lf 8560262142083443753096) (lf 62129722662957) (lf 647226)) (node (lf 8486322024707295297670) (lf 50583239802948) (lf 2040037) (lf 136355548954736)))) (node (node (node (lf 1335443) (lf 3288703013) (lf 118761685827734) (lf 69826438225983)) (node (lf 14026940553) (lf 34088551759894) (lf 105784551419033653416149022) (lf 3293509)) (node (lf 119307280507029) (lf 46734143692805) (lf 130857387475110) (lf 116558433779736)) (node (lf 88521223381137) (lf 15906513101) (lf 69826572574827) (lf 13423370312))) (node (node (lf 188423) (lf 4228243499) (lf 136904298930377) (lf 141303956250817)) (node (lf 46731190509587) (lf 532525) (lf 53332622934096) (lf 3244381)) (node (lf 120407194837147) (lf 8412670172895966150788) (lf 16175145191) (lf 136349911810076)) (node (lf 93469629776035) (lf 53331750395977) (lf 8855513644349823500462) (lf 125357748158536))) (node (node (lf 110511187435657) (lf 11879702701) (lf 1810525) (lf 3162383)) (node (lf 1237015) (lf 69823216672815) (lf 9445746397715736690848) (lf 3187075)) (node (lf 4228128799) (lf 468418346611146760) (lf 8255299691) (lf 139649520484396)) (node (lf 1368103) (lf 8855446076609906966672) (lf 9445818464107210014896) (lf 139652204838996))) (node (node (lf 1433735) (lf 417827) (lf 123709890978005) (lf 3326247)) (node (lf 118208171532435) (lf 106115624206496) (lf 468429893160960036) (lf 14362402902)) (node (lf 14966841503) (lf 1679555) (lf 68726792429645) (lf 15033172026)) (node (lf 11879637129) (lf 121510599237829) (lf 2039929) (lf 139654620758136)))) (node (node (node (lf 2483101701) (lf 130303739125925) (lf 119311441764505) (lf 69826371108926)) (node (lf 1204243) (lf 12752183446) (lf 140202833862871) (lf 3162443)) (node (lf 119307280490633) (lf 97926090784102505085681668) (lf 57731273498697) (lf 94568469331996)) (node (lf 123705863938193) (lf 13758931085) (lf 69826438324327) (lf 14362001475))) (node (node (lf 1237127) (lf 7449600047) (lf 9150593986187843240136) (lf 3162371)) (node (lf 1677893637) (lf 368669) (lf 123710025212121) (lf 3244383)) (node (lf 18143888236565) (lf 98531217785703672605851654) (lf 132506789388489) (lf 11543199788)) (node (lf 3020201989) (lf 53331750363153) (lf 62129856946257) (lf 14228774996))) (node (node (lf 95118293082253) (lf 132504104607919) (lf 68725718605909) (lf 3293455)) (node (lf 47832447000599) (lf 106115691372719) (lf 6778806307) (lf 10469212167)) (node (lf 4228112407) (lf 114912455598217) (lf 16040943787) (lf 109963377180726)) (node (lf 10847144907794593103878) (lf 6107619411) (lf 9445818463007429755056) (lf 14362312790))) (node (node (lf 2214731785) (lf 3691405331) (lf 123709890928797) (lf 3326257)) (node (lf 7895918115861830975622) (lf 1153027620231053472) (lf 1892455) (lf 1015815)) (node (lf 53328528793625) (lf 1794243) (lf 132507057873125) (lf 16643981370)) (node (lf 1044931881714614408) (lf 1761367) (lf 8389615723) (lf 1044931881714614408))))) (node (node (node (node (lf 286739) (lf 10994736874783114616866) (lf 47834259308566) (lf 8523833403)) (node (lf 5436219409) (lf 3355738132) (lf 995415378645057692) (lf 3277119)) (node (lf 18143619768329) (lf 811075) (lf 495453140528414758) (lf 100065759117336)) (node (lf 87046201075363972919820304) (lf 6241787981) (lf 132507057627309) (lf 109964048269376))) (node (node (lf 11074084997) (lf 8707655931444491223180) (lf 119311441666201) (lf 1153061708313116862)) (node (lf 10134659219) (lf 4501284809600976371738) (lf 140202699612319) (lf 3342667)) (node (lf 972865490711134344) (lf 125908377215173) (lf 62129454227529) (lf 109961632350236)) (node (lf 123708011454609) (lf 778319) (lf 140203907735787) (lf 16107724912))) (node (node (lf 40133852274697) (lf 12819226791) (lf 6241869907) (lf 3260675)) (node (lf 117108257235091) (lf 1564735) (lf 141302345474257) (lf 3309933)) (node (lf 720662262378037388) (lf 8486466157489704943750) (lf 16712081641) (lf 11543371820)) (node (lf 15369281699) (lf 132506252353737) (lf 132507192107241) (lf 1015887))) (node (node (lf 253969) (lf 132504104607917) (lf 53332555702301) (lf 3244315)) (node (lf 87421443301523) (lf 140200551833775) (lf 59930162520133) (lf 1105978)) (node (lf 12819112095) (lf 8560226109437932765320) (lf 68726792478821) (lf 548922)) (node (lf 15503581351) (lf 51132995625029) (lf 811059) (lf 15301836900)))) (node (node (node (lf 1335429) (lf 129204227498147) (lf 119311441649815) (lf 68727664902236)) (node (lf 14026940557) (lf 34088551858214) (lf 69825498701911) (lf 3195205)) (node (lf 17593863946248) (lf 46734412161093) (lf 130857454854310) (lf 13087473688)) (node (lf 106113677910169) (lf 7315628109) (lf 1067481769849749676) (lf 131954281152576))) (node (node (lf 11074183301) (lf 3288719399) (lf 123709622493337) (lf 141304358904033)) (node (lf 1220629) (lf 1024059) (lf 1843297) (lf 3342675)) (node (lf 10404368998033204142098) (lf 125908377182341) (lf 15638257893) (lf 125354795368476)) (node (lf 11208532131) (lf 1827023) (lf 140203773485287) (lf 17047249022))) (node (node (lf 10268778629) (lf 62125695688749) (lf 14832853147) (lf 3350935)) (node (lf 117108257235077) (lf 69823216705591) (lf 8302034753247350751392) (lf 3309935)) (node (lf 990879889489035404) (lf 468418346611163204) (lf 1925227) (lf 131952938975276)) (node (lf 15369281669) (lf 8855446076609906966728) (lf 141303419363537) (lf 131955623329876))) (node (node (lf 1302673) (lf 132504104607889) (lf 105180088500219139439820828) (lf 3211559)) (node (lf 118208171548823) (lf 141300197744817) (lf 59930162274341) (lf 13422878792)) (node (lf 14966579355) (lf 745549) (lf 68727060930637) (lf 1695802)) (node (lf 11879637157) (lf 50583239802900) (lf 2040021) (lf 16107143280)))) (node (node (node (lf 1597587) (lf 7315267629) (lf 122060220711062) (lf 69827176546398)) (node (lf 11879587985) (lf 105015642742935) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 88520954929289) (lf 55530236715013) (lf 1908841) (lf 117657945423896)) (node (lf 106113677893785) (lf 14027432077) (lf 69826572574823) (lf 1695939))) (node (node (lf 319495) (lf 7449468971) (lf 123709622395033) (lf 141303956119745)) (node (lf 5704425491) (lf 532509) (lf 53332622934048) (lf 3277149)) (node (lf 120407060603027) (lf 1630279) (lf 136904835915977) (lf 10469998620)) (node (lf 1351717) (lf 62128917192781) (lf 9372026984762365821102) (lf 136352864600136))) (node (node (lf 13490069641) (lf 106114751783085) (lf 53332555817045) (lf 3211535)) (node (lf 17044108140563) (lf 69823216672799) (lf 9445746396616225063072) (lf 3219847)) (node (lf 6375612447) (lf 110514274869385) (lf 7449960491) (lf 12214288438)) (node (lf 56628540137507) (lf 5839167571) (lf 8892402629997261095088) (lf 125358687682646))) (node (node (lf 1433759) (lf 417811) (lf 123709890977949) (lf 3195179)) (node (lf 118209782145171) (lf 140750441922736) (lf 486444291670442020) (lf 15301927012)) (node (lf 8191210140627843104918) (lf 1794253) (lf 68726792429613) (lf 15301640250)) (node (lf 15637815461) (lf 14564368533) (lf 141303956185305) (lf 17046683772)))) (node (node (node (lf 4630585349) (lf 130303739125901) (lf 123709622509769) (lf 141304358887647)) (node (lf 1812111379) (lf 12282282134) (lf 123710025162911) (lf 3195211)) (node (lf 119307817394313) (lf 97926681079912863791333380) (lf 66528037642343) (lf 10469457948)) (node (lf 123708011454621) (lf 15906611405) (lf 69826438324271) (lf 14362894422))) (node (node (lf 1368199) (lf 16040468655) (lf 8265118743802991411352) (lf 3187075)) (node (lf 5704458261) (lf 1024045) (lf 123710025212113) (lf 3277151)) (node (lf 2214830101) (lf 98531217821735768159698950) (lf 16175145189) (lf 105564659515436)) (node (lf 6778363941) (lf 62127843385361) (lf 508967238281003088) (lf 14362992726))) (node (node (lf 95118293049477) (lf 12953460909) (lf 53332555767885) (lf 3326223)) (node (lf 47832446984211) (lf 106115691372703) (lf 7181492323) (lf 10470088732)) (node (lf 6375596055) (lf 119310502109321) (lf 1941613) (lf 116560447045686)) (node (lf 11745419427) (lf 5839151123) (lf 1007715) (lf 139652339056726))) (node (node (lf 3288473609) (lf 3959840803) (lf 123709890863261) (lf 3244349)) (node (lf 7896026205551422750854) (lf 140750441808032) (lf 61029942616135) (lf 1106044)) (node (lf 53328528777241) (lf 1925315) (lf 132507057873069) (lf 1015866)) (node (lf 127554490237064) (lf 47834326425623) (lf 8389615707) (lf 127554490237064))))) (node (node (node (node (lf 9518817198302440767492) (lf 10994736881380318609451) (lf 51682885550102) (lf 8389615725)) (node (lf 2951695242168969035784) (lf 1499191) (lf 1008927826794610844) (lf 3326271)) (node (lf 18143619751945) (lf 1614019) (lf 468430992672604198) (lf 10201022488)) (node (lf 88521357631641) (lf 7315529805) (lf 130307497500845) (lf 13893107776))) (node (node (lf 10000375941) (lf 1062946280693907596) (lf 136903762043033) (lf 140203706269886)) (node (lf 10403094675) (lf 532539) (lf 140202699579551) (lf 3342673)) (node (lf 972865490711117960) (lf 117111478853765) (lf 66527500738633) (lf 10469629980)) (node (lf 1335331) (lf 909391) (lf 140203907735783) (lf 16644595832))) (node (node (lf 9739988966106397196292) (lf 16040452263) (lf 6376087579) (lf 3285391)) (node (lf 117108525670547) (lf 69823350956087) (lf 141302345441489) (lf 3211631)) (node (lf 8117288054694580748428) (lf 1646665) (lf 16175145161) (lf 13892943916)) (node (lf 125905692565667) (lf 123709085524113) (lf 141303419363565) (lf 1695868))) (node (node (lf 253959) (lf 12953460881) (lf 68725987057693) (lf 3277083)) (node (lf 100615582834835) (lf 140200551833759) (lf 55531981545509) (lf 12885426183)) (node (lf 14966595743) (lf 8560262138234951729288) (lf 68727060930661) (lf 1597498)) (node (lf 15503646887) (lf 46734814781461) (lf 679987) (lf 139653278580836)))) (node (node (node (lf 1597573) (lf 128654538793122) (lf 122060287959238) (lf 2089087)) (node (lf 10805715081) (lf 34088551858198) (lf 53332690001951) (lf 3227973)) (node (lf 17593863929864) (lf 55530505183301) (lf 1071984270166769830) (lf 109961363914776)) (node (lf 123705863954585) (lf 14027432133) (lf 1957999) (lf 12885917760))) (node (node (lf 13221798021) (lf 4228259887) (lf 119311307448473) (lf 141304358904001)) (node (lf 1677893651) (lf 3959791645) (lf 53332690051105) (lf 3178845)) (node (lf 10404369013426501156891) (lf 7822338331541218279556) (lf 136905372803303) (lf 126454307012636)) (node (lf 11476967587) (lf 1958095) (lf 140203773452463) (lf 116561655005256))) (node (node (lf 110511187370117) (lf 62125695672337) (lf 14967070875) (lf 3178761)) (node (lf 954846693886673028) (lf 69823216705583) (lf 9445746397716005191840) (lf 3342703)) (node (lf 2214846491) (lf 468414498119122952) (lf 7449976939) (lf 136350985551916)) (node (lf 125905692565637) (lf 8265082710607389065360) (lf 141303419347153) (lf 136353669906516))) (node (node (lf 1433745) (lf 450611) (lf 105181121531399715726917660) (lf 3227943)) (node (lf 118209782161559) (lf 141300197744801) (lf 486445941139456068) (lf 14228185172)) (node (lf 12819095703) (lf 12175328519692063703106) (lf 68727060930605) (lf 14227767354)) (node (lf 11208532105) (lf 46734747664404) (lf 1876181) (lf 139654083887216)))) (node (node (node (lf 1597603) (lf 3020201997) (lf 123709622509781) (lf 69827176546366)) (node (lf 14027202705) (lf 104465886920854) (lf 123710025195735) (lf 3227975)) (node (lf 119307817394327) (lf 55531042086981) (lf 62129454243941) (lf 136349643374616)) (node (lf 123705863938201) (lf 14832738501) (lf 62129856897071) (lf 14227767363))) (node (node (lf 581639) (lf 4228243495) (lf 136904298930329) (lf 141303419248833)) (node (lf 1946361877) (lf 1024065) (lf 53332622835744) (lf 3162463)) (node (lf 119857371898002) (lf 56630687899719) (lf 16712016103) (lf 139648446742556)) (node (lf 3020202019) (lf 53331750395921) (lf 9372022478413690945710) (lf 13422788680))) (node (node (lf 13490135177) (lf 12953460911) (lf 68725987057755) (lf 3244303)) (node (lf 30238247673875) (lf 96111964126363120197550110) (lf 6913040483) (lf 10200743943)) (node (lf 2080595991) (lf 119310502125705) (lf 16040960235) (lf 105565330604086)) (node (lf 56628540203047) (lf 6107603027) (lf 9445818464107209818288) (lf 131955757547606))) (node (node (lf 927837191354318982) (lf 3959873587) (lf 121510733455517) (lf 3309867)) (node (lf 118209782210711) (lf 140750441922720) (lf 486445941139210276) (lf 16107233392)) (node (lf 1318945) (lf 1925325) (lf 110016382146554406048989228) (lf 15435874362)) (node (lf 96768164659336) (lf 121510330671253) (lf 140754200363224) (lf 96768164659336)))) (node (node (node (lf 4630683653) (lf 130303739076749) (lf 136904298930391) (lf 140754603065566)) (node (lf 1812127763) (lf 104465886920854) (lf 140202833862815) (lf 3244363)) (node (lf 720660063086346376) (lf 97926681115943859833552900) (lf 62129454243913) (lf 105563585773596)) (node (lf 106113677861009) (lf 14832738445) (lf 110620845065368920025317422) (lf 15301640259))) (node (node (lf 1630343) (lf 11745452199) (lf 9150593986187708924056) (lf 3195139)) (node (lf 5704491029) (lf 1024029) (lf 123710025212065) (lf 3318163)) (node (lf 6241361941) (lf 127008023060679) (lf 16712016101) (lf 11543273516)) (node (lf 55528357404677) (lf 62128917192721) (lf 508967238281003056) (lf 15302516836))) (node (node (lf 112711552966797) (lf 11879686289) (lf 68725987057749) (lf 3211543)) (node (lf 47832447049751) (lf 140200686117047) (lf 6913024035) (lf 11543830572)) (node (lf 6375858207) (lf 128107668971721) (lf 62129722712165) (lf 117659958689846)) (node (lf 12282290339) (lf 6107586579) (lf 1007699) (lf 15033401440))) (node (node (lf 5435957257) (lf 3959840787) (lf 121510330736797) (lf 3309885)) (node (lf 1253401) (lf 565315) (lf 61029808365639) (lf 17046757502)) (node (lf 53328528777233) (lf 1925339) (lf 130307900350637) (lf 17046683706)) (node (lf 127555161342088) (lf 52232641372183) (lf 8389615675) (lf 127555161342088))))) (node (node (node (node (lf 1106053) (lf 96218878664867) (lf 122610110881991) (lf 8389615709)) (node (lf 9731940489) (lf 34638307680279) (lf 1826911) (lf 3350935)) (node (lf 17593863946260) (lf 1630403) (lf 495453140528185382) (lf 105563317338136)) (node (lf 106113677910173) (lf 6241755205) (lf 1080994218402152652) (lf 116561118134336))) (node (node (lf 11074117765) (lf 1062946280693858444) (lf 123709622493385) (lf 141304358969585)) (node (lf 10403111059) (lf 483373) (lf 9371954918371161129118) (lf 3227987)) (node (lf 1269787) (lf 125907571875973) (lf 66528037642313) (lf 116558702215196)) (node (lf 2617548835) (lf 1712335) (lf 132507192058031) (lf 1015875))) (node (node (lf 9740205138888510980100) (lf 16040583343) (lf 4501428942933745877018) (lf 3293443)) (node (lf 86321931657349) (lf 34638576148527) (lf 123709622460577) (lf 3244399)) (node (lf 990879889489084564) (lf 40136939708425) (lf 16712016073) (lf 116559775957036)) (node (lf 11611185285) (lf 132505178546321) (lf 132507192107185) (lf 117661971955796))) (node (node (lf 9961593105864873607174) (lf 16174817457) (lf 68725718556749) (lf 3326235)) (node (lf 118207768879251) (lf 1144019320927797406) (lf 59930430971941) (lf 12886007872)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 62129722662989) (lf 13422362682)) (node (lf 127005875364007) (lf 51132995510293) (lf 67076786634802) (lf 15436054630)))) (node (node (node (lf 1335431) (lf 1417261) (lf 122060287959190) (lf 69827243663423)) (node (lf 11879456905) (lf 30239925518358) (lf 69825498701855) (lf 3260741)) (node (lf 84122774184073) (lf 55531042054213) (lf 127558852591782) (lf 13892780056)) (node (lf 123708011454623) (lf 14832771277) (lf 62129856929895) (lf 13422362691))) (node (node (lf 73735) (lf 7449485359) (lf 136903762026649) (lf 141304358772929)) (node (lf 46730922074131) (lf 8389091373) (lf 53332555735073) (lf 3195229)) (node (lf 87421711769747) (lf 8412634141899923931268) (lf 132506789404873) (lf 131951865233436)) (node (lf 11476983971) (lf 1712209) (lf 9372026984762366017742) (lf 117661166649416))) (node (node (lf 10268844169) (lf 11215908654132681342992) (lf 122060556427418) (lf 3326217)) (node (lf 954848892909928580) (lf 69823216705567) (lf 9445746397716005126304) (lf 3252619)) (node (lf 2214846487) (lf 468418346611163144) (lf 7449960547) (lf 11543740460)) (node (lf 1026915284114751620) (lf 8855378520966094717072) (lf 141303419314385) (lf 14228095060))) (node (node (lf 1302663) (lf 483379) (lf 105181121517887267174711324) (lf 3309863)) (node (lf 100615985488019) (lf 141300197630113) (lf 486445941139456036) (lf 14362001415)) (node (lf 14966579351) (lf 1695949) (lf 62129722466349) (lf 14362001466)) (node (lf 15637733541) (lf 50583239688212) (lf 16644866260) (lf 16644014200)))) (node (node (node (lf 873787397950718084) (lf 7315234853) (lf 119311441764553) (lf 69827176415294)) (node (lf 7674638256168252833928) (lf 12752183462) (lf 123710025195679) (lf 3342663)) (node (lf 119307280507017) (lf 55531042021381) (lf 66527500755045) (lf 10201563160)) (node (lf 106113677893777) (lf 15906480325) (lf 69826572574767) (lf 14228676692))) (node (node (lf 1122439) (lf 7449468967) (lf 136903761928345) (lf 1157564758855909600)) (node (lf 46731190542357) (lf 8389140525) (lf 53332488618016) (lf 3211615)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 15638257865) (lf 100067101294636)) (node (lf 6778298403) (lf 62128917192777) (lf 1974385) (lf 139651399532616))) (node (node (lf 7379382255801213173892) (lf 16174686383) (lf 53332555816989) (lf 3260687)) (node (lf 30238650343447) (lf 96114251527134608856825886) (lf 7181475939) (lf 10201653272)) (node (lf 6375596059) (lf 128107132035269) (lf 15906726059) (lf 12214362166)) (node (lf 10846928735012479320070) (lf 5704933395) (lf 9445818464106941382832) (lf 136353804124246))) (node (node (lf 1187857) (lf 3691405347) (lf 123709890928845) (lf 3178801)) (node (lf 6715326495144419672198) (lf 1153027620231053472) (lf 1062977070777794724) (lf 16644104312)) (node (lf 53328528793629) (lf 1794255) (lf 110016824881924623630434348) (lf 16107044922)) (node (lf 127555161342116) (lf 990910679573102740) (lf 8523849851) (lf 127555161342116)))) (node (node (node (lf 4630814725) (lf 792728653582860428) (lf 123709622509721) (lf 140754603065534)) (node (lf 5570224147) (lf 4228341803) (lf 140202699612375) (lf 3260747)) (node (lf 972865490711134356) (lf 117111747322053) (lf 66527500755017) (lf 10469531676)) (node (lf 123705863905425) (lf 663631) (lf 110621361578709332567638062) (lf 15302418532))) (node (node (lf 1122313) (lf 12819226795) (lf 1794139) (lf 3227907)) (node (lf 5704425477) (lf 8388976669) (lf 123709890961617) (lf 3178861)) (node (lf 121506572230797) (lf 7896134315035445444742) (lf 15638241481) (lf 13087637548)) (node (lf 6778298373) (lf 101553901283135817486237712) (lf 508967238012370992) (lf 16107823216))) (node (node (lf 918820095555379332) (lf 16174686381) (lf 53332555767837) (lf 3326231)) (node (lf 84023517438318590189256710) (lf 140200686117039) (lf 1876069) (lf 12214255623)) (node (lf 3468267126628559306774) (lf 8560262142083443769540) (lf 68727060930667) (lf 12214829110)) (node (lf 15503515811) (lf 102157552558725185994768402) (lf 1007667) (lf 131956697071716))) (node (node (lf 3288604689) (lf 417829) (lf 1008927827197329612) (lf 3326269)) (node (lf 18143619768341) (lf 581699) (lf 61029808136231) (lf 85772107743256)) (node (lf 53328528744465) (lf 1053962173398220994) (lf 132507057823949) (lf 12885450816)) (node (lf 127555161325704) (lf 51682885648454) (lf 8523833451) (lf 127555161325704))))))
set_option maxRecDepth 524288 in
private def p2451640 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70443a887d043e14dc40b449b89361514271c45105561c143a980bb10c20fac1f781b30bba0c24305855b09d613dc3b9414188a202ac0a088f107d606cc2ee82270ab6182a24dc05507c2126c27147938916246a1bbc7710ea618143b9436f86de0ddc23f47198ee21df4245876e89c7250c495848104ce15140fe81ff10ea074401d888705e20b0c27187370d8309b414544e38a8a21bc0e38793002e030408e816d014e01d402c81428937138c24d45d58586246c3be45a392722512241c097073a016424144e387c217c42a288490bdd0cc618283308937168c3a8873704da17dc3a286dd0e7e1cf41e186350b6e0d1422882bd0e32066c23d860b0a96138c3a4841b09a2121c24d861711420b0c17b44e387a6235c2f383eb0712138c05f857506361a3436045a38c6a17542d182bd0e31175631a894f0c6a0f0c13185d505560af4454c76508f61c6a297c52f0b4a175a2d1c3c30e8a1b7439f847308f6168c45487450e7e25324a7c2630a8a24ba4a6c545128917562d1857b0ba9252e18484f68c0b09b4302886107de0fac275890d8bba182a302c28107ca24341f4860509c6179a1f2c5e107ca13c24a4c1c909ed0e561ca839b09ed251e4818074928b175c2ec839b0aaa0dfa4a1c193034212024a0c449081924fe02a8124927b0bd417d816d109d24ee16d82d900e924e6182830706bd24de132884e85cb0b8c1728074926b03b40914933809e025a498c0bd11b924be1d683a70bad24b61e9840292570dc41bc847e890b0edc2e04481890a0dcc2404929852e078403a80e90531249e0f2829a924b1b8c03a492381a2121c207492183c6169c285491f84d2247602981fc923717dc30b491980b206440a546398da218e4002468d8d9e1a3248bc22b0b79243e1e9890e922b01540fe491385561d82294c5290a11244606c890686d30d8444a8368921f02ec47c490d88ba23e4485c60b050222c2484c5a50a111a8e351836c920f09b4147490587720d3a1aac40f06aa104a480c90103c20a6a481c1e1052d240603a8163053123fe05d810c91fb0c3c1f648fb80aa0d9226ec51d06221374282850103a6163c40344dd89b6137440348f988ba0faa47bc33d0a1123d62ee83ea9017035c06a880a91ab0c3c46a48f3876e0d42478c2830bca0faa477c487082523b606c828c91d70cd4282482983ba20a2129c26104a601d233bc24f0cee019a474c17b096d239e329806691cb0cd4471c4d50a0105ae0b5813491c3079414b48df8bc213ba46ec3d307d5236e1db84b681e703cc14d48d98d3a0db246bc3d307d1235626a84ec91a703b420848d1895a041a467c30f0a4613d2459c0a71165233605e88c491970c3c42148c98a8e1eda421c84309e1231e187884a918b117c461c30f07dd23060768298917f0b0c14b48bd81760fb245dc11303e922e60ee82968d3f1acc322c36d0c8a1a7a45bc05d044d22d611e81af041922ce0b381349163176c27748af81da0a6a456c33d0a52143a455c03100660a3a341c39b0aae0dfa32bc19d04ca0be20e6c6570d921a0a049c165012601d20e2c1cd038a005a454c8a105c2127431148a781d201d212bc25700e92296026832506c9228e2a285d8914309ac12c8074913f0f1c03a489d812608ec03a469986361a6436886888c7718ec34c836c87c7179c1f184ec9137164c24586189133135427748978da618f244ac3430a6e0cfa449c3d308010d361a6807d069522462f283ec911f1354281488d8bbe185a445c245047607f243ec25b10f92226165828c910f09541788885848607f2441c5930b75220619e841290ff1a6c1b6487d838207d2325c64b0d4521ee245861690f3151c436487785be0b8403a487583fa06ac0ff487388ba12da438c25703f90ac615882b50e9d21be12f81c903fd21b621b85f490d707940fd4869867a1042433c5a70ba521960e0825103b607e2431c1dd05352186136828290bf135428b84f090bb0b7430f485b802e2166182830706c91e4e1b78793074e0ea4198836290ab078442a485789aa13c242ac2d90529214e12a81e103f921460f18074909f095403a484d83fe07f40d581ce871b0afc156877a86cf0d9c1b2838d0661212e1e983ec9093160413183c30c6a1762423c33d0a1d211632e86618da61982421c5e107d91e2e421825b04be1e2a421c73b04ce1d2a420c1c90a7e07e241fc42d0186048241ec45f07dd19ce36986728f2f1e5c00b483b8eca1b8c00b483988660684091483784ce174241ac43708461f5a419c2670bad20c61658616905f16542c7882d80ce0db4329882b8da61a6a414c297053605b407c48278a56142a412c167014e03da411c4870c2520860f2850e88f711ec239837e903f06cc0ff480585ba2012234c3d308d20faa40ec03f0215206e03380470ca21b4432648198d2e196e033864b0cb5205e0d781e8902b063c0d18074900b0b841338075009e2012409c5430bb120461138225035a0832407c5eb0f59203629d826903fe02442ec480b800a019c31e86d30ca5202600286418c8218fa403c00506da18fc367869c900b07f40ff81ab03d11926002864b0c9119de32886d10ced200e0cd82f6900316a430f47ff8a6207940fe47fd8ece1dcc3b687fb861e0fa21bdc37b002d1fe60ea85950a051fde20085e505191fd61d98463096d) (ReplayFast.packedGroup 6 0x16c33482ab0bee18541d2826d0c96246c14581d111561d8c38280bb11da218431f81b30f7a015c0fa46c58b7a16ec04186768d3b046407885f107c20aac3b287050ee202ec22e864111f20fbc0d985dd07a60c240b4876f0ab613ac45b822704421dcc02c805b08f613dc0a3852b0a7e033421e834101461042341c20d043d173602481f4823304640e2c2ab0ed5046648980f102320bec17882d905b624ec02c891902920304063813506e60df41bc8811002e173431a8587038a087c0d785d48d03164c30a45d5809e21f22e6c91302320bc449d805905b203c40a482db1232030409a837d10220b7417d85f10c6e1734499411992260464178447b8baa11ec03a466985561df2331c2ab0eed192e169828d02b6246a2eac131025e0dfc00b81c50416088223dc209040e0dfc0998016843b121c312416988ba182a08cc91301e2198c43b82fb08f6175431a821d023202ac0a3816905ce08fc11081b303920aac3be87770ee61594290830b07ce13d208cc66310ee0bec23d85d50c6a0874112805b00ba0b0c325807502e205a40a380c102320aac3b28669002e074443e464b847e08840d982ab10c21d4a10ec22500ba0b0c2ad821d0c9602ac0a3816905ce090c0fb81f500aa0aac3be87770ece17dc30a859305021dd4467852b0ee5192e161864b00ea05c40b48147023207d40e882ab0cd31b043a9411980aa04641e784ca8c970b0c11482ab0ea61df43b186e10ed21ddc1368861051617dc30a830b034e16442c9845908ce07641b6864b0ce108960a4814b044a05a405282e7026a08fc1b9837d06f2087c0e285868bab0aac3b8447b85f60b0c2f884ab08ba18dc15587530efa09b42fb830b0ab60a2c14685d50c2a074406887190b1a089402e86810156047c2118767079a11ec33485d28d03117432083ef036613ac0fb86698a761dca112c149044a05a411f82e68cc701b4035805912320b9c0a480c1018e04d41b9837d06f2204400b806d1266013c49c82fb0b9a18bc1e5464188ba23c231fc237034e116423384910d721adc36786d30cda1a6c1b6859903b113762c2857d06fd130609580050c82198a24dc36d0b3a1a6c36986c481e30aec07889508903013c4998125073a00940304261890e1032078c0f11289050607a829881e303c4130891304b605021b7c03900760a521b4c76b124905060cd82f1055611cc228876b0dc61d9449d805902821c1405d88f10366089c341821e82831dac371893b00b2066c23982fb098205040a188b3023d0c2e2fb860a84c3244c12d894f12260f841b780f104c20bc40cb8187128d09861f0836f04c224ea16bc0bb11e104fe2c084f681e30aec4a8869908a2126c1b48481122603c415582bd0dfe1c8c05d88f107d60fbc0d985dd06120c3c305872b0ab613dc09f853b0e5d04fe22880bb11e206cc1f78309061e1cac2ad84f70a260c2c1f583d507ae178400f87250e3e1b64136855f06da1a7434d852b0d9e1b4c396863f0d021fe426e8005068e074c47f81090516140c0a7859305ad03c609b845105561dac37187650e0a22a405d88f107d606cc2ee83d30c161dbc2ad825b0282088411382090416016409f805b01e1126e24d86988c0b096c17d449b9226120412d894504da0f844a1814105e20bec16184c109c5120e1f283e88903120415d89508903244c12d845106d20aac3b387710ea611ec3b983e109020dbc49585f109061c1405d88f107d606cc2ee860b0ab622dc23f844905561c1405d83ef061223c40d983eb0bba182c2ad84f707a61dbc1f0843d0dc614ac1a0840c89070da4489845105561d9c3b8875308f61dcc37184828897112c033448387c2250c136836f0be2072417d82f10586098443b828b0c6e074429d81f688f7149430240f1802e01d407880a88303019c0c0844b8ca21b4433443778b0225221b4c2bb08a20d14489849b06ee0da4241873d0e861cfc3a2874b0e0202ec39b847b0a9623c41f583ef0bba0f5400f860b0aca112a241c45109061cde15e86ff0e5e02ec47883eb07de06cc2ee83090c16156c2b287bb0e55120e241869985561d4a241c25b129e120a261c06d00d60b9a241c19b08e611441f0848309861a6439b88030c5e1ef615587050eee1df405d85f711e20fbc30581b30612156c2b287730f7714fc27b4737858621dc136828d0556034438287770efa23b42fb876f0c2a21a4387c5930ee91a66136841b09820bdc16182ab0e0a23b43b744c3874e0ea43df870f01760fac1f785dd07a60c2430587bb0aca106c3de853f06bd120e1e2805309050da634c873707c2250c4a987450dba1cfc219845104aa099402a8075107224f407584c30e92235c1b4495384da0f844a180551072034417882c305191a6612d8698928b0af4155871a91af0c2446b469987c2250c17882ab057a1c6c15583e1058610cc4a181410ea609b4271c28d01a2047a1bbc94506ed112e2b5869906d90dde22882ab09c6144c29f837684c30f84240806d032e098402c81410286112c23f8375073620424a2c2bb128a25461558738928b244c12d82bb1226126c1f0894512860bc24a6c2d7039b0734033494584b625144a6894f85561b8a4a6c3e112860dbc2f888770c6e0bea4a2c3e10902250c495806900da09840288059012e0e3c23f844b0286030406380171273)) (q (ReplayFast.packedGroup 6 0x1852412c2cb054515d62ba86c386da1b0a2cdc59b0c291a7e2c8861488d71a7c235456b8ad6182a40dc39f074612c240cc30105fa0fa240bc8ab0dbd202e1cf83a50b752016164828c81a702bc069810690070b7414b47bf85ba0a623dec5670aba13ac351864907ae02bc1f647b98f8a005400680130d891b3e3dc86ce8f771efc00a800d0026005a3d5c2d305a2239a3d4c159020d1e960be84b68f231e5c3c847578f0a09d43ab47a3873e0e942df479f87060e041f746d38d4618ec324868904f709ec369831a8f370e241f7479787d60e1c1f647918c8a1acc236444b826a19aa223c30105fa0fb208cc3d508a6122422340e182320382222c4450f210b3e301815b059d054e0a881530c2d060e22581828f230274260478586020c0c2f347818c06123c16742cd8c060b342cb86148ecb163428547458ace23623a1c2c305e11cfe34b833a8e7b164c30940cd814a033239bc55d09ae13ba395c3d508a60faa392c5910aba16f2167c2cf0c2d1b3e00686ce8e430bec17a82db04a5102e205829a8ddb1e14376402f806200bc084471f81a20422387c297053605b405180f88e1702dc22f83ea8e03180c43d46ff8c061a0211dc23b0aad1bf618784f08def0ccc1a546f58c8e1a5419c46eb801a1baa36ec00d0db91bce244848f105902861eb80d501411bc61eb83ea8ddb0054009800d0d5d19d62b488ce8aa70ecc41642038aa600160028675040504ae04e812b108a037a375c015002620ea367c0150d9d1b9e22284c08dbb005400986b48db70e8440c833a8db3059c05380fa84e7096c178427184e209cc40440498092025a36bc48909161a8c32286550c921b4e26c85e68da309b414646cf80261aaa364c2df1009005e37a80168d8b1bec36446bd8dae1b1235ac6f70d791abe37386b48d571bb43cb46a98de21aba353c6db0d551a8637986a88d0f1bf435345b58dba1a821d4c6eb0d0d0dfe1d485b4860f00f4183423d807608f21a1c3a906850cfe1d4833e86830ea41a0433b87420cea19cc3a106710cde1d0833686770bfc19d433985fe0ce219bc2ff066d005600a837e801b00341bf401380260dfa00bc7a3002d1b263d480168d8b1c2c00b46bd8f4a005a35ac781002d1abe3cd80168d571c8400b46a98f3e005a353c7ab002d1a8639f80168d0f1e4400b437986f2005a183c307002d0dc61b88016860b0c1400b46858d0e1a1233fc6870cfd19e634386788ce31a1c33846678d0e199a32fc6870cbd193e343864e86db1af41b640678d7a019a002c6bd00091a4635e86908c871b24321468f8d921a3a1efc6cf07bd19b6367866c8d2b1b3c34a469d8da621fa09ac6d302691a6e36986ae8d171b4c34546518da21942341c6d10d690f7e35383de8cb31aac1ef46558d520f7a1b6c6a106d9019e32c80668ca3194403346478caa019a002c6470009190e32180048b4724bc2d146698062202a24dc3a509350d9e42c83668cc700bc40d465d8a8a247a329c52b1291192e21688a48c7f145c44c45b5860e22522d9c275111116c629d886e8b5f14e442441d78066075a0ecc03303b10f7e18083de8b3f0e942cf43bf873e0efa18dc2fd063516761d2859c89270e8c24944918746124218ec2fd06390c6617e8318808f00bc0234045805e011219dc03506750ce601a8338866f00d419b40e18062038206fc03101bd0f3e2988920865b0eb444e40938756024a02bc305065900de01b8056874f0e9c1e743cd874e0f321e8c3a707a10f2e1d383ca81f300e407c40fb807203ea07bc03901ed08f611e88168aaf0eb42d841e9807607a2253c3ab094d0cbe182832e8a530eb42d744dd875a16ca254c3ab09510d0e1838342867f0c1c19f447b875a16d21a0c3070681116601c882480e701cc4a243e385ba18b417c42258b26223a10dc7750a3e1d9a0e6c3d301b21002098c33d11f5046600288970cb901ce0e280730232244c07883e102620bc20b9c1cd05a904c616c82db0d0624ea039c1c50d321a7408c891301e20894155826d12260bdc31788ab0cd2192c31a86630956046407883e10ec61da438280bb10c206cc039805d00b2016c2ab82d102e616342c885930eea04c410d85650c121dcc1f7852b1295086e05d886103661da43b1826d0c9617dc455830b08b2119c1b6869b0da6194c033847b0ece14dc1f184f7061214a4425833d0edd04c6255826d0c961d8c3b48705017621842ab82d100b601642fb88ab0ab6086c185845908ce0db434d86d30ca6019c23d87670c7a01d409883e38ee614841f141318a6e1d9426e8497026118f60f1824887c70f8c2f084e5117911ee29383bb0086170403f88fe82e71da43b185f70956083c309848702e61b142b5855f0c120fac46e83d509220db441586b682e71d9428985270a3614843b387750ee604c41bf84dd044211ec104820b028e01d400b80a302e504c6382844f0eca04cc098801700ea21940ef803f115a04242c3c0d90edd155e05d85f704da22ac145828d0c2a246c47681a701aa08dc2c981d90c7e19ac1f786d3003e04d631e800480e71da410781490296089c10f80a50ab6155c066800b004208341148073047a04d40fc83730a26161c362852b0e1d08961f0822510ee0b8416f868380b205240a580a5026a03341be800b038e1a0a112c2c309560bec31a822500b2) (ReplayFast.packedGroup 6 0xa6a4c4c1f7004607f24c3c1c703fd21264248402930b0aac153874e81f3029c07c4983839607fa1cbc5f70d010cc61cb83309273122c112859303a224e24c0c78d0c621faa4bfc2cb0dfd200616f880092fb15944bc497b891e185a4bcc4d50a2a13ba1d6c56506150eae1d683ab0c3925de03a887705f2059431049758a8e25ce02a81fe92e3014c0ff40f982ce03e24b7c0b9008204324b6c1f7011e07ea4b5c2a912cb0aac399495d8396070c183850e92b30cd424585010bb6184a4abc23f048606c24a7c8f50c15244e1f685e109d9222627587bd07aa0fb22f1c5e309dd219e15e877a8cab236432a85ff0bcd2116072829a902b0edc258481189ae21123a1c26504aa24ec03a829d81d20a7238cc0e5107d1b8e0768419082118f631c86890631172e2b487388b8b03a40914161824a058409045af845e08ac2814465836e202210cc1970431086e2d0850a835f06bc3bd40e381c604720d7c3550ef21dac371821b035e1ddc290851b0ee61dd415a876105761ce412d85ed0eda25140398175030e065c0c980750e0a078c47f803f108108660c38074835f258c10d851306aa1de40d787730a2e1dd444482670ed61b8c2d789130ee208641d783c70b8a1df423288f70edd171631688770c3d11962fb848b0b8a05d425a421984ce244c3b8876b0dc6175c2e9862d0ab61df418585f708ca1c6c47b876f10f60b0c2e28187032e01d431e81e3043207da2e2c74310f516be13382e906aa1de4371858d0b42169c2d2877d0bee184c30a8487058616bc40a86350b8a1c64408833d10ce01cc2e54943882e1032433c76b0dc6022403a816108252056243877d0ed61b8c2ec82f70ab6205418587710e32117419e85cb881a105c3b645af890e16942d3876b0dc6172c1e183c705ee1c6403a8161110106be10d85130b5e099c15d87390b020724433813f04421564120847b041a18b40d785d906b22102433c2670b0207242e9813f06b216c22d7c2e906aa1de43b586e31112098c2d785810ee217b43b6894500e611740ba8187032e12dc03a83af10cd244e31a83c30bad086e1aa87790ece086c29285270ee61ddc15a876104ce222444fc5810392194c11380290bda0e6402b452f8a5e181444f485180f601f42e047fd83260bea302c5a50c3a05c430f453d80fa01e425a44c380a60d8a1aac95906aa00fc3bd876b0dc60ad43b084c30eea14d415d89450e72244c12d82fb03fa061c42844c38ef60ad43b08355007e1dac37182bb128a1ce4489825b05e60bec0c38075048607f429e85130a86151c3b985eb0eee1d9c4a7876c86ab1dec4b1877b06aa096c444409384ca0954314887705ea024c3104355928625ac302896d06aa0bc40ba88fe86ab25743a986290efa181407e876b0dc60b0c4ab89650ede130c4b7807502e205b43fe81fd03ee008c1aa803692df18a43be82c312ca1dec2fb86310eee091c121850b0d021dd24b2c77b0bee259430a496b8c0a18cc4b582fb0e3605d42f5876d016e04324b6c60501760bec0ba810c92d718cc0cd82fa92cf0cd4202495b81b20cd420185e5051d255e3bd85f710f61dc2478c3351259221e28787fd83a21b02302c6050ece1c1443c877b12ae183438286050ece01542a3843712ba1dec15a82bb128a1d8439c819304e6048c443816d05cd1816382877b0ffa181431489628c0b18143bd48238a8618c42fa46d98db2051a3fec95b0ec2250c3be88f10ef617dc15e871b03261ff4228845d0ee218cc2fa84cd12ca208a3fec77b0ffa1dc431986048ffb1dec3be85f7057a1c6c0c988f10ffa0f4c3b785e90ee61dac37188c30156047c09280eb01ce013c0258075107609540ed89670a861ddc4b4c56502d1259e3bd81f7038222223fec3e1068a17a43fe48f1868a23c24b2c5350a861dd42c9877692c70ad43b048f18bd21dec2128435085e1dbc3b888f10ed9181615a82bb128a1d8439c81930c092586161817505e123c622e88f0904314d441044098c42102414c495d92b625724afc5430be925763bd876112b21dac37182c9128925663bd85eb0bd21db43b9895b0ec218c431987770ee2159422e895892b70ad43bd49598ef6182c2fb8957856a1df4314876092ab165c2c8882c8043008401581fa8a7b14f40e481f692a70edc28e888292a30744283494f8aca23524a5c51d066a0d3a4a4c5150b26238a112c515044923962c988e4928f176c30549438bd61db207bc411081a05bc05180f6927b1a042ed850092730a5c1618618925f0edc25a49218bfe2482495c3d307fd1d162ae8744924b164c34086190bfe1bca490c6011059247e2f08500923318043094553877a154a462c0d911da1794200484f816e2312164c913059224ec0c3884f05e5244e0cb88fb84ca0bea478c3d307c21ff246bc17b020d09a60df828284af09a412b48b78c061dea455c5b9069522a619b869511b1229e0838923096522962ef861483cf24ec14b829903ce229a13bc27704f204d244ec48b0c25226627685e107d1225e1de817f10e5153e2a785e6905f17042de83bd076620ba44ac2cb0e010b2649d82f4858f0b24163864691130aec39c487f87ae0fb2437c333069d21960a7815b096509f613e885987ae179a402c27501ae2012424c5e10a09211646c84d9101120e61318072904b09d4412482b8596))) (q (q (ReplayFast.packedGroup 6 0x1d5a181c2fd06061e7429084f0829f053c0a985df0519055e0ab8155111a0a32361c525134904c629b81308c9f206c32743b58bee1e421d2c3a507690e7e1cf86c290230c0c408400f801e2802098c423026125563168954874300d41d0432f87320cba13bc277051924a6128807486df0dbc49447918bfe18042ee87909387004c00689c294370bf418184ec81df151412b897103c207da054c0ef015125c62a2825712e201d250cc04f0249285e17f83030a0104f61e9813c8ecb1d944444a1585d22752014c02900ad271e2c085d88f231e4447a46a5907a043400d80468c9f196c37986a5138d0efe11a8502808f0fbc25b810d00fa1e7c1a483bf008e193c3524a138cf60b02508c53d0215283e13883df0bcd28360e8803f03f1102e29a840a94172024358846c94130c541f747958c02122430b470986020bf43ca88bd0e11280e1c38a02927b164c49e46598382077c0fc46498c921962391c7230e511d963b2861491c7145c4714a07834e0762452c0bf04d121fe16587608d9b02cc43f449b8f4e17dc3c243b58aa6167424d86cd076a196a361c3850d850c9e19384f681bf0f4c1eb80de86cf08ac11788a505150d961b3802d06c91b0e3618576852300c40198290865f00a41974a03871613d241fc07f1405183e2f3860f0a051f0607686e30f82218c41f4a058dfa1f924e0c543138126ae4d58400907f20fc065830690d70794295877910d5270612b81fc8e5b147c19a848b0e59269e41483a88e5b269c4e047238e5a1cbc41487228f8303b4090811f011a1f02501c083096928060e081f504a2097403a49ff8fda23ac3a849fd90521f2a054c12f015106164148016800f001c025818504a2071c4fdc1e103e92776301861493830ffc2ee85e10c2e270428241858096031c0c24191809e064408e4185823a06144ee49f9854a1dba4e4c36f13920a524fbc7d7085e1f1a3ccc2ff06021e6424583fe93eb227427e85e693e70cd4391493188be24c237ac48b12550e861d086f48ddf00c401a892d0ddd27c6253841289070c3c24188c293df030406386a893db195c01c49e793ce18824f5c73906d2173441d49e1801a00544f049e983ca1d0a4f3c4a500e927960ce893b0531278e0f2874303f9062e0ce818b00e90dfe3a685830af60dfa4dcc1cb03861ad2456c52b08460cf402a88ad10d20d940ef80e71371278600986bc93bf047c09280eb009e01d24eec19100e9276e0068013002a1a824ecc191023a0b9606380c10d6900e601c82e51251275e29a8547068100f6288803d0a1527564e689638556258a4e6c9cd0f191c7638e82b385660a9438d49d38fb20aac3b749d18f9e273e155876c939b0a943bd49cb854a20ea38ec76105521c724e4c1e100e9271e1df84b086530ca42c284f6938b03440854325864a0fda4e1c015075127060e889bf85860a5249bc4b70882124a0e2c1c5126d08660e2821892ab07144aa4743838a1d0a0a0c1c502810b260e282c881270714049452f838a14ba0f3c1c503cd095e0e282568e430714390400d838a0032009c1c50025094e0e28252802b071400a493b838a24ea172c1c505c921de0e288769253071449447c1838a1f02450c1c511411b260e286c880eb071403a49bd85621e3415d873a812b024404a81fc937715042fa49b9864e0c124dbc95f0fd526d63a785810fd50e0e259838309691f16399847d08ea1ee20e2c1c50f891e961de87a48cff19fc16049b38c921a5a1a3c347021126c612d8072935f1174185413d866a0ffa09dc13d027612ca4d6c19305e1224e24588929357177439e49a989b206a24d3c0d10809259e2458966911309d444443fb87f614124b0c48b10f6258425949a5861e13d24d1c27901aa0a3a4d0c5e90fc51e1e0788786933f0c3c3ac499d92921cf419982609247248c30b499b81761c524ccc26d11d9265e2128437067d2226165828a8de3178c14145d1817609a44448282815f02bc37845b98c02122430985b909610e462eb83910ba1239631888e4932b14941878912932711741f7497784ce0bc24aec6170472184a4aac2fb05ea09ac43b49018d321d7a472c26705f5102e20585f491ab15fc2bc87b88ecb07443b2489f8b0615ec3dc482f854a05821d1c7850745200617f88008daf097c44f40a1815e02821d1c3a30dad1b4e17e86d28f471e8c41743ab875625da383c2fd0e0d22a61d289548aa70e7c2a946f387461bca400c3a3115118f617e863c8f8300e448047798a562572008c00f00211dae28a88e4814309e405045cd84ba173228cc51911a91bae31688008233180408c46db806a1b6a36ec76b0dd50dfe3e086dc807b00f41bf4343807a0d0a1a0c03d068105861aa877881f7058407d499181b2235a28ec3b70a3a0d2a4c7c3350f6d0c4e18981bf09e1263626a851909dd247e28e8335123e100a4c5c1e512b125e613289708b9b071c2e6484783ca14dc42348a98916122445449598a56143a444c1b71111242642981e104aa242401181f6867f00f419f490980da00dc42941419276050403a48eb837615a44bc48298a3a164c4ac4011802220a237ec51909aa1bf2410c51909aa23aa383c30d0626201a205c82103ca00f4205833e856b1c5c15a8706880f17dc309421985f60bcc16f8218807724242d2833f080e187201cc0390076) (ReplayFast.packedGroup 6 0xf261e48770898b13143b843c5878a1dc21e1c3c30ee112f625e8770897712ec3b8449d893a1dc224bc4970ee1126624c877087830f043b8447788ee1dc2315c62b0ee111e623c8770832b06543b8419983321dc225cc4b90ee118d631a8770885710ac3b84435886a1dc2319c6330ee118be3178770883b10743b8442988521dc20cdc19b0ee1109e213877090db0cf4287443188621dc23e1c62910d91da63e182ab0ed125ee13389148ecb0b2c3b249358f5225ea2bac9350ae92556316895494cb18a416e82f884bb097412880749177062c0f088bb10a91f7652887fe8ee31dc415587dc94c715144b94a6192760a5a52fc1df03f528660ce8a1892ab2554179819d10ed14be450852e948714dc5214a5d81da249a52dc1e50cba24ec47049978bea265c2874a59867a039a52bc41710d129560ee88b90e860b6449d88750316021c048893294a7062c091491785a2165c48b86c0889722242d981d901aa112a3e0c7c106821b8a38fc1e50ffe0a6c01f871e8dcf099c37382f305b2062a528c8e1009e24ea527c93b05f11a0e16e86828dcf0bd417d826b1275001613780bf017a02cc00286e70545085e10b82110b79293606886d094970bac14e81c492a3164c28d833512a21fea524c1e503f5291e0748074948b03642d94a4383ce01444df4a378d9a02fc4084905808624124f8c265126527a60e282f090731144185406980d220e23f3c0690fcd0fd603483f4822b01a408a468980d21a224d2c069134926c603489b08f4301a43d0481380d2204a4b8c06912e103be03480ee938301a44e049e380d227a2456c0691159062e034818a93bf01a44ef49bf80d2278a10cc0690431255603489548e8701a43a1403b80d200ea0a0c06902810eae03483aa859301a4164409380d2024a297c0690a5d079e03481e684af01a412b472180d21c82129c06904a50c16034830486f301a41bc485b80d2216a1bdc06906f50dc6034837080e701a4039493b80d224ea43bc06910ed0cb6034832c914301a445046c980d21b2203ac06900e9243615e87ea838b01a40e240e18062038246bc48f02a612ca469c0b511ad130e46980ed083e27c21e3c545078e130a3fdc3350a3e164c48f80d1137e24f227cc45d0aca24343fd447b89f211ea11dc4f90475155e27c85568eeb28dc3ba41fb83f61dd217fc4f905fd1d963b287749317262c3ba46598cb21dd2391c4f90e4521ae435877493d327a43ba48ad915a1dd2413c8270ee923864708774826304c43ba49e393c61dd2493c9270ee900f601e87748817102c3ba4847908e1dd2440c8810ee925664ac87748ef31de43ba403b80761dd236bc6d70ee9221e44387748a5f14bc3ba48f791ee1dd210dc21b0ee91816302877483cf079c3ba43cf879e1dd2329c6530ee921a6434877483c7078c3ba41df83be1dd219ec33d0ee9169e2d387748b5b16b43ba45ab8b561dd22d0c5a10ee907960f287748d9313e436445318a621dd2295c52b0ee914d629a87748a6f14dc3ba45338a661dd211ec4f9047907a627c81e88a2314443ba450d8a1a1dd2285c50b0ee9143e28787748a1314243ba452989f214a22d2c5a50ee90d0e27c83428a9313e42a4434189f20d023ffc7ff0ee914b6296877494830b0c17943a784b60bda1c9c393074d28460bf8a1093db18fc00f84ec8df702e4134436981762372038c1cd01b22342037c0d702f2041a034c06905561bea034c06f00d201c41b449e7802a08324f2c96b0ef5237e052816a88f7091c23d483191be10021fac05501da279441843f187e20fd409249c7882e103a485c45d0aca242c22e8565129d260e3238983105904560c5811510a9260e2328736926b119446c48e99152271c2de4831884624d2344c87713cd1a0e31689ec8bf7012c4c1459b885e17d21a4c5fb08aa182a18dc603106101f622f80b7021a041c41e872b11ea12cc474834900fa035c00d838106361a2434186510c76124c168859a91d3117c47447e785f60bd416d81c48eeb1f9c15587748aff15e42bf800c947f0aac0b04947928e13ba0fdc0550a6e07ea3e0c05508321f02193c53f064d05ae226816a947b09bc30185e681cf039c2084a3b85ba039414c4a398a8221b251bc1ab0079248e16589229057180c4154a35808605fc08547fb88ba1fea519c1b303761e2c0ff4a318176231a517c48b0399158e2fc85630c1528b61e385d68b1f122c20244db8b1e136a515c24303e9264605b8990945310041ff80dd0741271e3098619045a2482007c1dd001d120e29d89c682430c3c2928843016602fc4e2848281f703ec0904a2782b61b424c6c3350a3e1412494c38709d923be2bf85d88f4325b449481f68f1f121c202451d91de24ba17fc2ff05fa1e3c28e87a08ae715cc0dd898c88cb06fc23249c588b6114c1f389c4944b26843f748a3878e228a511c1bb119d282622d8a08944309b413787528aaf15641208556881310242fa47a982a21ea2409c2571025081610289a8938b20442784399807e2712014c39900511b0e18785250d860a044894a1f85160a340ea81d30cd1231624588c4813b02b404e8106943b09d447644db89b61402491c603124616ca500c32f07ed0f661ec8400864b032c19249a5805a0c1240dc51f0a2e1ec23cec035006614123c8c7d901da1c5a2efc7630c06)) (q (ReplayFast.packedGroup 6 0x11a44f940398be2045401e83d9074a07141328a4b01d200e453781dd03e2047421c80cb07410e961d283d9007a17c408a826712ee255449d804f03ea07fc0ee82930a76173c08e8933004a17bc1d0c3410dc60e821ecc3d904ce298a1ecc3a507630994175836e874b17c408a82f105ba12aa1d0c0c3070f1aa41d4872d0d0d0ce63f587f30f6a25443ec42ad94e210cc2a4403d83ca278c01e8a5103e900f652881b303ca238445782c305ba00f40e087750b1a26fc289886b06720ab41c1438582c20aac3f742ad828a079e3be82ab0fe5051630a88b10c06172a01ec1e5115e238416e829b01ca0b0c0f3819d00da26fc289886b0366278c3ee8a43070a00ac01381c7009204941d7803d0b1a13741ba837d079622cc21584bf028a0ab42dd83870fca27743b94387870e15a430a86030e710e1e3db87d10cea1d42156c7770e960ab4397403d83ca00f21c2c37b09ba00f21c1c7e305561dca19cc9e30fba07943bb8a5d11c20b0c16e87ed0c0618542c6803c80a30154521805111720d0c26d893a833f0e241c2834a831b067c0c6807486230744162c0d1120d0a3e1b983c1099e05c4254425985561c5a09dc67f0d450376219893e80c7037415e806305960a1c09d825903261c6a12cc063058a21fa09dc9d500c60b0c30685f112ee0ce206ec28f00c60b143c6828701fa0a14136881709360b44169848b02ea064c0c584b3070612d43998457027606cc18887eb04b20e1c06e8a630f6a0cd44c682890b1d0e1e3f581b304b214c40f181f68623122c1de831112422272147c063058a0a3c3c64181850e018c16281810f1a1f3c498873303260a3e161860d0be20a3c2db833989560bd2147c9770fd5060603182cb03020ce43b64181857a122c203828504da205c24d80630596060422e876c850f018c165870509160a3c203858d00c603641438907080a0cd40e883330a210a3e245871701b2241c200840503a21774199889d0b1a13fc288428789160364508840509160a1c16882d30742037427d84ff051d060603182d105a60b14245830b09660204258854d03020ec406c83d91059095612a818a867317dc03182d105a6122c1e9845d050e1bd44fa892b0742020604084b2827704ec43043118b2222a42a983830962118c0c042878bca0a1c200428f86220a3a06ec48b0bc203741ff431187f6183a06ec5db09fa227206dc055085a0492031c8c509160fe414887990fee21ec30c888d01ba177430085ff0b1a0a2c1ff81d1046e0ccc27f850d074a144c25880630ca2019c51489210c9a19bc1c38351008a00040ec4063891621ec300829107f21e6430c85ff0fee0374446828b046e17741ff84ff074a12c425a81d10b1a0ccc286851301b61e4c031853d02fa0d441c3864511b21acc23783e7062220240d3886081030204258406380c6122c1fc879910f6186441f85dd0c0217fc1ff83a5067212c434986950d3a1b1c1c585c10b3929c631a81a105f120fe245883e82c7099c0b1863505e5058e31a81628ed3041c3b481088d77191435d47c38a661f0a41bc635106d084e2df82130b7529be49d89030281131e31a84c690e3078c43841918a62079410d40a981ca03040c880a900e929b606380c10d0d249e0e8850a90d7249c072886a94d7147c19a85008333066403a4a6992760bca533c077143d100e06d84029297151c21885f482c724ec0d187e68113089c110808902c6252a52cc18f034601d2356c46f0c761ab2527c3c909a1131e1e484c7149d160e2c1857b0d9d252e11f807491d31514474425784ae175a460c2bd0f9d014607681a10246014449d88c08d1b0c64246c68d11b1010619a83b71296100c202804107b6123440486468ed301e40c145758ed215d251bc769146d01f63b4807c93071da44c147458ed21d124e2c7691389201e3b48806943f1da450f43b58ed20ed2490c769124120463b4881082e71da40b941818ed206022e8c7690ba119de3b486768cab1da432a47078ed21c1a492c769124925363b4894c8f7b1da43de42c78ed20b1a0c1c76903051eae3b487aa905b1da441646d38ed21b4a235c76908d50db63b4836c8c771da431d46458ed2191234ec7690d391a8e3b486a28cb71da432d48e78ed2239a033c76900cd19463b4865091b31da446c46478ed2191a334c7690cd1198e3b48662947302ec141499b93361f32261c8c105b6130a4d8c98b03ca03cc19f4595876e164c4a982130b7d161e444828f0b0e1c1226dc3c506c1092e2ca824b0b7d124e24987690d721adc34a869d066e136a4a1c33d128523a61e185d88b4f077c43641658992134c0b281a300ea22842d385d69017202c474407d82f601f2034c2e900d104863b4812082a30ba44d8414f82a2053a511c569144525ee2a2897a93e3108c52c4771833a27c231bc63114710dde29d8376864b10b419244ab895618da21cc4ab087110f6255843c88ff12ac23f443b895610ea1e6c4ab07990f4625583d0879712ac1e544a78956129a268c4d10ee1132e2658770899f133c3b844cd899a1dc2264c4c90ee1134e2698770833f067c3b841a383461dc20c4c1890ee106360c68770831f063c3b84495892a1dc2239c4730ee111c62388770834306843b84415882a1dc220fc41f0ee1106e20d8770886710cc3b844bf897e1dc2263c4c70ee1) (q (ReplayFast.packedGroup 6 0x9401e81cb005a00ac01381ed074a03a407681c500ea0d0c0fe80490526195c2628439078e045a061c19d10a6062c01280c3005607b407481c506de07f20cec02503561d0c43a418585b60a72061c19d08560614061803d0f8200941bd86a903de099c0f5823b002e292c42e83d883df06140ce842b03fa0744061803d0f821aa41d48039076203440f687bf074106760c280c3007a1f04429818b00720f8c2e280d1038a21d40fe83a90d5207441d84185807a1f041a180c310a6062c216864b0b8a216c0e2887481e700f4012851303de03cc1fa85450a7e0d0c08b82e5085a1c640c28361075e0f8c068819d100607cc18f86a9002e1a1c24589aa863f28640648039004a06cc01e81c111720b0c18f832506ae15a40a2875086af1ddc154872e828b164c0a243258fca1f7c37f8772863f18fc3f288830fbd07ce49d83d111720dc20cec03d07ea0d0c2168361078a29820c2c719085a14fc2a283f5004a07bc0f98513061226941ab831f035a07040c2819d05ba22e20cec3f5007a00940d98325033a062c49d82490b1a215c3f287d30ee6180c44e432581b603240308771019d061601e81a1030a17141f880c909a6132c030862f09521dc41be893b00ea14a412442e581e6151429f87cb0f9200940d9803d12fa1f3a08bc343005a00ac0e38117085a0c940c28a1906c20e3c1e841178f961f24475874681e700940f781f3007217c401e811705ca03cc1b281cb0056009c2a481ed0d0603b43e887c70e5a068453881251276131c4994365804a00e40f781f30be200f435581c1038622bc2a487c70d061f4439681a114e218d449d82c907920e743b840f3807200f407280f3052a1efc3e382c30fa21db4396860302c61a043e542e5822e00f401280390be2030c17283f306ca1a1c3418549055f072441d85b5055e1b121b2c039007a17c401281c103861524341836487e70b94061803d06821b8c08b802507e61aa40e083fb8e920a9c3b743f38c1a030c01e83410dc600940f781f300720fcc0d0842b030a171406483fb06f212a41ff87fb002d0ffe0d08a710c6a293c49d43fb834200940f980390be200f40e081c30a9229c431a893b0792120426943f380721cb401e42e5822e009401581ed030a00e42f8803d004a072c2a48683038e0b941b2c7e50ea215cc3f942e5807a00e401281c706821b8c07e872d0e920aec3c84185834210ac09240c381ca030c0f64117804a07bc3b38845022e0ea40e082a70e81045e01281c705c900e601c8117030a0ce4407811706ca03b421283e390aa294a1b2c117030a00e41b285e90f610d9608b818500721ebc1e9803d09aa0d941f983a91172295416e83e311910fce01e84d507a6045c0c2803914761edc1f1ca3d0ecd0d9601281c7022e061401c82e58e82099615d87b4830b009401e805507ea151c2f585e9086e0d0c1b24117822e00940c289b90fc200f401c87b304ca0b940d581c112f61d3447587e884cb045c0c9803d004a06144dc87e100721ecc1fa87d700aa07b406e80e9038a26b449d82dd052619743f889390fd107b642a818b0239061601c87b300aa039442a818b023a030408bc73101970aa40b04039807203b442a81ed10c605840c58123023a1094172826480730d14012803d07e6034407280e9038a00e408a811701961f5c19a89b911e21f3421581850d6a21d42a483e30b1e1fc20c2c0cb07e6039401289b90fc21f5c07481c5068a00f40c287f10d0615244c481d1104106160658039007a0fcc06887d711e21f344b3842a81970fcc01c8117022a03a40e280e5068a009401e843514ca061406581cb0386005c1ec86a881970fcc0748039022a045c0c2803d038a299421a842f01a2032c47883fe830b071431889c105260be2065c039004a06cc01e89f70dfa1f4a01cc3390072067406540cf92760bc201cc025024a00ac1f980e9038a03941a2803d080200e435a83fb10e900e601c8401004a049401583f301d2071401e8a6502c2033c0c281c11309033e012802b07e603942f580ce880304944118025005602ac1f980e50fae1ad40e081c30e9a1f8446387cd01920ae43984039824a0fcc07481c500720a4c0fe8163004a00ac1f980e5068a00f41fd86330fcd0fee35a81c30a910fce42a818b03da048c1fd87d707e600943df87f1007a05840b187e90ed61f840e482a70e990fce1fd8855031607b408e834507e610e21fdc1ed07f610d20f6c02503da013c49d829487f721540c5811d07f618c437343fb8f7e0fea1ffc9fd0fa10fee0b08863007a0d14012802b030a0aa41fd418594da27bc060818487f71c8c39a43e78a360f9a1cec061051f0e7414743e78b261a042ed850284ab01542198122804b009412a87e687b3269c343425584aa22ea1d8c3350a3e21221b7c29305e10096012836f03c2062c1d8833902450ec61b781e1031603a414989e8874b062c50c8a47023d0dbe52581f50673013c065c93b06dd009601280cb12760bac027816103ea07fc0ee82930be62764132c2a90e61032e08a8299007303a44f44025822a00f401c841f0c5e18d4219842b098a0ec417882c31276013c49981f503fe07741498513023a02ac012833903e2099406587ad0f9625443e8426594da03042fb8681002d032e23480cb0e6a24f439741f18faa1f6c37f876e8197) (ReplayFast.packedGroup 6 0x1c3aa401d87aa1224300836b0c26165c08c88d7063e1cac14e8815010212cc323868b0cc2007409c809b101209ec09443398bfe1a7a0f9c0d9062212dc15086b90d6e118422e80c303e5037e1ea80df0cbe1a8a051c12301460492188c93709690a3e0c582f8849f13542c989490ff20a9419b828f0d2e1a5433c87450b7616f41de824e860f09d42f3422f8b0204520e4c5c1045e16ea0c6c3c30319057e29f81c912e5055e24782d310ca055c0a7815e85cb00540068013060d0b2606c892c8287108419e853310d20c4428740878f6a050c3f583b707f2122c04385e90fc6148c18784b108a2117c39988c701560b940c986d905910b9605d87168593064c08e81cd807e0d420a1c3f90c62099c4af83cf0bd610ec0c582fa816b122c04381cd0ebd024e31986290fe6021c3af889506a9021e04387330be200e438b80b5012628942f587cf118e1ed4498894a812718cc2f589310f9d021e1748355010e0b24049863313021fcc07cc60309161cf2043c35507f2021c12d8984810f0b242f880390a6a079414b870f03fa0a6c176893b01f2021c0a1421990c20864086409583920452036c5d707220f3404a806d012207a643a81e8831b063426842d58d461a1416a42ad88aa16e41a4407988c215aa00dc3b70d3a20b4349833b069a0d3c03d801b00f20b9443982ac864b10544ce431f92ba0204473413f827e045218ec7210229010619a890512b603640e981d500810b962b284848077189c29686eb0c0a14bc01d426384c60452159c08112ba193a158c6311375086601f881e812718a40498218855f0aa443342ad85fa123418e41f383e61a72150c2a1096d0a9624489188543110425a429d88a60fa214cc3e907ae0f54403429584720efa149c23503ad066620a8922831306240cc404590a20112143c2870e250a3e2c983370d2e1a5414788830b7a020c1d9865b05a62492147c5610ade200448c88d884f315bc2dd41818f8e06043ad42618c061d92128c5d1047509263958806847702ec4ca4205850202b44a384ef08c220420a6c17b08be02ec136807d05ae07c437d81b7107a1cac0578047096e1ef440484e9077a245c323409d900e1a8c0508667054202740a6812c83e305e416981f082fb10cc0d0812482ef17040be81770ced07ce2a8854e82b309b448386c102b2239c3238673026a119410241f181ae055c247815e83df293408e41ed8b7608bc33b41eb8ac6182c2b886a283bb281c0e7c66d0c8d06b611a81d88357181c2f341178b7a045c2dd419d84f22162038c07111b90616233879a8093079429b804882cf18d447441458b7a16ec1168117810619da08ac9850e7104460e8888f03c903ce19b80ed8a02141411b81d681cb14dc2d340dd84c2184a067c45d0759030e04f80d907bd02a620a840c80c3175c2ec855508f501460b3844e8097079429b88e100930b6c49d81c5123900f61e3802d12e1001e024804b002e1d8402580ed10c6005c153871d0e7600f400386ae80970a94076886305620acc01e80071075012600b89f90f1100f645781e10151009e12889fa804b012c4c340178672012445780c3004a005c1f180e5004e018401e80ab00561aa41e988f90d8900f603080c3004e005c1f180e5004a04940c9803d03961aa449886a6807b005c092819300c200e4061802707c603940688049007a00940d980cf12f61a0c1c381c700a21ca415c8748819f005c092819302ea00941f180e500c2269401c80c3004e00f41a18049030a07140fe85f10a920d841d784b708be11743994061809206140e281fd00c2151401281c30382030c013801707c60344289803d036622e416182dd064a27fc0a288930fa9018601281c3035a00e40618027002e0f8c0688049030a07140fe8513007a17c40d985490d0601842e480cf024a02ac06e892d1126263a06ec7d311961eba067c18b05da0922030c049030a07140fe8025038600f401c85f10dce1522028c0510e5a2812028c8930f6d009e00b8049030a07140fe80390be2009401e81a1004e070c02885490d060ffc53886350952112449d83c909a501460128017004e07041fd80c303420494055884b06120142013c025002e0684092802b07c6039401e8343009206140e280c30366269401386a10dfa0ea41b083c5019d009e012802b01ca0aba00bc049004e211400b4027822a01240c281c503fa030c1f080390be2009401e800b0382070c013897b0d0610e415684c70c6a24ec499828f0ffa0182013c025038607040248185038a07f401c803d0be2152421988b905860b7419281f113fe1c0444d8776802f04540248185038a07f401c80c307c200f42f88025002e033c0e5802706ba10e41e48548802f1aa408a8049030a07140fe8513018600f407980d1022224b419a83a90a8a14fc06e80170d42242c36240f38d5200f414a82c305ba1a1c41d87010dfe058c00b4049804a07840f5818b06de03ca013c027009103ce0f0818b03ba074401c80c307c217c4012803d03da048c0158299058624ec16e80f3018229b44d2830706f60de41b883e709861eec0b183c7087103ce4a2802501e607243a782b90e6503ce0f0818b004a07ac0ee803905d2073c03989e481d30aa43bd40c381e6067406180e90d5603940f680c111821c9a074c0f30186214c0c580390be2))))) (q (q (q (ReplayFast.packedGroup 6 0x65c040419383260202060c0c101010316062808080bb0174040440b88fa0202097c12f010104ce09980808813183425542e78c1a0b9a200c60d094d0ffe30684dc83cf18940f343fb8c3a079a1fcc62103cd0fd630f81e687e7188c0f343f1893a079a1f4c62f03cd0f9e2d581e687c7128c0f342e185c2079a16fc2df03cd0b8e17181e687bf127c0f343d9894a079a1e9c5ad03cd0b7616e81e6874f16a40f3439d8b4a079a1c9c61b03cd0e3e31681e686ff18a40f3431f91ae0c7a1b3c02f0ed10d7626a89ec85230b441b34277852209da180c52711e50bf617e868c831b10cc0c640df8602037a14ec3d505390bae1758a2a82cf099c0b3409d813a0e72193c017121108ce01c837e80131f0c00441cb83960c9a045c08b0725080e119820283130624040421d843a079a019c0310066241c36f4223847a088a0aac09d0a620092095c15502550d6631581e6866317f4137878485df12640f3401d88a6007212ec2670c6a03ea0a5c14b0101090e20d849509a101a607e8069128908961ac85d283b723543f541cd8fb2018c3af413988ea0202098c2ab0ecd044e4818a58821f0c3c18a83170da503ee0d082fa81d71e1c3c640cf84ba070404d4093942a1d52016c1310eb900ae15382bb0ef5002601c827b07a60cc40f38139019e079c09c833107a6024c47584df0012288c3da40098be220bc3c680170ebe10dc43c805500120bbc0e2812301d61f6444a81608013015421b853506ba25d4004802b005a04c407d409383ce17c4417878d02720cc41e982430a2a043c049854713ae1ed41ec83b7061e1464073855b039a096c00b81db0382044c0fa41db84b6005c362814d06d6044e11e8220821f10dc21283d8812717c4417878d04b600942fa80930fb2043c0fe81d10449043e02a83410822039c089810f01d61b144ef814d03b60e3a121c5f1105e1e3429a83df0f6a021c1db830f0a461f6421281cd04b600941d3824303f90f7e12d8535004a10dc02a8915074e090e0f182430d89053e08c814f125d04e62f8882f02721e341ef863303420efa1efc2bb07bd06560ca808087bf10d42f8882f0f1a18cc2fa853511d60f4a1ecc7b510521f621e3c29502ba045a1d5c03904f503260648080872301bc13682830df609442e881b702b20d0c33483758cc604221a1c17f10a223fa158c17f10a2043205ac42301690a3e12d87fd12d5090e0c580a2847311e4040422b817a1caa0cdc19b0101086638b87d9143a1dea00dc5910035057e169811682b304a42de822b045a1b0208dc9170cee170208ac25b022902d629b805501ca27c442d408d8bf2157c0b44019803205d4039408192ca1c6a033c8d7011a1e5424482a504720c7c0408067026a05cc365815903a61672046c8d904e2235c34e831f0aea0b5c1d1406985760aac0b0806903261c12044c2670e3d01b62d0883680c30f04477403b8c6a10542388495099a29642068341079d00e609c803b00c21ed44ea863112be268401d8039085210744e8871714621f62030c15f13a900ee2f88a25066201844ea86310a8600ec05a87d901760ac43da826711ca0bcc0ba806d081608643af406d8a321bf42ad81b303760222030c0390e2d00ee01d87f28073150c01c8285007616dc1a189d50c6218dc4af82670b36274421a813900da0a3c0308087011901860c5826703d2018402783cd06ea11ec1c8406d8c62257c21a82670c6e150c01c828504860be408d8871111601b2121c63112be10d413386370a8600e41428243048e01b44cb43438076079a01cc9d50be200e448043318bd62742046c7d9084a26da01dc03b13a901ae1ef88d8807b082403a403b84ce01ac01d81390f6900ee01d85a50dd6189c2f585e905620eac1a1803c8077189c30f82e110ee228401d83c90a86175a01dc6270c3e21dc17088a1011a21742a1806d007502362a08a2c80d70f4c035862704ce150c01d86eb0d120cc40f4808d11c907a60f481fc80d7189c133895f0a8600ec37583ab0bd6274403586c9078d01ae03583450c4e10ec1e485190ab6204a158c421056100ee313852d007617d21e9c5f102c20aac51243c78c4e1bac147433185ba102201ec06b11460f1c01e833087a31b5436f80170dc9018603082f8801b005400640b187ae02c41f543bf84b60bea1d9c17f0f550a6639b84f5108613c42b389c509b20a62006c013001a272a0afc431056104560af8114804b009408a4027804e04521d8c58302290226044811484bb097408a43a98ca604521d3c659022901a60348114874b0e9c08a43a18dae0452007c00f02290e762418114871f1e8408a437786ee0452107c20f13790ca61948114870f227c08a43718b9a0452139c2730229094e129811480e701cc08a436f8baa04521b5c87d02290d962d8811486c3210408a435d841e213202cc059022908261048114840f081c08a420b841604521abc20f0b110d562be8114869b083c2c5405b80b6045212dc25b0229088e111811480bb017408a425f8b0a0452110c2210229089e1138114838f15ec08a41c1838e04520a6c1c10229027612f8114808f018c0a640198176190422e88ff0032011a00fc0bb0bba17fc1f68797003e027213dc77705561faa10fc2bb02a3054408a41398be228fa094c23704721b0208cc15d144d026e10f8114800f) (ReplayFast.packedGroup 6 0x21b2063c30f053a226422d81128183031c06086b481c3148418783b7053a0c041a5804306761b6c34a8745039102be22f893111a620f416b80af10ca0c5c0db80e0856702ec2908390853f0c5c0df885e826f0794422813714910a5e46380bf008906a626a826d036e074c0d4829f05150116290830f02421b3414e8301036e119431c87450c9a01120f6c2050de1068e0f685c0831f27541f481a308ae0fa40c783f4819b10bc066814a832b06541c1418b87d206840c5425384b6094a13fc2ab0e0909ae02c842f11be052a12cc2590e09063e17a82f3031e0cb2129c19b05ed08de2f58714846716340f341958a4209ea009c195002506f60f081bc835709fc0d5416f8bc628e2089c30f0a4a10c44ca407d87d2044c03e81c507e205ba089c2dd0225004e11c842b0192004a10dc175032e061c08380d11391012616186ff0091033e19e85370a1e14240f1855507fd01c605d80708017002c10680ce840717dc22a8489023907ee205805d0295054e1b38153020d076e101843483af0c740c3819704a629a20e3c19700e9068e0d188fa837b0b8c14b418b85f207141f883f8823b235c15940e3866e238a03ec2dd07d20be2010c7b50fc614fc03e811d004214fc071411d8f6a14fc0e3407d8fc61ed40e881e50ebe01f43ec81bd023a07943af81d10a7e17b402a890701a200843e78a1512621e340c98122823b07943af81df03c607440eb85ed00aa10cc3e78a150f1a24c40c5890701a2086c08e41d783ca1d7c0e881bd92221c5a03ec1e50ebe1f8c29f87a70df222b438b81bd082e106c3e789cd00fa076a0dec1e50ebe07440fd417d8a36149c3da81bd02fa1c5c0eb81d103ca1d7c48887d9083607ee162886882fb149c3da85210fc6146c0de85130043273402a8433022a06840be80a30042077c36282b9018d00860fd802103861b120ebc51b0a421f8c28985270f6a071e43687d90e2e28543c6804b0ebe071c16483330a1d06f629387b50a421f8c28d851303ae21b43ec80e30e2e28543c6804b0ebe03644ac8333125a071a071c86d0fb217b402a886b0f9e1d7c50a81bd0f1a062c48a893103f607143bc80c101c5075e29387b50a421f8c28d81d103c6077c0f2875f03ae015450a878d0316045448380d1023a0ae410dc0c7041f030436241d7939a1c5c28d85270f6a144c0eb81db8e2e07943af81e303a2241c36080d101b20b0c3ec88f70ebe0744440818d0ef622241ec839300ea065c1d241d78a3607943af85210fc61e9c37c807d038f17b43e7407d932201f20dec1e310da1f6403183d3104d06ee2f587ee823f03a40c9811f04e60636153877a823f05c43da80170ebe2184055826d0df20b0c14680d1023e1dec18d882b031a048403187cf08321f620c6c42b083e09743e787d90fd60c3c46783fd115505c600b875f10c202ac02a817d00c61f64211812501d2064a09ec1bb04b606cc3da85f1081215140fb81d1027a061c17882c305b61b043af413d83a21ed44b880ef03c61d7c26a850500c60cda075c239082a066c047ca010295004e1e2832f0295003600689cd011e0e6c009800d08ce1ee2047c013001a16dc0ed8233070e156c2288237057208e200ac53104350036006855b1071004e006855b08a20c2c074841c801b28541ac8013074e04f40068449031a10742388233078603ac00a82431182114407887d906d21c5a006c0130b8e15542e1813d07860d64119839b0f72168c21386cf001a03c2009c35908c604f41e183590026023c2eb817104d6228422b83f107e505c610781c6811f151409e401594b20b7c21d4013802604f41ac839b069a15141e185d704c610e2009c13d07860d641cd85790a7215fc17280150026175c182835f06c612e404783f308ae10e209ec13d045e16dc0de81710af20e6c23485ed0d9d06f60ed82b9083905c609e8233056e08ba09ec2330736156c22881bd046e05c409e855508d2276a09ec171037a1f243d8835903ae1f4c239813d090e114a0b8c35904660afc40d8170857f11442ad8233037a08dc15f87ad05de071c15bc2b701e10bbe15f835907360bbc23189c285df06f415f84510ab608cc11b839b0aaa11a44e142bf88a2156c11981bd046e0bbc18782bb057d0bbe2ad8451113213d40dd82bf88d20ec211bc7b50fc61f3c292830f1131075e17783fa837b08e423881bd057a0e1a0b8c39d02e106f611c81bd057e1f8a0dec23907360d342a58555057e0d64119855b0b6e1be43d387b502e20d0426a80a90fb2208419a8a6b0c7e069c11b859f037a1b1c336880903ae0f6c20140a985de02a2239c35902e108ce01c87ef08e60aec119447380721fbc234c2bd0839119e2aa8256887718d425e843b14b1118e22483fa88af0b8416f807484af15141e18635106505c629883fb07ea12ec0b8825688a70d641fd44458a6207940fb443b874e0fca21cc00d0dd905be16e83f880a305bc028414994ae05244a1443783260bea21ac6030546111430b4431946e13b2217c059010110b644882828853121c0688880880301640a5418383aa060a1e2c0c904720fda0e0c411029305bc200404d809a031c092405380a60f1402c8096826f05340e086ae80bf04dc02f4081829202020a3c147010110762398080830f061c040405980b2020202dc05b0101031e0638080832f)) (q (ReplayFast.packedGroup 6 0x2404044802f0e122824395829f03ae135428b80a1060a0a0c2f381b7027a0f5c4d940a18056009c2ff86030275011e3c680170ebd007e0158027142a1e2c004827b07060a141368033114a011c18788cd02420a7436681b3036e02d42ad80a10e12088440482010cf61c5c0f8801f0582130441240b58706149406340a181fa0e0c1428027006604840d9830f053a2334031802b0f1a064c178822105860804368812b0ef6180c412404784da0e0c01388a5050a00cc031802b142a02d438480e30e2e1f643da80bb008e07c44308a090e5604b40db82c10142007c33d84d7033a1192071c26d0706009c45282850066018c26a87170176011c51c8a090e5606dc00f80e2816b009c031802b01ce05543ec80b50f69039e1368383004e229414280330056285426a89cd01ce180c154888910560b2c3ab827d0b661e040e981da81cf0e0c3b380550a8a28cc0b8400980d2039c00487cd00d2266c08680690f9a00244cd8992821b0e0c01385f70c8213ac0b4406980122754015838304b60e141d580690a6a1f3c38b80bb021a1ed40e7830f076e0d4401f81ff036610b2086c385004e00244ea80690e2e1f3c0868a2f02861f62086c04b0ebd030619e888680d30e141d5800907061f3c38b80bb00d205ec22f8931109e1f643da8421114d01a638b80bb004e1e9c37c85930706275406085190ace15740868161004e1e041668068821b010c0bf810c818303043af81610f6a009c2c980270c0600ac44e80490fb209cc0cb8a6e80d30a944164009801201a4073c3ab13a20e0c2b289af004d01a600487cd13aa00ac01380690b6e1024043c2bd05f101a64ea803980d209ea004c7cf01ce009c4ea8009068a0e0c18787ef0756073c1db80870fb22334015825b0a6a005c0c982f10dee00e2002c6cd004e180c0158383000a282442181bf100d039e00483450706275400b838507560afc060c16112fe009a01cc42501ce00ac01380250d8a05344ab841102da0b9a004c7b500722754004838480731ed40138039018220d4245873d0c060582060c0cb13aa005c015825b004e064c17c82730f6a0154092812303d205b42a380c1029a0bac17341998ef60b2c0cc821883a3239c32381350cda07644d141cf8706148c3da40db8326036a0dec0d50c9106b63018306834b02dc0bd845f0d4904b618d84290b65028632288070cca04b405041a3813e041a042c17f00860ee40424149934603540ec8a35039d038e0ce8135100e1a4c2cc80e2820b05240828942831f0f3c4ef41718df2009c1c1812102e21ed20c3c69d0f55042e1688662820b04e4226814681ff05e40bf84af0345009e07f82bd020a0e0c07f802b13aa063c0d2819504f6042c16e82ab0dc209cc05c8175030e065c0d9807513920e64013410b832a09ec1748033021502e62b283490a421bc405c81ec821715941a4852114360aac3a98a2102b21bec0f681b702160a04037410b822e06b40bf83bd10a207cc08541ad8cd209da0d2c161055603fa0cac38f04c60b12082c0ff057a03fc01589d5031e0414177838f04b20aac3b6825b0326032406d82f103f60f2c22b8059126504161f0802b13aa0bbc1bf85ee820714dc4b940ff855e00ac4ea80ff0ebe040616e8273030e065c0de807481ff0e0c10d831d031e083c38b82f313aa0e3c0ca87eb00561e9c37c826d0df609d40fe83b703ba02b407f81b7026a19ac0808907035a1b42080c0d7020503fe37c87a7076e0774056826d0df61cdc07f89070da228d40e882350586040446d892f0542280c08c882c820302ac37c8179020a069432d834f065a1cfa07fc3b701ae036408080ff06020a84188830d0d75077613686fb10c201bc08189070da228d411a81dc820706dc06c80d508ca04d435c869306220cec081834e83fb1ed429b82df120e1b440e88235066e07f4083817f056d07f612d80ab015a0694085803f03f906963e287a70df205d40bf817903f6052c0a388e70f72016c0998135034a1b1213ac21b07060c741078717031e0bcc13686fb13aa0e3c0ca87eb0056096c2f887a70df20f8417484d50ff20d2c1a280410a921f6413a81b3036e0a04158817f069b19a40848a0d120d09d61a28341076e13543fc826d0df6217c4308737015a0d3448381d30e0e202413a82a0869b034407f851c869713543fc826d0df60d2c0db8359015a11941af834d04eb05fc0bc827504ed0d7e07f834c86b30ac40bf8669056d0d2e13686fb0c7e217c1a5856705820c64348867c869b09b437d81b705020ac608380d50cd2202415883bd05421d121a5c26d0df618fc42f88610352159c056863c866f0f9c285432d87ce14440f383330f1d0c760dd821a85c729044cc421b855e00ac4ea818f07060b8c37c87a70f9e0bbc1c787eb041e1c5c05d82b30ebe0b7410d8272841f275401581ef8326005c139875f0586115c360804f03a207bc1b78371041d0c16137827114250bee1618a6708ad0be612d843685eb00cc15942e393aa0b8c179c9d500560bbe12d82c485c70dfc3f740398fde00e43f542df81a2036452b87d8838f061c0e342c9802e1d6a163c2bd0f6909d613a82c7143d0b1617982fb032e115a13bc94d04ee239a124c45f016e02c412442bf870a1d643af85eb09f21d6a06dc0c901b507a644281e8856f01bc1ba41138a6e) (ReplayFast.packedGroup 6 0xa14002802700920e0c0068521142a0074009845f02f602dc385883d0f4a23d43fa85e5062e235c01688a90c2a05cc11a822d04621c942de824909d626a2016c02700920e0c00685210f020b3400e8a15005619dc392882c8027003402483830a42009c00e80050072285401580bb012228241a1816f122606dc0df84e5002622a401682cd022d004e1c18027001a282400e800502f2004a016c383001a00ac02480270a42031c3b3801d000e285440588a90916045c2de876f0b5e211a003c00500920e0c006802d000e0bd436f402d800a03f41f08708800f00140248383001a02ec15980af0706001400680490566009c29080bb1412007401c8a1501220d0c0b7891309ca1d4c30182cd0f0209f44c14005804e01241c1800d0a42001422f87a5103202c450a822b017a282447a88d7000e0a141e88983059a219a003c04907061484002800d004e117c05e88f511ae0fbc18483eb0bc2282449888cd04561e9440c80b1006622a44c18615052a0b44381802d0eb100160028285004e01241c1800d142a00ac1e880430efe0ad400382970f061d8407c8136808700e438b8017000b009c0248383001a148450a8033000a1dfc049806304da22943c480450f06093c0968760800b009c0248383001a1484019802b00d2180c16687810eae007405080a5036606dc0218703032609cc16186ff0672185c036899f00090296013803300d2180c3ab80a104de0a0a050c00d00920e0c2908027003a180c05980bf05021cdc1f2810f053101a60198069014a1d4c021c383037e003402485210e5628242238039142a010c05086cd09ca0672052c383001a0124290872b1412111c01c8a1500561cdc09d406980660a0405f80b3001a012401383830a420c0c00e8737007228540158299062a04ea024c00d07c201a401cc0270bee0f84006838312d200e2006c9d5005601240cd800d0c660efa006c00d07090126065800d801a2744024896300922732048c383005617442f288bd062e0c12024c049055e066c10f4049855e066c0158383009209ec131863501f61c5c04880bb06d2230c3ec87b508360f0c2a284d30486168a048c02b055e18d413180fb0e2e02ec0cd87e705ee009c1c18451012208ec3da83c304ae059c2678247070e125c17340918f4e1be42ad838b02ce1ed4292830f11960fb40db81bf07aa0f5c5054049804e0e0c157819b0056024400b82730e2e1be43d3877b009209bc12887b48123009c1c18521055e066c015809101fa09cc3af826d05860a3408f833901a20a0412a87b50ef60c3c36188fd059e0fbc1c580de81231c5c3bd802707060b342ef86f90ebe02ec510897f10c209a40db844a81170b24388408384ba09ea040c027075a0e0a036c25b0205010e1c181b7004e119409a88070e8a164419c87250b76020c3d540138f52034c19c88068023016449d400d802200344ea82af01b50036009800d12c5004e4e6800d801a28fc0dd400d8086004c00683830aca0ba400884270056009c155830b057a1b84228803b00d9004e0068043004e0ba400883e114420aac38286e10ea600ec00985370b1a23dc493858680270e0c01385650a4200ac0ac815f04da0e0c2b28521004e286c15e830b051a246c19c899901aa035c220849108d61ae42328a0280230044157801280232854008878d0087003401382af0472010c0cc875e8087066c013802b04e61dec161893b0c0609bc3408059085e07940a58127014a0dc415186c5040205340d84011947e00444ea403b8706009c29085650bee00ac26a8593072e0f1c39e4011804e17dc0068383057a066c15585650a420c2c228802b0e0a1d9c370803b008610544e9801114421d4c476815901b20b4c0a9811705021844418401184e6079400882d905b624ec4f58059018a052a021c00d004e17dc1c185650a420c2c22882ab0ece00ec38286e1057a066c50d85b7005601b451087530df60564040832f0116016c1fb84cb0156031424381530de220ec30980d7036e077c2c681d10a22010c1dd886e8103052c04080ab018a11640a9816b01b2103c4e9406d833609cc0f2893b00b20dc4135814b09960314048836b107500ee01385f707061dac19289d2801b00344b1827b04ba003413d827f0076058c480403b804e18d401582bd0472094c0cd82ab0586246c4cc8487099a10543b7400d84f60eac50a878d04ba009c38b81630ebe0034061803b0fb229143bd403b8a6200ac20a80e3007603741c3806c81c718d423b83c102c9037601d87b881870e0c3f787170ebe009c3da826d09aa030c3ec80d9066a29ac47686110809030e20a8341055e03dc075400d82c61d7c015863504c60f0c2138167001a0e1c264849505c61f6205ac027070609b437d84d50a2e02d422a84610c1218fc10284ed036e0bf431e859901aa234420340b584da009c2fb838309aa179c18585630ae2080c08e88d91002030c47186110519011e01c89cf003d00e6023801f0012285401c827b0056098c00c827e8073011c01c801e808f258c00fc01f0f9d00be4a081c10819007e004827b004e0e0c2f88a1500561e2c00f802f068a149418788cd053a1b34023843d0e12240437c8717016a02ec425871f1196282405087d9068215d42cc80dc805f007c0158027142a002413d8383008e1e3438b80bb034a))) (q (q (ReplayFast.packedGroup 6 0x1a045c09108a20014174808b0042024c3e783690fb1024e07889ce81230df41b9809101260d5c29882bb000f001c3af40938122001404a855b0126073204ac0910036156c00280cf087a0264049c5f702d22742048c005012202541c68093087a0aec04cc75f12461dea049c06511ee011c072858d06f204cc049409585760732049c44f090e184c20388b681230df400280650112096c03c8227044200a445a850f06a600ba028c4a100a2103a01ac035011f00a4113408b86fa0014044825b00f2089c1108029116a044a031c1e300c50186011802d0f7100861438702802b005413d400380060082000c0610001022604a800081030454000407987520002036c329000101ae2fd800080d326c40004067872a0002032c52b0001018e413800080b7262c000404987420002023c1cb0001011604e800080870ddc000403b936a000201cc779000100d609f800080630d94000402f86c20002016c3550001009e0e180008047097c000401f8656000200ec4f70001006e1178000802b14ec000401386420002008c3230001003e29f8000801b203400040098bd20002003c2610ef500162f680008007137c000c2af13aa00043d3800106621d8a000c007004e003400480010056004c2f8838303ae1dec2048603003a006c00185990c2a044445f40038706002400980010036135400685f1004e00ac0eb8409003a1dec30180050f9e096c00789610fb200542db8003002218fc27681b307020c3425887b5090e271c07a80ee802300ac12d800d0706156c1cf8389096e217c0ba81b304e60044113401b801a17c4013802b03ae102400287cf003606443e2401d8a2e149452d87b4800700ac0098027001a00240008005001e00541c1877b04de1bec2f881d7081216dc301825b0df20a1431d836d11b21a7435f866f0d2a0c7c2bb83a3000602b438f828309aa145c09e8a3d09da03b404f8346801f00241c1800100260014013800d0ef609bc37d86030df20a14228801b09aa145c51e8443001e11bc35686b10b3219b42818615113a0a4c0018a0e801f0e2c4944001800a273c009801f0706009c00680090bee0ba4142801d0c1615c42ad85630056135428b879d007609ec13182ab002a25840f588d90d3a1dbc3388695063e121c000802304e2026400180ad0bce0a0c076809f03660ccc0848227082600fc02d80f5001e20ea000c4d500020c4c079401d8706009c00684d50a2e1e7415585f708aa1184304863f06ba08140db81ab126a0074309891b12ba166416a401f8012004c155801f010209ec00d8191081604e436e401f8012004c228801a803b00340138005091612b40d186488037009c00685f10056075c20488e1011224ec17680ab08010056006802b004e12243ca84b3058605d4139401380120e0c00380130ebe009c006826d0df6018c37c80150ef60e0c26a8005001a009c16585b3035a06a43ca81bc802b00241c1800700261d7c013800d04da1bec03187d90df200143bd8603059620ac44485b3063604b43ca812901a2035424387b50896104c29284d9034e0ccc2778a0f033e153446c401380120ba40198901004e00342fb8383000a018c0f8826d0df6004c26a8517007602d42f3801508aa1184304863f040a06dc32480d51346041c51a81d5095a20b42cc8612802b09b401385f70706003426a85e7000a02d437d81f10616158c011857101aa268c1ee8a3503aa20b2009c00d0036004c00e845508c218241c18525004e003413686fb03e2018c2fb8005003e06dc14084e10bce0054324401f8706009c006826d0df6018c0028861015a204450784f30caa1a3c18c401d8706009c13686fb0616008c27380ad10c1004e00d8383004e003413686fb03e2018c0028013003e008c22a84610c1207b440881b708ca0072011c383004e003415585f700560c2c2b1857100cd007e0068027000603540a482d10da1004e13680270706003437d81f1003e11542308609040a004c0f6401f8706009c006826d0df60aac2fb802b0616158c2b88067040602b406a869d020e0ecc368401b8706009c006826d0df607c403185f70a4215941568079003602e41408013836e004a00ec6430ca9004e00680270026005606a81070da204240bf810a802700141c188110c7a13b2004c259002e09640098009004e00ac00681930192001c4808063002a09b43ec827308320b0c2714015804e17dc1c1800d0326032426a806304da179c00a80db011e10644e9401580560e0c006802700c6064c00284510616158c2b8827305860a343ca809f00d500260028711001217c400e400980120032009c01500560034013801f002e08dc2f8825b03ca075c20487ff088a06444708023029a004c49d82ed0d7a0a6c053842e803f005414280050115005600a82588037009c2fb800d070615941db82ad02b201e40a7801b0b75005600389010be200740648193005600340138063002a1f6417c8419031e102200ac027001a018c2f8801d13a600ac0c980c903f600340138419020a023c2288139005e0b94040827b002a078c4ef401d801a00ac013804705f216dc2044007800a28fc0034013881604e44f0400783761f3a002c00d07c200e400f800507c203f43848007000a009c0248383001a004c018803500ca1bbc4498949108e03843744013800e) (ReplayFast.packedGroup 6 0x9ec0018263003618d400a8045000e005c044802500020f240fb805f04450066002801d0032000c2c98717003e000c00787b512a21d7a00fc003001e036448f87b480330aec00f4005801a0074002801905760044001401980060064008c01700221d7a00cc1a10027000c13982c3072d001600e800d003e0ae400280030a36164c50b82bb0e2e1f3c05d83b50032004c309868108820574248846d0d361ada00fc2af001a0074001819b000a007c3d387170f9e02ec1da8681058609ca00fc25b03360ba403989ce803b00ac001801d001a09ec00f851f0c6a010c0228309075e0d4401f8030803f003c163401d84f60034003c635008a0f2400a82f904a624ec003400d870a0abc006801f00560402006c01f001a0abc015801c801b003400f82af005600bc12c8003076e096c044851b006616dc00782e9004e115c03b819700b2089c2ad80230b82072401083cb0cee025c0bc815b1039009e00183b704b60224007851b05fe00cc2db80270ebe01043ec80290ab601842dd83df046500a600182270442016402e855703ce0f7c1ec803d0f71009e019869900060edc12d8089001e146c17f85b705d20aac020876f004e000c113822100b201742ab81e707be0f6401e86dc804f156c2dd858d043a008600183b70a3624bc07f84b0803b000c12d8089032609cc22b804f00b207d411e809a801b00ac01a801d121a007400f88c1071e006c007801501120114006806d0799007600f819504f5001e00e8006803f0e14001803b001e007c01085930a36285c01380290df21ed400b802d0ebd00a62fb856d02d1009e01085b7081201ac00f4021805600ec00f801707c2000c007827b002a099c0448043003607dc0148222803f000c00780270a36008400f80270b6e102415781d6804f00ac01a803a803f000c01d800f05d2007c2c9851b004e00cc01783b70b7e00dc480814f052219da01bc07f00f621cc47f8716803f00ec1f0800f0e1200d415d82650ebe1c5c3f58a21002a099c05d801e806b0f84003c00f04f6099c003402f801e04c43da402d8006164c15283b712a616fc125856f0ac209340c38924800f022413d8015000d009e001851b00430aec2ca87b4803f000c43081b3037206d410a8211010a287c168834c803b000c133800f0036010c0448227003e088402c823d006e07e200cc79f04f1004e001851b042e0b5a007c01301d2003a009c2bd001f00241c28013001e0634001819b00320084026875f0fd600464bf877a801f004c15d80190576066c0a880030066066c010827b0a360ba402685f70b260e5c309815d001e156c0a2400f8112003c00e8011139d008600d8166802700ac0408013031a0aec009c0130033003c12d808903ee25e40f0893b038e09ca009c02b070a00ec00183e1001e096c044801300321c5c05d8021009201843dc804704420074113820b06f608f4104830900b200bc0e3807506b60d4c097814701ee212c3ec4021800610fc05d877b0ebe1e9c37c808904b60ba4010802704f6146c4bf806f005a000c1108227040e155c02c807508ae0f8c0f3402780060224021801b06120884113884b07de08f410380590fb21144017807506b60142010c003087e0df405d877b0ebe1e9c37c8089001e008413d851b12fe01bc013802d8ab605643d183430ced009e001837d044200741068557061208fc0f3884b07be1f62010c0030112003c021801b044208f4106802f0482089200cc00304b60d14174845d10320aac0a8807900661d4c38281750452243c05d8019096606bc4a7872b030a023444b81190de6124a009c089001e008c00940038012000c4ea802103ca019402d8327067e0504034803912d900864ea804b0005002e17083e9038a03ea001c0030709001e00d80348007000c07482bd00072754010800707d2000c01582f88007001c001802b00420fa40318189000a096c04483a500ae0b8422b8023005a016404d800b13ce1074066400793aa0194010800703360aec002815113a1000e4ea8021004e018c0c4834500060aec026c3e904b6094c0298456804f275400280210336009c033875b043e1d7a013c19b00ca10cc02a80a3009a216c0138a5e80cf01940338345043e000a033c0050eda1c44165899901821f1a024c06708fd00861c2802113a9004e009801c80430014010806300921d6c3af82bb00f10126010803b0092019403882bb00060d1419f85090b1a0e7413d817d076e084a038c06300f21f6449881ef00e21c5a031c3d300c5012601582e90066021c02b80490ab609ec04582bd08be000c0be88db076e05640bb408b85d2022c0f780030e2e05f41db80bb068605642e0806f0ced022e22e8151129e05d40c980bb11b61c32043c065068a23dc1e9800300f30af40e38150807700144e8402193aa00ac01d8005010e01e40c081cd0042020402b402188ba008415583690edd01e601d800500f2021e2ad8023005a0184185845d0d9d01e602b803b0a6e23dc08982450112096c03c8221002615644f34057800a022412d808f00f100ee01580570076006c204806b810e0a3c3bd4057805600ec1b98081000a019412d807900d6015a01dc00505d20244228808b0ab60c2c01987cf0e2e1d7c1b48157031a1f6400287cf0ab6006c01d80cf02fa1ed41a183b70235022e04582bb00ca)) (q (ReplayFast.packedGroup 2 0x94a001c00305d20b0c22b82fb051601dc0c1896e800b0034000807d057a0aec001800d0336003c00083e906820e940a88a21058609fc15587530eda23b4054876e8003003400280190002020c00180170a36003c00185930f6a1d7c19a891f127a0a242834001801a006415d80030342000400980108003) (q (ReplayFast.packedGroup 1 0x28fc000c00d0002000c005818a80070004006807d000600140744003800a1dec153800d0002003c00287170df21e9c3da875f14421dec402800307d2) (ReplayFast.packedGroup 0 0x275400480010fde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2451640 : (runProg 6 (evenMask 217) (s2451640,get4 s2451640 0) p2451640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h44 h58 h59 h64 h84 h92 h93 h122 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2451640 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1023,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u7 Z343 7),(R u30 (R u26 Z1305 26) 30),(R Z2378 u126 126),Z3608⟩,⟨Z548,(R u37 (R u1 Z1677 1) 37),(R (R Z2615 u59 59) u179 179),Z3941⟩,⟨Z779,(R u37 Z1906 37),Z2792,Z4066⟩⟩,⟨⟨(R u65 Z63 65),(R Z1124 u94 94),Z2257,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z410 u137 137),(R u30 Z1457 30),Z2421,Z3668⟩,⟨(R Z596 u92 92),Z1750,Z2658,Z3967⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),Z2833,Z4093⟩⟩,⟨⟨Z156,(R u71 Z1171 71),(R u37 Z2278 37),Z3322⟩,⟨Z467,(R u30 Z1524 30),Z2473,Z3813⟩,⟨Z696,Z1814,Z2690,Z4005⟩,⟨(R u84 Z891 84),Z2051,(R (R Z2885 u64 64) u184 184),Z4127⟩⟩,⟨⟨(R Z298 u69 69),Z1222,Z2343,Z3443⟩,⟨Z519,Z1589,Z2545,(R Z3907 u93 93)⟩,⟨(R u71 Z736 71),Z1866,Z2757,(R Z4050 u93 93)⟩,⟨(R u84 Z948 84),Z2117,(R u57 Z2926 57),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1053,Z2203,(R u30 Z3178 30)⟩,⟨(R u71 Z362 71),Z1358,Z2385,Z3632⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1712,(R (R Z2641 u113 113) u123 123),Z3946⟩,⟨Z788,(R u37 Z1911 37),(R Z2803 u126 126),Z4071⟩⟩,⟨⟨(R u65 Z68 65),Z1129,Z2261,Z3297⟩,⟨(R (R Z436 u89 89) u105 105),(R u30 (R u26 Z1506 26) 30),Z2434,Z3703⟩,⟨(R Z620 u5 5),Z1755,Z2676,Z3972⟩,⟨(R Z833 u145 145),(R u101 (R u71 Z1997 71) 101),Z2841,(R Z4100 u126 126)⟩⟩,⟨⟨(R u84 Z179 84),Z1177,(R u101 Z2304 101),Z3327⟩,⟨Z479,Z1565,Z2482,Z3823⟩,⟨(R Z702 u94 94),Z1831,Z2694,Z4009⟩,⟨(R u84 Z903 84),Z2057,Z2890,Z4134⟩⟩,⟨⟨(R u71 Z319 71),(R u84 Z1227 84),Z2348,Z3469⟩,⟨Z525,Z1606,Z2557,Z3915⟩,⟨(R u71 Z745 71),Z1870,Z2766,(R Z4054 u93 93)⟩,⟨Z969,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u122 (R u121 Z2974 121) 122),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u30 Z1087 30),(R (R Z2220 u105 105) u123 123),Z3231⟩,⟨(R u71 Z367 71),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2404,Z3639⟩,⟨Z576,Z1727,(R (R Z2646 u113 113) u123 123),Z3951⟩,⟨Z795,(R u101 Z1934 101),Z2808,Z4080⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1143 7),Z2266,Z3308⟩,⟨Z447,(R u30 (R u26 Z1511 26) 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3745⟩,⟨Z629,Z1763,(R u84 Z2680 84),Z3977⟩,⟨(R (R Z859 u89 89) u113 113),Z2022,Z2855,Z4108⟩⟩,⟨⟨Z185,(R u84 Z1209 84),Z2329,Z3382⟩,⟨Z493,Z1571,Z2486,Z3866⟩,⟨(R u7 Z713 7),(R (R Z1844 u44 44) u164 164),(R u37 Z2714 37),Z4016⟩,⟨Z917,Z2061,Z2907,Z4139⟩⟩,⟨⟨(R u71 Z328 71),(R u57 (R u26 Z1244 26) 57),Z2356,Z3506⟩,⟨Z532,(R (R Z1653 u92 92) u94 94),(R (R Z2565 u58 58) u178 178),Z3924⟩,⟨(R u71 Z751 71),(R u101 Z1890 101),Z2770,(R Z4058 u93 93)⟩,⟨(R u84 Z1002 84),Z2154,Z3052,Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1109,Z2253,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z387,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2414,Z3661⟩,⟨Z587,Z1734,Z2650,Z3961⟩,⟨Z799,(R u101 Z1938 101),Z2817,Z4087⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1149 7),Z2270,Z3317⟩,⟨(R u26 Z454 26),(R u30 (R u26 Z1517 26) 30),Z2462,Z3753⟩,⟨Z653,Z1788,Z2685,(R Z4001 u93 93)⟩,⟨(R u26 Z881 26),Z2029,Z2862,Z4115⟩⟩,⟨⟨Z287,Z1217,Z2335,Z3388⟩,⟨Z503,Z1584,(R u57 Z2497 57),Z3897⟩,⟨(R u7 Z722 7),Z1857,(R u101 Z2742 101),Z4038⟩,⟨(R Z940 u20 20),(R u57 Z2076 57),Z2911,(R Z4145 u126 126)⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1251 57),Z2368,Z3551⟩,⟨Z541,(R Z1657 u92 92),Z2594,(R Z3935 u126 126)⟩,⟨Z765,(R u101 Z1898 101),Z2780,(R Z4062 u93 93)⟩,⟨(R u84 Z1019 84),Z2170,(R u57 Z3110 57),(R u84 Z1019 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1046 u5 5),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u7 Z344 7),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R Z2380 u126 126),Z3610⟩,⟨Z551,(R u37 (R u1 Z1678 1) 37),(R (R Z2616 u59 59) u179 179),Z3943⟩,⟨Z782,(R u37 Z1907 37),Z2795,Z4067⟩⟩,⟨⟨(R u65 Z64 65),Z1125,Z2258,(R Z3262 u123 123)⟩,⟨(R u65 Z415 65),(R Z1473 u157 157),Z2424,Z3670⟩,⟨(R Z597 u92 92),Z1752,Z2659,Z3968⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),Z2834,Z4096⟩⟩,⟨⟨Z159,(R u71 Z1172 71),(R u37 Z2281 37),Z3323⟩,⟨Z470,Z1553,Z2475,Z3816⟩,⟨(R Z699 u94 94),Z1817,(R u84 Z2691 84),Z4006⟩,⟨(R u84 Z894 84),Z2054,Z2886,(R Z4128 u126 126)⟩⟩,⟨⟨(R u7 Z304 7),Z1223,Z2344,Z3445⟩,⟨Z520,Z1597,Z2547,(R Z3908 u93 93)⟩,⟨(R u71 Z739 71),Z1867,Z2758,(R Z4051 u93 93)⟩,⟨(R u84 Z950 84),Z2122,(R u57 Z2927 57),(R Z4156 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1056,Z2205,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z364 71),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3633⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1723,(R (R Z2642 u113 113) u123 123),Z3947⟩,⟨Z790,(R u37 Z1913 37),(R Z2804 u126 126),Z4075⟩⟩,⟨⟨(R u65 Z69 65),(R u7 Z1135 7),Z2262,Z3298⟩,⟨Z440,(R u30 (R u26 Z1507 26) 30),Z2435,Z3706⟩,⟨(R Z621 u5 5),Z1758,(R u84 Z2677 84),Z3974⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),Z2843,Z4102⟩⟩,⟨⟨(R u84 Z181 84),Z1186,(R u101 Z2311 101),Z3328⟩,⟨Z481,Z1566,Z2483,Z3824⟩,⟨(R Z704 u94 94),(R (R Z1839 u44 44) u164 164),Z2700,Z4013⟩,⟨(R u84 Z906 84),Z2058,Z2893,Z4136⟩⟩,⟨⟨(R u71 Z320 71),Z1228,Z2351,Z3500⟩,⟨Z526,Z1641,Z2560,Z3916⟩,⟨(R u71 Z746 71),(R u37 Z1875 37),Z2767,(R Z4055 u93 93)⟩,⟨(R u84 Z997 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u122 (R u121 Z2975 121) 122),(R Z4163 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u30 Z1091 30),(R (R Z2222 u105 105) u123 123),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z368 71),Z1384,Z2408,Z3644⟩,⟨Z577,Z1728,Z2647,Z3952⟩,⟨Z796,(R u101 Z1935 101),Z2811,Z4084⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1145 7),Z2267,Z3309⟩,⟨(R u26 Z450 26),(R u30 (R u26 Z1512 26) 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3746⟩,⟨Z632,Z1765,Z2681,(R Z3978 u126 126)⟩,⟨Z864,Z2025,Z2856,Z4111⟩⟩,⟨⟨(R u84 Z186 84),Z1210,Z2330,Z3384⟩,⟨Z494,Z1572,Z2487,Z3868⟩,⟨(R u7 Z714 7),Z1848,(R u37 Z2716 37),(R Z4034 u93 93)⟩,⟨Z932,(R u57 Z2067 57),Z2908,Z4141⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u26 Z1245 26) 57),Z2359,Z3519⟩,⟨Z535,(R (R Z1654 u92 92) u94 94),(R (R Z2566 u58 58) u178 178),Z3928⟩,⟨Z754,(R u101 Z1891 101),Z2771,(R Z4059 u93 93)⟩,⟨(R u84 Z1009 84),(R u122 Z2159 122),Z3095,(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1112,Z2254,Z3245⟩,⟨(R u1 Z392 1),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2415,Z3663⟩,⟨Z590,Z1735,Z2652,(R Z3964 u93 93)⟩,⟨Z800,(R u101 Z1939 101),Z2821,Z4088⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1165 71),Z2271,Z3318⟩,⟨(R u26 Z456 26),(R u30 (R u26 Z1518 26) 30),Z2463,Z3754⟩,⟨(R u30 Z664 30),Z1791,(R u84 Z2686 84),Z4002⟩,⟨(R u26 Z882 26),Z2030,(R (R Z2880 u64 64) u184 184),Z4117⟩⟩,⟨⟨Z290,(R u84 Z1219 84),Z2340,Z3390⟩,⟨Z509,Z1585,(R u57 Z2499 57),Z3898⟩,⟨(R u7 Z723 7),Z1859,Z2753,Z4041⟩,⟨(R u84 Z944 84),(R u57 Z2080 57),(R u57 Z2923 57),Z4146⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1253 57),Z2370,Z3601⟩,⟨Z545,(R (R Z1658 u92 92) u94 94),Z2600,(R Z3936 u126 126)⟩,⟨Z771,(R u101 Z1899 101),Z2783,(R (R Z4063 u93 93) u126 126)⟩,⟨(R (R u84 Z1020 84) u92 92),Z2185,(R u57 Z3111 57),(R (R u84 Z1020 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1047 u5 5),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u30 Z3167 30)⟩,⟨(R Z360 u136 136),Z1341,(R Z2381 u126 126),Z3612⟩,⟨Z557,(R u101 (R u65 Z1692 65) 101),(R (R Z2618 u59 59) u179 179),(R Z3944 u93 93)⟩,⟨Z785,(R u37 Z1908 37),Z2798,Z4069⟩⟩,⟨⟨(R u65 Z66 65),(R Z1126 u94 94),Z2259,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u65 Z418 65),(R u30 (R u26 Z1501 26) 30),Z2427,Z3696⟩,⟨(R Z598 u92 92),Z1753,Z2661,Z3969⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z2837,Z4098⟩⟩,⟨⟨(R Z162 u20 20),(R u71 Z1174 71),(R u37 Z2291 37),Z3324⟩,⟨Z473,Z1560,Z2478,Z3820⟩,⟨Z700,Z1818,(R u84 Z2692 84),Z4007⟩,⟨Z897,Z2055,Z2887,(R Z4129 u126 126)⟩⟩,⟨⟨(R u7 Z311 7),(R u84 Z1225 84),Z2345,Z3446⟩,⟨Z522,Z1598,Z2551,Z3909⟩,⟨(R u71 Z740 71),Z1868,Z2764,(R Z4052 u93 93)⟩,⟨(R u84 Z952 84),Z2126,(R u57 Z2928 57),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1075 u69 69) u93 93),(R (R Z2217 u105 105) u123 123),Z3211⟩,⟨(R u71 Z365 71),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2389,Z3635⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1724,(R Z2643 u113 113),Z3948⟩,⟨Z791,(R u101 Z1932 101),Z2806,(R Z4077 u126 126)⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1137 7),Z2264,Z3299⟩,⟨(R u26 Z443 26),(R u30 Z1508 30),Z2439,Z3742⟩,⟨(R Z623 u5 5),Z1760,Z2678,Z3975⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),Z2850,Z4105⟩⟩,⟨⟨Z182,Z1198,(R u101 Z2317 101),Z3351⟩,⟨(R Z490 u90 90),Z1568,Z2484,Z3825⟩,⟨(R u7 Z707 7),(R (R Z1842 u44 44) u164 164),(R u37 Z2703 37),Z4014⟩,⟨Z909,Z2059,Z2899,Z4137⟩⟩,⟨⟨(R u71 Z321 71),(R u57 (R u26 Z1239 26) 57),Z2353,Z3501⟩,⟨Z529,Z1642,(R (R Z2562 u58 58) u178 178),Z3922⟩,⟨(R u71 Z748 71),(R u37 (R Z1888 u5 5) 37),Z2768,(R Z4056 u93 93)⟩,⟨(R u84 Z999 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u122 (R u121 Z2980 121) 122),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u30 Z1093 30),Z2250,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u71 Z370 71),(R (R Z1388 u89 89) u92 92),Z2409,Z3645⟩,⟨Z579,Z1729,Z2648,Z3957⟩,⟨Z797,(R u101 Z1936 101),Z2813,Z4085⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1146 7),Z2268,Z3310⟩,⟨(R u26 Z452 26),(R u30 (R u26 Z1513 26) 30),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3750⟩,⟨(R (R Z651 u69 69) u93 93),Z1773,(R u84 Z2682 84),Z3979⟩,⟨(R u26 Z869 26),Z2026,Z2858,(R Z4112 u126 126)⟩⟩,⟨⟨(R u84 Z187 84),(R u84 Z1213 84),Z2332,Z3385⟩,⟨Z496,Z1574,(R u57 Z2490 57),Z3895⟩,⟨(R u7 Z716 7),Z1853,(R u101 Z2729 101),Z4035⟩,⟨Z935,(R u57 Z2070 57),Z2909,Z4143⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1248 57),Z2362,Z3524⟩,⟨Z538,(R (R Z1655 u92 92) u94 94),(R (R Z2567 u58 58) u178 178),Z3932⟩,⟨Z758,(R u101 Z1892 101),Z2776,(R Z4060 u93 93)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2161,(R (R Z3103 u92 92) u123 123),(R (R u84 Z1017 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1121,Z2255,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u1 Z398 1),(R (R Z1392 u92 92) u123 123),Z2418,Z3665⟩,⟨(R Z593 u92 92),Z1737,Z2653,Z3965⟩,⟨Z801,(R u101 Z1940 101),Z2829,Z4091⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1167 71),Z2275,Z3319⟩,⟨(R u26 Z459 26),(R u30 (R u26 Z1519 26) 30),Z2465,Z3756⟩,⟨(R u30 Z671 30),Z1799,(R u84 Z2688 84),Z4003⟩,⟨Z883,Z2031,(R (R Z2881 u64 64) u184 184),Z4121⟩⟩,⟨⟨Z293,(R u84 Z1220 84),Z2341,Z3424⟩,⟨Z512,Z1586,(R u57 Z2503 57),Z3902⟩,⟨(R u7 Z725 7),Z1861,Z2754,Z4042⟩,⟨(R u84 Z945 84),(R u57 Z2083 57),(R u57 Z2924 57),(R Z4151 u126 126)⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1254 57),Z2373,Z3603⟩,⟨Z546,(R u37 (R u1 Z1666 1) 37),Z2606,Z3938⟩,⟨Z773,(R u101 Z1901 101),Z2786,(R Z4064 u93 93)⟩,⟨(R (R u84 Z1021 84) u92 92),Z2188,(R u57 Z3112 57),(R (R u84 Z1021 84) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1050,Z2201,(R u30 Z3168 30)⟩,⟨(R u71 Z361 71),Z1353,Z2382,Z3613⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),(R (R Z2619 u59 59) u179 179),Z3945⟩,⟨Z787,(R u37 Z1910 37),(R Z2800 u126 126),Z4070⟩⟩,⟨⟨(R u65 Z67 65),(R Z1128 u94 94),Z2260,Z3295⟩,⟨(R u65 Z424 65),(R u30 (R u26 Z1505 26) 30),Z2432,Z3701⟩,⟨Z599,Z1754,Z2664,Z3971⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z2839,(R Z4099 u126 126)⟩⟩,⟨⟨(R Z164 u20 20),(R u71 Z1175 71),(R Z2299 u173 173),Z3325⟩,⟨Z477,Z1564,Z2479,Z3821⟩,⟨(R Z701 u94 94),Z1822,(R u84 Z2693 84),Z4008⟩,⟨(R u84 Z902 84),Z2056,Z2889,Z4132⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u84 Z1226 84),Z2346,Z3449⟩,⟨Z523,(R Z1605 u93 93),Z2554,Z3910⟩,⟨(R u71 Z742 71),Z1869,Z2765,(R Z4053 u93 93)⟩,⟨Z961,Z2135,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R Z4160 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1076,(R (R Z2219 u105 105) u123 123),Z3226⟩,⟨(R u71 Z366 71),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2392,Z3637⟩,⟨Z574,Z1726,(R (R Z2644 u113 113) u123 123),Z3950⟩,⟨Z794,(R u101 Z1933 101),Z2807,Z4079⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1139 7),Z2265,Z3300⟩,⟨Z444,(R u30 Z1509 30),Z2450,Z3743⟩,⟨Z626,Z1761,Z2679,Z3976⟩,⟨(R u65 Z849 65),Z2011,Z2853,Z4106⟩⟩,⟨⟨(R u84 Z184 84),(R Z1203 u20 20),(R (R Z2325 u105 105) u125 125),Z3359⟩,⟨(R Z491 u90 90),Z1569,Z2485,Z3854⟩,⟨(R u7 Z710 7),(R (R Z1843 u44 44) u164 164),(R u37 Z2712 37),(R Z4015 u126 126)⟩,⟨(R Z915 u90 90),Z2060,Z2902,(R Z4138 u126 126)⟩⟩,⟨⟨(R u71 Z327 71),(R u57 (R u26 Z1242 26) 57),Z2354,Z3505⟩,⟨Z531,Z1652,(R (R Z2563 u58 58) u178 178),Z3923⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),Z2769,(R Z4057 u93 93)⟩,⟨(R u84 Z1000 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R u122 (R Z2998 u90 90) 122) u126 126),(R Z4165 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u30 Z1094 30),Z2251,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z386,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2412,Z3651⟩,⟨Z581,Z1732,Z2649,(R Z3958 u126 126)⟩,⟨Z798,(R u101 Z1937 101),Z2815,Z4086⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1148 7),Z2269,(R Z3311 u126 126)⟩,⟨Z453,(R u30 Z1515 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3752⟩,⟨Z652,Z1787,(R u84 Z2683 84),Z4000⟩,⟨(R u26 Z873 26),Z2028,Z2859,Z4113⟩⟩,⟨⟨Z189,(R u84 Z1215 84),Z2333,Z3386⟩,⟨Z499,Z1577,(R u57 Z2493 57),Z3896⟩,⟨(R u7 Z720 7),Z1856,(R u101 Z2736 101),Z4036⟩,⟨(R Z938 u20 20),(R u57 Z2074 57),Z2910,Z4144⟩⟩,⟨⟨Z334,(R u57 Z1250 57),Z2366,Z3545⟩,⟨Z540,(R Z1656 u94 94),(R Z2590 u113 113),Z3934⟩,⟨Z762,(R u101 Z1895 101),Z2777,(R Z4061 u93 93)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z2165 u105 105),(R u57 Z3106 57),(R (R u84 Z1018 84) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1123 u94 94),Z2256,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u1 Z402 1),(R u30 Z1449 30),Z2420,Z3666⟩,⟨(R Z595 u92 92),Z1749,Z2655,Z3966⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),Z2830,Z4092⟩⟩,⟨⟨Z141,(R u71 Z1169 71),Z2276,Z3321⟩,⟨(R u26 Z460 26),(R u30 Z1520 30),Z2472,Z3810⟩,⟨Z687,Z1813,(R u84 Z2689 84),Z4004⟩,⟨(R u26 Z884 26),Z2034,(R (R Z2884 u64 64) u184 184),Z4125⟩⟩,⟨⟨(R Z295 u69 69),(R u84 Z1221 84),Z2342,Z3430⟩,⟨Z515,Z1588,Z2541,Z3905⟩,⟨(R Z728 u143 143),Z1865,Z2755,(R Z4048 u126 126)⟩,⟨(R u84 Z947 84),Z2086,(R u57 Z2925 57),Z4154⟩⟩,⟨⟨(R u7 Z342 7),(R u30 (R u26 Z1293 26) 30),(R Z2376 u126 126),Z3604⟩,⟨Z547,(R u37 (R u1 Z1672 1) 37),Z2613,Z3939⟩,⟨Z776,(R u101 (R Z1904 u69 69) 101),Z2791,Z4065⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3116 57),(R (R u84 Z1022 84) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2451640 ok2451640)
