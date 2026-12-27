import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2485736 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539273) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 126459138850916) (lf 2617548835) (lf 2617548835)) (lf 7315496973) (lf 109412288176133265261609002)) (node (node (lf 112711552868493) (lf 3506545) (lf 112711552868493) (lf 112711552868493)) (lf 1053937981860438178) (lf 1761367) (lf 8855513644349823500462)) (node (node (lf 5704491029) (lf 117657945423896) (lf 5704491029) (lf 5704491029)) (lf 2523156) (lf 68725718556701) (lf 17114816699)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 46734143692805) (lf 59930430971973) (lf 3490073))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (lf 3020201989) (lf 62127843418185) (lf 62129722662989)) (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (lf 8707709976289488486540) (lf 136903762043093) (lf 132507192107185)) (node (node (lf 47830433718291) (lf 116558702215196) (lf 47830433718291) (lf 47830433718291)) (lf 1126003273486450842) (lf 123710025195735) (lf 2089087)) (node (node (lf 846763051944411276) (lf 16107044931) (lf 846763051944411276) (lf 846763051944411276)) (lf 7822338331541218279556) (lf 1062975421309026468) (lf 3162407))) (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 10847144907794593103878) (lf 132506252353681) (lf 139104396091621)) (node (node (lf 14027071633) (lf 12886007872) (lf 14027071633) (lf 14027071633)) (lf 1071953480082866342) (lf 136904298930329) (lf 2056419)) (node (node (lf 18143619751945) (lf 123156845821996) (lf 18143619751945) (lf 18143619751945)) (lf 1135012671898615964) (lf 12986944728738600452128) (lf 3326211)) (node (node (lf 18144022470681) (lf 14227767375) (lf 18144022470681) (lf 18144022470681)) (lf 44535120437257) (lf 9076870067985174806694) (lf 3473717))) (node (node (node (lf 10268778629) (lf 3457383) (lf 10268778629) (lf 10268778629)) (lf 25841543503907) (lf 1744981) (lf 69826572574823)) (node (node (lf 12013756563) (lf 16107233392) (lf 12013756563) (lf 12013756563)) (lf 132504104607919) (lf 14967070875) (lf 136905708339416)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (lf 12953559201) (lf 7181492323) (lf 3211535)) (node (node (lf 88521357631641) (lf 16644735060) (lf 88521357631641) (lf 88521357631641)) (lf 1679555) (lf 136905372803301) (lf 3440961)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293515) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6644129827) (lf 139653278580836) (lf 6644129827) (lf 6644129827)) (lf 13758931085) (lf 15906726059)) (node (node (lf 112711552966797) (lf 3424627) (lf 112711552966797) (lf 112711552966797)) (lf 11068262641749675245580) (lf 1540282755446259734) (lf 62129856913489)) (node (node (lf 117108257235091) (lf 131951596797976) (lf 117108257235091) (lf 117108257235091)) (lf 319511) (lf 53332690034775) (lf 68727732019293)) (node (node (lf 10478164982626875818004) (lf 13422362691) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 97926090784102505085681668) (lf 13134568226422340206660) (lf 3244315))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (lf 10773348923200854310916) (lf 62127843385361) (lf 62129722466349)) (node (node (lf 3288473609) (lf 3359103) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 123709622509721) (lf 1085498367919587504)) (node (node (lf 5838659603) (lf 126454307012636) (lf 5838659603) (lf 5838659603)) (lf 106115557187757) (lf 123710025162911) (lf 140204511772910)) (node (node (lf 253979) (lf 16912449603) (lf 253979) (lf 253979)) (lf 98530627489893313900199942) (lf 56631493189671) (lf 3195179))) (node (node (node (lf 581639) (lf 3539297) (lf 581639) (lf 581639)) (lf 1035923583015338118) (lf 5839167571) (lf 139104396091565)) (node (node (lf 1543675923) (lf 13422878792) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 9150593986187843141784) (lf 1859763)) (node (node (lf 1261025489527685128) (lf 16644407340) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 532527) (lf 1585320401323032608) (lf 3482023)) (node (node (lf 18143888220177) (lf 16107044943) (lf 18143888220177) (lf 18143888220177)) (lf 12101532526851584983048) (lf 62129454243913) (lf 3408183))) (node (node (node (lf 13490135177) (lf 3441003) (lf 13490135177) (lf 13490135177)) (lf 10994520702001000833058) (lf 1531274456545771540) (lf 110621361578709332567638062)) (node (node (lf 1677893651) (lf 16912539772) (lf 1677893651) (lf 1677893651)) (lf 106114751766673) (lf 53332555816989) (lf 8389615707)) (node (node (lf 102815008792731) (lf 138550948364346) (lf 102815008792731) (lf 102815008792731)) (lf 565315) (lf 15504023779) (lf 3326223)) (node (node (lf 123708011454623) (lf 125358687682646) (lf 123708011454623) (lf 123708011454623)) (lf 1925315) (lf 16712016101) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 139653412798566) (lf 11476983971) (lf 11476983971)) (lf 778319) (lf 1941613)) (node (node (lf 9961593105864873607174) (lf 3252619) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11068532859376786243596) (lf 9076798002144061571270) (lf 62129454063665)) (node (node (lf 117108257235077) (lf 94568469331996) (lf 117108257235077) (lf 117108257235077)) (lf 2039961) (lf 53332690001951) (lf 1711436586065690716)) (node (node (lf 88521223397517) (lf 14228676692) (lf 88521223397517) (lf 88521223397517)) (lf 125907840344261) (lf 13134568226422339960868) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3359067) (lf 10000343173) (lf 10000343173)) (lf 11611185285) (lf 101553901350691461298487312) (lf 68726792233005)) (node (node (lf 5436219409) (lf 10200743943) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 123709622493385) (lf 1007715)) (node (node (lf 118207768879251) (lf 139648446742556) (lf 118207768879251) (lf 118207768879251)) (lf 139100906021037) (lf 140202699579551) (lf 1148555360443678942)) (node (node (lf 10805829787) (lf 116561655005256) (lf 10805829787) (lf 10805829787)) (lf 8486430125394151096454) (lf 13208337187768711561254) (lf 3375405))) (node (node (node (lf 1630343) (lf 3391845) (lf 1630343) (lf 1630343)) (lf 1908903) (lf 5839151123) (lf 130307497500845)) (node (node (lf 5570224147) (lf 14228185172) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 6241869907) (lf 16712130791)) (node (node (lf 88520954912905) (lf 12482797626) (lf 88520954912905) (lf 88520954912905)) (lf 483359) (lf 1013431976446263456) (lf 3178761)) (node (node (lf 53328528777233) (lf 16913129596) (lf 53328528777233) (lf 53328528777233)) (lf 8560262142083443769540) (lf 128108608659657) (lf 3522871))) (node (node (node (lf 24740957888517) (lf 3285391) (lf 24740957888517) (lf 24740957888517)) (lf 102816082665643) (lf 119311307530437) (lf 140203907735783)) (node (node (lf 5704425491) (lf 94568200896536) (lf 5704425491) (lf 5704425491)) (lf 16174817457) (lf 53332555767885) (lf 8255135803)) (node (node (lf 120409073885339) (lf 109964048269376) (lf 120409073885339) (lf 120409073885339)) (lf 1614019) (lf 15504007331) (lf 3178773)) (node (node (lf 106113677893777) (lf 138552827412566) (lf 106113677893777) (lf 106113677893777)) (lf 5436448837) (lf 16175145161) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 16913465468) (lf 1351717) (lf 1351717)) (lf 1827023) (lf 68726792478821)) (node (node (lf 1302663) (lf 3277179) (lf 1302663) (lf 1302663)) (lf 130304812884133) (lf 9076798002144061472918) (lf 13577312605488510795824)) (node (node (lf 954846693886673028) (lf 13087506460) (lf 954846693886673028) (lf 954846693886673028)) (lf 103916399648923) (lf 69825364418591) (lf 139105000063164)) (node (node (lf 6936696433977169445004) (lf 15033983072) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 125908377247941) (lf 1062977070778040516) (lf 3359011))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 1026915284114751620) (lf 132505178579089) (lf 132507057873069)) (node (node (lf 14026940557) (lf 11543085063) (lf 14026940557) (lf 14026940557)) (lf 16040468655) (lf 119311307448473) (lf 2056439)) (node (node (lf 963857191810515078) (lf 109962706092076) (lf 963857191810515078) (lf 963857191810515078)) (lf 139101174472861) (lf 53332690051105) (lf 3252619)) (node (node (lf 14966579355) (lf 131954818023496) (lf 14966579355) (lf 14966579355)) (lf 40136939708425) (lf 9076870068535266394278) (lf 3178801))) (node (node (node (lf 9739988966106397196292) (lf 3539301) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1908913) (lf 14295916691) (lf 9298240007368015970476)) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 6376087579) (lf 16577781975)) (node (node (lf 14563877001) (lf 13893058618) (lf 14563877001) (lf 14563877001)) (lf 11732696719620588290078) (lf 1859683) (lf 3178765)) (node (node (lf 53330676293657) (lf 123159530176596) (lf 53330676293657) (lf 53330676293657)) (lf 8560262142083443753096) (lf 16175145191) (lf 3326271))) (node (node (node (lf 86321394720901) (lf 3408241) (lf 86321394720901) (lf 86321394720901)) (lf 102816082649251) (lf 118761551708308) (lf 131407411994799)) (node (node (lf 1677893637) (lf 13087473688) (lf 1677893637) (lf 1677893637)) (lf 12550824083) (lf 53332555702301) (lf 16980599003)) (node (node (lf 120409073868947) (lf 117660629778496) (lf 120409073868947) (lf 120409073868947)) (lf 1613893) (lf 57731139264581) (lf 3375385)) (node (node (lf 123708011454617) (lf 131956428636256) (lf 123708011454617) (lf 123708011454617)) (lf 7315497029) (lf 7315742763) (lf 3408201))))) (node (node (node (node (node (lf 286727) (lf 3195211) (lf 286727) (lf 286727)) (node (lf 2885984291) (lf 131956697071716) (lf 2885984291) (lf 2885984291)) (lf 14027432133) (lf 16040960235)) (node (node (lf 95118293049477) (lf 3539313) (lf 95118293049477) (lf 95118293049477)) (lf 1053944579064422562) (lf 1540282755446358086) (lf 9372026984762365821102)) (node (node (lf 5704425477) (lf 123155503644696) (lf 5704425477) (lf 5704425477)) (lf 20669825044) (lf 68725718491165) (lf 16846250171)) (node (node (lf 51129505521685) (lf 16644571200) (lf 51129505521685) (lf 51129505521685)) (lf 55530236715013) (lf 59930430971941) (lf 3522841))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (lf 6778363941) (lf 62128917192781) (lf 62129722662957)) (node (node (lf 2214731789) (lf 3473789) (lf 2214731789) (lf 2214731789)) (lf 8707709974640019669132) (lf 119311441764505) (lf 132507057856721)) (node (node (lf 2080579607) (lf 117658213859356) (lf 2080579607) (lf 2080579607)) (lf 1126003273486385306) (lf 140202833862875) (lf 8523735135)) (node (node (lf 846764701413179532) (lf 16107724912) (lf 846764701413179532) (lf 846764701413179532)) (lf 8412634141899923931268) (lf 1062977070777794724) (lf 3211559))) (node (node (node (lf 73735) (lf 3473761) (lf 73735) (lf 73735)) (lf 11745419427) (lf 8265082710607389065360) (lf 132507057823949)) (node (node (lf 14027202705) (lf 1597447) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 136903761928345) (lf 2056403)) (node (node (lf 10330320810210796666888) (lf 125355869110316) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 532539) (lf 1585320401457348640) (lf 3350935)) (node (node (lf 35736342749209) (lf 14228774996) (lf 35736342749209) (lf 35736342749209)) (lf 57729259970569) (lf 1908841) (lf 3506485))) (node (node (node (lf 13490004101) (lf 3506535) (lf 13490004101) (lf 13490004101)) (lf 58827026571307) (lf 51132995624981) (lf 62129856897071)) (node (node (lf 7748434236364146507923) (lf 2031623) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953460909) (lf 1126021967331868826) (lf 2056315)) (node (node (lf 10404368998033204142098) (lf 126456320278586) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953460897) (lf 6913024035) (lf 3244303)) (node (node (lf 106113677910173) (lf 138552693194836) (lf 106113677910173) (lf 106113677910173)) (lf 1794253) (lf 132506789388489) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 10699552938607316860963) (lf 131956831289446) (lf 10699552938607316860963) (lf 10699552938607316860963)) (lf 15906480269) (lf 16040943787)) (node (node (lf 918820095555379332) (lf 3473779) (lf 918820095555379332) (lf 918820095555379332)) (lf 11068532859376786292772) (lf 12617996332616565440534) (lf 62129856913457)) (node (node (lf 117108525670547) (lf 16644243480) (lf 117108525670547) (lf 117108525670547)) (lf 20804059158) (lf 69825498701915) (lf 1711436586065690716)) (node (node (lf 10478164982626875817996) (lf 13423370312) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 97926681079912863791333380) (lf 13134568226422340206628) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3473751) (lf 2483200005) (lf 2483200005)) (lf 11611185315) (lf 62128917192721) (lf 68726792429645)) (node (node (lf 5435957257) (lf 3383707) (lf 5435957257) (lf 5435957257)) (lf 401455) (lf 136903762043081) (lf 1085498367919390896)) (node (node (lf 5838725143) (lf 131951865233436) (lf 5838725143) (lf 5838725143)) (lf 106115557187741) (lf 140202833862815) (lf 140204511772894)) (node (node (lf 253975) (lf 16913031292) (lf 253975) (lf 253975)) (lf 98531217785703672605851654) (lf 61029808136231) (lf 3244331))) (node (node (node (lf 1122439) (lf 3309923) (lf 1122439) (lf 1122439)) (lf 1368229) (lf 6107603027) (lf 132507057627309)) (node (node (lf 1812111379) (lf 1105999) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 9150593986187708924056) (lf 1728691)) (node (node (lf 1261025489527668744) (lf 138550008840236) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 532511) (lf 123710025179345) (lf 3514795)) (node (node (lf 35736342732825) (lf 2031695) (lf 35736342732825) (lf 35736342732825)) (lf 12101532530700077023240) (lf 62129454227529) (lf 3424567))) (node (node (node (lf 7379382255801213173892) (lf 3309933) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 10994736874783114616866) (lf 1531270608053633044) (lf 110621361574202983892762670)) (node (node (lf 46730922074131) (lf 17046683655) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607917) (lf 68725718605909) (lf 8389615675)) (node (node (lf 120407194837147) (lf 139650460008506) (lf 120407194837147) (lf 120407194837147)) (lf 581699) (lf 15772459235) (lf 3358995)) (node (node (lf 88521223381137) (lf 126458199326806) (lf 88521223381137) (lf 88521223381137)) (lf 1925339) (lf 15638241481) (lf 3178821)))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 16644964464) (lf 12013887651) (lf 12013887651)) (lf 909391) (lf 62129722712165)) (node (node (lf 1187975) (lf 3449251) (lf 1187975) (lf 1187975)) (lf 103915728511147) (lf 8191327264458147414166) (lf 13577312605488510992464)) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (lf 16644571288) (lf 69825498701855) (lf 208915598770268)) (node (node (lf 103914654638235) (lf 14362001475) (lf 103914654638235) (lf 103914654638235)) (lf 125908377215173) (lf 130307497681061) (lf 3178785))) (node (node (node (lf 10000375941) (lf 3277149) (lf 10000375941) (lf 10000375941)) (lf 15369347237) (lf 123709085556937) (lf 110016382146554406048989228)) (node (node (lf 9731940489) (lf 10201653272) (lf 9731940489) (lf 9731940489)) (lf 385063) (lf 136904298930389) (lf 1007699)) (node (node (lf 118208171548823) (lf 102266124582956) (lf 118208171548823) (lf 118208171548823)) (lf 139100906021021) (lf 8265145767599913156766) (lf 3162371)) (node (node (lf 10805829783) (lf 117661166649416) (lf 10805829783) (lf 10805829783)) (lf 8486466157489704943750) (lf 13208364209916567142438) (lf 3440941))) (node (node (node (lf 1122313) (lf 3424613) (lf 1122313) (lf 1122313)) (lf 1351817) (lf 102157552558725185994768402) (lf 139104127393965)) (node (node (lf 10109185061857406386195) (lf 14362001415) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 11215908654132681342992) (lf 6241869851) (lf 16712130775)) (node (node (lf 10268876937) (lf 13087752250) (lf 10268876937) (lf 10268876937)) (lf 1040443) (lf 123709958062240) (lf 3211529)) (node (node (lf 53330676293661) (lf 17046683727) (lf 53330676293661) (lf 53330676293661)) (lf 8560226109437932765320) (lf 15638257893) (lf 3359035))) (node (node (node (lf 42334217805837) (lf 3309935) (lf 42334217805837) (lf 42334217805837)) (lf 102815948431523) (lf 117112149942421) (lf 132507192058031)) (node (node (lf 15944596496389) (lf 102264782405656) (lf 15944596496389) (lf 15944596496389)) (lf 16174686353) (lf 68725987057749) (lf 114248139091603012690067514)) (node (node (lf 102815008776339) (lf 12885549120) (lf 102815008776339) (lf 102815008776339)) (lf 1630403) (lf 15772442787) (lf 3227925)) (node (node (lf 123705863938193) (lf 139652339056726) (lf 123705863938193) (lf 123705863938193)) (lf 6241787981) (lf 16712016073) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 3020202019) (lf 17047683198) (lf 3020202019) (lf 3020202019)) (lf 1958095) (lf 59930565189677)) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (lf 6936768500368374268044) (lf 9076798001593970114710) (lf 13577312605488242360368)) (node (node (lf 954848893111279748) (lf 109961632350236) (lf 954848893111279748) (lf 954848893111279748)) (lf 102816351084699) (lf 105784551419033653416149022) (lf 16980590780)) (node (node (lf 720662262378037388) (lf 15301640259) (lf 720662262378037388) (lf 720662262378037388)) (lf 117111747289221) (lf 1062977070778040484) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 132506252353737) (lf 139104127639781)) (node (node (lf 10805715081) (lf 12482723847) (lf 10805715081) (lf 10805715081)) (lf 11745452199) (lf 136903762026649) (lf 2023651)) (node (node (lf 1253401) (lf 11543371820) (lf 1253401) (lf 1253401)) (lf 139100905906333) (lf 53332689952801) (lf 3260675)) (node (node (lf 14966579351) (lf 16644636744) (lf 14966579351) (lf 14966579351)) (lf 44535120453641) (lf 8781695141208057757862) (lf 3375413))) (node (node (node (lf 9740205138888510980100) (lf 3359079) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1908873) (lf 14698602707) (lf 1957999)) (node (node (lf 14161191059) (lf 15301927012) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 6107586587) (lf 16712130793)) (node (node (lf 7969714099905612644488) (lf 116560715481146) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1581121) (lf 6913040483) (lf 3195149)) (node (node (lf 53330676293649) (lf 125358553464916) (lf 53330676293649) (lf 53330676293649)) (lf 745549) (lf 136904835915977) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 3441009) (lf 95117487743109) (lf 95117487743109)) (lf 129205167055019) (lf 972894631594852500) (lf 140203773485231)) (node (node (lf 46730922074117) (lf 109961363914776) (lf 46730922074117) (lf 46730922074117)) (lf 102266595197074) (lf 68725987057693) (lf 16980598971)) (node (node (lf 837756402579759250) (lf 123158187999296) (lf 837756402579759250) (lf 837756402579759250)) (lf 46734412161093) (lf 59930162520133) (lf 3408153)) (node (node (lf 123708011454609) (lf 16644833376) (lf 123708011454609) (lf 123708011454609)) (lf 5167947789) (lf 7449960547) (lf 3424585))))) (node (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (node (lf 6644080675) (lf 16644866148) (lf 6644080675) (lf 6644080675)) (lf 15906513101) (lf 15906726115)) (node (node (lf 112710479093893) (lf 3359091) (lf 112710479093893) (lf 112710479093893)) (lf 1417261) (lf 1540282755446358038) (lf 9372022478413690945710)) (node (node (lf 83418980732527781374738436) (lf 125354526933016) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 20669825044) (lf 105180088500219139439820828) (lf 16846119099)) (node (node (lf 51129505521677) (lf 138551351017536) (lf 51129505521677) (lf 51129505521677)) (lf 55531042086981) (lf 57731139018789) (lf 3162395))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (lf 55528357404677) (lf 62128917192777) (lf 68727060930637)) (node (node (lf 3288473613) (lf 3506557) (lf 3288473613) (lf 3288473613)) (lf 8707709976289488437388) (lf 123709622509769) (lf 132507057660081)) (node (node (lf 47830836387863) (lf 123155772080156) (lf 47830836387863) (lf 47830836387863)) (lf 9224218816401005428890) (lf 123710025195679) (lf 1720444884832075870)) (node (node (lf 1302559) (lf 2031683) (lf 1302559) (lf 1302559)) (lf 1630279) (lf 1892455) (lf 3227943))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (lf 15503515811) (lf 8855378520966094717072) (lf 132507057823917)) (node (node (lf 7674638256168252833928) (lf 1105987) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 8265118743802991411352) (lf 2056371)) (node (node (lf 1261025489527685140) (lf 126455380754476) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4362559535) (lf 12986944728738600452128) (lf 3416479)) (node (node (lf 53328528793625) (lf 14362001487) (lf 53328528793625) (lf 53328528793625)) (lf 57729796874249) (lf 62129454243941) (lf 3522869))) (node (node (node (lf 10268844169) (lf 3539303) (lf 10268844169) (lf 10268844169)) (lf 32438613270563) (lf 51132995510293) (lf 69826572574767)) (node (node (lf 1220629) (lf 2031751) (lf 1220629) (lf 1220629)) (lf 11879686289) (lf 53332555817045) (lf 8523849851)) (node (node (lf 10404369013426501156891) (lf 131953878499386) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115489988768) (lf 7181459491) (lf 3260687)) (node (node (lf 123705863954589) (lf 139652204838996) (lf 123705863954589) (lf 123705863954589)) (lf 1925325) (lf 16175145189) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 16644882534) (lf 11476967587) (lf 11476967587)) (lf 663631) (lf 15772442795)) (node (node (lf 918828891648401540) (lf 3506547) (lf 918828891648401540) (lf 918828891648401540)) (lf 11068532859376786292748) (lf 119311441748167) (lf 62129856716849)) (node (node (lf 86321931657349) (lf 138548666662936) (lf 86321931657349) (lf 86321931657349)) (lf 1581209) (lf 53332690034719) (lf 208915598884972)) (node (node (lf 10478164980977407000588) (lf 1597519) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 97926681115943859833552900) (lf 13134550210374361710628) (lf 3326235))) (node (node (node (lf 4630814725) (lf 3490135) (lf 4630814725) (lf 4630814725)) (lf 15369281699) (lf 101553310987325458780586000) (lf 68726792429613)) (node (node (lf 3288604689) (lf 3441023) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 119311441666201) (lf 1085498367650955440)) (node (node (lf 84023517438318590189256710) (lf 16644276252) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 139101174472891) (lf 140202699612375) (lf 140204511707358)) (node (node (lf 6375596055) (lf 17046683715) (lf 6375596055) (lf 6375596055)) (lf 127008023060679) (lf 13208364209916567371846) (lf 3309867))) (node (node (node (lf 1237127) (lf 3342691) (lf 1237127) (lf 1237127)) (lf 1450151) (lf 5704933395) (lf 139104127590605)) (node (node (lf 5570207763) (lf 1695879) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 1794139) (lf 1126035161941164210)) (node (node (lf 88520954929301) (lf 139649520484396) (lf 88520954929301) (lf 88520954929301)) (lf 1040449) (lf 123710025113761) (lf 3522821)) (node (node (lf 53328528777241) (lf 2031823) (lf 53328528777241) (lf 53328528777241)) (lf 128107668906183) (lf 132506789404901) (lf 3473719))) (node (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (lf 10994736881380318601250) (lf 12544200348022960848916) (lf 132507192090855)) (node (node (lf 1946329107) (lf 17046757502) (lf 1946329107) (lf 1946329107)) (lf 132503030833297) (lf 51133398294557) (lf 8523833451)) (node (node (lf 102814874558611) (lf 12885450816) (lf 102814874558611) (lf 102814874558611)) (lf 680003) (lf 15369789603) (lf 3391763)) (node (node (lf 106113677893785) (lf 131955757547606) (lf 106113677893785) (lf 106113677893785)) (lf 1053962173398220994) (lf 136905372803273) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 138554572243056) (lf 15235113123) (lf 15235113123)) (lf 1712335) (lf 68727060930667)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (lf 130303739125901) (lf 9076798002144061571222) (lf 13577312605488510992432)) (node (node (lf 702645114753925252) (lf 105563585773596) (lf 702645114753925252) (lf 702645114753925252)) (lf 1531963) (lf 69825364451415) (lf 139105067180221)) (node (node (lf 103914386186389) (lf 14362894422) (lf 103914386186389) (lf 103914386186389)) (lf 117111478853765) (lf 130307766132933) (lf 3244321))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 15369281669) (lf 132505178579145) (lf 132507057873125)) (node (node (lf 10805715085) (lf 10469212167) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 123709622493337) (lf 811091)) (node (node (lf 711652314142883974) (lf 105564659515436) (lf 711652314142883974) (lf 711652314142883974)) (lf 106115557073053) (lf 9371954918371161129118) (lf 3195139)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (lf 1646665) (lf 13208364209366475784230) (lf 3457325))) (node (node (node (lf 40133852209157) (lf 3457381) (lf 40133852209157) (lf 40133852209157)) (lf 1908901) (lf 14430150867) (lf 9298240007368016167116)) (node (node (lf 10134659219) (lf 14362402902) (lf 10134659219) (lf 10134659219)) (lf 11216124826914795126800) (lf 6376087635) (lf 17114783975)) (node (node (lf 14563877013) (lf 109963645616186) (lf 14563877013) (lf 14563877013)) (lf 1040431) (lf 123709957996704) (lf 3227913)) (node (node (lf 35736342700049) (lf 17047347326) (lf 35736342700049) (lf 35736342700049)) (lf 8560262138234951729288) (lf 136905372803303) (lf 3506491))) (node (node (node (lf 9887797112474236461060) (lf 3342703) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129204227498147) (lf 119311307415701) (lf 140203907735727)) (node (node (lf 1946361877) (lf 105563317338136) (lf 1946361877) (lf 1946361877)) (lf 132504104607889) (lf 53332555767837) (lf 17114833147)) (node (node (lf 120407194820755) (lf 13893107776) (lf 120407194820755) (lf 120407194820755)) (lf 1728707) (lf 8634112179769926238370) (lf 3227927)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 7315529805) (lf 9150666052579048063176) (lf 3342663)))) (node (node (node (node (lf 873787397950718084) (lf 3424597) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528357404707) (lf 139654889193596) (lf 55528357404707) (lf 55528357404707)) (lf 1712209) (lf 68726792478765)) (node (node (lf 927837191354318982) (lf 3391869) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486564) (lf 123709622509781) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 10469629980) (lf 1237015) (lf 1237015)) (lf 846779546229620890) (lf 105785658228184424664121374) (lf 139105000063164)) (node (node (lf 846764701413228692) (lf 15302418532) (lf 846764701413228692) (lf 846764701413228692)) (lf 125907840311429) (lf 8707908163813707907236) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3375457) (lf 13221798021) (lf 13221798021)) (lf 6912532515) (lf 123709085524113) (lf 130307900350637)) (node (node (lf 14026940553) (lf 12483354682) (lf 14026940553) (lf 14026940553)) (lf 16040452267) (lf 136904298930377) (lf 2023635)) (node (node (lf 18143619768341) (lf 116559775957036) (lf 18143619768341) (lf 18143619768341)) (lf 864795044787617948) (lf 53332555735073) (lf 3285391)) (node (node (lf 999887088878043286) (lf 138551887888456) (lf 999887088878043286) (lf 999887088878043286)) (lf 57729259986953) (lf 9076843046387410583718) (lf 3391797))) (node (node (node (lf 84122371432581) (lf 3408231) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881714614408) (lf 14430134419) (lf 62129856929895)) (node (node (lf 10403111059) (lf 15436144742) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 8255135771) (lf 16712130777)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 4362477601) (lf 7181475939) (lf 3244301)) (node (node (lf 87046200935750735069642768) (lf 126458065109076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 876621) (lf 16712016103) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 3457393) (lf 95118293082253) (lf 95118293082253)) (lf 129205167022243) (lf 117112082825364) (lf 140203773452463)) (node (node (lf 5704458261) (lf 10201194520) (lf 5704458261) (lf 5704458261)) (lf 20669825044) (lf 68725718556749) (lf 17114816747)) (node (node (lf 981871590655615122) (lf 125357211287616) (lf 981871590655615122) (lf 981871590655615122)) (lf 55530505183301) (lf 59930162520101) (lf 3424537)) (node (node (lf 8265006124671624741008) (lf 138553498501216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7315628109) (lf 8255299691) (lf 3457353))))) (node (node (node (node (node (lf 548899) (lf 3260747) (lf 548899) (lf 548899)) (node (lf 2886000675) (lf 138553766936676) (lf 2886000675) (lf 2886000675)) (lf 15906480325) (lf 16846266603)) (node (node (lf 112711552835717) (lf 3391859) (lf 112711552835717) (lf 112711552835717)) (lf 59926672416805) (lf 1540278906820018198) (lf 1974385)) (node (node (lf 86321931657363) (lf 126454038577176) (lf 86321931657363) (lf 86321931657363)) (lf 20669825044) (lf 1826911) (lf 2072701)) (node (node (lf 10477894764999764770828) (lf 139650862661696) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 55531042021381) (lf 59930162274341) (lf 3195163))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (lf 6778298373) (lf 53331750363153) (lf 68727060930605)) (node (node (lf 2214731785) (lf 3539325) (lf 2214731785) (lf 2214731785)) (lf 1433647) (lf 136904298930391) (lf 1085498367919587536)) (node (node (lf 5838675991) (lf 125354795368476) (lf 5838675991) (lf 5838675991)) (lf 1126002723126591642) (lf 140202833862871) (lf 1148555360443678942)) (node (node (lf 270367) (lf 2031811) (lf 270367) (lf 270367)) (lf 56630687899719) (lf 61029942616103) (lf 3309863))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (lf 15503581351) (lf 1728595) (lf 139104396091597)) (node (node (lf 1204243) (lf 1597575) (lf 1204243) (lf 1204243)) (lf 62125695688749) (lf 9150562459341049888920) (lf 1859795)) (node (node (lf 1261021641035644936) (lf 131952938975276) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 4362559519) (lf 1585320401457250336) (lf 3449251)) (node (node (lf 53330676293663) (lf 15033172047) (lf 53330676293663) (lf 53330676293663)) (lf 12101532530700077023300) (lf 57731273498697) (lf 3359031))) (node (node (node (lf 13490069641) (lf 3359083) (lf 13490069641) (lf 13490069641)) (lf 58826892337187) (lf 1531274456545771588) (lf 110620845065368920025317422)) (node (node (lf 15944596496403) (lf 16912449543) (lf 15944596496403) (lf 15944596496403)) (lf 16174686381) (lf 68725987057755) (lf 8389615723)) (node (node (lf 10404369013426501148690) (lf 16644522042) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1597507) (lf 106993846205060452603936802) (lf 3293455)) (node (node (lf 123705863954585) (lf 123159664394326) (lf 123705863954585) (lf 123705863954585)) (lf 1794243) (lf 136904835899593) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 138553901154406) (lf 12013838499) (lf 12013838499)) (lf 647239) (lf 9224444023324234498218)) (node (node (lf 385041) (lf 3539315) (lf 385041) (lf 385041)) (lf 11068532857727317475340) (lf 122610110881991) (lf 62129722499121)) (node (node (lf 117108525703317) (lf 139648178307096) (lf 117108525703317) (lf 117108525703317)) (lf 2040001) (lf 69825498701911) (lf 208915598884956)) (node (node (lf 10478164982626875768844) (lf 14227767363) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 117111747322053) (lf 13134568224772871192612) (lf 3490077))) (node (node (node (lf 78582687194285503361908741) (lf 3539287) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125905692565667) (lf 101553901283135817486237712) (lf 59930162339885)) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (lf 385067) (lf 136903762043033) (lf 1085497268139327664)) (node (node (lf 87421443301523) (lf 138548935098396) (lf 87421443301523) (lf 87421443301523)) (lf 103916399599773) (lf 140202699612319) (lf 140204243271902)) (node (node (lf 778271) (lf 17047249022) (lf 778271) (lf 778271)) (lf 7896134315035445444742) (lf 13208364209916567371814) (lf 3326251))) (node (node (node (lf 1368199) (lf 3375461) (lf 1368199) (lf 1368199)) (lf 1368201) (lf 6107619411) (lf 139104127590573)) (node (node (lf 1812127763) (lf 14227767303) (lf 1812127763) (lf 1812127763)) (lf 62125695672337) (lf 6376104027) (lf 17114800375)) (node (node (lf 10805780631) (lf 105565599039546) (lf 10805780631) (lf 10805780631)) (lf 483375) (lf 123709958062288) (lf 3547567)) (node (node (lf 35736342732817) (lf 16912449615) (lf 35736342732817) (lf 35736342732817)) (lf 119311039013061) (lf 136904835916005) (lf 3506487))) (node (node (node (lf 24740957921293) (lf 3244399) (lf 24740957921293) (lf 24740957921293)) (lf 96218878664867) (lf 1531274456545656852) (lf 140203907735787)) (node (node (lf 46731190509587) (lf 85772107743256) (lf 46731190509587) (lf 46731190509587)) (lf 12953460881) (lf 68725718605853) (lf 8523833435)) (node (node (lf 120407060603027) (lf 13087801408) (lf 120407060603027) (lf 120407060603027)) (lf 811075) (lf 15772475619) (lf 3522835)) (node (node (lf 123705863938201) (lf 16644751446) (lf 123705863938201) (lf 123705863938201)) (lf 1679437) (lf 16712081641) (lf 3227973)))) (node (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 139654083887216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1695943) (lf 62129722712109)) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (lf 103915728511141) (lf 9076770979996205891734) (lf 111225344864161882050265136)) (node (node (lf 954848893111279762) (lf 10469531676) (lf 954848893111279762) (lf 954848893111279762)) (lf 1414197357163397146) (lf 52232909938719) (lf 16980590828)) (node (node (lf 103914654638229) (lf 15033172035) (lf 103914654638229) (lf 103914654638229)) (lf 125907571875973) (lf 130307497435301) (lf 3277089))) (node (node (node (lf 13221601413) (lf 3277151) (lf 13221601413) (lf 13221601413)) (lf 125905692565637) (lf 132506252353741) (lf 139104396091627)) (node (node (lf 11879456909) (lf 10470088732) (lf 11879456909) (lf 11879456909)) (lf 909359) (lf 136903762026697) (lf 203417839222866)) (node (node (lf 963857191877664902) (lf 11543273516) (lf 963857191877664902) (lf 963857191877664902)) (lf 139101174472877) (lf 1843297) (lf 3227907)) (node (node (lf 10671579287) (lf 125357748158536) (lf 10671579287) (lf 10671579287)) (lf 44535120453701) (lf 9076870068535266394310) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3506533) (lf 40133852274697) (lf 40133852274697)) (lf 1450121) (lf 14698586323) (lf 8855504637150434525356)) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (lf 11879702701) (lf 8255168603) (lf 17114783959)) (node (node (lf 14563942553) (lf 12482895930) (lf 14563942553) (lf 14563942553)) (lf 1040415) (lf 123709555343520) (lf 3326217)) (node (node (lf 53328528744465) (lf 117661971955796) (lf 53328528744465) (lf 53328528744465)) (lf 8560262142083443769480) (lf 132506789404873) (lf 3277119))) (node (node (node (lf 9887797121270329483268) (lf 3375473) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129205167038635) (lf 118761551708356) (lf 140203773485287)) (node (node (lf 46731190542357) (lf 10201096216) (lf 46731190542357) (lf 46731190542357)) (lf 12550824099) (lf 68725987057741) (lf 16980599019)) (node (node (lf 120409073901723) (lf 116561118134336) (lf 120409073901723) (lf 120409073901723)) (lf 1859779) (lf 1876069) (lf 3277079)) (node (node (lf 123705863905425) (lf 126458870415456) (lf 123705863905425) (lf 123705863905425)) (lf 6241755205) (lf 1925227) (lf 3375433)))) (node (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (lf 6778298403) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (lf 8707655931444491223180) (lf 119311441764553) (lf 132507192107217)) (node (node (lf 1677910035) (lf 13892812828) (lf 1677910035) (lf 1677910035)) (lf 1126003273486450858) (lf 105785658223678075989245982) (lf 16980476092)) (node (node (lf 846764701413228684) (lf 15436636262) (lf 846764701413228684) (lf 846764701413228684)) (lf 125908377182341) (lf 1044961022799544484) (lf 3227941))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6912598055) (lf 132505178546321) (lf 139104127639725)) (node (node (lf 11879587985) (lf 12885426183) (lf 11879587985) (lf 11879587985)) (lf 16040452263) (lf 123709622395033) (lf 2023603)) (node (node (lf 13745439023113) (lf 117659287601196) (lf 13745439023113) (lf 13745439023113)) (lf 1135011022429847708) (lf 1585320401457348688) (lf 3293443)) (node (node (lf 1318945) (lf 139651399532616) (lf 1318945) (lf 1318945)) (lf 57729796874309) (lf 9076870068535266164902) (lf 3424565))) (node (node (node (lf 9731907717) (lf 3424615) (lf 9731907717) (lf 9731907717)) (lf 1400875) (lf 14698569875) (lf 69826572574827)) (node (node (lf 12013723795) (lf 16107044871) (lf 12013723795) (lf 12013723795)) (lf 16174686383) (lf 104576584825608357357961242) (lf 16712016089)) (node (node (lf 32437539397651) (lf 123157785346106) (lf 32437539397651) (lf 32437539397651)) (lf 175926222913568) (lf 6778806307) (lf 3162383)) (node (node (lf 87046201075363972919820304) (lf 131955623329876) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12175328519692063703106) (lf 15638257865) (lf 3408193))) (node (node (node (lf 112710479126669) (lf 3482023) (lf 112710479126669) (lf 112710479126669)) (lf 837765199746654370) (lf 118761551593620) (lf 9372026984762366017742)) (node (node (lf 1946329093) (lf 116558433779736) (lf 1946329093) (lf 1946329093)) (lf 2523172) (lf 51132995575837) (lf 17114816731)) (node (node (lf 981886983952621714) (lf 126456722931776) (lf 981886983952621714) (lf 981886983952621714)) (lf 55531042054213) (lf 55531981545509) (lf 3473689)) (node (node (lf 1335331) (lf 139653010145376) (lf 1335331) (lf 1335331)) (lf 6241755149) (lf 7449960491) (lf 3490121))))))
set_option maxRecDepth 524288 in
private def p2485736 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ee25efc4691042211c452870e97bb141c24d4bdb90a616225eac5ef0bd22f5450b4bd98e1a2f5e54c869c97ab187c5044a298bd2167a174c3a70b610b6617482d901390b4e1698a2901212f4e42a858895f307342a4485595f221523bec77d112621045de4bd18c3e1c325e7c8930ef91e0e2ee86e08e9f1d3c3c147618ec202425ccc96b061e2e625e6c3a71797156c2d64bc98622286a5e3c0e5060105fe0dc817e978b176c3704bc38d6a162a5e0c4050e3d2efe2e6859a977b10942a44805900a0f7a54fca9f173d206e53a881a977711242334bb98ab616225dbc469090a14e40a24bb586fe172c2c84bb381fa2ec60ec8144975f04045d0474b868625aa3a4c3010f861d2c41087c10e9221541bf8ad0975b049c0a24bab8be626fa568cad10b192e9e37a86fb12d62e9c5cc4ba98be61b825d3c6f5174b0c3c50d4ba386fe2b6a5d0c4f5173f0dfc2374b9d8622243a5cdc2cd06bd2e661a18986972f08cc2cd4b95897a2e4e2f386e097230cdc38f4b8f81fa11aa5c6c2f10d5d20ce329871e900f20cc39ec3df0e7a201a5c5c08905490a0e15d821105052e264238780970f0e5c2cf4a4994921df25b4c5690ba62da25c2c5690db20eb42e885bc9707170c2c485910ab6088c2ee894497030114023830a96ff162c5bec6b10e192dee259847e96f303f41834825915620923ebc76510e21f5a3b8c009020a1ccc44a877096ef0e6423b4b7588ae11f25b9c569072617442cf4b71846a0e7c2cf4b6f8cde18dc3534b6d94b22d4a5b5c45708ed2da6116859a96cf0b7c04e4b658c6a15ac2cc4b63822211ea5b0c571048a16f25afc6c10e512c2e37a8b0a96bb17c435742f585ea0b8404e40bf817e0ae404e4b5b847e08f45234b5985a22d5e215869c96ab0ecc2ef83ae96a71b943864b51860a2d3e52c870c969b224c4504b4b8c061a0c15e831e963f1c7c38d86370c8e2c7a5a4c1b909c214d25a3c3c901560f1a5a2c0fd06012d0e3588b419482163259fc67505be1ab2581c8a1103b224c40e47478f7e1f0c3a3874b114220845814b3d8726166259dc6610d252ce61d6849a966f200c1ef478f8e961e3a59ac97d0c822602599c5270dae1caa598c353130d2cbe1398324965b043c22a847896571bec3808a1c836306c41904b2985ae0272593c3330e35065618f8195064d2c9625c810f02b517e614482910bf209b2591c5ed0dc12c863638478963f1be41f644d986721c6a269c4d909a61512556c4f30a91216e556885a963b2b1458dc8f5061e242a58cca6f08d52c5e36786e0962b29bc1824b138ad21662588c64f0b352c3e2b4859e961b101c38b4b0b8ce21ca2584c6f50e2d1ef618387458e8a1ef254ec3ad0db2125a3a2c74515392c1e372862d0e192c16375870e960711b4580c6b30e1d2bfe36886d307652bf635d859a95f71ae41904af990fe228a57bc3930b3d2bd6121825c95d32ba442a4af3803a0dc41b983d495e30c0c522858c95df215443f881e95db211c4524aeb845a167a574c3050e921f023c8c74f0f211ed643f87b495cf0b7404e4ae590f2214644f885095c71d1441f854895c3115c23c4adf8e8e210256ec4fb031d2afe363856d157e11ea56dc44908d52b66280871295af149c36b849495ab14043884ad3846609723c3c8970f0d2b3e56787be95a31ad42354acf91261eca54fc549153e206a566cacd05c60b9c4c04acd926a0bc44a34acb846617ac12e4ac9945e1f7a3d4c8970f5126464c8801c958f10ec1eb4ac586222b0e1868982958323444e1809c957f042400e4abd88b2038a429c89310a5254e4a988bd00392aee3a3881d08dd2ae617886a8956f130c25689ee956b0bc43564ab38da2173c3704ab18ada167a557c1b902f92ab645588768f8f1f1c4558778955702441ef8761112e200a238c6c708e2167a554c5e10dc12a9e259847894a7294c1af4aa58fca211642388449547150c550c89d153f227c41f4a9d8fbe0d7a54dc455092d2a66528887890bf224c42f47d18e9e1f4254bc5e90b352a5627a81d30a8522a645588a89527224c4564a918ad2174c2dc4a8f836e037409a4a8d8cc21a52545c74505fb1ef417e4a89862223ea543c45509292a1645687cb91261f2a541c8ad1503224c4144a7f88ae1b3253ec64505da0a9405c86ae94f71d3c3e24a7988aa124253bc1470f7a29d644f877a94e7184438648858d6e1c3c44288ab113529c653888a10e8e1efc40e82ff0b0a119a538c7130b06160417f846714df295c3e14a6d8212116423c4a6b8a021c3a534c8850d6d299e224850108d11d46048805b0ebe22543a8476980fa0a923a1c0910e861da2532c4fb0a85298e11182fe94c308441244a5f8bc219142cd44af895e26ca52ec71114b70c0452cca371141295e3a5882094ab17bc3574a538fbe294644f889c949f117c3664a4d9156216a525c8ab0f8d292644987e0948f00240488735112e1d8239cc0090e6f1ce439b4a458f82290e43f8854948321543a487c105fd1f9e3a787e6947f227c40d4a3d80120f7c39b8891100928ee3f08a3985fe28de3a387be946b110417986ac946700243a1874094631bac3864a2f913e1ef2516c2e70d5128ae04882d514531d7c44a87b8944f07cc0f2809c87d30fa400e4a25824e121a511c23f0cc616ba510c42309f2152250fc39308ed) (ReplayFast.packedGroup 6 0xbe417b83e6919b101c23e48cb8e0a22ac19048c980be0312463c6bf15f504be17c8459025e05cc07148c582d20c72461c7130e1a13bc28186e7100922de365847c8b7716ec35d85be915705e41f3489f938609cc13b80111133006443448978d960bdc44ac37108f9224e60887390f3620143158228912325d413b801112ea09cc13b888f803221c2446c6eb16a10076470801c91132364444488791d2221a43fc8b310fd21f6472887c90e32304438486991a22642433c8d510d1218646e8866909722dc430484791b6212a41cc8ed108d20c646488388cd71be457f4417882e19aa1f6c8cd07d91f6e4658830808301043ed437380a20dca1b3c8c506cd0e8620b83a09117013c53043b3882e0eca1d7c417075d0ec620b83b08757103c1d543a9881e0ea21d5c36b07550ea61b583a887db231c1f6401b80360fb2008c01107d9006600c83ec803b268c00e488993320072443c9ab003921fe47c801c90fb269c00e487192de0072434c9950039219e4cf801c90c3246400e484b933a0072423c9af003920e64c5801c9063263400e47db918600721f3c3e700390dce1b9801c86cf0d9c00e437586ea00721f0c3e100390dc61b8801c86ef0ddc00e47d98fb61f623d7c7db0f5d1e363ed878c8eaf1f6c3ab43df90720f7a048c8390121002641c80088e7721c439d44539122114a3d2c8910f491e7e448879e8eeb22443ba477391221dca3f9c8910fe51fb644b8b368e6b225c39a47e9912e1fb23adc8970eb51d3644a874c8f4322543d04785912a1e12069c7e901a500be3f4802e8f6f1fa43db479991261e623fdc8930ff51dbe44f876e8ebf227c3af482d908e20b23ffc8470ffd205e43f887c902b21fc43047fd90fe1ff23b6c8ab0ed9137e45584de841722ac105476391561d8a379c8990de51ade44586b69027223435b4809911e1ada3ccc8890d6d1dbe44386b68c0321a4300476d90ce18022b3c84b0acd137e41884de88a7204c229476b902e114a3b3c81508a50f7e40483de84171e6410540d38ede034a3b1c76b01a51d7e3b680d281231d9c048474d8ebe024239fc763012100be3a6802e80131cfc004473b8e7600225f0c37b17cd2d560228be08ccf104c3334b1f86e22c7a5a5c41b16952afe1bb8abe8ea3010c3a8459d8ba6167257fc45709c519ae1b98b548483011c120445386da114a2b3c36f0acd19a62098668885f1034217438b86d20e2a28fc4130cd51476208851e8a37104428d4445882214721c6c36907190e261b4838880b7010c02d4059808601621d5c04907550ea602483a8885b10342164431881a10c2096c045025902fe20d80be87430dcc57f406b86e20e82025c04b00d5105620a8444888710542214139809a04e209ac04d026904de026813694c30aec530468188361a02124c04f049114d620c853487470dc41d1467f883619fa341c41b0d0515d61bb85748a67106429943b386e60eca1d7c373075d1a1620d868487630dcc1d84c1f857a307a5a4c41916912a3e0268a8e98df2f8c3874c6d8a4e154a635c6d9075a16da634c44918cf049c2424be9875a2fa23b2c765012112662808498961f174c5874c658ad2166a631c24705813186093895c8e6b1cd4004427584ea0a7262fc5070e611f4e45587d296530b945944733801208a439988950f3530f62798a69987a2f92176c8ab14d10b6e17682db0139058e0b18316909b08ec18547418012159c3a087db1099200e139831e8f131c0c18f473782c6002439b87888ccf0f7c3338803112e21b262ec5070921316e52c8306969b1c0c13b831e8f7f2d343df4c598cde1ca262bc6450b45315638186030c121ca435f831e98a7179435747938f2602421dbc53f076e120a3c9c75f112a1e4a628c6d91521313e3228c4d8466168a613c6770e5112660808c268927124c35e84988f3b225c3ce4b5f8db20eb424c47d786b21f5c048476590e21d92191c67116be302a18ec3230d8a0c725a6cb4d1609312e4af896b0a1e2572624c5d70ce21ab2623c1bf06c931160808c029887019c0624c418cde18e43554c3f8dca1c3a3e2c7e90f8a0c0261ec6b30e1530ee0988494987308cc587459d846615a42ce4c23889211a2573c6e518451cbe1778ae68e5b1cbc35c872c986f179461ac63515db15ac2cd482190422bb43894c338e1e1acc2334c318892121a617c62d0c4e280a616c4250d3930ae2b485b69853178c2cc4c2798460c02612c5691815308e3df8b4d0e1d308608e850709292a4e28387bf15261c9260fc60b0501307611a859a983708ac139829a983309cc10b4c1782da067260ac44f0a12120a609c8a10e15304644a873300111fbe44887ee981f0c4447a4c0d824e051a3aac8910ea9302e36a86710b6d302636a85710d992b7e2e483a7078e120c41287f690532b7c4144ae38c8e1c5a44ecae31139301e526889a980b04042248c0386023006537846897ff0dfc5044bfd89f61c3a405c80b07bd2fee07e8a7582960bf653a82fc97f30524524835e97ef03f45fac78102952fce093814382861e063c088470f860c025f8c6bd08ed2fbe07a830097db115424f847897d7109c1e54aef88920dfc2358aef0b112fa603483d497cf17241c08be70b6216b411e865d14792f9e2b0856314792f96279846897c71acc2344be18246047c5234bb986fe)) (q (ReplayFast.packedGroup 6 0x25844a786dd1a552a362e38a8c9a5735a46b28715069a25ac67bc5230e552e0e36d86e116f71b3c4b58aef869a253a546c3a70892156c1bf8aef0b12213c42b88250ffe121c24183c70792141c20e813f0a9e130447946db8bd2253c4b086db12b62a3418885f30bba23cc4aa8963197235fc4ae4a8d8db6256c4b086df0b8635e4308894f12b22d4438d89330df21bdc5a68647080a25942ab82cd037e0d7c3ef87e310a2205c5c18a8d06fe34aa590c223060d1b6e4b086db0dbe170c6bc861112b2360418885f30bba23cc4aa89630ab62dec1bc840707461624006800f0076216417d8b2114f629fc17f8b4d044618fc4994b7b96f611dc072844708aa0c044ae87bb024e0e9c67b4d8192b21b0c37c86f708ee101c5a64d7f917a16942f983b11a9235f61a6896a9af70bb43dd4cb986fe112465c891301ee072c56d88230e9e2eb265cc33b1266088c65c4d79929e1c5c6bbc34d174d32e665c8b789aeb1be438d4d73890a328c0a24d71897a1b826b7c6cf0dea1b326b6c1cd02892c7e3208719163e1b042cc4d6b905a218a6b4c71b0df2359438f47838da21e0a6a8cd5106bd34a669487269acf0c444794d6592b218ec3268b4c9ac715a42de4d618d9611e26afcba719dd357625c847a9ab71e644504d5981fa2f946abca6f060135560ec8bf69aa71a746a8c8170fc52b265648b44935f03e43de835f004626ba108c2bb042100b607c8d4702961dec5178a3f060600b45c74d4f844e0c0a6a3c023004a351a401c2f71005353617c816d06410846108828096cf0bcc5b34d4b8dc217542f683b09a5b1b4c2508a790a0e05146968546948f01545234d498da6129c29384910d862cca6a3cb19060506a60c4818f035201dc3ad87609a8b2e2442281451842150a6a1c1b302690f6621d83d89a8320543e64d3f88ee34f623c8d3b80760e8a69cc4370aad34de22784511479145e243848908a21ce428b4d3584fa085a28bc8050a2e1cfa699c3930b3e34c6363847a94a7294c3894d2f8cf61ca2696cbcf108134ae4aa85db12c534a632d85ac9a4f0bac19a83649a4b143c3924a998e1a2a643494d238e1a348652c82fe9a3f1b4c25386e0903711ac40d81469a3b162435a84669a3710ec25e85569a33112c2758d110e1d31b62538c6c972b1b3c5ca4abb89e62aec3854d178856075c5564d158bf60bb2689c351069e1cfa55dcabb11413446450881d08cd341e4e38d069a1f11342354d0d8aba1622685c66f0dfa1c9a684c8050abe1ce2435c7a90ec118ce31983df10d5341e46b8997155534160ea835e900f071409181488a0b201c2824d03881a104429f4d0186da0da42334cff881a104c3494cfd996e336c5554cfb80ae052a59cc6d9167133e632e85ac99ef20942434cf58ada0dda679c2b3061533466628cd10c421fb2678c6210c26161c4058a33089a03ac23549c393a2006c0088019110d22664e1889899df190438b4ced8dee1be463f4ceb98fe191c4c0488f911e24d2674c35706aa1d820e8c1d10a91339e02280430291339620684130d350fc61f983f108dd338e1ba83770d99338620684110a8d337e21184f10a7d335e23483f708d5137e225816109da335c26f4cdd88960bb266dc36d06d211aa66cc1c3035a051266bc44b099e11a266ac79303bd334e1b6836f05d933466628591070a1fb25d8c1270a1e2ec2667c6110e2d333631088049997141c664c6610e49331e20e8546998b184c2ae858a9987112c272846898530e446144cc1939a1c7c38d86370c8e1be457d4cbf872217442cc4cbd80a6052a65dc6f70c761c7244cc01111312a3638f871b0c222a345d34c7f92ea31fa425c011109532e63e18a57171d32de0228043028d32d619d8b5099671d141804cb18fe60ea418185ad195f20543e04cad90a21fe2655c8590b1932a608e8146994f180c3404ca583b2072c4924bb188922ec42428ca3904a1de2650cae50d29327e07b84f508d132762b485cf0b35326e2db85bd057e1a0a64cc33903452a0e3928a830905325e15c8680992b0dfc2c64c9389ca13c44054c918e7e1fcc1d54c8f888602e414f4bb7824e11243dd87c3104a2e2452b8bb6991b156c2d84c8b89562e4a5a6c0111699322619b8c738c921c7a57dc01115f52386470830297cf27346398be6990f142c2898aaa84cb09942b1820a990b113408f8762990711342344c81895625c263fc01b00320044438488f8e361be438f86530c7e25d4639801b111d2d464ac8b5098fb12ac3704c7b8d821c9a63cc7fd0efd2d466398b5098ef108c5554c758bfe00243d6826a98e71c6c38f86f70df2194c0084c718da22f125f3c71b0e3e1bdc37c865315f52d4638d871f0dee1be43298b4d803600644a9484b8036006442548998036226228dc8370a352cde6348aff8a0e1caa57dc01b003221f21c0c38108dd29862e785691493167c2cd840700d526be524814a836f1b442ea86e082731b5433b85b681bb06dc06e813893570cbc03e829a934f1b0c23c415382a609724d1c9f5043e267e4cb89c711ae291a4cec4410aad266616486151555265622086ae932308ec185811d131b093c0ad4769865e1da24c5c743107525be1cf803d0caa0a9248cc2730f12006a47cc2f9169a0062470ca2f0f91237638284e291b7124c24a86d9076123562b586cc91a3) (ReplayFast.packedGroup 6 0xc3c4a7895f0902201c4ad84a11971201e0ec835f0fca21143f08bcf0fbe29442798dc3100e1524529870f07ea1b9437386e90e7a20dc28e4bf398c205223cdcbf312ba1b4c6ca895f094e1e6c4b08da78bd21b823cdcbf312ba36544af879b1ace2d143e08a431b4e347a6eac61f16a5369e2e185dd1b2217cc4b18bb912a936563cd8d67007a25a45f2c4f312a52c065288a3f09e62c045f24bf397e6373253bc12701fa29dc5a24bf38f36359c1ae80fd17e51e6e6e78d67117a22ec4a8895712b61e6c4af84b318961b3c37085c30bba17bc2f9830f12c60ec44b28955129e352416882c912ba1d846e3823d06ba2fcc07c80e90e69312e577896a9227025c025479b9b9e359c45d895112ae0c3c4a781d91226128425b8bf512ba255407c80e9024e05243bc877b0efe292c51787fd06160bfc1a482010e6a30446d287a30f3602c416582410452171c6ca49139ace14dc187894f151a0764489895d024e369c0a484470d861de441284850a0e1cac6254913861e253c5468dcf08aa369c08e84950a0e244c4b28dd38bde1b82489c03d12d20c3c4a788bb12a2255c16882c91226374c6db89989227229c4528a7b108a244a6e9c70d0e26185437484f71555244e187894f1ace07644a8895705fe0c040158b5503fe244a6d3cd67061e253c0ec8da70285374616889998c4a2662556c5dd0bde2ab44b24dcf86963736187894e9b970e9c2444dc9906a111209ac1bb026933de0938d9d19ee0c2a6e3c127074e371424386b5061635042d84dc5905e1f441854dc389e6150a6e0c45509421b4c6dfcd8b08f136f609383a7186136ee0a380eb01f61cd26d5c10f08fd32b62c48cad078d30563748c151b561c3a5e9c7130d6a2f4a6c8c03d12d217bc2f48d9112c936e6279870e9b6f139c6dac6e90e1d36ce27b8db18c4a1c4a6d7c70f0e1a0ff4273880497af1a745eb8bd91106139c27b86e70fce36b61af834b0692076c5554dab94a2209a6c9cd930a7d14262888509155536a640a881e9a53141c6944da781ca11e2591c4b7164536963b087351b4703a41804da18d3a10742ab4bd797ae1c4a600c6270e25254e07e8a5b01fa1c3c5a286b31801145622785150cc20e9c54146158c2a254a6ccc2c913322aac4a9c6e70e19244e01e89690a8635444aa84b709f6244c6cc847f08f20e5422c89529b3f199432f8aaa9b3b112407e8be495472a8c3874d9b884a172459d4d998216044c4a945bf8bba16fa550caa10e252ab64b185c3007a25a445e85f30bd225541d889610c3e156c556895b14f211542838d51107e21442c4837908ed2ab630f842517722ab44228856980f187c5e68c0716a5365e2e48d95874e0f2a6c9c82909052f2e2e2866117952f363308bcc9b23187c4b0485590aa1c4a6b8c5ed1ae12ac62f08ab09b1f13cc3894d6b9ad612226c6c6a70d5e079405f4d8b892e12440dd80d5026936261d984ab076135de3a6875900e9354621285469a5b0b441af4b7b8dda2dea666c449090532d63098ccc98ef115423b4b7b8dde2aaa5a6c6b50b5925662f983b092671bbc39246db872a2d8a33fc42b18ed00f6187894f1aee19fc4b285ef062223cc01e895d0da631f437089550942256c5a287c30f82295c52187170c221924320893312c21a86111837f171e1ad42c7403d8cfe25942f7830f129e1b6c4af831111e607644ac81271aca36244ad893319de1c5c4b086370c8e088c5a682ff08ae1eec3e18a4b17120c2c0a28149069a08ec072805312d611e423e86cf0e5212dc1d186a1007a09725a8c5ed18f92a6e1d284888cff1b6c4af8d5112aa1094187894f0cfe0b34499831111e6076454d895b168a1f0c422854909ea32d44894a9b861e253c33f82cd12660c4447986db12be35444aa8d8912ba07642128b7b117a12845a886e10676177448983b101ea2a6c08e8d2c9b130c3c4a786db12be07640938b510676244c6c3c0f51b0b1e040a24d5196f61b6c4af85f3062231f437088f312ba12dc6b2895a96f70c3c5bd454583a6151233fc67f1acd2ec61d385ac8cff19fc308871715de2e9a33fc6db12be0c3c4a7867f12aa10940ec8d511762257436986990cb62bbc6c24d51861e35444a74aef861e2bba6c2c96b174e1ca25d8c6db12be0c3c4a781d9151a19fc4aa834d12d62e9c39587290a0e196c09384250a8e20f44248843104a1d3c40b848902920ef434d467f861e253c36d895f0be60c4463e88f312ba076433f8a8d0dc212dc4ad844901fa049c5d88d7312d62e9c62f4d83945e0c0233fc5f3062223cc3438d8312b612dc5e286e10d721b3c38b86030cfd360e187894f0db6257c0ec8ac995920d7a6c0c1d3020232ca6bfc6230d292f1636884b7178935f65a8893290b7216c2d64d7994f60c1a6b4c5ad10c6217c41688ad09061acc6924a9f8c061ca208dc42501ee073427a8a9e822f045c006811a9acb03f45db8b4498fb1b4c63e4d2b89421b823e3c30b0f8e051a38ac82d0f851b6e187894f0db61c544ad84b319731b84546c6cf1af91c5636d8a8d12c61b4437084bd12aa13044798d1f12ba253c38a896119722e0c6be4cf794ae1f3a5c1c6f50e351c5636d8d1f151a258c36886e1117a12f41d78d790c8235a431d8d650ad21c542db85bd057e33dc3414a8d970612f44aa8d790c221b6c68f895d151a))) (q (q (ReplayFast.packedGroup 6 0x1eec3e187c1024e20945c48a43028e382c70a80570c5f186c31785169b1b1b3c7098e2f021620e46c6820d1732065635c86bf032936363678e131c5e291c504810b107226fc07285f3096e1b44508855b11da1af4718830f08ee261c1bc8343007a38cc4a6822306062ab43e085c51486285c2c7843b1a3618446c64e338d721afc139832f063d38c636786d313e6384c717810f121e049c5238a09021620e407286bf0d7627fc187898703b205141a187790ef600f45258a2f06160c0c11d8223042e09cc4a64e2f8d9e26fc25b8e249c5b0e4c23d4e2b83b20b345294e2992260972523c5e91c261b3c36989f30da228444e988eb135a1aec71380e5021e042c4878839024e07fc1168af7137e0e9c1808d850f761f0c0d38a4b104a2e241858487028e08fc2288057148d389e36e8e258d7a11e2711c7811c3d388631f87189c3f049c6b64e1d884a17241e34e1b8d66289270cc30f130d385e52c87129c2b0e0c113858c9c271b3c49886d313e60c3c4c38311121e38460938e0f81ea072c6c2468f9076111233fc68f0cfd38364f0845513dd382e2ad85c70b15232e17c8017001a232a704c5c9074e2d32703c0af015a1a625a6c825149a2d342434e05822621f24b1c0fd12c5358e2e98d629c07189c5034c4b843e312a700c6231bfa2b9459d43af80a20eba6ffc3330e3937f611186231bad2a0e2e4866115052e8607b8ba09bf715c412285b8991b171c6464df988b211f264ac5c70ab632526fbc42703b615226fac32f02da0682414c829091137ce2e3855b05d137c665c8dae946b0df41c18a3c8d0b012c04b8a3508821a1430186ae9027121c416881295d3188c1118ae91bad35ae1d381271ad616b268ec711114220744298d1c90b7216c349414189f6074c0a04c33947e29446194deb873e37aa6f7c425039a13ec0a0485590aa2ee26f6c233126937ae5b881131bd31b1c23e4de7874e0f1a6f2c62716a5378e1bc841d00a60f4a6f0c61116a5377e4bc82cd127d37764bb82cd1279376e52b88a11a112c1e4508b069bb319d4394485589e621526ebc55b0b8a162a346c55b0b8a16ba33fc67f0d1a1db21e6c5b9079a17026e7c10f097211fa6e6c0f900aa052a6e1c5230dfe1caa637c7c3146e295c4508c6e9b6b040407a88fe9b431b945fec4fb1545247e3728bfc9097247c4254d698d661c92541c3a70a1e35a435886b5150536564e6863b0c9a2bea6c8c9cd0c8e18dc57d4d678036006400883ed05f6338a684cbe30e1532e637386190e19318623586b50b11312e2c38cf1089611aa612c4e90a16150a608c8050ece1bb41764bf3884a14fa5cbc55d1a112c2e2778db4960313a4285853e95df30443f58388955b11e423b80e506f22bc24b3c2ab0a92150c05881af0e7d25963d2873e85530ab415485ae92c70dfc23549618daa2c2a4afc2b70a3d257610f82270e6a03b4180495b843e1ce216ac22305a9255e336856f18d525561738b8a92a315a43228b96917b02a4055869c871b00941c648bb8b9a309244ec03d12cd201e33886d50e511e6e05580a70a8d16a62f886ac82832274389413f884a1d4201ecaef12d637343cd8d67007a25a445e88bb12a2255c0a080a9027e257c403895b0966256458b895d0b8617742f78d910be6049c4b1896512aa371c11e83a7059201542d4870d0d66121c4178a7b069636922d4cd67117625444ab88a71b9e159653d8da4827f255c4a888bb007a25a40a0879b0152159409f8a5b0f8915963e48a510f8904fe3cd80211ace07640a080a9117625444ab89611136229c4528a7b108a0d2c1a487430ec21cfc3a687510f4a1ee409f8549084a0b5417f821b1b4904fe6b3879b027e0084072803d12d222ec4a8895709e6139c27b895b10161b9c4cc895d06161594228873504020bfa2b2c82505da28942d485650481266622a84a108f125863cd803d12d202a445d895112ae1f161a4834b0e861d343dc87c509ce13dc6cc880b05aa2146373861d0e191f163a687b90e1e1c4c37386e913322aac31882d482831e6c6b3803d12d2255c0a087df0fca28fc52888450f8a257c0ec885112b613cc580870f0a9203ec35980ab08ce0d241a583c10ea121466b381410fbe28bc3ee8a4b0f3622ec4a8895710a2128425b895d12aa049c1a5805700aa0bfc185834904023692428c7c512be2c5c01e8969117625444ab85c30bde36442f9896517ae10944aa47c582821f8c40b87df10a21e6c403895b09662c5c2e185dd0bde17a46c885f312c625944b089550ab61a741e0858882831e6c6b38a8d12be201c4ad84b3162e0d7c2e185ef1b2206fc0a089651b421f144414a8d83b20d7a403c79b1ace22f44ab895912ba049c22480fd168a351c1a4834b0f761f0c4128b8914ae30c40a28b8f03aa0ee43a8479b8f36257440388bd189625662538d49162e17744ac479b9ace049c403830f129e1e6c5fc81bf151a051c0728aad12b612cc23c847f088e1af41bc86e10aa6155c2ee85ef0be6141c20e896312ca2b7c4aa4aad94ee359a546c807061e253c3cd8d670efe205c1a6896b151a29dc4ad4a8d8d9e12cc37085c30bde36446d08964900f0c3c4a7879b1ace257c0ec835f0fc22f3c5f9803d12d20c3c4a7895f1ace0764546879b12a2255c240880712b61284556895712a200f44b48d670f36) (ReplayFast.packedGroup 6 0x9ca6b3c4191acd2c7e20c8b1e96cf10645b340118832004200cc419003123e620c88f885b3106416c401b8832006a16dc41905b50bd620c82f4813b106404e4a278832289a539c8a114e5302638082f718113a9e089839b08fd30860a28c211aa13a9623b803b08f134ee23b8479161a34ea751ca430b112b261668ac89d4300ec01b81a095cf2b9c17f4e9f893e287a74ec6f70df22bea74dc5e11a3d3a6651d835e9d2f0e4c23f4e958a860fcc2a34e93941a17bc5054ae597722b943494e9186621c72747c5c9074e049c5a64e8d86f238761d38e1c9a5b087c6d249cd83b634b20e8c42b03a125d607480f9146510664e6841912e93a2e25b8d329d130e9c24146258c4a140c3894e878c4e1c32742c6b319913a0e37d871c96070dfc30f846716061c2a740c0f5060d39ee0ed87429caf08c472b49d581920c2a20dc2cb1555106620c841b069a2752650c7ed058a0b2c3b049d58e5a2752595c11f061525d61878974952f15b454b49d18be631f2246cb27091a39ec503448d93a209cc246832b130a0d343178b2b143a1a1c2b6822d0bd2166c2cf84070cb208b42b685e9153e166a3c4c623194112364e882731296123450787890ada39fe73c8a068f13274413982f70d0e39ec503822d0bd2166c2cf84070f12196273ec4b31b3139ee2468a0f13a209cc4a58e799bfa39de42c8a7b14c532866fe85c519412a5e1168a96891b15c436882450bba16f41878311164e26144868e7705ee12343664e77869a2caa246c48d162e0d3450e448d9cea12344fe89f1075e359425b89e2964f1bec5934e75897a129c1d74e7389e6294a2edc5db18d539c60d581449c9f277c4848be513f138f63e08a37148622845bf4d0181fa13cc7274c5d949a22a45e58cc9074a317215cc2b90d052cbe68080f10e692ca607e890a9233091471e427384e600540078b2f065e246418e808902d200545948c1a9cdf0a8414d86110432162a736ca051426187c50c4e6b8df61c6a3dec0f503961ef2597c32f02e21c144688b2e9cd312dc50f4c4b81fa353c6258302990703f423440eb81d6320a733cba70e3539962f085a315fa1abc3708403079e110a731c39f116d398635684050d512c1e51b8b069cbf05c40cf4e5d89e611ba72dcb6d060d396617883649caf020c1524e55856e1c92729c09110e53426381827b063d316637e8c58947f28fc5288d089ca318b411186eb1c9f0c1452c87109c9b09c414d4e4b8e0a39260b883208f1318243c44c3b88ba30ea723c62b1c8b13dc3894e438dca32e45a9870f0c56139c5554e41945e0bfa4e1c6430c6a270a3c9c79303b938fe1a1872b0e02227271ec2f70ae208ac60c4dbf88aa36fa71dc311121938e60b881a09c6b13d46024e338e0618241934e1382e223726cfc6c70b31366631786e09a972e9c38b496f873625ba69ac0571c250e861d08d4a990b03ac64248cb8026232a2b9c5731a6936261688d988cff103433f4be186d22f824b3cce112cd25be01b896e946b0da451a48558b8e21526a3c4131b3d14262088508990f040c6a344df8de2137a577c411190d25462e689508ddf0da457745158dde145269bc36d1a6d246617b8918979b17145e649558c962552191c6d50645352e0288d4a9a331ba468c489785f2225a13ac63d04e92ee62e38bb8977f15a45df45bf8da216fa69ac2f71a6932fe2b48cbe9853190c61449578bae255a645c6d3191504e62b7813895f7273457d412f821204ba67cc0511b11105e0288416874301441d043b380a20eca1d8c051076109d6117827497ff0d7c1a281db0e7d2e76225844d14661fd440583a919f118be367862f1c31238607e88e1061518be5ce8bff0d9e18bc4f286d313e6049c22486d11422274c07e83030f761f0c525882517120c2c6348dbd028a051c66c823f014e351c3a84bff973a1b3c31789e50da627cc3688a111c6a274c71985f30bd22ffc4df4e35973a1b3c31789e504321b4c4f986d11422274c35d8e3306f2167c504837f0d9e26fc5ce862f13ca1b4c4f988ed074238d471bc05314ed38d636e83d49c6703f4093844910362e3c01188191046292c412874f061631a46de8145047e06bc05387509c631ce46894b9d8d9e2e72717c6bb149118be36e862e9c27109c0eb83cb18f331e40a4462f8d9e384c504862f003e23b41d086d313e61b445088311121e38940728113007600c44988e27104a38bc4df85f307a938be09389d311d626b41d385c71b8e08fc11e8489090e06bc22784510e6a20d43b08445084e015c70f8c790795389e3dd83009c2718bc11a862f073e1aec5144d8d8d76179c57b4a4784ee0c92317ce130d9e1af45238a091b1a38c44878e331c4e08647178479096627fc71a862f129938d636786b904560cbc6a688388c5f1b3c3688a110da627cc2e38dc7047a08fc09389d311d626b431780e901f21cd443682ff0b8e0e9c3dd87c1169a290c7058dfd0c37186c334462f8b8e0e9c2ad83030f761f0c3e088251712290c0a28e0b1c2a075c3174e2f9c4e38cc3678e13021620e410681949c4f38cc3678e13148e3634718890f0da2284450485c70da627cc35f86bb1c4e042c41c8dc703fe08ec11f821704e638ba719c6cf173138be4a682231c5d38c635e84bb021e11e2717c5c7074e156c4e988eb135a03940878305121e)) (q (ReplayFast.packedGroup 6 0x3e3659389229f1718142ba446388c60c027c4c31112093de60e18f789d973b2c411405d80ba03127c3c4fd15553e161b4836f0b113e0e27e89529e6f3b2c4534cab9e6e1c0c00c422583aa015c5fc402f80e2089402a802f195535fe1668d7e958f17c45634f8188923a227bfc4eb0e1d3df606b83269ef7026c14044db89b611340b34f7983aa1d8222fc6391d8902d60b680b51bea038c04486c308be3cda7bbc03700d53d3632286ae9e6730c465181469afb1c6c37d8d7c93370dbc1b4858f13351d7e7ac834d11ea25ec4bb875f1d832f944c24ea193a225c25fdc0fd09e62a2c41f81d71e662fea741caab162a330a5a4c74315de2044760475f9eb20d344bd897711ea2d243af8f4f1e9a13d472fc915164e308a3afcb491eb20d347a78c2312f623d44bb875f122a13d40e680fd1b0625cc3bd883f028a052c2a481ab004610ac21283550ea11d7e37d83150e0e23d44bb80fd117e25b44b9818106663534750848d12fa21c410f822704463a0c49a863f0ca6020c63f84cd02e2397c1ab8355064206fc3658e13036a07f404f876116aa1e1c39a814502ca11343af877a9903194c63f4b499eb20d344bd88f512ee03f45a4898113062de43e18d6506a6295c4bc894f16a21bec64084f5164e2452640c97113022e7c5e5ccef12f92d267ac834d12f625dc5e584f5122a260c5a48c2386a6253a5a4c3331d4225f438388f501fa25ec37d8d4d091a3a0c438861106061f045218dd7176a25fc4b885dd00c62edc4bc84ab075a2d241ea8a8f007602d25e5c34d12f63d644bb88f501fa2a2c4c1885d107e2de43e18a5708d2308c22389790da632043838353129e1bec1998d4d091a3a844388bcb12f93a861998ea0979711bc6118b9f06f225e44b885f300c612ac1ea83a5075a2f2c4bf4ea18e0e1bec6a6848d10e208d4750871c9eeb193438e4f4d9302086407e85ef1aca0c044bc87c316a2295c4b8846f06fe0de44be8b350b450fc62378549029602ac1f883c1085e016c3abc75710213b2e53d8b449d4317a431d864d18fe05c446588711d961b24750859e9d9718ec3268c7f02e21bec7654d458bd23d32640c915039a15246a2842519013dce6b289789ee31e6c0a44f6f84763db6029825c9ed711341764f69870a11ba7b3cd83107d3d96329871c9ec7242c5f28a189ec311241764f5f8e6a1d4c02d4f5d86da0da44c78b8f11ed3cae1fb8f2a9eb7062c076816699430d2c6504cf58bce168c2cd839719e93d667a88bc8994332846d64e1794c618b470b4f2f8d861c143818f2e88370d2c428841b1b593d5e0888abe9a1f03c46874b618bba2d827aac22b048a0972583cb0714c53d4e12885729a7b34f463b495d8ec2257417f4f5186223d3e1a689829e9b15ac31d859a9aaf08041204b1982060e1c58c8f489a1f355c6874f4b82060e1c7a48a6f08dd3cd60788f349e93040c6a74d0f81e2343a7a3c21b04421dc27a2c3331e513d0e1198afc9c9b0b5c7264f4184360bfa79fc2f90d992fce2878bf29d4f09cc19786cb0d86115c22c8375063e3a9c13b80109e7b26a43728cd29e771124226812c9e7320642334a4f85f2293a79bc2f902da291c00c4f35889a300a5a4cb5f153a2d2436583209e6702ac2a44b1f8bc22c7a798c101060139ee0e38e7a9e5f3afc23e4f2d806e0e8a795c3fd0b213ca60b8819c9e4f02bc3c94ea3903e1ac47514f1f8c9e3a42056c0ad1e3d3c960b68d4d0d86038a742ce8509093c8e03483930bd60f5260ecc1d00d61662756c11110f9269e4d38eac9e2b05a478a4f218726178c1e84f1f8162151a78ec395007d032622880c9090d3c6e10085b09e33285c6fe894c9e2f21dc34a489586ea2252772c1e11dc931ce19d8c729d231bec7484f1583c20662789c929074e246a5fec04500921222435c1d317f90d1619d8e6684d71f4c17683170aba0d14435826a9e2315a44be4f0f82ca1d8a786c5431d2a13943f64c91881e3242785c045009230c44694e559caa2aaa784c0850345199e72a86670e493c1e3728498873b0e7401f4f0582ba06fc0cc4f03837206d40cc405987922d1c02c4ee78022006c7734f01883a0f1a5b1c39f16c53bfe37f8ed8984f1bf46134efd92163bee1ad8ac49df31c046a64237873e08dc2d04ef78e4e123c2db4a2d8bb228b277ac9490c9618e457d4ef38c8618d457d4ef18dfe14b439347f98ff20f1a777c235045a21f2588c23316213bb6328863d15f53bae1a1889c965b128c5964ee9958a23d2773c01910fd3b960f5809c9dc717846cc4ee18dea1ca276fc10d020e21f220bc67d082d030e06186a89dbb196c283872c954b2a941af4edb8bba17cc1d84ed98a5a1caa20bc5c1082e16e2702c10b1c093b5e31f8afa9dab073448a4ed3948a163a768c6ff1d9f3afc2cf4ecd8a22354205ac19d034206cc05a81fc9d970ccc1904ca99952126a764c0110032006c4334ec78a02300a762c0190022006c4444ec386e2167a760c42f0a7d3afe1cf83991d7b0fb475dc01900360dc275cc64d16113ade1cc86510b4538f671e82fe9d6b0e5423f4ceb930218dc675404d809a014424b4eb38cea0272758c2cd15193abe33885b89d5b11fc755c5950e2d37b630886271bda327209ac13509213aa62a484cf0a393a7e1c98d9f1cd11cbe22a8e9e8833106439742738832) (ReplayFast.packedGroup 6 0x10ac2a44ec98d36151c32d8c5e9d8b052c66187510a3a35424c5c98b0a3939c630582bd0d0134161f68d049c9f370c7648dd18c8e2c22683c44b08d1341600c8f948f5b27c459989fc8eab02443d68765106e1cfc3aa814b198619fc28e82691aa2000402d4cdb83b227ea33fc765106e330c0a58cdb0a3a151c6a88751004a11ac35986b50cfd32ce27a818897bf01fc50c49698dea1c044b4407f97be0d3403f80fd089226745f289d311d60d245a2812718061eec3e184eb104a2e246348145088a07544c54bdf80fe0d344f9834d00fe286c1a6807f17ca27fc4d689d311d60d241a58b45146e1f844508bdf142e3a6c50480fd1fba07541af80a917e9310e20288c895471bac551499f89023c2c6518cb6933b06bc6594745834e39c2207c4db147901fe1a1807f06960d243a2889d0e02103c37486e708c204ec4ce8e4f17ca2d144e3899711ae28dc3f088a11b6210424cec34d0c5e1cac394866f0cea2f945a288d90f76209459b89e70a5a14c4762809d07de027c683440f80fe0d2c1a4840f17ca2d144e3899711ae28dc3f088a10c2a36c426d8d891a0a341a016c8d7138e1d0c3fa8b450f862e243dd8a4d01fa2fd40a28309023e16bc35a8563005a267a2d7c5b50b5e0ef41d4440f869a01fc3a2862f113a1c04207474597ca27ea207c13b08c2393c5f28b4513f623643dd8a37104a22843958729166e1c34337867513ce184429685311d8a027421c856080ff2274380807f0e8a1b3c4d288e3139603f45a2834906961eec3e18a3718de20945c48a570fc2228427e840f13391d1603f889d0e021d141a4834b168a1eec3e18a37104a2e2452b88a11b62103a208c6e90dce3fa2207cc4308222ccc2074c4381fa1ba43738c4319f91d1603f8745113932ce0d381ab1ae5310e07e81d505a232ca3a2c34906961d125efc7e111423faa4cec61501fa254c5ef84fd1fd11d1629b870116661cac2838f370c2a36c426d870d098e0d347bf8fdb138a3f9c6e88b4503aa1d1203fc89d0e020d3403f86e70dd23e0c317899d18853e0e4d288e313963f941a4834b03aa3e1c4a9499d9f061cac2838b3306920d2c4ce8fed098e3f9e4e28fe69fcb3f8c759c0fd1f922d122b0cb6714a901fe44e87010ac201fc621cb3301fa38fc4f683010a0e1eec535c82518d1158629b86cf0daa272c7f18a0d01fa254c2248bdf060213f43dd882505da15847f2407f913a1c04599813b08c21cac2838f3714d61c34308899d0e5219bc395852b1b863acc5b3807f132a17bc57d499d8026002c00a8867098f03f46348715060101fe395852b1d662d9c03f89950bde24b203fc4370e5219d4395852b16663acc5b38a27132a01fc4ce8c430bde131a7f6c09f1d653bb677689489ce7189c73940c580fe0312207c40f199a2712759c72b0e5214ac7594feb89b618546d88fe9955636246824c4396ce310a557c4e1155d3f9e4c988d3155501d627e8fe0804f0a34145802700e90efe04782b70d321a541df842c9fcb0d341a58c69024e1114618883506d61fb27edc9971fb626b27f1cb3313dd3f8631887129fbf2504599893e9fbb136c65c8aab09fa18ac3894fdb9666264a7bfc8eb11ae234c3808b329b6313f46d844db8dd23dfa121cb970b1906a627f8cd709b60622067c74d0eb21d943c581a900ee13b40c380cf02cd085e12182169fb3018c01f4f9f888223226fac7031f3d291e3818a46995737d40448caa881310247bb4d7b9af60c027ebcf411fab040c11083069e833d0439c4fc187223f027e9c13b1fa30d6c1894df9872623942f58deb1fa208b47028df911293f461c9847115ee11f42b68e04975312dc5d44fcf945e2fba75ec6c30dee1be47528477071e3af262dc91f01ea316a7e6c6c71cd13a7e5a986111d3d3f2e6608a1297cf2f9c4a44fc98f862e245d64fc7894237043c183b09f3f18241924eab8942347c63b8eab0d861bdc37c8f9e9f3b12cc7ce4a7581ea29d27e2c2f906e51ef616682230f793f0e0728e269f83190c2d14fbf89ce3ef6318861d10153eee38188d497bf13ac2258bde9f73088c6904fb78c8616627dac7051d7d3ece2b085ac9c5338a43414fb18466297a7cdc4a11f35339e085811311112ff66738ca317f93ebe796847e9f5b11e423b8ea502160dc27d5c4b3036d3ea6066876e9f4f3cb41d18407053d3ab60848eac9eaf0e4c2f58af71eae34ca7d2cfa514da21f275ac1111d693e961cf811108fd3e8e33085c90b593e8636187030e0a3e7e75f84769f3b2aa435c8cee9f371b4c6e08edb0dc13e66085811310fd01262038476808f012402385b09f2f18ac2c44f958022006c6714f278b12214c4508bd097473b7c5d14f25945e3cc2588c5d316212e761998331122103ce2248b9c805f03cc0174b2f82062cba5f4c5df17d1340e37a84d89693340c5a4402f870600ba786cce11e1930562738c14980f17246034ef78db23bda572c5c915c910362068f26972f0dbc5cb4e018b8a3802778c2f91e492fa62568be89923012464846db89721b6a655c32f19553a7e2f38e9e9873174c61c4b618da22d82770c6d71de139d63678ee0984f1b5461349c38c82270a1d0ce7507413cb62048f2c962315a45884f9381e20c027c8c02900ed3e3e16881cf839e0d7a632c5d318c92e8e0d1808310f929be1808a6f1745)))) (q (q (q (ReplayFast.packedGroup 6 0x252c50589fc818b00b439081d5038606fc062893d128222e449b893b09660f2463685530aae2c5c3c18ad3127224fc283841d0b8617a44a281271b8e250c1d3855b047a08fc30f8489195a20bc1c18564818b1c0418a80c511ae271c4cb802d13b21c8431781d503860d241ae87610f52093c3dd87c1146e292c41287b514861f8445083ff13f21ca43c48b230ce227d44da89f7082318b41118e0a87ff214431387130e1a10441ff828d0522080c13647898bd200b44ec87210c5e38fc6cc8507094212dc4f383af136a049c185848904760e9c6b189f6849f0bfc10d8b36818b1c8431781d5038606fc016834906ba38fc59987290a0e196c06284b31cfa0f243c185570b8617bc2f4841d185e093c3c48ad714011e262f485ef185e170c586878917b226dc3588d6a849f27b44f4878913d503164e088cf13ae1d8409387a9018a276c316822314c61eec3e08a3714961ed4450830b05162144103826c818b275c32d852b0e4218bc6e18b950bd22c5c1d789b10a9626544ef8627176a2774613867d1ac62264560824d049e03125dac5c91c123c5a4cac6750cde2b0444c82f30c86265259bc2ff04423692505c4b31cfa1e0c2f785e9142a39fc507486f90de3baa4afc4a11b3121be7e98a0b07e71c04390895f166e27f44cb89c711ae250431382cd14a60d7c3ee87df0fc6292c5178a51102e0bfc18086150e1a086c11080e501d21ba44cc8739147a279c43783f3024e1a7434c83490616169c28f4b378e4218bc09d8e7d09660f242e185dd0bd23b6c6df8b37127225144a1893f1767156c71f8729173b141c32d8d6a966f0b341af87e3102e2cdc32d8728966f0b346bf8e030d29257e390802d06b62704467898f127a278c4ec8ddd0c4e0d7c52987df0fc628bc528881706020bfc53186150e1a03a407c821b13b61ba47a08b95147a21bc4d883f30d3a1a642e4895e94173f4c3808721005a282c569c93d128e25042f78e7c941700b4390862f161a282c4ec8997138e235c4fc8b231b3226d425089e7075e049c1a4834b1c7e0c8c28389f7074e361424480e901f220bc3f38a7b06be3d04165873e94171c8450580e901f239f4390862f005a0d241a58e3f0e522ccc6e185070a562b4a586c5c30bde17a450a8a03185e2b5e1118e3c95a7196c4e088cf131e277c4eb85ef0cea19bc3388ac11132277404f81f305e6265439f8d1b0c861ce44d889db0abe171c6b54a0b8e4218bc0168e3f0e522ccc283865b159212cc1e48b170f06170c2f785e9141627b44dc8a030ab635aa564c9d7152b3f241804a6782760c4a4adc9e1023a049c4f78e0d093a2b5a232c22712b5090e27884e508ca090a513c3b91861232611880831c9a289c14d82a504ee195420288c90aaa14ac04e49cf8bd22b4a02fc05f046200fa4c5cdd9013925662ea81b70b6619c41268ee11dee3984364856f1a09239e07b8a66909710fc5ae4833977226ea406c6d716123b646c84401831e1004388405192b201446a447b984462ed23aac4f11ed11a8636b8b271612374431b8ed91acd19fe3758d7a8b6706dc2ea86710b7616e42478c7a8abb0e84217c5ef06450f2625e85f3162d06b60d68444835331e41e4407f8c86178c353402d835200b40e58eb2805b00b41a6893100fe28747338333069a00b43a541a9869a00b403f8a1d068627cc0d480fd13fe0d2c1a48b450f761f0c3e08a371712295c4228a430fc2352c3088a1b085e285c5a886490c8226fc4a686a1141110be0ec834d13a623ac7588a8d139a1d520d4c34d005a01fc50e8b450f82290c0d48d1f094e1e0c2f48a11175628245dc86111a9506a60168043869a286a016c34d008616cc5d387ad1dd616cc1a68ba7005a072c0d48ca5078b0ccc5c141a996663e32067cb0d0c9a2c4a016cb45146e1f841af87bb14962e043e1884514ae0d2c1a4834d008618bc2d98ba70e56141c07e846102763d745fa80a9005a330c54a8ce11d2a2aac2fb871b16122c9c5ce8923059a14b44958647109500b60678b45146e1f841af80fd17ea02a41a583490b66010c73a865b069a2e9c01689f712c227e45648b8306623f7a067cb45146e1f841af80fd17ea02a43e18b89028a1eec5258b8114ae1e3c1a58349062a16cc0218e75069a18bc5d3835b1666370c59389c512461d843c381a9078a27b45648ddf019e0cc44018833003e23e443343c58cde393a021c043039616cc49682d586862c9c44e40439d660d342d98ba71fc6336c4f788e70b660d0c1a4834b01fa2d143e18b89028a047c52b8cc3027611847ae8a370fc221143c78bf500860d341af89cb113a02a43b087430f0e20ec0b3851d1966151c74a8f0d125a0ccc77c82d505ee330443e8a13003e3b1216ac3330bee010c054874d101a1ee45a2834d174e392c18f8afb04be3dd433f8a05085e0b542ae837f078a2d02473c34d0b662e9c59989fa8b6701fc2d9834312d11fd66a88057131516ce5ef834d0f5a16ca2d7c7f50b5d1eb65a287bb104a18bc59b45b3968a28dc3f087c3108a295c5c487bb149a0d2c1a48343069a2f7c317807f139e239c07e87ad03b22ecc6618d5506be0c24054874d0e86203441d851d0a8e3a542d98a1515921d522d9c5b30e5119fe0ec87c3108a295c5c487bb01fa0d3433f45b38cb61a1c338842f141e0eec1e285b29e17) (ReplayFast.packedGroup 6 0x14609383a70b8e01446e3877904763db40a447bd9c7a087c1138349069621bc3ef87e3145e205c5ac8da48f3715d47c583e51882183464743bb8fc20eea30dc50709110b5675f8fb6850f2f746a841c394b62c12028c127104a12242838e3e805f18bc59184a1036e0ec46e0402183860084017828700a2072c16a8a0b127d0b563908e110d0e18bc46989c501ea0b543fa87bd136627a425b8b9285ab279c16a85e91cf90a1e49b80518e4200b409d89d1117226c44e088cf127a03d43fa804d80a22762017c02103861c84317804d005a04ec490891d122200bc16681d91172248c0938eb117f226bc3f28349069638fc42285071aa21e6c3a840218042070c390804d005a2034143893d128e2b4c4fb84a1128224fa2d7c5c7074e382c30d85ac8abb156c2e38bb0850f0a1c49b855d1296256458b84b7127625040e589e9136603d453187bb0f862fd45268b8900aa015c0a28123132627144698349061239d44b08b550e86196c4f5855f0b5d25662f7894b928227b249dc93b128303d4711493b827e27b22aec93703961c840168a0f1cfa15744fc4937839600b450589d6850f04ec14388b989422c5c76d8dc0850f00b44e881cb0e4218bc37a89df1362256407a89dd027e276c53182230ab6171c143480d8e4218bc0168921122224ac59189f70942248c093813f124e298c3dd88251c7e25843c4c5071e2612220e1c021009a1c8401688e3139627844a4892d03861e244fd8eb10fc22f3c07a87bd1c3e28144f787f50e5e26ea3faceb10fc22f3c70f87e5108a072c5de84e91aa2052c66c83490fe91e260e5802d12b6361a0e1c92d0396284c07a81c307e72a544f742878f761f0c5fa8b41149a2e241dc8145043b0c2464641c38dea2032010c04d0e4200b47e9862f0042070c0ec821d050e278c4a58eb10fc21f945e788450f7a03d45038e1f13e2128422a8c210e5e26f2143c4fb050e24ec49b88b901ea0c046c18a370fbe0eee450848c850f189c715421d925e245c45a891d077624420e1c02d005e072c1f98eea805f1c844908911124a12cc73e87830bd224a473c892680433f4c026802d043a00844f1892f142a27dc25080f513e2049c70f8ca30f1100860268fd3043a07640168021127a251c4fb84a1038624fa010c04d1fa60874010802f132a25044fb84a1050d00be2f785f30bd217744d089c9140626e40178e9280430134390802d1242244449585ef1b3212840108922843b00b4390821d0396283c2ae89df1cfa27e22aec0f506021f0c5c481cb005a04ec5d68abd0aba0f044fb4abd8e4218bc55e8b231ae2276255ec3b1157a27646e089e6957b1c8473e8d4913ad283e09d85ef1db6277c6e089ed1417049c6c3421d925617bc10e43c193b212844f3421d924239f4492402f8ab618b427d87131142214c453874f0396294c16282cb0b8e382c01781410b1208741e08b55029128063948b9d0e5525a63608ed0928b088c5208e0a928729046fe48e9884a0b3475885c91aa5226640286e91b5d0b564f389e913da12cc73c878313d5013616a804c827f1bd467740c5860203a47a0404d827e252c0628899127624dc45c81d9009a250c474893f0386251c30f886f0fbe28bc528830105fe32e45e8871301f203a449cc21f0dd213dc51e486f86960d2443741c3824e00b449e85ef0386159441748e986960d24016893d127624dc45c84a113ee251c50087df10df273424688a714f60c0417f80f91a5901361a1889d027e252c0628899127624dc45c802d127a076409d85770bd2013449f81270aca20bc45381c3128e12343ee87df149628bc185830105fe03e407482010e65123654689cd0f89070e1a1889d0e021c843178b231c7e1ca449c85070ce212241d38944809b1c84317804c827f031444c813f005a278c09d8343113a25a40e18a0704460bfc3dd8a37104a1f847588a1513ee12844f881270f11070e390862f0bd237ac0e1886f091a0bdc54b856d142a29fc4e1486f910e116408582f902da2af47dd83271ef604da3c4c34312d21c843178b231c7e1ca44de85070ce212241d38a0e8acb1f9c53d874f0fa20d7c17f814906160b0c10c8f6e838723a425081c287770b343c4404d8942115402681c2827f1c8431781d906920d2c1a1889d0e0225041dd8a0b10de049c01085c30bde15944ca8c2f0fc61f9416689af102e21145fc8ec919ca2d6409f4a0b894227dc2b287df140328bc5e3899893ef1c844afc62f1ba50eee2f4895f050f21bc010c12706960d24390862f03b238fc2838bfd00422a345fc87dd0fbe1f944128a2f108a1224670879b06d6093a010c3490696049c01081d905860b2c1dd8a2f05fe0864143870d0d661214417874f0fa205244dbcf6f06150eee413877b107e12240a2814919c2151c07c83ba8043076444d88a7114a20943f3874f108a12245468145029233842a382cb00420eee1dd875090df27144c988d310dd257e390895e83871cbc0e149959342272446f886e8acb3ac454689a11392237c2b24941805a2704467898f10dd226606288e3139626944a48a1910df15943c4c1d9151a1f7c5178a5105fe0c04428821b044203a439c8a331b5e1ba47de8a3d09ee294a2b2c34b06920b2c3e28a59049d070e36b845508f23eb46c58c09076103164378fd31dd61c8401680c513c6)) (q (ReplayFast.packedGroup 6 0x260c25b845f091b2f144bf445f8ab6171455643c18782260a20bc10b12290f061e08417130a039410c8307146e228401c8233045a24d4438862701b60364085888d16a61c343898915129e261c31786e309f63eec366848d12f5105e1e0803901ca08642f48311045a23d443880d501b6042c48a83070f862e24422845f082e25ea1e0c97d076a00e407282190622095418187c11486120c1e08914890700e40858871045624d46fe897f16c20ebc25087828783039418187c3108a2e2447a85cb0302045406a80db08be25ec20b83c088bf0ed446081cd1c3e35444bc85070942236a20bc71b09661ae43704413950625e21ffc4a1075d0f064c2861f1c790eee2508c7687371c7c38d86f919d50946242848302563242124c4b30e2e1b0c23b42258e4a0aac5bd41fd8a1e1204424882f12e20ebc5f98a831aa225fc0e281d718ce1b444578859117e25b435986b509a21c9432d8d4707ee0ff40fe858912fa177461541fd8b86172c78885b683bf042c43840ad821602b20eac5e51e9906c622480fd1d6629dc60181a7014e14040ef40c5848e105a043c4570dfe138a02fc4131ca619a2028c0c504420bfa027c36b06da121a022c34306920d7c7bc834b03aa1ea41278acf07fd008632186ae801b00340228020809b192458440459dd61bd4198871a803b1c84771400d9dd622e402687211fa618bc0108701003a003425984b7194a0ebc028805f010e013c0224051803a01347e9800d096612dc45c8fd30bde0ebc65287210c5e014407a8923024e159471f882f06461e2204cc2e70bde08cc7d8864512a215b43578e65017a025c12489ce810f3f4c02684b70966021c02fc4b3005a249470883c080a332941808a9517ea28dc4f888d3138a264c4f389b300ae1f8445087c506bd003600e88b91fa60134010872113ee01440068ca50132017c022c04501ea03e4074892f122e22d448e892b124e187c43787df145e294417f861517a224e4389405f924a03d402f40998bd23662027c5e90466227c61c85690b7a3afc53f804f073e2342043cca5008a03d407c80e9122e22d448e89231256246c4948127069617246e3822516b500361e48b170bd2096412a85c304a21e0c4fb87210c5e026400587011b860034395872900f6021c29580110cf6027204cc70108f2233c049c6cb0d8e3062028cfd313ee007445c80e500a23294022805f994a2a544f34045808a2a544f84051803a01347e980210276017c08a801700a1017e7e9804d162e096412a87830e4218bc4fb801d004200cc006c00d0e02370c3958729155e017c00882770c060a7a02fc3e50d023a9413886cb064d014658b85e904b2095409d87210c5e0f24380811508b20be4366848d0c1a3e9c23b401d8e0222e40268fd300420d6c09d8273065e0eec25984b71192117c05680510126007400582310106393471c8041002209dc14d82e5118a0272020c32f0462020c726800b0736017c45b81a30362027200ec01d06ce1f6c0208831110e211c30f85cb0f79024e056832f04e608cc2f48eb7113e21a4049809907da07f47944051809a22e401082731fa60eec25988c9065e0b9c02880b58462020c72b89551c7218e4008405180423f4c197804d077612cc3b188b904e6232422f84b700a102b619780b480a33f4c2f7868703b21c843178021050a014410c82ff0f761f0c51b8a4b108a1f845c08ce1151a0d2c1a48e3f1456141c056405185ce0ebc197827312aa0e8c23e86c708b2302c433884710620144430476385ce17bc1198a7d0c8a399222fc4b709660cbc016835b02760f044fe8997138e235c4da812711b227d4444801f010638e422f89f90c3e172c71e83490696087c11289a31b4a03a422887bb1b0a3c143b1422585a2089222fc23105ce255422f8e5691b317a46f588889193232467343bb80423f4c02688b904e627dc1dd891111b2232438087210c5e1e0c6cc825b0b8617cc12a8259119e24861978083007e25bc13b829a919f11e422c88ce9193044c46448d984e623646738ea708f124461dd89f7065e09cc38087210c5e2c5c1e487830b86095412c891108fe3cb472682a5194e1ca2488c1130216233e4308867108e2ecc41843bb8bd22c5a022c1d91b0a0c040228127146e27b44e28993077523260ec80e502162a544334889865e09cc6738889016b0be405a48b99fa6013409d8f9a913f18f45764869846637ac1bb8ec28b5716ac349476989f62ef2246c7211cfa12cc3c185e90ae9072e17c8f7c809b0134072802d1fa6008409d848d1b6a248477587210c5e00b419782730e0238fc6a688690106072c71c8f030a65072e1398701065e35344348231010639346e1852b03962b02246c04d1fa600842468eea8397020c11881ca891b00b409d80e51b6a2484390862f065e09cc3808e3f1a9a14b429888690462020c7268ac103970b943b4805f1356101c44f404d805a278c02681cb03b22b220e5c0211fa600b44f1804d06862274390862f13b2370c71f852b091a1c0401681bf0396248419782731a9a21a400582310106393456082e513563e7c3b488c90ca2227a246c02d159101367e9802d060228dc45087e1131e233c4e087210c5e013454683430f8a123444e809f13be1c0439587290a6219d4560480d8ca63b5a3fac0631e3906a61c180550351) (ReplayFast.packedGroup 6 0x23040ef897f0762156c2e3824d0d9e0f644bc83111b8225dc08c837f002e036c06c80d5093614c45b3830115e21f0c10c822314ae24d45cf879b09e635bc4c243d98b8e0e9c7e18253181d0a66537897684a7049c4128b4d1dba1222126c24912f603944c38f590ebe370447a897906020e9c09387bb104a15720efc0e5049225ec1da803113020c4447a824d0ebe06dc18084a10f8625e41d78b891c3e2d840ef8914849b26041da867105320ebc770824d091e06da126c9810ce21b442f78d0b0e4e31fc3608e61049a094a14cc42f13010926188829912ee09243c0897c853309244be89811f5625fc2e384b30742065447a83b5006203946e089791b8e17bc4fb823b1cfa1b8435e86b91a7626141ec8acd0c5a0a621ecc68504b9092607289810bc209244bb84b3032a3e7473e8aa915fa184414cc98516da0c02124c9811d3625e429b80e5117e25cc2308449062223d408b8127030229dc1808a9500ae1eec4ce8a4b19e63352018c981007200c401d829912f60f644b8824912fa17842cf86bb0ad22aa44bf84c1096623d44bb89811d361fe64bc8715968a1c546de4249849226144c0803100760a644bd83d912e2007c07287f912ee044c0888fab122a23d44bf855b0b8e17bc4c08fab12fe22fc4b9896d1cfa347c3728979024e2a541d38dc7039208f44098ce908a21cd21ecc4bd07b11fe614c897b0f0303944c085ef14de347c4bc4249853225ec01d8031007203944c08831049225dc3c081b712fe156c3fc83d912e20dfc2e38af087b317b41ec47f9844624d46398311022d1e0625e84a712e229bc4bc42498966092467584571d490a664c082990bde1fe214cc299130a14dc47a8781022625dc13e87ad0ebd211e2838ccc8f5b1c844c289810d421eb44bc47f99eb2055458b478181ca1e044c088f501ca245408b8e1f0ff225e2418c98112fa2cd42f085a28ff32d447e3429981ca260414c89770226044448a88f506021f0c51b8b891142387c48f802f12f10c1e4c085e10b3e1aec37084a1152a25e214cc98101ca0a642f78935007600e43ed897d0c5a088c18384f30f8628dc52b88a114d11f6e27985a30c220c4447a83011ab228dc3598c12853300ec018803901ca260414c83110bde23d44be828509e62b3412e823b1d9633dc5cf8ea112f11d7e3af89868533178462b40b581ae0c82056c273065e02b414c80b510e11ef62b68a5e891b17843de84b71d3e0e4c24688a708f629ec5e347bd824e120437288bf12e625b44b883af0f7a25fc36885690b6e16f432d823b1a4a2a1418547bd86aa0d5c093850f0dca0e9c244882f150229ec3e888ad049e0c2c69285a71a691e260e68da08ec71c0c7da460d954e1af44d386e08b5f30cc3fc45938dce1864385456584e623c22aec50f0911120e34a869d0cc6103222fc65d1f650f260e9835e878337a42d0439b801a242a14cc273015a044c43842978bd2313213ecba70dea1d7a106cced0e2d07f613e831e832f0d344f2802d121d065612a898303fa08ac1168017041a00e40728219060e1f045218311022a065c0ca897b09660a5a0cac1fd04560c4447a80e50432005c18387c114861f0c5c487bb149624d4116897d03fe22fc4b981951bfa25fc5b08299075a25e40938147028a0c2c1598745014e2594120429983fa005c01c8311022a039410c83070f82290c116848312f90a5e49a897d12f60a5c4c08dfd0f0625fa14bcd1b1a721b8411cc3a317e107f601c88710216245410680e504320c1c3e08a37148622844c181fd130a0d041198297053225f411c89810c3e2dfc6ea87130b96261c27d8971079225ea11cc0e504320c1c51b88a10f762934085891502121a1c2f78565123e25ec35486af08763eac68f865b12e225fc2ae897883fb260c106803910e207f414c821904aa039418387c31712042c48a810911ea1c5c35c86e1094212cc30641fd9306083401c88710216036c11c833d0df633bc4c08e690df6039410c830714f6042447a80d901b61c5c2cb859308ee1b3425084b30c5e25e40fe897a841b08344c142538bb21b54757420d86220f044c085ef08be25f4072821911ea1594106897b0966347c7d583a112f225fc129812706062b1c3dd8971104a0e9c2e384890e462d32106c3c108be25f42b288f504320654085891518b60e6c4c241958aca23d44c08039043221c408a81ff041a17bc07283030f761f0c5258825171206544bc86d31a55065607288bf12e625b42878127090a0d4c1858145028e0acc1ab8451129e075c0ca873f16461ce402a89708acb23d44c085ef0072039410c88bf12e6261c3178e7d005e2c8c4bd897912e20ebc18181270f761f0c3e08a4b149a2e24521830b1c3e05141598745122a075c1918091021625fc43988710ab616bc115893488bf0f044c0803901ca086422f822d10e2035c084810b11ea245418387c3146e2e2445089830aca39f4017860d92f6387c4bc4565963e261448f897b09662aa41a988c7129d14e651b88a10f7622a43728b53187e21441fe84e70a723952246c3930d8e115c6cf8c290c6a31fa22fc3c10bca26021e0c45f045a117c1e08971007221c406d8e691305117e01c848d08be08e2246c21912fa0f044b880e5045624d44c183030f82290c6fe848c88bf25f41e0897100720864115887101b6))) (q (q (ReplayFast.packedGroup 6 0x3a1a3cdc3371c411e2663783008f032a945de476989e62c12342c73f0d0a2aaa3afc1d30ed11a8625c8f228d0b1194662461b88ca2012306cd47044a1a522f3c6fb0b670cb438d455d8c3e14e652d8712891f296c48f43d187a225fc1878a0c891b1154251847887a328341a683d088eb178c59e442f8dd2139c3854417824607040a2440f89ea2be21fcccbb073e2dd400843ed821e32621ecc4f31c2d0f465088311001a241a1d0c5e71d150e063878fbf0e190d6623282fe860f187c2e585888533073453a4293871e373a13ecf93081d09862e58253802e260a127c85100ea136c402424d88b612442968f5882ff13840bf4249824e03f440c88231496209453d874f061630c41818147028a1d141598023014e1d4404883a70f4e355a106c45d0262125a0e7c4fb180106ae228844f1a6e28d47cb412d861606ac096414d8c2a2c2c3128aab1b12073a06ac14d01aa350a0efc6cf164506c61ca838f1d75065637e8d2e82ab3d5c2f58f2316e208b41b94117822e24d209fc3ed0036004400c837106ea11da07dc02d027600344f289f31f36286a06dc82511523a12056c5e901b625c458b8987002e2acc4bf8661015a17243068eab062203944bc86e111ea0e9c0938e091b0a2fc43fb81bf06f23c042ab40db9f9a0e4c57b819508fd02b64b88f59130e25ec00b897f07622a0c6e089788133194431e8c7e809b1bac176401793022b142f788f5002e1b74026897101b635c425b897912f635944bb404d958a26042f780170dba23d445f897312da0ed407d8979075e049c0268985015a25f409f897b098a026449a848d130e22ec4bf83a702aa253c1a7835103621eec41284890a0e1cac68586c10dfe0b5463f41b1824e0bfc1278219041630d43bc8969104a186c39541558e0225b44b988bf024e0c540d880f901d222ec4bf83a702aa1cac2838489105e371453d874f047a0bfc7a0820b0e6a086409388c1117e25cc67489870e0222ec395897f0a0e0e9c244882f1b8a1d3c11d823f02921cfc02981a516ce09720aac127117e25cc4b681c503ae055417f824f04320d541598c35130e0c2c4b488bb0f9e1cac4bf882d0a0e372a0d8cd85060207140eb81558f7614e45258cf30fad04fe09388bf12e614dc259897701fa36141808a770362029c0d387bb0f2e292c6798764815b01341da80fb075e25e456289810bde005c47a813f03be02b42598298815b261447a8979024e0ed41d7898112f6131410681550159077e4a781df166105560aa8b07130d083648a81cd1b09077e191830112fe1eec1d385c704a504fe0268985158a23d407d8979024e0ed41d789810bde005c45f897312da03f407a80e901f225dc48a84b312f604fc4c38155015a253c0ef87c90f9e28bc5c482ff043e1ce4689820b80ae075c0a441df824e22fc4b9896d06160c8c4bf83a70b8e08f469a8e3082ab088c531862d0f82290c705832312fd04fe4c085ef002e23d407e8977096603d448a8353129e2c1c056c0ad1301013656288f501f625e409389810bde005c0268987027e25dc259897b02aa03d472f41559b0a073472f413f92f223d407e8a6f06a625f44a786fb19dd03ee56289810bde005c47a84a1094e25dc4bd875f01f609f45a287c314ae04fc5d086a1122904fe5e5898081f72b144c085ef002e1284253875f0e4223d44bb80fd12f622fc4b9896d130a13cc09f897d013224d46ac8b451e6a1acc35a844b0f761f0c51b8a57114211bc07d871106f20fe4308861d1f7a1f6c5898a3d0fb208644bf823d04160984470826502460d6209fcac5130217bc00b84a712f612844bb898509e623d407e8ecb173d046607a8e1e809b25e44c086cf02321eec09f897d14c6013449a4119824e1bd4412872b12c2141c6e5897e822f18fc64040db930217b425580da81f703ec1c040db8622005a018c32105260c9a00bc01700621b8435e86cf08f21d7a018c03112e223d400b89811a3e06dc370897912fe1af423c871512ed00c600b898101b62604018897711ea03f421d83a11a3e0f5c1e8897900a60de40938449103500c600b89810062036e7128b22815b24d456680ac80632c5c3af4017981e260400b897116a2260400b897101ca22fc4b9896d12f2036c4c3803112f61d7c0ca8b231b1a25f40938d85060207140e681d706a60d5451b8915129e22845938e43130900c600b8971130210ec4bc85ed006203941d083d700a6049c2ab81bf0285036e4c0801712e217b458b8031802e25c401884b7098612f4255897711ea25e408c811701b6035c0aa850703be29ac40c41df8ebe25dc4bd8d9d130a09f43d641558ebe1b3c4bb897b1302342c7658d9d130a09f46e884e318fd005e124897b076a005c4be815503be261c7ac88f5041a2acc4bf83b1049908360ca897d00622604250847512f22ac4418850f10e226143c4841683bf06544c0803101ca007425d847511ea2ac4438810b1daa0c1a0aac981002e25f40ef8f5902aa00720efc24912f625dc00b897d076a00c4072898111ea04643af80db01aa0c046b286cf003a1f0c51b897914ae22840ef849b19f2298412585b283bf25dc4c085310a5a077c4c289c31ba208320efc98111822d9c2f084f308de2f8c1bc87110c2215842cc86a90ad619d463f84390139005e2bb824912f60ed401880e51302) (ReplayFast.packedGroup 6 0x324a560c8fd1b112afe47e8bd6957b23f46d74ab391fa3692558c8fd1aed2abe47e8dac8f8b23f43e24aab91fa34da28bc8fd0a2d1f5e47e87d6955323f46784aa791fa344a552c8fd19a92a7647e8ce8952323f4555450591fa1412546c8fd19a12a1647e8cfc87bf23f41ef473d91fa1cf23f6c8fd0fd9202e47e880a8e8723f43a1476591fa1d923b0c8fd0ec1024647e80908e9b23f43a6480591fa201239fc8fd0e7d224e47e8892918723f44614a7d91fa2f8253ac8fd16a91d4647e875094d72ca44f04a69886e155a530c3531139297e37d889d06a62e9a516c101084a3d9c207411583020452508c4f31801198e33182c70d35283e21e81fb0aa1283622a8d3c9407348460045d18ba215a459e4955875a2552060c5530182153a4ffc6d70a4e342a4fec43b0d5d15c62b88245139527ee1eb83d5080600424e9c9d30e3527e62a78557036a07ec4fac09d05ea19cc35649f1897e07e42ab460d99fe18321dfc2ab077d0b561f182d493db12dc6fc4925924a005a1f6c1ed07d91ee631187b8939312b44e4407f886a01fa4e9c4b11d79240e2f28c4e8a6f12e475a44cb8a6e132a264c5370991131629b84c4888714dc22145358a6e14d2299c5370a6515462a889028aab155448145538aa6240a2a7c54f1205155e2ab890283ef07dc48141fb83f6240a0f2c1e51205079e0f3890283d307a448145218a42240a0fcc1f91205127624e8902895312a448144a5894a240a25fc4bf1205152e2a5890288831104481454d8a9a240a21ec43d120510ee21d89028a5314a4481452b8a56240a292c5251205148e29189028a4f149c4814437886e240a219c433120507be0f7890283e707cc48144b5896a240a260c4c11205129e2538902896712cc48141f583ea240a258c4b1120522d632688b493971b641d685bc92e708cc49f44bd897a240a34bc7c1102e1a5a47ec9cb0622272c18788fd12e60d3400689d28d4312e4350499786020bfc015822887ff23041ff86e092c315242a180b10a1123a613989971345107e20f84f70a911f661a68ba70fb224c46af8a1711d22534327871691d30d3475887e101f62f3c08c47d9974e0d144a68d5f0e2e285c30888e88c67104c4b8461b8c3618ca172c3930972258216bc2e505ae0272141c81f0d62290c18340bd8c221f6205cc0b9017a0a7c141825c93d71b641d68d8a93d30cbc77c49e786020bfc0c3c0ed08c901b6036818693bf17ac5c3499d84f60272350c39300d22674350822d046a0ecc4b28455021211ea4e7c1011d8d25ee2b683769207277c4bd89fb139e240a4efc30f13f527761c98d3308e211f24ecc5690d99273e1a6800d13fd27261d6820c938f17d439349c5893e21ba0aac4b902a9270e0a5814703922d524e0c0e516e926f631d8b0892070c4448149b5807204524c0c30f06222604484834d001a285a4d9c05717d5085e17b8279042d26be2878537024e0d541ab8489090a206c6488447076a132423b49ab88aa1b6436641b1948a1642005c00b0361269e0058ee482ab002c0aa498b8016262a434c00b10d1158600585609347002c7d6499d80163d5a4cbc00b1d4d26560058cf4912b002c44a497f80162d9a4b7c00b19c522ae00588aa91a3002c46842d980160b6244bc00b112d0dc6005837086ef002c1bb43e780160f9a4b2c00b15e50fa600583e886eb002c1ba43e180160f8246dc00b11b50b6e00582da817f002c05f42f580160bd24b0c00b157d0276005809c8833002c20c45398c2214e24adc5690b9e167a4acc2450b75255e28981a70a85255624f849092a303d46b64135826a125a4a5c6750e59251e2808101060a1f0c51b8dda802b13cc2e5837f0c3e2f4c00a45a58b4a325a1e8c5a51ce1031606283d0927f31941e840cf819e0f4249ecc5107a11e0e3c183d0927737ec1e8493998e20f4249bcb1107a124be58783d092573d541e8492996c20f42493ca9107a124966f683d0924728b41e8491d98720f4248dcbe907a1176e2ed83d092332d7c1e8491796720f42488c91907a10f361e683d0920f358c1e848ed94c20f42472c95107a123662d28cf891af31ac1e8432386460f42469cc9b07a1233e58983d09193255c1e848c5977e0f42460cbc507a122ee4b083d08b7f16fc1e84807900e0f4245cc8bb07a122d665f83d0916732741e8413982720f420dbc1b707a122be63183d08b3b16741e8488d98920f42445cb6907a122265b983d0910f2e141e8486f953a0f42123c24707a1091612283d0875b0eb41e846738ce60f4233ec67d07a119de33b83d08cdb19b41e846798cf20f422b8c57107a1173e2e783d08dab1b541e846d98db20f42368c6d107a117662ec83d08ba7174c1e845dd8bba0f422efc5df07a117462e883d08baf175c1e846818b4a222a338c5a50d0117062e083d08b7716ec1e845b98b720f422dec5bd07a116de2db83d08beb19c41e845758b4a15d22b7c56f07a115a62b483d0876716941d945d58b4a17d21d8c5a5076117362e683d082ff17541e8401586fe13cc5818ea308cd004e1a6800d1071002e00588ed069a05fc460400b91ca0054005801302fe21c40068311116518d631a86a690cf0bc4629486185c60d92418c4eb1a0d060e0c181489037075c7b847db81f2353a0bfc30f11c9035e06b817e8fb30de414b47ad8dd6)) (q (ReplayFast.packedGroup 6 0x340c50d83cd071e297c1c988891eea32ec1fc8afb1c0a083c1a98e4911390f3624f8532871f1b74502822312160ce44e98d031982286c4f78353113a0fb437d8dff07ca0e3c29b831f169608441e680e50c120c0a1e6c38f08fe233436386bd079918263dd87c3104a2e2442289ae8a6f0bdc70288b687db0ce474e871d0cae182418f81fd07da1b2c702839508f90fb618f81fd1c0a225a149cc7913060ce40d889bb16d22cb408783ed03da0a4c29b808d0166067406e8b2493db340c50d8a610df637fc4dd83391982284c73c8a05072636544f68b6a98f32da40d886dd061e25c400b864f12fa39e446041b183622da64f0830f12ed0eee130862318f106c636e8c4d067206c44c183bb0c9e25f21ddc01711ea0ed413082230c4639e453186d10f761f045258a430bba16442c583790ab20eec4bc83af024e21342de41b19306005c25d8dab015a0de44be82610446188c0d88a62938311f45b4847e87f30fe465d8b7508fa270400d837498f3088c2c84c73998628f25b4c455099107f638182f703f92be6360871a90df13ec57c453388aa27ac570886e837313840dc8532948b16245228300959b1a1c5668b6890df1b644374c7188aa127423c4b3189622cc2636c5fd1a2931ae0ed8f0a92bb29ec3f38f8f06920d2c4ae4c679e8a04344684c658f4a1cfa631c56d05ee1b32547ca8f11b5318636a85b698b71624686855b0a3d314e6d8861504f9314611d83af090204b2627c6e70dd22012625c69518961a4a626ca5f0e35276652f89d890df115424f886e989702c4169494b92962dcc2aa4c49893a31da620c701100d2ff65fe847e8ae3177c2b84ba18ada2bda437c3ad10de29e40dd853492933b2c5d049358492258a478c6f908ae34ea36ec949061e0c4449a88f1069a1b7249cc4bd12710346068812708a5299e533890a98731f0c3e08a57148631825b3c5f116cd30be30b8a9098571fb46e44b6780d212fc5b34c279a221da2409c5c50ab6187c3758f268de31bc42278812895f2adc25789ba98433ab44f04c1981da11944b349dd8bd627721e0c235073e0f02609c78702cd30460fb81e70139302e22c8374981329445d8824e98030bfc1a3821b0e722ffe1628ad2867b0a1419e443d887a155a552c4b5154a10542a742c585960b1439f4bfd88b20e541ba49199396246411d811d06152fe62588bf38876155a5f5c5eb1a652fa6053875097c327d42aa4bdf896a29b20bbc17706392f76228812909092f66100830a8acb23cc47785651f312a9625c8a1e84a32a942248467076e0942019c19d0066067a05ac0d90169277e11a89de954b2a942a14a9b84760c2454d85ba97af15a42cd4aa5815e14fa0a3c145154a051a28dc73d0a352f4e39e883695af18b456b4bcb86120acc07a83010f862e2420b81471b0a029c3eb406b886e01aa49ec5d303f627d40f4843b013a19cc12385bb127a0eba5e3c8d106412f1627980fd1a022c545f14bbf94ea36ec3b04bb58bda366226ccb27174e1d2c26c898695432f244874a6589f62a845324a3581da28d257bc5eb15ed2ece08f8b0c97633e4c7eb4bad9e82093a5cfc4a709212e5e0f9809c972b166420186a697272c7c7224b878a46271a5c2c5f1167d2d761738b5c96ff0f8c1f5865496fb12942a74b7b85b61aaa5b9c1e903f602725b6ca5f19dd2da62f886a896cf10ec1eb4b61948a104252ec6eb14b927f62f889fc96bf1b5c293872a96b7003418888fe96ab019c12e403185ae1cc40dc803096a30bfc3e08a37148622845be858e95cf13ec5734b4d897a129c1d74b3d88ca15f417680cd060127d60fd81e913e92ce661a8ece9663115c50f4adf82be039c0c44a27838a2a12500c62f0d9918d63368634938f1b544e349c194be32ec7ba801892ab1b6422a895487130e243f78804929b12f45c948fd89661b8236fc34d059a1b76006894c8c9f297c45f896d002e23f4326863b0c9e31fc5138977015a1b7425984bb094212dc36f88f512f225c42128127166217246e38a83074e08f411f89871a6a2cdc3e1872b1402141c35a8adf06020de44e04b37874e10943ff882d1b2e121c244805508a21444599c7390e7d2cc605684a112f212ec47a8127096e25c41d784b314be24d44b688bf125215a44838b7114fe08ec43888d10616031c01e87c90f9e28bc5c4820b05fe088410d8739154d289e7748b37167225e45988a2712e22ccc5a24a27917e2d141248a77024e1eec56d8825144d2ce656288f5191625c436980170bd21b8451684a6966f2cc447e864d0c7631fc45f8a5f122a2c9c01e831111ea2cd44bc86d306a63b644c34b3586020d445db8eb314ee0d3c552c0a715492cce3dd882513a225e46348bb71d66141c25e81bf0aa52cc607e8ee896530de410c8b1508dd23f652f8716913323f444c461b91fa186a4e1c8fd13850e0647e83808d0b23f434241ab91fa06aa13ec8fd04f9092647e8248849f23f41274b2391fa32d2112c8fd0449053647e814c848723f4121404591fa011258fc8fd1f7928f647e8a3c92bb23f44ae4b1391fa3a0a515c8fd14552c4647e8ca0883723f420d4b0f91fa2dea586c8fd172d2bce47e8e7a84d723f4135479391fa1e4a079c8fd01e52bb647e8c4a85a723f41694ad391fa2ffa567c8fd1be12b2647e8c10946b23f451a4ac791fa) (ReplayFast.packedGroup 6 0x1b7236fc2850dbd2dee5bd86dc993b3d9436e4b5d96ba1b7211bc2370db9326e65586dc91d323a436e42d785ae1b7205cc0b90db927a64f486dc92e725cc36e491d923a1b722cec59d0db924ae49586dc9223244436e479b8f361b72491c9230db9218643086dc8f7b1ef436e4297852e1b7204cc0990db907560ea86dc8083010436e492192421b7264cce4d0db9203640686dc8127024c36e486990d21b7244fc89f0db9240e48186dc948f291c36e4c939f621b72647cfa70db9322678f86dc97472e8c36e4937926e1b721a2c3450db931de75b86dc91cb239436e427384e61b7213ac2750db9311673786dc9007200c36e4211850a084260fcd270db9224644886dc91f323e436e42d985b21b7260dcc890db92fae60d86dc972b0a1460f42db85b61b725c5cb8b0db92e465c886dc95972b2c36e407d80fa1b7203dc07b0db90a5614a86dc84df09bc36e427784ee1b7232cc2850cb118fe31f86dc8c7b18f436e4657850a195a041c0830db90cee19d86dc85c70b8c36e408d850a0232140c28505010a8e15186dc853f0a7c36e42a185421b72044c0890db9020604086dc8ca3194436e46538ca61b7214ec29d0db90a9615286dc867f0a1419f46398c721b72325c64b0db9192632486dc86630cc436e423184621b72115c22b0db90b9e17386dc866b0cd436e432f865e1b721a0c2850681260637d831e8b272604509450d94960c2a1fac4a90aa50ad622480f7152a29dc0e481c1069e321c3a8415f874e1124279837f0b8e119c40c881f103a209452687fd148622847c08b47078e2ee42c983f50569039e375850108de208c40e8a7b1142143418240d382be039c22880d3105e121a286c50d0afa2b52286c81d1142206410f82270dd62b5417686190c56143258dc4a3163509c613886dc9637115463b8a6d1d4a0dc236dc8f304e621fa350c5eb0d410a6e14d86dc85cb1b1c36d82e4943f304453449f59d52151a45cc9cd068e2b4c164873e909314842a9478192160c3c47a834d121e2e9c31787810dba1c5c31f8653191d1e0618788f5069a2e9c487884911fe12cc38b8d990f023ae44de859516d63b9a3c0c84911fe12cc48287830f0239e44844849861e23d41a6884911f612f42f98d9890d7156c4354849861e23d41a6890f0c5e2e9c3c089090e2e212448289bd1925212673b87b88baf10ec2eb89f48f031e04487834d16351e0637a8cef120a2c2432386371dce148c4e3855b0c221e0439088490a9e242c31784bd16ae12cc47d890111fe171c435cbb9166e213a424c6470c6e3b9c29186f50e421a7c393862f12151e062f7890a8ebf190c5ca45398962287a0c3c61f121218b436e861105ce2954485414189f6074c0a085490c561864424883f14f629446c182ff030e2262119c507069a243c3178e3e803b23d429c8233003a2422322c6450db900761a6890f03be007425083af1172240447d862f09f6074c1a1889d0e021cac283886b0a861acc41e88251d1114e629c88fe817b1b7405e8c328a7313ec62286b3093108ce47a875f059a1b7411984fb0f0223ec25b839317d60a5c07285388f0323d43af82cd0dba13ec0e984250f0212842a481411202210430887fb052e3a344b9475f89f6074c1af8d810fbe1f9447f8a51108a1c4c0e786110dba0a5c1c9875f11f5325e45888f70c3e1c4c4ae88a68f0323d43c08c9712111e0647a88b111ee1e0445388a514f621143af88fb12ba0bfc1808905043203945f5478191ea13ec389861f120a073c36e86110c4a074c45888f70bd208cc14b889f07263afc47d84cd06962b043c04c97869a27dc4874c938c9a323e7738c8d8a461caa645c34311e532061a188f512ee12ec0564ba1859a3ac41e488ee855b1a741568692879710ec5d0438d8bca3d0a194c3cb071a0f1a175c2eb06520d9263dca09069a25f24f8c43b13e131a63138d22845f08bc36e4b9386c20d8c15043738036004400c837295db22743dfc7bf05fd2a0609380fd1e65275e0168904915b21441c086e917262aba257c3b5095e12dc415c901005a275a369c6d30c5e0d344bc42fd823203d417e460d81fa143c224812718d209245db83571ae620ac540830308d6335c5768cc303ae205c45685850c1931e611986dc98c314440d3854698af10ec2a74ba19822154220dc34908362e5e27b8fe096d30cb44e94b578da6129c3704b4b98ae1b72385c4f30e152c9632d8b24966f0e9c4128a4d1a523e024d9c8291aa11ffe1d387ff1366371c093823d047e2cda304c3a708be0aa42848608965b187c6164b258ad2173c6304b0385d61b7253ccbc1082927b619486dc850711241bf846705062c0a2a2c4fb0a8926be308862312673a4436e42bb89f6074c529427f983e09fc15d85b8919b177436888d2866f0cdc36e40f38ab60dfc1c280f290db03d459047579e322822218c057079602bc0a4405988621d5c02c412b8e7204ac39f4609874e3a24244844f024a2a4226ac49d14f1076e0ed854889a31354268853e8a17142c49941db899e151a0e3c1c703b61d82272c4e508cd14ce233850d889a0fe62258a3c856b156c0238c8d0b5a0ad4577866900be21b428687ec83cb07945cb43ed9822155a035c43b00d5030e0618442879b0b3c5ab438f845a2e82149cb6903621b7463c898313760a4c4f6833913a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf624e8a0c805f00bc343830f002e0d3401e89310622243c07a81b703b22a5407d403d805e0c3c0548c7b036e1a1c00b834d09b22874188890f03b2065c4d688eb007a1f743ef8a4b145e368c17f83010432039407c83a1137e26644f98141024e2f64399403d836e1a1c1878017069a00bc26c8311121e28740ec835f015231ec2f089ad11d6065c6f5834b068600f40288c9300b20cbc3608d4d06ed014616582c50f8a296402840a9836e1a1c1878017005e0d3426c8a1d0622243c0ec8197135a23ac05489f3094205243ef835f068608cc01e82cb11d105265178da3045d02a600b834d121e049c50e890f03b226b44758d8501d208bc3ef877b06be0524054823386960d245158fb90f8908be5178a5106b2057a0efc0fd0a023b2c23741b7862200bc34385ef061e005c1a681970c5e23f20d2c62d06fe03f411181a512c61ad47698b20834b208c53d8b20830f03f459a415f959e391c62741418fbe1f843f28a2f14a22f3c4228da31b6e21446e6841f1e822012073caf3115902e61bf80e680cf1bac279888480b308bc3de40418e0213cc3c48f35020613ac3dd889b175900be18886cf028200bc380872a805f1b3c0a08d0b005e1a1c1878017001a23fc0db806702fe016440a84f31e6a23dc45885ef008222743b481c3114e229408187e714f621141a382ff04323004173815f14aa107405c854908860d742018ad3120611943cd415f8c22191442a879a82831a1c1878017001a057c0db802f102a016447f84f30bde141c298814112fe22743b488a5108a14fc20e8a550d5a19bc0c3415f805e23fc47b80410d0e0c3c00b8059036e2054033817f0e4213144158ee302be1e6a0a0c1410cde061c3808687061e005c367852d0a620d144c584390ac1061e0db8687061e005c006802f11fe010402c881500ce05fc390861110aa1e6c7718643034a13120a0c7010d9e1ca2020c6cf0bea01043808728805f00bc020c89d061e1a1c1a18016805f06dc03380590d0e0c3c00b86cf0e4200bc62c83af02821adc47d890d120217bc4fb832303021c0418a83a7182a061c48285c715ae159419782730aea077c02080831c7200420efc273062a1b6c6058f3e830f23dc4588deb030e28dc3f088a108360c544f486da830f37ac47b88b103021c04230830105fe0864015847118c6004c0638771043627a20a0c687061e005c00680590d0e0c3c00b88ef03a606dc48688f7116214cc4828141083a08cc0c38a64836f019c343830f002e1c846af88bb001a23ec4828b090c22251432441a58a5a0d12033c687061e005c1888067086a10fc3678c59036d019e18884af0d0e0c3c00b82db04ae227403385ed03be016440a86eb001a2cfc45888f711fe02742798db9034a070c453810301e21f9c53d8f4117fd095e25782db00ce17b40ef8687061e005c367870113163164395852f062220541a282570d5e190c3cd882100b1095e0338701100e1b3c4c5872b0a620ecc1888687061e005c62c852f068a077c41582db0bda12bc02c800d078e095c1e943c7902a0de41c883c70c5a1e6a257c311061e2d74325863900ce1a1c00b86cf036f0d1437f8dd9036e027216dc0670d9e17b437a8dd9013a2c5c2618b6f16121bd4343830f002e1b3c3238345036f14bc39540678bda077c1878095036e130c03387fd0f3612bc16d886b0c220bcc44688d90ab60f4c1bc82231cee163a435c0950ac10b6e16d86490d5d12be0ef81b709860c3c0338687002e12ac25780950bda016443582db111a1abc46c861107a60de400683c690d71a1c187801700b2077c0db84c3102a1ff43cd88218d6e0f6447f4815921a00b44f147fd812a158403381b70d0e0c3c00b84ab095e01643678c59098617b40ef86110c8619041a286ff0d6e243447f83c709e60de438983d311360e941d98825199a141c4e346b78d0e0c3c0068016878f243447f84f30892208423341b78e422ed202cc93500b105fe47d802d13610166343830f002e0034544817f0d0e0c3c00b800d00b20c4439088ff0966257a0bfc17f036e2d3419140598d0e0c3c00b800d00b20c443678901094e374a02cc4610d0e0c3c00b800d0d9e01641e383110f361adc61b872b0e423b8c291854b0a563b9c32185608d6f1a1c187801704320f1c36782ff0f7613ae4128aff1f010f1e3808eea80bf1bf43908d9909822b443cd405980b2290464a4059801a1b3c113805f00b21bd471d40598b8e0dfc2ad83a713ae2cdc43583fd0fee2d1c02c83c680bf0dfc00684eb1a1e017a275c3111161017e2e3837f0ab611241d3872109d61b8c380889d0d6e1ff4521881506a22d1c5dc8df30b5a186411f805e89d7087c11182270b8e156c23086cf13ae2cdc43584eb1032186444983111eb92b4636086ff0b3e166c2038ee6926b1c8425e8bb488d3112449a40e78202039a1a2c01b19350a4e2308293068903be22680ef08d11e6e3cd89da8a67243400e88ee81e70e1c0794243998a1644568858d0c42090c2af853299370064008801297fb1bfc53f4013802621fa4b4c95b0b9e227c75f896914fd2e4e5fe847893af11242ad837f166e3ce23cdc9d712f91bde37b879a8dbb392c64d46db8db61b721c6c38d0db90bae17586dc850b2e4c36e427f850a09fa149c285052506c614281b08eaf0a143ab40318062) (ReplayFast.packedGroup 6 0x243431382cd11ee22c402187df10f20d7c0d38051114e29ec3db8fd51f263d043ae80790576273439f82af056e009c211869880f301444538a7b1faa23dc4588f931e82203c3ca88a1103a1edc16680430fbe0d7c0d388790c4e118403c81dd0e7e14046da82af083e11b414683fb077d01e602888a714f63f5447b88b11f263d043d587b7059a010c3ef835f10f2189c0478e0701460a44146821b0bfe0d0c1364051859a22c447b80430fbe0d7c0d388790c4e11841a686150e2636c426d8ad90e7a0f7c279879710e607740478e07015e147c34e8e790b92242c3cd817f0c5e2532021ca2f1811010617c82f700820c4443e404186222b0c188835b0082178436286bf0e5501060868043008200dc45b4041821a01040ab4043821a0104021805103320c4436286bf0d9228644f0807907b228140ab8085006a00dc0f685a1153e196203cc0430a56148c08680410d7e055c04280790022065404e41ed806a00dc2f2859e80870c440218ac483332b142f7810d0082319c1998f0900221b1462a871882af068c18c819a80a30cbc041810d0082066418d8f1505ae08c414d4041934e165459381ef008201442c9802f140a2864111862d16a215841bc853680a301040f68b2703de04343658051130a25f40ab897708f212ec4c14157844613cc5014051964e01040f781bf059a014474c82231ce6281a028c2cd021a1b2c74c822313b611e425d8a04808307b459380610a9207bc08686c913be08d41ce80110c0e014432c893f0b420c441cf89e10d7e0d3402283591432269447189bb008227ba028c1ef164e1b240f68549021a018411a839d0022277c4d386cb0d7e00bc02885e50762167c6f5815706f20934709850713c228644dd89ef09e63e0461988268c0f0c444c1439d810a0e722f7c34d008917b62ec85b88bc33d3c0224549934e1afc2a481950089165619780830aeb08c464c4561943227841ec8a048a9307b47a844ad970e0112235c6b50af211aa12bc4ad00d217c446486d9075a095c12689fa898318b41118946887304045904435835e069c6a843ff83de052215cc1af18950a4e308862718f22bf20ecc02f0b25065e1a6897115061b4a087c4fb08fe03ee0878148808b01142ba89e4808b065c50e80fb143600bc50b89ad11d607644df85cb14120c444878293043231e417f8a37008a3862149c0fb143600bc50b81d9137e172c50485c30b9215a45b882931072302c31788b30572181c46a82f917310ae650d80fb005e285c0ec89bf0b92172c50485c30ad218bc1ff88d2835306a40a4429381f6286c0178a1703b226fc2e58a090b8617242b48b71062218bc54b822d048a24ec30182b91c51076650d80fb0b860a4a0d4cc0b1345065e07d85c314361c1c0cb8d990bc213044f28561121d065e50d862f01f6170c0178a17086a0ed42e585c9141215a4188830f14be261c0cb81a909420ebc38b863b11a506a650d80fb005e285c21a85cb14120c441878987032e172449b890f0dbe07641af87df145e0c0417f80e504322b840d4847e886b286c07d89bf0622170c5d289871436065c149c4b71b310956370859516d503ee50d857513ca095407d84b7097612844df890f13e60ebc21a8439143a049c1498149039a361a149c293164e1d2a21cc127143600bc50b89ad11d615241808da301f210e22a4c127084a1eec3e18a3714962e2442288a10616082c30a8db71b660acc6308a908873286c01785dd142e26b447582ff043210e418587c914a218546d988991e8211945048569113e233221cca1b0c5e00bc4d688eb047608042de85bb0e6a15bc3d18683054e090221ac57513ca286c07d84bb121e12844f9812704aa00bc50b84b7137e10944d688eb074e1ffc6e38d3510c622943e18857047a08fc22f8435143a30541808da301f21ce45598a3d157a06bc27b86b31b2510d650d84bb121e12dc4df802f174e10d43ab843917de052221aca1b061e1f644c341a99a8a3afa07dcbc9121e09542a481d9143600bc50b862f135a23ac37080fb0f062eac2f48127074e1ffc6e3834b069228240d48d350f8608f4559414d8fc222841a4834b0299011616687e11142011212ac57513ca17843838a1b096600bc50b862f11d61b845d58311061e17a45ea85dd04b63e6c12c8255121e261c50489f315ae38f40938227043e10d44b58e0f029209cc4d18c0b022624822f0ca1b1c32286c31784b30dc217a450d862f09661b8450e8ba70e2e00bc50b8a09062217cc2ee88f11cf2194c31f83448baf0cd40a445759542158601685499c32286a275c4170556270c45e875089b3075c45e814a89870e5c48d41558726055408484591ab912be1168af488e312b412bc6d904ad110e1a5873e887f21bc7e7883e88730cec38d4435874e156c2e2861f14621bac409889b06fa2934176845f1555107e3598b4f0601035e06b855488371bac63443c78962175c5f943a183ea0522155c2b705561a521bbc35505a61a721acc6d71dfd05ce11480050209020617c831f064209c40bc8173013a23e416b808105490c8e32288c485b711544e242578bbe01a42b889c912c908be3398271115d05260a4892c836f0be4500414986220c3c4778915001a0d3449841418efa052a054c2731dbe305c5d140598cda2ae2028c673048e249a010c4370041)) (q (ReplayFast.packedGroup 6 0x15940f785e910d100ae0068003121a227437580bd07c60d6c1a68045003a14cc017890911ee22c431785770bd231e444f8c771dce133422b8e6911f6021c27b802b1002229c51886150c2222644b98a97052e166c43483790ab2031c70e8453101100ae00687e714f622e418082ff0ee61e7c0158172810f00bc4848c790bd2227c63b8ee708ae39a447d8425113a070c58280e51142229423e89990ff621141bc8901075e14fc70e85070ad225a4494808701c20bea05ec00d00062434279835b00a208a43ef8a51017a1c4a114c00d0006243447b88b1005e242412a88a714f600340178909116223dc1ad834d0006243412a88a1103a226c52583490696273439f879f0eea13cc02884610a6615dc7c9830105fe03940818219045207fc10085e91b320d0c479832f061604b408e8f3b09023bc423384c510fe0de40418fd884ab0d2c26d8db30c2a2b045574003801a00bc12a839b0622242445888f70f020d1400187c9149628bc3ee8bb1139a0e761a48442868b3224775425584aa0c441044255801a0d34022862f068a1184017835b0b260b341db84571a96095473486110976128447d83af084a32044798b2717421f8c40b839d18590ede006834d008a3ae44de8ee7097604fa1a2c6f50f021c5c259825503d90b564dd802f13710abe28184008517238c01788de8513317c022425f855e2c12128c5230089083e328863d06890826006834d008a2e0c1988c8a801b0d340068044840f269401789a083df0be436e409593c229ac2798a5c808303fc0768a3c804f03dc0e6818e800f083c2308c2103dd00161f282d480070f8c00187df145e3cc40a483e3005a0d6c1a1889d06222c9c0284003805e0f8c003834306920d2c0018a2f1762164c4e6873e800700bc2c9834d008a22741f182cd1b0205241e282cd07c6001c1af83490696273439f8bb1146e228407387c10f6a1f0c52b87bb10f236043a187610eb6009c0a4889d069a0114367802d06b601440208003000a088479a8738800b0d241a589cd0e7e2ec43e087b50f86295c1668d8106be1d0c3b0875b004e1ea42fc8005020600a423740058ec21ea42fc809515620f74136400386920d2c39f87750fde0b346c080450e0220fc413885d005a0004002821b012a097c103826704120c9c185812d1e76120417681b908ce000c66f8731076e094432d868d0715025614582890c522ac2013c4f1158e14f430b86990bfe17f42fd80270f621ecc1768a3708c5001e4d2802d062223da001c0070006135c37987650e7a13c4635407b812a0b5c03d823105490f8e1cd89e087b31a0414f43cb865e05221dfca3702990e7634c85c916490e6e1a68b5b00890d6659884b1072610ec2f18f2116ca0dcc16a86c716ed0cd63758cd28633356c38642b78a4e0112157ca3107fa14120d8c0f501fa06c40a440c381861a9a146c457096a11e20d1c1a3029109362d18b8b1eee0a9211cc6271cb507e66098a9c83df083c70280d9136907b638b864d0c76023a0d9c521151e138a0d5c27116e62182057c5631e3502a638388e3134a15dc4c180af142639b41a1889d0152088c17f82cd1c2e31a45a887c106960d2474c86e90dce0fdc3da8a9101460a42054c9831e9e01140578a1307361c1c2bb8e6d11c626940d588a7015205240a688c3146e279a0d5c8e3134a25740a480a9865e07bc05441a581f23d02057c02f1e9e01140d280af035627fc254852715f610dc2a741ab805e02bc0d983b303562d9c4dd41ab8366069401781ab15f610dc4f780af1e9e01140428a19074e171c0fa864b03da026c33a8b7a83db3044325855b086e00bc17386ab0cb616b4431882d03da155442389e083eb088c5b082fe836700bc7a7804513060d0c620889c835700bc7a7804518b200bc0428a191e9e260c05789ef008a1bf433786bb0daa0ecc5b389bb0356087c11e82ff195e37ca0d5c5c70ab617dc01788e303661eec3e08a43082238540d5863905da183c3758277113906ce53186390c1e09dc77541a5805e3d3c02289830a4606940d9890b005a27842588c56836710ec0178f4f008a148c25f8b85079506960178f4f008a148c37f83e30aee06944f080af096a2b8439581110471069601789bb06fe11840d287bb0fee389c0728a6b020205240f781f513de07e42aa841d061a3d3c02281b30b8e379a0fcc52309c201140ce8f4f14c60cd20fac52107e9069601789bb005e069448581f5113a1c1412681f9051a0524020817106560c82146c02f010a286426082ea849b1c14017808514323d3c022852303662d7c2e3855b13de112459b86bd1c26273c0a441f5805e021450c86eb03ea3d3c02286ff03662d7c2ad8f6113dd07d601781a51df906ce37f8b86834b0dfc017808514320694016898303be05240fa8c1e82ff19cc35441378a422df2042c085026e1be40bf871a810b00bc04285e0832b1be438b4137810a011401781951e9d03560d980d518e204da0f6c4b5143d077649d89590db20eba0ccc2f113f906560178d910e3e05fe196889d010a0d4c022415781ee137a047c4b5027d02160178b09010a148c6c84085810a055c4a54085810a00bc04785231612191c57d408f811e055e396869f161102be0178312811f15543968675005e304418940858c6e2c22028c05100f32424017890a80a3) (ReplayFast.packedGroup 6 0x1244330802f0dc22ea476d89711b7e25e45e68d6b10ca141c53d854f0182118c53c43bb802a017c36885dd11fa0eec1fd894e894f22a441281270a1e129c242865b1ad10eee1dd8e6a894f209452581270a1e2a6c18542db896e0b6a1ddc01500be2b1447a864f12fa124400b83fb129e0eec460897087f70d4c24843bb884a098423187c114861f0c4228b89117e0cc419982230c460eec58089510b160df41c18bb285b711544f589988377115416d895513d606ec57083fa8923005402f8ac511ea3e6c4bc862f024e2ea44b8864f12fa098424884b3174e0fd428387170e36184423187bb0f861f044128b891486121408c833b04462f0a231cbef08c5124600a805f158a23d47cd89790c5e2ea44b88ba7015a1b843c1897d0b86156c1fa8b9d07c911ce00b8e79002a017c56288f50ab6005c2e2896d117e11cc08b8933129e07bc37085f31db625c46df89790ffe1f0c17f4473802a017c22b8aac88c7298c19d4407802a017c25b8ac511ea101c37044118a1e049c06d87790231101e00a805f002e1af431786d308f2143c07281271c3e036c3bc43918cb60f92125c65b07c508e60b68a4682af15bc1e280450b820adc1d74015802e08e44be824b12e20dfc1308ac511ea03f420388bf08d225e44b68015094e0e4430f8985135e223c3c1894f0676156c5a28d0f15e21eec3e1846514ae055c5914391849625c445f823912fa2b1447a846912f2005c1bf826101fa101c00a84a70da60e44427885714ae258c22386b316ae1e0c76d8c5d08c50e4611c897d158a23d407e824b12e209841bf88bf08d225e400b8407002a129c5dc8782802b092c4b8823912fa005c00a8985158a23d41c8888e880f188c1118c3906050e464a4833a8497092c2f9831118fa3dcc47a424b897a0c4447a85f3117e27444bc844904922e3c1bc8939076638dc1ea423988221244125801708e6198418888f501fa08e42f486e5187e2d4c28086110c4e168c2cd889f0ab21b043638407132a0e4463f816f06022a4c271440786f2101c18888f501fa092c2f4801712e212ac5ab897889570e9c56d8da91f4512461888f3711e911ce203831111ea092c2f4862f129a2d5c3fc897088cf022415244078c9e26141888be511e908e66078407002e18bc63c821901fa08e4208c64f1309101e63c8219002e193c4c28627080e25c418888f50bd2193c4c2824b0dc22de438a8a3712f222846c784a6880f31e400b864f130a189c10c831111ea2de451b88a11b1e2532125c64f130a2494125831111ea101c10c8b79146e22846c78938880f15a412589df0da217a40178bd712b6101c20883ad0956221c2b885db048e21c4301845d18fe0fdc1c6849088230de418888f501fa22fc4bc824915b5092e60785e90da2193c233824b0822241a233c5e90da2193c4c289250ad22f5c4ad8379080e119c63f86030b6e104620883ae88cf261407e813b06021f0c51b8a57114239745c78adb16a6111c4bc82e5094e06ca231c62f056e2e7a221cb531309108e1aa814688233b045ab440182d206f21fec97f0b510d0619783e4867f03d4275418183020d0219ec1810679067e0c0833e81170604045417d830205f20bdc18102f505260cf81488337066c0a441a1834205220cec19d02910cee19d814883e707cc0a441e183c205220f1c1e3029101f603e81488107020c0a4410d821a0522089c113029107c60f8814883d707ac0a4433386660522195c32b02910ce619c8148820f041c0a4410b82160522044c089029105c60b881488327064c0a4416b82d605220b4c169029106460c8814882df05bc0a4416d82da05221fdc7210a690fde3908682808b1c9c02243f58e5601121f2c72900890f8e396804487bb14ac02243c58cee01121dbc52f00890e6e33d8044871b14b402243898a6201121a2c67d00890cbe33a804485f719bc02242f38bea0112174c6d500890b9637f804485631bf402242978dae0112139c7010089093624f8a86809f013c28b4147996e051a0c3c02d030d04861b7874081a70484069402789ea009a0f6ca5f03d9065e0cb862e84530da41c4420f8b962cb2100c44b09c907be1a9862e83cb1c1452741d58b9a18d20e1c2e703a905ce0178cc082ab0bcc4254139805e3bd2073c5e31f8103160178ef2817b19141c640a3805e3642043c30f00bf0f8c4bb40518d7a152c69f403385ca0552018c2ff146e1f841a488a10f821ed400682cd05223a641a580a301ce1e4a015c50102023cc451b874706d20532001c31100050076100820505d1004e1588c74800700341a68045002618bc4a68003121a0d6c01785770bd22d5c6cc890109660e6c028844918f2273c02f8149068623cc197801d127e15a406288ed041e07940b88032803b0074646820e803b0cbc63c889f0b36093436485a50061004e77585e9017a0f8c006835b069a011400185330c5e1c040098f990ada318c2398aea802700341a680450e0200bc4848003121a007431382cd017a0f8c1ad853311ee22c43178deb002615b463182f7045a2bdc5148bfd08aa23ec75f83af084a00ac09c4013801a0d340228701005e2424001890d003a189c16680bd07c623dc458862f0026302c17c86cd08f215a425b88fb084a00ae2e48abe803b02f41f1800d000624341ad801d0a6600ac18a832f04e6))) (q (q (ReplayFast.packedGroup 6 0x133e2678c2a89b70f2c44e415785d20ac40ab433b974e0cec38d44c584e6045a045c473080e022c0d143918892131410f822707221eec51b88a10696136c6d886150e7a28f43c580f102523c3a1c8c227043e187c7c9846518a6229c45187e7102e0d2c1a4873f05a20d7c1c88e06898b112430f82ff1c7a2d443dd85c5070a15e441282ed06961ba43738c4f18561fcc1d58ccc8507089c1bf861f08920a0c6878d1909fa2c342328c4f06310b2e3f088a107920b2c3e244c384e60d0223bc2f10bb211da260c3a1097b0cac72c4317862e134c39b417b8aa6079c0bd44a1940a12844be800d1f1112ee302860311ad119e3298466852b05c40a48295063912b625282b7123112ae11e826489430c3c50243d184e60f8c18f83f507a20ba20dcc27307c60f9414b81b8892302240d14479864205a404e447785e611c673084708497141c125447583e20272239c27308e5101e139840688e70f2c0b48320811701f404e403585420a7401a808a88e30ba417982610499118e1ee841888870adc1fa44398b2628142e589ba88530e3426444218106044c11882e705360c6c0d044138ad20ba45eb8659078a0ac415cc5b705720eba203c271063d0dd622e89df06e90fee261847087a703f4224812718622a044178c8714f61f441c5830306161fac15987a11aad0eee17c83a382da0c821b9c49d07423ebc0d142e182da0672169c4490492320a15cc2b7052e0112149c2b7052e1352140c2e907c909be2f8843b1569096e13084ad05d2096a130c2e90d820b94158825b86e616da12cc20f05d22e9c126c2f307c906ee24f81ba82ff0b840bf4177997a0f4a04dc3eb01360a040bb421593c238d44f7420f82e607be1968a60838305c419041b78bb22e320cbcbaf104629ec21c412586721c7a06dc3331cd5034e00a89828187115424e8297056e093446d40c18bce3d3a056c507023a245a04cc4b501f611e200fc5cd08ea030a00bc0fb0919005600a80990f05005600f897d002e026400a805f0bd2389437040938c22189c63c859a807f09441fa401781ca007c4be80ad130a005c2f48301146e228401f862f05262d4a01fc099003e369c4be401f8132007c2f98d99002e1714056898515ae187c2ad88bf0dca00fc027c6611136228c52688a9102e288c15c8cc8807f02b4221401f876225c400b80ad130a187c2ad85c5002a017c4b688bf062223d46e08979074e049c6e3823f180e007c5f780f514162f2c3e08a5d0382072406986f11486140c342401f802e005402f831112e2171447a8577076237044bc8dc7047e08ec093855b015a261404c896d117e007c0608e790456301c6cc8259007e013c1d18403191e153c2ab826f07ba07cc04e404f813202b44c2801500be11fc23b80e5088e024c33f894e807f0e9c30f855b0b8a109469a80db182a216c65687430cba0df4405401f8622005402f8113003e0ec44b88017015a261430f855b0b8a026445f88f51b8239e44bc823101060e9c60381271b8e366411e823f04b600fc1bc8307195a213c2108429104a293422f804e822f0f2c40140c18132005402f88711816042c23c4099802a017c25084bb12f223d409380c1002e005402f84b3096e25c421280ad130a12ec47a84a112f20ebc45f8099024a045c4be861f0bba2b5c0cb81b70f9a1f3c40b8b89108a1a7410582d3038a3b320dbc5dd084a0c2c11d85bf0cb61a4c43b88831102129c3a78845041631843eb41978dd628c454c889b0cb6292c42685ba822f005402f84a1096e0ebc06085cf0da215a42de823b0b6e196c0928017096625c421281170d26143443b412581821b4400a805f094212dc1d7897104c225f4483823b024a1f2c18541258182005402f84a1096e0ebc494897104c225f42b485c316e221c46058117015a26144508a31129e2d4c13981b6813333cc06081170bba1b4400b801500be12cc25b8971084a12841d787c90f9a294440b82ad04c225f42b480990b6e196c16386988133030400a805f094212dc1d789290bba15a45b88871022e1b44056898512e6026451881e5129d045e0568985002e187c492897c81b704940e285111365030600a805f096612844bc8017096e25c454183a70b9210940568985097623d44b688bf024e371c3ff8d35047a08fc43188a511021f0c42b845f0182036c3eb87610f5a1e744cb40db835e20a463040c18b92156c30f820f060e10bc1be86090a122a4441281c5107a3542056c01500be005c24883bb018202b425b84a10c6502b624880c10776005402f80ad12fa11cc1118117032e036c1a98331129d065e37d8c22822f065c1dd801500be12440608ac5002e3b6c2f989711b7e104a06dc1970776005402f8491158a036c4bc8353129e045c1d88dbe822f036c4bc83bb0182101c00a805f08aa065c056897d077603042398223126626647528117021623440b8887114fe085419240db8776005402f80ad092203044be8ac511ea11cc11180170b8a198445f83530a1e049c4a7835706aa036c43b89330c22312a0cbc3bb002a017c05680c112fa11cc11180170d7e1ae40cb81ef0be6253c2038331118e260464e8171112103061dd801500be005c25980ad12fa17142ad80c10d7a1ae45f884790e2e0de407286111489030600a805f077612cc056897d158a23d42ad80170b8a) (ReplayFast.packedGroup 6 0xdf418c86e90fd9032e06984a1006a0d1c1e8861f1c7a087c113846108862274518889b14960cd45c080ca88870c444dd843389720f6e1e580fb1ac2022a1e8c4a1006a187c71e821f044e11841e8889d1462226c19a80cb0622238a1e8c035098a0c4447189a5084a0ed4250861f1c7a087c10c8687157e0b0c16482d1077a226c4538a4b14f60e7418087a508ca2754063823b048221f42ea806104b90ef616887c486c3214c450834b085e36cc56043478c3e017c6c788a3102e2d6445088531f0a229c53d889b149638f47c98b81050711941ce4281824e372a0c5c4d3031509ae174824c811707a404541f39c7a089c10f80cb8dd628c444d88a70fce29ec1a389cd06021dc406680cb04d507a60f5840681af0d14140408f8346035c0a44035806a02145d3808f0942164c186830f0f0207a41418339065a22741b0817d134a238c4f780f514c639e43dd87c30f820ba40f988251712290c1fa89bb0a0e0ef21b0c08f006a2e9c141817d065a128419c889d061a1e0418788e313de278423482b485a710641ee83f4857b0f44231826e8507399c01a41fb913a27bc05489e083d300d4047818d974e0cdc38d418791c627bc16989e0806b00d403b808e82fb0a5c22140bf85c60a0a03bc30f143100d6229808f02fa0f8c250830f11c626940c380f517de1f0c52b81fb113a12144f788e713c201dc4dd84b1141e315c2c985530a9e07a45b980bf06c210cc1a282bd07362ba432a803480ef0d3c5f787bb06a21f0452187c30f1e2e2441280f5181a0ef402b80550ec21d943ad8837088a0f6c27781611ca201dc0c644858942023c0be830f08a6061c0fd889d11c6269414b83f505ca0ac457d848b137612145b98553093a02e44f0448b894a10cc2a74485811e05f41878453030e07ec44e86eb17de28dc45083e3068a0cbc1d88e6d05262b544f041fb97de1eec52588e306b60c5413983f5052e27bc0938bcb0615061e250808f02fa0c3c22983e30cb6238c4d283a103f627bc1e8889d0dd6061c4f085530aaa12c420e89bb0916175c316822314c607d43dd87c1146e11dc4128a431142164c21c8351090a33143888f2b099d122e250886106ca39643168a630586164c21c869687a309cc19584c107ea1afc1e841fb811e0e84229813b094205f4187829702f60fd44dd82e505622bec2a9849d0aaa27845358437168a0dfc7368439187105f6250808f08a60c3c15b83dd083205f424589ef03f60c540cf8473988e282a0fdc4a1011e141c15b83dd0832114c245862d13de049c1d080a90446298c4f087bb0f82292c4128a43061608ec24284b103f62fe404e85931bae11ca242c4a1044618b4093808f137607d424284770d6a10e42c5448b93de049c471835b113a298c3dd8a4b06162f2c137c3a106560d920bec2b70942023c229830f13de049c47189a507ba10641288507050603d42638bef13c21eec3e187c1149620945c48a43061608ec0be889d077a26ec25881fb013a11cc2ad823d009a114413785931cda17146eb8a5d0b12089c28186ee84df0cbc137447385d2177c0f98345087b1b042dc41fb83f610f21dec127181a2f74242848900ae0ef41dc86b5154e11942c6417d84e627b40d5831f063a0be40be4453811e0fb61878efc87231ba437382288677114c55342838742175c1b2420985d20ac41e283e483e712c417483e507ea0d141ee8b7309d5030e08e8127018627ba0f3c49d03cd060e09381831819079e15b80c301aa154a0bdc2b7074212942a9415785622bea054c0fd133e061a047c0d30152137c05481e701a602142c9808f0942088c5318e790f82290c23681e7015212d417484e50622034c0478ba70e2e184404284a1075e10e469d85910d8e0de423f8ead048a055c2e08657068a10141f6408f974e1c5c19d85090c7e194c104808f04a205ec33540a981a6079c0f984a10722003405480791cf212cc3c141f38722079c06981f31f363f420f9c39103ce034c250800d0152138447b88b100f2240431784b31752187c3c188fb0686156c2e283a7113a38f410f81f3029a257451b885310be229c180830708be2c2c51a41f38796159423f8d611e5a101c0f981a283cf0a0c069805f005a1e0418881e7010a164c250802d0f0239e453187c114861ee44dd846d85d22e9c1fa83e507ba14120f3c28301a6128402f81e7085b0a5c27241e7805a1e0419d831111c6269408080850b2627bc53789bb03ce3cc43dd84490ab60bb41a4834b146e1f847c7842d0e86135c347442d9e621eec224855b05da0d24525834b020229bc51b87e10f82205c52187c314ae1e3c4128f8f0e861d3439f88110eb210b43098621152213b426e818d1f2211b2216c5c50ab611242c5858908ca0e14094842d091616ac18541e7897e0c445d382e908e6011428281e70aa511ce5d38251101a1c5a141c0d309420a0c1a1851711390e4629184a08507148c415828300bd09f613e82fe850700b445888f709c2242c03c862f0c3e0d0c015889d04e60e442e582831c79101e1e58473080e0272054c0a91431148e291852786222862291c3110151147e6bc882e8a2f0adc14b827307e905ee25a8bdf02f51446179892284fb087c1138cb904f9142613983310e35141625f8345182213ae21e809c89cb2e9c22144e18f02243226fc00d0f01)) (q (ReplayFast.packedGroup 6 0xde4087846103e6039407480f9040222740b986bd08f90806375871109ee12ac37741f3805e28c444e832b02e60d9414b81bf07e505ce139832b09860d941fa81b508e9043e5358c3d13c1028e02f800906b600d425080a302e6043c111855b0d0e0b5403c85c703620734531829915e236143dd83b9149a08720b9c4a100120ce40b9810e8147028c087ce790b2502ae535830281472e9c1118687005e01e40b9833905fa27bc14b80a3174e0d0202fc30d00130024069405d8ea620d402d851d01561502004c05d001200d4250800d0446017c03c82cd14760f2202fc05d001200d4250805f021e0b3431182bb0a4d017e11181d305fe28dc3f08b9b0402017c5d3859302e60cf4135859304460bfc3e08a43174e07cc16a8ccf1c1507ce2ad8ba700d212e42f881f307660f541bc8ccf0b1d08061008311032e38d44dd89ef04ae164c1668d80840339e42c981d9032e38d416a89ef1dd607ce14b8ba70986028e05183f482ab1d445df405d81a607cc02e40a3871a0e240518155013907ce1a181eb81b622720f0c2730745017625080350012034c02e810f83b2081c1458a1914c628dc70b87e1114213dc2738cb91621017600484a10446034c006862314c61eec3e08a4b14862e044cd803100b900260698009021e0cc4775418b852e27ba0afcbbd1375043e7338008820f0a5c041823105460a9430582d707120112065c3e905f208e2058c2e908b60e341d6849a814b0434083887c8123132469f408b83d6078404e400981a60034004805d8a4e2432020c37f104621641008b2308ca1d2408182428013034c01a84a10122164c0ec8079040e0a2c004805f0082017430c862b0b060bfc3e18a37145e1e3c42287e111420d2c6db880b155e1e341ae83430f8a227405880a501160b5421984fb1eb62b72045c2731b6e171c17482f31222011461085070a8a0b4202ec07900ba0b5425c80cb0116043c1bc8b5081970a2c10387131136229c4528a4b14f6211417f83010432089c10f81f280bb170c0ec828b040e01e42c983b50b8e0bcc0ee8c2100ba13dc27d84e701160bfc51b8a2f114232e4168405d8e26032c69040418012017c03c82c905aa12e402084fb05050106004805f059209f431586190516081c03c815f1136229c4528a4b0fce29ec3c8884505fe0c0410c8227043e01740e983c9008208cc058818a82bf164c16a85f100d218ac30c805f0516081c1738b051b6e1c3c0af889d07be1ac43f988730866074c1be8219043e186c12e80410476360c3ef87c910ba2abc185812905510df617f8b430f8608a43c780ff00522b72164c27d0c561864145820700f2164c16484fb09ce1c2407d880506c20b4444d88a714f62cf417f43618c5618645178e41060215f47d4861a85a31f7c55787c50686027c44e84070796108444b42c984fa18ac30c81d90516081c2c982e70592226c45388a514961f9c53d8791108a0bfc1808219044e087c02e81d3079201041198427031702940c542c98c56186414582071b6e0b441648d831c82087c02042c99b6e0b22168cb05113a36dc31586190c220a2c10384c507960b4410c861b054a031c1a3c08310f90b466db8e4105931f7c41f8aaf1bee1f1213ec28b040e38f410c8227043e022c389889b114e22945258a7b108a0c040f9c05d03a6306415d408b843e089c10c81d90516081c03c859309f6022c44d88a7149629ec02e8300811713ec07d8a3102be227423284c50796031c43e84210115032e10f822704320a2c10387131136229c4528a4b14f62114180805d057637dc119405d83b20a2c10380790b260b9c3b880c713aa08ec1a1889d098a0f2c43e808300c21084152825d03d2101c351805c80130764145820700f2164c17384f3019600242c182ff146e228438786b314e100262e184f30e26226c45388a1149629ec40e885305fe3e4c7a48219043e1614004873b17761e9c3bb812d047609741a4806910660902065c4f30516081c03c859305ce032c16a80690be207cc30c862b04fa226c45388a1149629ec40e82ff1f263d2410c821f0b0e1cec12e8bbb0eee08ec096427d89e60a2c103827d1b6e1c3c0af87bb0f8628dc1ef86b10fe6293442287e110e62abc154835d06922582154c2d503b2164c4f783a904ae16b4154866883e713cc71e8713044e087c45388a514f621147c984650e6a0d240e3896714a5032e279837f1e963cd468c80cb0c3218ac30d8b0d1681032e3898d1d11421ac45ed409181a600d425080910b9617140f988fb0196017c16484fb192d0b264858eeb096e0c5448885651725032e45888f70c3e363c4538a7b1f261f9c4e680ca83e7128404885cb01a600d430f81f309f61c4c4538311134a238c4ae41f383e6017c18889bb09720a0e1ed8eea83e7187c6c788a70fce29ec4e68f930622269447180cb85060bfa048c4a1006a034c048861f09f61c4c45088531f0a229c44d8a4b17022572048c4a101a600d430f8e3d043e089c10c834708c2032c47b88b1121607cc44e8565098a024447d84b70592229c3f389cd073a1194063887f01061fd2164c8b111ee187c2178db3197228f4063847f072a21fa048c4250c3e38f410f8abf05920b441de83611136229c4518a4b14f6205c1a5839d06021a4c3b080910f4a11944ea8873019a090462d8c6d0ab6) (ReplayFast.packedGroup 6 0x99c599402f82aa00ba02dc2dd048e09ec33c82c0805f02b40ab8a1900b626ec0178687087200041a680d30942188c03d8223011e035c48580f505fe147c3e187c11712290c2c8858b06f21ad462489ef024e30341dc8486811f0ce41d081250e3639ac74e8bc1011d01ee02d89bb005e0004343843911c626941a680d307da1284017842500023804111862305fe28e43dd87c30f82210443d8a4b1712290c1e682ad086a16442c58a9d0706157c03d873482af00041a680d313c2016c4dd802f0942088c3dc885914f60c34055415582c2000202dc00102c202b40aa8a1900020d34069805b16d2298207bc1cd09ea03dc3bc8819107a052c2378de3081d055650c802f0942055411189e102020c143e08a431bfa177c1da8001069a034c34383ed02ca27bc1a9889d065a2be40ab871e82cb00042508449098e29dc7598b190a320d545f44155815a00041a680d302aa059403b833913a50596000834d01a60c3c0b2408f8816023a0b2c001069a034c50c8155024a0ce401786870942088c562890b14d602ac3e187c11712290c6fe85df15f2055c4f781270e8a108a0abc8d70976272c15f83f682ab00041a680d3061e055402dc46100020d34069802f09420fb409d8e7914c6177c3dd84a713de016c5f6415582ae00040aa816502c30d340b0416593c204ec53588e3134a00bc00084a10446188c05587c30f822e2452b8a43102e330c26c8a8d153905560ab8001069a05540b0c30f01a50556250802f0b8a170c000813b04460ed431189a511c6278453580ab0c1a1eec3e187c1146e27bc4548b8914ae21145218817075a1d54235858f06f20e1c0b081550e461a6420e853b02ed05860b081650d1210ac39286ed06aa0d5c589416599861a642a386650cbe075c51341558a260b1c167868b15de055458782670c01058616786910d16151c0e2822482af00041a68b1c81af0d3456240cd87422fe205cc73d147a1e2c0b28c8480f72cac08f824104163192017c00100f607640178001069a094c0f78fca810f021c4f040ad800201ee58384a080b727844f78e0d093e27aa01ac2e502ad004e14b82e500130e341fa4001815a004c0c68001001200d425080f509f6157407a81cd09f60764103828b14260c043dd87c3146e2e243c788a1023206244f7815d052e016c44e827313da200c17584c306420fd40da82f9071a027443e813900f5016e07a81cd15ba13ec0c486eb15be29740b082af0c22186428887ed0e7a156c3a9804d0ece02e45fb8f4b0142016a024c191063900a6089887c8027000400485d7031a02b438380290d0e004c44e84c5019a078c0f88363013a101c13886bf05f20c74024819107360a1414d865504620f82066c001098a09cc00485d705c60c3c0668321080e0c7c0b6817100fa09dc43e8afb188601ea066c00900020b8c26285d705f221f4041823105360c6c0a44013894202b401a861f1462229c53d82ff043e368c3ed88a5108a228c40b889b066a1f4c52586eb001200045c080cd037e078c0f8809d054e1cd41ad83510ec210ac06b8c4b00260c5a06bc5c30b8a0ba41a28247087a035a066c009000202562eb88608053000400485d7031a1284056835b006a07642c98b0302e6227404a8861037e078c0f8809d065e0f8c28380291546139c27b80cc8053176401440cd97ca1bac14582070ab6076c16a81f31c7a28c418c8227043e226c20f80cd0e762094140876683e718441b086ab107e331a0edc6eb076a2b343088e3d14620c64113821f1142107c0668a3d0dde214c686409582762c0c0b9889d0bae0d6c2e18861037e078c0f88029013a171c19782d507fa2b341f186110272025422b838d13de2a54072847d079e2b820cbc32f0d5105ce2eb817310c21afc0f88406831b0fb4004413d823a04f4143410f828a047c53a873909b210ac0ed8b22815b02b4000818d001102b603b800880f3111c056406f8b8a156c18187c30f822edc52b8a430eaa330c6628cb11009002e36182e50562002c23e402f943200bc50a405f83c611d2024c27307c900a617981e305ea11c2000c001009212840048035061e286427d8e16800301242508223001200d4186830f05fe269450c87c30f8228dc3168a570f6a290c450810f08c22b5c3868a311c8e32e421786b1113a202c2c7818f0f5e164c2e58229000200a4148828f058e09b2024c009061e00245d380490b662272024c1f30942088c02f890b01ea0c143e08a430f86211401a88e300de278417e8e0d13de073403c800904b2164c3118ba705d20c5410483f50a0e0e3438b8d6707de012424f82991b0a26ec21c8055023e10942c5854109d22c32037c86d0f86211452b878f1712088c17e80f5039a13d40cb802719662fdc79a8f4b082e330c037805d0ea21e1c1a7816683e7002419c8e6683730d3c548418f85e209cc195817306ca1afc46381f1063e06e423c82791729028e27a80f701de31ca03cc4a10446017c0048035014601e40c781d91bfa21644298a7b1142073c740890c831f088c2ad8a1912160bfc31681f509f6073407a87c30f8228dc3c78a57148622840c7810f0b1e1c44038807308c20e4203cc079061e26ec0fa8a1880f3088c1da80791286164a03cc2230ab61a1c01782f1051601e450c862d05fe1eec3e187c1146e295c52188a10b1e)))) (q (q (q (ReplayFast.packedGroup 6 0x42b4859f0732104a00dc8e5000100462bb8001800200bc029803d00820cdc0278d750dee006c008805a808300f44d2831100a2081a01ec03d00820554023404f8002014c01786531721011e000805307da128403b802f0002014c03683371f96171401e88e3008e073407a809113de043c44e808f1376013c3bc87bb107a21dc4a88dcd060630945108d9b023e087c3098a3c8123000401e8411008d023e24f84550df6011c09d802f0002014c19b8bed1d4a02d408a406d8002014c023803d00da286203bc00114c20554000805307da0004029802f13da01dc50c86fb193a00f4023813b039a03d404789ef0a1e046409387791ae6129c22385df0121023e02380f5007a073409d800100a600bc4f6807714323f2c12c88e3094212040dd808f0872109402787790f7620f443b81450296105c6e683031442309408f8057043e351c51e86130d25013e01e800100a600bc4f68fcb084a011c07a81cd11c60d340278bbd0282210c02b8357102e0ddc3088932809f00f42128047039a000401784f909d224cc308804f0efe2f3c40b88410d261c8c6a8404f807a109402380f5039a0004250834d015a00bc0a2814b082e373408f8057161a0ddc4418a7b009e0c0a03bc00100a6011c01e806d923e229c53d8bef07d9011e000804700a5016e00c836680a3128447b8001015a263c1b7836906da0dac4d48f3d0dca187c427876f0b120c1c41385c51312289416d8992808f00bc023810f0bae35f2027c21f08ca1cec564404780ee0004017805106b6016c02381d90b26298458185d700da00a406681e303e2012404e813904e205c418e40478942156c2e2804f17023504023404f800212842e2861f0ab61b94017804e80b700bc028800100b607642c98a611606175c4888029018202aa02dc051061e0004530802f0d0e175c488802901ae078c0f88049013a2dfc02d827115f60c74044816d0aea225206bc02f019b175c05540498bae078c0f882d9013a09c402482a08183078c0f8822f013902e608b80a5015502b62308051808200f6028803d010d02ae0d1819d0112020c0b6817115f602ac43e405180020d340698051005e02fa028c0011e0e0144000834d01a60c3c00080c1143102ae3818802814704a4095403d8002035c000803d00a70d34069403d80a612c401e802f00020c3c48580ab015a0e8453082e313da01b401480a2815b12840008bef14b23752055c0791431028e0d1847f033a020c0b6837080a7014c05183111e9e0002051c30d00a700041a6802f00a6034c03b8079866e0c3c5f3405380a6034a037c06d005206740d1816d068d00a6085802880db045c5f587050e06022457d4053805e00f400084a11baa226c4538a4d14f6014418789ed121626ec1808bef01ca0e840d1849106e6067403e89ef02e205a404e8bcd00b62bea028ca61000100f60ec80011e9e0c342c9802f03b2242c01e843b019a12c42f8819918ae03d409c83c717f214840df89ef0766049c1eb8053028500f6485802f05ce0b540288079007a028c4f7403d8bb21274037803c80a3242c000802f05ce12842ad85c7076202ac4f7807900a22fbc07a87c30f821e3c5218353113a39640d581bf063a31140ae806c815700bc03c80a388e602fa03cc02f000227b4530405188aa1274028406f886e27e2028c3a106e629a42a9855700a2362a020c1550081013e0278bd08083000402086e5015a12844f084f300f2187c38588a5108a255c4f0890b0c3e1c2c45288451a2e13cc450881d01d6228c40b885311c626945358755198601bc155868480f302b448589e111c6269402084a114d6028c1bf8078814701044f084f3094202b44858f4b0002238c4d283530dca12645358abb1cba18643158819104629ec1ab80ab043e15f466e80b880f313cc2508f4b00021b9403c821f0b0e15fc3858a3f113622843bd883f1ed620741f8873503ae2a7203cc00109422f1430c857b06aa13cc2508f4b00021b941c28079043e161c385889b05da3dac1fc407989e62fec545877b107e1d145a4406f80de2aec72e8583162901be2c2858117890106000834d01a60c3c000834d01a600bc17180ad0942278450c890b008209642c9806f0b96046c07e816104321d22037c9bb0bbe00041a680d304b2164c4f080ad1216238c4d284a101fa18344f783ad00de13d41a980f71e9601e410f81650eaa03bc32f80a282cb0734411881d0e9e21044a8814b03a2047c7af40ef800222a428584a1043e13d47a580fd005e327c3aa80ef17c62aa435a80a308ca1db43d5835504d101e627a81cd01fa0c0c54587c30ef620fc52b89510a8601e464f406f815a242c4f08001069a034c12c859311c612844d2860d13de043c037889c82af05c45e3410f86a60002037c571005e0cdc17186fb02c208c41dd887c80832784056890b1432238c4d280010942055c2c985c50cc201bc1bf842515ca03f41808d0f14f60102037c0011432055c2c9834d01a602b4485806f13c103ce04e8271063901be00086610942171447189a5005e0b8c07e806f0432089c10f8161039a13d40878c9f08de330c55480f310ca29343a78877067d043e2e2855b1032208c40f881d149a1d3c40b88411446043a0b0c33708ce3a7438d4157805e00041a68c1b01a502b606b8000811f0c3c4dd407b84c6) (ReplayFast.packedGroup 6 0x2cc1d7407b80f6036644e804f01a30d0c4c1407b803601ea063c4b507b501ee174822d046a04e41568283122201ec0f28370817709442a940b39f8a26aa027c30d0001006e00d89a90dca0dbc1b68f3d06321eec30882ff043208ba000c001005f0c3c00a4007816a044c4e04001934a000401782e91432297c6a58007007e0572026ca5f06721c6a003c02f05d2000450c800714ce08b411a8139008a09e46a5815d1aea0ce4026811515c2004c264404d81c20364335842915c1011611682350272115c605815d044d001e02082770446057422b8b75000e09e201cc2f903c100be00d8a5f1e9e07bc38d400b823604fa000c9a50e0e002c000801b0432242c17f80c30f76079c525830b04760ba408b810f044a302c14383ae803f013c2c9401580060052005c3130016000400d8223046a11dc017400b8002006c174822d046a01ec002c2e5007d0006189801b05d208b400082190016039401c8007060628dc45082ad022e00a460581cf046a1b3450980050069002e10c890b05d208b415682ff146e228400582fd039e27bc50985d9000a0bcc00f8035071a0112005c2ad0432242c174822d001608d409c8281022e1164060801f1426106c634889d0dc63cfa00fc22d000a0bcc062801e80170bfc3dd882514960ba411685df17da002c4f781270616093411d8a130b7a0e9470d8c688003242c00d822d044626ec0008235045e046430880cd006a02cc02680bb005102ce1748def049a284a026c2231376238c174822d08c208d409c822f0232033401a804d1426029c32c842503ba16dc2fb83e918160ebc063813b09020be444e841b0dd61eb410d8221114222940908a330f322114268876a809b08b411a813905e603140ee80c08003088c4dd890b0582284c00080e5084a238c23083010f761f0c51b8a4b17122114450886f1b6e36cc30a80290fda0f7c44c81ff098a050c44e804d06a20344105830b05661d82000c2c11426088c4dd890b05d208b411a813905c60004148807b1bde00d422b85d701821b344958213009602cc14d40c198160b9457083e7099205bc1c684e28177077417980a68037006c02940a7846a08b411781190c06033432c407b823207cc0c6401b861a286400d86e501760864471890b05fe1f0c3e08a3717121ed445082eb1426081c0fa89bb15ce05d430880c1018a1c4462484cd08ae140c4f7847d0306282c01c811506aa0d5c0538055030a031c548807b051d05d62ec817f16e608b405680b5044e2ae40db82f10502302c3368441031a027429281750aa6237424e819f08e627ba175c6e518d107d610c82ff146e22842ec8687045a2d4c42886110c6202b40fa83a106a612f444e41f5816a28dc45087bb11521b941168db706a6199c44e850f03ea27bc4d58007112d081e6f082768177006c372890b01762fbc51b88a1123e081c6f28a12840f2fbc51b88a10f862e243dd8a4b040e1844388822d0bb209a4178826d05d627bc24e884885d7049c4db81828177006c111822d017608d409c822f0232033432c860303ba0dc41a9889d02da0be41958df4817708b42ec8119016a09a411182f105d6091412e804b017602cc53082ed865605c40a442eb845a176408c80b504d20dc4530810b8656232a00dca19055a242c00d8bef146e22845a986110531006e111801b0216003c11a82e303e60baa085c223045a08d409c810b10f90bae11a81dd1256244c1fb410b82160a0c11a81f3031a0b8c11681390bae05bc0ce81e303e2012c04e824704b9024e04e83dd00890006049800085bb25ec00042db86ea000216cc3fb0001004600883d2803f007c00040e781ce0002002c00500010b565bb800083db07b400042d186b20002167ce630001000e00180008593219c00042c7986e0002160c323000100ce01980008243004409040218042000215fc4af00010ab663c8000818b031400042ab926e0002154ceed00010a8e00883288543167400040bd817a000214cc973000108de11b8000852331dc000428b99120002143c53900010a1671680008507247400042819dde000213ecc63000109ee1c7800084f3276400042778ba2000213ac75f000109b649e800084d72cc40004269967200020eac1d50001099e008873284c70f04000425793ba0002129caa50001090e4ef800084831a840004239916a000211ac5d3000108ce4938000845f24fc000422d8ad20002114c8cf0001089e4458000819f033c0004225920e0002111c8890001087e74b8000843b24bc0004207918a0002100cf2f000107d63b180008387070c000407f80fe00020f9c89f0001076e481800083b3307400041c5986a00020ddcfa5000106d67d080008357292400041a396c600020c6cebf000105de397800082e709d400041699c5e00020b2cd9f0001058657e800082bb3654000415596da00020a2cc290001050e008856682832d2c000413b91aa000209ccb71000104ae5658000825318f4000411b8c76000208cc59f0001045e1168000821f08d400040fd8bc6000207bc397000103be008838a81d7194400040d78c9a0002066c399000103062cb8000816b0e7c00040ad8b320002048c59b0001023e2d0800080ef168c000406d8ada000202dc56b000101463228000809f179400040478c820002020c393000100f62f58000805f)) (q (ReplayFast.packedGroup 6 0x20fc22581230f1e07441a9806280830134012403b8b26083c01240338082009401e803b0b2605dc00089ef12161044019403b94be011c57180ad032a00ea012c30f14320c34012405980ea03cc1274025804a0164485807193c214044a989e0804b009402c84b1050e087c363845904860452012c30f061a0164012890b00bb25044f74025804a2862013c44b004e11bc038807300ba1fa4077406383f232ca012c05909f60ed40bb8db511c6242c4f081cd1ab20c040ef8bf70d66113422587c3146e3614012878f1142048c01382af031203bc05087eb0fde1e14553816680b30c3c18680591432242c05f80631426189c01989e1168a28dc4508b53057a05ec0fd406387420b4421d8199018a1554290806303f50166186805880ff12e407d821e80f70bd40cb809c80b33d8c02c40638216018c08b810f07cd018e0b8810b07d600f4195807b01360f9c20c806304ba084418e407b82e21c141f5803d065601b410b82f708f20bbc5aa82110649016e195807a80b300cc4f0403b8d761b04364805b1a09005613d8041002900ce13d80290082095c23e84590501005612b847d021e302a000c001002a0c3c000402d81ee08c408c4011835a30c2002c0f7046201da000c01101620004116802d0066001406840338076004402c846c805b00ec00880590126299a008c059007601fc5098011130600044f08a19015200ec00089e10022260c016890b07fe286402c807f14260ba44d288e30686227413980b90c4e0b3402187df10f20d241af834b0f2600cc04f808d1c0d02e61e580b88153238c015401194320c3400089e10076016403f8a13121600442808bef03be273c51b83790d66228438886110c4e0a82008c0111216000402c803b13c20e8415e889d015227bc15b82350aaa036401a840501ad036602c803b02f9035e000822d03b2100c05640119216016401d822d0bbe0044256817b1f9e1f22008c5df076a0004535890b13c2016417488e3045a27bc0c38449024e092427e8b8f00220e941d585bd0fe208ec3f488e10f8e008c077400580b200ec174800481a3057406c40599e9e0164067c5e714c102de08e814680b302dc50c80590dca3d3c50c830d0002278448580cf0c4e3cdc38640cf85520a6205bca190dca3d3c06780b714c1033e02c800113c228647a7862716a6229c53d8b4507d902de00089e113da1264059829880b33d3c05b82350076284c178802115f6031402c40b79e9e298450c800113c21c14186890b168a1f0c52b80b70d7e1b644f788e7009d02de50c80b70076284c13682350002278411681e505020c3408c890b06f210240ef82ec816f284c178803b046a00044f0843b13fa27c4062890b17c204dc28384c713dd02c652f80d70e2d024e1748a5f046a00cc0678b7301260ba452f83f5041209446b3409394be0cb4169836480ff08b417985d9012610ec03f81d504b5011602880448127024c11682f304ea0982049c2e9045a0bcc15c408d8cb6024a033c32b016500ee033800113c2023427a8101026a057401d800100260852046c0b7007600cc11a808d05d2019c000822d0666044c0ae817103ca01341408a67043a06ac0458409021a066a046c08d0002278408084f50076019c09a815d042a08b412180b1024215c406f887c811b023405bc89d00ce0134068408d8002278404684f500ce038460289ee811b019c199823900760ba411682ab0066090c0268a670116044c0ae80b7011904d611a822f165208a2090c6d908b609e201dca611e9e0c3401d411394be1c7201dc113137600040338f4f04b2284c4f0890b145a0cb452f80010e3a057408581c102e20a04468821d007610240d0411394c23d3c03380e107da27bc287800113c211242ef83b511c6061c12484a7024e13c45c78779107a0d541ab881b19220042070c22d04861b642b882db01c221f2033ca190242260c00089e1005a3d3c17484f3134a238c116806713763cd409a80430fbe1f2441f834b069204e46fb8a130eca0bcc2ec81130eee31442db41358002278450c8121130613cc3c4810101ca3d3c00089e1005a242c019808b01563baa033c121130600044f0802d121628647a78067026a0b644f74135800227844d288e30086209c3ef85df045a04e45098135028a00d209cc4f30f120d241a58a1114062734450821b0ec22074597413585d208b417985b7074a0a2466640678242260c7a7800113c200b44858a1909e62694471803305b227bc2248e350f123cd404580e5020602ac44e80670f7e081413340ab879602aa090ca19000227845f28efc82270ba411682f30bd902de11a8a5f045a07940b888d112de05240ce8117048a02dc0a940f38fde03ba019c2e9068a00ca070c2f904f10236046809d02d6052206cc23503b102ce0b8829500f707c40f180f2809f0cac0e0404582821024152401b892e037c09a400180020c4402780d900360574174807b14be08b411a8045045e08a413c8281031a0be405940d9809e0ba400d845704f2000407088d101b1013e0278f4e81c3044416740b3878a183c1168235044e09fa053c0bb03d901ee155801a8067091c119401b81b201ec00d80b304e60ba41168235027200cc05383c5022e302c36688d105f206341f08659015902ce13982e905e61764019c22d0b6e000401981391276) (ReplayFast.packedGroup 6 0x29f41dc804e804b242c010801b0032001c000800b13760ec414989ef074e030c5f787bb104a382412584888043000400d86871216001c00c800b13760ec41ad8057113a00844f08a6b168a1c543e189ef17120adc14b835102fa0f8c36182b10ce2126c15380b680430004003801900ae227400589bb0036172448589a511c60ec41ad8293018627bc6e3823f00420c046c287c3034e009a010c0011b8e08f41d380f901d2008439c87790fee10c4553401b800e284c0428a191216006c01280710002001c0428a1917de1eec52580190016238c1d8829313de0bc40264025800e284c48580190742015c01281fb056e05f401a84370aa90096000801900ae2274003801b1216002c4dd83b106b60a4c06189ef074e009418087c306a20d3c013cb89028d009600f890b0186284c0428a19134a238c01087bb11360bfc10c821b038a25d40258a31099a2c7a010c001104a14341a88487091208f4227844512ea20ea00dc0071426010400cc30d0032033c50c40198002242c00589bb134a001c1d88019037e0e845f780f500421eec3e18a950b2629345c489ef003600944f081df139e052c6c286b507860ee418485b0804b127406a8492803714842a680c505910066485800b1376269400380190042006c535835300be2274024806705510086000866117de00a474787ba8037000400589bb0b921984485801b13de049c70485151136379417185d700c5006e005849d004e0b8c2eb801a80331b94485800b13762694471859300de2fbc07a87bb0f8628dc5c48a57114200844f7801913c2077c56a8831082e00941bc837b03b618741aa8a848033164c00f801914c10086000882501ea0e9c0938c0d0a1a121c20b802506aa015411e84511665006600382f10042002c22a849d18e2155c0da85531d4a045422081b30a52072c4ce801880df164c178800704de2982031c9a508c201bc44e861504bd017e52d8de4805300043728bef0f7628dc45488a1199206bc014405b896a029a02bc0070579013e15b817d01ea1b0c654404d8e0e0d6c09384730616067c18a8bca8083014400f81c3017a0ab4220807b07ba0fd4360809080532c2c30a86250a35009e00086610dca189c0208b53083a226c2a888a9199500960e48cfa803700041d8849d08aa0b5475281a902e604fc29084d50d7206ca009c11704d1001e186800b13760d6c485800700f201340d881cd0bce2274000890b134a238c1808d8517ea1eec08f805700aa2a9c39c830904360992003c0131432002c4dd890b084a10fc00080131432002c4dd890b0b922694471801b004a00a43ff89ef052e001c44e87ad14b2009a014ca191216269447188a50f8636cc30a83011b46069444c400780020cac1398a1912162f944f0800b137617244d288e30ffe383413e8039000e21f2012c001001626ec48580130b922694471801b0762009444e804f0ffe062c014404f94321bac48589a511c61f5445287c306a236cc30a8db70602368c17f880b12ea1e3410181628053000450c890b084a17244d288e3108a1ffc0148a3711420d446d986151b6e1fb441a89f503ae06e2014c0011432242c5f288e3134a17243ff8e0d13de21145c486eb0602368c17f80f9027a099c105823d0ac60c2c3e48a510ede36dc19d40258bae006c139802501660aa2012c5d710060b8c15682a50102020c16e8371011d004e02e830d0002284c485800b003628641d8802509f603d40e68bef152a36143e189ef023a211414b801f05e2004c06286a905920bec20e8afb0a82100c28381650935009650c801b1426009400582f1031e00a444e404b818a063403b40298dd6007c509890b13762f940438029004e28dc450870d0c221aa413189c105f60634060806d022e0242013c6eb134a238c17f83011b46088410d89751e8220ec1c088a7114a1d3c4228351154e109c0eb820b024e27d2012c5d7003e0094025401b9df6000402d800b1376009c02f890b08c228b419c84cb150627bc52f83b10e3a057422d8353113a013c35f801a80bf016c02ec15514250126024809480b70c347b180268097002c2c982f100750116036822b0121009e18680270016011447189a5121626ec0238079000217242128661039a03d41808d8517ea1eec3e187c10246015c4548845102e142c5108b3b0cc630ba023c1550b2501160138a5f00160ce44f08125000e05741a981571139009e01389e080770ab42c9801f0089009e186802680670e9c1514027804e00cc0008661001628644dd86e5084a172402085d7007501063138a9880772984171806f055a017c02d81911931009e01380339432242c07a848e804f007c2c98a190dca00a41a9889d0656009a014c0e500520c040368117146e29cc04840278016001c4e08897019a009c57d82c71a120a0402f82e0804f08040e0402580020bc400585d700a2076c15682a5016a0a7403e868100960972005c30f061a00940138c4d065a2274026800b13c21e041da82b513de0d4c2168024801700940588a5f04d612c40058716804f0094026803b1216278427a8187004a00cc026803b00f20ed424089e109ea242c0e680f50602360c6c287c3107e300c5fb81230f1e295c013403b804a0134485817700b900ce019803b11c6242c4f08a6b008213d40e68f311b063cd46018d850f86))) (q (q (ReplayFast.packedGroup 6 0x1f7c3e483490002086417f87c3146e295c450805901650006008801b005e039c01a8053134a238c0e28afb0002097416182df12fe0d7c045816b076e071c0de8735023a01741854001803600041a1889d02e20c9c364824311a1005e029805700a20ab40ed82e702560de4000809b09b60a72006c01b00ae00bc4d288e31b060c043ef8a3700d222841bc8db70e1e1c4c0ed86e70c622c42002c481003e00bc5098057134a238c00281ff002e26ec006808500f60b9c009804d004a099c1e58aec802f001408b8011003600bc073803500da0a5c04880c508b609f47754005802e006c008848100ce014c02b802f134a238c0028219055a0a0417f87bf00b6117451b889d00960b2c01c82f90326038a00bc011052e120401780371376003402882ad03b60b9c00a809506e20a7c040800100aa0972006c01b00ae00bc042804d00f6269447180430f9220fc1a583491bee1d943b087770e6a0174006401580a2076c1738016800b0044240806700a60a5c01789a511c607140738afb08b60e3403a849510fa017c030800512fe010c12e87c900dd002e00580148027004c01d405980b20052001c0b90005022e0458002816f07a400140a5814a000a05aca11002902ce5dd8014815f0ffc0014007800e0cf2015c02b002902b65d880148087010c00a40a984aa0052053cd810029028660880028137309c00a40998b5e005204ac0130811024e2548002811f3cc400a408d897e000a000c6810001021e3388000810b1e2400a408388be0002040c20d00050036006812c80ff0034241800080fb0034206407b9e6a005203cc0011f02005203bc00d0f2501d661d800280e7004c0b4407198de0052037c991000501ae00a8a7d000101a63a3801480cf2adc00140658ac60002031c44900290186099800280bf053c001405d847a000202dc1310005015e279801480ab0564001405380d2000a027c0f10029013608180148097056c00140498b6a0002022c5a7000100de1d8800080670e9c00040298b920002013c5010029009608080148047004c0ed806b038500760018001087612fc5b3854f056e0eca002c05101fa001200bc00300020ab4030803707b2097200ac08700270054003800300a6004c00b4015800e000c0178983134a238c50c801501ca03ec0148015000e000c0178a130026014c088810905ba3ab425a801f050209a404882510176153c60881510d4a0afa00ac003002612d453680070006004c0178983002a0d0c44e828d096a0a0400e81bb0002001c00186cb0d8e014c009824107620a4c25a82171822008c0128573131a037471940258006004c14684b5031a11fa011c0030d8e004c1468091011e3d4c0c6401d8006001c00984b5005e026416a81a303022bec0fe887c802b001c0018001005e260c50c8015134a238c0298013096a009422c8099050a05341d889bb146e217c01182930b920bfc00e89ee804b001c0018013051a00bc15484b5004e260c00a805310fa07fc01180c71dd5008e003802f130628644d288e3029a00a451b80ff01da099c17f40158006004c0178a13096a007c00a8a6d0501005e0f680b108ae000c009808503da016c12881f704a500560018013051a12d41638269031a34c2009c0030002001c0178983002a074c0118045059a004c50c8a5f134a118412089bb0792172421287e10fc61f943fd8817108a1a6c616815f0cba184431484e90e3a201419e87ef0066001c0018053005e11844f78e0d16360a5c13e401580060004011802f0026118407d80151376286400b89ef074e01144d288e3004a001c00180fb005e260c1668a5f06be0d0c0df889d06661c740ce817102b9009600687dd0fbe20945178024808b001c01780131432260c020c28b1dd5008e017801300ba2862009c003000e004c4c188e3134a008c07280fb00530efc1804023800e00040018983134a238c0098461048226ec0148001074e17241a48425182a0d2c020889b114e22844128a4d0fce29ec3fd89cd06020bfc6cb87610192008c05787348083000421285c90c2a36cc5608805155e1fbc3f087fb054500ce00084250065004e001801301ca03ec088810905ba001c4c18a13134a238c00f82810602024451b82cb00a100a6001848d13dd004e2c980290082004c0e988e3134a007c1658a3706020bfc07f80ed0432086c7a082c71466012c2668b1f057629940d782c48027000c000800d00520104008859308c201fc47189a51376007c00989ef074e011444d88a7104a29ec012c2ff004a0c02022cb97001a214460a889916221dcc3ee87df104a28bc17f83010442032408240138002000c03f83b1052e115425181a3041a2b8423d82dd00260dc2020c001000600a4008859300a2007c17381db055a0d0c02280cd016a0b1c048889d10fa00d402586c9025e05e419382710d020274032825c8053001c4c14027816a34c411b400d801a006a012c0c91e8d000e003801b00060c4a00dc00701a500661e584c504e604a408380ca8023014c003c30f000d002e22481011e62300c3dd84ed09fe20945e9800a800f0c34003400b80223332003c0011216001c00c800b137600944f0801b1432297c38a802182fa27ba00dc0011216002c4dd802513c2008400d80070032238c1d881df0a023c944e781871e6a21743bd844b052e) (ReplayFast.packedGroup 4 0x227400182cd0c4e010c01887df0f9221e410c834906be0d2c03e807700fe1a6404f8029008a26ec1858053011a047402580a500da085c04e83dd0801000e0088273015e000a002c02f1426000400f8005005e28640068025011e009c038400d8036004401788e3134a010c4138a13003a26ec00f800d13de01e42838343113a09cc00983f5001e045c0394013802209cc1fa83e300261afc5ca828102da0c9a009c01104e60fd41f186bf02c22e540628171064d003600880af01260adc2a94005802a008a000c001003600bc50c80170026238c0158057001a00244dd889d00521094002807b13de00cc60a806b0131005e00d802f134a238c432885d0fce2944054400580220f2c13982ad052e00641fa8005071203ac04482d70549004e00d802f134a238c02180b50fbe229c4e6834b069229ec056873e801b004401e802f0012227426280a5015602dc36482f9005a21f2004c343003500160088297006a002457d4001805e28640178a13003e0034072800513de000400d801100c600bc509800d004a013402b89a511c626ec019834b0026010c42e8827107e0d242438df701461d0c032805d10ea221402486e70cd1004e02b81db05ce004c1bc83cb01362272000c01b005e27bc031800d009e00940268057134a238c1da80170086)) (q (ReplayFast.packedGroup 2 0x44001802f001a26ec01480010012036c04787bb149a26940198083001500360178001001200440468a5f0e2e057401f82510d761af42a984e3048602840bc88ab0502085a004c01b0006001416680a7000200240f54005803601040004003808e000600d8011005e26944718a190002001401580af0686) (ReplayFast.packedGroup 1 0x8802f0002297c00186870012313405880050016001c057871702ba046c12880bb0aaa023420a8097010e0f8a005c0110002002452f802f0042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2485736 : (runProg 6 (evenMask 217) (s2485736,get4 s2485736 0) p2485736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h27 h30 h31 h44 h58 h59 h60 h64 h84 h92 h110 h122 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2485736 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3660,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z4153,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u37 Z1915 37),Z2722⟩,⟨⟨Z289,Z3831,Z289,Z289⟩,(R Z1072 u69 69),Z2170,Z2855⟩,⟨⟨(R u26 Z459 26),Z3952,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2348,(R u121 Z3144 121)⟩,⟨⟨Z652,Z4075,Z652,Z652⟩,Z1727,Z2553,Z3437⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u26 Z881 26),Z2023,Z2765⟩,⟨⟨(R u7 Z335 7),Z3876,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1126,Z2252,Z2889⟩,⟨⟨Z497,Z3971,Z497,Z497⟩,(R Z1496 u95 95),Z2409,Z3211⟩,⟨⟨(R Z703 u110 110),Z4095,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1760,(R Z2592 u122 122),Z3498⟩⟩,⟨⟨⟨Z88,Z3760,Z88,Z88⟩,(R Z940 u20 20),Z2057,Z2790⟩,⟨⟨(R u71 Z369 71),Z3910,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1177 u95 95),Z2268,(R u121 Z2939 121)⟩,⟨⟨Z557,Z4010,Z557,Z557⟩,(R Z1552 u90 90),(R Z2457 u44 44),Z3327⟩,⟨⟨Z759,Z4114,Z759,Z759⟩,Z1831,Z2646,Z3568⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3789,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1024,Z2117,Z2811⟩,⟨⟨(R u65 Z430 65),Z3932,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1217,(R u101 Z2317 101),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z609,Z4059,Z609,Z609⟩,(R u92 Z1644 92),(R u57 Z2499 57),Z3384⟩,⟨⟨Z785,(R Z4137 u60 60),Z785,Z785⟩,(R u101 Z1890 101),Z2684,Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3668,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u1 Z830 1),Z4157,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u101 Z1938 101),(R u101 Z2736 101)⟩,⟨⟨Z293,Z3837,Z293,Z293⟩,(R Z1097 u30 30),(R (R Z2195 u44 44) u59 59),Z2865⟩,⟨⟨Z470,Z3956,Z470,Z470⟩,(R u31 (R u27 Z1358 27) 31),Z2383,Z3166⟩,⟨⟨(R Z675 u30 30),Z4079,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1734,(R Z2562 u58 58),Z3445⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z887 u20 20),Z2030,Z2769⟩,⟨⟨(R u7 Z340 7),Z3880,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),Z2256,(R Z2907 u128 128)⟩,⟨⟨(R u27 Z509 27),Z3975,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1528,Z2415,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4099,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z1787,Z2610,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3764,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z969 u91 91),(R u57 Z2067 57),Z2794⟩,⟨⟨(R u1 Z389 1),Z3916,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1191,Z2274,(R u121 Z2943 121)⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4014 u60 60),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R u31 (R u27 Z1558 27) 31),(R (R Z2461 u44 44) u64 64),Z3335⟩,⟨⟨Z769,Z4124,Z769,Z769⟩,(R Z1842 u44 44),Z2653,Z3574⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3805,(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1044 u5 5),(R (R Z2140 u44 44) u58 58),Z2830⟩,⟨⟨(R u26 Z443 26),Z3936,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1222,Z2333,(R u57 Z3111 57)⟩,⟨⟨Z628,Z4063,Z628,Z628⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2516 121),Z3390⟩,⟨⟨Z794,Z4141,Z794,Z794⟩,(R u101 Z1899 101),(R u84 Z2688 84),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),Z4161,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u37 (R u7 Z1973 7) 37),Z2753⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3854,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1102 u30 30),Z2217,Z2878⟩,⟨⟨Z481,Z3961,Z481,Z481⟩,(R u92 (R u84 Z1440 84) 92),Z2389,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z680,Z4086,Z680,Z680⟩,Z1750,(R Z2567 u58 58),Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z902 84),Z2035,Z2773⟩,⟨⟨(R u7 Z344 7),Z3895,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),Z2260,(R u57 Z2923 57)⟩,⟨⟨Z523,Z3979,Z523,Z523⟩,Z1535,Z2427,(R Z3263 u95 95)⟩,⟨⟨(R u71 Z733 71),Z4105,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1814,(R Z2618 u59 59),Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3776,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u84 Z1005 84) 92),(R u57 Z2080 57),Z2798⟩,⟨⟨(R u1 Z402 1),Z3922,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1202,(R u37 Z2281 37),(R u121 Z3027 121)⟩,⟨⟨Z583,Z4051,Z583,Z583⟩,(R u31 (R u27 Z1565 27) 31),(R Z2483 u110 110),Z3351⟩,⟨⟨Z773,Z4129,Z773,Z773⟩,Z1865,Z2676,Z3579⟩⟩,⟨⟨⟨Z264,Z3823,Z264,Z264⟩,Z1051,Z2145,Z2837⟩,⟨⟨(R u26 Z450 26),Z3941,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u84 Z1226 84),Z2340,(R u57 Z3124 57)⟩,⟨⟨Z635,Z4067,Z635,Z635⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2529 121),Z3412⟩,⟨⟨Z798,Z4145,Z798,Z798⟩,(R u37 Z1906 37),(R u84 Z2692 84),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R Z4165 u60 60),Z864,Z864⟩,(R u101 (R u71 Z1999 71) 101),Z2758⟩,⟨⟨(R u71 Z327 71),Z3870,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1120,Z2221,(R Z2883 u64 64)⟩,⟨⟨(R Z490 u90 90),Z3967,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1479,Z2401,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z699,Z4090,Z699,Z699⟩,Z1755,(R Z2588 u122 122),Z3477⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z915 u90 90),Z2053,Z2783⟩,⟨⟨(R u71 Z364 71),Z3901,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1165 71),Z2264,(R u121 Z2935 121)⟩,⟨⟨(R Z545 u91 91),Z4005,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1542,Z2439,Z3322⟩,⟨⟨(R u71 Z746 71),Z4110,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1822,Z2642,Z3545⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3783,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u92 (R u84 Z1014 84) 92),(R u121 Z2100 121),Z2803⟩,⟨⟨(R u65 Z421 65),Z3926,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1210,(R u37 Z2291 37),(R u121 Z3039 121)⟩,⟨⟨(R u92 Z592 92),Z4055,(R u92 Z592 92),(R u92 Z592 92)⟩,(R u31 Z1577 31),Z2488,Z3372⟩,⟨⟨Z777,Z4133,Z777,Z777⟩,Z1870,(R u84 Z2680 84),Z3612⟩⟩,⟨⟨⟨Z284,Z3827,Z284,Z284⟩,Z1060,(R (R Z2166 u110 110) u122 122),Z2845⟩,⟨⟨(R u26 Z454 26),Z3947,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u121 Z1280 121),Z2344,(R u121 Z3137 121)⟩,⟨⟨Z644,Z4071,Z644,Z644⟩,Z1712,Z2544,Z3432⟩,⟨⟨Z803,Z4149,Z803,Z803⟩,(R u37 Z1911 37),(R u37 Z2710 37),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3663,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z817 1),Z4154,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u101 Z1932 101),(R u101 Z2729 101)⟩,⟨⟨Z290,Z3832,Z290,Z290⟩,(R Z1075 u69 69),(R (R Z2191 u44 44) u59 59),Z2856⟩,⟨⟨(R u26 Z460 26),Z3953,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2349,(R u121 Z3149 121)⟩,⟨⟨Z665,(R Z4076 u60 60),Z665,Z665⟩,Z1728,Z2554,Z3439⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z882 26),Z2025,Z2766⟩,⟨⟨(R u7 Z336 7),Z3877,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1127,Z2253,Z2897⟩,⟨⟨(R u27 Z499 27),Z3972,(R u27 Z499 27),(R u27 Z499 27)⟩,(R Z1497 u95 95),Z2411,(R u31 Z3231 31)⟩,⟨⟨(R Z704 u110 110),Z4096,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1761,(R Z2593 u122 122),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3761,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z944 84),Z2059,Z2791⟩,⟨⟨(R u71 Z370 71),Z3912,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,Z2269,(R u121 Z2940 121)⟩,⟨⟨(R Z568 u44 44),Z4011,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u31 (R u27 Z1554 27) 31),(R (R Z2458 u44 44) u64 64),Z3328⟩,⟨⟨Z764,Z4115,Z764,Z764⟩,Z1834,Z2647,Z3569⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3791,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1027,Z2124,Z2813⟩,⟨⟨Z436,(R Z3933 u60 60),Z436,Z436⟩,(R u84 Z1219 84),(R Z2325 u110 110),Z3105⟩,⟨⟨(R Z621 u5 5),Z4060,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 Z1649 92),(R u57 Z2503 57),Z3385⟩,⟨⟨Z787,Z4138,Z787,Z787⟩,(R u101 Z1891 101),Z2685,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z833 u25 25),Z4158,(R Z833 u25 25),(R Z833 u25 25)⟩,(R u101 Z1941 101),(R u101 Z2742 101)⟩,⟨⟨(R Z295 u69 69),Z3839,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1098 u30 30),(R Z2196 u59 59),Z2866⟩,⟨⟨Z473,(R Z3957 u60 60),Z473,Z473⟩,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),Z2385,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z676 u30 30),Z4080,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1735,(R Z2563 u58 58),Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3721,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z891 84),Z2031,Z2770⟩,⟨⟨(R u7 Z341 7),Z3881,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u31 (R u7 Z1137 7) 31),Z2257,(R Z2909 u128 128)⟩,⟨⟨(R u27 Z512 27),Z3976,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1529,Z2418,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4100,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,Z1788,Z2613,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3773,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u84 Z998 84) 92),(R u57 Z2070 57),Z2795⟩,⟨⟨(R u1 Z392 1),Z3919,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,Z2275,(R u121 Z2944 121)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4015,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u31 (R u27 Z1559 27) 31),Z2466,Z3337⟩,⟨⟨Z770,(R Z4126 u60 60),Z770,Z770⟩,(R Z1843 u44 44),Z2659,Z3575⟩⟩,⟨⟨⟨Z189,Z3816,Z189,Z189⟩,(R Z1046 u5 5),(R (R Z2141 u44 44) u58 58),Z2832⟩,⟨⟨Z444,Z3937,Z444,Z444⟩,Z1223,Z2335,(R u57 Z3112 57)⟩,⟨⟨Z629,Z4064,Z629,Z629⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2519 121),Z3401⟩,⟨⟨Z795,Z4142,Z795,Z795⟩,(R u101 Z1901 101),(R u84 Z2689 84),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z854 65),(R Z4162 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u37 (R u7 Z1974 7) 37),Z2754⟩,⟨⟨(R u71 Z319 71),Z3861,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1104,Z2218,(R Z2880 u64 64)⟩,⟨⟨Z484,Z3964,Z484,Z484⟩,(R u92 (R (R Z1443 u90 90) u91 91) 92),Z2392,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z681,Z4087,Z681,Z681⟩,Z1752,Z2574,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3746,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z903 84),Z2048,Z2776⟩,⟨⟨(R u71 Z361 71),Z3896,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u31 (R u7 Z1146 7) 31),Z2261,(R u57 Z2924 57)⟩,⟨⟨Z526,Z4001,Z526,Z526⟩,Z1536,Z2430,Z3317⟩,⟨⟨(R u71 Z736 71),Z4106,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1817,(R Z2619 u59 59),Z3530⟩⟩,⟨⟨⟨Z141,Z3778,Z141,Z141⟩,(R u92 (R u84 Z1010 84) 92),Z2086,Z2799⟩,⟨⟨(R Z410 u25 25),Z3923,(R Z410 u25 25),(R Z410 u25 25)⟩,(R Z1203 u20 20),(R u37 Z2285 37),(R u121 Z3028 121)⟩,⟨⟨(R u92 Z586 92),Z4052,(R u92 Z586 92),(R u92 Z586 92)⟩,(R u31 (R u27 Z1566 27) 31),(R (R Z2484 u110 110) u128 128),Z3352⟩,⟨⟨Z774,Z4130,Z774,Z774⟩,Z1867,(R u84 Z2677 84),Z3589⟩⟩,⟨⟨⟨Z267,Z3824,Z267,Z267⟩,Z1054,Z2152,Z2839⟩,⟨⟨Z451,Z3944,Z451,Z451⟩,(R u84 Z1227 84),Z2341,Z3129⟩,⟨⟨Z637,Z4068,Z637,Z637⟩,(R u101 (R u65 Z1698 65) 101),(R u121 Z2532 121),Z3415⟩,⟨⟨Z799,Z4146,Z799,Z799⟩,(R u37 Z1907 37),(R u84 Z2693 84),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z869 26),(R Z4166 u60 60),(R u26 Z869 26),(R u26 Z869 26)⟩,(R u101 (R u71 Z2000 71) 101),Z2760⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1123,Z2222,(R Z2884 u64 64)⟩,⟨⟨(R Z492 u90 90),Z3968,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1490,Z2404,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z700 u110 110),Z4091,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1756,(R Z2589 u122 122),Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,Z2054,Z2784⟩,⟨⟨(R u71 Z365 71),Z3907,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1167 71),Z2265,(R u121 Z2936 121)⟩,⟨⟨Z546,Z4006,Z546,Z546⟩,Z1546,Z2444,Z3323⟩,⟨⟨(R u71 Z749 71),(R Z4111 u60 60),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1825,Z2643,Z3563⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3784,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u92 (R u84 Z1016 84) 92),(R u121 Z2102 121),Z2806⟩,⟨⟨(R u65 Z422 65),Z3928,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1212,(R u37 Z2294 37),(R u92 Z3087 92)⟩,⟨⟨Z594,Z4056,Z594,Z594⟩,Z1606,(R u57 Z2490 57),Z3373⟩,⟨⟨Z778,Z4134,Z778,Z778⟩,(R u37 Z1875 37),Z2681,Z3613⟩⟩,⟨⟨⟨Z285,Z3828,Z285,Z285⟩,Z1064,(R Z2167 u122 122),Z2847⟩,⟨⟨Z455,Z3948,Z455,Z455⟩,(R (R Z1282 u90 90) u91 91),Z2345,(R u121 Z3138 121)⟩,⟨⟨(R Z646 u69 69),Z4072,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1723,Z2547,Z3433⟩,⟨⟨Z804,(R Z4150 u60 60),Z804,Z804⟩,(R u37 Z1912 37),(R u37 Z2712 37),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z821 1),(R Z4155 u60 60),(R u1 Z821 1),(R u1 Z821 1)⟩,(R u101 Z1934 101),(R u101 Z2732 101)⟩,⟨⟨Z291,Z3833,Z291,Z291⟩,Z1076,(R (R Z2193 u44 44) u59 59),Z2858⟩,⟨⟨Z462,Z3954,Z462,Z462⟩,(R (R (R u26 (R Z1313 u25 25) 26) u30 30) u58 58),Z2351,(R u121 Z3150 121)⟩,⟨⟨Z667,Z4077,Z667,Z667⟩,Z1729,Z2557,Z3441⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,Z883,Z2028,Z2767⟩,⟨⟨(R u7 Z337 7),Z3878,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1128,Z2254,Z2901⟩,⟨⟨Z500,Z3973,Z500,Z500⟩,Z1498,Z2412,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z705,(R Z4097 u60 60),Z705,Z705⟩,Z1765,Z2594,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z947 84),Z2060,Z2792⟩,⟨⟨Z386,Z3913,Z386,Z386⟩,Z1184,Z2271,(R u121 Z2941 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4012,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u31 Z1555 31),(R Z2459 u64 64),Z3331⟩,⟨⟨Z765,Z4116,Z765,Z765⟩,Z1837,Z2648,Z3570⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3792,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1028,Z2135,Z2815⟩,⟨⟨Z440,(R Z3934 u60 60),Z440,Z440⟩,(R u84 Z1220 84),Z2330,(R u57 Z3106 57)⟩,⟨⟨(R Z623 u5 5),Z4061,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R Z1656 u95 95) u128 128),(R u57 Z2506 57),Z3386⟩,⟨⟨Z788,Z4139,Z788,Z788⟩,(R u101 Z1892 101),(R u84 Z2686 84),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z4159 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2745 101)⟩,⟨⟨(R Z296 u69 69),Z3840,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1100 u30 30),Z2198,Z2869⟩,⟨⟨Z477,Z3958,Z477,Z477⟩,(R u92 (R u84 Z1437 84) 92),Z2386,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z677 u30 30),Z4083,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1737,(R Z2565 u58 58),Z3449⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z894 84),Z2033,Z2771⟩,⟨⟨(R u7 Z342 7),Z3883,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),Z2258,(R Z2910 u128 128)⟩,⟨⟨Z515,(R Z3977 u60 60),Z515,Z515⟩,Z1530,Z2420,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4101,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1799,(R Z2615 u59 59),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3774,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u84 Z1001 84) 92),(R u57 Z2074 57),Z2796⟩,⟨⟨(R u1 Z396 1),Z3920,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1197,Z2276,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z573,Z4016,Z573,Z573⟩,(R u31 (R u27 Z1560 27) 31),Z2470,Z3338⟩,⟨⟨Z771,(R Z4127 u60 60),Z771,Z771⟩,Z1852,Z2674,Z3577⟩⟩,⟨⟨⟨Z247,Z3820,Z247,Z247⟩,(R Z1049 u5 5),(R Z2142 u58 58),Z2833⟩,⟨⟨(R u26 Z446 26),Z3938,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1224,Z2336,(R u57 Z3116 57)⟩,⟨⟨Z631,Z4065,Z631,Z631⟩,(R u37 (R u1 Z1677 1) 37),(R u121 Z2523 121),Z3403⟩,⟨⟨Z796,Z4143,Z796,Z796⟩,(R u101 (R Z1904 u69 69) 101),Z2690,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4163,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u101 (R u71 Z1988 71) 101),Z2755⟩,⟨⟨(R u71 Z320 71),Z3866,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1112,Z2219,(R Z2881 u64 64)⟩,⟨⟨(R Z487 u90 90),Z3965,(R Z487 u90 90),(R Z487 u90 90)⟩,Z1447,Z2394,Z3193⟩,⟨⟨Z684,Z4088,Z684,Z684⟩,Z1753,Z2579,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z906 84),Z2049,Z2780⟩,⟨⟨(R u71 Z362 71),Z3897,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),Z2262,(R u57 Z2926 57)⟩,⟨⟨(R Z540 u91 91),Z4002,(R Z540 u91 91),(R Z540 u91 91)⟩,Z1540,Z2432,Z3319⟩,⟨⟨(R u71 Z740 71),Z4107,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1818,(R Z2620 u59 59),Z3531⟩⟩,⟨⟨⟨Z156,Z3780,Z156,Z156⟩,(R u92 (R u84 Z1011 84) 92),(R u121 Z2093 121),Z2800⟩,⟨⟨(R u65 Z415 65),Z3924,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1205 u20 20),(R u37 Z2287 37),(R u121 Z3036 121)⟩,⟨⟨(R u92 Z588 92),Z4053,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u31 (R u27 Z1571 27) 31),(R (R Z2485 u110 110) u128 128),Z3353⟩,⟨⟨Z775,Z4131,Z775,Z775⟩,Z1868,Z2678,Z3595⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3825,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1056,Z2158,Z2841⟩,⟨⟨(R u26 Z452 26),Z3945,(R u26 Z452 26),(R u26 Z452 26)⟩,Z1228,Z2342,(R u121 Z3132 121)⟩,⟨⟨Z638,Z4069,Z638,Z638⟩,(R u101 (R u65 Z1703 65) 101),Z2537,Z3425⟩,⟨⟨Z800,Z4147,Z800,Z800⟩,(R u37 Z1908 37),Z2694,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3710,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z871,Z4167,Z871,Z871⟩,Z2011,Z2762⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3874,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1124,Z2250,(R Z2885 u64 64)⟩,⟨⟨Z493,Z3969,Z493,Z493⟩,(R Z1494 u95 95),Z2406,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R Z701 u110 110),Z4092,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1757,Z2590,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u27 Z932 27),Z2055,Z2786⟩,⟨⟨(R u71 Z367 71),Z3908,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1171 71),Z2266,(R u121 Z2937 121)⟩,⟨⟨Z547,Z4008,Z547,Z547⟩,(R Z1547 u90 90),Z2450,Z3324⟩,⟨⟨(R Z754 u95 95),Z4112,(R Z754 u95 95),(R Z754 u95 95)⟩,Z1828,Z2644,Z3564⟩⟩,⟨⟨⟨Z178,Z3786,Z178,Z178⟩,(R u84 Z1019 84),(R u121 Z2106 121),Z2807⟩,⟨⟨(R u65 Z424 65),Z3930,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1213 84),(R u37 Z2296 37),(R u92 Z3088 92)⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,(R u31 Z1614 31),(R u57 Z2493 57),Z3375⟩,⟨⟨Z780,Z4135,Z780,Z780⟩,(R u37 Z1876 37),(R u84 Z2682 84),Z3614⟩⟩,⟨⟨⟨Z287,Z3829,Z287,Z287⟩,Z1067,(R (R Z2168 u110 110) u122 122),Z2850⟩,⟨⟨(R u26 Z456 26),Z3949,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R u26 (R Z1309 u25 25) 26) u28 28) u30 30),Z2346,(R u121 Z3142 121)⟩,⟨⟨(R Z647 u69 69),Z4073,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1724,Z2548,Z3434⟩,⟨⟨Z809,Z4151,Z809,Z809⟩,(R u37 Z1913 37),(R u37 Z2714 37),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3666,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),Z4156,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u101 Z1937 101),(R u101 Z2734 101)⟩,⟨⟨Z292,Z3835,Z292,Z292⟩,Z1089,(R (R Z2194 u44 44) u59 59),Z2859⟩,⟨⟨Z467,Z3955,Z467,Z467⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2382,Z3158⟩,⟨⟨(R Z673 u30 30),Z4078,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1732,Z2560,Z3443⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u26 Z884 26),Z2029,Z2768⟩,⟨⟨(R u7 Z339 7),Z3879,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1129,Z2255,(R Z2906 u128 128)⟩,⟨⟨(R u27 Z503 27),Z3974,(R u27 Z503 27),(R u27 Z503 27)⟩,(R Z1499 u95 95),Z2414,(R Z3258 u128 128)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4098 u60 60),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z1773,Z2601,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z950 84),Z2064,Z2793⟩,⟨⟨Z387,Z3914,Z387,Z387⟩,Z1186,Z2273,(R u121 Z2942 121)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4013,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u31 Z1556 31),(R (R Z2460 u44 44) u64 64),Z3333⟩,⟨⟨Z768,Z4118,Z768,Z768⟩,(R Z1839 u44 44),Z2650,Z3572⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3801,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1030,(R (R Z2138 u44 44) u58 58),Z2829⟩,⟨⟨Z441,Z3935,Z441,Z441⟩,(R u84 Z1221 84),Z2332,(R u57 Z3110 57)⟩,⟨⟨(R Z625 u5 5),(R Z4062 u60 60),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1659,Z2511,Z3388⟩,⟨⟨Z791,Z4140,Z791,Z791⟩,(R u101 Z1898 101),Z2687,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4160,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u37 (R u7 Z1971 7) 37),Z2748⟩,⟨⟨(R u7 Z305 7),Z3841,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1101 u30 30),Z2201,Z2875⟩,⟨⟨Z479,Z3959,Z479,Z479⟩,(R u92 (R u84 Z1438 84) 92),Z2388,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z678 u30 30),Z4085,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1749,(R Z2566 u58 58),Z3456⟩⟩,⟨⟨⟨Z61,Z3724,Z61,Z61⟩,Z897,Z2034,Z2772⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u31 (R u7 Z1143 7) 31),Z2259,(R Z2911 u128 128)⟩,⟨⟨Z520,Z3978,Z520,Z520⟩,Z1534,Z2424,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4102,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z1813,(R Z2616 u59 59),Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3775,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u84 Z1004 84) 92),(R u57 Z2076 57),Z2797⟩,⟨⟨(R u1 Z398 1),Z3921,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1198,(R u37 Z2278 37),(R u121 Z3026 121)⟩,⟨⟨(R u92 Z578 92),Z4050,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u31 (R u27 Z1564 27) 31),(R (R Z2482 u110 110) u128 128),Z3339⟩,⟨⟨Z772,Z4128,Z772,Z772⟩,Z1855,Z2675,Z3578⟩⟩,⟨⟨⟨Z261,Z3821,Z261,Z261⟩,Z1050,(R (R Z2143 u44 44) u58 58),Z2834⟩,⟨⟨Z447,Z3939,Z447,Z447⟩,(R u84 Z1225 84),Z2339,(R u57 Z3117 57)⟩,⟨⟨Z632,Z4066,Z632,Z632⟩,(R u37 (R u1 Z1678 1) 37),(R u121 Z2525 121),Z3410⟩,⟨⟨Z797,(R Z4144 u60 60),Z797,Z797⟩,Z1905,(R u84 Z2691 84),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,Z4164,Z859,Z859⟩,(R u101 (R u71 Z1997 71) 101),Z2757⟩,⟨⟨(R u71 Z321 71),Z3868,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1113,Z2220,Z2882⟩,⟨⟨(R Z489 u90 90),Z3966,(R Z489 u90 90),(R Z489 u90 90)⟩,(R (R Z1472 u25 25) u30 30),Z2395,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z690,Z4089,Z690,Z690⟩,Z1754,Z2586,Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3754,(R u65 Z68 65),(R u65 Z68 65)⟩,Z909,Z2051,Z2781⟩,⟨⟨(R u71 Z363 71),Z3898,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u31 (R u7 Z1149 7) 31),Z2263,(R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59)⟩,⟨⟨(R Z544 u91 91),Z4003,(R Z544 u91 91),(R Z544 u91 91)⟩,Z1541,Z2435,Z3321⟩,⟨⟨(R u71 Z742 71),Z4108,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1819,Z2641,Z3534⟩⟩,⟨⟨⟨Z159,Z3782,Z159,Z159⟩,(R u92 (R u84 Z1013 84) 92),(R u121 Z2096 121),Z2802⟩,⟨⟨(R u65 Z418 65),Z3925,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1209 84),(R u37 Z2290 37),(R u121 Z3037 121)⟩,⟨⟨(R u92 Z591 92),Z4054,(R u92 Z591 92),(R u92 Z591 92)⟩,(R u31 (R u27 Z1572 27) 31),(R (R Z2487 u110 110) u128 128),Z3359⟩,⟨⟨Z776,Z4132,Z776,Z776⟩,Z1869,Z2679,Z3610⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3826,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1058,(R (R Z2164 u110 110) u122 122),Z2843⟩,⟨⟨Z453,Z3946,Z453,Z453⟩,(R u121 Z1279 121),Z2343,(R u121 Z3136 121)⟩,⟨⟨Z641,Z4070,Z641,Z641⟩,(R u101 (R u65 Z1704 65) 101),Z2541,Z3427⟩,⟨⟨Z802,Z4148,Z802,Z802⟩,(R u37 Z1910 37),Z2700,Z3652⟩⟩⟩,⟨⟨⟨⟨Z35,Z3712,Z35,Z35⟩,(R u26 Z873 26),Z2022,Z2764⟩,⟨⟨Z334,Z3875,Z334,Z334⟩,Z1125,Z2251,Z2888⟩,⟨⟨(R u27 Z496 27),Z3970,(R u27 Z496 27),(R u27 Z496 27)⟩,(R Z1495 u95 95),Z2408,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨(R Z702 u110 110),Z4094,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1758,(R Z2591 u122 122),Z3491⟩⟩,⟨⟨⟨Z87,Z3759,Z87,Z87⟩,(R u27 Z935 27),Z2056,Z2788⟩,⟨⟨(R u71 Z368 71),Z3909,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1174 71),Z2267,(R u121 Z2938 121)⟩,⟨⟨Z548,Z4009,Z548,Z548⟩,(R Z1551 u90 90),(R (R Z2456 u44 44) u64 64),Z3325⟩,⟨⟨Z758,Z4113,Z758,Z758⟩,Z1830,Z2645,Z3566⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3787,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1023,(R u121 Z2109 121),Z2808⟩,⟨⟨(R u65 Z427 65),Z3931,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 Z1215 84),Z2299,(R u92 Z3098 92)⟩,⟨⟨Z605,Z4058,Z605,Z605⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u57 Z2497 57),Z3382⟩,⟨⟨Z782,Z4136,Z782,Z782⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2683 84),Z3615⟩⟩,⟨⟨⟨Z288,Z3830,Z288,Z288⟩,(R Z1070 u69 69),(R (R Z2169 u110 110) u122 122),Z2853⟩,⟨⟨(R u26 Z457 26),Z3951,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2347,(R u121 Z3143 121)⟩,⟨⟨(R Z651 u69 69),Z4074,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1726,Z2551,Z3436⟩,⟨⟨Z811,Z4152,Z811,Z811⟩,(R u37 Z1914 37),(R u37 Z2716 37),Z3658⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2485736 ok2485736)
