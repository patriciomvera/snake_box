import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1450033) (lf 136904298930389) (lf 3178833)) (node (lf 46732801122323) (lf 4362559541) (lf 6778806307) (lf 117659019165736)) (node (lf 6375858207) (lf 55530505183301) (lf 68727060930605) (lf 126456320278586)) (node (lf 56628003282983) (lf 1958095) (lf 68727664902236) (lf 136353804124246))) (node (node (lf 22541666230281) (lf 97318524526761) (lf 4501428942933745877018) (lf 3309935)) (node (lf 47832446984211) (lf 434221) (lf 1062977070778040484) (lf 117659287601196)) (node (lf 35736342700049) (lf 127008023060679) (lf 13503516619794991923246) (lf 138551351017536)) (node (lf 22542538801160) (lf 1728595) (lf 3227907) (lf 16643981424))) (node (node (lf 385041) (lf 3691405331) (lf 8389402717) (lf 15301640199)) (node (lf 17593863946260) (lf 140200686117051) (lf 1071984270166999238) (lf 117659824472116)) (node (lf 3422855203) (lf 128107668971721) (lf 1007715) (lf 125357748158536)) (node (lf 11678351531) (lf 414377900465750036) (lf 3326223) (lf 11678351531))) (node (node (lf 5436088337) (lf 531458844581576726) (lf 12913148743045081579550) (lf 125354526933016)) (node (lf 6107389979) (lf 4362592289) (lf 1049465172316979368) (lf 123157516910646)) (node (lf 10773348923201055662114) (lf 6241787981) (lf 7986667575) (lf 16912449615)) (node (lf 7449485359) (lf 118761685926086) (lf 3277119) (lf 7449485359)))) (node (node (node (lf 1220749) (lf 62126769446959) (lf 136903762026649) (lf 3162463)) (node (lf 5704687637) (lf 3959857197) (lf 15436906723) (lf 136350717116456)) (node (lf 10671579287) (lf 11953940561512800755778) (lf 110016824868412175078228012) (lf 17047175226)) (node (lf 88859811120685952352403462) (lf 62128917192781) (lf 16980476124) (lf 126458870415456))) (node (node (lf 9740061028098951421958) (lf 97318390276241) (lf 120960977617050) (lf 3219847)) (node (lf 100615985504407) (lf 11658900736126495391788) (lf 1062977070777794724) (lf 11543642156)) (node (lf 106113677910169) (lf 1646665) (lf 62129856946225) (lf 14227767363)) (node (lf 97318121808009) (lf 6107619411) (lf 3293443) (lf 17047683192))) (node (node (lf 9961593105864873607174) (lf 1482805) (lf 123709890978005) (lf 92369177608216)) (node (lf 88520954929301) (lf 140200686117039) (lf 1071983720075411622) (lf 12080513076)) (node (lf 3615787041520735256611) (lf 8560262142083443769480) (lf 811059) (lf 138551887888456)) (node (lf 7315267629) (lf 990910679573217428) (lf 3277083) (lf 7315267629))) (node (node (lf 10805715081) (lf 104465887019174) (lf 436900847076114464) (lf 138548666662936)) (node (lf 14631026843) (lf 106115624206496) (lf 7449960491) (lf 136351656640566)) (node (lf 125905692598437) (lf 14027432133) (lf 2040024) (lf 117661971955796)) (node (lf 7449600047) (lf 118211594469526) (lf 3227973) (lf 7449600047)))) (node (node (node (lf 1613973) (lf 62126769446957) (lf 136903761928345) (lf 3318163)) (node (lf 14295670933) (lf 8389091373) (lf 59380406698020) (lf 100067101294636)) (node (lf 6509830175) (lf 14295834821) (lf 139104127393965) (lf 13893107776)) (node (lf 127005875364007) (lf 62128917192721) (lf 17114710206) (lf 17047486560))) (node (node (lf 11342585993) (lf 864788446912512144) (lf 6510321755) (lf 12080021511)) (node (lf 117659959230615) (lf 35738356211743) (lf 531481387455791142) (lf 100067638165556)) (node (lf 123705863905425) (lf 44535120437257) (lf 62129789829168) (lf 917571)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 3211529) (lf 8560081976655523119240))) (node (node (lf 1695903) (lf 12148162708) (lf 139103322218709) (lf 102264782405656)) (node (lf 119307817394325) (lf 140200551866551) (lf 136904835915977) (lf 102266795671606)) (node (lf 55528088969251) (lf 745551) (lf 1859763) (lf 14362001487)) (node (lf 130303739125925) (lf 1761367) (lf 3309863) (lf 130303739125925))) (node (node (lf 7674638256168252833928) (lf 855784546461073558) (lf 123709890961617) (lf 100066832859176)) (node (lf 761877) (lf 106115624206496) (lf 68727060930667) (lf 12482797626)) (node (lf 12148121765) (lf 15906611405) (lf 8389615723) (lf 14227996756)) (node (lf 16040468655) (lf 119311441764505) (lf 3260743) (lf 16040468655)))) (node (node (node (lf 188423) (lf 62125695639569) (lf 9150593986187708924056) (lf 3162479)) (node (lf 30238650343447) (lf 8389140533) (lf 130307497681093) (lf 109962706092076)) (node (lf 4362346521) (lf 56630687899719) (lf 1957999) (lf 125357211287616)) (node (lf 1384489) (lf 123709085524113) (lf 3162371) (lf 17047519332))) (node (node (lf 110511187435657) (lf 3557187619) (lf 68725987057749) (lf 647175)) (node (lf 18143619768341) (lf 11732412989545260630046) (lf 131407277777095) (lf 109963242962996)) (node (lf 1008911880453079192) (lf 43985364615176) (lf 62129655382064) (lf 13422420040)) (node (lf 32438613270563) (lf 51132995510293) (lf 3211535) (lf 32438613270563))) (node (node (lf 2214731785) (lf 1499191) (lf 53332690034775) (lf 10201194520)) (node (lf 972861642219094152) (lf 140200551833759) (lf 136904835899561) (lf 12214460470)) (node (lf 55528357437477) (lf 1794253) (lf 8121147479) (lf 917583)) (node (lf 1062944631225090188) (lf 531472590289027094) (lf 3178801) (lf 1062944631225090188))) (node (node (lf 1677893651) (lf 104466155454634) (lf 123709555343520) (lf 109962437656616)) (node (lf 4228128799) (lf 680003) (lf 68727060930661) (lf 116560715481146)) (node (lf 1368103) (lf 778319) (lf 8255135803) (lf 123159664394326)) (node (lf 12819226791) (lf 136903762043081) (lf 3244363) (lf 12819226791))))) (node (node (node (node (lf 1220745) (lf 26941189365801) (lf 123709622493337) (lf 3211601)) (node (lf 3556974613) (lf 4362559533) (lf 7181492323) (lf 123156577386536)) (node (lf 10805829787) (lf 55531042054213) (lf 62129722466349) (lf 12483166266)) (node (lf 56628540153895) (lf 1712209) (lf 16980476124) (lf 138552827412566))) (node (node (lf 40133852274697) (lf 106114751783085) (lf 14832853203) (lf 3342703)) (node (lf 47832447049751) (lf 8389042221) (lf 8707908163813707907236) (lf 123156845821996)) (node (lf 53328528744465) (lf 117661570236615) (lf 140203773452463) (lf 17047224384)) (node (lf 26391030841352) (lf 5839167571) (lf 3252619) (lf 16912449648))) (node (node (lf 647185) (lf 12282405043) (lf 68725718556749) (lf 917511)) (node (lf 13745371906056) (lf 106115691372719) (lf 1071984270166999206) (lf 123157382692916)) (node (lf 6644080675) (lf 7969930299079227113608) (lf 1007699) (lf 126457259802696)) (node (lf 12483674283) (lf 50583239688212) (lf 3211543) (lf 12483674283))) (node (node (lf 5436219409) (lf 531454995955236886) (lf 1843297) (lf 126454038577176)) (node (lf 10404369013426501148690) (lf 35738356162593) (lf 1117020816129196200) (lf 125356540198966)) (node (lf 10773348927599370608674) (lf 7315529805) (lf 2039929) (lf 16913129596)) (node (lf 4228243499) (lf 118761685926038) (lf 3350935) (lf 4228243499)))) (node (node (node (lf 1351821) (lf 35737416605737) (lf 136904298930377) (lf 3211615)) (node (lf 12147957909) (lf 483381) (lf 1876069) (lf 138549740404776)) (node (lf 12819095703) (lf 11953940565911115702338) (lf 139104127590605) (lf 12885450816)) (node (lf 100617059377319) (lf 62128917192777) (lf 16980476124) (lf 15033303136))) (node (node (lf 9740205143287027277830) (lf 106114751766673) (lf 1810525) (lf 10200743943)) (node (lf 118209782161559) (lf 1564735) (lf 1892455) (lf 136350985551916)) (node (lf 123705863954585) (lf 44535120453701) (lf 62129856716849) (lf 14362001475)) (node (lf 128104447385737) (lf 5839151123) (lf 3326211) (lf 17047715964))) (node (node (lf 1302673) (lf 3557072917) (lf 139103322218715) (lf 94568200896536)) (node (lf 88520954929289) (lf 140200686117023) (lf 136904835916005) (lf 136351522422836)) (node (lf 1351717) (lf 8560262142083443753096) (lf 679987) (lf 17047289928)) (node (lf 7315234853) (lf 972894631594852500) (lf 3178789) (lf 7315234853))) (node (node (lf 11879587985) (lf 104465887019158) (lf 53332622934048) (lf 17046896664)) (node (lf 6241394715) (lf 12953567408) (lf 4501501009324950700074) (lf 138550679928886)) (node (lf 12148088997) (lf 14832771277) (lf 16712007896) (lf 123159530176596)) (node (lf 11879702699) (lf 123709622509781) (lf 3342661) (lf 11879702699)))) (node (node (node (lf 1613989) (lf 62125695672337) (lf 9150593986187843240136) (lf 3342687)) (node (lf 1237015) (lf 1024059) (lf 55531914428452) (lf 102266124582956)) (node (lf 53328528793625) (lf 15369576645) (lf 138554371768524) (lf 116561118134336)) (node (lf 100067236446375) (lf 101553310987325458780586000) (lf 2089150) (lf 15301738596))) (node (node (lf 11342651529) (lf 1466419) (lf 68725718605909) (lf 12214255623)) (node (lf 963870386419859607) (lf 34638576148527) (lf 531485236082032678) (lf 102266661453876)) (node (lf 123708011454617) (lf 43985364631620) (lf 508967238280806448) (lf 16643981379)) (node (lf 1044928033423917192) (lf 1744981) (lf 3227913) (lf 1044928033423917192))) (node (node (lf 113261375897744) (lf 99517749035156) (lf 139103322218701) (lf 105563317338136)) (node (lf 720660063086346376) (lf 140200551866543) (lf 136904835915945) (lf 105565330604086)) (node (lf 55528357404707) (lf 876623) (lf 1728691) (lf 15033172047)) (node (lf 130303739125901) (lf 52232641372183) (lf 3326247) (lf 130303739125901))) (node (node (lf 1543675923) (lf 1531963) (lf 123709823844560) (lf 102265856147496)) (node (lf 414348759649124364) (lf 12953452704) (lf 62129722712109) (lf 109963645616186)) (node (lf 125906229502117) (lf 14832738445) (lf 8389615707) (lf 136353669906516)) (node (lf 11745452199) (lf 123709622509769) (lf 3342663) (lf 11745452199)))) (node (node (node (lf 319495) (lf 62126769446929) (lf 1794139) (lf 3211631)) (node (lf 47830836387863) (lf 532525) (lf 130307766132933) (lf 11543371820)) (node (lf 6509830169) (lf 98530627489893313900199942) (lf 62129856929895) (lf 126456722931776)) (node (lf 26940786663461) (lf 1008921229322191048) (lf 3187075) (lf 136354877866086))) (node (node (lf 110512261177481) (lf 3557187603) (lf 6510321749) (lf 14227767303)) (node (lf 13745439023113) (lf 106115691405495) (lf 131407277777063) (lf 12080242740)) (node (lf 1008911880453079184) (lf 119310502125765) (lf 974947) (lf 116561655005256)) (node (lf 58827831877675) (lf 50583239802948) (lf 3244303) (lf 58827831877675))) (node (node (lf 3288473609) (lf 34638307581975) (lf 53332690034719) (lf 116558433779736)) (node (lf 972865490711134344) (lf 7084410014100092207262) (lf 128108474212521) (lf 13893025846)) (node (lf 55528894308389) (lf 14631420108) (lf 8121147447) (lf 1695856)) (node (lf 1062946280693858444) (lf 531476438915268630) (lf 3309873) (lf 1062946280693858444))) (node (node (lf 29138736029715) (lf 104466155454618) (lf 1859683) (lf 11274936360)) (node (lf 6375612447) (lf 811075) (lf 62129722662989) (lf 117660227125306)) (node (lf 30239321546787) (lf 909391) (lf 2072701) (lf 125358687682646)) (node (lf 16040452263) (lf 119311441666201) (lf 3260747) (lf 16040452263))))) (node (node (node (node (lf 1351817) (lf 62125695688749) (lf 136903762026697) (lf 3244369)) (node (lf 5704458261) (lf 532539) (lf 6913024035) (lf 125355600674856)) (node (lf 10805829783) (lf 55531042086981) (lf 68726792429645) (lf 136351925076026)) (node (lf 56628540137507) (lf 53331750395977) (lf 2072812) (lf 17047404630))) (node (node (lf 40134926016521) (lf 106114751783081) (lf 14832853147) (lf 3252619)) (node (lf 84023517438318590189256710) (lf 1024053) (lf 1044961022799544484) (lf 125355869110316)) (node (lf 53330676293657) (lf 126457663258823) (lf 131407076245678) (lf 13422362691)) (node (lf 26391030824968) (lf 6107603027) (lf 3260675) (lf 2080880))) (node (node (lf 647199) (lf 12550840499) (lf 6241820749) (lf 16912449543)) (node (lf 17593863946248) (lf 106115691372703) (lf 1044962122311188646) (lf 125356405981236)) (node (lf 6644097059) (lf 8560226109437932765320) (lf 1007667) (lf 13422690376)) (node (lf 1417261) (lf 121510599237781) (lf 3227927) (lf 1417261))) (node (node (lf 10805715085) (lf 531458844581478422) (lf 53332689952801) (lf 10201464856)) (node (lf 120409073901723) (lf 4362477601) (lf 1117020815994978472) (lf 126456051843126)) (node (lf 99517413531813) (lf 6241755205) (lf 16712007896) (lf 2080847)) (node (lf 4228243495) (lf 972895731106496662) (lf 3178821) (lf 4228243495)))) (node (node (node (lf 1613965) (lf 26941055115281) (lf 123709622395033) (lf 3244383)) (node (lf 14295441557) (lf 8389091381) (lf 59930162274341) (lf 17047027752)) (node (lf 1318945) (lf 125907840344261) (lf 139104127590573) (lf 109964048269376)) (node (lf 127005338443943) (lf 53331750363153) (lf 16980476124) (lf 136354475212896))) (node (node (lf 9740205152083120300038) (lf 106114751733905) (lf 53332555817045) (lf 11274616839)) (node (lf 100066162573463) (lf 35738356244535) (lf 531485236082262086) (lf 138550008840236)) (node (lf 123708011454623) (lf 40136939708425) (lf 62129722499121) (lf 15033172035)) (node (lf 792726454291169416) (lf 14430150867) (lf 3350935) (lf 792726454291169416))) (node (node (lf 1433745) (lf 29140413874196) (lf 139103053766869) (lf 98966247473176)) (node (lf 119307817394327) (lf 105015911309487) (lf 128108608659657) (lf 138550545711156)) (node (lf 24741763391523) (lf 647245) (lf 549504032302579762) (lf 14227767375)) (node (lf 97318390292645) (lf 990909030104334484) (lf 3227941) (lf 97318390292645))) (node (node (lf 14027071633) (lf 100617260679318) (lf 53332622835744) (lf 94569274638376)) (node (lf 270357) (lf 12953567392) (lf 1941613) (lf 17047142454)) (node (lf 125906229469349) (lf 14832738501) (lf 16712007896) (lf 125358553464916)) (node (lf 11879702695) (lf 119311441764553) (lf 3211591) (lf 11879702695)))) (node (node (node (lf 882795696851353736) (lf 35737416572945) (lf 8265118743802991411352) (lf 3195245)) (node (lf 30238247673875) (lf 4362510381) (lf 59380406452260) (lf 105564659515436)) (node (lf 53330676293663) (lf 15369674949) (lf 130307430383788) (lf 117660629778496)) (node (lf 126455515512999) (lf 101553901283135817486237712) (lf 17114710206) (lf 136354743648356))) (node (node (lf 13490266249) (lf 3691421747) (lf 6241869909) (lf 12482723847)) (node (lf 117659959279767) (lf 34638576148511) (lf 131407277777123) (lf 105565196386356)) (node (lf 123708011454609) (lf 40136872591368) (lf 508967238280806448) (lf 16912449603)) (node (lf 1044931881915957384) (lf 51132995625029) (lf 3326217) (lf 1044931881915957384))) (node (node (lf 1187857) (lf 99517749035156) (lf 139103053717709) (lf 10201096216)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 128108608430249) (lf 12214362166)) (node (lf 55528894275619) (lf 876635) (lf 15168323762) (lf 15301640271)) (node (lf 792728653582860428) (lf 531476438915366982) (lf 3195179) (lf 792728653582860428))) (node (node (lf 3025491222364862709779) (lf 4228341803) (lf 123709823844512) (lf 105564391079976)) (node (lf 1302559) (lf 565315) (lf 68726792478821) (lf 12482895930)) (node (lf 15369347237) (lf 663631) (lf 8389615675) (lf 138552693194836)) (node (lf 12819226795) (lf 136904298930391) (lf 3162443) (lf 12819226795)))) (node (node (node (lf 581639) (lf 91880723694654925561987088) (lf 6376104027) (lf 3244399)) (node (lf 47832447000599) (lf 8389140525) (lf 130307766132901) (lf 13892943916)) (node (lf 6509830161) (lf 98531217785703672605851654) (lf 62129856929839) (lf 12885819456)) (node (lf 26940786647049) (lf 941365585509941392) (lf 3195139) (lf 138553901154406))) (node (node (lf 110512261243017) (lf 3959873587) (lf 68725987057741) (lf 14362001415)) (node (lf 18143619768329) (lf 106115691405487) (lf 131407143526567) (lf 13893009460)) (node (lf 1008911880453030032) (lf 110514274869385) (lf 974931) (lf 117661166649416)) (node (lf 10994736881380318609451) (lf 50583239802900) (lf 3260687) (lf 10994736881380318609451))) (node (node (lf 5435957257) (lf 279253416822489110) (lf 53332690001951) (lf 117657945423896)) (node (lf 972865490711117960) (lf 1581121) (lf 136904835670185) (lf 116560447045686)) (node (lf 55528894341157) (lf 1679437) (lf 7986798679) (lf 16643981391)) (node (lf 3288719399) (lf 119311441748119) (lf 3309885) (lf 3288719399))) (node (node (lf 46730922074131) (lf 104466155389082) (lf 6913040483) (lf 13892911144)) (node (lf 4228112407) (lf 1613893) (lf 62129722662957) (lf 123157785346106)) (node (lf 56627600613411) (lf 1712335) (lf 68727732019293) (lf 126458199326806)) (node (lf 16040583343) (lf 136903762043033) (lf 3293515) (lf 16040583343))))) (node (node (node (node (lf 1613961) (lf 62125695688745) (lf 119311307448473) (lf 3342673)) (node (lf 46732801155093) (lf 8389140539) (lf 15504023779) (lf 11275206696)) (node (lf 12819112095) (lf 11953868503918762827842) (lf 68726792429613) (lf 138550948364346)) (node (lf 56628540203047) (lf 62127843418185) (lf 2072796) (lf 125359358771296))) (node (node (lf 40134926082057) (lf 106114751766697) (lf 14698569883) (lf 3187075)) (node (lf 84023517546408279781031942) (lf 1024045) (lf 1062975421309026468) (lf 126455380754476)) (node (lf 53330676293649) (lf 126458200178887) (lf 139654017433774) (lf 647235)) (node (lf 92919941079177) (lf 5704933395) (lf 3285391) (lf 138555109113976))) (node (node (lf 647215) (lf 12550856883) (lf 8389369941) (lf 2080775)) (node (lf 17593863929864) (lf 140200686117047) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 3422904355) (lf 8560262138234951729288) (lf 811091) (lf 136352864600136)) (node (lf 3288703013) (lf 990910679573217476) (lf 3277079) (lf 3288703013))) (node (node (lf 14026940557) (lf 105015642742935) (lf 53332622934096) (lf 136349643374616)) (node (lf 12483543195) (lf 35738289045536) (lf 8255299691) (lf 12214730806)) (node (lf 11611218085) (lf 7315497029) (lf 2040040) (lf 2080975)) (node (lf 7449468967) (lf 118761685827734) (lf 3195205) (lf 7449468967)))) (node (node (node (lf 1351829) (lf 62125695672361) (lf 136904298930329) (lf 3277151)) (node (lf 117110136316053) (lf 483373) (lf 59380406698052) (lf 98967589650476)) (node (lf 2214846489) (lf 125908377215173) (lf 130307497500845) (lf 12885549120)) (node (lf 127005875314855) (lf 62127843385361) (lf 2089198) (lf 138553498501216))) (node (node (lf 10268844169) (lf 797232803100295312) (lf 68725987057755) (lf 11543085063)) (node (lf 117658348617879) (lf 35738356211759) (lf 531485236082262054) (lf 17047060524)) (node (lf 106113677861009) (lf 44535120453641) (lf 62129789829200) (lf 15301640259)) (node (lf 1044931881915957412) (lf 14698586323) (lf 3178761) (lf 1044931881915957412))) (node (node (lf 1433759) (lf 12148162724) (lf 123709890928845) (lf 100065759117336)) (node (lf 119307280507017) (lf 105015911309471) (lf 128108608659625) (lf 17047126068)) (node (lf 29139809902627) (lf 876621) (lf 1859795) (lf 14228774996)) (node (lf 130304007577771) (lf 990910679573102740) (lf 3309861) (lf 130304007577771))) (node (node (lf 14027202705) (lf 104465886920854) (lf 53332488618016) (lf 98967321215016)) (node (lf 761889) (lf 106115624206496) (lf 62129722712165) (lf 105565599039546)) (node (lf 15369314469) (lf 15906480325) (lf 16712007896) (lf 126458065109076)) (node (lf 12819243183) (lf 136903762043093) (lf 3227975) (lf 12819243183)))) (node (node (node (lf 73735) (lf 62126769446953) (lf 9150593986187843240088) (lf 3342701)) (node (lf 47830433718291) (lf 532533) (lf 130307766132963) (lf 11543273516)) (node (lf 2214797329) (lf 1630279) (lf 138554371571884) (lf 123158187999296)) (node (lf 126456052433063) (lf 123709085556881) (lf 17114710206) (lf 138553766936676))) (node (node (lf 92919001391241) (lf 3959857203) (lf 53332555767885) (lf 12885426183)) (node (lf 1253401) (lf 11732417495893935505438) (lf 128108608643239) (lf 12080144436)) (node (lf 1008894837821472912) (lf 43985364631560) (lf 62129789599792) (lf 2080835)) (node (lf 1044931881915941000) (lf 46734814781461) (lf 3162383) (lf 1044931881915941000))) (node (node (lf 1140957193) (lf 12148048020) (lf 1008927827197329612) (lf 109961363914776)) (node (lf 972865490711134356) (lf 140200551833775) (lf 136904835899593) (lf 109963377180726)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 8121147495) (lf 15435874383)) (node (lf 1062946280693907620) (lf 531476438915366934) (lf 3309867) (lf 1062946280693907620))) (node (node (lf 1220629) (lf 105015911276715) (lf 123709823778976) (lf 11274838056)) (node (lf 2214846487) (lf 581699) (lf 59930565189677) (lf 13893058618)) (node (lf 15369412773) (lf 647239) (lf 8255266875) (lf 17047388244)) (node (lf 16040452267) (lf 123709622509721) (lf 3195211) (lf 16040452267)))) (node (node (node (lf 1122313) (lf 91882494649641645491191824) (lf 8255168603) (lf 3285391)) (node (lf 30238650327059) (lf 1024065) (lf 1062977070778040516) (lf 116559775957036)) (node (lf 6510092321) (lf 98531217821735768159698950) (lf 62129856897071) (lf 136352327729216)) (node (lf 26391030841380) (lf 1008921229322190992) (lf 3219847) (lf 17047535718))) (node (node (lf 11611021453) (lf 3691405347) (lf 6510321741) (lf 15033171975)) (node (lf 18143619751945) (lf 106115691405471) (lf 131407143297191) (lf 116560312827956)) (node (lf 2617548835) (lf 128107668906183) (lf 974899) (lf 123158724870216)) (node (lf 102816082665643) (lf 46734747664404) (lf 3293455) (lf 102816082665643))) (node (node (lf 3288604689) (lf 531458844581576742) (lf 12913153249393756454942) (lf 123155503644696)) (node (lf 3959644179) (lf 4362592305) (lf 1117020816129425608) (lf 117659958689846)) (node (lf 10773132750418941878306) (lf 5436448837) (lf 7986798647) (lf 16644694136)) (node (lf 4228259887) (lf 119311441649815) (lf 3211583) (lf 4228259887))) (node (node (lf 5704425491) (lf 102816283967642) (lf 7181475939) (lf 116559507521576)) (node (lf 6375596055) (lf 46734412161093) (lf 68727060930637) (lf 125356808634426)) (node (lf 30239724216359) (lf 1695943) (lf 8389501021) (lf 14362214486)) (node (lf 8781505959783715651750) (lf 123709622493385) (lf 3342667) (lf 8781505959783715651750))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11aa3d6c30f078d 0x11ba3d7c43108b2 0x98221fc389087e 0x117415883d70a96) (w 0x147c25747b18146 0x2741ec47b3830e 0xeea3dbc5610f6b 0x1bfc37c87b98606)) (q (w 0x189c2ec47bb8de6 0x11442c145d98b6e 0x168431285f88f7b 0xb6a3dfc00106ae) (w 0xd6a3e0c04b009a 0xd6a3e1c44b08a6 0xfa23e2c44d08aa 0x168c2d047c78762))) (q (q (w 0x18a42dc45a38002 0x1f2600080490b3a 0x9423e5c4090ad1 0xbf41df47cd80ee) (w 0x4b409a80528f9f 0x1242d685c08fa3 0x95a2e0c5f30b5b 0x152413147d3811e)) (q (w 0x16ba3eac55f095e 0x12401685b70c4e 0x1f6609880528faf 0xf823edc2c70b25) (w 0x60c25747dd875a 0x1f8627685848fbf 0x11aa3f1c24304d5 0x15aa3f2c43b023e)))) (q (q (q (w 0x132c2b347e78812 0x1fae15585928fd3 0x9a4136810b015d 0x1fbe1b885168fdb) (w 0xd5c2dc86290bed 0xf142c347f18092 0x1fd61f785688fe7 0x15ba3fbc5510949)) (q (w 0xfec3c047f989b2 0x135c2b747fb8822 0x15be208856e8ffb 0x17523ffc1650d49) (w 0x136c0d845d58c52 0x14342c2480182d2 0x1aa4113871c9007 0x89c0b281ac900b))) (q (q (w 0x202626e856e900f 0x1622405c43b0785 0xe8c1df480d8856 0x35609980d4901f) (w 0x1c1a408c2c10b25 0x9ea409c2a7051e 0x89402948158582 0x8940c581b4902f)) (q (w 0x7bc08380529033 0x2076161826e9037 0xafc029481f8316 0x208611a825e857f) (w 0x124a411c2c70b21 0x8d4126482588fa 0x12fe25f8596904f 0x17c2414c32107c9))))) (q (q (q (q (w 0x164c3c845f18c3e 0x20b60c781b29057 0xdb61b7836d0b05 0x1292406c4ed1019) (w 0x121c24f482f890e 0x20ce41386709063 0x14a41ac1f500a5 0xaec13548378316)) (q (w 0xb2416580529073 0x1a4a41ec2ed1077 0x9aa41fc2950502 0x10ac2c3484185a2) (w 0x9fc08388349087 0xbaa41ac10304f6 0xaf415f4845844a 0xb4c16a8052857b))) (q (q (w 0x4ac083882a857f 0x211e14187069057 0xd5a424c2cd04f1 0xc841f445f78bee) (w 0x2136276858a9097 0x2122427c30f093d 0x4cc1794849837e 0x1b2c0ad879490a3)) (q (w 0x21561d183d690a7 0x4e609c804b0279 0x4f619384d50645 0x86c42bc3910a71) (w 0x216e314859c90b3 0x20a242ec47d0921 0x17d41ab485f8156 0x7c4029459b8b36)))) (q (q (q (w 0x2341e545f580d6 0x218e1d783c690c3 0xf82432c0a900a5 0xc5425248678762) (w 0xeb42aa486982de 0xc3c26684a490d7 0xebc1e6486d890e 0x21c6035805290df)) (q (w 0x21ce2de861f0bc1 0x58a15cc0490572 0x93a0a0c2350282 0x8b41784875848a) (w 0xdc41ad4877825e 0x91c15d827a90f3 0x21be226886e90f7 0x67a43ec1830341))) (q (q (w 0x6c131487f8306 0x60c12f48818032 0x133426248838abe 0x9b2442c4870642) (w 0xe2c19b48878156 0x4ae09587d89113 0x5bc0d980070949 0x222e2a084908fb3)) (q (w 0x30a446c3130949 0x7cc0e1488f804e 0x5fc159825e9123 0x167c2dc80491127) (w 0x2642ad80010b3a 0x17ea2cfc23d012a 0x6b22d3c3570b4e 0x21c1df45fb8196)))))) (q (q (q (q (q (w 0x225e26784a0912b 0x1e7a44cc0ab04d5 0x9c063489b8aae 0x227e17e83c2913b) (w 0x15a2450c11b1139 0xc0c1e148a387fa 0x229e181880e914b 0x22a62498547077d)) (q (w 0x22ae23e84fd0921 0x224456c43b1149 0x22c61818494915f 0x123a1b9c37303b5) (w 0x17e41ab48b388fa 0x22d62ad86ec8bf3 0xce245bc38b08dd 0x21445048b98716))) (q (q (w 0x22f60b982549177 0xef245fc16d049d 0x842cf48c18746 0x9a22cfc0c70182) (w 0x10442b448c3831e 0x231e2688564918b 0x122464c08f04a1 0x46c23745b98b72)) (q (w 0x8742ec80489197 0x8ac1118052843b 0x233618c84b08bb3 0x233e04e856104c1) (w 0x15a2468c1790345 0x24c1f448d387ea 0x9342a583bc91ab 0xbf427684a691af)))) (q (q (q (w 0x22ce18188b291b3 0x1f2246dc15b104d 0x246ec099012a 0x16ec31285a100f2) (w 0x150c1de45a18092 0x238600f88d091bf 0xd1a471c4390779 0xc0c1df48e5807a)) (q (w 0x23a604380c691cf 0x23ae12985530795 0x23b63d582990e45 0xcda477c55304a9) (w 0xa5c36748f1871a 0x1d9c3e1858691e7 0x23de11a826291eb 0x15a247cc4050ad1))) (q (q (w 0x56c0d248fb8816 0x23fe122825491fb 0xd5a480c2a50d9d 0x63c13745ff8bfe) (w 0x241611382ea9207 0x161c2c2842310f1 0x1604125888a90f3 0x16ce31285b2920f)) (q (w 0x30a16ac2d50b25 0x18942f44909813a 0x189c2cc80008bd3 0x242e18188a88b33) (w 0x164a486c09307c5 0xe2c29c490f85a2 0x141c28087929223 0x24561d183d89227))))) (q (q (q (q (w 0x164a48bc5430775 0x246e1cc89199076 0x14a48ec0ab01b5 0x9b248fc2d705b2) (w 0x205a490c3e30aa6 0x1f6c3294817845a 0xb1416180529247 0x249e21183e0924b)) (q (w 0x9ac13480a9106d 0x5a424384a2906f 0x20be0b4882e8947 0xede2a383b70925) (w 0xeea494c5430b01 0x24c131492b8746 0x24be15582ee925b 0x24c62ac855b0dbd))) (q (q (w 0x16f2499c42504f5 0x21cc02445bd8c3e 0x81c10c8873856e 0x24de04383bc926b) (w 0xaf616087670579 0x12a249cc28d0e11 0xcac1ea493b82d2 0x1464297432b88ce)) (q (w 0x24fe28c8596927b 0x16524a0c3b70775 0x21c46b49438582 0x19240ad8660928b) (w 0x252616387a4928f 0x24924a5c6f700a5 0x1aba4a6c2c70ece 0x24a4471494f8fb6)))) (q (q (q (w 0x9c625f82709253 0x160225fc06b1035 0x1464257481b8872 0x254e01881ac92a3) (w 0x24aac1c303a9 0x6340ff459d8b3a 0x442d85c283ff 0x16f62de804890b7)) (q (w 0xf5a472c32111c9 0x13024abc3a3013a 0xb1c17849598642 0x257623e84ae92b7) (w 0x149a4afc1f70381 0xe0429245278702 0x7ce0f981968a4b 0xe7a1cdc37d0735))) (q (q (w 0xdf41ce439f86fa 0xe761c085f486fb 0x29a052c0190149 0xdd41c940a78032) (w 0xc6e00e831a8727 0xc7a18ec01d0639 0x5c014431f803a 0xae00b802a8053)) (q (w 0xc1a016c0170059 0xbd4185430785ea 0x117e1bc845e8617 0x1482230c37908c1) (w 0xbd4184452186f6 0xe561ba83948613 0x21220c4c01b0311 0x133c25145f5848e))))))) (q (q (q (q (q (q (w 0x1ece2af87b28947 0x164a424c24704d5 0x5c3eb496185b2 0x14602888348faf) (w 0x1ec241ac0871215 0x6446e47b18ac2 0x24d610b893491bb 0x22d5c5ab0001)) (q (w 0x16a400045a58b4a 0x16a62dd80488003 0x1222dbc5b70091 0x17f41ab40498b7e) (w 0x16ee313860886af 0x16da2dfc6270c31 0x18a42f345b78c4e 0x17f631486148bcf))) (q (q (w 0x17da2cec6290b39 0x18942f745f78c52 0x171631285c48bdf 0x16922e6c6250b99) (w 0x184400045a58c3e 0x12630880488003 0x16d21abc61106ad 0x178c2e945b58bc6)) (q (w 0x16ae2f185aa8ba7 0xc7218dc2f70635 0xbdc18f431d85ee 0xc6e1bb831a863f) (w 0xc7a18ec3770639 0xdfc192431f86ee 0xc8e1bf8322864b 0x4f2193c37f064d)))) (q (q (q (w 0x15844ab413d86fe 0x178e388835a86ff 0x172c2fc850502c1 0xd6a0b0c5990b46) (w 0x8d413046098e9e 0x18562a983cc8c23 0x9e230cc03100e1 0x168a30fc24705a2)) (q (w 0xbc2312c2390476 0x2a44244627844e 0xba615d82e90bb2 0x18a6114822100a5) (w 0x1a4a117c04b045d 0x14e2388c2850536 0x564455474f8422 0xddc2e0831e92af))) (q (q (w 0x5ec0a681a08b83 0x5fc10181a292c7 0x83c29c496591ba 0x25a60bd88dc92cf) (w 0x1b3a4b5c7eb119d 0x5fc4b4496d8b26 0x25be013888892d3 0x25c63c183f90e91)) (q (w 0x97a4b9c2850e0d 0xc5c1f3497592d2 0x25e61c487f092ef 0x15924bdc0271171) (w 0x25fe268897d87f2 0x1c1a4c0c4fd1161 0x56c12649838502 0x261e1d383bc930b))))) (q (q (q (q (w 0x1d61d3809500e9 0x31c060802111b9 0x262e01381a49313 0x26360108123018d) (w 0x20f6179822b1079 0x9323fec3f90ff9 0x11f4258498f810e 0xc724c8c55f0306)) (q (w 0xcca4c9c5a90bde 0xe0c23b4995862e 0x266628c8530932f 0x266e21684370bfd) (w 0x14924cec3030925 0x26862c8899f83e2 0x221426081fb0a4d 0x93a4d1c321090e))) (q (q (w 0x10ec1de49a58486 0xe2c29b49a7810a 0x85c09282e69353 0x1b6e36d835a9357) (w 0x30a4d6c5190b1d 0x94c13680770126 0x6940d1814b02f2 0x56424849af8486)) (q (w 0x1af635e835a9363 0x166c30049b38a16 0x5c06149b5872a 0x213424849b78032) (w 0xbb416285d89373 0xaac49f49bb85e6 0xe9421683bc937b 0x13bc23f8490937f)))) (q (q (q (w 0x270e3ed87a89383 0xa0439049c58dd2 0x27260b886ac938f 0xbb24e5c40b118d) (w 0x13b449e49cd858e 0x273e27d85f8927b 0xd6a4e8c17104ad 0xc142fb467d8cfa)) (q (w 0x15324e9c9c1092a 0x29a4eac2f905f6 0x10741de485b90b6 0x13344d149d7874a) (w 0xbe417a83be9347 0x10d44eb842093b3 0xef2070c3a501c2 0xd941df442181de))) (q (q (w 0xde42364365877a 0x123429849db86ea 0x81c0f281e9033e 0x277e10b82e693bb) (w 0x14824f0c50d0f25 0xd7c1e146218c42 0xdec29b49e386c2 0x116c23549e586ea)) (q (w 0x27a6121825093cf 0x27ae00c80170189 0x11aa4f6c4850961 0x8f436a49ef885a) (w 0x9c0d049f193aa 0x16e428e85f893e7 0x67a4fac59d0b46 0x47423749f78296)))))) (q (q (q (q (q (w 0x27ee0a8849093f3 0x27f610782170d29 0x21524ffc55b0d61 0x1d6c1ad4a018ab2) (w 0x8408b80c68eb7 0x281610681a49407 0xd6a503c7db0db9 0x1f41df47638ec6)) (q (w 0x12342ff85ab074e 0x9aa504c4fb09de 0x13ec2fb4a0b858e 0x9824e9c9c113a6) (w 0x16ec2304a0d856a 0x155c25645bb8bca 0x284608d80c0941f 0x284e0d2813f0345))) (q (q (w 0x12c250ac14b04ad 0x25d41304a178636 0x28662e5816292eb 0x286e0a6817b033d) (w 0x146c2564a1d8b46 0x28861d88554943f 0x288e2ad87db0ce1 0x1d5439786410fe1)) (q (w 0x289e03b87ce944b 0x26de4db89d90fe1 0x276624384cd0941 0x13b42bf889f094d) (w 0x27ee24089fa9453 0x28ae1ba837b0a5d 0xeea516c8810c65 0x119a517c2f905ea)))) (q (q (q (w 0x93a518c37506f2 0x1602519c24302ee 0x5fc0d14a3589fe 0x9c19a4a37840e) (w 0x44c04c80c49473 0x28f610085309477 0x87a51fc3a50775 0x8f4441421f8bb6)) (q (w 0xa1c14686b48bb7 0x290e0b9824e9483 0x68a522c29f0ddd 0x12042d1425b84b6) (w 0x283c3ab4a478bf2 0xdec1bb847b090e 0x283e2cc8a188eaf 0x151c2584a19834a))) (q (q (w 0x8f404c8a0c9493 0x224e11e88929497 0x24ba526c47f091d 0x5cc2534a4f8402) (w 0x79c0f0819e94a3 0x29561d3854c94a7 0x3de07b80ff08d5 0x26c252bc31f066d)) (q (w 0xe9c1df4a5988fe 0xad415985a894b7 0x1ae426886c694bb 0x2694007825094bf) (w 0x13e440d4a618486 0x2996121825294c7 0xbb2533c17704ad 0x29a61f480ad0216))))) (q (q (q (q (w 0x29ae04281191139 0x29b624785470775 0x64a537c3f50ac9 0x1314260819383f6) (w 0x29c628389b083f7 0xf0c4df82ff0fe1 0x29d60c181a294e7 0x298c1818541091d)) (q (w 0x442534a6389f2 0x5cc12b8a778aa2 0x23c47f4a799486 0xc1c2f385b094f7) (w 0x8fc120859c8bcf 0x564107887e94fb 0x13de27b8a5894ff 0x9a4135819110c9))) (q (q (w 0x441e44865924a 0x2304452897094b3 0x2a0608280ac92e3 0x25c43cb4a8394d2) (w 0x11bc1c5874909ae 0x1e8c21d811b010a 0x243406049718f1e 0x25c64b88568921b)) (q (w 0x124a542c2970e41 0x23ec2704a8782b6 0x122c0cc89710956 0x2a1c2a4824c91f7) (w 0x234c3c14a8982b6 0x203e042880f1517 0x203a546ca09091d 0x1e7426887490606)))) (q (q (q (w 0xf9a407c97111f6 0x91c41c48fb87ea 0xcdc21589969073 0x1e0a4cbc3191182) (w 0x434049899711f6 0x9c042889d0186 0x135c3ce8749064a 0x25c440787970996)) (q (w 0x23ee0b28874901f 0x1d243cb88a71515 0x203c34584dd09b2 0x1f72407c08512e2) (w 0x17b418d497187de 0x298452049978b3a 0xa1c3594a8b8dde 0x171c0524a8f8532))) (q (q (w 0x98c12f85a501fa 0x27564ea88811523 0x161a549c4070795 0x154c1e44a9588a2) (w 0x131624384c4952f 0xd6a54cc31511d5 0x13642b34a9b8dee 0x161c37b87c4953b)) (q (w 0xe2c08f846e8f8b 0x10042b44a9f8876 0xe8c1d987ba9543 0x2a260438a889547) (w 0x161c3e1c6f70f85 0x163c0fe8524954b 0x2aa63848aa78b26 0x68a544c3031511)))))))) (q (q (q (q (q (q (q (w 0x22ec3794a4f949e 0x1fd41fc86f91557 0x2ab655286fd0ad2 0x1aca557c7db0e11) (w 0x2ac603b808713d2 0x22b2559c22d05e5 0x1fd437c88ad810a 0x136426e86ff0de6)) (q (w 0x2a9437e8aad0ce6 0xb242924aad8ace 0x1c2455ac5930b1e 0x2ab44518650956f) (w 0xe2c18c8332955b 0x2aee25584e09573 0x2ab437d88431545 0x102437c84110916))) (q (q (w 0x22c12b4abd8ad2 0x1bfc3f48ab6957f 0x10542b44ab7957a 0x2302560c329157b) (w 0x2ac42c38ac38856 0x2adc37c86510df6 0x163c3844ab1955a 0x1b440c184af0a32)) (q (w 0x11f437d855d1562 0x2b0437984d10e02 0x159c5528aad156e 0x135c5554ab18dfe) (w 0x159c55286fd1562 0x2aae37c8ab70ca2 0x2aac33984dd1579 0x2ab45528ab70ace)))) (q (q (q (w 0x2a7c37e4aab8f8a 0x2aae55586ef154a 0x1454556c3710b0d 0x269c3284ab18b0a) (w 0x25f437d83a30ade 0x25f42688aa892fb 0x2a9437e8aab0de6 0x2a9620288c692fb)) (q (w 0x25f4554c7c50df1 0x2aae27e853092fb 0x159a55bc5ab0bd5 0x14f44ba4abd89a6) (w 0x20c4504ac18a96 0x25f64be8702958b 0x21824bcc39112f1 0x1c06c4ac78622))) (q (q (w 0x12b2564c08d0796 0xeb41e34acb8a8e 0x13be27789ce959b 0x127a4e7c3a307a9) (w 0xfe41924acf8026 0x5941274ad1864e 0x2b561c5846c95a7 0x22542a383a51519)) (q (w 0x20d6181883502aa 0x123a546caaf0ddd 0x23c4754ad785fa 0x2b662a0858091d7) (w 0x243256dc319066d 0x3c0d94add80ee 0x21c4714adf8006 0x1b41a14ae18746))))) (q (q (q (q (w 0x1c1c14f8a8c95c7 0x2b642474ae592fa 0xecc21c87ba95cf 0x2a8a3ddc3290916) (w 0x11643f84aa38872 0x942338ae988ba 0xc641c588890a3e 0x12c425984830e06)) (q (w 0x158431a86f10dea 0xc6457286d10306 0x10e41dd82ff0dfa 0x1be41d1897d0e0e) (w 0x15a420786fd0812 0x2bae18183329113 0x2bb6265848703f5 0x1bf437c83a30f75))) (q (q (w 0x25f4383840f0812 0x1c0457685690dfe 0x2b941e883231112 0x1bea444c1990652) (w 0x222632888891146 0x1bec37e8aa30df1 0x1c1c1fe840f0812 0xca42b48a9d12fa)) (q (w 0x222632888890ce6 0x194444488c50de5 0x96e12d80c49113 0x1672551c07d0185) (w 0x2452577c0c300fa 0x157c04e8af18632 0x13d40a887be95e7 0x2bde2a583d895eb)))) (q (q (q (w 0x29f42dc4af984c6 0x2b4085859295f7 0xc6457c4afd87ce 0x1bf257fc55f013a) (w 0xfbc1fa86f91176 0x1bcc57f86fb0ad2 0x2b9436888890306 0x2c0e0a584a49603)) (q (w 0x98c11987cd0779 0x10e404e8ae10d66 0x1bf437c86fb0746 0x15a4205840507f2) (w 0x1c1c2af81831602 0x222457286d112fa 0x15a4268841495c3 0x1c0405b83b30ace))) (q (q (w 0x2c0644483d115c2 0x1bcc01387cd0185 0x2b843808889154a 0x1b4411a86b30466) (w 0x27458086f915ca 0x2a9657286d11112 0x1be418187cd077d 0x15a437986ff0802)) (q (w 0x1c0455289cb0fd2 0x1acc2a5823315c2 0x1f3657286d1046a 0x1bfc37987bb0df1) (w 0x1c1c3f4897f0fea 0x1bec46986fd12fa 0x2b84380854b0f9a 0x1c0c53186fe8f77)))))) (q (q (q (q (q (w 0x1c044be87070996 0xfbc37c856715c2 0x1bf44bf86f30ad2 0x1bec570870111a6) (w 0x5fc0bd87c88f9b 0x2a9609180c49397 0x2c0604e80270189 0xe2c29c8935119d)) (q (w 0x1c1c27c8b010226 0x1bcc26586ff12fa 0x2b84380870309a2 0x1b443dd87cd0ace) (w 0x222437a863515ca 0x5fc0bd85a09603 0x1be22d0c2630186 0x9c19c83031542))) (q (q (w 0x1bfc26886f31112 0x2b8438085670996 0x233a580cb010dfa 0x2c1604e80c501f2) (w 0x168222fc60b08bd 0x1bd4580838f160a 0x15843dd86350de2 0x1c0c57286d1013a)) (q (w 0x159c26886f3004e 0x22243e68ae10e02 0xbcc08680c48b43 0x1c063fa86fb013a) (w 0x31a3ddc16b04ad 0x2224179810d010a 0x1f3438086f88f9b 0x1c064448ae50da2)))) (q (q (q (w 0x1c243e6c22d1231 0x168433986f70e02 0x1c064be8707148a 0x201c55e81f303a9) (w 0xa9c359869302ca 0xbac41d8065054a 0xa7c37787cd05e6 0x25f438386f70e12)) (q (w 0x7c2d0867315ca 0x65c0d645a18e02 0x95c17580030592 0x1c0655e822702ca) (w 0x220c0c18549095d 0x222652483d48f9b 0x16602e805908d9 0x1d41de80eb0181))) (q (q (w 0x3ae04283a7012a 0x25f602d805d0a71 0x10d40638a09005a 0x3ca522c08501de) (w 0xb404c805701c6 0x14ba02bc0c70182 0x45c087839313ea 0xc1424680570236)) (q (w 0x29141de83c3074a 0x16942d786010b92 0x8d441a80eb0b32 0x1c0c042882702aa) (w 0x1be431a86f10dea 0x8d44b540578f8a 0x1f44164859281c7 0x246c23b40eb8dee))))) (q (q (q (q (w 0x2562075c6f701d6 0x3ce24388850326 0x168a0c9c15b0929 0x41406c447782aa) (w 0x2a406d45a581ba 0x1bde16485908b93 0x1794183491b8a46 0x235a522c59912d7)) (q (w 0xa943838aa90112 0x3c41264a4982b6 0x10ac4dc815b0a92 0x56c15287071492) (w 0xcae22c832a9373 0x292607680f108dd 0x19ca570c2a50e0d 0x3ac38449b99372))) (q (q (w 0x1bd438188350de6 0x1f1437c86350de2 0x3ae3e182970dde 0x1a4a3e1c22710a1) (w 0x1bbc4dc87c30542 0x3ac32847c3852e 0x9ba075cae10f86 0x249402987c38152)) (q (w 0x291a3e2c22d044a 0x5e44ea483588fe 0xf42a183a7035a 0x52c0aa86f3077a) (w 0x202c46088270606 0x3ac37e80890876 0x2dc1508693044e 0x156c4dc82970dde)))) (q (q (q (w 0x2aa411a85a10e0a 0x2abc15287070da2 0x2a32075c2970dde 0x15c3684851852e) (w 0x664075865110a2 0x15e15287071372 0xefa075c5490921 0x21462468a09074a)) (q (w 0x24961df8547091d 0x56c11d807b0499 0x26e616382ea8477 0x230246fc8df0b01) (w 0xe042c749d58112 0x2a361498708948f 0x2aa621c8a2911bd 0x9ea081c10310e1))) (q (q (w 0x22bc3674871848a 0x22be3cc874b0eee 0x196a557c2a51509 0x2302570c0890106) (w 0xc06d4ae5888e 0x4240574b0181ae 0xbe417a83c08213 0x2c1e3ed86ea8783)) (q (w 0xe52584c2bb05d5 0x5bc0db46018c02 0xc4c1a24b0b806a 0x59c0db4035806a) (w 0x6d2586c2290062 0x23ba587c1af000a 0x247c2c948ef82d6 0x2c4e25c858e9623))))))) (q (q (q (q (q (q (w 0x6ee28d81bb09d5 0x233258ac3010f7d 0x121c0cb4b1788fa 0x440db84a503da) (w 0x22aa58cc00315be 0x4241354b1b82ba 0x9a258ec24710f6 0xb36123818b059a)) (q (w 0x214258ec2bb1639 0x1f3c252485182aa 0x13123e7c47b0a8e 0x81429844c5899e) (w 0xcfc1f14b1f89fa 0x59c4a94b2187d2 0xaec123826892a7 0x2c960c784c49647))) (q (q (w 0x1eaa565cacb07b1 0x2d406d4b27851a 0x2bfa05ac04b006e 0x2745084aff8306) (w 0x2cae18783ca9653 0x2cb6045816b04a5 0x2672597c5790a99 0x10ac1dd4b3188fa)) (q (w 0x2bee0108afa9667 0x287a59ac217033d 0x16ac2f985ff0636 0xd6a50fc3a5074e) (w 0x16843824b378ece 0x1d7e3af835a8e0b 0x1aa234ec69d06b5 0x12c02849e193c2)))) (q (q (q (w 0x170600e85c080a3 0x2c2a545c29f1515 0x136c01a4b0b89b6 0x254e1148952806b) (w 0x3ca03ac24100e9 0xfec42f40f3899a 0x291617a8a4490bf 0x382565c55d1595)) (q (w 0x157c3e640e18af2 0x1f3617c8ac08af3 0x2ba24e5c01b1395 0xdd44bc4ac186f2) (w 0x2ba617a8b1492f3 0x246257dc01715f5 0xea41954919948e 0x27d61bd89f48657))) (q (q (w 0x1d21e0c3c114e5 0x8c478407580fa 0x29ce0108aa4948f 0x160a58ac03701a5) (w 0x153c24f4b39889a 0x157c0c18262893f 0x2cf61fb84749677 0x26c259fc5b50be5)) (q (w 0x53c2d14b4188fa 0x16f42e380a69687 0x2d1e01080c4968b 0x18525a4c3031249) (w 0xb0413c4b4b862a 0x124403b8a14969b 0x261a5a7cad911be 0x21441264b5180fa))))) (q (q (q (q (w 0x3ac1264851810e 0x113422a86da96a7 0x2d5e122825096ab 0x1612478c02511e1) (w 0x13e424a4b59955a 0x1b2410b866e96b7 0x20ce419866e96bb 0x180e2ce86030725)) (q (w 0x16725afc5990b5d 0x97a5b0ca2f0102 0x1ed25b1c5490a76 0x1e0c18b87b58746) (w 0x99429f825c96cb 0x99657f874484bb 0x14ba5b3c0fd0181 0x163c3b34b698716))) (q (q (w 0x153c1f443818702 0x90404a82628ecf 0x2db6039826296d7 0x1f725b7c15b0341) (w 0x59412b4b7187e2 0x59c00481da96e7 0x2dde0c1825c96eb 0x23fa5bcc1270b59)) (q (w 0x12040a44b7b82e6 0x1086076842096fb 0x11aa5a9c15b16a5 0x98a078c0f101da) (w 0xc641ea4b7f9396 0x42e7815e9703 0x173e27c88b282bf 0x2afa5c1c07b0b55)))) (q (q (q (w 0x16ac2f94b8582d6 0x27e61c889f8970f 0xd125c4c05d0a6d 0xc0c44a434585fa) (w 0xc841f687dc912b 0x11ac1b0846c8fbb 0x1dec28686a09717 0x2e3e18783ce971b)) (q (w 0x1d7a5c8ca890ee1 0x2e4e2c384530896 0x2e463c98b910e89 0x1cf43b48a890ef5) (w 0x56c29f898e972b 0x2e660498838972f 0x26125cdcb970f2d 0x13e42484b9d8a7e))) (q (q (w 0x2e860ad853b173f 0x9325d1c3ed0f59 0x2e9629f83c900ee 0x2e9e26984d10cf1) (w 0x2ea626984cb0d09 0x19fc33c88950d09 0x14f449b4bab8a7a 0x2ebe24387d8975b)) (q (w 0xf1a5d8c201036d 0x11543af4a5994b2 0x133c5d74bb3889a 0x2ed61c0835a975f) (w 0x161c4998bb796b2 0x158c14087051773 0x158c1408705048e 0x2ef614587049777)))))) (q (q (q (q (q (w 0x158c391859305a2 0xe04499835a977f 0x1c1454589c686b7 0x15843c149c78ac6) (w 0x2e5c36e4a8b8dd6 0x1c125e0c6710dc6 0x1c8a5e1c28d1022 0x158438a4bc5852e)) (q (w 0x2f2614b8bc78da6 0x2f2e369855f0e35 0x2f1e5458299178d 0x2f36229844b166d) (w 0x1f42029c38100a5 0xe0409547d18702 0x21e61c088788257 0x20ea41bc381106d))) (q (q (w 0xe0415f483b8702 0x247e1c0891e857f 0xba225fc381097d 0xe0431442e98702) (w 0x17661c085d88c53 0x21924ddc3811375 0xe0441e48658702 0x2c461c08b10907b)) (q (w 0x40a3e2c3810f89 0xe0440b41038702 0x11bc20e84608703 0x184e3098460902f) (w 0x1b7a5e7c55d0f39 0x157435346df8aba 0x2f3c3c146a78d42 0x1b942b0877c979f)))) (q (q (q (w 0x1b7e2af86de97a3 0x1d0e3a180831139 0x2f4e37185610ef5 0x2f5636b85610e79) (w 0x1c6a5ebc7e10921 0x2f425ecc7150aba 0x11542f146df8dbe 0x1e742af86ea97a3)) (q (w 0x1dbc2ae876897b7 0x2f762ae87848edf 0x65408484b710d5 0x17d4424827b04d2) (w 0x1c4c34a824705a2 0x15ec14c82a3138e 0x2f7e5ee879e8213 0x16425f0c0fd0189))) (q (q (w 0x91c16882690976 0x26a225dc2810e0a 0x2f962c78be38a32 0x200c3574be7842e) (w 0x2eee1688bba97d3 0x1e443cf83f517b9 0x2584035813697d7 0x2f5416389cd05d6)) (q (w 0x1c342b480b707de 0x1cea5f6c74b052e 0x1d040ad8bed131e 0x13443f4853f174e) (w 0x2c745de4ba78ace 0x12425f7c71917a6 0x19f429d8bf182b6 0x13b42268bef17e7))))) (q (q (q (q (w 0x2dc2c28b590b0e 0x1e945d0879897df 0x159c26987ab0d1a 0x1f6c5454bf58fd2) (w 0x1f6c0844a8b8e42 0x20445e341098ace 0x2a2c14687050212 0x2fbc1d980b717ea)) (q (w 0x134c3f4856907de 0x4262b18567052e 0x1a343cc8a890eed 0x14ec5f8876c9517) (w 0x42429e8937178f 0x10ac2c284ed0fd2 0x225433f4bf18b0e 0x2fc4269853d1752))) (q (q (w 0x4242318ba70ace 0x1dd427c8bc6912b 0x238c5cd4ba78eda 0x14f45c88ba7010e) (w 0x134c08488951756 0x4262b384d10fd2 0x225638c87db17a5 0x2e462b4840517d9)) (q (w 0x24de29e89370edd 0xa2c3828b1d0dbd 0x158c05b83ef17b2 0x1dda58ec2970ad2) (w 0x2efc5e54b9b975a 0x10ac55a8b9a974f 0x4245d38b1d0b0e 0x10e449b4b1d852e)))) (q (q (q (w 0x2e9e1528748926f 0xfe43b78937179d 0x2c740848569174e 0x1eaa3b7c4631722) (w 0x2f0c5e74937854a 0x7dc0ca4b9197b2 0xb4430f82690b22 0x187e5e589c7048e)) (q (w 0x1c1416089a105d5 0x187c2b18bdb051a 0x187c3ed8297126e 0x1c6a30fc297126e) (w 0x1c6439087130b9e 0xa945ed45cf8e3a 0x1fd454e85cf0fb6 0x24dc30f85631722))) (q (q (w 0x42414b8b1d0ede 0x1d2c5508a8a8213 0x158c5f745cf8f22 0x159c3f484d3052e) (w 0x10542258bf28c3f 0x2d642c384ed0c3e 0x173c44a85690b0a 0x1fa408484d309a2)) (q (w 0x187e05b8567052e 0x1e2c3c38ba10f1d 0x134c3f48aa10d06 0x1c6238dc1090ace) (w 0x2f023b7c713172e 0x2e542b0876f0fb6 0xa5c30f871b1756 0x134c3f484d10b9e))))))))) (q (q (q (q (q (q (q (q (w 0x1daa2e7c1090ace 0x1a0c3c3873f1512 0x13442e788d30fea 0x4242b384d30fd2) (w 0x187e3ed86de8b9f 0x173c5f5829717b2 0x1b8238dc5690212 0x1e242af876f8fb6)) (q (w 0x2fac38d88d30e2e 0x15a414b81090b9e 0x1da42b086dc8213 0x1c6e14c8bce8b9f) (w 0x4243c4c2970e3d 0x1dec0418b9c912b 0x268622a8bb491a7 0xf824e3c3ad1746))) (q (q (w 0xa2c3774a8b87da 0x2c7614086729543 0x15525c8c2970ce9 0x29043774b95848e) (w 0x2e5e18883ce9483 0x1c5a429c8530499 0xb445504ba7852e 0x156c36985931753)) (q (w 0x2eb615287209757 0x1bbc420c2471081 0xa5c5d54bc1851a 0x2f0e44a8bab978a) (w 0x161a58ec2d11639 0x2f2e0848bc79766 0x4245e582a50f4d 0x1aaa5e5c1090ee6)))) (q (q (q (w 0x1e9a5edc8030542 0x42429e8bdb11c6 0x92429f8853010e 0x1e345e580870212) (w 0x113459b48538212 0x2fae2c38bcb96b2 0x121c2aa82471271 0x226c45a8ba10f32)) (q (w 0x1eac2ac8785075a 0x1ddc3d2885317d6 0x52c041824c9273 0x24325d0c53f10da) (w 0xeb41f680830236 0x15642ab8ba10efa 0x2e8c22689c68efb 0x15643be8779075a))) (q (q (w 0x2436562873c8efb 0xa2c36b8b950de5 0x271e24380831142 0xeb44e3811b0e85) (w 0x156c2ac8557121a 0x243628585828e87 0x2f0c3b7877d0e85 0x1c1a3a1c8530ab6)) (q (w 0xeb45ca877d8516 0x1bac3ce8783090e 0x156c2ac85570e86 0x234a3a1c93910a6) (w 0x1b923eec7dd0ab2 0x156c2ab87dd0fb6 0x22843a047dd9786 0x1f763ee8083173a))))) (q (q (q (q (w 0x1f743c380831309 0x24e43a188530a7e 0x156c5034743854a 0x24e442987431786) (w 0x161c2158b9a8e87 0x1f763d587430766 0x1dbc3a1853d134d 0x1f74429855b1786)) (q (w 0x2f6c3d34743854a 0xa845f4476f8212 0x1f6c49847dd8f56 0x234e229890c90a7) (w 0x112c1d880e70851 0xb1c16582c10db6 0x156c46988530b26 0x1dbc3ee855b160e))) (q (q (w 0xeb41f58ba481cf 0x263c3bb476f88a2 0x15640ad87850ede 0x14fc3d487ab0f32) (w 0x2f0c3a180e70212 0x15843ed86e88a7f 0xc8457e476f8212 0x1d1c2af83f30f36)) (q (w 0x1dcc1638a890dd2 0x1dbc3c08a950b26 0x42405b87a70f2a 0xfcc23c476f81ce) (w 0x1f4402986d70732 0xb2437186dd1512 0x2a542c982c70596 0x156c583855b10a6)))) (q (q (q (w 0x2f0c073853f0ede 0x1c12073c2a50e86 0x1d0e160853f851a 0x1a243468a231785) (w 0x1c22073c10901ce 0x63c591876f8516 0x226c45a80e7178a 0x302073c1090f52)) (q (w 0x62c029410991aa 0x1f7608d88b68fa3 0x295a429c18f161d 0x2d542c348d38be6) (w 0x24e60498976921b 0x22542c982c11779 0xa5c369489581ce 0x260e14c898292ef))) (q (q (w 0x260e4c18a410e41 0x1b424c2c51916d1 0x1f6c2c982c10516 0x271e14b8aa0931f) (w 0x130a4c1c2491305 0x1baa503c4c9027a 0x156c4c74a23854a 0x39e5e180e7112a)) (q (w 0x267244acb210649 0x1374192498f8a76 0xf9c2b6899d89a6 0x6b2520c3fd0156) (w 0x133c3ec4a57801e 0x1ee629e87b88fb3 0x14a544c03900a5 0xbc06e4a958152)))))) (q (q (q (q (q (w 0x159c25d8bc4805f 0x228c32944bb977e 0x19742ae86629543 0xa5440186a6960f) (w 0x15a42b3841109c2 0x2f6438d80e7160e 0x1a9c14b8aa08d4f 0x20da25dc0e70976)) (q (w 0x2eec2d046a7923e 0x2f6414c8bcf0502 0xa5c329471b957a 0x1c6c5208aa181ce) (w 0x129a25dcbc50976 0x148c503471b8a1a 0x1a9c02985511483 0x12ec3c44b07831e))) (q (q (w 0x251c4c786608977 0x196c32b80e70fd2 0x19742b483ef07f2 0x193c2af85610cc6) (w 0x15843404b2181ce 0x2ce44d04b558ce2 0x56c4c74b9b8b06 0x2c844518bc89743)) (q (w 0x92c2494b218976 0x2e8e29e853b077e 0x1972590cabd1641 0x198a5d2c64f0ac2) (w 0x228c331c64f0abe 0x12ec0738b210dbe 0x1b7e287875e8977 0xc843a38303091d)))) (q (q (q (w 0x14443af83b107c2 0x2c862c2853b09da 0x296225dc4bb0f11 0x2e8a3c4c3ad1766) (w 0xc0c5434ba38606 0x1e643a587770d1a 0x159c55e84d10a76 0x39c33587cb0fd2)) (q (w 0x2a1c3ed8ba4950f 0x263c32b4ba581ce 0x159c26984d1128e 0x19845d287f50cb6) (w 0x173a3fac7e901ce 0x2f4c5ea8b551742 0x159c55e84d10fb6 0x1fd454387cb0fd2))) (q (q (w 0x2f7a2e7c7f51146 0x1f6c3fac66b1146 0x198e07385cf0cc6 0xff4073861f0fe9) (w 0x12ec2b485cf0cc6 0x4bc09480528b9f 0x7c03b80d28c3f 0x198e29e8339077e)) (q (w 0xc543fac175094d 0x63c3e281b4928f 0x2a1e2e787a8931f 0x2f6a5aac4bb0fb6) (w 0x1e243c04ba58b9e 0x173c5aa86e90ac2 0x2eee2c98a869767 0x1e541448b210d55))))) (q (q (q (q (w 0x2d5437485610f02 0x173c5d98773174a 0x2a1c5dd82c10e0a 0xfc43c44a878976) (w 0xbca3c4c7810ee6 0x2e8c3a34b218702 0x15843c48a870ff6 0x2e943ca8b550dd2)) (q (w 0x1e2607385cf0cce 0x1e243d387431775 0x1d0e2e784bb0f52 0x27123c4c18f0f89) (w 0x173c3a1879b0abe 0xc5443044bb8976 0x22d40558b008b9f 0x39c33585590f0a))) (q (q (w 0x203424747438976 0x2fa43cc83030f72 0x1ddc3a5829511da 0x14ec3a183f107f6) (w 0x15643c280e70cd6 0x1fd23cdc4bb0e46 0xbf43578b270a1a 0x2ac1c586630512)) (q (w 0x19ac2ac8785116a 0x1e9425d879101ce 0xfec3a583f7090e 0x1c243a183f10eee) (w 0x22d4055879b1072 0x39c33585590f0a 0x2e843cc46638976 0x1d2c1f887770cc6)))) (q (q (q (w 0x15643c2874307f6 0x198e25d80e70cd6 0x253401b8a571629 0x1a340c787891206) (w 0x22d4055879b0cc6 0x39c33585590f0a 0x64440e46638976 0x2ac3318bc50c3e)) (q (w 0x39c33585590f0a 0x1942331c4bb116a 0xa5c38a47438502 0x1a723cdc4bb0ab2) (w 0x27f429c47b996b2 0x2e723e2c4ed0a1a 0x14445da47f58112 0x24c448786fa8ff7))) (q (q (w 0x114c5da481d8ab2 0xf8c1d8812b167a 0x148c16b85968257 0x154c5d4827090c3) (w 0x1b4c05583e307ce 0x156455082970e2a 0x23b625d86630ab6 0x207625d82811039)) (q (w 0x22da4e2c9e10b09 0x162c21583bd01da 0x14f438e838b0f8a 0x1c341f887130e2e) (w 0x23b4073865307f6 0x1c623e2c2970f36 0xfc438987c51742 0x39c32983fb0e1a))))))) (q (q (q (q (q (q (w 0x1f1614b879b11da 0x2ac3e28bc10e41 0x39c14b86530da6 0x1e6c25d86630ab6) (w 0x164c16887428f8b 0x1f141fb86530c9e 0x156c07388ed0f36 0x1a423a1c4bb0cc6)) (q (w 0x1b723cdc8030542 0x1e6c371890d0fea 0x1d0c25d855b0fb6 0x1f6c3a1479b8cc6) (w 0x4425247438cc6 0x1fd622586da8f8b 0x1e6c25d855b1445 0x2cfc01447438e86))) (q (q (w 0x1e6e1998339063e 0x198c07382971245 0x13f40ae849091db 0x1f644a9877b0d42) (w 0x9a40548551160e 0x63c331853b1206 0x12ec2ac87430d02 0xb4414086fa921b)) (q (w 0x156438a877f121a 0x243647686630976 0x2ac3a189031721 0x198a491c8ed121a) (w 0x1d0c33a8743163a 0x63c3ec4a239246 0xfc456447d98aa2 0x254c4a54a578156)))) (q (q (q (w 0xb6414a82810d26 0x63c33182d705a2 0x1c741c5879a85af 0x1c64181891f00aa) (w 0xb5c38987170e1a 0x154c42f87d914ae 0x248c511818f04da 0x155c073890d0156)) (q (w 0x1d0c33184bb0ab2 0x9b633187db11da 0xd241b488670db5 0xc8401e84d511ca) (w 0xb2c59042d787f6 0x246c30f82d98b26 0x1d0c33882970da6 0x9b433180e70c9e))) (q (q (w 0x2aba136c4bb0ab6 0x2184138812b058e 0xfdc1f383e30aa6 0x39c32486810156) (w 0x1d0c33184bb0ab2 0x207438a427184da 0xda633184bb0ab2 0x240c43b80a9160d)) (q (w 0x39c32e8369058e 0x9c433184bb0ab2 0x2ac1fb892086d3 0x9c40c7836911da) (w 0x156c4bb827184da 0x2acc1be43698976 0x4cc23a847906d6 0x19c41fb82d706d2))))) (q (q (q (q (w 0x9b413889310c9e 0x12ec2ad80e70e86 0x1f6c5d584ba81cf 0x155c2ad86e51136) (w 0x34a073c4bb01ce 0x162a002c107000a 0x260c366426d9666 0x25044524271951e)) (q (w 0xa0c34742d78606 0x67a1b4c83f0d66 0xddc4c9437d82f2 0x2e2c21685f687cf) (w 0x15c37f44bb88d6 0x1b6e21d89d48cc7 0x1aca372c08b13d1 0x741ed4743938e))) (q (q (w 0xa14382479b8032 0x1f463e8826e8fb3 0x6b240ec08b04a5 0xa5c360483f8316) (w 0x21861218b2c90bf 0x219e029818b0365 0x291244dc5f30635 0x11f453848ed86ce)) (q (w 0x1d0e1428742921b 0x2f42490c3ad0b9d 0xe841ea4923889a 0x133c0b7882c9263) (w 0x250600983ca905b 0x1a624a5c17704a9 0x272a4bbc6a50606 0x264e12f82610142)))) (q (q (q (w 0x16124eac2450aa9 0x13b40c94a23893a 0x2e1c18e4a578b0a 0x6400d825c863b) (w 0x2a3e1228a42950f 0x2d0a550c11516f1 0x22446b83bd074e 0x91404582509593)) (q (w 0x2c1e22689a09603 0x97a58ac9df0f45 0x4c1a34b1d83ce 0x2c860c1895c868f) (w 0x60c25989390fa9 0x2bb61918aec9273 0x27422b7c4d10add 0x2044c34b278116))) (q (q (w 0xe8c1d380a4930f 0x222618c88889667 0x2602596c2451659 0x59c0d8415d82ba) (w 0x296e0408a5a967b 0x49c173806308dd 0x13f41c5874e967f 0x2d5603b82568e9f)) (q (w 0x12925bcc29b0d59 0x14442c44b87899e 0x2e760a588fe9723 0x299a5d0c17710d9) (w 0xa143844ba38116 0x2ea60458b57174b 0x95c12885531281 0x2ea43674941811e)))))) (q (q (q (q (q (w 0x1e925d4c723178a 0x227c2544bab89f2 0x10dc1c4846e8953 0x2ece18283c2913f) (w 0x235a499c93308ad 0x2d644994bbb8856 0xe244fa49338b0e 0x2f062da8606977f)) (q (w 0x278c1988395005a 0xf0c23780c700ba 0x278e28885e2872b 0x25d25e1c24315a5) (w 0x86c1734bc994fa 0x2f4e1fc8568979f 0x21d25a2c0191689 0x5c43364bd58296))) (q (q (w 0x5ac3444bdb82d6 0x21d40078b5697bf 0x2fbe1d18b8097db 0x2fc617b82fb0959) (w 0x3725f9c2111555 0x5c447f4bf5806e 0x2fe601381a297ef 0x2fee17a82fb091d)) (q (w 0x161c5ac844b0d79 0x161c5ac87f497fb 0x2ffe2298b908feb 0x1452600c50b0d39) (w 0x4641734c03838a 0x301e28786bc980b 0x302622185050b01 0x2452605cbdb157d)))) (q (q (q (w 0x4845e749158126 0x46404280c08243 0x303e53e8260981b 0x14c429b83630725) (w 0x18b410b81a29823 0x162a00bc0170036 0xb7413849b39366 0x2086073882084e3)) (q (w 0x20ba308c0e70c21 0x157458b482f899e 0x2b1e2038ac69827 0x2fba1f3c01d07cd) (w 0x121c5c34bef8aba 0x23de07388f6970f 0x2c62472c3fb11c9 0x15dc0dd4b1982de))) (q (q (w 0x1608580048377 0x4aa41ac2fb1069 0x1574444412b87ee 0x12ee4ed84ba9113) (w 0x2b224c9c5611325 0x14f450f4ac9945e 0x1d0e16e8742943f 0x2c82472c4d511c9)) (q (w 0x13cc0dd4b218abe 0x2f3e0938bce8377 0x287a49cc55f1271 0x2e143654a1f8746) (w 0x1ac260ac6890cce 0x2f6c12b4c17965a 0x30660b288fe97b7 0x306e30685b30059))))) (q (q (q (q (w 0x188a60ec505091d 0x6c25845d38ba6 0x22c4a54c1f803a 0xbe046802e9297) (w 0x308618a808d079d 0x233a5cbc08d172d 0x12b257bc09d15ee 0x113435e4c238906)) (q (w 0x2ff614b8bfc984b 0x2d5a613c16b10e9 0x2bc3f147f38fe6 0x90c3f6804f03f2) (w 0x2e2c300846c815f 0x1806583858683f3 0x9840c3818511b9 0x90c44c418784be))) (q (q (w 0x22662198a3e8fc7 0x1b0251fc2970d99 0x1282363c6c70642 0xa744234acf959e) (w 0x2e2e14f8a3e908f 0x20d42498af5091d 0x20d42494af59132 0x2df60de8b7c9853)) (q (w 0x18f6395863d0fe1 0x30ae13c81f70b2d 0x1d42616c559139d 0x1aaa4e7c377139e) (w 0xfd457e46df8dbe 0x18f63a8863c95fb 0x273a5b3c0f916cd 0x4944f549cf86f2)))) (q (q (q (w 0x4944ed49eb8c7e 0x2b543eb4c2f8ea6 0x183c4df80c708c2 0x5640cf4c318b7a) (w 0x30d61d283bc9867 0x269a61bc1f70a49 0xe442374c398742 0x2e4e5c9878c9877)) (q (w 0x30f6042843b1181 0xdb61b6850b1061 0x1fac14f88f50f55 0x23d612289328a17) (w 0xaac1d9850b11e6 0xab4384829f0f56 0x2e92499c7eb0dda 0xecc155850b11ea))) (q (q (w 0x142e3f5829f0f56 0x2d64384824706b5 0x142c36782810b0e 0x24cc14f87ab0556) (w 0x2f343c8450b8fd6 0xd1600f834491eb 0x652499c2d104d1 0x2af455340af815e)) (q (w 0x2bde2b08af6832b 0xfa25d9c4371765 0x4f41a14895912a 0x2c4c537413d8696) (w 0x29ac3404a6f95fa 0x2746064a6b8e7a 0x1fee3fd869895fb 0x1dfa589c08515c9)))))))) (q (q (q (q (q (q (q (w 0x14925e6c6e715fa 0x1f3c25845258956 0x30fe0b8824e8f9f 0x310601881670029) (w 0x159a445c88b0b01 0x310e14f87a7101e 0x164a622c3b107c5 0x200c3ca4c47857e)) (q (w 0xa6c3558b93115a 0x6c2624cc430e8e 0x163c55384b5097a 0x1614288875f1442) (w 0x164c15f82290076 0xa6c3558165048a 0x1e0201dc2850e0a 0x2f0c374803b1652))) (q (q (w 0x2e4c042829b0d56 0xa5c6248c430d96 0x8a614187048077 0x301201dc1950075) (w 0x142c34487a1042e 0x29bc55341958076 0x23fc00180708507 0x74c0e881cf0736)) (q (w 0x109413f82bf0382 0x2d64141813908ae 0xb4c12285850b0e 0x2bf4535413985a2) (w 0x164c09c82d10fea 0xecc621803b032a 0x13820e0c0b705ba 0x163c4ea8497096a)))) (q (q (q (w 0x115c20a84230aca 0xb7405b81390382 0x161c5ac803b0766 0x310c0ca85930b0a) (w 0x7064bf8aa68273 0x161c5ac844b1769 0x19c457e8680839f 0x70408c8bcd13be)) (q (w 0x142c2c982d10272 0x159a09cc1950076 0x26ac364419594be 0x4e43378bfd0d86) (w 0xa5c621803b0a16 0xb4c615403b8fb2 0x70607b8b448273 0x10dc21683b91851))) (q (q (w 0x9fe58a868a83a7 0x1e8a141c4cf0361 0xa0c3ce42bf853e 0x29f412f818702f2) (w 0xa0e32287350ec2 0x97c09f890b0f2d 0x29f42ce87d70506 0x26404a801f0b72)) (q (w 0x303406382010412 0x142c15f812105ce 0x46432287350ec2 0xec375855b010a) (w 0xa6c35681650332 0xb74557829f0d9a 0xa7c08c850b04fe 0xa7c4b94121921e))))) (q (q (q (q (w 0x73e0e781218242 0x269c59f87cd0729 0x1b9c3ac878b0876 0x73c2858b5700ee) (w 0xa0e10882e684ff 0xafe59480991861 0x2f3c1738209181a 0x1a8c34d8691010a)) (q (w 0x142c14189df0c5e 0x14441b9858a8507 0xcfc0cb81b086e7 0x4e41f484190642) (w 0xdcc5da83b1188a 0x24c04e801f0ef2 0x1a0c0b28c0d018e 0x277c12283b30dc2))) (q (q (w 0xa0c5ab80770a16 0x158c09081cf04fe 0x30201dc0b70076 0x277c4f58c2f057e) (w 0x4e610d82090a16 0x3044608b510381 0xec09c86d90876 0x1dc10082090436)) (q (w 0xb9c0e7827f16ae 0xa5c347403b8a16 0xa5c36441b18536 0x4820e7c03b0383) (w 0x1b0a10dc03b17fa 0x21414b86b10272 0xec10d81cf05ce 0xee48781190a16)))) (q (q (q (w 0x19ca09cc1390da1 0x2a6a0e7c6931786 0x2ffc2c382850896 0x73c09c421b8e22) (w 0x1c0c4ef808505ce 0x1c440e2850b0dfa 0x48410d8119050a 0xee01d87430076)) (q (w 0x23ec3d289df0d19 0xa6c35781190a16 0x48601d8ba50076 0x23ca09ccbbb0b11) (w 0x1a2a01dc03b0242 0xa6c3554121853a 0x9fe14f8b788437 0xfbc2b2899d12e1))) (q (q (w 0x6c43f985688507 0xa6c34f42bf8e22 0xa0e01d8283067f 0x1c4461380e30d7d) (w 0xa0c01d86dd0ed2 0x38e13f821b057e 0x38c13fc29b0cd9 0xa0e01d833e81c7)) (q (w 0x24447784890aa9 0x2af40d88a9d0486 0x38e10d828301c6 0x9fa10dc44d0cf9) (w 0xa7c3d340e381c6 0xa0e18a84a684ff 0x1f6215fc4f90ed9 0x38c14f86cd11f6)))))) (q (q (q (q (q (w 0xdcc16e8aae86e7 0xe5614f868a86e7 0xa5c35f437386e6 0x10de3ec803b11f6) (w 0x12265ac8c250b0d 0x161c24bc44d1769 0x38c30084368a17 0x86c2c340e386e6)) (q (w 0xdcc071867f16b2 0x3e45f040e38076 0x9a612182688437 0x2ea21b9c5591199) (w 0x3fc30844378c3e 0x176e15685da8acb 0x19d20c6c18d1481 0x1a0638c869502b2))) (q (q (w 0x22a404081d305ad 0x1e406347118606 0x1f661078c328f3b 0xf5c1ea80a307cd) (w 0xf54050831c87af 0x2b3218ec3a31402 0x16fc29043e787d6 0x14522dfc3070bca)) (q (w 0x248c2c345e586b2 0x14a6294887e8fe7 0x1fd659c8bd10b05 0x21fe3bb803b0cd5) (w 0x2602466c0851651 0x1fa438e87190d02 0x1fb2485c695157a 0x2a9a057c243015e)))) (q (q (q (w 0x136449d49718fd2 0x25ce28d8c229277 0x2a9a4bfc3ad14b1 0x17a4302499d8956) (w 0x15c427a85808c0b 0x27444858aa689eb 0x231404587230e1a 0x86410387f09217)) (q (w 0x242c3e587129357 0x8f45258b7e9217 0x23b6476849293d7 0x2a92500c0831651) (w 0x15d42a640238046 0x29660ab819e9483 0x12ca52fc2190345 0x1a520c0c51f0302))) (q (q (w 0x3245404a6b93c6 0x97c07e80a494df 0x27443544a8184c6 0xbac09782bc954b) (w 0x23c43e44acd85e6 0x1f8e16387e28f93 0x23c610382190b79 0x70a44bc487112d)) (q (w 0x13540d94afd83d6 0x2843e44b15807a 0x12145b1826303d2 0xdcc259845d0a92) (w 0x15640c183191112 0x1c8c48786d286e7 0x222627c848e8f93 0x1e7a4b2c96312c9))))) (q (q (q (q (w 0xb141c0479f954e 0x232a553c2f305da 0x4442354b398876 0x2d160488256967f) (w 0x12040bd81b90291 0x2de626b85668373 0x2641af85bb0611 0x26fc2358b390662)) (q (w 0x21406380c11016 0x104427045bb8876 0x1f12270c5690ace 0x1f1612b824f0aa2) (w 0x2dfe04c810f0181 0x1d25a3c117168d 0x16a42d1807581be 0x9145a640df9126))) (q (q (w 0x2e962808966969b 0x10be2b9842f0b01 0xaf25d4c5b50c45 0x2eee17982ed0456) (w 0x2cfa48ec3fb1239 0x11dc4e04b3f8876 0x2f3e01e81b6979b 0x33630f80cd103d)) (q (w 0x1fc238dc1690e35 0x237a5e6c5a9179a 0x241c21c8bd189f2 0x187a483c43909f2) (w 0x187a174c2e90bea 0xf4055891d103e 0x174e2e98520923b 0xbb4116c22d0579)))) (q (q (q (w 0xc459e4be1959a 0x1dfc13286e68063 0xfa2132c6650d0e 0x44c0604b3d8aa6) (w 0x13e42974bfd8132 0x3016013887c97ff 0x16e0cf805b0341 0x2052606c4331869)) (q (w 0x1fa43cf4815848a 0x138e25584e28fd3 0x137a192c4ab0649 0x12ac19344df8956) (w 0x121e243879e864f 0x1e7a25bc4b70f3d 0x12d43cf44bd897a 0x1306260879e896b))) (q (q (w 0x1e7a261c4c30f3d 0x13243cf44c7898e 0x65e25581968993 0x1e7a0f9c4ab03e5) (w 0x13443cf44cd899a 0x135626a879e89a3 0x1e7a269c4d30f3d 0x132c3cf44cf899e)) (q (w 0x12e625c879e8997 0x1e7a0c7c18f0f3d 0xc843cf45238a46 0x6460c8879e8643) (w 0x1e7a414c8290f3d 0x21b43cf4885910a 0x128e251879e90db 0x1e7a0ffc1ff0f3d))))))) (q (q (q (q (q (q (w 0x27643cf49a39346 0x2196432879e93b3 0x1e7a0fdc1fb0f3d 0x3cc3cf4abd957a) (w 0x20c6418879e81e7 0x2b424acc9590f3d 0x12ac55a4ad18956 0x246e48d879e956b)) (q (w 0x1e7a262c4c50f3d 0x2ebc3cf484b9096 0x281e503879e975f 0x1e7a4c7c98f0f3d) (w 0x20bc3cf48e591ca 0x240e481879e905f 0x2f62429c8530f3d 0x1e243cf4bd98956))) (q (q (w 0x2bb6576879e8f13 0x1e7a416c82d0f3d 0x2e843cf4b87970e 0x2c96592879e9743) (w 0x1e7a461c8c30f3d 0xdb43cf48c7918e 0x2256255889486db 0x2ba58acb150f3d)) (q (w 0x225c3cf40af8956 0x15be2b7879e912f 0x30da0c6c18d0f3d 0x12ac270479f8956) (w 0x12ae255899e89c3 0x161427689ad0a65 0x26b61078530933f 0x216a611c0831421)))) (q (q (q (w 0xafc3b8485b8032 0x9c4b280c2857f 0xc6c4f649659406 0xf9e22883e693db) (w 0x309624384cb0949 0x1c72613c1591161 0x30ae3818c299022 0x30be22a844d0eb5)) (q (w 0x68a618cc2b0f49 0x17620e3c1a1038e 0x30ce5dd8acd0252 0x7b4082806b00a5) (w 0xaec5848c3785da 0x31163ed87a49887 0x18043c74c498dce 0x313655a87e89897))) (q (q (w 0x296258ac18f1629 0x25341784a59841e 0xb0414586fc989f 0x2e9e5d387910b26) (w 0x31c061811711b9 0x314e3ed879098a3 0x187c09782c3106d 0x89408148378aa6)) (q (w 0x2c2415d887b05da 0x2c26226858690f7 0x1b0a62ac16b1689 0x1e4262bcba70f76) (w 0xa3c0af4c598fd6 0x1d45d3863f0e5a 0x752396c76b0cbe 0x201c1138c5b9122))))) (q (q (q (q (w 0x124439681530d46 0xc0048075106a 0x5ac43a86fd01c2 0x18fc3a98925060a) (w 0x1dac62b80770332 0x314c370865f18aa 0x2dd231fcba70d86 0x13b427e86a3044e)) (q (w 0x1de231fcc570c7e 0x106419283e115e6 0x2c6426784db0e7e 0x18fc3c388bf0aa6) (w 0x1dac62b85630cbe 0x1b845d386c318aa 0x22c361463f98a6 0x18fc3c5472d974e))) (q (q (w 0x20a231fcc570e5a 0xabc173478b87da 0x18043b548298412 0x18fc38b878f0076) (w 0x1cb43dd463f8cbe 0x18fe31f8ba70d86 0x22fe0e28ab10f1d 0x1552492c2431295)) (q (w 0x1cb44f44af3890e 0xb9a5bacba70d86 0x5c440e4c538842 0x315e23d8554903b) (w 0x7ea136c3b704d9 0xede1f8832309ca 0x2742272c5870f1d 0x1cb453349d18e5a)))) (q (q (q (w 0x2ac262ecba70d86 0x317445f4c5f838a 0x22fc4e886a2917f 0x1f32351cba70d86) (w 0x1b8450183bd18b2 0x1a8c32f8a61010a 0x1b0c3a984e50856 0x1dac31f8683174e)) (q (w 0x5c428a463f9896 0x95c2c28b59093a 0x3c5d386c30f1e 0x1a0e31f878d0ace) (w 0x2252351c0851149 0x1e1c3f48ad11506 0x93c4d285530d46 0x1dac272842b0d06))) (q (q (w 0x312c20a85670e7e 0x1e345d386c30cbe 0x21456146838c7e 0x1a0c5e987790ed6) (w 0x1e34272865f1896 0x18fc3c685690c7e 0x31745c284e08d07 0x1e345d386c30d06)) (q (w 0x5644c044e18c7e 0x1dac181892a8d47 0x13842b787cb0e7e 0x317445187870ef2) (w 0x1e34272842b0d06 0x1416d44e18c7e 0x2dd43968b0104ae 0x163c0fe803b0cbe)))))) (q (q (q (q (q (w 0x2ed422685930ed6 0x2e9c361858716b2 0x138438b878f0f22 0xb6e0cc80e2800b) (w 0x90c270c09104a1 0x16440e6895e89cb 0x21d41608b4d05d6 0x263a2b7c705039b)) (q (w 0x2fd231fc4d5007a 0x8f4520465f825e 0x1b0e26d888c8d07 0xd7c18386050725) (w 0x68c01085a88c0b 0xa7c00246e1943a 0x1cfe08288488e5b 0x187c0c585fb103d))) (q (q (w 0x1d4e01b8c4e8bf7 0x1e42002c2930009 0x1600286fd1022 0x16002872d0e2d) (w 0x11ba37ec09117ed 0x12b21c2c385087a 0x1d92256c37706f6 0x151c2564717933a)) (q (w 0x9c19b44ad87aa 0x1dae1bb83750e5b 0x1de61bb837515d5 0x119a3c3c09d07b5) (w 0x1d523c6c0050872 0x103c3c647798ef2 0x24123c6c37906ea 0x102c002478f8556)))) (q (q (q (w 0x1e4655b830a8817 0x85c387813305dd 0xaac3ac89e50402 0x24c05586d90c22) (w 0x21263a883ad07c6 0x11443a88931078d 0xde41bb840307ce 0x119c07789da87cf)) (q (w 0x1c3a228c37906ea 0x93414c807701aa 0x56c0a7879081ab 0x152c1d5809301aa) (w 0xf9c1ea83db0ec2 0x114400284031092 0x18e41bc83770766 0x39c17e8727069a))) (q (q (w 0x1d6410b89e481ab 0xa3437a88110e1e 0x1b621f3c7610eca 0x4ac04980ab0c22) (w 0x164c2c782ab03fa 0x119a095c3e70eca 0xdd43ac852f101a 0x28c21f3c37906f6)) (q (w 0xf9c3b084518872 0x1d344e7812b000a 0xcdc199801f01aa 0xdd4073872d0cb2) (w 0x16343b040d586ee 0x14bc21584ed09f2 0xdec1ba875908ce 0x28ac3ac412b86f2))))) (q (q (q (q (w 0x133c418863989da 0x19ec38b812b0eaa 0xbf4199412b81aa 0x4ae1bb83750256) (w 0xbf418184a30ea9 0x1c9e1bb83750666 0x1d823c8c169112d 0x1e443aa84f90f7a)) (q (w 0x84434d87270e9a 0x1c5c51589e509da 0x4ac00280d50cf6 0x204437a42118eb2) (w 0x1bd63b08765051a 0x1c3c09580050f7a 0x1a6a095c6390422 0x35433d871b0542))) (q (q (w 0xc0c3aa848705fa 0x1d341ba83770666 0x1c3c37a87170256 0xffc00240d58422) (w 0x84620080048257 0x121fac3f50009 0x100c00243ff881e 0x100e22980048803)) (q (w 0x12207c44f0009 0xe5c00243998732 0x113e2388004872f 0x12206c40d0009) (w 0xfdc00243f387e6 0xfae1f5800487ef 0x12099c1330009 0x112c00244498892)))) (q (q (q (w 0x4b609680048897 0x1209ac1350009 0x11cc00241318262 0x11c623a800488a7) (w 0xe6a002c4790009 0x118c1cf439b88c6 0x10562318414873f 0x4ea22bc46308ad)) (q (w 0x118c09b413b88c6 0x105e2318416826f 0x104a20cc4630831 0x101c5cb441388c6) (w 0x10de026843688c7 0x2e02083c1070e7d 0x54c0dc44738aba 0x11d606a87108373))) (q (q (w 0x61a1ebc56107ad 0x158418e41878abe 0x11e608d85ba863b 0x100c2b0c44b1769) (w 0xf9e1f385bb8b0e 0x30b231cc4d10acd 0x12b237ac37906ee 0x12b62ae837906ee)) (q (w 0x1622388c3ff0ad1 0xfd42b445898806 0x1c9e0fe85248e37 0x1b6238806d08a5) (w 0x114e20784491769 0x42c0fe805300da 0xeb41f185930b1e 0xc84545406d87d6)))))))))) (q (q (q (q (q (q (w 0x1b603687648217 0x2ffa1e3c453078d 0x213a39fc37b06ea 0x28943dec4cd090e) (w 0x11402184ed09f2 0xd4c1a8834d008e 0x1ce438b83e70ec2 0x15a2406ca2b01aa)) (q (w 0x1cfc3ac48318422 0x1cfe3aa83e70ec2 0x20ec09a80670009 0x75c0ed879f0b2a) (w 0x1404100869b02e6 0xdd429789e509da 0x1d641f3876106f6 0x1d6439f880d0d76))) (q (q (w 0xe8417e83c680cf 0x2e8439c83d50666 0xde41bb837500ce 0x1d442ac880d0d76) (w 0x1b439f88310eba 0x1e42033c7650eb2 0x85c34d867b095a 0x14bc4f284ed0a02)) (q (w 0xdec1ba80670e1e 0x1d64036873f0ea2 0x19ea033c3e70ec2 0x27401386d9164a) (w 0xc8c25683db066e 0x100409586590e72 0x20c43ae855900ce 0xdd403687510e7e)))) (q (q (q (w 0x14ba033c37906ee 0xdd43ab833311b2 0x119a036c37b06ee 0x19c1bc83750882) (w 0x15a2033c3e70ec2 0x1d843b586590f1a 0xde6033874d07ce 0x19c3a68a9d0ef1)) (q (w 0x159c26b873e878f 0xf541bc873887ab 0xf5439c83c70cf6 0xde4036875c86f3) (w 0xde437a875c80db 0x2ed21bcc0670e9a 0xf8424f83b1061a 0x114429783f309da))) (q (q (w 0x1d841bd83750eb2 0x19c3a684cd07ce 0xd441bc863d0642 0x10c0238045069a) (w 0x1b43ac404386a6 0x1ce406a86bb02da 0x13b452840458086 0x2e9451582fd0d36)) (q (w 0x1d841bb83750666 0x1d6406a86bb07ce 0x10c39c80450cf6 0xfcc1f04043890e) (w 0x1c5c021873e808b 0xe6409a80048087 0x11e0968052800b 0x17bc2fb831b12e5))))) (q (q (q (q (w 0x1184021860d0c16 0x147c102853680cf 0x3560b687fe80db 0x1a52102c2930da1) (w 0x1942186c64b0076 0x109c2aa434d850e 0xd4e1d18c5286a3 0x8ba1bac3990685)) (q (w 0x10c3eb422f809e 0xae602182b886ef 0x23721bcc0430b3d 0x10c49a437b8086) (w 0x5860218160878f 0x16a21eac0431311 0x10c2fc43e18086 0x109e021896887cf))) (q (q (w 0x122228c0430b6d 0x10c2dc40498086 0x12b602185bc893f 0x17fa2cfc0430b59) (w 0x10c2fb45a98086 0x169e02185a68b5b 0xd5a2cdc0430b35 0x10c4db43578086)) (q (w 0x16e602189d28b6f 0x25d22dec0430fe1 0x10c52e45f78086 0x17fe0218a088bf3) (w 0x21ca1e0c0430781 0x10c3e6463d8086 0x19ee02189ca8cb3 0x2ba234dc0431335)))) (q (q (q (w 0x10c10e46bb8086 0x1b660218afa843b 0x287a37ac04310a1 0x10c550470f8086) (w 0x1ce602189928e2f 0x2f2239fc0431069 0x10c0c3474d8086 0x1d4602187be830f)) (q (w 0x74a3aac04315e9 0x10c4da41d38086 0x1d6602189ea8eaf 0x13ba3aec0431355) (w 0x10c47844ef8086 0xdce02183728ec3 0x37a3b2c0431799 0x10c4b240df8086))) (q (q (w 0x1de60218c508ed7 0x178a021c0430dc1 0x146426046e18806 0x1efe2d183e08f1b) (w 0xb23e6c7f30e25 0x17a41f345e78bce 0xeb408547d7860e 0x1fc610c867a8217)) (q (w 0x15523f9c5f10c1d 0x2a3c35747ff8486 0x203614982a70e12 0x1eb61d784490f59) (w 0x20e241ac44b0c11 0x4d415e48399886 0x1afa424cbbb05d6 0x213e03b808316e6)))))) (q (q (q (q (q (w 0xdea428c5850ee9 0x2fe44b18203041a 0x2172439c183004e 0x2d6441a48a38a0e) (w 0x13e444548358b0e 0x4b409a8052917f 0x23761228c3e91b3 0x249a478c44b0b0d)) (q (w 0xd6428949278642 0x144e292858e86b3 0x24c646e82930df1 0x1ffa49ac5510d85) (w 0x26923ffc49108f6 0x16723ffc7ff0296 0x27ec24f837900f2 0xde62ad8a4b1126))) (q (q (w 0xacc30788cf08c1 0x292c11e89790b4e 0x12fc4aa42b38ab6 0x75225fc83d0592) (w 0x1f040e182db0462 0x163c25f81fd0e26 0x95c00487770b26 0x196c46e8171134a)) (q (w 0x213c06345a7964e 0x29341bc867f0bce 0x11bc23583910566 0x196c08d88b7087e) (w 0x169c3ff86dd164e 0x161c215844b0846 0x1dc43b686090836 0x24c43ba850d0a22)))) (q (q (q (w 0x237437c863b0e52 0xde65e187008567 0xb1c4b085d905d5 0x161414987748b4f) (w 0x1c0615988dd0df2 0x4d42ec883b05d5 0x29e415f47ff825a 0x1c0427685850eea)) (q (w 0x121c00684a6857f 0x4de03581368e03 0x213e3ba82bf1561 0x14e44be83310c09) (w 0x56410781a5092a 0x4d4179433189fa 0xe2c1c485be8c0b 0x14c452984f7092a))) (q (q (w 0x56427e83310a72 0xe02198ca7f041e 0x91417582ed00a2 0xcfe15f833e8b7f) (w 0x237615f82910d3d 0x1c4c46e81cd0df1 0x15b246ec777067e 0x213a2b6c4dd0816)) (q (w 0xc5c264484f91ba 0x1540c3493182f2 0x121c0b686c2830f 0x257e15e827892ab) (w 0x213a4b2ca33109d 0x213a4b4c773153a 0x1cea4bac77316f2 0x1a7c107897517f2))))) (q (q (w 0x1dcc3f48183057e 0x25a433f8771109e 0x196a4b2c9650dba 0x259642789651746) (w 0x14c40a584ed13b1 0x25640bc8519033e 0x158c20c84cd110a 0x25a64928959890e)) (q (w 0x158c4b48925082d 0x104c26681fa882f 0x105c0cc84870ac6 0x213c15f869f041e) (w 0x20bc9650ee2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1823994135250616326),(2,972888033383817312),(11,92366560567303),(17,436889297707253777),(20,1188972293469110281),(21,1188989885655154697),(22,1188989886728896521),(23,972894628239057041),(24,8560081978854747717777),(26,1031438677367636137),(29,5704785945),(33,89843684283268340711779820202187607392262),(34,968389382096076896),(35,869290396399829088),(36,1823983139865886726),(40,102816283893919),(41,11678236816),(43,102261359853621),(44,53332622319625),(45,22542538801169),(51,19608405105157085165894528872596652062),(54,508963388110790701),(58,382838407610703891),(82,10256777031044749778962),(83,10256777044239291965458),(87,7896030721796574740583),(90,65289890285401574774874257),(102,8006756223334684565657),(106,815244452360388652),(111,160627401572923296875751146364843774312454),(112,50033483800596),(113,1148483880039546905),(115,974901),(117,59380406312996),(120,6510329877),(121,8449577170191993077862),(123,53332488216599),(129,97318457319579),(131,102816619438239),(132,7933045816470653837332),(133,118211795820646),(144,1134999469436543016),(149,119311307448416),(150,106113677910112),(152,88520954880096),(153,106113677860960),(154,106113677795424),(155,797225655335059553),(156,9335115397541893799956),(157,864779649745551457),(158,65289890402512759688601736),(160,10773348929249107869733),(174,4169419070954866647085),(175,163423802844818829280737902598),(176,170159296342070068353503568759167069077510),(192,4353940564782893883433),(195,43827361287581155709042713),(196,10847144912193109418018),(198,9408857408767146664038),(199,100616656707686),(200,100617059360870),(201,486444289657053225),(202,1121495270107447348),(203,100067236438119),(216,12081004609),(220,30527553908795554704728099),(221,4169446102449913290797),(224,12080513089),(227,24741763399688),(230,140200686084277),(231,6863013053661456990248),(233,250093207818249693758031544326),(249,100067035111527),(252,117269937010192386619605008),(253,8560307172580884021350),(255,71938096822548198619160678),(258,102266796220470),(264,136903762026592),(269,34636696854536),(270,158471136067117589551607054342),(271,122105640140007374858846224),(276,102262634979373),(278,869299743993766057),(279,97318323159199),(285,454892702174224403),(301,19042611016973841802141704),(302,34088551759894),(306,64684910866759646027055207),(308,104465887043750),(310,76473265408738382380826645),(312,138550948823105),(319,138555109081153),(321,1062975421309165732),(345,8744711553576743043156),(348,19042721724462630468452358),(350,106115691405456),(351,116560380665940),(358,102816619552937),(362,17114292383),(363,454914145604149284),(364,140200685936800),(365,1148510821765619737),(372,869297544702042265),(387,1459212463857270853),(388,1459221259950293061),(389,1459221260487196741),(390,864785696656367660),(397,179226167279687),(398,20106642474785449706552222263326031878),(399,179227241136199),(400,118210990497894),(401,14362935495),(402,13423403111),(403,14362927207),(405,35666890761363059643064389),(408,4169419070403902808105),(415,116560379936833),(418,8560226109437931724809),(419,8560262138234951475336),(422,837753101963763736),(424,124259512238235),(425,391859901187997744),(427,1824016129241743426),(428,138554371768539),(429,995407680587129010),(434,46734747738132),(436,102266662387777),(438,1139538264443166822),(441,2454426607009606097556889946890246),(442,65289410742128094764662880),(443,2656538334189280428041),(444,9408960980014106779817),(445,19949305372673765667954704),(446,91812442480676),(447,423386199433338905),(448,106114751733918),(450,563003284903239712),(457,12396644407632368042000),(458,138549739921448),(459,114912723607648),(460,114912455172192),(461,114912656949345),(462,131403519107230),(463,114912656490593),(475,41210692818336514482794452121692610662),(480,17614238565688349123615164721960976390),(483,34154478955102280763031558),(490,163424709612975018497682907156),(491,252568180981081323446043262992),(496,1783450743219552262),(499,1783483732595408962),(501,119311441764448),(505,119311441666144),(506,136903762042976),(507,119311441272928),(511,136903761535072),(512,119311307055200),(513,139103053652064),(517,136903761928288),(518,119310501748832),(519,121510330736736),(521,9150562459341049888865),(522,8006850814871858249825),(523,4401812786409600790190359753424937),(524,9150562458240732561505),(528,5704925217),(531,19949305350158516310171664),(535,68726725288027),(539,139648782508177),(543,62128917159968),(548,121510733455456),(549,139103053766752),(551,121510599204960),(552,1751925545827958790),(553,14832803936),(555,995415378645057633),(559,1765463836863447070),(560,1576312102422495262),(561,120960574890137),(568,120960775880800),(569,463922444504809545),(570,30528955996465790372315142),(571,119989614136321549866778630),(572,3689785711190469959705),(579,15369789542),(580,139102516576308),(587,139103053717708),(591,1765436344710070278),(593,8707894634869326946406),(596,71335183677927803335647252),(597,16040468583),(598,1805968741356404742),(602,131407277744230),(603,128108339716198),(604,131407277514854),(605,118780872923781789446062112),(606,131406874599526),(607,77076142303934856794767500),(608,1071984269831225446),(609,1071984269830963302),(610,1031433177661751398),(611,1071984267951915110),(612,1071980969417031782),(613,136904835899494),(614,128108474212454),(615,128108473950310),(616,136904835670118),(617,136904835407974),(618,128106594902118),(623,1117020815994978407),(624,14295670962),(625,1117020814115668071),(626,14295687349),(631,14610330273066020192322),(634,68726658211932),(635,58830650449961),(645,16980287692),(649,17114185831),(656,1648378493627318318),(657,140203772993638),(658,16040444007),(659,17047609518),(660,34156250072246625629446180),(671,102262970974261),(688,139103053643872),(690,427876053152079903),(694,136902687924320),(695,1148524019999244346),(700,495452588020785193),(708,139104060285024),(716,1751936541212688390),(717,1751958535203815490),(718,1769950939722170374),(719,1841997538375368710),(720,16711630906),(721,1787965338231652358),(722,972864940955304072),(723,140200686051501),(724,1837526928123854914),(725,1842008533760098310),(726,1769972933713297474),(729,3252489),(730,3350793),(731,2150158272886626212480041504374800),(732,118781131196211020866011172),(733,2072672),(734,262470491963644309505084358662),(735,869299194237984937),(736,3763523139640452431888),(738,3252503),(740,7969817686545936883848),(742,3252517),(743,1031443076219551897),(745,1328622920084013102),(746,3219755),(748,106114751766686),(749,463906499706937385),(753,119860459208768),(754,130307430506668),(755,25390246441303525526994953),(756,3252549),(759,3252551),(760,3285319),(762,102816619552941),(763,292173798835017376867608109072),(764,14610105065593773359110),(765,58337423097463289532391577),(766,3219821),(767,18777556473199826639674380112181272582),(768,2072789),(769,1947311891209171793384306588647430),(770,106114684428384),(772,119860996178004),(776,34088551882774),(777,1837520880809984030),(778,990909029164671124),(780,7674638261117061832844),(783,106114550341785),(784,1819515279467397166),(786,1787965339506991110),(787,869299193298362528),(788,97318390276254),(796,16711753830),(798,19345137664821423367127046),(799,7416460412975978848358),(812,3062438769652003971088),(815,7969862727489610219665),(817,125356808290357),(829,19949305350158516645675024),(830,119860459012136),(832,8412580083309285474341),(833,4612217497064990793783),(845,15053020599040051159106),(846,119860459044908),(849,4169419070954866581545),(851,9408663734191557648528),(861,262473817026188621641226010630),(862,119860459110452),(865,1031448572972048548),(867,7416487432919978786868),(876,163424709797464981081071755273),(877,53332153114677),(879,9150652539580336504876),(880,9335047916674335113280),(882,12282405017),(890,2292182186669716159834600509743110),(891,140203706032303),(894,117110539198637),(896,1062975417147826278),(898,12483231802),(903,18777434771313053262923115437846970374),(904,16711360608),(907,15089873537195483340806),(909,16711868512),(915,16040583271),(918,360328107062009881),(924,215421516399323799823862448144),(927,3726688208735562776582),(929,12483723329),(934,7971279148033941493983188487372806),(935,4169419077551936512045),(936,32039854976030798694727686),(937,58337423097463289263890569),(938,2535551290036872328000071144718342),(939,277330608654923735874344075280),(940,2393487759149767946047280807821328),(941,14631403632),(942,2292174755704602402217194485432326),(943,136354073247864),(944,14794797680813739851782),(945,138553096503420),(946,153824413177316021212194034775603890225158),(947,124808999780502),(949,22065331425907433367871508),(951,17047175221),(956,19949305372673765667930120),(958,138550948364341),(963,4353854987593880887321),(964,7121267468501817434214),(965,7933059333877948137574),(966,1044959371652358246),(967,106114483298367),(968,1062975417752035430),(973,64877494984711),(974,17593863921672),(975,16040419431),(982,8449595192838920413280),(983,53332421566496),(984,436896996973273119),(985,508963389318815791),(986,4353823461296977666073),(987,391858252256043033),(988,139102852055084),(989,12148088980),(990,1062975420436652134),(991,19948973277235043874504710),(992,864796144299327633),(993,855784545655709849),(994,127558718234788),(995,120410953269398),(996,105565666148406),(997,16711852185),(998,139101106503744),(999,4706086054155492742240353275658260),(1000,7010586999660775391376),(1001,117110136406169),(1002,495452587550883862),(1003,32039855012065095822385218),(1004,508962286250303526),(1005,17114341559),(1006,508960090381426713),(1007,4353927053985890885673),(1008,2072685),(1009,9408807857626910466201),(1010,53332622876737),(1011,136904768659609),(1012,16711983206),(1013,2089023),(1014,963870937517965464),(1015,138554371711148),(1016,279794398183882130540982419474),(1017,2875719),(1018,1139540462392574016),(1019,1044961020786139300),(1020,136904567357609),(1021,9335119974268909715500),(1022,136904567349449),(1023,1148524019462709344),(1024,69218419556783805007446152),(1025,16980418733),(1026,797230050293841964),(1027,7121258459103539544200),(1028,136902687924377),(1029,53332018757652),(1030,139653346140285),(1031,9298280537558256099353),(1032,17114341563),(1033,16912957485),(1034,1148524020402397338),(1035,105784588312519601408966686),(1036,8560158545546373832840),(1037,563017030879158357),(1038,99517749108889),(1039,869295345141883030),(1040,34088551882790),(1041,140203706032311),(1042,56631627382820),(1043,30240126828564),(1044,508942495712141344),(1045,88521357598816),(1046,1031424931324297318),(1047,1031432078418583654),(1048,16711852128),(1049,6715425583124864860180),(1050,139102448779348),(1051,7785395294450169946265),(1052,106115422937255),(1053,140200686117008),(1054,140200685969568),(1055,6752301060730723270792),(1056,140200283398294),(1057,2072669),(1058,106115624198313),(1059,138550947881005),(1060,869297544232280160),(1061,968389382095683686),(1062,16980344941),(1063,125358554128468),(1064,129756600172628),(1065,1044935730676441190),(1066,531476438915391510),(1067,508966138030718993),(1068,508966138030858257),(1069,25994340335145330506129426),(1070,59380540940324),(1071,117659824472129),(1072,100617462030489),(1073,990912329042010308),(1074,7121267469050499432550),(1075,70124449807177977412321416),(1076,1044961022799683753),(1077,124259244089522),(1078,1031441426146426982),(1079,1139531116543770772),(1080,104466155479194),(1081,255037713424214244062587461655),(1082,12550840484),(1083,869299193029795985),(1084,2072787),(1085,106115422937257),(1086,463901000940683272),(1087,139652205051969),(1088,64874877435911),(1089,463904850171019305),(1090,1031442525658071142),(1091,968374537145335961),(1092,563012082607079492),(1093,563009333827960868),(1094,1044961022799585444),(1095,328785314464317460),(1096,12483649703),(1097,531457195314110505),(1098,1049456924771401831),(1099,1062975417483559014),(1100,68725584339012),(1101,224306144018503),(1102,328785314934104084),(1103,508960089911697440),(1104,436889298781020180),(1105,563006585048506404),(1106,454914145604149268),(1107,454911396825079828),(1108,454910296172298260),(1109,508963389520060452),(1110,454916894383218713),(1111,9371972926721148485729),(1112,486444290798067748),(1113,486445391383535689),(1114,139650191532151),(1115,508960090381426720),(1116,508960089106317320),(1117,436895897998401561),(1118,1031423832416952468),(1119,563012082607030308),(1120,50583374045204),(1121,855784546461098086),(1122,16711753881),(1123,136903694819430),(1124,117110136520857),(1125,53332488618009),(1126,436896998315450393),(1127,391847256133091353),(1128,91812442480648),(1129,15053002578593355210760),(1130,118211594469399),(1131,414377898519330836),(1132,106114550341728),(1133,454893802491289620),(1134,116560380272724),(1135,563009333223923732),(1136,91818415226921),(1137,563003285440184340),(1138,7933005282983690838118),(1139,454910297112125460),(1140,382835107532316680),(1141,7969952814327443783833),(1142,2211032740307749680867544660066310),(1143,116010624819348),(1144,16980336736),(1145,17047126081),(1146,139654957080672),(1147,30240126844950),(1148,16711852233),(1149,102816485318825),(1150,454892702644117512),(1151,102816485245076),(1152,17047126141),(1153,855784545856962662),(1154,106115624181929),(1155,4612194980717128228917),(1156,391843405828882440),(1157,1121501872479477824),(1158,563006585048506409),(1159,17114292407),(1160,508966138030923824),(1161,125352715067437),(1162,680108420758151238),(1163,67626139820100),(1164,17114341520),(1165,140200685985894),(1166,7933005281335363051673),(1167,140200551833744),(1168,1031443076353794201),(1169,1139532216055365696),(1171,8154447287659701805158),(1172,4612172460519632576532),(1173,50583374045252),(1174,680108418610380838),(1175,106114684551231),(1176,1071980962973802535),(1177,1148520721599053990),(1178,1031434827600306340),(1179,17047715893),(1180,7969961774242463146025),(1181,9187541524126652276905),(1182,131407545245776),(1183,17114316911),(1184,118761551470745),(1185,140203706032315),(1186,414377898519330841),(1187,1062975421309165741),(1188,106115691372656),(1189,125906229543065),(1190,106115691372688),(1191,106115154411564),(1192,1076425189040603174),(1193,95119098560657),(1194,1031434827734524006),(1195,508963389520060457),(1196,311734707770208295680915564943811887366185),(1197,1148524020133920928),(1198,531485236082286630),(1199,869297544366473360),(1200,17114259615),(1201,247722721268752392),(1202,116560380231764),(1203,508966136889843753),(1205,1747442840008982597),(1206,12752158772),(1207,4169401049959085973529),(1208,17114800357),(1209,531486885618180166),(1211,8412616112100734443564),(1213,4169401049958951755801),(1214,62129654865929),(1215,120960776331477),(1216,4169419070954866581540),(1217,138551351525429),(1218,1076422440597069897),(1219,50583239565331),(1221,328789163828871193),(1222,436871705521192977),(1223,70124818805112594830000230),(1224,463926291654434857),(1226,109406776270916),(1227,25994561772653001140486150),(1228,131399223705648),(1230,2089063),(1231,1148557000784347184),(1232,139103053758677),(1233,1144040213863538790),(1234,12282405028),(1235,53332018872345),(1236,508967237542551600),(1238,508967238280519721),(1239,6752323508901280686088),(1240,486444291670253609),(1241,9335083946572611223604),(1244,140200686051504),(1245,106115154419872),(1246,17113669695),(1247,53332421550100),(1248,62129588445220),(1249,136352395354232),(1250,139095737925676),(1251,12886425653),(1252,1135006622973657132),(1254,140200686051488),(1258,124258908332213),(1259,52232909922324),(1262,4169419062158102487081),(1263,508942496181854240),(1264,1139541005369638956),(1265,9335119974268373672000),(1267,436899747496984607),(1268,12282405012),(1270,98531808194111718644039715),(1271,436900847009046560),(1272,819722210310119483),(1273,328785315336847385),(1274,18777597010780121137247816918388310022),(1275,90712930852902),(1276,62128917282833),(1277,59380406231075),(1278,864785694038827049),(1279,819754096349077556),(1280,436896996302168089),(1281,22541666254865),(1282,202684525636100104),(1283,8781668110260619231334),(1285,1148524020133937302),(1286,4353697344013394501654),(1287,247607957051759258753852129286),(1288,53327991848980),(1289,26391030816776),(1290,12147916837),(1291,98531808194118316653608998),(1292,16616688715105562240558637675763007494),(1293,247724370804678691),(1296,124259512541362),(1297,139103859155109),(1299,108311895253074),(1300,69219341839917902650318868),(1302,100063477383175),(1303,6174711875),(1306,563017031214661709),(1307,508936997617082376),(1308,328801260268757017),(1309,436879402505281544),(1310,97314363261036),(1311,138550545711169),(1313,125906229543085),(1314,25390246441303525124358150),(1315,436889300727177233),(1316,6510215189),(1317,531457195313979417),(1318,59380809375812),(1319,7121163823029634252808),(1320,8707894651363544965293),(1321,61026049794084),(1322,4501537032622934736915),(1323,1139466235625775145),(1324,508935897971236902),(1325,46733808017427),(1327,508929300431511560),(1328,1499317),(1329,4612194980717128228937),(1330,100617461989524),(1331,15369412756),(1332,64987511328616117458698392),(1333,9335119974268372779052),(1334,486444291267928132),(1335,100066363891861),(1336,563005485335552041),(1337,436871705521209361),(1338,463901001410486280),(1339,1062975418154647701),(1341,959369537115160729),(1342,1769950941131726854),(1344,688330328327437770552456183826),(1346,138551351017525),(1347,4161200135),(1348,905319193217540233),(1350,17047175293),(1351,125906632220845),(1352,19607857388478132929523073890685960198),(1353,7859258841836089974932),(1354,824254399589310608),(1355,990910679572963476),(1356,8449581680388623073428),(1357,119860459159610),(1358,16711983273),(1359,508960089911664705),(1361,382819713698390024),(1362,99515735343148),(1363,106115154387104),(1364,69219341839917901845012500),(1365,508967237810782253),(1366,16980484301),(1367,16913006645),(1368,16980410540),(1369,106114214789265),(1370,17114341479),(1372,4169428084752130842692),(1373,1049464070926041191),(1374,16711491686),(1375,12148048025),(1376,2150175607069896720337866078683142),(1378,436889299586457625),(1379,117112082866329),(1380,14647129172423903354886),(1381,495452589698629654),(1382,106115422879897),(1383,129757943210210),(1385,99517749108905),(1386,508960090515644448),(1387,108309143920738),(1388,68726725304412),(1389,463918595744276488),(1390,7969961829221131354137),(1391,127554691580053),(1392,116558433525781),(1393,65289410742128095838478472),(1394,68725315903508),(1395,563009333827960900),(1398,75264081843676708735352934),(1399,973046562987099060803037364230),(1400,4353895519991534002198),(1401,125908175700070),(1403,391851654649405465),(1404,4353823453049633685526),(1406,12483698859),(1407,3800421132487614603289),(1408,12550840473),(1409,1044961022799544357),(1410,3209981194294838632456),(1411,16980353237),(1412,16980336853),(1413,125907571703977),(1414,127554960040081),(1415,127555161366694),(1416,17114259600),(1417,68725315903513),(1418,7416415369282788204646),(1419,4353895527688249614374),(1420,1044961019846533269),(1421,508963389520125997),(1422,4353931535042644164655),(1423,508967237810774061),(1424,495452590638030889),(1425,106115422937254),(1426,1031433178601300070),(1427,12148121753),(1428,436896996301938708),(1429,8449581680390569533588),(1430,102816485286041),(1431,4353873004192218964018),(1432,463926292661215268),(1433,10256772556582583205911),(1434,508942494772543524),(1435,17047437516),(1436,53332018855961),(1437,463901001544704022),(1438,118210789007510),(1439,53332622876703),(1440,486445391383207977),(1441,119988322805682997972582406),(1442,14295670948),(1443,22541666271249),(1444,486444290798067732),(1445,1031445275242553492),(1447,6678284364016685645909),(1448,50583239335955),(1449,486444288650321940),(1450,12148047893),(1451,12550840468),(1452,2072781),(1453,563012082606833700),(1454,810740296265924657),(1455,1193490187418746886),(1456,118780356360881986638880774),(1457,54429986775078),(1458,623986464673543693777091616793),(1459,34636696854548),(1460,508967238280945737),(1461,531454995149824019),(1462,4353679326865300561939),(1463,454892702174330888),(1464,118211795796121),(1465,99517413531796),(1467,463904850170945558),(1469,1031427131153162388),(1470,49515893028487522547644576202355933219),(1471,30238650343444),(1473,123615100264523036400721926),(1474,12148088985),(1475,1031432078150107238),(1476,508967234253758473),(1477,16912908353),(1478,9335119972063175688236),(1479,8449599696438547783828),(1480,139102986543277),(1481,139104864895072),(1482,124258908332215),(1484,106115422937111),(1485,16980476117),(1486,102816485113893),(1487,563012082607079460),(1488,1031441426146566246),(1489,15369412761),(1490,563012081197359145),(1492,3006729),(1493,139646366228581),(1494,138551350526005),(1495,125905424138342),(1496,1044928033289470001),(1497,454916894383251476),(1498,1786060),(1499,2072794),(1500,139100973129906),(1501,106115422855328),(1502,12483231797),(1503,153826074854322286437648233007337500180486),(1504,2760969),(1505,100617462063273),(1506,17047224373),(1507,139104865656952),(1509,139654957080789),(1511,8560194570494699405465),(1512,4612194980716792684564),(1513,16711868617),(1514,12550840357),(1515,139094999711780),(1516,963875881360351296),(1517,99515734786088),(1518,139652338999399),(1519,1116992224464142376),(1520,869297543762411673),(1521,1076422439858675760),(1522,1148480033896603696),(1523,9408348437680977616937),(1524,139654957146156),(1525,17047724245),(1526,1532085),(1527,463922444504834121),(1528,64878568857667),(1529,508967237810921517),(1532,328789163828887577),(1533,7248584771),(1534,436879402505281556),(1535,563012083211083856),(1536,9335119980317432447020),(1537,130307430383661),(1538,3800358072196287201305),(1539,8744788135111843749940),(1540,563017030409297997),(1541,99516070330408),(1542,68725584338964),(1543,118781315506010375827144710),(1544,101553938307238249435103248),(1545,463926292795432998),(1546,1116958681775538200),(1547,6899902031618554380340),(1548,842272647731814548),(1549,1580803054310129673),(1550,563005485335814212),(1551,64878099054599),(1552,1031445275444158617),(1553,53329870921750),(1554,1121522214451314790),(1555,3984951630217771065385),(1556,140200282816576),(1557,140195249258554),(1559,139103053717616),(1560,7516717114),(1561,106115422855321),(1562,50583642480660),(1563,869299193566781591),(1564,116004986986521),(1565,508960090381090833),(1566,53332153114649),(1568,7231902892548345176204),(1570,12953510000),(1571,17114292368),(1572,12952928310),(1574,140204444524737),(1575,869295345208918160),(1578,14295670953),(1579,14094319715),(1581,6862981524073334734988),(1583,16980410413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e45d284ed10a1 0x25641fd873b0716 0xafc34f820f082e 0x105e4b28771109e) (w 0x288449a8b850831 0xdbc4b285630c12 0x225c24384cf094a 0x213c20b867f02da)) (q (w 0x21444aa841290a3 0x158c42784170cfe 0x5dc252441792ca 0x121c19184cd0676) (w 0xc845d184188677 0x213c2b184170676 0x2ec429c433b92ca 0x133c252838b000e))) (q (q (w 0x5b444b84ed090e 0x1c4aa873a800f 0x1c4a003c84f0ee2 0x23841a44417853a) (w 0x2c0c0d24349898e 0xd2a263c01f067a 0x14641a484c70626 0x133429c85310706)) (q (w 0x1cea189c48709da 0x161427683131222 0x1a7c107833b109e 0x1dc4003867f057e) (w 0x1be44088776800f 0x1a7c00387750522 0x1c3ba8417057e 0x1dd441a82bf0d3e)))) (q (q (q (w 0x1e3bb8ab511ba 0x1e003833f0e25 0xafe27c8ad91111 0x16a2189c3ff0ff1) (w 0xeec2d58435088a 0x29342a3848100fe 0xcee181848f1692 0x10ac22385870f55)) (q (w 0x2e1433580850786 0x111c5d588de867f 0xd265c2866b010a 0xc84022811b0211) (w 0x6dc0f68196808b 0x52c12b800315be 0x1614276804510ba 0x23043c283bd0742))) (q (q (w 0x1d2c2c3842b010a 0x2e14335833f0606 0x1abc3c7825e808b 0x1e943878153027e) (w 0x14f402284d50922 0x30d41de873f0a96 0x1bb439b864716a2 0xcfc181874b060a)) (q (w 0x161c215858509da 0x19ac01d8723010a 0xd243d54045970a 0x23d42c34045808a) (w 0x230423c844a8213 0x161c5ac842b166e 0x20343d54197810a 0x2e143358799032e))))) (q (q (q (q (w 0x1dda022c6ed008a 0x116530804518aa 0x65e29b81c90a5d 0x5ec1bd8aa30cf5) (w 0x6940d082070432 0x2ff42db41ed9476 0xe9c03e8365137e 0xd260108a5e867f)) (q (w 0xd2e1bd8aef093d 0x7b40d18151040e 0x1b620f6c3491476 0x98c12e846b0202) (w 0x2fe05d80bf03a6 0x26fc5d98bfd0eb9 0x6744e0833f017e 0x156c0f68349040e))) (q (q (w 0x14e45df8530817f 0x277412e433f8bfe 0x26fc21680bb0776 0xd241f0833f074a) (w 0x5445b585a303da 0x2fe2ad80bf033e 0x7b626584870985 0x10ac5e988c10f09)) (q (w 0x1ddc3d58587010a 0x24a219fc7ab17d6 0x105e21c808709f2 0x9dc0f984b70aa9) (w 0x7540d681b710f2 0x241415e806500d2 0x1a65dd822710f6 0x1d420f9c67b0341)))) (q (q (q (w 0x16042a0848f060a 0x52213bc4f513f6 0x1cfc0a8823f02f6 0x78c12f41498b46) (w 0x5240a3817b037a 0xd5c1f387510bae 0x51e27a82770a0a 0x191c24f863d0e99)) (q (w 0x5ec2ce41bd8e6e 0x29f4607825f012a 0x314087867a83c7 0x5ec3bc842700f2) (w 0xc7c1c7872c857b 0x16ac44285f30e96 0xd2450981790306 0x1cdc32380210432))) (q (q (w 0xd5e04e8785012a 0x9c0d1820f17d1 0x11434689a30e96 0x17bc4f6438f8f0a) (w 0x27404c83e106f6 0x12de2908532888b 0xce4185834f06ce 0x18742f5821900c2)) (q (w 0x5ec2d185ab0cf6 0x31447b807b02fe 0x191c04e8b050186 0xd3e11a80270e6e) (w 0x19ec5c1806111a5 0x23dc03d80f902f6 0x9c06180c50c22 0x53c103837a898f)))))) (q (q (q (q (q (w 0x109c0d081a3029f 0x1cdc32384c706ae 0x2dba1abc74b004e 0x26404a88fd0fe2) (w 0x191c1ab84c70f32 0xd5e3a580270e6e 0x19ec1a7821911f9 0x30c47b807b010e)) (q (w 0x1cdc1ab809d160a 0xd3e11a874b004e 0x2fe447b8349029d 0x1cdc1a78183180a) (w 0x1d9c252414f8e96 0x12bc295833905fa 0x9c0a581510f32 0x81c1bd8c05090a))) (q (q (w 0x138c19281830e6e 0x2bfc3c281990ac6 0x6f21a7c0930e96 0x2dac3ac8b7701f2) (w 0xd3c06281830e6e 0x2fe41a48207042e 0xd3e3a580270306 0x160418583b50a99)) (q (w 0x1eac1c3852d0aea 0x6f41c78335066e 0x6840a181510f32 0x127c2f5837b14fa) (w 0x86410b85c10b3e 0x9c39b8647040e 0xd3c0a786cf0e96 0x1bb404e8099116a)))) (q (q (q (w 0x53e0c78b228287 0x71441e80d11549 0x6f60b88b4481a3 0x119a19ac21514e9) (w 0x101c06e406180c2 0x121c2504337807a 0x186030846a869f 0x187a1abc16f0d85)) (q (w 0x112c3ad4225844a 0x1c9c2c943878806 0x4c44158052871f 0x59c14486a8876b) (w 0x90c3648033035a 0x53c3818789031e 0x12bc4a488c2895f 0x6b42fd8752895f))) (q (q (w 0x3341e588ae898f 0x18fc17881330192 0x634481882d0f12 0x4c05480ab00a6) (w 0x15442a982431206 0x21dc0c6c865129a 0x141416385268a0b 0x634026818f140e)) (q (w 0x3c06945058aa2 0x4bc28280ab0a57 0xf342094505831a 0xe5e2a7836b072e) (w 0x1a921e6cb9f0f55 0xf343cb86ff0522 0x160c416814f095e 0xe5c28a839b089e))))) (q (q (q (q (w 0x63c31f8a0708f6 0x3744c784d3105a 0x59c30c8527025e 0x1e24009800f0016) (w 0x634097804d0296 0x141444388c3058e 0x6ac429414f831e 0x1e242638789029e)) (q (w 0x2a5406b414f831e 0xe020c6c61f0cbe 0x17ea1cbc2f10b92 0x9ba1cdcaa7044a) (w 0xe6c0d38037129a 0x207c30f852b034f 0x1dca209c39b079b 0x5bc1e587951662))) (q (q (w 0xe6c0a5814f0026 0x2a9c20980c9106e 0x256c3c240c98ad2 0x33420980a90702) (w 0x2bc43bb444f8192 0x2f742048093089e 0x3340a7838112b6 0x32620980a90192)) (q (w 0x137c58781791825 0x2a41c08329029e 0xe6c0b787950f02 0xf32064c0c90826) (w 0x3261cd80c90156 0xf4099840d072d 0x207c30f80d2872f 0x1dcc36d8396879b)))) (q (q (q (w 0x3243a3891d0f02 0xaec0cc8bdf0d96 0xb340c642bb8736 0xe6c15d800f080e) (w 0x1b2c5de80c90e8e 0x6360cc839b17be 0x13742088327068d 0xe6c0a7803d123a)) (q (w 0x3244dc874a8577 0x2a41c0818d0576 0x3261cd800f079a 0x6ac0d380cf0ad5) (w 0x3260c680c90736 0x33e099840101b9 0x158c1cd816f09bd 0xe7a0c6c14f0192))) (q (q (w 0x33c32f834306d6 0x1a7a067c40708c6 0x1dc43b686bf1636 0x4c0078167019e) (w 0x247426d832702d6 0x33e0a7839b031a 0x14c0da826710ed 0xb143e1418d8702)) (q (w 0xf34054818c8357 0x33c40c839b001e 0x62c30f8aa6819f 0x2e0058618831b) (w 0x5bc005834109bd 0x53c2b1839b189e 0x6ac1c081b50192 0x2a9a005c0cd031a))))))) (q (q (q (q (q (q (w 0x10ec23740cd8266 0x158c26f83430706 0x6340d58381036a 0x33c066814f064e) (w 0x4341cd80130192 0xe6c0b7800b01ba 0x2cf2005c39b001e 0x24740558887064a)) (q (w 0x2e0a7818d0016 0x6a40d380cb0ea5 0x20fa005c39b0016 0x1bc01a40cb8442) (w 0x10b44f340359616 0x3361b88bb480df 0x1c540cc8c0b10bd 0x2c0436040cf8016))) (q (q (w 0xa1437d80cf052a 0x23ca067c00b0e2a 0x1aca0a7c0ab1082 0x73a0a7c14f052e) (w 0xa6c0a780451082 0x53e14280ab0332 0x6360058273138d 0x63437788410e45)) (q (w 0x53c055800b0d6a 0x4c406d40ab970a 0x2ac067414f806e 0x33e4a981b08157) (w 0x14c14282cf0d65 0x33c0d881670196 0x62c28940cb8066 0x32e06586cf031e)))) (q (q (q (w 0x210408384370fa1 0x5bc00a40cf8e86 0x2c5c3624015862a 0x25843e88065002a) (w 0x36420386b90d9e 0x5e4019808d01a6 0x32c481855d04de 0xcc06940158156)) (q (w 0x10ec46080aa820f 0x5603b80150d7e 0x32c00a80cf020d 0x1ae45788b24802b) (w 0x32e2ac83d10646 0xc9c0b7803510cd 0x32c01e84db105a 0x2a404980ab07a2))) (q (q (w 0x1b3c48f896c8153 0x1b3c1688368819f 0x33c4b6826712a6 0x247c2cb4015802a) (w 0x12c29281078d9e 0x5bc0d9818b105a 0xc643e7418d8066 0x100435c80770d7e)) (q (w 0x4c40a7803501a6 0x5e40c5818d00a6 0xc9c0b780150366 0xcc416855d07a2) (w 0x16b422f40358156 0x1f420a7c36513ae 0x1dc0698131123e 0x2fbc4b980ff029e))))) (q (q (q (q (w 0x1afc1d180cb0d9e 0xc642ae80150d6e 0x1ae40558033105a 0xd426c86cb09b6) (w 0x23406c40cb8d92 0x25cc0a740d98802 0x20ac069807717de 0x1afc06583a301ea)) (q (w 0x136c35c831901b2 0x157400a86b7006a 0x1b240558033105a 0xc4c05486ca806b) (w 0x2ed201ac035002a 0x173c61083af081e 0x5401a86bf0802 0x6b41ce8106806b))) (q (q (w 0x37409880530316 0x2a600a84010b4a 0x2a40098453079d 0x23401980150802) (w 0x32e1cc84de8153 0x1ae420683990279 0x34e01b82fd0606 0x11f428c818f140d)) (q (w 0xf442478bf308f6 0x1afc06780d309fa 0x5401a86c50152 0x1b2434780ab07a2) (w 0xfc06580708153 0x4c44a9818f161a 0x12e01b804b0c52 0x63c2b68c130d71)))) (q (q (q (w 0x2a44a9804b02f2 0x5401a86c5019e 0xd614b80158156 0x1aba025cb110f51) (w 0xc5c48a4071964e 0x2a24098837501b6 0xd438f40a980a6 0xd63448b270192)) (q (w 0x101c1888ae3005d 0x1b6c55f86ca8197 0xcc06587730156 0x2ac1e88b15064e) (w 0x90c12383688197 0x1c7c3d480cb0d4e 0xa2438240cb8192 0x1c7c1218247002a))) (q (q (w 0x4406e40cf8192 0x33c353813106ea 0x2c5419380cb081a 0x1aac3d480ab07a2) (w 0x144c3d440cb8066 0x1d3c20040cf809a 0x32438f8773005e 0x2afc0ae8014805f)) (q (w 0x6b43ca806b005e 0x1c7c067818f164a 0x1d1c01986ab0192 0xf4401a80cb0646) (w 0xbe02586890156 0x1a2406482290e3d 0x1e52019c0350d56 0x5bc0c780151636)))))) (q (q (q (q (q (w 0xcc123893317be 0x32438f87a9005e 0x1e8401a86ab0d12 0xce07187a8805f) (w 0x1c7a01ac3510851 0xbc33389c30066 0xce09a82f0805f 0xce019804705e1)) (q (w 0x1aaa023c2db0d5d 0x218a025c64b0f96 0x15a435540c9889a 0x1a7c53186990822) (w 0x192c35486ad0096 0x159c35540cb8d56 0x132c4ce86ae819f 0x1aac06586a5019e))) (q (q (w 0x34e38886aa8197 0x192a065c64b0196 0x313455840d381a6 0x32e35580cb0d5e) (w 0x104434c8a9f0d51 0x34c355864b0ad2 0x32c34a804b0d3e 0xc34418869e8097)) (q (w 0x32e355804b016e 0xf441948aff15d9 0x2141df40d38332 0x1a8402583a301b3) (w 0x84434f897707ea 0x2a7406dc6ab0816 0x253c34840e38d56 0x1fa4071866d15fe)))) (q (q (q (w 0x102c350869901b6 0x1aac065804b07ea 0x2c8a065c6ab0ad2 0x23c460040db9072) (w 0x3d651189a481c7 0x1fa4083cab50d5d 0x1a72098cab10d56 0x4f62c38b59089a)) (q (w 0x2dc186814f8d3e 0x1a62098c1310096 0x1aac01d869f11f2 0x1abc3368be70096) (w 0x11e065804b008e 0x64c4e0842f0d75 0x57627c823b13f6 0x110406587dd0095))) (q (q (w 0x5be09886ad0196 0x1a4a0c5c07714cd 0x23e434f418d8526 0x1c140e686ae8327) (w 0x1ab420b868f0526 0x64c065804b0262 0x1a6402386950d56 0x135c067404782de)) (q (w 0x1a6435580470d4a 0x19ea023c6a902de 0x1b94186404b80f6 0x139434f407b8d1e) (w 0x94a03dc68f00f6 0x2d5444e40cb8122 0x4c627c86a8819f 0xae20b7c79f04f1))))) (q (q (q (q (w 0x6c434a419383ca 0x1ee3ed807b0492 0x69e1b383630671 0x25aa03dc07b0d5d) (w 0x30dc17541a988a2 0x2a451380dc8357 0xe8c206804d0072 0x13606a88968073)) (q (w 0x209c2bf814b0951 0x13b4267804d0d1e 0x13603d86910d4a 0x35406ec8750319) (w 0x2dc408830c81ab 0x63635782930d26 0x1f7a0d8c24114a9 0x6140b041b38ab6))) (q (q (w 0x15fc46089871502 0x3543478235104e 0x13460683e70b8a 0x156c34b862f0332) (w 0x13e40c6807b0d22 0x1aa427f84f1008e 0x15fc4c38b42809b 0x5dc06e40d5904e)) (q (w 0x30341f380d50d1e 0x13fc352804d0cda 0x18bc35484f909e2 0x13603d86910d2e) (w 0x127c54080a304c5 0x3562e182190336 0x136026844711bd 0x1d5206ec14b13e5)))) (q (q (q (w 0x11f4247857d0362 0x9045b641618886 0x66e60e8754831b 0x1341dc81311115) (w 0x4c45ad86a88263 0x151c1d3819a8263 0x1dc50a81308337 0x62c0264131809a)) (q (w 0x1a52026c1310d4a 0xa3434982991022 0x136357804d0d1e 0x126c24c878d0a5d) (w 0xaf4131413189da 0x279a0dac23d1126 0x78410e41cf8226 0x23c19b42218a5e))) (q (q (w 0x188c0c285208453 0x91e01581a28483 0x2df2093c1271875 0xf842ea859d08ee) (w 0x23dc41080fd093e 0xac41304253846a 0x146451e426781ee 0xbf447286a0852b)) (q (w 0x1ec3488a5b0142 0x146c05082528573 0x23dc258895d0636 0x25cc3a842bb88fa) (w 0x38c2f287b8857b 0x2b041eb42c58b0a 0x16142f2869c859b 0x16b403b89be859f)))))))) (q (q (q (q (q (q (q (w 0x91c0a585b104aa 0x1c5c0374313833e 0x186c31185ad0b3e 0xc4c0c181e70a42) (w 0x18bc1228b2d0cda 0xb74186803b0d2e 0x1ec34882850d26 0xd741628859029e)) (q (w 0x16142768531059e 0x167c120406f8d52 0x26fc216826716c2 0x9060f382350b5a) (w 0x45608a82b105cd 0x1482173c2af1639 0x9042f986230576 0x454173849f0b3e))) (q (q (w 0x14c4037868f046a 0x1a442ad86970c5e 0x21640a7828500f6 0x13b435480470d4a) (w 0xb3c1ae82c50b0a 0x15340a2825280df 0x10b420f808116c2 0x16b425d83a5137e)) (q (w 0x6142d54081846a 0x98434d88e5013e 0xac413386a104be 0xb94040849f0f62) (w 0x19b4596868f046a 0x18bc03782170412 0xb74186855b0d2e 0x1ec34882850d26)))) (q (q (q (w 0x11c3528859029e 0xd7416284ed0d52 0x1a642c282cf06de 0xc6c4b988e480df) (w 0x17b424f87b10d42 0x1ec348855b0c5e 0x21640a782dd061a 0xdbc16284ed008e)) (q (w 0x1bc34c8585059e 0x1aa410b866d0412 0x167c44d89728103 0x984050809f0572) (w 0x554040859d05be 0x19b4596868f046a 0x1a5c31782170412 0x1a4c16e830d0ab6))) (q (q (w 0x216403d8691050a 0x1bc4e08699058a 0x11c354858509da 0x1a3a040c6a5029e) (w 0x5243b2866d165a 0x147427483e10362 0x204298811509ce 0x18bc037835508fe)) (q (w 0xb74186855b0d2e 0x1a441428693029e 0x11c352885900f6 0xb142c284ed0d52) (w 0xa2023c2cf06ba 0xce429785211752 0xe2c10b8209149a 0x11c45989110606))))) (q (q (q (q (w 0x1aa401d86a510b2 0x53c162858509da 0x1a3c122894a808f 0x53c1868047052e) (w 0x11e142869305ba 0x1ab2037c12b0f59 0xf22023c047053e 0x872040c3ad07d6)) (q (w 0x27e29c811d0222 0xf2a095c8110d25 0x5161d683110122 0x544131805b0889) (w 0x78c2ce8a7d03d2 0x26445b5831b0bda 0x5262ad81831642 0x9b20a7c4411195))) (q (q (w 0x25dc45888a909da 0x5dc352814b0d32 0x38c2c241b1957e 0x122c4bb880a81c7) (w 0x164c002883a83c7 0x4f4356400587e6 0x1a3a120c2a50413 0x2f820a2c241028a)) (q (w 0x249a112cacd044a 0x161c2c28c01020e 0x41e02386951562 0x1a44352847901c5) (w 0x13435640e380f6 0x41e0a2869f020e 0x2d6424585e508ad 0xf442c2858701c6)))) (q (q (q (w 0x192c02686ad07e6 0x41c1f6869f07f6 0x4f4460869e81c7 0x38c35085870856) (w 0x41e33d826281c7 0x2ac2071c07701c5 0x4aa071c0e314ce 0x4f602386950516)) (q (w 0x1a3a0a2c4590639 0x38e35780e3027a 0x38c35682930255 0x11e35780470d2a) (w 0x372071c19917b5 0x1e41c682550cf6 0x228451d814f00ee 0x109c4f940dd804e))) (q (q (w 0x954062814b0257 0x906013807701da 0x94e1d683eb07c5 0x9b6049809d0d42) (w 0x37401382410186 0x1a4c12288c90c96 0x1a64152868f0526 0x1a5c03d8691008e)) (q (w 0x9041368b468483 0x1ec348869701ba 0x232432580470d32 0x1a3c1498693048a) (w 0x244071407b854a 0xa94347807b0cda 0x2b54218846080f7 0x376306811b0fba)))))) (q (q (q (q (q (w 0x1aba03dc07b0411 0x22dc4e240e3827a 0xb140f1811b0876 0x1a3c0d8864b010a) (w 0x1a7c02686ad01c6 0x11e023869900f6 0x13637a80871691 0xbba017c02f0dd1)) (q (w 0x84c42b407b852a 0x4f643785e281c7 0x1b82014c97d0051 0xe943a841b18896) (w 0xeea0f1c3bb074e 0x167c3094209885a 0x11bc20e846c8427 0x196c1f5865c8483))) (q (q (w 0xea404d85bc84db 0xa5618c847307b6 0x28e2d180a307c1 0x114367887b0edd) (w 0xae614586628563 0x11f418183050e1d 0x187c16488448577 0x22dc39e42c585b2)) (q (w 0x10bc13b42cf8efe 0x9da16cc43916a2 0xf8213bc5810ae6 0xb4c13c42e58bde) (w 0xe3c2c786ce85a7 0xbbe35c88c70d9e 0xc36201844b0d79 0xc4e36685870d9a)))) (q (q (q (w 0xc763648b5d17c9 0xff435f803b0c99 0xc7435c433787de 0x1afc2b48211080a) (w 0x158c35a803b05b6 0x1ac40c18bf885b7 0x7b218ec2db1046 0x2f8c013831d11a2)) (q (w 0x1f6c35841ed8d92 0xd0624486cc863b 0x1b321a3c4f91221 0xe2c1a3c347133e) (w 0x7b60f686c50d92 0x19bc54e83470d89 0x7b6364838b03da 0xd021a3cab505b5))) (q (q (w 0xe2c45686bf029e 0xe2c0a743558d92 0x83c02388030d9a 0x1b140f68a9d0cde) (w 0xdea0f6c6c906aa 0x157c3ef87d5090a 0xd1c0ca43558306 0x34c337419583da)) (q (w 0x1cfa0f6c259153a 0x2264444807d0886 0xc0c1d188a70776 0x18c40f686c50626) (w 0x1ae410886bf0d92 0x6541fa86c10816 0x1f62b482db063a 0xeea0cac83d008d))))) (q (q (q (q (w 0xe8c0f6c6cd1086 0x1ae43608a630606 0x15a4388841107fa 0x1f2c35f86c90d8a) (w 0xb6e626807d0c9a 0xbbe35c841105dd 0x1b14531830303d9 0x1b0435f83a30fd2)) (q (w 0x15a419b840907fe 0xb6c35a86c9133a 0x1f603e864d05de 0x66e181819b0775) (w 0x2eba03ec07d0d9d 0x26ec023418f831e 0x5f42f88a1683db 0x29c42d85c7090a))) (q (q (w 0xb6e21e8a3482fb 0x1af2177c29d0d69 0x4cc17843138892 0x6ee24181ba85e3) (w 0x11a18ec90b0ca5 0xa341e343378a02 0xd7601d8660868f 0x2cac5c783af0199)) (q (w 0xd965e387a6819b 0x11a0c5c18b0f25 0xc2c1994369853a 0x136c0b48bce8617) (w 0xcce00a86b082d3 0xdc629c81e10a5d 0x30221bac8750ca1 0x22321c0c305122e)))) (q (q (q (w 0x11a1c6c177099a 0x1404253838f82e6 0x13f44b3439789da 0xe6e1078aaa8733) (w 0x115a1cfc803008d 0x19aa1d4c58716b2 0x19425f43cd956a 0x2ac42c98171107a)) (q (w 0x19633581cd1232 0x19ac0328ab50995 0x2da432b40658ace 0x163c2438519071a) (w 0x161433284ed156a 0x19aa1e7c66b0b76 0x7521ebc425102a 0x8ac0e18171007e))) (q (q (w 0x164c48d85e51076 0x16141e783cd0cd6 0xf365db858707ae 0x265a1e7c20f008d) (w 0x10e41de8329031a 0x18ac32a865b0832 0x72c0e4819e87af 0x2b642768947008e)) (q (w 0xf5c220847b0cc2 0x2c842b183d11272 0x60c25984850a8e 0xf34334855b0366) (w 0x251c19b86648393 0x11ec2208ad909da 0x10e407883bc8397 0x19741e981cb0cb6))))))) (q (q (q (q (q (q (w 0x151c59086610392 0x15240c182630966 0x156c1e686690366 0xc241b38ad88393) (w 0xeec0c685ab0bd6 0x151c3158655077a 0x1d420e5c3290ab6 0x16b42f6831b0142)) (q (w 0xca40e584330886 0x1524131862b0caa 0x8342de41cb8ab6 0x21f40d1816303be) (w 0x2a0403983bf065a 0x16b42cd85c30b96 0x98c07e84330886 0xc642ad88830306))) (q (q (w 0xef40c68a90865b 0x156c0c18319065a 0x6340e58656831b 0x151c124862b0caa) (w 0x15240c18483090a 0xe4c2cf8606831b 0x14c41b0806303be 0x19941cb8ad90a5e)) (q (w 0x11ec3158329061e 0x197413689388397 0x196c0e586570632 0x12cc07e81c9031a) (w 0x6cc2a4888304c6 0xf343348b210cc2 0x19420c6c1830ab6 0x60c2ed8b3517aa)))) (q (q (q (w 0x6360c686530cca 0x4da0e4c289073d 0x16ec17682eb05aa 0x220c15586530cd6) (w 0x19840e48651046a 0xa5c0c6864d1642 0x193209bc18d0c9a 0x63433481c9854a)) (q (w 0x77c1bd4137826e 0x2e605d80b904b6 0x1e4a0c6cbf9132d 0x1fac3cc41cb9642) (w 0x2c840d985491106 0x9b6103835484b7 0xc6c04c820705c9 0x1f54242801d031a))) (q (q (w 0x2dac5f881b30966 0xb560c183490ab6 0xb545f8826d17f1 0x9b60c183490ab6) (w 0x58a10fc049043d 0x22742cc85cb0496 0xb8c44e416380be 0x21cc0b180b9043e)) (q (w 0x77c04c8019180a 0x60c00c818d132e 0x6cc2598579090a 0x156c5b587d517e2) (w 0x9b412d848b0306 0x2743ea40b9826e 0x2e609b80b90306 0x187c094839d0ded))))) (q (q (q (q (w 0x2ee209bc2ed05d6 0x1c6415686ff048a 0xaac59080b9026e 0x4de59087990af2) (w 0x91c28485fd0b61 0x14c429b805d06c6 0xf1a0b1c9a90346 0x1e4c52c81630516)) (q (w 0x3f400c80b9016e 0x60c0d984830faa 0x4dc362857b0af2 0xa7c3cb41379642) (w 0xada0c6cb21026e 0x6425685e10526 0x15e40c187d501fa 0x63459081370f2e))) (q (q (w 0x92e471876c831b 0x91412b88c900ee 0x1bfc0a582a50d8a 0x156c0ef8893033e) (w 0x1dc047824a84b7 0xa94362424b84ae 0x63402d814b0496 0x151c0c180b904b6)) (q (w 0x4dc3cb85790366 0xf3c29841379642 0x16140c6c4ed0a1a 0x2e8c09b86cd0d92) (w 0x352125c1370172 0x58e2ad816303be 0x87a12dc8030f45 0x9b60cf805b03be)))) (q (q (q (w 0x96a156c2731861 0x11c15687030526 0x1674152816284b7 0x2c845f880b9016e) (w 0x60c3ea80190ab6 0x120c24285490af2 0x16d412341638366 0x14dc18d83910be6)) (q (w 0x69c28442d59352 0x185c18d838b0a5e 0x6742cf83470be6 0x28416a81df0432) (w 0x2c8405c80b702c6 0x3f400c855b0966 0x120c2bc81830faa 0x13b425041638366))) (q (q (w 0xca41c584e30a5e 0x8642cf85f30636 0x6642b182d503be 0x77c10c87be834f) (w 0x67c0b18a0e85ab 0x96c0d380a105aa 0x2c845f880b9016e 0x3f400c855b0966)) (q (w 0x11ec2bc81830faa 0x5d409b81b3090a 0x24820b1c137008e 0x92c47186bf07e2) (w 0x151c05c8abf0d82 0x55c0a581370366 0x60c3ea807302c6 0x2fc405c80b71522)))))) (q (q (q (q (q (w 0x60c3ea80190ab6 0x1ce0d984850a92 0x16742d880590055 0x1cc1b980a107a6) (w 0x12cc5f880b9016e 0x12143ea80190ab6 0x60c0b181c70366 0xa44144824a80e7)) (q (w 0x1f5407e80190c7a 0x67c0ef805b02c6 0x1ce2bc818300e6 0xc6a09bc81708d9) (w 0x17401281370fe6 0xb7c0d14025866a 0x17cc09b831b065e 0x94256859f0c1e))) (q (q (w 0x3f400c818305c2 0x1f542ad84b3055e 0x962bc80730306 0x68c2d1805907c1) (w 0xb8c22881f880b3 0xf4c02c8217042a 0xabc01283730142 0x6407e848500e6)) (q (w 0x2fc40d984b30af2 0x960c1855b0faa 0x161a02cc5b307c1 0x1c35f4073985e) (w 0x58e18c84b282af 0x940d3c3870b0d 0x143c3ad41c78f46 0x85615281c683f3)))) (q (q (q (w 0x92e04781771531 0x24c06b807715c9 0x1dc40d9854904c6 0x1d14364840d0496) (w 0x4cc2ad818302c6 0x71c0e580b9004a 0x1c7206bc77f042a 0x35c0e381cb853e)) (q (w 0xcbc02c824681af 0x85c29b81a300ba 0x17e202cc01d055e 0x71e10c83c70b46) (w 0x14dc27f805d0c05 0x68a10ac1c70a62 0x58c0508215038e 0x12145f880250e2a))) (q (q (w 0x3f402c801d0366 0x15e42ad84b30faa 0x60c05c80b701ae 0x9417880b880b3) (w 0x15e410080590556 0x2e2207ec1830346 0x2f0412341638432 0x14dc27f832f0726)) (q (w 0x24ba0e3c1630a62 0x940e382010266 0x156c25980b9016e 0x16407e85790306) (w 0x2e342c2405981ae 0x24bc2bc40fd8f06 0x2e401281330402 0x1c844018718838f))))) (q (q (q (q (w 0x85c1078047038e 0x71e590805901ae 0xcbc1238bc11821 0x71c25981630a6e) (w 0x2e405b81830ab6 0x3520b1c0d7004a 0x121400e80a10b3a 0x6cc25987d50a92)) (q (w 0x2e405b855b17e2 0x83c07e82070342 0x35c0c181630346 0x278a00ec0591642) (w 0x1662c285870896 0x13c165822f0065 0x741fb8938809f 0x220a00ec0b9004a))) (q (q (w 0x74546823d137a 0x24fc00e402584e6 0x2e611e88830556 0x942ca81090f55) (w 0x220c155801d0a32 0xbec2584025847a 0xe2c22240d585ee 0x35e0c1834901aa)) (q (w 0x68c0a183290889 0x183c06b8137017a 0x224c3d28349095a 0x220c15a8259145a) (w 0x8f4131809d01aa 0x60c05c866b0ab6 0x11840304025804a 0x171c2e284ad0c1a)))) (q (q (q (w 0x23044df83bd1666 0x2c9c147804680c3 0x2e4012828b0d9e 0x1b4c0558674804b) (w 0x2e661980468157 0x159206ac1d5008d 0x7a441040d78202 0xf426f40fd83ce)) (q (w 0x11a084c1ad035e 0xfc44bf4143837e 0x200c150804682c7 0x6be622871c835b) (w 0x1b220d9c8fb008d 0x70438e41bf970a 0x1c0c142871c838f 0x85604288c083ab))) (q (q (w 0x8be09983f708e1 0xc0048c5b100d 0x11c4028b7302ca 0x75416e8703051e) (w 0x756381828b0d92 0x1dc2125c7a51852 0x1ce125803b00e6 0x11a125c2970495)) (q (w 0x1e8c43a8165054e 0xab2039c1d500e6 0x75403986c9052e 0x199412581be80e7) (w 0x8b42df407380e6 0x51c3c941bf959a 0x1cc34387310c86 0x121c52841478ab6))))))))) (q (q (q (q (q (q (q (q (w 0x13b417e8047028e 0x2d441e18293054e 0x111c04288df181a 0x244c61341478ee2) (w 0x75603986870f26 0x80c2d1821b07c1 0x2fe44b18b77041a 0x80e0c1802710e6)) (q (w 0xc6c1bf8101056d 0xec2a4823d0962 0x8b60f485df0bda 0x2641bd820d0085) (w 0x16740f4822d04c6 0x10e0a6818316d6 0x974258809d0635 0x16742f6804316c6))) (q (q (w 0x10e0c18b6b029a 0x5361318a7d0459 0x16c529844516ee 0x2dac00e82030086) (w 0x532021c55b0306 0x94381405b8306 0x17c063807716f6 0x11143c980210346)) (q (w 0x7a402d809d0292 0x11c2ad8183003a 0x1cc403986870086 0x2744cb405b8c86) (w 0x2d8c12e823f0962 0x60c5b5805b1106 0x1cc403986870ab6 0xc0c0b0405b8c86)))) (q (q (q (w 0x1fdc45e414d8336 0x227419c807705fa 0x17e013805f00c6 0x87c04c821b16ed) (w 0x7840a6879300be 0x30145fc84e30296 0x11c02d8329004e 0x51c0c1801d0086)) (q (w 0x158c39886430ab6 0x1dc401d80730d0e 0x17e0c888d880b7 0x282c00280931421) (w 0x66c3bf87450f4a 0x190c04284471626 0x11c52187930e62 0x16c3738243054e))) (q (q (w 0x1a1c3b8803b0e3a 0xec0d7405b80e6 0x51e0108a0480c7 0x19ec0a881b904d9) (w 0x8cc03a80df0bee 0x3c43a824f0e06 0x190c03b8b7f1406 0x1b9c2ad803b0e62)) (q (w 0x1a1c3b8879300c6 0x210c5a8400f80e6 0x6e40a3837b0eb2 0x8cc4498171008e) (w 0x95c12887030296 0x1cc43c9800f16ae 0x1b9c2ad80730d0e 0x1dc402d87a300c6))))) (q (q (q (q (w 0x1d143b589e0801f 0x95c008838d094e 0x122c243818b02ee 0x1cc3438731001e) (w 0x16c3d180630dce 0x214501400f8ee2 0x30ac4498a4b07c2 0x2dac0a885a30f4a)) (q (w 0x18c373818317ae 0xec398864308fa 0x18e03986870aae 0x1cc43218043073d) (w 0x31243c980730d0e 0x16c3d1800f00c6 0x3e3b8803b0e3a 0x10e1de85471361))) (q (q (w 0x2e8c2f283a9034d 0x1994593800f0cca 0x11a02dc585001e 0x2d3c4898063964e) (w 0x2e8c3c986650872 0x27320a3c7a30cca 0x2e8c332414d8266 0x20ec291859482c3)) (q (w 0xbf43bf80390152 0x1d1424a8005081a 0x7544898159121a 0x13c37380470ab6) (w 0x1e4c099814d107a 0x5843d280730d0e 0x72c33281470f46 0x1dc4007805b0f46)))) (q (q (q (w 0x1e4c18180d8800b 0x19943a283a301a6 0x1c6c1ff840b0efe 0x1b9c03986870ad2) (w 0x143d0877114c2 0x19945938368801f 0x1e8c38e87710076 0x5cc0fc8a768073)) (q (w 0xa440238a671486 0x8f413180930f8e 0x7345d1870504ca 0x1f6c37381830abe) (w 0x1fa419280730d0e 0x143d0856709ae 0x1dfc04e8b3a809f 0x1cc3438abb07f2))) (q (q (w 0x134445d874480b7 0x734382823d00b6 0x1cc34380d10cca 0x16e3d085670ad2) (w 0x16c02382910add 0xe43ed86e7009e 0x1dc43d1800f000a 0x8ac023400f8f4a)) (q (w 0x13e0b280468073 0x11a02dc175008d 0x59c02340a982e2 0x366286804681a3) (w 0x11a0a3c1db008d 0x1444023414d83ae 0x596287804682c3 0x11a0b3c1d9008d)))))) (q (q (q (q (q (w 0x7440234171844e 0x5d60e2851682e7 0x11a0c1c223008d 0x201c023403f807e) (w 0x64640080468317 0x11a0cdc5f5008d 0x189c02341af8bb2 0x72e0e289fc8373)) (q (w 0x11a0e8ca43008d 0x22f402341d595a6 0x7665bd804683af 0x11a0edcbc3008d) (w 0x310402341e1951e 0x80e0e2868083f3 0x1fba106c93b008d 0xba4023421b838a))) (q (q (w 0xc60188046843f 0x11a111c4a3008d 0x1e440234227905e 0x8b631480468457) (w 0x11a125c6fd008d 0x1a40234251903a 0x96e159804680d3 0x11a132c947008d)) (q (w 0x212402341bd837a 0x9ce5c8804684db 0x11a156c379008d 0x306402342af8b4e) (w 0xad63ff80468567 0x11a0e2c1c50bc9 0x5a402342b7980e 0x11e02c804682d3)))) (q (q (q (w 0x29bc1ef83dd14d1 0x25c40e240598162 0x161c5ac858508ae 0xb5619087148163) (w 0x20c42b483ff10fd 0xb86054825685bf 0x1bb406988e70f31 0x17c3f640d38746)) (q (w 0x34c12181ed015e 0x1e1433582e100ee 0x15a438d877707fe 0x1c8c346874b1062) (w 0x15a202fc2df008a 0x19a202fc05f0816 0xad40ca40d3901e 0xd7438c42b580be))) (q (q (w 0x7d40f780d485bf 0x7c40fb80d483df 0x2af20f7c1ef0b22 0x70c06a82310956) (w 0x26942c9858f0f82 0xad400481ef048a 0x2a402f824f04ae 0x70e149870480bf)) (q (w 0x18540f7c0a904a9 0x7d6009825683e3 0x13ec0e9848103c5 0x270424a88a90926) (w 0xe3c027868483a7 0x8c616f876c83ef 0x1b4c36e803b0c9d 0xad605489a4849f))))) (q (q (q (q (w 0x149455e89df0c91 0x164c2c787eb03fa 0x1c01d887f023e 0xb7e031805f037a) (w 0xec16f80630cc9 0x1c3216fc1bd000e 0x14942b384d1115a 0x1c8c2c9858f03fa)) (q (w 0x6f4003839f0e32 0xb8e16f805f063a 0x1ff438c84f905b1 0x2274466870d0e2a) (w 0x6cc33a82b5049e 0xb8c39082930e0a 0x1c7438586370236 0x158c16f890b063a))) (q (q (w 0x1c170807700be 0x22ec3a542d9837a 0x1c02f81cd0d1a 0x1a16fc2d9037a) (w 0xb8403b81bd114a 0x163c25c87c685c7 0xba63fd858485cb 0xb94174829301a5)) (q (w 0x6543ed8a6f1576 0xb7c38282e30e96 0x6f400382e10ac6 0x2f4c2458567016e) (w 0xab402242df85b2 0x23343c242ad85b2 0x159c26880af0dda 0x2ad426840af816e)))) (q (q (q (w 0x15a420a80af0ace 0x6f402f8007016e 0x34a057c2ad05b2 0xb8e21584390b0e) (w 0x159c17182ad05bd 0x17c0de8007016e 0x233437140af815e 0xb7e5e984d70ef6)) (q (w 0x2aec0e885531129 0xabc16f841514de 0x159c15680af032a 0xb642b482e1000e) (w 0xab602f80b7037a 0xb9414983a90f2d 0xb7c20a82ad0996 0x734157870514de))) (q (q (w 0xb8402f8563032a 0x15a405b81bd000e 0x17e05782d90ace 0xe7c0f081c301a5) (w 0x159c057805f0f32 0x2dc0de80070ac6 0x90c045864e80bf 0x1941498668815f)) (q (w 0x158c05488750e0a 0xb8404582d900be 0xe3c06c84a680bf 0xe9c03f83bc80cb) (w 0x8f407b8a0c81a7 0x30407b817c855b 0x2d4446088bb0236 0x6c42c3417d8aae))))))) (q (q (q (q (q (q (w 0xabe03986868363 0xb66334803b0ee9 0x1bb43468aff0e95 0x25c03c80c085bf) (w 0xb8607f8460812f 0x244132855103ad 0x19ec4d786ec85c7 0x1cdc022868d0346)) (q (w 0x7f60fe83b485cb 0xbaa174cc5f00bd 0x7b430f82c30306 0x74294885c83db) (w 0xb0e22c89ee803b 0x14a178c2fd11c9 0xc6072822d0062 0x1d42024c0490c41))) (q (q (w 0x141c56c4145828a 0x50c0ff422d94e2 0x15c4278881a83ff 0x6560998194861f) (w 0x1e2a0b4c17102d1 0x2445ab431d875a 0x5ce0b9858c865b 0x2912159c0910565)) (q (w 0xcbe248848f02a6 0x4c219ac40711d5 0x2082098c2fd132a 0x3f429881dd03be) (w 0x15e145805681fb 0x77627c844704ed 0x13dc4fd85d30311 0x13f40ac87d914a6)))) (q (q (q (w 0x83c42e853103bf 0x2d3a13bc15909fa 0x1e943d584f9088e 0x1e6415381d0866f) (w 0x7463d58243066e 0x2afa19bc2a700bd 0x16141d481c5093a 0xcdc3d585670f96)) (q (w 0xb5a19cc71100be 0xd1e2c3874b0856 0xcfc21588a50e95 0xd5603b857b0b0e) (w 0x161c1aa83c512c9 0x17c2b482a70f56 0x1641f443558f52 0xf1422b84150846))) (q (q (w 0x15a42c380f516b2 0x159c26b87e9064a 0x16415387aa80b3 0xd543cc80b700be) (w 0x288c12b40598f52 0xcde19b87ab0ace 0xa9c19f898b0e95 0x16419b879902b2)) (q (w 0x11434687a5041e 0x17a02cc7a900be 0x16439187a90536 0x1ddc351874a80b3) (w 0x1e942b488310816 0x1ea402f80450d1a 0xa4c3d5433780b2 0xb7c06d80f50b42))))) (q (q (q (q (w 0x159c3f487850816 0x114391871b0ad2 0x36c418887e81b7 0x2dc02c83370f32) (w 0xce433540598f52 0x1e9202cc7a900b2 0x9ca06dc68d0662 0x34c0ee40f58806)) (q (w 0x1a3439b864705bf 0x1dda19bc42b008a 0x1e9454683370496 0x13943bb43378f56) (w 0xc440f841d183a2 0xb7a188c3370122 0x1cdc32387a5088e 0xc443bb80450d1a))) (q (q (w 0x2a443a43118f56 0xce65f58776866f 0x16e2188cbeb0621 0x38406f849f02a2) (w 0x2144498a4b1406 0x1bb445a83110eee 0x1a3402c87370c8e 0x1c433587a5008a)) (q (w 0x37e15a83370e12 0x1eaa06dc04501b5 0x1e6406f82a718be 0x1e9406d827681bf) (w 0x19aa06dc0450d1a 0xe2c1cc8071029e 0x1e643d280df0e96 0x386022868d0f56)))) (q (q (q (w 0x10ac45f8b9d1519 0x81c172414f83e2 0x26404a81170ef2 0x53c03b888f113a) (w 0x13e44fd873705fa 0x37c3a580270f4a 0xecc022868d01b6 0x3bc44e40998f32)) (q (w 0x23fc54640db80ee 0x2d6c15f814b01b6 0x19ac0e886ed0132 0x1a3406f874b0f32) (w 0x2663d587a5008a 0x38404c84011281 0x1cdc323833a8133 0x37c3a587770f32))) (q (q (w 0x1eac3cc80991756 0xd1a06dc3390133 0x56404c80db01be 0x386022868d0f32) (w 0x2d6459b88bb0895 0x384038866b0b0e 0x37c3a5809901b6 0x212a038c0450d1a)) (q (w 0x24c3c2847902fa 0x22dc06088c10e96 0x112c211811b010a 0x10ac5e58b370eee) (w 0x122c39b858716b2 0x11434687a500e2 0x1c2022c66b00b2 0xe7a022c0451746)))))) (q (q (q (q (q (w 0x203403840598536 0x2404022c0450f56 0x26604489be80e3 0x162404c8ac5060d) (w 0x13ec2f5841b166e 0x124c2d584ed09de 0x152411c86250922 0x191c0ad823b049a)) (q (w 0x11436780830e6e 0x36c1cf879881b7 0x1c8c384821f0cd6 0x1b3c14b828b0542) (w 0x1bb403887ab008a 0x6b436740718f4a 0x140448840db808a 0x24dc36740df841e))) (q (q (w 0xac434640e1808a 0x2f12077c6ed00e2 0x1c434686ed0016 0xce2038c0450d9e) (w 0x1c433587230076 0x114367893701de 0x2e605c870880e3 0x31a077c1810215)) (q (w 0x23a208bc12312fa 0x30a0a7c12312fa 0x53c1bd80c386ee 0x13437a815501fa) (w 0x4dc1c8802c809b 0x167430680dd0b62 0x28045fe815508ee 0x46c0638c23012a)))) (q (q (q (w 0x38204ac235049a 0x1a438440dd8672 0xa2c346814b0f56 0xa8446d8827054a) (w 0x21c02286cf00e2 0xec39180450d9e 0xa9406d87aa80d3 0x11436780690f32)) (q (w 0xa8414580b880d3 0x23ca038c0450d9e 0x19ac0388723008a 0x14a022c0dd00d2) (w 0x15842c3406983d6 0x192205cc0f500e3 0x36e344803b0e22 0x2d1206ec1530b45))) (q (q (w 0xa4402f40e182ee 0x53c62f868a829f 0x158c382805f01c2 0x53c38240e1865a) (w 0x53e2b18045039a 0x2c40bec44b0cf9 0x53c3458b590b0e 0x53e070805f008a)) (q (w 0x11406d80b100bd 0x19fc0a786750ac6 0x53c33a812101c2 0x298c38640b180be) (w 0x27fa06dc2990e3a 0xbbc36640e181ce 0x53e62380448243 0x1120c0c5910089))))) (q (q (q (q (w 0x37c38e41ad8b26 0x82c0e5871c839b 0x1c340e687208397 0x74603e86ca839b) (w 0x7ae33a803b0cfd 0x41453780810165 0x12441d580dc8103 0x20c35f40b38a9a)) (q (w 0x27436e40dd810a 0xb6439041058ed2 0xa663f58044843f 0x352158c5230089) (w 0x240c581711122 0xe05487bb0006 0x112004c005038d 0x65402240d585a2))) (q (q (w 0x65657e81468317 0x7ba15aca9703dd 0xc743bd41ef8aa6 0xb664a1804485a3) (w 0x1c62172c8110089 0x1b8a177c2e5052e 0x1b14022877b0fc6 0x39e07385590ab6)) (q (w 0x1dea162c2c50089 0xd8c24a43078216 0x3c45b3431186be 0xa5c0ab40f18202) (w 0xcde2c78044865b 0x112169c14305a5 0x1643664339921e 0x19ec1234059853e)))) (q (q (q (w 0xa7c2c286cc867f 0x98c03b8060868f 0x8fc09f81f904ce 0x1244247815f05fa) (w 0x66401d803f0e7e 0x5460b80e11052 0x1b1406986310d6e 0x164004811f087e)) (q (w 0x19340a7843b05ba 0x106c276832d0076 0x1b341a381610d7a 0x4044fa4015853e) (w 0x2d744ef89fb0a62 0x1af420d80150cde 0x10fc1a384ed02c2 0xb740a780550012))) (q (q (w 0xa7c36686310d6e 0x1f9408f843b01a6 0xa6c19680590d8a 0x5414286b2802b) (w 0x23dc3194015852e 0x11200dc0190036 0x6ac135403f8fb6 0x11202cc24304d2)) (q (w 0x1154139406185a6 0x53e0b28bb4827f 0x6020afc4490ec5 0x6ae29881618a32) (w 0x9920fcc40f02bd 0x53e01d832d029e 0x14c41c585010e91 0xcb438942738a6e)))))))) (q (q (q (q (q (q (w 0xcb612188c285a7 0xe3212dc4ed04b5 0xe941044347890e 0xd5617a87d68413) (w 0x303a1aec4430701 0x28bc0f14361950e 0xa563cd829483c7 0x112163c2c70089)) (q (w 0xb2402242c18582 0x11616580448593 0x14bc165c519066d 0xc843da871486c7) (w 0x1c9c0d64367862e 0x18e43864369866e 0x1c641b9c4fd1162 0x17c38e814b02ee))) (q (q (w 0x30921bcc25706d2 0xde61bc83690022 0x17c1538c5f0e41 0xdcc38e437986f2) (w 0xde40a5836900be 0xde63f4871886e7 0x2af21b9c36906e6 0x11c390437f86d2)) (q (w 0x8d43e486ee8703 0x9341b986b5046e 0xdfc33a808702b6 0x11a11bc3730d6a) (w 0x11e1b986b50542 0xdcc1c3cbad0d69 0x295c3904047808e 0x1ad438680db0606)))) (q (q (q (w 0x11c1bf867506e6 0xde411b8653118a 0x36e3e6804786d2 0x2b020b0c1610a5d) (w 0x1c2c31b897305b6 0x2f6406d87210422 0x101438683190e3a 0x11c16983ef0e2a)) (q (w 0x2f641ec83db0a86 0xfbc38a8319148e 0x102432984050e1a 0x8de02382d30422) (w 0x1c7411b851f1595 0x1c54202870d0632 0x8de02382d307de 0x1b41b884ed0419))) (q (q (w 0x2ae44b782fd0cea 0x8441c584090ca6 0x101438683190e3a 0x11c16983ef0e2a) (w 0x1c8428f8bff0e32 0x1c74108838b01b6 0x11c16984050e1a 0x291c560829480db)) (q (w 0x14bc180851b0632 0xe2c23e84f9091e 0xa5606a8180841b 0x2f42f583850615) (w 0x8345238adb0b3e 0x18dc11b809b00da 0x1c8420486530e16 0x2f64108838b01b6))))) (q (q (q (q (w 0x101438683190e3a 0x11c16983ef0e2a 0x26e55e867480db 0x16a05ec06d1579) (w 0x36c18a8c25039a 0x11c16984050422 0x2f605e867500da 0x84431b815b02b9)) (q (w 0x36c39080bd0e32 0x194c202870d0e3a 0x2f602382d30812 0x2f40e881cd00bd) (w 0xb4c10884050ac6 0x1b404d80db008e 0x5bc14a40478ad2 0x24c425406d81aa))) (q (q (w 0xc8c21183e28137 0xb2402940bd976a 0xc4c0ab40db808a 0x52c17e882482af) (w 0xd520aec2570796 0x233423c416f86be 0x1e5c2438356839b 0x1c1a106c68b0e92)) (q (w 0x19a41458c231732 0x272412b42118016 0xb261588180846f 0x2e2a0bac175069d) (w 0x2e2c09f84970b0e 0xa6c16e803b05a6 0x2440fa86148617 0xc2c16e803b05a6)))) (q (q (q (w 0xc4e3e081ac83eb 0xb4a143c2870f2d 0x7d416e803b160e 0x86e10d84a683eb) (w 0xb7401d81bd05a5 0x7d442341bd8616 0x6f61858245037a 0x1c1a0fac0db0301)) (q (w 0x1b34125837b1126 0x1cd40ad815902a2 0x1d240a4878a8617 0xeb404987350c8a) (w 0x4aa0a4c09d0f06 0x1cd42ad81490616 0x46c235412b8d16 0xc2e16381808293))) (q (q (w 0xc6635887870c99 0x1bfc128c24504a1 0xd6c0b9434f850a 0xa1415586ff04f2) (w 0x4fc12a81f713be 0x19841188119037a 0x1e5c3c982dd069e 0x5ce09f850a8233)) (q (w 0x22c11841f78f2e 0x46616e811903ee 0x7de16e80630461 0x15ec12582870dfd) (w 0x9aa08cc1f70232 0xa6c08c41f781aa 0x16140e283a88233 0xba41538796838b)))))) (q (q (q (q (q (w 0xa4437f423180be 0x4d455942798582 0x9e438c428781b6 0x60c46c42798232) (w 0x162174c2eb05da 0x21c437f4059858e 0xbb40c181030526 0x40e08c871905d6)) (q (w 0x40c16082930dfd 0x257a081c1190e32 0x1bfc122805100d2 0xbac176806b0522) (w 0x40c08c871904f2 0x156c04e826280a3 0x8640bd8a1880d3 0x1b64083406b8692))) (q (q (w 0xc743a040218042 0x41e163826e8207 0x10ac02885870f2d 0x146c22e83068307) (w 0x1d4427989ad13ea 0x3ba137c72f0c82 0x1ebc1f0877b0636 0x16742f6826f039e)) (q (w 0x27e439786410b46 0x46c2358741087e 0x3bc03c83d481df 0x1cbc2ad8a1b02fe) (w 0x41a077c11b041e 0x27a403b80c10126 0x67c0bc80ef0dc6 0x8c43ca811b1316)))) (q (q (q (w 0x5ac342820f0296 0x3be08c8719168a 0x2b1c1e58025076d 0x91437180130dfe) (w 0x23c4f485510aa6 0x1a1407786611192 0x1e543c98b4502d6 0x67a009c1830462)) (q (w 0x1bfc0a582ad0cf6 0x1a143978b5704ae 0x1b8c342820f0116 0x1c6407386e5058a) (w 0x1db44fc80d30232 0x60c11887950026 0x2984371408b8f26 0x198404288c108f2))) (q (q (w 0x60c009876d0116 0x14462f87968027 0xe0d980028117 0xb42073c1190e32) (w 0x30459487410126 0x7343b6811b113a 0x8605d802081df 0x17043bd896f0205)) (q (w 0x3140358093013a 0x224c07780790042 0x156c12480251496 0x7343b686850236) (w 0x4c07380630cc2 0x1cbc11887950f26 0x92c37f40218c82 0x1b8c0e6876d0042))))) (q (q (w 0x4c0318661134a 0x1e5c05c80130152 0x1c12009c08b00a2 0x1b12010c28b05ca) (w 0x6b2012c01305de 0x112c117405181b6 0x22e06b8b3e80d7 0x4c36280250571)) (q (w 0x9616589a88027 0x119c306811108c1 0x11e023871e8173 0x18c05dc29703a1) (w 0x199c02f80ba81af 0xe78076 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1823994135250616326),(1,106115020169260),(2,116560380239984),(3,14228562004),(4,116561118437488),(5,106115154387097),(7,138552693661808),(9,1867876),(10,954862085170012225),(11,92366560567303),(13,12214247431),(14,36574175471429481541214244),(16,12952993845),(17,436889297707253777),(18,62128917127216),(20,9740389837052848570377),(21,1188989885655154697),(22,1188989886728896521),(23,136347495350312),(24,574470373816906351322917462060),(25,869299193499730016),(26,1017934476763349170),(28,106114751537196),(29,5704785945),(31,1581239),(33,32644723786275775028994068),(34,12953575583),(35,12885884992),(36,33551602663442038795665414),(37,1338775223265111558375518056390672),(38,84565865540204219660998520874713681743140472966250502),(39,99517145063468),(40,1581200),(41,11678236816),(43,12483076149),(44,12953510069),(45,15369281580),(47,16711589932),(48,102816284008492),(49,12147957804),(50,9335083949869669720108),(51,19608405105157085165894528872596652062),(52,4464503909245218242585),(53,9335038907825880506464),(54,102816619577447),(55,1031444725486919776),(56,16980213856),(57,1384560),(58,382838407610703891),(61,8818412966425591160940),(62,16711581748),(64,66498779211523657947078752),(69,436895896790540319),(74,18777394204012222450247068990864261126),(75,47830903496723),(76,53332421550133),(77,968389382095290391),(79,18777536180883679584318558153145065478),(81,1764733060227308270370662899646470),(82,10256777031044749778962),(83,10256777044239291965458),(84,12148056108),(85,7084238822330750910504),(87,815249948844408856),(88,136901345738792),(89,540388671790977758755276310781759611838470),(90,65289890285401574774874257),(92,119687235224579237462278177),(93,12080578625),(94,8154433770262743277718),(95,1349348908924422015234269492124276749498523654),(97,178277269779894975451940159504),(100,1139531116745236676),(101,117110136520868),(102,8744788134014546944148),(103,6678459985156672585753),(104,11342749740),(105,6174711827),(106,12819325111),(107,84120693121068),(108,139104127590444),(109,12953575568),(110,116560312344597),(111,4612194978516494032937),(112,100067638714487),(113,508966138030694417),(115,684613119762767916),(117,59380406312996),(120,53330542059545),(121,8449577170191993077862),(122,139101979017260),(123,53332488216599),(126,508966135212187695),(130,7896161326729886113815),(132,614087174751281763766183862375),(133,118211795820646),(138,436884901674221599),(139,4169450602746106511377),(144,1135012671293653037),(147,508960090381361169),(149,41875002436455762167133008672199991312),(150,106113677910112),(152,71637304308223793420697673),(153,106113677860960),(154,106113677795424),(155,12913157748044910034974),(156,9335115397541893799956),(157,864779649745551457),(158,76472417322442784578371648),(159,139102516781100),(160,10773348929249107869733),(161,102816082649132),(162,11053788210661799799913761435122181814601602187270),(163,1062946280089681964),(164,53332622934041),(166,1062946280492531756),(167,8449626719125890236441),(171,8154379713866095034420),(174,65289853518020813186195557),(175,9298154425778942476384),(176,104461188825168),(177,120960709206169),(178,130307497500716),(179,1062942981554798636),(180,8449514115398290841644),(183,3911115113777813061701),(184,106114751733804),(185,16980287532),(186,76170886956408315099004973),(190,9335047908976143106088),(192,1949886),(195,43827361287581155709042713),(196,10847144912193109418018),(197,106113140523052),(198,9335119980310385508393),(199,125906363687014),(200,69218419556781605782618156),(201,19042721724458782177755142),(202,8707700966340850450476),(203,62129789599789),(205,102816619552812),(211,16979460192),(212,207996898847158484416617119750),(213,104461188825136),(214,190),(215,106114751643692),(216,139101106602048),(218,2393487759149767946047280807804936),(220,869299193029853228),(221,508965588677648429),(222,12013019161),(223,869297544567791769),(224,12080513089),(225,12483272824),(226,1139536064278175789),(227,12886376560),(228,98966248071192),(229,105556404969513),(230,450413294755700761),(232,12080578612),(233,2292162378420161783149918089789446),(234,99517749076012),(235,1031423832416747564),(236,1031427131152957484),(237,100617462030380),(238,309519165702374327143257751558),(239,34156250040720328659148841),(240,125906632220716),(241,32039928803544990019239942),(245,954868685393428505),(246,106115154255916),(247,116010624647212),(248,8117526766917120065580),(249,163424709428485057562487685128),(250,15973490832),(251,102816619577494),(252,1135028616427438176),(253,8560307172580884021350),(254,1076465325107781728),(255,589316889576147719058180849708),(257,8412580081103282741285),(258,102266796220470),(260,53332421550148),(262,9297717515585212448808),(264,76169447903185738757054517),(265,28715309017115569353261062),(266,50583374045209),(269,76170776262442421956411437),(270,158471136067117589551607054342),(271,1135023667216056444),(272,18777536138788881991925838679640244230),(273,8707894634869057962028),(274,106115422822553),(275,1031432078149599276),(276,7859218298442515480729),(277,1062975417483051052),(278,563005484932898857),(283,1135006621832806444),(285,454892702174224403),(288,53332421509152),(291,79791760641907464358526992),(293,117110539198508),(295,954868686333870134),(296,102816485154860),(297,118211795402848),(301,1067469672066744364),(302,34088551759894),(306,1062975421309165612),(307,35666890761348763844231199),(308,104465887043750),(310,869297544231649324),(312,138550948823105),(313,76169705842318359369482285),(315,508962286854316073),(319,138555109081153),(321,1062975421309165732),(323,106115691257952),(330,15973441719),(332,63),(342,4353868501140803870751),(343,917544),(344,16040452198),(345,959369537115201580),(346,8117540287061851013164),(347,8744788135111842758700),(349,2292167331389244811841292552388614),(350,19608405105155573492039113428114227206),(351,563012082607030340),(352,12953575611),(353,436899197473169440),(354,12953395353),(355,12953575607),(356,12752117862),(357,111),(358,1182078346846480990967247469579196805022875654),(359,7896107236805650858016),(361,14228652116),(362,7416487439517048553536),(363,454914145604149284),(364,15973490875),(365,563017031214702669),(367,309519165702405862787687718918),(368,1576312102422495255),(369,1062975420436488236),(370,1581243),(371,4353931536691911606319),(372,106115623551020),(376,7933005268139209703493),(388,1459221259950293061),(389,15973490871),(390,1139532213839986740),(391,563012083009724501),(392,55530773651492),(393,105565600006289),(396,450664581570102753222761955380),(397,179226167279687),(398,968391031363125350),(399,179227241136199),(400,118210990497894),(401,14362935495),(402,13423403111),(403,14362927207),(405,35666890761363059643064389),(406,855784546662424678),(407,2190750330704098028477787865759750),(408,4169419070403902808105),(409,6641589058989466239028),(410,7859218306689658028185),(411,238),(412,1532087),(413,3984951630217771237382),(415,43865984357818396412858149784304893968),(416,117110068969524),(418,8560226109437931724809),(419,125907571744870),(421,14124386230435880382682047754516103174),(422,837753101963763736),(424,124259512238235),(425,391859901187997744),(426,3911115113777477517381),(427,125909249630377),(428,138554371768539),(430,68726255427661),(432,14499672302979782205462),(433,7584186448),(434,136353737048184),(435,4077257088502414569080298731397145),(436,103),(438,1139538264443166822),(440,62129655382063),(442,815241702708559896),(443,2656538334189280428041),(445,19949305372673765667954704),(446,91812442480676),(448,864759304619032620),(451,138551351476288),(455,125906229436460),(458,138549739921448),(460,508962288599146537),(461,508967237810757673),(462,131403519107230),(463,16980418604),(480,17614238565688349123615164721960976390),(486,1139516820744765464),(496,1783450743219552262),(499,1783483732595408962),(501,119311441764448),(507,119311441272928),(512,119311307055200),(519,121510330736736),(524,9150562458240732561505),(528,5704925217),(535,68726725288027),(543,62128917159968),(548,121510733455456),(549,139103053766752),(553,14832803936),(555,995415378645057633),(560,1576312102422495262),(568,120960775880800),(570,30528955996465790372315142),(571,119989614136321549866778630),(579,15369789542),(587,139103053717708),(591,1765436344710070278),(598,1805968741356404742),(602,131407277744230),(603,906206264896276632062570922030),(606,131406874599526),(608,1071984269831225446),(609,1071984269830963302),(610,1031433177661751398),(612,1071980969417031782),(613,136904835899494),(614,128108474212454),(615,128108473950310),(618,128106594902118),(623,1117020815994978407),(624,14295670962),(626,14295687349),(631,14610330273066020192322),(634,68726658211932),(635,58830650449961),(645,16980287692),(656,1648378493627318318),(671,102262970974261),(708,139104060285024),(716,1751936541212688390),(718,1769950939722170374),(719,1841997538375368710),(721,1787965338231652358),(722,972864940955304072),(724,1837526928123854914),(725,1842008533760098310),(726,1769972933713297474),(732,118781131196211020866011172),(733,2072672),(734,262470491963644309505084358662),(735,869299194237984937),(736,3763523139640452431888),(738,3252503),(742,3252517),(743,1031443076219551897),(753,119860459208768),(755,25390246441303525526994953),(756,3252549),(759,3252551),(763,292173798835017376867608109072),(768,2072789),(770,106114684428384),(772,119860996178004),(783,106114550341785),(798,19345137664821423367127046),(812,3062438769652003971088),(829,19949305350158516645675024),(833,4612217497064990793783),(862,119860459110452),(867,7416487432919978786868),(877,53332153114677),(879,9150652539580336504876),(882,12282405017),(896,1062975417147826278),(904,16711360608),(924,215421516399323799823862448144),(927,3726688208735562776582),(929,12483723329),(936,32039854976030798694727686),(939,277330608654923735874344075280),(942,2292174755704602402217194485432326),(943,136354073247864),(944,14794797680813739851782),(945,138553096503420),(946,153824413177316021212194034775603890225158),(949,22065331425907433367871508),(958,138550948364341),(963,4353854987593880887321),(974,17593863921672),(983,53332421566496),(984,436896996973273119),(985,508963389318815791),(987,391858252256043033),(989,12148088980),(990,1062975420436652134),(994,127558718234788),(998,139101106503744),(1001,117110136406169),(1004,508962286250303526),(1006,508960090381426713),(1008,2072685),(1010,53332622876737),(1011,136904768659609),(1012,16711983206),(1018,1139540462392574016),(1028,136902687924377),(1029,53332018757652),(1031,9298280537558256099353),(1033,16912957485),(1037,563017030879158357),(1043,30240126828564),(1044,508942495712141344),(1048,16711852128),(1049,6715425583124864860180),(1061,968389382095683686),(1062,16980344941),(1066,531476438915391510),(1068,508966138030858257),(1069,25994340335145330506129426),(1070,59380540940324),(1072,100617462030489),(1076,1044961022799683753),(1077,124259244089522),(1078,1031441426146426982),(1079,1139531116543770772),(1082,12550840484),(1088,64874877435911),(1090,1031442525658071142),(1093,563009333827960868),(1095,328785314464317460),(1097,531457195314110505),(1099,1062975417483559014),(1102,328785314934104084),(1103,508960089911697440),(1104,436889298781020180),(1105,563006585048506404),(1109,508963389520060452),(1110,454916894383218713),(1112,486444290798067748),(1113,486445391383535689),(1115,508960090381426720),(1116,508960089106317320),(1117,436895897998401561),(1119,563012082607030308),(1120,50583374045204),(1126,436896998315450393),(1127,391847256133091353),(1130,118211594469399),(1131,414377898519330836),(1133,454893802491289620),(1135,563009333223923732),(1138,7933005282983690838118),(1142,2211032740307749680867544660066310),(1143,116010624819348),(1144,16980336736),(1151,102816485245076),(1153,855784545856962662),(1155,4612194980717128228917),(1156,391843405828882440),(1160,508966138030923824),(1169,1139532216055365696),(1171,8154447287659701805158),(1173,50583374045252),(1174,680108418610380838),(1176,1071980962973802535),(1182,131407545245776),(1186,414377898519330841),(1192,1076425189040603174),(1195,508963389520060457),(1207,4169401049959085973529),(1213,4169401049958951755801),(1215,120960776331477),(1216,4169419070954866581540),(1217,138551351525429),(1218,1076422440597069897),(1219,50583239565331),(1222,436871705521192977),(1228,131399223705648),(1232,139103053758677),(1235,53332018872345),(1236,508967237542551600),(1238,508967238280519721),(1240,486444291670253609),(1241,9335083946572611223604),(1247,53332421550100),(1248,62129588445220),(1258,124258908332213),(1262,4169419062158102487081),(1263,508942496181854240),(1268,12282405012),(1272,819722210310119483),(1275,90712930852902),(1276,62128917282833),(1277,59380406231075),(1281,22541666254865),(1283,8781668110260619231334),(1293,247724370804678691),(1300,69219341839917902650318868),(1302,100063477383175),(1303,6174711875),(1307,508936997617082376),(1308,328801260268757017),(1309,436879402505281544),(1311,138550545711169),(1314,25390246441303525124358150),(1316,6510215189),(1317,531457195313979417),(1318,59380809375812),(1319,7121163823029634252808),(1321,61026049794084),(1325,46733808017427),(1328,1499317),(1330,100617461989524),(1331,15369412756),(1333,9335119974268372779052),(1334,486444291267928132),(1337,436871705521209361),(1341,959369537115160729),(1346,138551351017525),(1353,7859258841836089974932),(1357,119860459159610),(1359,508960089911664705),(1364,69219341839917901845012500),(1366,16980484301),(1367,16913006645),(1373,1049464070926041191),(1374,16711491686),(1375,12148048025),(1378,436889299586457625),(1379,117112082866329),(1380,14647129172423903354886),(1383,129757943210210),(1386,508960090515644448),(1387,108309143920738),(1390,7969961829221131354137),(1392,116558433525781),(1395,563009333827960900),(1401,125908175700070),(1403,391851654649405465),(1404,4353823453049633685526),(1408,12550840473),(1410,3209981194294838632456),(1412,16980336853),(1420,1044961019846533269),(1421,508963389520125997),(1423,508967237810774061),(1424,495452590638030889),(1428,436896996301938708),(1430,102816485286041),(1431,4353873004192218964018),(1436,53332018855961),(1439,53332622876703),(1440,486445391383207977),(1443,22541666271249),(1445,1031445275242553492),(1447,6678284364016685645909),(1448,50583239335955),(1449,486444288650321940),(1451,12550840468),(1452,2072781),(1454,810740296265924657),(1455,1193490187418746886),(1457,54429986775078),(1458,623986464673543693777091616793),(1464,118211795796121),(1471,30238650343444),(1474,12148088985),(1475,1031432078150107238),(1477,16912908353),(1481,139104864895072),(1482,124258908332215),(1485,16980476117),(1488,1031441426146566246),(1489,15369412761),(1490,563012081197359145),(1494,138551350526005),(1498,1786060),(1507,139104865656952),(1512,4612194980716792684564),(1526,1532085),(1529,508967237810921517),(1533,7248584771),(1534,436879402505281556),(1537,130307430383661),(1542,68725584338964),(1545,463926292795432998),(1546,1116958681775538200),(1549,1580803054310129673),(1551,64878099054599),(1553,53329870921750),(1562,50583642480660),(1564,116004986986521),(1566,53332153114649),(1578,14295670953),(1579,14094319715),(1583,16980410413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ad2077c5bb0cd1 0x7f40d64103854a 0x2d4a083c33708e2 0x4660ad813909da) (w 0x40c09cc5bb0e41 0x6ce14986ee8307 0x73e1498bed0ddd 0x17425b41838306)) (q (w 0x16c430d802b0082 0x10d403f8c3483fb 0x27ec0fe85b90b3a 0x22c45a081a509ee) (w 0x4e203fc4fd02b2 0xa641a941398306 0xb4c14b86c116ba 0xc3408341838272))) (q (q (w 0xfdc14f82970d9a 0x4e2083c1390306 0xa6c0314183853e 0x3ba083c1070272) (w 0x41c0fec03b053e 0x14c2083c13905a6 0x2e2c5cd84ed0596 0x4e408381c7042e)) (q (w 0xcc422982b4838f 0x8be04784010766 0x180404789e90dd5 0x60c0e387a3045e) (w 0x41c3008013020e 0xa7c14b8340838f 0x3bc0de84e0845f 0x41c0e3822f0306)))) (q (q (q (w 0xa5c03e41078272 0x5f42c3407d8162 0x41c0c1868b01ea 0x41c14d867481eb) (w 0x2145e840f581ea 0x4c5c28653020f 0x1ad4169844701ea 0x1bba09cc71d054a)) (q (w 0x4e40bec2930496 0x114c1e441038206 0x4e6200808f11de 0x3d2081c1030701) (w 0xa9c39041398272 0x40e0d881030307 0x6c61428b2d0e0d 0x71e14f82970d9a))) (q (q (w 0x40c0e381fd05a5 0x39c16940f581ea 0x71e14b864c81cf 0x3d20fec0630d81) (w 0xa5c08140f58b76 0x74402f802e845f 0xa7c081402f852e 0x8c411786cc8463)) (q (w 0x4e609c80f4845f 0x8ba137c2970665 0xa7c33441398272 0x3d209cc1030272) (w 0x8c436681bd09c2 0x18040818139052e 0xb9429f40f581ea 0x17c03186668207))))) (q (q (q (q (w 0x40e08181d08273 0x4a117c2a503a1 0x8c6044868b11b6 0x1dd4118803f0dd5) (w 0x8be0e880f5045e 0x159c153880f01dd 0x8bc02f80070e22 0x8c617281c2845f)) (q (w 0x8bc13cc7a701ea 0x94c0408470845f 0x8601081d08103 0x202117c831045d) (w 0x8bc13c425387d6 0x6ae10081aa845f 0x194213cc0570d65 0xb940c582b58526))) (q (q (w 0x62c07742b981ea 0x10040fc84708597 0x3d415c82ca83f3 0x1dd2165c2a70573) (w 0x83c39a864500fe 0xb2c34580130572 0x3bc07a813303f2 0x1fe16587a30596)) (q (w 0x2a6a0fcc447020d 0x6bc30242b98892 0x6be07a804501b6 0x2c8410082b10065) (w 0x13e40c085190a62 0xb2c17282048597 0x6be00980f5035e 0xa4c13c819b0065)))) (q (q (q (w 0x6bc16380590356 0xce00980f509f2 0x1c0c11e87310bed 0x15416082ab0ab6) (w 0x6b407a86e701b6 0x8bc07a8033007e 0xa4c339403380fe 0x81607a82c1035f)) (q (w 0x13e40d5826d035d 0xabc07a8013040a 0x17da019c2a70066 0x36c3838055047a) (w 0x156c39a82ab0582 0x1a2c07a86eb035a 0xfc03f822f0066 0x4b41ce403381ea))) (q (q (w 0x20203fc2ed05d6 0x1c1a040c3eb081e 0xa1c019412d8512 0x9e2019c1ad01ea) (w 0x1fc0c041ab851e 0x2d64601803880ff 0x36c09a858505e6 0xce01980f500fe)) (q (w 0x2abc35a801503a1 0x77400240398066 0x19d4390844701a6 0xb4c31b870b008e) (w 0xa6408f89de80ff 0x1fc1ca807f01eb 0x3c00980330072 0x4e40e8400f8072)))))) (q (q (q (q (q (w 0x5405d4039852e 0x2ee0aa82ba80ff 0xa9435a822d00c5 0xcc33a80130882) (w 0xa7c09ac7210ca6 0xa6c125870683bb 0x3c0ee8a3f050a 0x280c3ab400f826a)) (q (w 0x22ec0fc835d181a 0x46c23784f5010a 0x73c35a41358882 0x5bc57341cf854a) (w 0x5be217846f09ea 0x87a0e7c29f039d 0x1b340de80b709c2 0x3c39081dd852e))) (q (q (w 0xb54264400f839e 0x5fc1c88519059a 0x1f641cc839b02f2 0x1c3427b870b0c6e) (w 0x26c4188847b0a8e 0x13f41cc89571302 0x10ec46b417f8662 0x56c3e681cf8112)) (q (w 0x81600980330d6a 0x62433d845b167d 0xac0d281a1040e 0x16743a885d10b62) (w 0x27e442e89fb0002 0x74c18289c105ae 0x97a015c43b01a6 0xb3411f817b13ba)))) (q (q (q (w 0x156c18283a3028a 0xab400f81f2828b 0x9441b586ef0686 0xfec19089270bc6) (w 0x156c00e81450e2a 0xb5c38689c10da6 0x1c2c31b81d305fa 0xac276858b008e)) (q (w 0x194c372870b0c6e 0x10ec38e89f901a6 0x10ec15682a8803b 0xf84103833e828b) (w 0x34c2ad833b028a 0x13ba0a2c43b13f2 0x16c40a2848d0412 0x42ce85a30bba))) (q (q (w 0x34c00e800182a2 0x1c2c31b857b0876 0x1b4c023871d0492 0x14e200ec6530dca) (w 0x1c341c588b9033a 0x51617e8495158e 0x4f40a284ed0fe9 0x4c04781ef027e)) (q (w 0x4f6019800f0e3a 0x81409e801d05a5 0x194c00780330026 0x4f627e871c803b) (w 0x1c2c31b802b0e39 0xcc00e8203027a 0xcc438e413d8026 0x1c720a2c0130da6))))) (q (q (q (q (w 0x4f40a2825904ee 0x1fa00ec013003a 0x1fe019801d0766 0x14c42ce81e9093d) (w 0x19ec0c9413d93f6 0x91c0a88b5e828b 0xa140808145033e 0x2a7c4ef8127145e)) (q (w 0x47c21d87e501a6 0x4e40048217002e 0xcc00983b300fe 0x5cc169401d803a) (w 0x3c62f800f003a 0xb9c4e08048803b 0x77c2ad8881022a 0x21745f9820b01d6))) (q (q (w 0x12627e885902b2 0x317c03fc05f178d 0xec169829703a2 0x45600e800f008e) (w 0x24c07b80671095 0x1c540a483a10a7a 0x269c4df80c10e1a 0x21445d8c3d0876)) (q (w 0xcc169811b087e 0x7da093c70b003a 0x93404986d30466 0x56c02b8c2311b6) (w 0x29120a2c6b50106 0x1244247814b019e 0x248c2c584ed13f6 0x18dc3d780970e7e)))) (q (q (q (w 0x33e08d843f0766 0x42c1f68add02b9 0xeb408d88b70e1a 0x3fc10c85c082a3) (w 0x2b54062853906e2 0x1c34013838b12de 0x1c32085c7150216 0x32403b83ed113a)) (q (w 0x123c0a582fd04ae 0x29ac085847d10ba 0x544215858b09da 0x46c0a280cf0e2a) (w 0xcc009800f024e 0x27740d440c9803a 0x13b424780551222 0x3942c58c5700a6))) (q (q (w 0x9ec35e844d075e 0xec14b874300c2 0x4fc1558217037a 0xb4c21f80f109c2) (w 0x6f409289df002e 0x4c00780c90076 0x70200bc01d0066 0xec0de82d309c2)) (q (w 0x5e00e80170e3a 0x13f4298817f03bd 0x564107804912ae 0x7414d871c803b) (w 0xcc0098115002e 0x19d403e8688802f 0x944339401d802e 0xcc3248015050a))))))) (q (q (q (q (q (q (w 0x7600e80170cea 0x2a4c21588b70cf1 0x124c27682fd0b16 0x29ec62b814b0922) (w 0x7bc1428673048a 0x47c14b866f011e 0x4c324800f003a 0xabc00b86750066)) (q (w 0x5c33a829b002e 0x6f427081ea801f 0x3c33a82970cde 0x2d3c35a400f802e) (w 0x1cc21c84f9120e 0xe2c1b140178e42 0x12602787d2803b 0x194c00b82d3070e))) (q (q (w 0x10e40838012802f 0xcc00782d300e6 0x44c110853880a7 0xd540b783890246) (w 0x13e42178ae709ea 0x14c0be838680c3 0x4c019800f002e 0xe601c80178e42)) (q (w 0x18d2029c29f002d 0x5203ec6310566 0x3c01c80170362 0xe601980530cd2) (w 0x1b34383804f14f5 0xe43348297050a 0xe600b800f00a6 0xe400b805303b9)))) (q (q (q (w 0x13bc2d78028802f 0x22e40aa84770b32 0xc0c23a8a5b0412 0xf0c17887148053) (w 0x1c3421d86db0112 0x18dc38586530052 0x2ec41340298332 0x10ec04483bd0786)) (q (w 0xa638586370052 0xe607b845d10a9 0x1ad401486db0155 0x3c0cc8653170a) (w 0x132014c0330026 0x21c11a882717fa 0x3dc0aa885a809b 0x1b6c611894516a2))) (q (q (w 0x18dc0cc804d0876 0xd9c46a404d8e16 0x30438a83a100ce 0x227c0a48c350e1a) (w 0x21459489a716fe 0x156c08d843b115a 0x13435a81db0da6 0xcc385800f0052)) (q (w 0x252014c0470026 0xa43e640478106 0xa60078073002e 0xa2026c3b11095) (w 0x1fc0e8405381ae 0x5c02980e7052e 0x18c00a40538052 0xbf4046886e80cf))))) (q (q (q (q (w 0x1ec421f85bd149a 0x1af420d816303fa 0x125c142807d1052 0x213442c8bfb023e) (w 0x12409f8297092e 0x99c109404980ce 0x230461a83bd0a96 0x18ac32888ff00ee)) (q (w 0x10ec02787e513f2 0x156c16980150076 0x20a4142804902e6 0x5c007801300a6) (w 0xee0148033023e 0xba024c86f1769 0x2bc12b402f8332 0x2dc137804f03aa))) (q (q (w 0x12d425e803080a7 0x2ed41a8829500da 0x1d0c06a819b04f6 0x540e381bd027e) (w 0x19e1c581608063 0x14c14b80310d61 0x6f4065402f805e 0x76c027864f049e)) (q (w 0xcc01d8053005e 0x1cc0148017001e 0x2e1435a4017801e 0xbe5fe80c28053) (w 0x3a018c3770695 0xa6c00b403b80e6 0x118402e846880a7 0x1762d8860b005a)))) (q (q (q (w 0x269a036cb1b0051 0x179c3ce407d8576 0x10fc071807d065e 0x46c42e8153091e) (w 0x194a03ec47d09fa 0x18dc0cc807d00da 0xa2036c3290e16 0xbf447287150db6)) (q (w 0x4ea014c43b14da 0x21845ab85a50626 0xa8435a808f0452 0xf401482d3080e) (w 0x212a014c06d09fa 0x30438a80931872 0x1b4042811b187a 0x25fa036c0290ca6))) (q (q (w 0xcba041c3ed1246 0x10fc3d780970e7e 0x1b416980830e2a 0x18dc01486530236) (w 0xec0c184fd0652 0x5c00780330026 0x13f400e400f80a6 0x14c007870d0076)) (q (w 0x3e0198013002e 0x305200bc2a70f4d 0x66440480b70542 0xc1459787508053) (w 0x29b40dd82bb01a6 0x11f421d885d02a6 0x1adc318855709fa 0xeb4563403b9636)))))) (q (q (q (q (q (w 0x2c09780b480a7 0xe0c297851903ea 0xc9c24782fd0686 0xec35f840700a6) (w 0x11f41128279047a 0x2c6c35884fd007a 0xcc0cc82af0052 0xee007800b0026)) (q (w 0xe422d831b0579 0x16742f6849f167e 0x1ecc069830513f2 0x191439a86eb14da) (w 0x10ec42e82a702a6 0xf62ab84fd08fa 0xa9c3ba8ad70669 0x317c01e88ab0296))) (q (q (w 0xabc27e80290076 0x3c01981990016 0x2e194801308fa 0x2172014c2a10d91) (w 0x1e8a01dc58509da 0xabc0ac803b054e 0x146416c403b8026 0x14e153868a807b)) (q (w 0x13f45a0800b18be 0x159a005c0130076 0x1b6344803b9576 0x4c112828904f1) (w 0x2c036800f03a2 0xec58d87a080db 0x1b40cc81d10016 0xdc028403b8026)))) (q (q (q (w 0x52c29c8201036e 0xe2c4ab885d0cde 0x13f458d84df0d72 0x2c00780330052) (w 0xa601d80130ac6 0xa462f81bf1025 0x2c43444037801e 0xa601480370077)) (q (w 0x317c00582a70e91 0x1dd45b88782806f 0x4240bc8c13054e 0x52c45985390402) (w 0x13f401b838b10ba 0x2c1928033055e 0xa4009856318be 0x1e8a005cc5f00a6))) (q (q (w 0xa60ac89571146 0x2e0098c5f0016 0x17201bcb1b055d 0x7403e40518b3a) (w 0x1adc32682af09fa 0x2c01980370c62 0x255c364400b8026 0x2e009800b0542)) (q (w 0xde31e8361093d 0x16fa036c2a70d99 0x21d4409407d8582 0xabc27e885d0296) (w 0xa40098c5f0016 0x11aa005c01318be 0x98407c83b90202 0xa61bd8031005e))))) (q (q (q (q (w 0x2c7c0f381e916c5 0x125424884810052 0x13f407180eb1162 0x26b419881de8053) (w 0x56428388bf0872 0x19bc11281aa805f 0xe0c36383448063 0x2ce461e8a6d018e)) (q (w 0x20e08d843b010a 0x24c04e831d0d81 0x16c4240859c810f 0x31403c802d065e) (w 0xb1c481402d8182 0xb404980870d62 0x1ae426a80830d7e 0x46c21f80e3003a))) (q (q (w 0x1b2427e80310c9a 0x2c00780330026 0xa8433786b70c62 0xac06e8042803b) (w 0x1ac419883b30876 0x13f44d685190616 0x56435b86310d92 0x4c0078033003a)) (q (w 0x2af400b401d8542 0x317c00e800b0076 0xc6163832c802f 0x14201dcb850039) (w 0x26fc5fe80c702a6 0x21410a80d30052 0xa62ad811b0876 0x24c04e831d0f05)))) (q (q (q (w 0xca40148775005a 0x46c21f87350c8a 0x1182014c4fd01c6 0x183c23f85770166) (w 0x292c25683e10b7a 0x5ac43a8707047a 0xe2c56a824106e2 0x10fc07180290e92)) (q (w 0x19a4375811b0ab6 0x13f401886450e6a 0x74019803b054e 0xabc00b800f0016) (w 0x317c029801318be 0xa9c62f87a2802f 0xb60e280328053 0x13f40ac80b70055))) (q (q (w 0x10a018c7350c8a 0x10ec0188669010a 0x4c27e802d0eea 0xb60198029002e) (w 0x1bac163837d04d1 0xb41d9833118be 0x4c0ac801d001e 0xbc0148017041e)) (q (w 0x4c01980170052 0x61c06d400b8016 0x8400740178556 0x55415d82ae803b) (w 0x22c3b24021877a 0x2644c389f901fa 0x202c1828833091a 0x19c4044843b055e)))))))) (q (q (q (q (q (q (q (w 0x19bc33b862d0cfe 0xb140f680330026 0x15a014c00f0016 0x4c007802d85ca) (w 0x2dc3f0802a805f 0x1b2435f86b70c62 0x10ec06986c90002 0x18c435b86bf0d62)) (q (w 0x7b400e8029005e 0xb740198013016e 0x202a000c00b001e 0x2b84010c8d70042) (w 0x384517847d183e 0x6144a840298876 0x17400b859d0302 0x269c5bf89bf0a96))) (q (q (w 0x46c10a80c7115a 0xa432686b101ba 0x11f460f8a2f01a6 0x26a00bc0e10876) (w 0x30436086b90742 0x46c10a88ad134e 0x9e4145864d01ba 0x4c00b81ad0582)) (q (w 0xfc019843b001e 0x11c1574017801e 0x18ec01f86dd0053 0x5c35f865b0e52) (w 0x5e019800f0026 0x2fa015cae10231 0x3745018b7f0cf6 0x18c432686b10d92)))) (q (q (q (w 0x5c51780d30056 0xfc019843b0026 0xae00e8001001e 0x2b142a4823911d9) (w 0x56c11d8b53049a 0x1afc32d863b15c2 0x400e80170056 0x82000c0330026)) (q (w 0x10ec04487350c8a 0x187c15881fe802f 0xa2c13c82c10372 0x1b343458171002e) (w 0x760ad81ce802f 0xa200bc6cd002e 0x1baa010c7350c8a 0x4c34580210422))) (q (q (w 0x19a400e8033001e 0x43668775002e 0x2c00780330026 0x1af401680128003) (w 0x2c0078b09027e 0x5c01686cc802f 0x600780130002 0x124429d8a2d0e7d)) (q (w 0x2afc1e6401781d6 0x34c18280170296 0x96c22b841b14da 0xf3200bc42b09da) (w 0x306c170401d80c6 0x30f44df80c1018e 0x96a010c11b010a 0x27e445b80210a16))))) (q (q (q (q (w 0x10ac2c28b590292 0x7408d82af0b0e 0x76005800f0066 0x3043c080930099) (w 0xda4042811b119a 0x1ba412d88bb0e8e 0xcc03f875f0272 0x2d6402c858500be)) (q (w 0x8600e800f0016 0x16145ac8059002d 0xcc00986010b0e 0x196200bc00b001e) (w 0x269c51780a7027a 0x17143b0811716a2 0x6407f860d0c1e 0x106c0a480c105c2))) (q (q (w 0x115c0028085187a 0x46c21584ed04b6 0x7401080170a16 0x4c2c2858716b2) (w 0x1a2a002c00b0066 0x4002800f0006 0x18c33440178016 0x660058001000a)) (q (w 0x263433d80bf0f45 0x10ec0428b5116fe 0x30200ec7350c8a 0x860cc898d0256) (w 0x1dd40108077046d 0x17c3d3811b003a 0x7402c86ea803b 0x400280170032)))) (q (q (q (w 0x2c00780330026 0x532002c2930003 0x9f406880e906b2 0x6e430f81290286) (w 0x5c400282790582 0x3c00982a50cde 0x724000857b0016 0xb9438140058002)) (q (w 0x6622082de802f 0xb2416c861f00f5 0xe240b0401d8582 0x1d72010c32906aa) (w 0x244445b83010222 0xafc00c80210d72 0x1adc318842f09ea 0x1acc160844109f2))) (q (q (w 0x1415286c90526 0x400780330026 0x22dc0838060800b 0x4c364811b0882) (w 0x18c4005800f05ba 0x4019802f000a 0xa645b816e8043 0x8409a86c909f2)) (q (w 0xbc35b84410236 0x4c0008033000a 0x13c1498374800b 0x2c00280630c92) (w 0x52c06540218002 0x13e400c888b0cb6 0xa4c32882450cca 0x8403186550c56)))))) (q (q (q (q (q (w 0x4c00080330882 0x5a002c00b000a 0x7e4014400b8526 0x110408d800b09f2) (w 0xcc0078001000a 0xa7c0d940018026 0x3e05080a2800b 0xada009c48b0001)) (q (w 0x403787bd1742 0xa4c17286b2802f 0xc17281ae8033 0x13aa010c019054e) (w 0xb6c2d4851904ea 0x151c31e859f0986 0x11740f281790a86 0xc6457b8af907b2))) (q (q (w 0x29cc21783170d8e 0x133404384ed03f6 0x2dc0cc84870f7a 0x407086b10c62) (w 0x48c30681368053 0xae18f85c10bde 0x1ae2016c2b704c9 0xa622087dd0052)) (q (w 0x55a00bc2a7002d 0x2dc1d982530102 0x3140878036805f 0x9c04e8b47036a) (w 0xc401786c08063 0x5c35c8027146e 0x1ac407086c90052 0x21aa00bc2dd0c62)))) (q (q (q (w 0xa60008487048a 0x13340a5837d0985 0xbe000848710da 0x1dc59480290e79) (w 0x21b436b86f303b2 0x22dc1538293071e 0x408d84410016 0x2d2c0b282b88017)) (q (w 0xa4c00081d705c6 0x2c17282a70122 0x70a005c021002e 0x1b7a00bc00103b2) (w 0x75c1718b4b0892 0x1dc00b40318002 0xe3c4368747113a 0x5e15380010236))) (q (q (w 0x2d2a018c0910061 0x95418a80338436 0x5dc0008031090e 0x74400b80910002) (w 0x53a005c0210016 0x4840de8555075e 0x5e00084870d6a 0xa9c00081e10009)) (q (w 0x2e00580170043 0xbf4215807703e1 0x5e4bd87dd1142 0xb8c5a5816502bd) (w 0x5c048800103ae 0x1e8c436868b0e92 0x4366838f18aa 0x146449881a2802f))))) (q (q (q (q (w 0x1d24139802712de 0xc6000820f090e 0xd622483af0069 0x32c18a80910065) (w 0x5c0bb8001090e 0x2e00580010d9a 0x1ef4203808d0199 0x24f40c040178002)) (q (w 0x1acc16082650067 0x1b241c580010526 0x400b86b9090e 0x42438282802f) (w 0x121c01a802c806f 0x154c2e740358002 0x400b8401006a 0xa4400e86b2802f))) (q (q (w 0x5e00b86c90a02 0x5c00ec29f0d69 0xad200bc00b0c9a 0xb9432840358496) (w 0x201ac0350522 0x10e047803b94ce 0xd600b800b006a 0xa74329824b0699)) (q (w 0x76400240478ca6 0x2c01a8047011e 0x1bba027c001002e 0x23c14e829116ae) (w 0x5c01a8047009e 0x2e8c36640178016 0x2c00b86690002 0x5e1d78b948017)))) (q (q (q (w 0xb201ac03f0015 0x9c40008487002e 0xa7400580350d6a 0xb636680350d6a) (w 0x201ac16d0001 0x4c184404782ca 0x1460bb8000809f 0x2029c4a50001)) (q (w 0x4c0a040578322 0x176434800080b3 0x202fca290001 0x2aa400040619632) (w 0x1e60ec800080df 0x203dc3150001 0x2b3c000407f9366 0x20e5c380008103))) (q (q (w 0x2043c4cb0001 0x3cc0004089910a 0x24643680008117 0x204ac4cd0001) (w 0xdb40004097898a 0x2863e280008137 0x2051c4870001 0x133c00040a7912e)) (q (w 0x2be3f480008157 0x2058c3570001 0x1c0400040b3873e 0x2de3de8000816b) (w 0x205dcaf30001 0xd1c00040bf856e 0x30e0c780008183 0x2063c2270001))))))) (q (q (q (q (q (q (w 0x8ac00040c984ca 0x33611180008197 0x2067cba30001 0x63400040d581b2) (w 0x3660b4800081af 0x202dc05b0001 0x4c4000406580ca 0x38e5a5800081bb)) (q (w 0x732000c1750001 0x4c10640e58026 0x39e14f871e8027 0x2bc00584e50059) (w 0x29c06e80528017 0x176055805c805b 0x37606580dd018d 0x3a62bd82a50015))) (q (q (w 0x1cac01482a50d6d 0xbdc34187b70de2 0x156c32a82fb05f2 0xa607487330daa) (w 0xba02dc05b0121 0x1e8c009820f1332 0xca405b84ed00b6 0x2424011804a805f)) (q (w 0x28dc015809d00d2 0x1a2c4b780271476 0x8d43d1838b01ba 0xb2011c00b0dd6) (w 0x1a2a015c0ab0146 0x8c3d1803100ba 0x19a4051802f0e92 0xb0417440238052)))) (q (q (q (w 0xa5c390828b0e0e 0xb94383402d8052 0x8c0168289005f 0xa400582970e42) (w 0xae1c5802a8047 0xa41b286010045 0x8c30087348047 0x2eb401f80238052)) (q (w 0x19da014c00b052e 0x30439280c31472 0x1c2a016c2f505ee 0xb435b8297007e) (w 0x8e01486550046 0x8a014caad1769 0x2992011c0af0c02 0x2a016c08f0152))) (q (q (w 0x8c37280318d6e 0x1bc42ba89f08097 0x1b5439a824b0ab6 0x17600580310e66) (w 0x172034c44908e1 0xcc0644091854a 0x1d241c580a30582 0x17454287a300b6)) (q (w 0x174048877d0122 0x16e02387628067 0x32204ec2e51509 0x1c84099806900b6) (w 0x100404e87070502 0x8c05180910066 0x10c018403380ba 0x10e01982a30046))))) (q (q (q (q (w 0x10c39a82a10015 0xce01f800b8066 0x5c06480471769 0xb401889830146) (w 0x5e019800b0046 0x2a016c04b0015 0xa8c096400b8672 0x2e00b802d0016)) (q (w 0x23407140178166 0x8c1d7844d0176 0xa8403f402d8016 0x2684016800b002e) (w 0xda00bc00b005a 0x23c0248051155a 0x2c00b802300f6 0x2c04387e68017))) (q (q (w 0x340a3400b8046 0x360688171019a 0x1eea00bc035014d 0x24b2011c0ab00c2) (w 0xb6044804d02f2 0xa34297803d0df1 0x1824016873b0716 0x2c00684ed008e)) (q (w 0xb61518073046a 0x1194276821d0a69 0x3143c380cd0246 0xc5c19e8519160a) (w 0x15c04b8a07003e 0x414131817903ca 0x36432d8073119e 0x18ec0cc82dd0146)))) (q (q (q (w 0x7e0b8800b0ed2 0x1304276898500e5 0x7c39d8323001a 0xa8c055800b0146) (w 0x1afc11a80e1005a 0x7e00587750016 0x206c02685451259 0x5e406584ed017e)) (q (w 0xac039402d8112 0x344366802d0d72 0xe2c07e809e805b 0xa9421d8013116e) (w 0x6c00684ed00e6 0x66407082dd005a 0x6e05180b0801b 0xb04039850100cd))) (q (q (w 0x1b3435c82910d66 0x36006801b0542 0x31a016c5e9009d 0x1b0421c892b05fa) (w 0x1b6c3c140318d9a 0xc601882a50067 0x65a009c1990025 0x130428c80730716)) (q (w 0xa8c00983290646 0x2ac051803100da 0x1ac2006c01f001a 0x34009c6eb054a) (w 0x81c07683c0801b 0xb040c085191352 0x3ec14989f90d66 0x22dc1c5830f08ce)))))) (q (q (q (q (q (w 0x10e4318808b0d72 0x1b2400586bf0cde 0xb0c01683e6803f 0xca452484210712) (w 0x23041d1830f0d6e 0x2c35f84391256 0x7a402c87388063 0x26a4290804114a6)) (q (w 0xf9c3ae861b0b9a 0x1ae419582ff0b5a 0x1b0449580390062 0x384364801f061e) (w 0x19bc21c86310d6e 0x7e366800b0d7e 0x150c1f3802d0775 0x2e9440d842f0712))) (q (q (w 0x1b2428080df061e 0x1adc3378439003e 0x7e00586bf0d9a 0xca016c00d054a) (w 0x7c00587750116 0x26405c88b68063 0xe2c36d843b1592 0x2c3ba86450f46)) (q (w 0xb434580310e92 0x36009800d003e 0x2041c584ed06c5 0x28c055801b0d72) (w 0x27dc02940138d92 0x24ac01c82fd0cf6 0x28c04a808b0d82 0x2c35f80e10d6e)))) (q (q (q (w 0x9435c401b8cde 0x83c06989f90036 0x1b2405980130cde 0x3400586bf0876) (w 0x6e15080b28027 0x1ac2009c00d0026 0x34009801f8036 0x1a009c023001b)) (q (w 0x1dc01d40258016 0x19a2016c0a900de 0x28c016806301ca 0xcac052825c805b) (w 0x170c2d481e303d2 0x19ec28184f307c2 0x14e42d1859d0b56 0x47450d80d304e6))) (q (q (w 0x83c1c588b70222 0x1a2c3a487a31176 0xb415386450e6a 0x156c06080250876) (w 0xa4c5f686d0804b 0x3400980250dd6 0x46c61e82ce8027 0xf3420c80bd07ca)) (q (w 0x11406080cf015a 0x10ac22b8423035a 0x4c003858716b2 0xe1a006c00b001a) (w 0x6c006800b002a 0x2c00680150d6a 0x2ac01a80a08027 0x3d400440158026))))) (q (q (q (q (w 0x1bbc03b8078804b 0x2a4390829300de 0xa7c012868a805b 0x5400980a3005a) (w 0x56005800d05a6 0xa9c012c29b0e41 0x65200ac00d002a 0x2d4008816700f2)) (q (w 0x28c06a80a900ca 0x1c3414286f28023 0xeec1d089d50182 0x24169843b0056) (w 0x20c17e800b0146 0xa6c369402b806a 0x224c58086ee805b 0x286c06985a307c2))) (q (q (w 0x22dc3298111023a 0x1c3400481cb0fba 0x1c2c31b86750182 0x4400582d30876) (w 0x4414d855b0056 0x4c0068011005a 0x1e9c0818009802a 0x1f40e1400d8012)) (q (w 0x4600487a7001a 0x4e406088bb0e8d 0x24344800b0ee6 0x56060800c8027) (w 0x543a380df0f41 0x44344800d0026 0x1e9c07380090f4e 0x6c0e8400d8012)))) (q (q (q (w 0x8c008c00d0012 0x3043b587468027 0x2cc0678667010a 0x1a2400587730e66) (w 0x1ba400680110026 0x6400e40098012 0xbc390400d8d9a 0x3415282970516)) (q (w 0x21403c8650801b 0x4001401180ee 0x28c01a805306de 0x237a000c0170156) (w 0x1944042800380be 0x28c05482e50526 0xa9c0058007088e 0x62a003c00d0042))) (q (q (w 0x9440024013854e 0x2400680070026 0x2ac0504005854e 0x19ec52740078152) (w 0x2274013810d0bee 0x21403a8a030e92 0x1c1c11e8a4b0182 0x1dd403182e501de)) (q (w 0x1a2c2ad800b0e6a 0x1bac004800d000e 0x9443834007800a 0x1c390821f050a) (w 0x1e0058005001a 0x7ea000c0010049 0x28c04a808b16ca 0x2c3ba86eb0ab6))))))))) (q (q (q (q (w 0x1cd4042876b0e92 0x4345800b0eea 0x33c33440018dd6 0x3400280070002) (w 0x2ac04d80708003 0x1b040358bb4800b 0x36c1308055001e 0x18c435b81ad0556)) (q (w 0x143378893047a 0x2ab42c440078d66 0x3bc50d8006801b 0x1acc107823d0bee) (w 0x15ec0d386b70cde 0xaac00280b301c2 0x340d680db00aa 0x4172801f0036))) (q (q (w 0xa6c35a40058012 0x1405980078542 0xa3c54d40058002 0x2cc478800d05ca) (w 0x161c2258028801f 0x240008005002e 0xcdc28c80d6800b 0x19d42f1844b0b06)) (q (w 0xa6c059400d801a 0x69c0078005001a 0x1e9a000c0090002 0x1c7a002c0010462) (w 0x2e4c000800504fe 0xfc000c0090002 0x2abc5c586b4800b 0x111c0014009800a)))) (q (q (w 0xa4c15380a90022 0x2c051803f05a6 0x1d22001c0010012 0x9ac04980c1111e) (w 0x19a434582c7010a 0x30c0018775043e 0x400482430016 0x2cc00080090dca)) (w 0x45308005000e 0x369015e 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h52 h58 h63 h64 h66 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u94 := (R u30 Z1500 30)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1182,Z2261,Z3689⟩,⟨Z450,(R u30 Z1501 30),(R u57 Z2497 57),Z3991⟩,⟨(R u7 Z725 7),Z1724,Z2768,Z4060⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4144⟩⟩,⟨⟨Z158,Z1209,(R Z2299 u173 173),Z3824⟩,⟨Z509,(R u30 (R u14 Z1517 14) 30),(R Z2589 u122 122),Z4009⟩,⟨Z775,Z1799,(R Z2832 u63 63),Z4077⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2064,Z3321,(R Z4162 u120 120)⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1251 57),(R u14 Z2345 14),Z3927⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1583,(R Z2641 u123 123),Z4026⟩,⟨(R u1 Z819 1),Z1861,(R u57 Z2923 57),Z4108⟩,⟨(R (R (R Z1072 u69 69) u81 81) u117 117),(R (R Z2142 u58 58) u170 170),Z3390,(R (R (R Z1072 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1364 u28 28) u155 155),(R Z2408 u63 63),Z3954⟩,⟨(R u14 Z609 14),(R u30 Z1609 30),(R Z2696 u120 120),Z4043⟩,⟨(R Z887 u2 2),(R u37 Z1907 37),(R u57 Z3015 57),Z4128⟩,⟨(R u7 Z1139 7),(R (R Z2217 u111 111) u123 123),Z3610,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1191,Z2265,Z3750⟩,⟨(R u14 Z459 14),(R u30 Z1505 30),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3996⟩,⟨(R u71 Z742 71),(R Z1735 u2 2),Z2778,(R Z4064 u63 63)⟩,⟨Z943,Z2025,(R (R (R Z3208 u94 94) u125 125) u128 128),Z4148⟩⟩,⟨⟨(R Z162 u2 2),Z1220,(R (R Z2325 u111 111) u125 125),Z3868⟩,⟨Z525,(R u30 Z1522 30),(R Z2593 u122 122),(R Z4013 u120 120)⟩,⟨Z790,Z1818,Z2863,Z4085⟩,⟨Z1008,(R u57 Z2076 57),Z3325,(R Z4166 u63 63)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1288,Z2356,Z3940⟩,⟨Z573,Z1588,(R Z2646 u123 123),(R Z4030 u120 120)⟩,⟨(R Z833 u145 145),Z1869,(R u57 Z2927 57),Z4112⟩,⟨(R u30 Z1091 30),(R Z2166 u122 122),Z3446,(R u30 Z1091 30)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1389 u92 92) u123 123),(R (R Z2457 u44 44) u176 176),Z3958⟩,⟨(R (R (R Z647 u69 69) u73 73) u78 78),(R (R Z1653 u92 92) u94 94),(R u37 Z2716 37),Z4047⟩,⟨Z903,(R u101 Z1932 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4132⟩,⟨(R u7 Z1149 7),(R (R Z2222 u111 111) u123 123),Z3635,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z1197,Z2269,Z3756⟩,⟨(R u66 Z486 66),(R u30 Z1509 30),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4000⟩,⟨(R u14 Z762 14),(R u66 Z1753 66),Z2799,Z4069⟩,⟨Z961,Z2031,(R (R (R Z3259 u123 123) u125 125) u128 128),(R Z4152 u63 63)⟩⟩,⟨⟨(R u66 Z179 66),(R Z1233 u120 120),(R u14 Z2333 14),Z3903⟩,⟨(R (R Z543 u67 67) u73 73),Z1559,(R (R Z2618 u52 52) u179 179),Z4017⟩,⟨Z802,Z1831,(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4095 u120 120)⟩,⟨Z1019,(R u121 Z2102 121),Z3352,Z1019⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2367,Z3944⟩,⟨Z585,Z1592,Z2681,Z4034⟩,⟨Z868,(R u37 Z1879 37),(R u121 Z2943 121),Z4116⟩,⟨Z1109,Z2170,Z3505,Z1109⟩⟩,⟨⟨Z386,(R Z1393 u123 123),Z2472,Z3982⟩,⟨(R u30 (R u14 Z671 14) 30),(R (R Z1657 u92 92) u128 128),Z2755,Z4051⟩,⟨(R u66 Z907 66),(R u101 Z1939 101),(R u57 Z3110 57),(R Z4136 u120 120)⟩,⟨(R u71 Z1165 71),Z2253,Z3647,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1201,Z2275,Z3818⟩,⟨Z499,(R u30 Z1513 30),Z2573,Z4005⟩,⟨(R u14 Z770 14),Z1773,Z2806,Z4073⟩,⟨Z970,Z2055,Z3317,(R Z4157 u63 63)⟩⟩,⟨⟨Z185,(R u57 Z1244 57),Z2341,Z3917⟩,⟨Z547,(R Z1579 u63 63),Z2626,Z4022⟩,⟨(R Z807 u78 78),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4103⟩,⟨Z1028,Z2135,Z3384,Z1028⟩⟩,⟨⟨(R u7 Z339 7),Z1341,Z2383,Z3949⟩,⟨(R Z596 u92 92),Z1598,Z2688,Z4039⟩,⟨Z877,(R u101 Z1891 101),(R u57 Z3002 57),(R Z4124 u120 120)⟩,⟨(R Z1127 u94 94),(R (R Z2194 u44 44) u171 171),Z3545,(R Z1127 u94 94)⟩⟩,⟨⟨(R u14 Z441 14),(R (R Z1495 u94 94) u125 125),(R (R Z2486 u111 111) u128 128),Z3987⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1677 1) 37),Z2764,Z4056⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u57 Z3124 57),Z4140⟩,⟨(R u71 Z1172 71),Z2257,Z3665,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1183,Z2262,Z3690⟩,⟨(R u14 Z452 14),(R u30 Z1502 30),(R u57 Z2499 57),Z3992⟩,⟨(R u71 Z733 71),Z1726,Z2769,(R Z4061 u120 120)⟩,⟨Z926,Z2011,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4145⟩⟩,⟨⟨Z159,Z1210,(R u101 Z2307 101),Z3825⟩,⟨Z512,(R u30 Z1518 30),Z2590,Z4010⟩,⟨Z776,(R (R Z1813 u67 67) u97 97),Z2850,(R Z4078 u63 63)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),(R u57 Z2067 57),Z3322,(R Z4163 u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1265 121),Z2346,(R Z3931 u120 120)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1584,(R Z2642 u123 123),Z4027⟩,⟨(R u1 Z821 1),Z1866,(R u57 Z2924 57),Z4109⟩,⟨(R (R (R Z1075 u69 69) u81 81) u117 117),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3424,(R (R (R Z1075 u69 69) u81 81) u117 117)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z1365 u28 28) u155 155),Z2435,Z3955⟩,⟨(R Z625 u5 5),Z1614,(R Z2698 u120 120),Z4044⟩,⟨(R Z889 u2 2),(R u37 Z1908 37),Z3052,Z4129⟩,⟨(R u7 Z1143 7),(R (R Z2219 u111 111) u123 123),Z3613,(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z1193,Z2266,Z3752⟩,⟨(R u66 Z480 66),(R u30 (R u14 Z1506 14) 30),Z2541,Z3997⟩,⟨(R u71 Z748 71),(R Z1737 u2 2),Z2796,Z4065⟩,⟨Z948,Z2028,(R (R (R Z3209 u94 94) u122 122) u125 125),(R Z4149 u120 120)⟩⟩,⟨⟨(R Z163 u2 2),Z1222,Z2329,Z3895⟩,⟨Z529,Z1553,Z2594,Z4014⟩,⟨Z791,Z1819,Z2869,Z4087⟩,⟨Z1012,(R u57 Z2080 57),Z3327,(R Z4167 u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R u30 Z1305 30),Z2358,Z3941⟩,⟨Z577,Z1589,Z2675,Z4031⟩,⟨Z864,Z1870,(R u57 Z2928 57),(R Z4113 u63 63)⟩,⟨(R u30 Z1094 30),(R Z2167 u122 122),Z3488,(R u30 Z1094 30)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1390 u92 92) u123 123),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3959 u63 63)⟩,⟨(R u14 Z656 14),(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2722 u181 181),Z4048⟩,⟨(R u66 Z904 66),(R u101 Z1933 101),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4133⟩,⟨(R u71 Z1158 71),Z2250,Z3641,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z1198,Z2270,Z3757⟩,⟨Z493,(R u30 (R u14 Z1510 14) 30),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4001⟩,⟨Z765,(R u66 Z1754 66),(R (R Z2800 u117 117) u120 120),Z4070⟩,⟨(R (R Z964 u67 67) u81 81),Z2033,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z4154 u120 120)⟩⟩,⟨⟨(R u66 Z181 66),Z1235,Z2335,Z3905⟩,⟨(R Z544 u67 67),Z1564,(R (R Z2619 u52 52) u179 179),Z4018⟩,⟨Z803,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2882 u52 52) u184 184),Z4097⟩,⟨(R Z1020 u92 92),Z2117,Z3353,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z1338 u92 92) u122 122),Z2369,Z3945⟩,⟨(R Z593 u92 92),Z1594,Z2682,Z4035⟩,⟨Z871,(R u37 Z1880 37),(R u121 Z2944 121),Z4118⟩,⟨Z1112,Z2188,Z3506,Z1112⟩⟩,⟨⟨(R u1 Z389 1),Z1447,(R (R Z2482 u111 111) u128 128),Z3983⟩,⟨(R (R u14 Z674 14) u142 142),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2757,Z4053⟩,⟨Z908,(R u101 Z1940 101),(R u57 Z3111 57),Z4137⟩,⟨(R u71 Z1167 71),Z2254,Z3651,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1202,Z2276,Z3820⟩,⟨Z500,(R u30 (R u14 Z1514 14) 30),Z2579,Z4006⟩,⟨(R u14 Z771 14),Z1787,Z2807,Z4074⟩,⟨Z971,(R Z2058 u120 120),Z3318,Z4159⟩⟩,⟨⟨Z186,(R u57 Z1245 57),(R u14 Z2342 14),Z3921⟩,⟨Z548,Z1580,Z2627,Z4023⟩,⟨(R Z808 u78 78),Z1846,(R u57 Z2920 57),Z4105⟩,⟨Z1032,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3385,Z1032⟩⟩,⟨⟨(R u7 Z340 7),Z1358,Z2386,Z3951⟩,⟨(R Z597 u92 92),Z1600,Z2689,Z4040⟩,⟨Z879,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3003 57),(R Z4125 u120 120)⟩,⟨(R Z1128 u94 94),(R (R Z2195 u44 44) u171 171),Z3550,(R Z1128 u94 94)⟩⟩,⟨⟨Z443,(R (R Z1496 u94 94) u125 125),Z2488,Z3988⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1678 1) 37),Z2765,Z4057⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),Z3158,Z4141⟩,⟨(R u71 Z1174 71),Z2258,Z3666,(R u71 Z1174 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1186,Z2263,Z3691⟩,⟨(R u14 Z453 14),(R u30 (R u14 Z1503 14) 30),(R u57 Z2503 57),Z3993⟩,⟨(R u71 Z736 71),Z1729,Z2770,Z4062⟩,⟨Z932,Z2022,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),(R Z4146 u63 63)⟩⟩,⟨⟨Z160,Z1213,(R u101 Z2311 101),Z3854⟩,⟨Z515,(R u30 (R u14 Z1519 14) 30),(R Z2591 u122 122),Z4011⟩,⟨Z777,(R (R Z1814 u67 67) u97 97),(R (R Z2855 u117 117) u120 120),Z4079⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u57 Z2070 57),Z3323,(R (R Z4164 u63 63) u120 120)⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1268 121),(R u14 Z2347 14),Z3935⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1585,(R Z2644 u123 123),Z4028⟩,⟨(R u1 Z827 1),Z1867,(R u57 Z2925 57),(R Z4110 u120 120)⟩,⟨Z1076,Z2156,Z3425,Z1076⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1366 u28 28) u155 155),Z2444,(R Z3956 u120 120)⟩,⟨Z641,(R u30 Z1620 30),(R Z2699 u120 120),Z4045⟩,⟨Z901,(R u37 Z1910 37),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4130 u63 63)⟩,⟨(R u7 Z1146 7),(R Z2220 u123 123),Z3632,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z1194,Z2267,Z3753⟩,⟨(R u66 Z481 66),(R u30 Z1507 30),Z2560,(R Z3998 u63 63)⟩,⟨Z758,Z1750,Z2797,Z4067⟩,⟨Z950,Z2029,(R (R (R Z3210 u94 94) u122 122) u128 128),Z4150⟩⟩,⟨⟨(R Z164 u2 2),Z1225,Z2330,Z3899⟩,⟨(R (R Z540 u67 67) u73 73),Z1554,(R (R Z2615 u52 52) u179 179),Z4015⟩,⟨Z794,Z1822,Z2875,Z4089⟩,⟨(R Z1017 u92 92),(R u121 Z2093 121),Z3328,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2361,Z3942⟩,⟨Z579,Z1590,Z2676,Z4032⟩,⟨Z865,(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4114⟩,⟨Z1103,(R Z2168 u122 122),Z3491,Z1103⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1391 u92 92) u123 123),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3980⟩,⟨(R u30 (R u14 Z664 14) 30),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2753,(R Z4049 u63 63)⟩,⟨Z905,(R u101 Z1936 101),(R (R (R Z3103 u92 92) u123 123) u128 128),Z4134⟩,⟨(R u71 Z1161 71),Z2251,Z3644,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),Z1199,Z2271,Z3811⟩,⟨Z496,(R u30 Z1511 30),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4002⟩,⟨Z768,(R u66 Z1758 66),(R (R Z2802 u117 117) u120 120),Z4071⟩,⟨(R (R Z966 u67 67) u81 81),Z2034,(R (R (R Z3262 u111 111) u123 123) u128 128),Z4155⟩⟩,⟨⟨(R u66 Z183 66),(R u57 Z1239 57),(R u14 Z2336 14),Z3907⟩,⟨(R (R Z545 u67 67) u73 73),Z1565,Z2621,Z4019⟩,⟨Z804,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z2883 u64 64) u184 184),Z4099⟩,⟨(R Z1021 u92 92),Z2122,Z3359,(R Z1021 u92 92)⟩⟩,⟨⟨Z334,(R (R Z1339 u94 94) u122 122),Z2372,Z3946⟩,⟨Z594,Z1595,Z2683,Z4036⟩,⟨Z873,(R u37 Z1885 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4120⟩,⟨(R Z1123 u94 94),(R (R Z2191 u44 44) u171 171),Z3519,(R Z1123 u94 94)⟩⟩,⟨⟨(R Z410 u137 137),(R u30 Z1449 30),(R (R Z2484 u111 111) u128 128),Z3984⟩,⟨Z705,(R u37 (R u1 Z1666 1) 37),Z2758,Z4054⟩,⟨(R u66 Z909 66),(R u37 (R u7 Z1962 7) 37),(R u57 Z3112 57),Z4138⟩,⟨(R u71 Z1169 71),Z2255,Z3661,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1203,(R u37 Z2278 37),Z3821⟩,⟨Z503,(R u30 Z1515 30),Z2580,Z4007⟩,⟨(R u14 Z773 14),Z1788,Z2810,(R Z4075 u120 120)⟩,⟨Z982,(R Z2060 u120 120),Z3319,Z4160⟩⟩,⟨⟨Z187,(R u57 Z1248 57),Z2343,Z3923⟩,⟨Z551,Z1581,Z2633,Z4024⟩,⟨(R Z810 u78 78),Z1848,(R u57 Z2921 57),Z4106⟩,⟨(R Z1047 u5 5),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3386,(R Z1047 u5 5)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1362 u28 28) u155 155),Z2389,Z3952⟩,⟨(R Z598 u92 92),Z1606,Z2693,Z4041⟩,⟨Z882,Z1905,(R u57 Z3013 57),Z4126⟩,⟨(R u7 Z1135 7),Z2200,Z3603,(R u7 Z1135 7)⟩⟩,⟨⟨Z444,(R (R Z1497 u94 94) u125 125),(R u57 Z2490 57),Z3989⟩,⟨(R u7 Z722 7),Z1712,Z2766,Z4058⟩,⟨Z921,(R u101 (R u71 Z1988 71) 101),Z3166,Z4142⟩,⟨(R u71 Z1175 71),Z2259,Z3668,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1189,Z2264,Z3696⟩,⟨Z456,(R u30 Z1504 30),(R u121 Z2516 121),(R Z3995 u120 120)⟩,⟨(R u71 Z739 71),(R Z1734 u2 2),Z2771,Z4063⟩,⟨Z935,Z2023,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4147⟩⟩,⟨⟨Z161,Z1219,(R u101 Z2320 101),Z3866⟩,⟨Z519,(R u30 (R u14 Z1520 14) 30),(R Z2592 u122 122),Z4012⟩,⟨Z778,(R (R Z1817 u67 67) u97 97),(R (R Z2856 u117 117) u120 120),Z4081⟩,⟨Z999,(R u57 Z2074 57),Z3324,Z4165⟩⟩,⟨⟨(R u7 Z316 7),(R u121 Z1274 121),(R u14 Z2348 14),(R Z3937 u63 63)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1586,(R Z2645 u123 123),Z4029⟩,⟨(R u1 Z828 1),Z1868,(R u57 Z2926 57),Z4111⟩,⟨(R u30 Z1087 30),(R Z2164 u122 122),Z3427,(R u30 Z1087 30)⟩⟩,⟨⟨(R u71 Z364 71),Z1384,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3957⟩,⟨(R (R (R Z646 u69 69) u73 73) u78 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2714 37),(R Z4046 u120 120)⟩,⟨(R u66 Z902 66),(R u37 Z1911 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4131 u63 63)⟩,⟨(R u7 Z1148 7),(R (R Z2221 u111 111) u123 123),Z3633,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z1195,Z2268,Z3754⟩,⟨Z482,(R u30 (R u14 Z1508 14) 30),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3999⟩,⟨(R u14 Z759 14),Z1752,Z2798,Z4068⟩,⟨Z952,Z2030,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z4151⟩⟩,⟨⟨(R u66 Z178 66),(R Z1231 u120 120),Z2332,Z3901⟩,⟨(R (R Z541 u67 67) u73 73),Z1558,(R (R Z2616 u52 52) u179 179),(R Z4016 u63 63)⟩,⟨Z801,Z1825,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4091⟩,⟨(R Z1018 u92 92),(R u121 Z2096 121),Z3351,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2366,Z3943⟩,⟨Z581,Z1591,Z2677,(R Z4033 u63 63)⟩,⟨Z866,(R u37 Z1876 37),(R u121 Z2942 121),Z4115⟩,⟨Z1106,(R Z2169 u122 122),Z3495,Z1106⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z1392 u92 92) u123 123),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3981⟩,⟨(R u30 (R u14 Z668 14) 30),(R (R Z1656 u94 94) u128 128),Z2754,Z4050⟩,⟨(R u66 Z906 66),(R u101 Z1937 101),(R (R (R Z3104 u92 92) u122 122) u128 128),Z4135⟩,⟨(R u71 Z1163 71),Z2252,Z3645,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1200,Z2272,Z3817⟩,⟨Z497,(R u30 (R u14 Z1512 14) 30),Z2568,Z4003⟩,⟨(R u14 Z769 14),Z1765,(R (R Z2803 u117 117) u120 120),Z4072⟩,⟨(R (R Z969 u67 67) u81 81),Z2052,(R (R (R Z3263 u111 111) u123 123) u125 125),Z4156⟩⟩,⟨⟨Z184,(R u57 Z1242 57),Z2340,Z3909⟩,⟨Z546,(R Z1577 u63 63),Z2624,Z4020⟩,⟨(R Z806 u78 78),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4101 u63 63)⟩,⟨(R Z1022 u92 92),Z2126,Z3382,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z2377 u78 78),Z3948⟩,⟨(R Z595 u92 92),Z1597,Z2687,Z4038⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),(R u57 Z3001 57),Z4122⟩,⟨(R Z1124 u94 94),(R (R Z2193 u44 44) u171 171),Z3524,(R Z1124 u94 94)⟩⟩,⟨⟨Z440,Z1484,(R (R Z2485 u111 111) u128 128),Z3985⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1672 1) 37),Z2760,Z4055⟩,⟨(R u66 Z910 66),(R u37 (R u7 Z1971 7) 37),(R u57 Z3123 57),(R Z4139 u63 63)⟩,⟨(R u71 Z1171 71),Z2256,Z3663,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z141,Z1206,(R u37 Z2290 37),Z3823⟩,⟨Z505,(R u30 (R u14 Z1516 14) 30),(R Z2588 u122 122),Z4008⟩,⟨(R u14 Z774 14),Z1791,Z2813,Z4076⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R Z2061 u120 120),Z3320,(R Z4161 u63 63)⟩⟩,⟨⟨(R u66 Z285 66),(R u57 Z1250 57),(R u14 Z2344 14),Z3925⟩,⟨Z557,Z1582,Z2639,Z4025⟩,⟨(R u1 Z814 1),Z1852,(R u57 Z2922 57),Z4107⟩,⟨Z1051,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3388,Z1051⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z1363 u28 28) u155 155),(R Z2406 u63 63),Z3953⟩,⟨(R u14 Z605 14),(R u30 Z1608 30),(R Z2694 u120 120),Z4042⟩,⟨(R Z885 u2 2),(R u37 Z1906 37),(R u57 Z3014 57),Z4127⟩,⟨(R u7 Z1137 7),Z2205,Z3608,(R u7 Z1137 7)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z1498 u94 94) u125 125),(R u57 Z2493 57),Z3990⟩,⟨(R u7 Z723 7),Z1723,Z2767,Z4059⟩,⟨Z922,(R u101 (R u71 Z1997 71) 101),(R u30 Z3178 30),(R Z4143 u120 120)⟩,⟨Z1177,Z2260,Z3670,Z1177⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
