import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2294276 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277149) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 123159530176596) (lf 22542605918217) (lf 22542605918217)) (lf 630851) (lf 1957999)) (node (node (lf 1140957193) (lf 3441023) (lf 1140957193) (lf 1140957193)) (lf 35737416605713) (lf 696403) (lf 3080313)) (node (node (lf 88520954929289) (lf 105563585773596) (lf 88520954929289) (lf 88520954929289)) (lf 136902151184567) (lf 68725987057693) (lf 3326211)) (node (node (lf 53330676293663) (lf 13893025846) (lf 53330676293663) (lf 53330676293663)) (lf 140200551866543) (lf 811043) (lf 3457325))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (lf 7315529805) (lf 140203907735727)) (node (node (lf 7674638256168252833928) (lf 12482723847) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 119311307530389) (lf 17114833147)) (node (node (lf 32437539397651) (lf 105564391079976) (lf 32437539397651) (lf 32437539397651)) (lf 9150418326558640242840) (lf 123709890928797) (lf 3326221)) (node (node (lf 123705863954585) (lf 131953878499386) (lf 123705863954585) (lf 123705863954585)) (lf 106115691389089) (lf 1612349146650951718) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 3375473) (lf 92919001391241) (lf 92919001391241)) (lf 90673421184014633310388236) (lf 1695823) (lf 132507191877809)) (node (node (lf 10182981046450943836164) (lf 15435874311) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12550840499) (lf 119311307448473) (lf 139105067180253)) (node (node (lf 10478164982626875768844) (lf 105564659515436) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557187741) (lf 6510338079) (lf 3473689)) (node (node (lf 8265006124671490523280) (lf 13423370312) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 46734412161093) (lf 109412288176133265261609002) (lf 3424585))) (node (node (node (lf 139271) (lf 3449251) (lf 139271) (lf 139271)) (lf 12819226795) (lf 53331750363153) (lf 2023603)) (node (node (lf 3691175955) (lf 10201096216) (lf 3691175955) (lf 3691175955)) (lf 1396146124410372118) (lf 16846135515) (lf 140204310388959)) (node (node (lf 10551960966121102983190) (lf 1597620) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 139100905971869) (lf 1585320401457250336) (lf 3457315)) (node (node (lf 30239724216359) (lf 13422420040) (lf 30239724216359) (lf 30239724216359)) (lf 1646665) (lf 68727060930605) (lf 3342673)))) (node (node (node (node (lf 1409359877) (lf 3342687) (lf 1409359877) (lf 1409359877)) (node (lf 10920688686960707141640) (lf 138552693194836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 876611) (lf 69826572574823)) (node (node (lf 5435957257) (lf 10200743943) (lf 5435957257) (lf 5435957257)) (lf 62126769446953) (lf 679955) (lf 136905708208312)) (node (node (lf 119309428007061) (lf 10469629980) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703145) (lf 68725718491165) (lf 3449251)) (node (node (lf 35736342732817) (lf 131953610063926) (lf 35736342732817) (lf 35736342732817)) (lf 7084410014100092207262) (lf 6644342821) (lf 3309873))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 10994736874783114616866) (lf 139654889193596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167947789) (lf 9372026984762365821102)) (node (node (lf 1812127763) (lf 548871) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 972894631594852500) (lf 17114816747)) (node (node (lf 10404369013426501148690) (lf 11274936360) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1414197357163462698) (lf 139103053717709) (lf 3260687)) (node (node (lf 123705863938201) (lf 12885450816) (lf 123705863938201) (lf 123705863938201)) (lf 869299194305052832) (lf 130857387475110) (lf 3473729))) (node (node (node (lf 756688309946753158) (lf 3482023) (lf 756688309946753158) (lf 756688309946753158)) (lf 1062952877965025450) (lf 909391) (lf 1085498367919390896)) (node (node (lf 117110136348821) (lf 16643981319) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995733) (lf 136904298930329) (lf 139104999932092)) (node (node (lf 121508719763613) (lf 11543371820) (lf 121508719763613) (lf 121508719763613)) (lf 139100906021045) (lf 8523603999) (lf 3244315)) (node (node (lf 87650737709102135901454371) (lf 14228676692) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4899512325) (lf 1126030764565946538) (lf 3162443))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 16040583343) (lf 101553901283135817486237712) (lf 137455463973042)) (node (node (lf 86871620378758) (lf 116558433779736) (lf 86871620378758) (lf 86871620378758)) (lf 7010591510958326464662) (lf 1810525) (lf 1148555360443678910)) (node (node (lf 14966595743) (lf 15033860192) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 123710025212065) (lf 3227943)) (node (node (lf 88858040197222780681601030) (lf 131954818023496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1477220814650114056) (lf 68726792233005) (lf 3473749)))) (node (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824393) (lf 136354475212896) (lf 97318121824393) (lf 97318121824393)) (lf 1794253) (lf 69826438324271)) (node (node (lf 10805715085) (lf 11274616839) (lf 10805715085) (lf 10805715085)) (lf 91882494582086001678942224) (lf 51132995625029) (lf 8389615723)) (node (node (lf 6789122479188201341064) (lf 131951865233436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 123709890978005) (lf 3383707)) (node (node (lf 53328528744465) (lf 105565599039546) (lf 53328528744465) (lf 53328528744465)) (lf 175926222913568) (lf 195719646969892) (lf 3424567))) (node (node (node (lf 40134925950981) (lf 3457387) (lf 40134925950981) (lf 40134925950981)) (lf 128654538801323) (lf 14832771277) (lf 62129856946225)) (node (node (lf 15944596496403) (lf 13422362631) (lf 15944596496403) (lf 15944596496403)) (lf 8855234388183685070992) (lf 188022797254726) (lf 16846119099)) (node (node (lf 119859250970779) (lf 126455112319016) (lf 119859250970779) (lf 119859250970779)) (lf 11585104749883086422042) (lf 9298167940976811344076) (lf 3391763)) (node (node (lf 106113677861009) (lf 13893107776) (lf 106113677861009) (lf 106113677861009)) (lf 565315) (lf 1925227) (lf 3178821))) (node (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 1958095) (lf 1007699)) (node (node (lf 116560313417877) (lf 17046757502) (lf 116560313417877) (lf 116560313417877)) (lf 103366241173652) (lf 1117015867454554264) (lf 1720444884832075870)) (node (node (lf 8117414157133615890572) (lf 131952938975276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115557138605) (lf 1008928926708908190) (lf 3522845)) (node (node (lf 24741763391493) (lf 15436636262) (lf 24741763391493) (lf 24741763391493)) (lf 117111747322053) (lf 62129722712109) (lf 3293515))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 35737416622125) (lf 132506252353737) (lf 17114783975)) (node (node (lf 13745439023113) (lf 136349643374616) (lf 13745439023113) (lf 13745439023113)) (lf 9076653869361651826838) (lf 68725718605909) (lf 3162371)) (node (node (lf 12819095703) (lf 16912908412) (lf 12819095703) (lf 12819095703)) (lf 140200686117051) (lf 1013431976714764496) (lf 3408169)) (node (node (lf 127005338443943) (lf 14227767375) (lf 127005338443943) (lf 127005338443943)) (lf 114912455614601) (lf 139104396091597) (lf 3408215)))) (node (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 96768366002312) (lf 136354877866086) (lf 96768366002312) (lf 96768366002312)) (lf 1925339) (lf 110621361574202983892762670)) (node (node (lf 14026940553) (lf 1474567) (lf 14026940553) (lf 14026940553)) (lf 106114751783081) (lf 1531274456545771540) (lf 8523833435)) (node (node (lf 7969822190145161576584) (lf 94569274638376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 121510733455517) (lf 3293449)) (node (node (lf 87046201075363972919820304) (lf 12482895930) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 175926222913568) (lf 61029808136231) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 40134926082057) (lf 40134926082057)) (lf 59926672416811) (lf 13758931085) (lf 13577312605488510795824)) (node (node (lf 46731190542357) (lf 14227767303) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 123709622493385) (lf 208915598884972)) (node (node (lf 51129505521685) (lf 139649252048936) (lf 51129505521685) (lf 51129505521685)) (lf 9224218816401005428890) (lf 6510338139) (lf 3277079)) (node (node (lf 7084274890716363292816) (lf 136352327729216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1614019) (lf 7449960547) (lf 3211591))) (node (node (node (lf 9887797121270329483268) (lf 3252619) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702695) (lf 62128917192781) (lf 679987)) (node (node (lf 1677910035) (lf 12080840728) (lf 1677910035) (lf 1677910035)) (lf 170427993702438) (lf 6241869851) (lf 1720444884832075870)) (node (node (lf 6375612447) (lf 12215287862) (lf 6375612447) (lf 6375612447)) (lf 139101174472877) (lf 53332690051105) (lf 3277089)) (node (node (lf 10773096719422698307588) (lf 16644595832) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 6912811079) (lf 8389533805) (lf 3178833))) (node (node (node (lf 1433759) (lf 3539325) (lf 1433759) (lf 1433759)) (lf 62126769446959) (lf 8265082710607389065360) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 94568469331996) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107974297) (lf 68725987057749) (lf 3252619)) (node (node (lf 35736342749213) (lf 12214362166) (lf 35736342749213) (lf 35736342749213)) (lf 140200686117039) (lf 1013431976446263456) (lf 3195179)) (node (node (lf 1035923583082487942) (lf 16107044943) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 936859236700815496) (lf 1135039063399415980) (lf 3539287))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211615) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663433) (lf 126458065109076) (lf 26940786663433) (lf 26940786663433)) (lf 745549) (lf 62129856929895)) (node (node (lf 5435957261) (lf 3473791) (lf 5435957261) (lf 5435957261)) (lf 62126769446957) (lf 6107603027) (lf 16712122584)) (node (node (lf 88520954912905) (lf 10469531676) (lf 88520954912905) (lf 88520954912905)) (lf 101717107875993) (lf 68725718556749) (lf 3350935)) (node (node (lf 18143888220177) (lf 116560447045686) (lf 18143888220177) (lf 18143888220177)) (lf 140200551866527) (lf 7181492323) (lf 3522861))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 139654083887216) (lf 32438747504683) (lf 32438747504683)) (lf 5436448781) (lf 140203773485287)) (node (node (lf 1543675923) (lf 12483354682) (lf 1543675923) (lf 1543675923)) (lf 106114751766673) (lf 121510599237781) (lf 16980599019)) (node (node (lf 50031738724379) (lf 11274838056) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433495704) (lf 139103322218701) (lf 3162383)) (node (node (lf 123708011454623) (lf 136351925076026) (lf 123708011454623) (lf 123708011454623)) (lf 7121298999747529801888) (lf 13208364209366475784230) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 3408241) (lf 110511187435657) (lf 110511187435657)) (lf 11068532859376786292748) (lf 663631) (lf 132507124990160)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (lf 12550856883) (lf 136903762026649) (lf 139104127525053)) (node (node (lf 121506840682651) (lf 11543273516) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472891) (lf 69825498701855) (lf 3490073)) (node (node (lf 2617548835) (lf 1597519) (lf 2617548835) (lf 2617548835)) (lf 5167980613) (lf 16040960235) (lf 3457353))) (node (node (node (lf 385041) (lf 3473785) (lf 385041) (lf 385041)) (lf 16040452267) (lf 62127843385361) (lf 2056403)) (node (node (lf 3691241495) (lf 13087473688) (lf 3691241495) (lf 3691241495)) (lf 105015777091735) (lf 14832853147) (lf 140204310257855)) (node (node (lf 10805829787) (lf 13423247432) (lf 10805829787) (lf 10805829787)) (lf 139100905906333) (lf 1585320401323032608) (lf 3522851)) (node (node (lf 56628540153895) (lf 116561655005256) (lf 56628540153895) (lf 56628540153895)) (lf 44535120453701) (lf 8389501005) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3375457) (lf 2483101701) (lf 2483101701)) (node (lf 1333088032240467976) (lf 139652204838996) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 876635) (lf 62129856897071)) (node (node (lf 3288604689) (lf 10201653272) (lf 3288604689) (lf 3288604689)) (lf 62125695639569) (lf 14698586323) (lf 16711876792)) (node (node (lf 101715631349897) (lf 116558702215196) (lf 101715631349897) (lf 101715631349897)) (lf 106115288703129) (lf 105180088500219139439820828) (lf 3482023)) (node (node (lf 53328528777233) (lf 136351656640566) (lf 53328528777233) (lf 53328528777233)) (lf 9371810785588751483038) (lf 7315431461) (lf 3326257))) (node (node (node (lf 1122313) (lf 3506535) (lf 1122313) (lf 1122313)) (lf 10994736881380318601250) (lf 7315628109) (lf 9372022478413690945710)) (node (node (lf 3422740499) (lf 1597447) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 102815008792731) (lf 13892911144) (lf 102815008792731) (lf 102815008792731)) (lf 1414197357163462682) (lf 121510330736797) (lf 3293455)) (node (node (lf 106113677893777) (lf 13087801408) (lf 106113677893777) (lf 106113677893777)) (lf 869299194036617376) (lf 135255433986214) (lf 3506497))) (node (node (node (lf 900803498022609030) (lf 3506545) (lf 900803498022609030) (lf 900803498022609030)) (lf 1062952877965025420) (lf 1712335) (lf 132507124760752)) (node (node (lf 98966516727957) (lf 16644104312) (lf 98966516727957) (lf 98966516727957)) (lf 103366442524850) (lf 136903761928345) (lf 1139548160517701820)) (node (node (lf 6936696433977169445004) (lf 116559775957036) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 105785658228184424664121374) (lf 3277083)) (node (node (lf 24741763391523) (lf 15033172035) (lf 24741763391523) (lf 24741763391523)) (lf 5704884293) (lf 1941613) (lf 3195211))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (lf 8781505959783715651750) (lf 101553901350691461298487312) (lf 17114800375)) (node (node (lf 100066162565254) (lf 123155503644696) (lf 100066162565254) (lf 100066162565254)) (lf 9076653869361651925158) (lf 53332555817045) (lf 1148555360443547838)) (node (node (lf 10671579287) (lf 15436513382) (lf 10671579287) (lf 10671579287)) (lf 106115691405495) (lf 123710025179297) (lf 3309863)) (node (node (lf 88859811084653856798556166) (lf 136352864600136) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1477224663142154248) (lf 110016824881924623630434348) (lf 3490133)))) (node (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222793) (lf 138553498501216) (lf 101716705222793) (lf 101716705222793)) (lf 1925325) (lf 69826438291503)) (node (node (lf 11879456909) (lf 11275395112) (lf 11879456909) (lf 11879456909)) (lf 91882494649641645491191824) (lf 46734814781461) (lf 8389615707)) (node (node (lf 7969714099905612644488) (lf 136349911810076) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 139103322218715) (lf 3178761)) (node (node (lf 53330676293657) (lf 12482797626) (lf 53330676293657) (lf 53330676293657)) (lf 21475369008) (lf 1603340847549022244) (lf 3473719))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 22541666230281) (lf 22541666230281)) (lf 128655344124075) (lf 15906513101) (lf 62129856716849)) (node (node (lf 46730922074131) (lf 13422878792) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 188022797254678) (lf 2072701)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 8265136760400524181660) (lf 3227925)) (node (node (lf 123705863905425) (lf 116561118134336) (lf 123705863905425) (lf 123705863905425)) (lf 581699) (lf 7449976939) (lf 3195205))) (node (node (node (lf 24740957888517) (lf 3424627) (lf 24740957888517) (lf 24740957888517)) (lf 7449485359) (lf 1712209) (lf 1007667)) (node (node (lf 1237015) (lf 85772107743256) (lf 1237015) (lf 1237015)) (lf 103366442524820) (lf 1117012018828214424) (lf 210015244730478)) (node (node (lf 1302559) (lf 136350985551916) (lf 1302559) (lf 1302559)) (lf 106115557138589) (lf 1144036915530023070) (lf 3522847)) (node (node (lf 3020234789) (lf 16107044931) (lf 3020234789) (lf 3020234789)) (lf 112163609419970) (lf 8389501035) (lf 3342667))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 62125695688749) (lf 123709085524113) (lf 17114783927)) (node (node (lf 18143619751945) (lf 138548666662936) (lf 18143619751945) (lf 18143619751945)) (lf 9076653868811560468630) (lf 51133398294557) (lf 3187075)) (node (node (lf 14966841503) (lf 17047126142) (lf 14966841503) (lf 14966841503)) (lf 106115691372719) (lf 8302034753247350751392) (lf 3424553)) (node (node (lf 127005875314855) (lf 14228774996) (lf 127005875314855) (lf 127005875314855)) (lf 119311039013001) (lf 139104396091565) (lf 3424599)))) (node (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 101166412513416) (lf 138553901154406) (lf 101166412513416) (lf 101166412513416)) (lf 1053962173398220994) (lf 140203907735787)) (node (node (lf 11879587985) (lf 1474695) (lf 11879587985) (lf 11879587985)) (lf 132503030849705) (lf 1531270608053633044) (lf 8523833403)) (node (node (lf 7969822190145161560200) (lf 12080971816) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 139103053766813) (lf 3326217)) (node (node (lf 106113677910173) (lf 13893058618) (lf 106113677910173) (lf 106113677910173)) (lf 175926222913568) (lf 1612349146651181126) (lf 3391803))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 59926672416805) (lf 15906611405) (lf 1657386792661942320)) (node (node (lf 46730922074117) (lf 14228185172) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 136904298930389) (lf 208915598884956)) (node (node (lf 85837127537679366701088780) (lf 12081004588) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 9224227823600260169882) (lf 69825498701915) (lf 3375385)) (node (node (lf 8264866511433774596240) (lf 138551351017536) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630403) (lf 8255299691) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 95118293082253) (lf 95118293082253)) (lf 12819243183) (lf 53331750395921) (lf 1666398938913718322)) (node (node (lf 30238650343447) (lf 100065759117336) (lf 30238650343447) (lf 30238650343447)) (lf 170427993702422) (lf 6376087579) (lf 140204578824415)) (node (node (lf 2080595991) (lf 12483723322) (lf 2080595991) (lf 2080595991)) (lf 139101174472861) (lf 53332555735073) (lf 3326241)) (node (node (lf 1368103) (lf 16912449603) (lf 1368103) (lf 1368103)) (lf 98531217785703672605851654) (lf 7584194637) (lf 3211601))) (node (node (node (lf 1695903) (lf 3359103) (lf 1695903) (lf 1695903)) (lf 35737416605737) (lf 8855378520966094717072) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 12080873500) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297269) (lf 53332555767837) (lf 3260675)) (node (node (lf 53328528793629) (lf 13087719478) (lf 53328528793629) (lf 53328528793629)) (lf 140200686117023) (lf 1013430876934635680) (lf 3309867)) (node (node (lf 1035927981531652230) (lf 16643981391) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 972888033719779464) (lf 1080994218401956012) (lf 3359067))))) (node (node (node (node (node (lf 1589382) (lf 3277151) (lf 1589382) (lf 1589382)) (node (lf 26940786647049) (lf 131955623329876) (lf 26940786647049) (lf 26940786647049)) (lf 876623) (lf 69826572574827)) (node (node (lf 2214731785) (lf 3506559) (lf 2214731785) (lf 2214731785)) (lf 62125695672337) (lf 5704933395) (lf 16712122552)) (node (node (lf 101715631349909) (lf 13087506460) (lf 101715631349909) (lf 101715631349909)) (lf 136901614297257) (lf 51132995575837) (lf 3391749)) (node (node (lf 35736342732825) (lf 123157516910646) (lf 35736342732825) (lf 35736342732825)) (lf 140200551833775) (lf 6913024035) (lf 3178801))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 138555109113976) (lf 32438613270563) (lf 32438613270563)) (lf 6241755205) (lf 140203773452463)) (node (node (lf 3422724115) (lf 12885426183) (lf 3422724115) (lf 3422724115)) (lf 132504104607917) (lf 990910679573217476) (lf 16980599003)) (node (node (lf 10404368998033204142098) (lf 13087604776) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9150449853405299277976) (lf 123709890863261) (lf 3211535)) (node (node (lf 88521223381137) (lf 138550948364346) (lf 88521223381137) (lf 88521223381137)) (lf 869299194305118384) (lf 135255904018630) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 3441009) (lf 110512261177481) (lf 110512261177481)) (lf 11068532859376786243596) (lf 647239) (lf 132507124990128)) (node (node (lf 117108525703317) (lf 16107044871) (lf 117108525703317) (lf 117108525703317)) (lf 102266796671155) (lf 136904298930377) (lf 139105000063196)) (node (node (lf 103914654638229) (lf 13087637548) (lf 103914654638229) (lf 103914654638229)) (lf 103916399665325) (lf 8523604059) (lf 3522841)) (node (node (lf 2886000675) (lf 1695939) (lf 2886000675) (lf 2886000675)) (lf 5704851525) (lf 15906726059) (lf 3490121))) (node (node (node (lf 647185) (lf 3506553) (lf 647185) (lf 647185)) (lf 12819226791) (lf 62128917192721) (lf 2056371)) (node (node (lf 84022336846697872777953286) (lf 109961363914776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 135802505339063) (lf 16846151899) (lf 140203773386943)) (node (node (lf 10805829783) (lf 1474639) (lf 10805829783) (lf 10805829783)) (lf 7084401006900703232156) (lf 123710025212121) (lf 3309861)) (node (node (lf 56628540137507) (lf 123158724870216) (lf 56628540137507) (lf 56628540137507)) (lf 44535120437257) (lf 8389500973) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (node (lf 1333091880732508168) (lf 126458870415456) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 5436088337) (lf 10469212167) (lf 5436088337) (lf 5436088337)) (lf 62126769446929) (lf 119860996235458) (lf 2056315)) (node (node (lf 119307817394313) (lf 123155772080156) (lf 119307817394313) (lf 119307817394313)) (lf 136902151184565) (lf 105181121531399715726917660) (lf 3514795)) (node (node (lf 53330676293661) (lf 138550679928886) (lf 53330676293661) (lf 53330676293661)) (lf 9371806279240076607646) (lf 195720318304324) (lf 3359031))) (node (node (node (lf 22541666164741) (lf 3539303) (lf 22541666164741) (lf 22541666164741)) (lf 102816082665643) (lf 100344827939109294114897932) (lf 1974385)) (node (node (lf 82814444134824463330082835) (lf 1105987) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 132503030800529) (lf 990910679573102740) (lf 17114816699)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 1414197357163397146) (lf 139103053717661) (lf 3326223)) (node (node (lf 123705863938193) (lf 109964048269376) (lf 123705863938193) (lf 123705863938193)) (lf 869298094524989600) (lf 1108016365720617126) (lf 3522881))) (node (node (node (lf 900812294115631238) (lf 3539313) (lf 900812294115631238) (lf 900812294115631238)) (lf 1433647) (lf 1695943) (lf 132506990543024)) (node (node (lf 116558702772373) (lf 16912449543) (lf 116558702772373) (lf 116558702772373)) (lf 846777897163571348) (lf 1117015867454554312) (lf 139104060407996)) (node (node (lf 8117414157133615939732) (lf 123156845821996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 140202833862875) (lf 3326235)) (node (node (lf 2751766563) (lf 15033983072) (lf 2751766563) (lf 2751766563)) (lf 5704818693) (lf 7584194667) (lf 3244363))) (node (node (node (lf 9961593105864873607174) (lf 3375485) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 132505178579145) (lf 16712130791)) (node (node (lf 1253401) (lf 126454038577176) (lf 1253401) (lf 1253401)) (lf 9076653869361651925142) (lf 68725987057755) (lf 1148555359906676926)) (node (node (lf 12819095707) (lf 16107602032) (lf 12819095707) (lf 12819095707)) (lf 106115691405487) (lf 123710025113761) (lf 3326247)) (node (node (lf 88859811120685952352403462) (lf 138551887888456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1477224663142137864) (lf 139104396091627) (lf 3539285)))) (node (node (node (node (lf 4630814725) (lf 3539297) (lf 4630814725) (lf 4630814725)) (node (lf 828759099802173576) (lf 139653010145376) (lf 828759099802173576) (lf 828759099802173576)) (lf 1794243) (lf 110620845065368920025317422)) (node (node (lf 10805715081) (lf 11543085063) (lf 10805715081) (lf 10805715081)) (lf 106114751783085) (lf 51132995510293) (lf 8389615675)) (node (node (lf 7969822190145161576596) (lf 138548935098396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 123709890977949) (lf 3211529)) (node (node (lf 53330676293649) (lf 13087752250) (lf 53330676293649) (lf 53330676293649)) (lf 21475368992) (lf 195720318058532) (lf 3506487))) (node (node (node (lf 40133852274697) (lf 3162479) (lf 40133852274697) (lf 40133852274697)) (lf 1417261) (lf 14832738501) (lf 1657386792662171728)) (node (node (lf 46731190509587) (lf 1105999) (lf 46731190509587) (lf 46731190509587)) (lf 3959873587) (lf 188021991850006) (lf 68727732019293)) (node (node (lf 18143888236565) (lf 136350717116456) (lf 18143888236565) (lf 18143888236565)) (lf 9224227824150620029098) (lf 9298167940976811278492) (lf 3277077)) (node (node (lf 123708011454617) (lf 123158187999296) (lf 123708011454617) (lf 123708011454617)) (lf 680003) (lf 7315742819) (lf 3227973))) (node (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (lf 7449468971) (lf 53331750395977) (lf 811091)) (node (node (lf 17044108140563) (lf 92369177608216) (lf 17044108140563) (lf 17044108140563)) (lf 1499191) (lf 1117015867454455960) (lf 210015244730462)) (node (node (lf 2214846491) (lf 138550008840236) (lf 2214846491) (lf 2214846491)) (lf 139101174472885) (lf 1843297) (lf 3178785)) (node (node (lf 2751766533) (lf 16107724912) (lf 2751766533) (lf 2751766533)) (lf 116561924366530) (lf 7315742765) (lf 3440973))) (node (node (node (lf 1302663) (lf 3473789) (lf 1302663) (lf 1302663)) (lf 35737416622121) (lf 132505178546321) (lf 16577781943)) (node (node (lf 1261025489527685140) (lf 139648178307096) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288719541) (lf 68725718605853) (lf 3195139)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 1013431976714764448) (lf 3457321)) (node (node (lf 127005875364007) (lf 15033172047) (lf 127005875364007) (lf 127005875364007)) (lf 972891882211819716) (lf 132507057627309) (lf 3473751)))) (node (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 828759099802173576) (lf 139653412798566) (lf 828759099802173576) (lf 828759099802173576)) (lf 5436448837) (lf 140203907735783)) (node (node (lf 14027071633) (lf 12214255623) (lf 14027071633) (lf 14027071633)) (lf 132504104607919) (lf 12544200348022960848916) (lf 8255266875)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 7084382990303170461848) (lf 123709890928845) (lf 3178765)) (node (node (lf 123705863954589) (lf 116560715481146) (lf 123705863954589) (lf 123705863954589)) (lf 106115691421881) (lf 1612349146651181094) (lf 3440955))) (node (node (node (lf 79791760533807327459983364) (lf 3309935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 59926403915789) (lf 14832738445) (lf 1657386792527724592)) (node (node (lf 46731190509573) (lf 15033171975) (lf 46731190509573) (lf 46731190509573)) (lf 3959840787) (lf 123709622493337) (lf 1711436586065690716)) (node (node (lf 10478164982626875818004) (lf 100067101294636) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557187765) (lf 53332690034719) (lf 3408153)) (node (node (lf 8265006124671624773784) (lf 139650862661696) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 1728707) (lf 7449960491) (lf 3375433))) (node (node (node (lf 112160656195725) (lf 3408249) (lf 112160656195725) (lf 112160656195725)) (lf 16040468655) (lf 62127843418129) (lf 2056439)) (node (node (lf 2080579607) (lf 102264782405656) (lf 2080579607) (lf 2080579607)) (lf 1396146124410372118) (lf 104576584825608357357961242) (lf 140204578824383)) (node (node (lf 6375596059) (lf 12886376512) (lf 6375596059) (lf 6375596059)) (lf 103915996946589) (lf 1585320401457348688) (lf 3359011)) (node (node (lf 30239321546787) (lf 16913031292) (lf 30239321546787) (lf 30239321546787)) (lf 927851487757353094) (lf 7584194605) (lf 3244369))) (node (node (node (lf 927837191354318982) (lf 3383707) (lf 927837191354318982) (lf 927837191354318982)) (lf 26941055115281) (lf 8855446076609906966672) (lf 3080313)) (node (node (lf 88520954929301) (lf 100066027552796) (lf 88520954929301) (lf 88520954929301)) (lf 106115288719529) (lf 68725987057741) (lf 3285391)) (node (node (lf 35736342749209) (lf 109963377180726) (lf 35736342749209) (lf 35736342749209)) (lf 105015911309487) (lf 843875) (lf 3326251)) (node (node (lf 1384489) (lf 16912449615) (lf 1384489) (lf 1384489)) (lf 972891882211819656) (lf 1135037413930401964) (lf 3178845))))) (node (node (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 1333091880732508196) (lf 136353669906516) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 745539) (lf 62129856929839)) (node (node (lf 3288473609) (lf 3539327) (lf 3288473609) (lf 3288473609)) (lf 35737416572945) (lf 745555) (lf 136905708208312)) (node (node (lf 119307817394325) (lf 109961632350236) (lf 119307817394325) (lf 119307817394325)) (lf 136901614297241) (lf 68725718556701) (lf 3416479)) (node (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 140200551833759) (lf 7315677221) (lf 3260721))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 139654620758136) (lf 58827831877675) (lf 58827831877675)) (lf 7315497029) (lf 8855513644349823500462)) (node (node (lf 5570207763) (lf 12886007872) (lf 5570207763) (lf 5570207763)) (lf 132503030833297) (lf 990910679573217428) (lf 16980598971)) (node (node (lf 10404369013426501156891) (lf 109962437656616) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1531963) (lf 139103322218653) (lf 3244303)) (node (node (lf 106113677893785) (lf 139650460008506) (lf 106113677893785) (lf 106113677893785)) (lf 869299194305118368) (lf 135255904018598) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (lf 846773498580123788) (lf 778319) (lf 1085498367919390896)) (node (node (lf 117110136316053) (lf 16107233392) (lf 117110136316053) (lf 117110136316053)) (lf 101716973740181) (lf 123709622395033) (lf 139105000063164)) (node (node (lf 121506840682645) (lf 109962706092076) (lf 121506840682645) (lf 121506840682645)) (lf 103916399665309) (lf 6376087583) (lf 3195163)) (node (node (lf 6644129827) (lf 14227767363) (lf 6644129827) (lf 6644129827)) (lf 46734143692805) (lf 16040943787) (lf 3539273))) (node (node (node (lf 253959) (lf 3539321) (lf 253959) (lf 253959)) (lf 16040452263) (lf 101553310987325458780586000) (lf 1728691)) (node (node (lf 100615985504407) (lf 10201194520) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 14967070875) (lf 1148555360443678942)) (node (node (lf 12819112095) (lf 14228553812) (lf 12819112095) (lf 12819112095)) (lf 9298023808194401632412) (lf 123710025212113) (lf 3211559)) (node (node (lf 56628540203047) (lf 126457259802696) (lf 56628540203047) (lf 56628540203047)) (lf 1477224663142154308) (lf 7315497005) (lf 3424597)))) (node (node (node (node (lf 4630618117) (lf 3440993) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732491784) (lf 131956428636256) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1679555) (lf 69826438324327)) (node (node (lf 5436219409) (lf 10470088732) (lf 5436219409) (lf 5436219409)) (lf 91880723694654925561987088) (lf 1744981) (lf 8523849851)) (node (node (lf 119309428072601) (lf 126454307012636) (lf 119309428072601) (lf 119309428072601)) (lf 101716973658265) (lf 105181121517887267174711324) (lf 3547567)) (node (node (lf 35736342700049) (lf 139650191573046) (lf 35736342700049) (lf 35736342700049)) (lf 1581121) (lf 195720318304292) (lf 3408183))) (node (node (node (lf 40133852209157) (lf 3441003) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 14027432133) (lf 62129856946257)) (node (node (lf 1220629) (lf 1597575) (lf 1220629) (lf 1220629)) (lf 132504104607889) (lf 6375923735) (lf 16846250171)) (node (node (lf 119857371906203) (lf 123156577386536) (lf 119857371906203) (lf 119857371906203)) (lf 11585104749883086422042) (lf 139103053652125) (lf 3358995)) (node (node (lf 123708011454621) (lf 12885549120) (lf 123708011454621) (lf 123708011454621)) (lf 1597507) (lf 1108016365720617126) (lf 3547567))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (lf 3288719403) (lf 1827023) (lf 1007715)) (node (node (lf 116560313385109) (lf 16912539772) (lf 116560313385109) (lf 116560313385109)) (lf 101167217918100) (lf 1008925627771322520) (lf 2089087)) (node (node (lf 8117414157133615939724) (lf 126455380754476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139100906021021) (lf 140202833862815) (lf 3391773)) (node (node (lf 3020202019) (lf 15435874371) (lf 3020202019) (lf 3020202019)) (lf 97926090784102505085681668) (lf 68727060930667) (lf 3260747))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (lf 26941189365801) (lf 132506252353741) (lf 16712130743)) (node (node (lf 18143619768341) (lf 131951596797976) (lf 18143619768341) (lf 18143619768341)) (lf 9076626847213796245654) (lf 53332555816989) (lf 1148553160883421374)) (node (node (lf 14966579355) (lf 16644472952) (lf 14966579355) (lf 14966579355)) (lf 106115691405471) (lf 123709890961617) (lf 3375401)) (node (node (lf 100617059377319) (lf 139651399532616) (lf 100617059377319) (lf 100617059377319)) (lf 119311039013063) (lf 139104127639725) (lf 3359063)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375461) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 101166882300070) (lf 131956831289446) (lf 101166882300070) (lf 101166882300070)) (lf 1925315) (lf 110621361578709332567638062)) (node (node (lf 11879456905) (lf 11543830572) (lf 11879456905) (lf 11879456905)) (lf 132503030849709) (lf 1531274456545771588) (lf 8523833451)) (node (node (lf 7969822186296669536392) (lf 139648446742556) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 139103053766869) (lf 3227913)) (node (node (lf 87046200935750735069642768) (lf 109963645616186) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 175926222913568) (lf 1892455) (lf 3522871))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 40134926016521) (lf 40134926016521)) (lf 26941055131685) (lf 15906480325) (lf 1657386792662171696)) (node (node (lf 15944596496389) (lf 1695879) (lf 15944596496389) (lf 15944596496389)) (lf 3691405347) (lf 188022797156374) (lf 1711436586065690716)) (node (node (lf 51129505521691) (lf 138549740404776) (lf 51129505521691) (lf 51129505521691)) (lf 9224227824150620029082) (lf 1826911) (lf 3211543)) (node (node (lf 123708011454609) (lf 126456722931776) (lf 123708011454609) (lf 123708011454609)) (lf 811075) (lf 7315742763) (lf 3293509))) (node (node (node (lf 9887797112474236461060) (lf 3539315) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 62127843418185) (lf 811059)) (node (node (lf 30238247673875) (lf 94568200896536) (lf 30238247673875) (lf 30238247673875)) (lf 30239992635415) (lf 6376104027) (lf 210015244632158)) (node (node (lf 2214846487) (lf 139649520484396) (lf 2214846487) (lf 2214846487)) (lf 106115557073053) (lf 53332690051153) (lf 3211553)) (node (node (lf 3020201989) (lf 16643981379) (lf 3020201989) (lf 3020201989)) (lf 1630279) (lf 68726792478765) (lf 3457357))) (node (node (node (lf 1433735) (lf 3506557) (lf 1433735) (lf 1433735)) (lf 62125695688745) (lf 132506252353681) (lf 2039929)) (node (node (lf 1261021641035644936) (lf 92369446043676) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974313) (lf 53332555767885) (lf 3227907)) (node (node (lf 18144022470681) (lf 105565330604086) (lf 18144022470681) (lf 18144022470681)) (lf 140200686117047) (lf 1013431976714698912) (lf 3522857)) (node (node (lf 819750800968704134) (lf 15435874383) (lf 819750800968704134) (lf 819750800968704134)) (lf 7969930299079227113608) (lf 139104127393965) (lf 3490135)))) (node (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 101166882300040) (lf 136355548954736) (lf 101166882300040) (lf 101166882300040)) (lf 6241787981) (lf 132507192058031)) (node (node (lf 14027202705) (lf 12214919222) (lf 14027202705) (lf 14027202705)) (lf 106114751766697) (lf 1531274456545656852) (lf 8255135803)) (node (node (lf 32437673631771) (lf 102265856147496) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433594024) (lf 139103322218709) (lf 3195149)) (node (node (lf 106113677910169) (lf 123157785346106) (lf 106113677910169) (lf 106113677910169)) (lf 106115691421873) (lf 1612345298024710182) (lf 3522875))) (node (node (node (lf 79791760605864921497911300) (lf 3342703) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11068532859376786292772) (lf 15906480269) (lf 132507192107185)) (node (node (lf 10182728842672787832836) (lf 15033491552) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282405043) (lf 136903762026697) (lf 208915598770268)) (node (node (lf 10478164980977407000588) (lf 102266124582956) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 106115557187757) (lf 8523620447) (lf 3424537)) (node (node (lf 8265006124671624773776) (lf 13422362691) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1613893) (lf 7181459499) (lf 3408201))) (node (node (node (lf 112161730035853) (lf 3424633) (lf 112161730035853) (lf 112161730035853)) (lf 11745452199) (lf 62128917192777) (lf 2023635)) (node (node (lf 3691192343) (lf 105563317338136) (lf 3691192343) (lf 3691192343)) (lf 170427993604118) (lf 14967087323) (lf 140204578693311)) (node (node (lf 6375596055) (lf 1474627) (lf 6375596055) (lf 6375596055)) (lf 139100905971885) (lf 1585320401457348640) (lf 3391779)) (node (node (lf 56627600613411) (lf 17047249022) (lf 56627600613411) (lf 56627600613411)) (lf 1035941177349128326) (lf 68727060930637) (lf 3293521))) (node (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (lf 62125695672361) (lf 1728595) (lf 3080313)) (node (node (lf 119307280507029) (lf 102265050841116) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719513) (lf 53332555702301) (lf 3293443)) (node (node (lf 53328528793625) (lf 12214460470) (lf 53328528793625) (lf 53328528793625)) (lf 140200551866551) (lf 876643) (lf 3391789)) (node (node (lf 26940786663461) (lf 17046683727) (lf 26940786663461) (lf 26940786663461)) (lf 972891882211803272) (lf 1135039063399170220) (lf 3195229))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe4a515c6610595 0x13fc2b14a2d8506 0x196416d4a2f88b2 0x38c2a08a318966) (w 0x79c305859c9467 0x28de06f84b4946b 0x167451cc65705b1 0xc443444a3b83c6)) (q (w 0x6b40ce807c947b 0x6b61a882ca833b 0x1e1639188690f09 0xb6a51fc06d0522) (w 0x21c442e4a418f1a 0x19ec522c86f1487 0x1c02524c6b9148f 0x192a380c0030e06))) (q (q (w 0x1ae2525c477055a 0xd543634a4d8d2a 0x294628f86c4949f 0x103437b88590f99) (w 0x2bc1684a538006 0x1c4039838894ab 0x296643887e494af 0x207252dc70f0f59)) (q (w 0x1be437b4a5d9092 0x1c9237cc0030def 0xc03686f510d6 0x14c090811f14bf) (w 0x1a1209ec141027a 0x21843d34a6185f6 0xe54532c85f14c7 0xb3a534c67f14cf)))) (q (q (q (w 0x27040024a6b85f2 0x21f43c649c19166 0xb64537c7a314db 0x29c613d81e30722) (w 0x205c411c87d1045 0x29d6188868494e7 0x239453bc041043d 0x29ee18483a494f3)) (q (w 0xb3a53eca6d10b5 0xafc17c8a7f818e 0x2a0e23b85769503 0x1a1a542c0c3059d) (w 0x2a261838a878986 0x1e94545c87110dd 0xe54547c6bb151b 0x2a4e54683949523))) (q (q (w 0x1faa548c1931521 0x120432d47eb8e1a 0x2a5e3358684952b 0x1a1254cc3bf0935) (w 0xc5c3424a9b861a 0xaac53b807c953b 0x8e41c94a9f86f6 0x21bc3d383290d72)) (q (w 0x1c4438387090f32 0x2a7e18a8a9e9543 0x2a8e33f870f10cd 0x2a960d181b700f9) (w 0x1cb2553c5010abd 0xb4a381c06d0e06 0x16c125472d861e 0x2aae06482d09553))))) (q (q (q (q (w 0x1a12556c84f0cb5 0x141c35d4aaf8632 0x2ace43e886c9563 0x2ad632d86bb109e) (w 0x217a55bc8710e79 0x19f442d885d1542 0x149428a841a9543 0x2aee43e87a29573)) (q (w 0x220455ec8610fe5 0x2b060f985aa957f 0x22043c8c8610f21 0x2b160c2839a9587) (w 0x216a563c53f0abd 0x218442f4ac99046 0x2b3615f82ec9597 0x21ea567c2bf0595))) (q (q (w 0x6342af4ad190fa 0x1c3c3cb4ad389f6 0x2b5633382ce8f2f 0x31c56bc35505a5) (w 0x209e430882695b3 0x21ea56dc66f0d11 0x2b761cc8abb9576 0xafc56fc3490595)) (q (w 0x2b8e55d86d295c3 0x210a572cad11081 0x1e941cd4ae79516 0x2bae438880c95d3) (w 0x2a1a437c55f10de 0x204c4084aed8626 0xe6a577c7ab1023 0x19b43424af1951a)))) (q (q (q (w 0x2bd628f84a695e7 0x1b2257bc6a10d8d 0x12ec57a4af98a5a 0x2bee29084a695eb) (w 0x1a0a57ec66d0d05 0x19841674aff8976 0xafc17d82ce9603 0x2c1633086849607)) (q (w 0x1034392886b0f95 0x21f439d4b0780da 0x9ec4a3478d8f1a 0x31c33082cc9613) (w 0x2c36536876e9617 0x1a2a587c3131455 0x2b444054b11861a 0x2c56188868a9627))) (q (q (w 0x2b6a58bc3130d15 0x2b8c1c94b1985f6 0x2c6e155864a95c7 0x2c76189830f1269) (w 0x164a58fc66b14e9 0xc3c4904b218caa 0xaac10e4b238616 0x2c9e06384ac964b)) (q (w 0x12594c0c705a5 0x206a4cac9951146 0x11c42bd481b90c2 0x22ec4f9807c9657) (w 0x132c2608a0693e7 0x2cbe18c868a965b 0x11c41fe4b318986 0x2cd625f868a9667)))))) (q (q (q (q (q (w 0x132c3454b378622 0x2cee16082ca9673 0x2cf649288930009 0x1de259fca5910b9) (w 0x217433f477990d6 0x1c2c40e85909683 0x20643838ae89687 0xa7c184821495d3)) (q (w 0x2bae57587e4968b 0x276646589d90009 0x275646389d50009 0x21c43bf4b478556) (w 0x1d1e43587468eff 0x125a4c4fb093d 0x1eb24d5c8a71356 0x29941cc47ad9546))) (q (q (w 0x10bc23e4aa38cf6 0x126a5a5c3fd07f6 0x1c244074b4d8902 0xf525a7c5630e13) (w 0x2d461fe83fb085e 0x1b1a5a9c48b094d 0xd541654b558be6 0x2d6615a82d896af)) (q (w 0x206438388430c79 0x20625aec59516b7 0x2d864218b5f90e2 0x251644b89450009) (w 0x20625b1c29900f9 0x21243c04a439486 0x1c3c3a8478190ea 0x112c22683fc8ea3)))) (q (q (q (w 0x2d9e013821a96cb 0x169a5b4c37305d1 0x59c03e4b6b8cda 0x21da5b7c25b16db) (w 0x19841784b719026 0x7bc5b4837316e7 0x207442487e896d3 0xdbe1b7807c96eb)) (q (w 0x172386c70d10c9 0x2dde1238249087e 0x2de61dc83bb07f5 0x132408c4b7b800a) (w 0x15f42c84b7d836a 0x222c471800496ff 0x2e06424887491c7 0x1e0612287810d71))) (q (q (w 0xbb45c1c65d066d 0x2e1e33683de970b 0x1aea5c4c6510d75 0x29cc2cf4b8b8d2a) (w 0x1a3c2f286b8971b 0x25864b08004971f 0x218a5c8c30f14fd 0x207433d870b8e16)) (q (w 0x2e5635086c49727 0x1a2a5cbc61d0dd1 0xd7c1654b998992 0x10dc21a86c49737) (w 0x19cc1c382ec973b 0x2e86150821e973f 0x15c42bd81690371 0x191e2e586469747))))) (q (q (q (q (w 0xd7c5d2c5f30d99 0x2ea63358682974f 0x1f23a7c8710e9d 0xa6c10e4bab84c2) (w 0x17cc35386c6975b 0x22ee45d8004975f 0xbb25d8c1ef00f9 0x13e42b14bb386d6)) (q (w 0xde41bd807c976b 0x2ee6568886c976f 0x2dfa5ddc88f0009 0x149c3644bbd9726) (w 0x11c4263857a977f 0x258644d89609783 0x2d02482c9051775 0x272445d47078e0e))) (q (q (w 0x14b41ad86c89177 0x22fc4e680049393 0x44a5ddc1a9139b 0xc6c59c4bc3818a) (w 0x1b225e3c9d9178b 0xc6c3454bc9869e 0xce40b38baa9797 0x1b525d5c163066e)) (q (w 0xdb41b74bcd8a7e 0xdbe0d4811286db 0x124bdc97b0009 0xe0c03e49c5938a) (w 0xdf419a4bcf8702 0x2f461a2833686fb 0x10325e9c2b50655 0x3341684bd58f96)))) (q (q (q (w 0x2f66132821c97af 0x1aea1bec22d06f9 0x131c1b74bdb8ca6 0x1f9e43087e686df) (w 0x2bc435d4bdd90e6 0x8725f0c69517bf 0x192a5f1c26704ba 0x1b525f2c6210536)) (q (w 0x1a6c1944be78ca6 0xfa404483e697d3 0x2fb624084b297d7 0x2fbe2d985b90b19) (w 0x21604380850731 0x6f60de80710381 0x18f20e0c68f0d71 0x2fce1468bf188ca))) (q (q (w 0x1b5a5fac57d0b1d 0x10325fbc6090a7e 0x1f2379c6f30f92 0x1f23e4c09b04ba) (w 0x2e5a5fcc2af053a 0x11c10f4b978d42 0x2ff6155831517f7 0x1f25ffc1f30b4d)) (q (w 0x29b4436429b8536 0x2ace55987989803 0x1f2601c1750729 0x17b43214c0581ce) (w 0xd543644c078c36 0x302e1aa8af69813 0x2922606c48b0955 0xcf459d4c0f8bb2))))))) (q (q (q (q (q (q (w 0xaa418a83aa9677 0x21f43f74c118362 0x147c25d84ac8fdf 0x303628b8c0c9827) (w 0x64c60acaf10d71 0x30660f1820a982f 0x81a571c65315c5 0x193c35c4c1b83c6)) (q (w 0x7c16e4c1d8b1e 0x2a341c94c1f803a 0x308e34a86b91843 0xb62612c2830bc2) (w 0x193c2c74c2783c6 0x298c39f4c298d7a 0x30b640987429857 0x1a0407a8c2f90ca))) (q (q (w 0x1a0461780f69863 0x5ac0984c2f8072 0x277c468800482d7 0x30ce12f823293bf) (w 0x1f3a61ac1e105b1 0x200437ec40d0dfa 0x30de0e8820e8f9f 0x277a080c1010429)) (q (w 0x13243434c398d42 0x3ea61ec3071877 0x13143414c3f8072 0x310e0c38c3e9883) (w 0x2d32622c3c5093d 0x195424d4c47878a 0x17742c74c498b22 0x13ec6224c4b8afa)))) (q (q (q (w 0x313e0c980f4989b 0x1a22628c3c50b29 0x21f44274c538996 0x120424d8a950fc6) (w 0x10f4125484f8afa 0x2a562be858c887b 0x165462acb5f0ee1 0x2ade55b87e498af)) (q (w 0x20663f288191891 0x103262cc1850729 0x1c1c40c47cd8f9a 0x206622f85628e0f) (w 0xe64531ca630ee5 0x2e46214c5b841e 0x317e06182d098bb 0x12623b9c8610ee5))) (q (q (w 0x2cfc24c4c61815e 0x1b32631c4810cfe 0x1a12632c4330862 0x290c5fa4c678cba) (w 0x6345514c698cf2 0x31b60f982ea98d7 0x1c8a637ca7d0cfd 0x31c603687d910d2)) (q (w 0x2874639c2b514e1 0x1c2e385877498eb 0x309a3bacc75131d 0x290263ac7a70f22) (w 0x4c2388c71101be 0x4242554a4182de 0xb3263bc663094a 0x31ee1b08c798192))))) (q (q (q (q (w 0xd5463ec0c70599 0x320618d8a8698ff 0x166a641c319150d 0x321e1ec8c858afa) (w 0x1d12392c72500d9 0x218439f470f8e1e 0x1d162ec86b88e7f 0x20725b8cb710e85)) (q (w 0x2e0635b881d9702 0x1632644c1870ac5 0x1e140364c8b903a 0xa5403e428f851e) (w 0xf642cf47858546 0x323e06f82da991b 0x1ae4648cae70c79 0x32565ee84989927))) (q (q (w 0x117c1f64c978d7a 0x326e1ae82ca9933 0xbba54ac3c51529 0x35c52f4c9d83b6) (w 0x194424c4c9f81b6 0x328e262868a9943 0xe44652ca6f191d 0x13e424c4ca7856a)) (q (w 0x160c2c28a529953 0x126c5ba858c9957 0x163a656c481078a 0x195c35e8caf903a) (w 0xd4c1694cb18ca6 0x1a045a7885e9967 0x12a265ac45f169f 0xb4265bc2cf0cce)))) (q (q (q (w 0x9945b64cb98cce 0xfaa5b6c2ef05da 0x12e42564cbb88c2 0x14b42534cbd8a42) (w 0x330632f84a4997f 0x1dd2661c3170d15 0x163a3bac66d0cde 0x33162be8c1b18aa)) (q (w 0x3e4663cc2b0735 0x2b3617d8acc9993 0x332e160834505a1 0x33366478a6f0729) (w 0x333e0ed826d042d 0x1c363a1870d0cf9 0xb4a3a1c7d30819 0x140435d47d38612))) (q (q (w 0x1a22669c69519a3 0x40c0254cd58cda 0xa7c1d24103812a 0x3366337868499af) (w 0x2da266dc31105a5 0x17c43624b6985fa 0x1c2638487f299bb 0x61c25987f38abe)) (q (w 0x1fbc3de4cdf81be 0x1692670c3e70962 0x125a671c6710c3a 0x216438b4b3f967e) (w 0x339606b80f68e2f 0x2112673c0d30969 0x872674c85f10c2 0x37c07b4ceb808e)))))) (q (q (q (q (q (w 0x33be12882d899db 0xa3dac8590f69 0x1b52378c8690de2 0x14e42584cf18d1e) (w 0x11410e4cf3890e 0x33de2e3823099eb 0x1aea451c8a300f9 0x33ee3478cf9948e)) (q (w 0x191267ec6710b49 0x117c31e4cff8c42 0x340e24084b49a03 0x1794682ca470d7d) (w 0x342632884969a0f 0x21cc3f28d0b8d76 0x217c42e886110e2 0x343e2f286be9a1b))) (q (q (w 0x192a688ca471715 0x2a7a689c4510896 0x19743764a9f86f2 0x10405046ed8dde) (w 0x34563f7885a8ddf 0x345e1c2838700f9 0xff268cc2a916c5 0xfd268dc0230052)) (q (w 0x23da68ec3b90776 0xfd2492c9251572 0xdcc03e4ab9877e 0x5c45b14d1f86ea) (w 0xfd25b1c3a7075a 0x1f2690c4350862 0x18043694d2382e2 0x10ec2e1841a9a4b)))) (q (q (q (w 0x2ec2693c64b0c9a 0x2ec617682eb01ce 0x25ea4e8c9d10009 0x120424c497b913e) (w 0x195424985909a53 0x120459f867c8927 0x34ae30e864a967f 0xf5220ac4150009)) (q (w 0x347469343d58772 0x138427183369a3b 0x16b630085ac89c7 0x11f2693c5cb0495) (w 0x12bc2cf447d8862 0x1ca641d8728895f 0x34b6227844b0af1 0x1aea697c68f0d75))) (q (q (w 0x16a2698c68f09d2 0x34d60ed8d338c02 0x176435b4d378da6 0x21c43f28d289a73) (w 0x1cc038838c9a77 0x12643288d389a7b 0x21c443987e51a73 0x19f442f885d10c2)) (q (w 0x1b4c30086448fcb 0x1c8c434875490bf 0x15741f184b08eab 0x1d563aa806c9a7f) (w 0x125a6a0c1db0b4d 0x15145834d438926 0xdc44ef4d458a92 0x19ec52286bc9a8f))))) (q (q (q (q (w 0x19d45ff4d498d1e 0x228e4cd88a297ff 0x1aea4cdc4e91a21 0x19cc1794c95992a) (w 0x352e012802711a2 0x138627084df0dd5 0x1d626a6c6650dd5 0x216a3acc7871076)) (q (w 0x21ac41b478795a2 0x1f2e20686150f96 0x49400186f70e91 0x353e27c8d108def) (w 0xcba6a8c6af0669 0xa5c03e4d53824a 0x21f45564297854e 0x2dbe04d8b6e955b))) (q (q (w 0x1e7a3ccc87d0f31 0x29742ca479f8f5e 0x355634083c510c6 0x217a6abc6951491) (w 0x1a0442d887d10f6 0xf141f4485f8d1e 0x1bd637a800290f7 0x12ca394c72900d9)) (q (w 0x16726acc48101be 0x35763048d5b8afa 0x40a6afc47300f9 0x98c67b41038046) (w 0x18ae228862a99ef 0xf7a1eec3bb07b9 0x113c2a843df8776 0x113e22785528aa3)))) (q (q (q (w 0xf4a2a9c4510c51 0xef424643d38772 0x7ee01381fa891b 0x189a0fbc02703ed) (w 0x9c0fc462788a2 0x3ae01280ea83f3 0x11e2074c02501d1 0x112c23d44798896)) (q (w 0x12e011804a88f7 0x132024c0230091 0xeec5c3404d8046 0x114622887c88c53) (w 0x319a3e4c66f1599 0x112c23e4acd862e 0x11ae221846a8897 0xf6a233c44308cd))) (q (q (w 0x6c01d43db8042 0xf600d803c8077 0xf3a01fc01b007d 0x111c2a543cf8762) (w 0x152e224861888fb 0x11a230ac4490c29 0x112430b44698886 0x7ae00f81ea8c2f)) (q (w 0x7a2072c01d01c9 0x7c0f641e9803e 0x186618c8b7c83db 0xdf25bec2b505b5) (w 0x24ac492437d8586 0x24ae18c8b38924b 0x33625c2c2c31709 0x2de45a84b87860a)))))))) (q (q (q (q (q (q (q (w 0x1ee03d8baa96a3 0x1f2a5bcc3b71955 0x7464f47cb8892 0x1dd633587749757) (w 0x2ec264fcd131a39 0x945b14bb18606 0x1bee37d800296c7 0x5a001c6ff0005)) (q (w 0x1c9c03640178e0a 0x1c16391806c8dff 0x2b2036c72b00d9 0x1cbc05647238e62) (w 0x5863a98160815b 0x722393c75f0391 0x1d740e4472b8ec2 0x7263b181c88e5f))) (q (q (w 0x10b2206c7d10819 0x1f5421647318fae 0x13763fd84dc885b 0x17023a9c8310b81) (w 0x214432d45c1905e 0x1d7e429865a8ebb 0x196a3b0c8570cb5 0x21f4056465b90aa)) (q (w 0x1cbe43e872e815b 0x1f0a26ec87d09b9 0x212441447639092 0x1f4642488468f87) (w 0x1cc2395c8490e55 0x21243a947319092 0x1f1640987c48ea7 0x1e6a3eac8130fed)))) (q (q (q (w 0x21c400b479b90e2 0x1c8e4388722802f 0x1d72393c8710e4d 0x21843e0475d90e2) (w 0x1d7e430875e8f83 0x1dda3c1c7af0f05 0x1ebc0b047778f5e 0x7263d781c882c3)) (q (w 0x1c123d7c8691069 0x21ac38f470590d2 0x1ece43587b28e3f 0x1bd23ebc86b0ffd) (w 0x21ac5ea46f590d6 0x1eee42c87ba8fef 0x1da2399c8590e65 0x20ec37d476990b2))) (q (q (w 0x1c6640387188df7 0x1eda3efc8070fbd 0x201c00147b7900e 0x1b6403806c8007) (w 0x1c6a206c8070819 0x1e84390471b8f42 0x1d363d0874c8e43 0x1db23adc7a10eb5)) (q (w 0x1e843be476d8f42 0x1e2e3d0878a8efb 0x121dcc3b90009 0xef4002440f881e) (w 0x105e20b8004877b 0x121d7c3af0009 0x22ac00243bb8776 0x1fee4e180048f43))))) (q (q (q (q (w 0x106a002c9dd0009 0xecc1ed441b915e 0x22dc4e243db888a 0xf7622683dc8fff) (w 0x18a21efc44d07bd 0x22b41d7444d889a 0xeee01483ba875f 0x1fea314c0190f41)) (q (w 0x22dc20d47a1916a 0x1fee46189d08837 0x1ea002c8cf0009 0x19d4560407b80ea) (w 0x204e3ff807c900f 0x12aa414c3b90955 0x198c254482f8cce 0x20d62c08aac9063))) (q (q (w 0x2ab241dc6611705 0x11d405048478afe 0xa941d448498086 0xbb433a81f890a3) (w 0xe8a429c2c305d2 0x214a42ac29f062a 0xe8c14a878501ce 0xdac19f82ff10aa)) (q (w 0xebc3d08a5e8747 0x2026381880890a7 0x2c1a42ac4770c99 0x129a42bc2790b9e) (w 0xc3416648598cc6 0xad461a486186aa 0x21ae0e9820e90d3 0x21c6364865d0d0d)))) (q (q (q (w 0xac243ec355061a 0x319c36448ab80e2 0x23b2457c355061a 0x1e8c5368c2715fa) (w 0x237413d82b50726 0x77416c48b791ae 0x265c43482b51756 0xe401989bf13c2)) (q (w 0x1cfc07a80fb005a 0xe543d187a714da 0x23c24e1c0b9030a 0x37c07a48b7916e) (w 0x9ec1cd87a70e7e 0x31624e2c1850172 0x24fc4e8c2b5194a 0x235245bc8b7138a))) (q (q (w 0x22dc48f89dd93a2 0xad46528392916f 0x234c47b827b1707 0x22de45b88f911fe) (w 0x312a5eac2830c79 0x15d44c24c4b83a6 0x1a6c36a85370a7e 0x1e8c56886830eea)) (q (w 0x23f413d81850736 0x262c48e88db12ea 0x1dd645d88b7127a 0x22de4d6830d12c5) (w 0x32ae4b4830d1369 0x344e31e87731089 0x1c4268ec27f0c79 0xd544384d61856a)))))) (q (q (q (q (q (w 0xe44d68963116e 0x37c6b0873b01ee 0x1f5425a48718172 0x120406f8d638f2a) (w 0x19b450d8c2707b2 0xc343438d65856a 0x21c44f689bb12e2 0x269443e895a90e3)) (q (w 0x21f448a4d679322 0x21c46b4c8fb1202 0x1e345be48719ace 0x35b606f8d6b81ee) (w 0x244c05c89eb0072 0x3312438c8711346 0xac5a84d6f83a6 0x37c6b0873b01ee))) (q (q (w 0x35a405c8683089a 0x35c60ee8baa9ad3 0xad453682d910d2 0x359a6b9c033005a) (w 0x88c52f4d679ad2 0x55409082251ad3 0x30b41958be901ea 0xcc3c787950f36)) (q (w 0x37c6b58b7d005a 0x275c364868d1872 0x35d615a89fb1192 0x5040ee80510279) (w 0x29b43a782d910d2 0x50615a873b0e7a 0x25bc1aa80b91ae9 0x26e451289a31226)))) (q (q (q (w 0x23c2438c8711ace 0x23cc46c88df10fa 0x24ec43e89409acf 0x24d26bac95312aa) (w 0x246c490893710fa 0x263443e89769aef 0x35dc43889591316 0x22ec3ba8d671aea)) (q (w 0x1d263a481248eeb 0x1b5411284db0ded 0xad434d8be90656 0x270c5c188fe90e3) (w 0x64c653487d84f6 0x13144e288ff121a 0x3d243ec27b10fa 0x1e9c39f80fb1ae6))) (q (q (w 0x2e40c283930f46 0x275c4fd89a31226 0x1a1243ec27b10fa 0x22dc34249a39956) (w 0x1c4439d48b78072 0x26b401c80f71707 0x35b2655c0df056a 0xe46b548b7916e)) (q (w 0x1974364835512c6 0x2e406f8cab116e 0x25c46b28a9a916f 0x22de45b89ed1376) (w 0x26444d288af12b5 0x23ec45789009957 0x5060a080f49acb 0x26bc4da84fb030e))))) (q (q (q (q (w 0x37c05c88a51352 0x2e0e5c180f49acf 0x37c05c89a3030e 0x13ec29f8cde9347) (w 0x1b241aa896912e6 0x359c4d1865d0cd6 0x359445b84c50902 0x5024b9ccab056a)) (q (w 0x284c27d818701be 0x27f405c88b7098a 0x32ac48a88cd13b6 0x14dc2af414192e6) (w 0x25ce0f08d70916f 0x22ec43e814113b1 0x1a6c2d686d28283 0x74c12245ad95a2))) (q (q (w 0x5a43ec5cb00a2 0x14c1e3803103a2 0x21f437f4017817a 0x30e436280170df2) (w 0x3840ed81dd0b5a 0xf7416d82d901c6 0x239c44488e111ca 0x19b443487a50efe)) (q (w 0x1e8c5368c2711da 0x5e15a827b0726 0x1bfc09e80bd0df1 0x1b9c30e88ef08ca) (w 0x3840ee88f51872 0xb6c16c85370a7e 0x63451985630abe 0x5c26288eb09f6)))) (q (q (q (w 0x1fbc473888911c2 0x1eac40887a50e9e 0x309c476866d10d2 0x9ec1c987a314da) (w 0x22bc46f4017856a 0x236446988f1002e 0x22ec0a088f311ba 0x13ec69440178eea)) (q (w 0x25f4262898501c7 0x296439f80fb0072 0x6141cd87a50f4e 0x25da09ec0b904f6) (w 0x236c47e813d115e 0x5c4ac898b131a 0x313a00bc7751176 0x1e9c4a6873f01be))) (q (q (w 0x2e44e18c59098a 0x22bc4a0413d91f2 0x24ec46b893d027a 0x22ec00b895312aa) (w 0x22bc49040178eea 0x23dc49b893513ba 0x5c48d891f123a 0x4f64b982d8802f)) (q (w 0x238c4ca89d11209 0xad409e8b7c8283 0x223c4e2888a827b 0xb5445d8017112e) (w 0x16b613d8392802f 0xe4c195879b0f49 0x13c122474f84f6 0x4743d2814f0efe))))))) (q (q (q (q (q (q (w 0x13e13d874f0726 0x169a3bac5ab1185 0x323a43ec6d30c02 0x16b44a2488f856a) (w 0x223c53687a311d7 0x56c0e888709347 0x1d3c5be804f0152 0x1b343468c390b96)) (q (w 0x29b415a81330d92 0x16b43d18ad10f32 0x2364470888906c2 0x13e4ca89a311ae) (w 0x5a098c131029d 0x1dec1144017809e 0x15dc4e6404f8006 0x64c3a7c53703a3))) (q (q (w 0x18f41cc86d508a6 0x1e443e887a31102 0xa24447879314da 0x30e42e585f313aa) (w 0x21c636486cd0d1a 0x27524d1c459160d 0x21c24e1c3990512 0x5044ca88e306c6)) (q (w 0x20f430a4017802e 0x9542de814180da 0x21c634d86d30662 0x124e2c5dd18a1) (w 0x2bc1694017802e 0xb6456186d293bb 0xb42655c1e10c1a 0x35963648cdf8cca)))) (q (q (q (w 0x22be4d588af12c1 0x9126b3c4850931 0x2b2028c27d00a2 0x1cba056c48501ae) (w 0x22ba2c2c2250b0a 0xcc5d54017802e 0x83a397c0fb01ea 0x64407d48af8072)) (q (w 0x150c5834d6b8066 0xd645d24d6d8a76 0x5e00b89d8974b 0x167a6b8c3c51891) (w 0x35d60f18d738afa 0xf6a6bbc7c11089 0x126bcc6ff0f76 0x18243694017802e))) (q (q (w 0x35f61de86689af7 0x7e26bfc6050fed 0x2aec6bd4d818b2e 0x18da6c1c69b0726) (w 0x13dc3a14d858c02 0x9743134d8789d6 0x177422f8b5c9b13 0xc043424b5d84fe)) (q (w 0x36163e88d849b17 0x36363688abf0961 0x363e2d2826703ed 0x35ea6c8c2fb159d) (w 0x34942d24d938d36 0x365634d8bcc9a4b 0x365e05c84fb0931 0x18da425c8111095))))) (q (q (q (q (w 0x296424f4b6196c2 0x366e3f7873a9b33 0x313e2408c4f0966 0x24326ceca591b2d) (w 0x29826cfc193030a 0x5c40744a618cde 0x3da6d0c2eb05de 0xb3c17780af01a6)) (q (w 0x368e15f820d03b6 0x172c6d2c1d30b1d 0x36a653089609b4f 0x1c3c6d14dab92f6) (w 0x5c6d54dad8eee 0x1cf452c8c44802f 0x2d0e5a187e89b5f 0x31726d8cb5f0f7d))) (q (q (w 0x317605c84fb1b5e 0x11ac6d7c7010fc1 0x11a437987d89b67 0x36de0ff839a9b6b) (w 0x1be26dcc7a50725 0x6c07b4dbb81b2 0x17cc4ea4dbd803a 0x362e3378d8a9b7f)) (q (w 0x34c1794dc192f6 0xd843644dc383b6 0x371e57286369b8b 0xb2a6a0cd41040d) (w 0x372e1aa8dc985ea 0x373630285cd0c6d 0x373e24184eb0931 0x37462e6857f0b1d)))) (q (q (q (w 0x1f7e23387df0ed5 0x27626e9c6090da1 0x13143444017802e 0x375e05782ce9bab) (w 0x2fe26eccc550411 0x2aec1ca4ddb86ea 0x176c3e64ddd9b2a 0x37c29f8c4e9bbf)) (q (w 0xfd404c8048989f 0x220c3e1859a9bc3 0x5e00b8b3c9bc7 0x37442ca83cb0fed) (w 0x2ab42c4849a9bcb 0x7340ea86f5090a 0x379e30686d28b13 0x11646bf4de98d36))) (q (q (w 0x2ab26bfc63d0c6e 0x37ae0e685810926 0x1a6c6f6c5430da9 0x37ae15d8dea9bdf) (w 0x37c61da83b71559 0x37ce22484470da1 0x1b5237bc0a90ded 0x57c36a4df582b2)) (q (w 0x136c37b4df78d36 0x13ac29d84dc8def 0x135c24c4df98906 0x57c07a4dfb8906) (w 0x63c1cc4dfd82fa 0x3d2700c2871bff 0x37de34d8df51bee 0xe52701c2750725)))))) (q (q (q (q (q (w 0xec424d4e0582fa 0xafc6e44e07876a 0x13cc6fd84dc9b93 0x372a26ec4830246) (w 0x323c0f64dcb857e 0x1a6c2c48e098ece 0x16260e18e0714da 0x7b400a86f50ecd)) (q (w 0x196415a82bd0936 0x83c30481c30b12 0x1f443bb820d0c76 0x381c42d8dbd10c6) (w 0x22c031885d14b2 0x1c3c01980fb011a 0x14322c4c67d10ce 0x12045a68499084a))) (q (q (w 0x1ff66fd87050ffa 0x382e37e88010a19 0x109624c84250935 0x383622c84f70ab9) (w 0x83a707c4250fed 0x2a8a708c02d002a 0xaec41a4e138512 0x1a0241ac7430e02)) (q (w 0x20f42a54e159596 0xd7c1b088f89c2f 0x386e14483929c33 0x3876340886714b6) (w 0x387e20f841d093d 0x18ea710c17d1c25 0xc8a711c4430892 0x389616882d3057e)))) (q (q (q (w 0x389e15f82f50599 0x38a61aa83611201 0x38ae00e801b01f1 0x296c716c1930729) (w 0x38c633e88671c5f 0x25e2719c4eb0abd 0x82a6f8cdf1056a 0x94c3694e358072)) (q (w 0x38642d68e289c6f 0x1c9430387cc9c73 0x832303c6f50df2 0x382a005c2070016) (w 0x37ec24c8e0b884a 0x38f60c683949c77 0x18f46bf84650e49 0x38fe0c585629aff))) (q (q (w 0x163a720c0af1c49 0x367c5514e43839a 0x9fc14489409c8b 0x392627d8c629c8f) (w 0xd842aa8e451c52 0x72c112823e9c8b 0x1ba468b807f0c0e 0x37470884f30ce6)) (q (w 0x2d3463180d912ee 0x15dc29b8d5917da 0x26f471489b51282 0x387c70e89b1114e) (w 0x110c22986011c8a 0x172c723863d0c6e 0x1b24362835506be 0x1ddc3c1885b0fde))))) (q (q (q (q (w 0x36f461c88630fa2 0x296470388670e1e 0x1b224d8c68110ba 0x34c1764e119872) (w 0x26c44b04e458966 0x83c0e586f49363 0x2a8c0c780f30e4a 0x240c4848e211c06)) (q (w 0x38a470c8e47111a 0x1b241aa835f06c2 0x1a04433877714b6 0x2cc05d89611c43) (w 0x26c661c89b10172 0x37ec30284811c1d 0x381c6f986d50da6 0x1624392885d14b2))) (q (q (w 0x1c3c6fb8dbd1bd2 0x2b4434d8df310ce 0x38822c4c68110b6 0x219c52d8e3919be) (w 0x24ea6fdc0af0d02 0xd6c1b1895d0b5a 0x2ec6fd89609c43 0x26c42c480b90166)) (q (w 0x26c613d89448b13 0xe6a6fdc5ad1c31 0xd7c6fd81851362 0x48406c87229363) (w 0x19542bf84dd106a 0xf2c1e686570c9e 0x25040e98c490b1e 0x381c4d88e29135e)))) (q (q (q (w 0x1c3c52c8b5f1b7a 0x216c433885d14b6 0x1b241af83550d02 0x1c8e61c86c50b96) (w 0x25824a0c4710aed 0x38e436447238e46 0x388436449b19872 0x219c52d89b111f6)) (q (w 0x1c8c05c8c390d02 0x88c02b82408e47 0x1d0c392872104de 0x36f42758d6b0fee) (w 0x90471d86d48483 0xf3432a857f0932 0x74c624858f0796 0x1a6c6f98b5f0f06))) (q (q (w 0x1c3c42d8ad11bee 0x217452c8e0710ce 0x172c6df89450cfa 0x48443842418d9a) (w 0x195c32a857f106a 0x163c02883cb079a 0x25140e98c4917ea 0x172c12084dd1b7e)) (q (w 0x2d7c3c187990d9a 0x2b446fb869b1be6 0x219c3878dbd10b6 0x19f442e8a591c0e) (w 0xcc0c180fa8483 0x137623785768307 0xd5471c8c591355 0x19f44338a5b0482))))))))) (q (q (q (q (q (q (q (q (w 0x9f4107424192c2 0x25840578d648e43 0x38e471088fa90e3 0x296c12080b910e2) (w 0x1624391867d10ce 0x22ec4718017132a 0x9066388466802f 0x162631b863d04ae)) (q (w 0x12391c2bd0df1 0x2cc24d4017802e 0x162c3a18701090a 0x30c2438c5db0b9a) (w 0x1fda06ac0b301aa 0x37446f289b18bb6 0x379617a898c98e3 0x25526fdc1ed0419))) (q (q (w 0x2b446fb4e2184f6 0x37de433870f10b6 0x38a610781c30419 0x83a71cc7ad0b59) (w 0x4c271dc02d03aa 0x153c2a6807d00b6 0x391e0c786fe8263 0x392e1bb82f5074d)) (q (w 0x25ce16c897305b5 0x39360e581dd040d 0x1be461bc02d186d 0x376c1d34e4d9c9a) (w 0x24626edc2f5075a 0x5c59e4e4f8506 0x2a660578a989ca3 0x252444a8943160d)))) (q (q (q (w 0x36f47038b069ca7 0x390e2c08e429cab 0xb4272bcc1f1139 0xec424b4e598566) (w 0x111c2ae4e5b876a 0x177c35b4e5d8886 0xd4c1a888f89cbf 0x142e3e7850a9cc3)) (q (w 0x3e23e7c6050da5 0x32ca731c17f01b6 0xd744a64e6585ea 0xd744a84e67921a) (w 0x18443694e699222 0x120406c88348c23 0x66461880fb005a 0x37dc433870f10b6))) (q (q (w 0x1d6e3a1875b0d02 0x1214556857d1c11 0x29b471d86f9057a 0x382624184969bef) (w 0x22c7148df70419 0x1d6c031803301f6 0x219c387877710b6 0x37de3e687f70d02)) (q (w 0xa4a735c2f512f5 0xad461342938f12 0x1c8e39183288f13 0x29641e681d51891) (w 0x379c5834e6d96be 0x2a2c5268e509bcf 0x354a737c68110ba 0xcb26a9c659090a))))) (q (q (q (q (w 0x354c55682bd024a 0x1e646de87290e96 0x354e15d832e865b 0x16d42db8e410659) (w 0x141c34a8677080a 0x1e8472a440589e2 0x2964433870f1ce3 0x2c1a739c68110ba)) (q (w 0x39ca73ac88d1206 0x1c3c33b84051c82 0x380c702850309e2 0x216c4338a5b1c02) (w 0x4946a944058d02 0xcb405980bb0df2 0x1ca42da85b70e96 0x250c729832d8dfe))) (q (q (w 0x1e6434a8949112a 0x16d628184f10a0e 0x2234481832d1ce9 0x16d4202835d1212) (w 0x1a547008e031c0a 0x1c3c52d885b0f32 0x13c4283868110ce 0x160437c432d8a06)) (q (w 0xcb44d544058f9a 0x39bc2f28e511cde 0x394434a86bb1ca2 0xcb6340885d1516) (w 0x37c22dac6550b3d 0x288a4a1c9031cca 0x392c1d68957054a 0x4c44a0494985ea)))) (q (q (q (w 0x26044be885106f2 0x24f44c78985113e 0x25264a4898911fa 0x26066178157187d) (w 0x288e15a80db05b5 0x16324c0c9811292 0x311c4a44d538afe 0xad403589729293)) (q (w 0x2edc0988a8280d7 0x24244ff885106f2 0x110445a89f513f2 0x25240358e551ca6) (w 0x1d6a035ce071302 0x2b44536806b1be6 0x381c6de838f10b6 0x219c3878e6d14b2))) (q (q (w 0x1f2a035c68110ba 0x554195413184a6 0x1c1c248883482ab 0x67038001039a) (w 0x252437c803319c9 0x37dc3e6800100d6 0x1c3c6de838f10b6 0x39b452c8e0710ce)) (q (w 0x6730868110ba 0x13c4000806500d5 0x178c2e9869509f2 0x318c6ab85e51cc2) (w 0x19634a8ab08003 0x18403381991c55 0x1f343ab8deb0df2 0x2ec059838f0fee)))))) (q (q (q (q (q (w 0x2f4a030c0af1286 0x376c0a6897f023a 0x110445a89f91212 0x1a5427c84f100c2) (w 0x39842f185d30f32 0x81a030c0af0bca 0x1aea033c25704a6 0x355c433870f00c2)) (q (w 0x45af885b0d2a 0x1a0442e8a8b00ca 0xaf4242875c8003 0x355c2ec800080c3) (w 0x15ea000ce51065a 0x16043ae406b88a6 0x445d41998576 0x5560aa83948003))) (q (q (w 0xcb60ab815f0abd 0x238a220c7870da9 0xa8c5db40018002 0x2582248c3a7075a) (w 0x3692000c9950002 0xa8c554475b8afe 0x250e13d8c1690a3 0x125a4a4ca5b0b59)) (q (w 0x33ea4c0c8730fce 0x1e1c33e49ff89f2 0x338a60bccf11553 0x141c67d4ce58776) (w 0x64c1448bde9bd7 0x13e45484bdf8d2a 0x36545618c8e9523 0x13e45ef4df7856a)))) (q (q (q (w 0x39062dc8aac97bf 0x2ed623281911769 0x3642562c2891589 0x35dc1f54e4b86ba) (w 0x394e22184451c46 0x1e52730c66b1881 0xd442484e6f8faa 0x178413f8c928923)) (q (w 0x13c44c086ba9ce7 0x61461f4e778906 0x1d343a14e798172 0xca419585b7024a) (w 0x11c4262857a8e9b 0x163432a84969cf7 0x3da73fc3c51cfb 0x16aa740c49b156e))) (q (q (w 0xb326c7c66d1b1e 0x17946d24e8386a6 0xa941a883ac9d0b 0x1ae457386349d0f) (w 0x3a2e29f86d09d13 0x3a3652e88750d71 0x3a1a747ce850bca 0xd5c1d44e91861a)) (q (w 0x18042cd4e93854a 0x3a5e0f1820c9d2b 0x2b9e0e08ae70c6d 0x23fa248c30d0921) (w 0x2bc435f4e9986a6 0x3a6e0638cca95e3 0x1f5461386590961 0x167c416882b0f2e))))) (q (q (q (q (w 0x39bc2584e9d83c6 0x3a7432b8655184e 0x37c63782de9d3b 0xadc15c86f49d3f) (w 0x9fc2ee8cc49d43 0x36452f4ea383a6 0x151c37f40dd81ba 0x12dc24486f90f9a)) (q (w 0x12245294547896a 0xbe41774ea5890e 0x17543ad4ea7857e 0xbb40fa8c048eb7) (w 0x7d617f8d1f05d6 0x3ea602c6530da5 0x216205bc02d016e 0x357a418c831086a))) (q (q (w 0x357e2ba857b0a9e 0x3aa628e846f0af5 0x1e4a755c3d30949 0x309c2d08ead8f86) (w 0x1eec3e645a183c6 0x14dc0ba85748f77 0x2ece1618bb29d5f 0xb2a758c3bf07ed)) (q (w 0xf9a759c2c1068a 0x208c3b1859b0c5e 0x32b45a687e30fd2 0x32b61e2857d07b2) (w 0x3ad633783010d0d 0x356214dc2ad0535 0x39be64782ad9cde 0x165212fc25f0461)))) (q (q (q (w 0x99c3744eb796ea 0xc44759426784ca 0xa0c2f08c149d73 0x3aee3e887a8982b) (w 0x6041ca4ebd8c7a 0x25d434a898c9d7f 0x3b0e26084a89d83 0x32da762c8230b3d)) (q (w 0x3a543734ec78772 0x3b265ce83d29d2b 0x10d6253843507a5 0x18f2765c289115d) (w 0x1b22425c5631096 0xc4c61d4ecd8a3e 0x3b463ea882a9d9f 0x3d274ec3d91d39))) (q (q (w 0x1a843344ed3830e 0x28d45d54ed58cd6 0x12cc6cd80f49daf 0x117c0c6884a9b37) (w 0x12ec343484b89f6 0xa2463a83929db3 0x2ade55b80f498eb 0x22ba76dc1850932)) (q (w 0x125a76ec8210eee 0x3b7e2c68b7596ea 0x12c4770ca590fe1 0xeb2771c4810932) (w 0x3b9e0d58ee58552 0x220425886511d15 0x166c41588270faa 0xfa4100859e904f))))))) (q (q (q (q (q (q (w 0x2d7c3b187c30b22 0xe62774c7f10fea 0x14fc2ae4eeb8326 0x3bbe52c84989ddb) (w 0x19b4778c4bf0d05 0x1a9428b86c89de7 0x3bde2ee86369deb 0x1a1277cc45f0c75)) (q (w 0x14dc3734efb860a 0x2bbe57783989dfb 0x3bfe37385370ac2 0x3ba2780c31b0d09) (w 0x2aec7754ee98afa 0x12cc3288bcc9e07 0x1e8c3f78ad11e0b 0x9743154f079c5a))) (q (q (w 0x166a12ec64d0c86 0x19642594f099046 0x268a785c0df191e 0x145c25349a388ca) (w 0x3c3e32a859a9e1b 0xfaa788c0c30599 0x1a645834f138056 0x377e2e68dde9e2b)) (q (w 0x1ef278bc2790731 0x2f9c16c4f199046 0x3c7624084b09e37 0x327278ac6971e29) (w 0x2bac24b4c9d8566 0x2bae27b83c11c1a 0x129a706c3610599 0x3ac08c4f1f818e)))) (q (q (q (w 0x1c1438e80569e43 0x1f544408f049e47 0x1572782c7950f22 0x2c1c6bf89a30856) (w 0x65430686050d32 0xe6436b8bcd0302 0x1e9c40788451102 0x3c9622f85609aff)) (q (w 0xbb2793ced1096d 0xd446e44d4d9a9a 0x32de0638cb69e53 0x462795ca930381) (w 0xc4c6294f2d82ea 0x19bc183868898a7 0x321e3048c869e5f 0x3212763c0c71d8d))) (q (q (w 0xac7964c858c12 0x34fc24b4f2d81a6 0x28c0724f319022 0x3cce5dc81c081cb) (w 0x203279aca8b0381 0x61c5534f379dde 0xe5461580f89e73 0x3cf65688cf09e77)) (q (w 0x2c1a437c86f0d75 0x1a2279fc60d0c0a 0x1a4435c4f41897e 0x9e442b8b071e87) (w 0x173e2e78f4290af 0x1ada305c60b0c75 0x2bca7a1c58d0c9e 0x324435f4f45860a))))) (q (q (q (q (w 0x5940b48d4c9923 0x2a263378a889a9b 0x3a527a3c64f0b19 0x1f0c3f44e958a6e) (w 0x150429c8b069e93 0x3d3633586869e97 0x2b8a543c66b150d 0x31d663a86090512)) (q (w 0x3d3e14381950735 0xe4a7a8ca59092d 0x13b43e64f5394b6 0x3d5635d86b90856) (w 0x13b47abc6930d75 0x3d6e3358ece9eb3 0x36c62c68db107cd 0x371a7aecad11af5))) (q (q (w 0xb727afcd7b0c12 0x32e457d4f619d42 0x2c437c4f638192 0x18f46bb83ec9ecb) (w 0x3d9e05980f69aef 0x3da605980bb0de9 0x19b42d54f6b81ee 0x371e6e386d29edb)) (q (w 0x2bea7b7c0af1cb1 0xf646814afb8192 0x2b0c16f4f7181be 0x7345294f738da6) (w 0x2c4c2af4f758ba6 0x196425a4b138daa 0x3e438788869eef 0x327a7bcc193179a)))) (q (q (q (w 0x25c73d857909be 0x11c41fe8049012a 0x3a843924f7b898a 0x3dfe27c855e9efb) (w 0x195c2cf4f818326 0x1fd43cb87c305ba 0x3ab42cf4f838ff2 0x12d432c865505ba)) (q (w 0x3ab606f83d91f06 0x3d327c1c30d0359 0x80407b4f4d861a 0x7840ee8a5e8403) (w 0x13e45c48ca89f0b 0x24fa5c4ca8b14b2 0x19ac57f4f878bca 0x1a442eb86b89f13))) (q (q (w 0x125c32886bc9f17 0x19fa7c6ca8b14b2 0x194c6474f8f90b6 0x11dc2a7807c9f23) (w 0x12c27c9c6490dda 0x5cc37445b58b6a 0x3e5630e86710dce 0x18f27cbcf470d71)) (q (w 0x1f2043c0870112 0xc2410b4f998336 0x6ac7cc4f9b8556 0x2e5e3388b969f33) (w 0x3e7608d8165022d 0x3e7e18180e70231 0x7027d0ca430b1d 0x1ec41e74a45948a)))))) (q (q (q (q (q (w 0x19d40fa46f18de2 0x81c385867e83eb 0x3e9632986b89f47 0x2e3a27ac4f51ead) (w 0x39c1784f57995e 0xaa414c8d1f00fa 0x15fc202407d862a 0x13bc29d855e85e3)) (q (w 0x13be7d0867e880b 0x19542c64fa78cae 0x1ae27d5c49b1f53 0x2aaa7d6c6910ba6) (w 0x80416e4faf86ba 0xb3c1a883228403 0x12e4595432385a2 0x106c1628d7c9657))) (q (q (w 0x3ec6220867c858b 0x209c32786551b19 0xba2413c3d90a7e 0xb045e842e996e6) (w 0x2b061dd8ac096e7 0x21ba5e8c68f19a1 0x25c10d4cd18a02 0x141c6944d8d842e)) (q (w 0x3ed627c86ba9f67 0x1aea026c04d0231 0x300615a8c271802 0x87a7dbc193187d) (w 0xad41704fb9808a 0x3eee5458b8e85c3 0xb4a7dec35d1289 0x2a2c0324fbf86ba)))) (q (q (q (w 0x3f0e27d8b129f83 0x1c9279bcf370abd 0x17645fa4ded9bda 0xde431086e89f8b) (w 0x3f261b583a49f8f 0x872094c4db0251 0x12927e5c023004e 0x178c3a14fcd8772)) (q (w 0x1e2c3a14fcf8ba6 0x26dc141894e8f17 0x3f4e27486c89fa3 0x1a9c1608349066d) (w 0x2b7656e8d949fab 0x32527ebc349132a 0xb327ecc0b90a0e 0x13146614fdb868e))) (q (q (w 0x3f7e54b89de9fbb 0x3a2a7f0c6951329 0x220435b855d0c5e 0x14fc3478873101e) (w 0x17647af480f89f2 0x13ec79b4f5f8d1e 0x10dc3264f37831a 0x184c3694fe387aa)) (q (w 0x3ee61548fb89fcb 0x3f127f3c5e10381 0x12d27f4c5d91d1a 0xe141754ed19da2) (w 0x9c1774feb83de 0x10d42544fed804a 0x3fbe40e86be886b 0x342a7f0cfe10d71))))) (q (q (q (q (w 0x1542685ca591516 0x1ba47f8c6e702e6 0x1f9c40d8e7c9fe7 0x166a35ec6bd10e6) (w 0x3c9e1ec80df1e4e 0x207a77ec6011df9 0x12343344ff58faa 0x141c05c8c96891b)) (q (w 0xde47cc4c978902 0x17027fbc3ad074a 0x196a2e0c603044e 0x1c9c4124ff98faa) (w 0x79411281cf0b3e 0x7ea7fdc2b50afa 0x1a3c3684ffd84ca 0xbbc0b882ea9fff))) (q (q (w 0x400e025821aa003 0x14fc5e686510961 0x3dc47fa8590a00b 0x3232803c57d078a) (w 0x11842b050098afa 0x400e6c6900288c3 0x2652805ca8b0d7d 0x3eec43f500d8582)) (q (w 0x2ee65dc8d929f77 0x3e62807c609104d 0x40461d283a70532 0xf7266bc35919ad) (w 0x9cc31b43dd8052 0xf1424d42738bba 0x208c78784b4a027 0x39ba787c3d90fde)))) (q (q (q (w 0x19ac4ef50158a7e 0x3ab40ed9002a02f 0x1c40208f20a007 0x297e0188a5ea033) (w 0x1b2280dc1e31d59 0x194435c501d8692 0x408652a80f4a03f 0x3b4a600c6951801)) (q (w 0x17bc3634ed381be 0x198418882cea047 0x8be1178338a04b 0x3aa813c8231ae5) (w 0x115c7524f9d9f3a 0x1f1425a860307ce 0x205c40f87ef1e1e 0x3d443df445787b2))) (q (q (w 0x3d463bb82069e1f 0x34c01580af022d 0x1fac25a83e90936 0x205c40f87ef0f8a) (w 0x12042be83c50b22 0x5d408a502987b2 0x3d2424d502b81a6 0xf641e2859f0937)) (q (w 0x2a527a4c57d0902 0x1b242e584e916ea 0x40b61e2865d0d8e 0x2e0a76dc5071db5) (w 0x1e5c3b0502f856a 0x3df2819cc8f2063 0x17227bec033005a 0x40d632e826104d2)))))))) (q (q (q (q (q (q (q (w 0x11321efc02907bd 0x30c471444d8052 0x40e606488baa06f 0x1ea543c319150d) (w 0x36fc4a2407b80e2 0x37563368dd4a077 0x37e2428c35710a1 0x19cc7f54df98d32)) (q (w 0x2b615c80ac9fd7 0x39da2c2c2bb0b09 0xe1c6a64e778d26 0x182e13b860a9a9b) (w 0x5a5b6cfed16d9 0x242473a401783fa 0x3a961da8ea49ceb 0x2d2a378c3b10de1))) (q (q (w 0x111c6b64b4b96ca 0x214e314885296cb 0x3512696cd2d1abd 0x7406e4d45888e) (w 0x357e00f8f8481bb 0x268a6b6c4471e95 0x112479f44438886 0x3cfe00d8f7c9347)) (q (w 0x181a783c53f1e0d 0x111c3fe46078892 0x162671185888ffb 0x215a6f3cdf31bcd) (w 0xec441a4857851a 0x35fe29f8d7e906b 0x17e62fc84130bfd 0x17fe4368ad11799)))) (q (q (q (w 0x3d2e27c868f0d76 0x3df601380290b51 0x2b27c2c6ad1329 0x113434140ad8166) (w 0x35363398d4ca07b 0x3b6a5aec1d316b9 0x7c2c44edb8172 0x40fe15f897a8b13)) (q (w 0x2f2a820d0170d05 0x99c17950438992 0x41165f38c2684cf 0xb6a823c0af1995) (w 0x1d540cb478d8f1a 0x412617f82ec8eab 0x412e2be8b931b49 0x32527edc0c31fb5))) (q (q (w 0x2c4a826c5070902 0x14040c6904f8a7e 0x178c2768b06a0a3 0x1a3c7d681c10d76) (w 0x178c27e86bea0a7 0x38b479e87a2a0ab 0xd1c1608aaa9e7b 0x96c04b8d22a0af)) (q (w 0x25e01183ad074e 0x2472691c5c51aa1 0xaac1d64d518556 0x17941e286bca0b3) (w 0x328c18c8f7aa0b7 0x417e18c8b98a0bb 0x2eda82cc31720b1 0x41861d683a7055e))))) (q (q (q (q (w 0x20f2831c2c105a1 0x4034168506580da 0x64401980f8a0cf 0x20be41782d0a0d3) (w 0x1e062f281d30f01 0x3eaa096c12d029d 0x10cc322506b878a 0xf145ae506d8c96)) (q (w 0x38462938e1096bb 0x359a5b0c60916c1 0x2ec7364d678166 0x41c616082cca0df) (w 0x1b2265dc0371975 0x2bca839c6c70876 0x132c1ee50758622 0x41e62ec8594a0ef))) (q (q (w 0x41ee4b68d7b12d5 0x246a83ec68f1799 0x41f283fc96d0512 0x1a9c57c508195a2) (w 0x42165218b7ea107 0x357a522ca450cf5 0x120451b50878146 0x422626283fe946f)) (q (w 0x422e0ea83cd20f1 0x2fd2586cb0d1835 0x2a345c74b6196c2 0x13e4578508d8726) (w 0x424626283dca11f 0xd04773836d2021 0x404625d90409dcf 0xb625adc45f16b5)))) (q (q (q (w 0xb72637c2b518de 0xb2a849c2b901ae 0x5444825095861a 0xe4c54681c0a12f) (w 0x426e0c28ca6a133 0x1c92567c2f7159d 0x42763fb82710502 0x2c1a84fc3611209)) (q (w 0xc2459d50a18502 0x7ee2cb81faa147 0x15f41ec8b8d1529 0x42965af8a94971b) (w 0x33ea732c0c91cc9 0x78c16f50a78a02 0x42ae1e28d0ca153 0x65438150ad89f2))) (q (q (w 0x42c61a482cca15f 0xb32859c2c118bd 0xb2a85ac2bf05f2 0x241285bc2bf05f2) (w 0xafc53550b9818a 0x42f67b48724a177 0x1aea85fcebb0c75 0x3a417650c189ae)) (q (w 0x43160618cb2a187 0x176424b8bdd0d6d 0x32cc4824bdd878a 0x29b43f78f0a9967) (w 0x374a863ceeb0f46 0x30c85a50c98ca2 0x4336099812ea197 0xb72867c5e10d71)))))) (q (q (q (q (q (w 0x142435f50d19abe 0x163286ac5df21a7 0x117431e50d78796 0x4366114832e88bb) (w 0x12c22efc5df0d7d 0x178457350db87b2 0x1d940ec4ae78506 0x119471f40038006)) (q (w 0x1d96146839a83b3 0x1b1a71fc3612195 0x42fc1cc50cb8686 0x2b6e1828adaa17f) (w 0xbba782c53f1e09 0x14b448242ef8586 0x157c20f8560a1bb 0x315662a8590883f))) (q (q (w 0x437e04c809f0439 0x1292870ca5d0b19 0xd3c8414ec99d92 0x438e2f1850aa107) (w 0x1fea872c41b1af9 0x363c3fd50e78c46 0x43ae35689dea1d3 0x91c11985c510a1)) (q (w 0x1ffc0ce423380b6 0x21463ff8a9e833b 0x2a921b6c7ff06d9 0x1ffc5fc4a9f8ffe) (w 0x2db63ff8b6c954b 0x2ec214bc7ff052d 0x1ffc5b14bb18ffe 0x2ede3ff8bb696c7)))) (q (q (q (w 0x345a5e7c7ff179d 0x1ffc5b74bf98ffe 0x345e3ff8d1e96df 0x1e121d1c7ff0745) (w 0x1ffc6ed47858ffe 0xa6e3ff829a9a3f 0x12420fac7ff03e9 0x1ffc7cc44918ffe)) (q (w 0x3e4e3ff8f929bb7 0x418203ec7ff00f9 0x1ffc7fb4f998ffe 0x34663ff8d189fef) (w 0x3b9a04bc7ff012d 0x147c76447ff8ffe 0x27b45aa89469dcf 0x9401382e8a0c3))) (q (q (w 0x34b60ce8d2ca1db 0x19a2877c19d0ae9 0x2e2a878c6ad0586 0x106c1dc50f389d2) (w 0x43de86e8004a1eb 0x43e61bf82c305e5 0x254a311c6230b5d 0x34ca87dc3630b5a)) (q (w 0x2b6a699c1db07ae 0xa2477c50fd8992 0x43fe02188129df3 0x2ec67f68bf91761) (w 0x27e321809f0c89 0x2732880c6a10dd1 0xd343634a5194a2 0x441613c8392a207))))) (q (q (q (q (w 0x441e0d8819f1025 0x1f60f9807d0439 0x2e7a884c2af0c99 0x2fac01d4b9f81ce) (w 0x1e8c71e510b87d2 0x443e3478cd0a21b 0x38f455dcabb1b29 0x29643ea8f30a223)) (q (w 0x3cc6240887f110a 0x443a889cf4b1259 0x1a3c8265115831a 0x27641838684a22f) (w 0x1a3c82851198cea 0xbe415f8a84a0a3 0x265413d8adca237 0x2b761af834912a6))) (q (q (w 0x311288ec1810abd 0xf145af8a591a86 0x3ed63478fb49a87 0x22ea88fc62d2075) (w 0x10e41e95121818a 0x3140a88c772247 0x365263bcaf90a5a 0x4496340885b15a2)) (q (w 0x365449f512792b6 0x44ae71c893aa253 0x44b633e908110b5 0x31aa897cd951349) (w 0x365447f513184f6 0x1a045328e3ca267 0xf6c20e87ba94cb 0x2cfc2ae86970d32)))) (q (q (q (w 0x1fbc29f8bcd200a 0x2194408885b15a2 0x740108d028f77 0x1fbc1d99004a26b) (w 0x11146bc513795a2 0x44e629f8f1c9af3 0x44ee0bc81890dfd 0x2582230c18b08c1)) (q (w 0xafc7ed511ba236 0x44fe8898936a27b 0x23e28a0ce3d1209 0xe4c1ca827b031a) (w 0x296c8a05143868a 0x9ec1cd514590ce 0x446e88d9144a28f 0x19f2668c18d19a1))) (q (q (w 0x255a88cd1192236 0x19f24abc35f228e 0x44644e6511ba28a 0x296c47551199356) (w 0x35fa475c67d10ce 0x8c87f4d7f8512 0x15841438db4a1ff 0x3928a2c399083e)) (q (w 0x3c5439484250e72 0x1f2a212c181032a 0x107c8a2827507b2 0x20444338a5b0732) (w 0x2f2239cc44510ca 0x6348a34bc98d4e 0x184c2128738a28b 0x2f3436b86970d32))))))) (q (q (q (q (q (q (w 0x296442d8ad117ee 0xecc240853f10ba 0x8425b4425888a 0xf644835149803a) (w 0x14fc258514b921e 0x1d528a6c3b3076a 0x453e1c98395050e 0x454648984c31215)) (q (w 0x27b2881c6a72205 0x130c45d51539e96 0x455e1e28ee8a2ab 0x44ca570c2f915c1) (w 0xd7c1a49129228a 0x219c5688a5b216e 0x451671f867d10b6 0x244c0c68add0595))) (q (q (w 0xbe415f8e3f228a 0xd74710514592c2 0x109450d4e218726 0x2fb442d8ad120fa) (w 0x216c3f79139226a 0x14fc16a80ed0cfa 0x456e7a58a24a2b3 0x451688c914522b2)) (q (w 0x24128acc0c71175 0x2b44894515d9c7e 0x1a04635885b04f6 0x456485a835f0692) (w 0x2b7485a4c6ba2ba 0x281c8a880c7031a 0xe5256ece3f18d6 0x6545514c6b8ab2)))) (q (q (q (w 0x13b45839159850e 0x3ffc67d860f09fa 0x45765018a0913e2 0x457e2768cbb160d) (w 0x45866ca83471329 0xf6430784fd22bd 0x24244838fff19f6 0x3ffe29f8915121e)) (q (w 0x2a9c4aa8345225d 0x45847ff818d228e 0x457426080c7216a 0x45348a48e031d7e) (w 0x2b4452d87c51022 0x216c43388650fde 0x34ba7ffc53f0cfa 0x33cc0c08b0709fa))) (q (q (w 0x1f143ea83971976 0x21fc4428a5b1516 0x45366ca827b110e 0xd1c1ae899512a6) (w 0x457646489d713f6 0x184c8ae8cd122a1 0x209c1ec90b50c1e 0x281c34789eb018e)) (q (w 0x3ffc50c8a25165a 0x44648a28add0a7e 0x6347e14add92c2 0x22143ea91392296) (w 0x265434d853f1b2a 0x2cb62658e3f15c2 0x27b43ea83d92271 0x36547a588851436))))) (q (q (q (q (w 0xbe415f8fdb132a 0x13ec3f991389f87 0x24543f9c3d9031a 0x3f0c7a58a1b13da) (w 0x2cb62658b2d0a7e 0x252c0c6827b1fad 0x3f0e71f835f1216 0x392c4ca914d1295)) (q (w 0x27c417c82bf1fb6 0x242a725c9c71172 0x28243478e4b19a2 0xf6430786131f86) (w 0x278c501853f104e 0x132c2618b2d216e 0x2b764b0911915ba 0x42d46ca8349123d))) (q (q (w 0x3cdc40580af15a2 0x13ec29f84810abe 0x258471f88f7031a 0x2b74247913f15ba) (w 0x24dc88a88f6965b 0x365448f8349068e 0x31c85a853f1552 0x2b744b08b2d125a)) (q (w 0x2654570913e965b 0x12c455e88811b2a 0x24b429f848107b2 0x24d426584c3124e) (w 0x446456e8931165a 0x164256ec9cd12c2 0x2cb62be83c516ea 0x37e43fb86970da9)))) (q (q (q (w 0x39409a841d0e6e 0x157424c8497065a 0x14fc2408bed0abe 0x3b471f890109f6) (w 0x1fbc4d489af05aa 0x217452c885b15a2 0x39633c88651022 0x2a2c0728fb51375)) (q (w 0x26d44b0867910ba 0x29fc4d940e595ba 0x258417c82bf01ca 0x33644dc40e595ba) (w 0x258417c8add01ca 0x2bc4ab82cc81cb 0x245c0c684fb0932 0x4d617c82bf1c7e))) (q (q (w 0x269c39bc34705a5 0x2a2c17c86bb0d2a 0x255e514868110ba 0x2bc4ab8a65122d) (w 0x4d451484f91952 0x219c52d89610902 0x2854340885d14b2 0x39449c8a27137a)) (q (w 0x4d453f8a0a826b 0x3944b082f9057e 0x234415f8d7c826b 0x3b1248bc66f1872) (w 0x3a9c32787e303b6 0x2bc07f8c951952 0x245c51484f91606 0x27bc505848107b2)))))) (q (q (q (q (q (w 0x4d433784cb0986 0x25840728a15143a 0x1a6c36a40e5a232 0x4d63d6839281ff) (w 0x245e5f68d150cf9 0xfa24abc3bd1051 0x305c46749a787b2 0xc0c53f84cc937b)) (q (w 0x28564b082bf01ca 0x241445d84811e6d 0x28761a490b5015e 0x20445698f4b1229) (w 0x2f444854a2990ca 0x44f450e8a291412 0x287642e8a8b0606 0x28a671f8cf1225d))) (q (q (w 0x44cc6ca8ad31339 0x2b444088a1d1452 0x130433e885b10ca 0x258450a80e50a7e) (w 0xafc18182ce942b 0x28544ec4a1d818e 0x1d9c0f44a159356 0x9c43aa4a298dea)) (q (w 0x29fe1ca83930116 0x1fca50aca151399 0x258c4b388fb0a7e 0x39418186848fe7) (w 0x321a072ca150cde 0x126e24083c50936 0x12d2072c0e513bd 0xfa250ac4890146)))) (q (q (q (w 0x14ec7194add9e32 0x32a684188ba96eb 0x242a68acc030225 0x296c71e4df9a1ba) (w 0x38fe04785609c67 0x44a442c83630d91 0xf6423448598a5a 0x3b162be8e849c97)) (q (w 0x3c66701913b0729 0x25827dac34512a9 0x256a535c2c314d6 0x216c5688fc39b2a) (w 0x29ae33e90bb14d6 0x34fe2408d3f167d 0x3f4e2408fd30931 0x29ac4b080c32235))) (q (q (w 0x29ae4e689ab13b2 0x1a227ebc2891b05 0x29ac337830701ca 0xc1e23a83fc81cb) (w 0x44e2535c34d1275 0x3a3a7edc90b2296 0x403c4e04fff8afa 0x43b4177838aa16f)) (q (w 0x94013807500ee 0x44660238b7a85df 0x32fa564cac90cf1 0x8c08b4cbf818a) (w 0x23ec88a8970a253 0x432686484b2a22b 0x2b442ce864f1ba5 0x2bc623459d9046))))) (q (q (q (q (w 0x39607289dea27b 0x421289fc3c516fd 0x3002842c67f078a 0x10944c1514589f2) (w 0x2f9c3288c270966 0x2b448a48bcd200a 0x14fc42d8a6d0fde 0x166436b44258cfa)) (q (w 0x1fbc56882d92272 0x3ec442d865314da 0x2b44822514b8cfa 0x10944ec504594da) (w 0x24d28a6c0e501da 0x14fc48e892d2296 0x4536072914d2297 0x26448aec34720c5))) (q (q (w 0x19f442d8a6d16b2 0x25dc49089b903c6 0x39418f8109229a 0x45360f087ca8213) (w 0x1a6427b86d705b2 0x2b446bf86530d2e 0x2b2c7d887bb14da 0x280c4c3867d10b6)) (q (w 0x273c4fb8931136e 0xf840848a191182 0x426072853f099a 0xb6c0c08195210d) (w 0x29b45f3855f05b2 0x204472e885b15a2 0xf342c849b790ca 0x395c22481409cbb)))) (q (q (q (w 0x3ec45f386d70d2e 0x16b427c8a8e8283 0x265451289530d36 0x2a3e1a3836106ba) (w 0x1fda43ec1db10f9 0x1a643dd87b909ee 0x2f3422283db0d2e 0x1fbc56891372272)) (q (w 0x1b5a3ddc67d10b6 0x34ce16c84b11a66 0xf842cb87bb1175 0x21744db8eeea10f) (w 0xb6c0708d5e936f 0x421c4ec4eef85b2 0x38fa084c4cd0212 0x455c89c44cd8116))) (q (q (w 0x261c4be8e3f87b2 0x14fc74e896aa10f 0x4382843d08712c6 0x41f2870c7e90c9e) (w 0x457e29f84f91e62 0x421a8b0c3631275 0xc4c59e88bb1b1e 0x39408484cb20ee)) (q (w 0x396672c82d88213 0x41148548a39095d 0x12be4118a6d03c6 0x396243ec87d16b1) (w 0x396633e885b14da 0x2832084c1091399 0x10943dd50879b1e 0x458e1b082d2884b)))))))))) (q (q (q (q (q (q (w 0x296c4ff8e2105a5 0x30c8b1867d10ce 0x16b47df894a93ff 0x1a044338e2194b6) (w 0xb4a4ffc0c313fe 0x30c4ff8a07151e 0x1cda4ffc10912c2 0xb048584a8f8186)) (q (w 0x2cf44ff89aaa163 0x4596579896a93ff 0x459e29f89631d3a 0x459c8b4c0c322c5) (w 0x25c28b3c97b0996 0x259c8b5c96322be 0x45be4a48878a2db 0x454e8a9915f0009))) (q (q (w 0x282483e8e21110d 0x459c8b680c322a6 0x45a44ae4e218996 0x27fc07281091c42) (w 0x454c8af89baa2a7 0x39471089b3135a 0x2cf44ff84cb0212 0xd8463b4109939a)) (q (w 0x1304261810f063e 0x31de35386c893ff 0x388633e864f1f41 0x25bc7d8868d0d91) (w 0x2aec87d4fa18a7e 0xd3c893834f132a 0x424261852d1f42 0x3944ff9163167a)))) (q (q (q (w 0x1ce255dc109018a 0x3e860f08141032a 0x305c4b850fb9afe 0x305e261853f12de) (w 0x262c892905712e9 0x43ec16c51278986 0x1b5c4fe86970d32 0x41f45e6900517ce)) (q (w 0x44dc25791491466 0x2b2c53687ef15a2 0x43ee29f867d10b6 0x414a8a4c0c51995) (w 0x21a41c99153850e 0x459c8a48994a2cf 0x1f542d68a3312a6 0x221452d87971516))) (q (q (w 0x289483e888710fe 0x43ec4fd89d71192 0x305e2618c17224e 0x449e49a912d126d) (w 0x130c0728abb182e 0x25a255dc9ab0212 0x42406289ff22c6 0x453a4ffcabb01ca)) (q (w 0x25a474d899f10d2 0x33c42d68549129a 0x2b4452d89ff1426 0x1a0442d886714da) (w 0x261449789b51422 0x130c55d89f5117a 0x39407681330212 0x27fe072897a8213))))) (q (q (q (q (w 0x7600e801f05bd 0x2aee4ec81092235 0x42ba549ca931a5d 0x363c4874c178302) (w 0x23f4483853f1d3a 0x4c2857d0770996 0x125c1ec82890782 0x296489c86d70732)) (q (w 0x1a643f78ad114b6 0x202c40a880d0d2e 0x14fc240855f1626 0x25e44c1897d09f6) (w 0x14fc5694815831a 0x2b4e71e87ab1022 0x14fc74e8d8f1405 0x42bc40a8ad313c6))) (q (q (w 0x39455d90770996 0x29a449a48158212 0x2bc8584abb831a 0x2b4e34d8f37132a) (w 0x457c1898b13126e 0x249c48d853f0902 0x13ec0c68abb0996 0x42440a892d11ee)) (q (w 0x62c0bd8eee902b 0x157c5f384990026 0x26bc29f8481167e 0x240427d89771352) (w 0x296442d8ad114da 0x19f4432881110ba 0x5ee4dc80e51366 0x2b7a0c5c3132161)))) (q (q (q (w 0x2b7a4d7c2c10626 0x36544c88abb8582 0x13ec8af8f311376 0x26b44ae83130a7e) (w 0x26cc480817b0996 0x5ee08488151242 0x1fbc5368be71a65 0x19f442d848115a2)) (q (w 0xa1c0c48398902b 0x2d46af8e589367 0x296c4d980af017a 0x267a699c67d10ce) (w 0x3bbc36482b50d4e 0x34cc6318e6d09d2 0xd7c42d8a6d10ba 0x272c4b48deb1426))) (q (q (w 0x26cc2d6894d13ea 0x284433e886714b6 0x283440a8549136a 0x284433e885b095e) (w 0x2614084890d1402 0x20560bd892f01ca 0x25342d68a6f16b1 0x28461a4835f133e)) (q (w 0xb343cb82b3184d 0x3d2480480af105a 0x132c4f281e31422 0x25a449790870626) (w 0x28464c290771402 0x3bbc78c82b70df1 0x2f405a8a6d14b6 0x6240bc886d10f2)))))) (q (q (q (q (q (w 0x141c5498d2f222e 0x272c4fa8a111426 0x24bc4c28a01117a 0x5ec4da890d102a) (w 0xb620bdc10901ca 0x1b5c34b86991f42 0x28cc8028bcd17ce 0x29b43f78ad11afe)) (q (w 0x3a7440ac85b1596 0x240c483853f0d02 0x454447b888d1212 0x1ce436b49b591fa) (w 0x1fbc56891370962 0x216c32886970d32 0x14fc70986811f62 0x123c4da818d13b2))) (q (q (w 0x5ec26184c10212 0x94478a473981ca 0x28cc1cc8461083e 0x1fbc52d881105b2) (w 0x216c433886514da 0x6347d8867d0ca6 0x247449a89270a7e 0x1ce449489231122)) (q (w 0x123c08480e5136a 0x4260bd84c30982 0x26aa0bdc1e32011 0x384a084c9cd0212) (w 0x158a20fc7cb182e 0x13dc3e544618112 0x26d612b82d88e73 0x3972508c00b0079)))) (q (q (q (w 0xa041cc4a6f83aa 0x35fc39c8d3e9a67 0x20443f78acb084a 0x1b5434c869710ca) (w 0x216c56886d70892 0x13dc20f44258cfa 0x78453789b71b0e 0x1a5c34c82d90892)) (q (w 0x2f9c36b864f0ca2 0x44dc56886d5208a 0x29b400e885d16be 0x276429f867d10b6) (w 0x418c4ce441f93fe 0x107c5038aa91b2a 0x107e4b080c306c2 0x41145f38c350849))) (q (q (w 0x29b400e913715a2 0x456c29f867d10b6 0x281c8968a08884b 0x394076841f084a) (w 0xf7469a441f93fe 0x194c1f086d705b2 0x24c43dd8a6d15a2 0x14fc8a5885b1f62)) (q (w 0x107c49689350cfa 0x299448289ff01ca 0x301416c441f93b2 0x1ce61288253084b) (w 0x356a20fc41f1355 0xc4c39b49b783c6 0xc4c34447378186 0x30d6061818a940f))))) (q (q (q (q (w 0x258269fc3dd1b1d 0x45261ac41f186a 0x45826adc0c30626 0x2bf44b54d7f86c2) (w 0x30c18982d29cb3 0x16b46138d7f1cb2 0x1b544438a5b0f2e 0x30d44ca82b50d36)) (q (w 0x30d620f89ff0212 0x39764a78b55142d 0x3832798c0a9009d 0x30d2706c0c30626) (w 0x281c4b84c358a7e 0x3e8639b89609e6f 0x1a6c5ac8ac30da9 0x21fc5458d2e9587))) (q (q (w 0x2ae283bc4f919e2 0x45ac2ae849708a6 0x1cdc4b884f90902 0x2b0c3f1880b132a) (w 0x165c0f1904507be 0x286c3368f369573 0x42455c90771e6f 0x14fc61a89ff083e)) (q (w 0x41de1898fbe9573 0x16b44a589670186 0x282483e888714b6 0x241420f8c351572) (w 0x42458b89589573 0x5b40974c3581ca 0x30d661a841e82db 0x44348228b171cb1)))) (q (q (w 0x42be1898cd4a10f 0x2ae461a853f210d 0x125a20fc41f0212 0x107c59e4ab98fc6) (w 0x19445758f14883f 0x2bae36b86d50c1a 0x1b5c36a86991345 0x268c78a86d2986b)) (w 0xf1478783e6a10f 0x1e1f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357291049),(1,163421384845592134983488684036),(2,2064508),(5,1333091880732508165),(11,66498742336049359281422377),(14,20804198407),(29,9740061028098951421956),(30,9740205143287027277828),(31,9740205152083120300036),(36,92369178460297),(37,109961364504713),(38,534850550051423522048869318800),(39,2150098839976533167854894152990724),(40,90673421170501635002310673),(48,15385134050510079746067),(50,1711436583582261277),(51,1333126515751460900),(53,1013430876934242385),(54,14942214005766452543494),(61,9224218816401005355167),(62,4990044749133920792454660816437382),(66,175926222659593),(67,1657386792527208457),(75,7121289990347640987785),(79,132507124990097),(86,15237393441090730926099),(91,10330361346456203501573),(106,4464494889400304607251),(110,193138595101796555179694358532),(113,1531277205324406804),(114,1144037463540818073),(116,10604445847),(117,12215107735),(127,210015244501051),(128,55617081717386495095152791),(129,109961968525449),(132,76775054664260658004172927),(148,10404391531424638001170),(150,66499000599488434414002316),(152,277332120402588647808542720049),(154,8120705072),(158,6287740115727599337909132443385860),(160,520002967931743658870832499861437402038288),(170,96725650673923516201844767),(176,15975303723791711158294),(181,119859250946199),(182,119859586498715),(189,1612345296346865705),(193,10330361344806667583505),(197,9335174000420733526164),(204,1878068120326201379),(206,1013405584475791494),(214,869295895300423853),(222,1008911880453062808),(224,208915733127276),(228,130869835760325128897200163),(232,999920077515260000),(236,12987016787981905403921),(244,10846928735012546469922),(245,10847144907794660253730),(246,10847144912193109418018),(250,69822587350213885338714246),(251,100067236446375),(252,126455515512999),(253,100067236438119),(256,6288240240178592523154040880807956),(279,75566534542408513138040986),(281,477901681540660198305766285457),(288,1947311891813782304172406491709446),(302,9372031486712725946576),(303,128654404575399),(307,631424986975923723333533032598),(313,1657386792661671981),(327,1582186420220897410657437207363590),(329,122105640140007374858846224),(331,1085464828586475654),(333,1085464828318040198),(342,1400671166863433753),(354,619044377214654560521313239220),(368,1396148323769171990),(372,855785096552431766),(375,9372053980518251159687),(376,245139331487481008941919420420),(387,8892303531561723240584),(401,614073272288864172512975716500),(406,1585320401322631191),(438,869299743993495686),(439,68009493651589786521206920),(446,9224218816401341014189),(465,58337570702943275355152518),(471,67),(476,1613958),(477,199),(478,1728646),(487,11953868503918762827780),(489,13691846853),(490,14228750533),(493,179227241021511),(494,1638599),(495,1884359),(514,12987079838376621506589),(518,14942340130748496445506),(519,1679494),(522,1794182),(523,1925254),(525,128657491853447),(527,5152286700545276884034265922936897),(530,14094708658024953077798),(534,126941195970631135958433804),(538,972894631594885268),(542,8707858611021116997805),(544,207266465661022),(545,2292174757820739162940200003551238),(549,1080987070704001168),(550,16712130759),(551,139652943790238),(552,1076457628526428294),(555,485941997397821917650059541094018129641476),(558,13577312604386918531089),(560,12986944727635061776393),(563,12396644407632368042000),(564,12396716465226405969936),(565,12396716473473078755344),(572,1008921229187940496),(573,1080978823225868432),(574,12913288357932669026334),(582,1126035161404309682),(584,77078208348275562740187270),(585,1603328202158407701),(589,4685981958110672658452),(599,1860056472005042217),(614,1585320401456996369),(622,8892344075504718553248),(624,1148553159742546110),(625,8154447273364238590130),(631,66527702040612),(634,208915598630941),(645,2150173130585465956269840052797468),(675,3813571721633825630475478056451228847646490628),(677,13503584176538450182190),(680,123160269373598),(681,1144046262788374702),(706,124825391170226766032961571),(708,61146779985815408301875306058614030352),(718,124826276857172422459899942),(720,4058747605464318885929),(726,175926222889001),(730,13209409044479757303846),(736,8518914125059426593619907929661485),(743,208915598811243),(751,1711436585461579853),(764,138554573168812),(767,209465488916577),(771,153826074712310752356334116195437035700228),(773,13577312601638340780073),(776,1720444884832051247),(778,13503521126143666995246),(779,13503584177088541573166),(780,9187491964736656031880),(785,9408947492308324499622),(787,1080995317913796782),(788,7),(789,1144045712696983726),(803,1085498366040080493),(813,1927607717301207090),(862,4612235516961729716292),(886,140203706269886),(887,62870636635070971071570060),(888,207996898847158477818741964804),(889,14352044320389790793794),(890,14499438098204019703812),(891,1926992330709070757955680631570436),(892,14647012050793696116740),(893,14794586003383372529668),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089733908562725355524),(897,15089787958356128956422),(898,14351918195407746891782),(899,544982288719708180),(900,2892119),(901,3088681),(902,2302073),(903,3547417),(904,227052842532889),(907,3252489),(908,3318025),(909,3350793),(911,3219725),(912,10920675176161690656776),(913,8052894075869057111319084940705796),(914,14462598659850004201478),(915,126034132481866612198375459),(916,14794640053176776130566),(917,128451984121095870547787811),(918,846776247090618516),(919,381129212263185203158231723975436505612292),(920,128452353245149422426816524),(921,3252501),(923,1121499123700441241),(924,14094708658021262041135),(927,3449113),(929,15053020595190753755202),(930,208915598884977),(931,3219739),(932,14610226646838981910546),(934,3501383072076922303766703468594704344324210706),(935,990906277969002591),(936,3547421),(937,128452869835063674763231274),(938,1947304454500553425822304321011718),(940,2498849),(941,195720250761257),(942,1878068121400131634),(943,1896082519909613618),(944,1945622115810689074),(945,3481929),(946,1441214007527866385),(948,3252519),(950,3350823),(953,3449129),(954,1107994371125469286),(955,3547433),(956,3219755),(958,3350827),(959,3416365),(960,4612235483973226405900),(961,3547437),(962,869292046472691846),(963,3137913),(964,1396172513293557801),(965,11252991316006586122306),(966,154485075099670),(968,3449143),(971,3547447),(972,3383611),(973,3416379),(975,3547451),(976,79),(982,2629753),(983,3187055),(985,3219781),(986,3252549),(987,3318085),(989,4686017986358741213256),(992,3449161),(993,3481959),(994,3514697),(996,1121500773102297238),(997,277332120402588647808542720046),(998,14610298737421724516418),(999,1720444884832100459),(1000,3481969),(1001,869298094323605652),(1002,3514711),(1003,3219805),(1007,10884011393588184809488),(1010,4612231016110881415188),(1011,3449173),(1013,3514709),(1015,3383639),(1017,524947029589512465919173730369),(1019,14499618272979467206722),(1021,1884262),(1022,462804623993757532755614960456840637448198),(1023,7121285486748617646214),(1027,127006882062505),(1028,12949965645805820968966),(1031,15495837047795760242773),(1032,3514721),(1033,95668115996806),(1034,34438661870306015335199158265938697617212528992262),(1036,12987016787981905764384),(1037,3449189),(1038,3121509),(1041,3383655),(1043,572017632728588361),(1044,990909030103941254),(1047,8117526766917590098068),(1048,1130522268021661844),(1050,4605269958905727660757503216924642522507034628),(1053,1112493574183149722),(1059,1860053723494629426),(1060,72845197015620544632070284),(1061,279807093454676733519435530269),(1063,4501469471480557748244),(1064,77077913200375880677007494),(1065,1697253593662491852804),(1066,1085497267669303441),(1067,517249969199395741771411336494911381028870),(1068,63475768783213935937848745476771029036),(1071,8892393589805610410105),(1072,9335174003719268614292),(1076,1396148323769245737),(1077,1333091881000968200),(1079,4612235510914550038560),(1080,3791280509492611268153748137459308675190538244),(1085,1477227411921223688),(1086,945879890841889149390168743991),(1095,170428262178841),(1105,837765198806908986),(1109,8855234388183685071007),(1111,10920801280799883427865),(1115,1585389670891225120),(1117,1736788),(1137,1245208),(1141,94566120693801),(1154,1277980),(1163,66526762410006),(1170,8634089657919538003996),(1173,136902688120985),(1184,8892344075504718520480),(1185,309521886043776919736875819033),(1186,1409068),(1188,238048629858345),(1195,120960574455942),(1200,180),(1209,6287740115727451741438544630120452),(1213,1490998),(1216,1715922041267961924),(1226,1523770),(1229,121504424468539),(1233,2576145827663652890332513010057222),(1235,1477237307525857288),(1237,1572928),(1239,1139547607473234073),(1240,118781131232248614313640002),(1241,1441187617638162449),(1242,1396176911071592495),(1243,1612349146650828841),(1246,1134981331656056926),(1248,1638472),(1249,1441283826516303904),(1250,13134590733973237112868),(1252,1139548158973976733),(1254,1835104),(1256,292766415063326745),(1258,1966192),(1260,2031736),(1262,103366442524693),(1263,2080894),(1273,954858789118541908),(1279,1144037463540572214),(1283,1121531561642467481),(1288,6004246896784072951436411433779209),(1290,188021186142227),(1294,959367338091946137),(1297,1396148323769114649),(1300,1338772745269375909803418336673796),(1301,135802304004277),(1302,175929444278317),(1303,12987016787980898795549),(1304,1540401503171698710),(1305,1540401503373025311),(1306,13208377720165357772847),(1307,1540277806502961177),(1308,170430946533414),(1309,13209264933140576002089),(1310,1121531561642467497),(1311,2271823009066154195719340926566406),(1312,122610177753243),(1313,3088741),(1314,69827377963116),(1315,3121273),(1316,68727665008748),(1317,1085498367180873873),(1318,208915598770235),(1319,1139548160517480629),(1320,1139548160517644384),(1321,2150158270771006118228631549427716),(1322,103366241173525),(1323,864796144299327633),(1324,3416405),(1325,3547457),(1326,3481957),(1327,106180229023547274675281792488792834252806),(1328,16711606453),(1329,2629929),(1330,66526963572765),(1331,25300574240),(1332,8120705056),(1333,1139514622124392492),(1334,3383607),(1335,1603335349118246917),(1336,31132238179531753806700576),(1337,2941285),(1338,136905707921577),(1339,828759099802067089),(1340,60453080175277036731432984),(1341,7121298999747328475305),(1342,3088695),(1343,6490608781232529090569229977190406),(1344,117110270763161),(1345,8892344075504718184593),(1346,828761849185149081),(1347,1148554808472903833),(1348,136903493345433),(1349,3416445),(1350,3121473),(1351,842274297536028825),(1352,4612235510913945837593),(1353,572025878327336992),(1354,1603340847884705865),(1355,17114800312),(1356,1531332185201221714),(1357,136905708019893),(1358,136905708019881),(1359,1013416030708703366),(1360,37783433413482439839727661),(1361,66524815949856),(1362,1085473624947933318),(1363,12987070831177568092189),(1364,3137657),(1365,959370086871089309),(1366,1860053722890649650),(1367,136905708019865),(1368,1711436586065502237),(1369,3121467),(1370,4612235511464171552818),(1371,1535745066797285396),(1372,1855533629716447300),(1373,139100771778741),(1374,3449175),(1375,3137879),(1376,135255433863337),(1377,572008833682432038),(1378,11806425149668885504025),(1379,1585336894333091872),(1380,2941049),(1381,3449209),(1382,138005420974249),(1383,103366375415977),(1384,3383679),(1385,344396331239323390298990768492859233935389),(1386,116010826244244),(1387,1139516820946329748),(1388,9335011874132884627609),(1389,136903694672041),(1390,1616832403098599432),(1391,1139513522411446450),(1392,1139513522344337561),(1393,572017630178074672),(1394,3137905),(1395,4686036006805436899373),(1396,196267188027424),(1397,4259615215139057923724672438512987104111362054),(1398,1121531561441140889),(1399,194068164771872),(1400,4612172457769041264672),(1401,16711999672),(1402,9335174021313602404500),(1403,140204713017532),(1404,1139548158973935773),(1405,8302007727800892956829),(1406,16711999704),(1407,136905708282069),(1408,135802035544212),(1409,136901480063124),(1410,16711614643),(1411,2150158270771006118235229424582662),(1412,7379472288206509449257),(1413,9113650942499590938777),(1414,11474338714848751591460),(1415,1121532109519233177),(1416,136903694753973),(1417,4686022487209388245024),(1418,136903694655657),(1419,136903694655641),(1420,136903694672053),(1421,1085498366040219817),(1422,833265447134494760),(1423,140204444131497),(1424,1603340846542389284),(1425,833265447134036008),(1426,8892199939422498898056),(1427,8117540287062857916569),(1428,959370087072440473),(1429,8892344074404737130656),(1430,3800443657084633423908),(1431,136903694753945),(1432,136903493427353),(1433,8892344072204908544136),(1434,136903493492920),(1435,1121513418693976233),(1436,136902688047257),(1437,106115422945461),(1438,1376296),(1439,66526628192324),(1440,3407993),(1441,187473309761572),(1442,7121258459103539544200),(1443,106114751733872),(1444,12544222866020157857812),(1445,72543814291110806080848008),(1446,186922681532436),(1447,544988887400448032),(1448,972894081235075208),(1449,990912329042010260),(1450,1139548160852983981),(1451,1139516820946329778),(1452,170428262178854),(1453,13171484234766650777648),(1454,4169401056556357099561),(1455,3416421),(1456,4685981960860659482660),(1457,58337607600932823378354320),(1458,2576128492272046993798200480104454),(1459,101166412267655),(1460,869295345141883030),(1461,136905171460262),(1462,74355727132375418508853392),(1463,105015240040582),(1464,3121433),(1465,9224227823600461521050),(1466,12987079838376621940768),(1467,6936768500368374202512),(1468,255045572327589054522597621764),(1469,118760745795718),(1470,170428262178838),(1471,195719982514212),(1472,1607853794636169308),(1473,2029367045683283148820),(1474,57430913249740898260172950),(1475,16711606441),(1476,1878069770600488980),(1477,208915598639163),(1478,486445390309695526),(1479,208915733127213),(1480,959366238378991769),(1481,2924665),(1482,140204713017564),(1483,1148557009375518910),(1484,136904298659993),(1485,1139511872942653613),(1486,139104999809221),(1487,9408668240540568117401),(1488,1085468676877262984),(1489,557139516568430222437820596368),(1490,1139543211641413805),(1491,1139543211641315501),(1492,17114800344),(1493,1582191373794443236556237485244420),(1494,8892159402078050238600),(1495,1139543209493881005),(1496,631423775762676315617599103120),(1497,9076667381809868628118),(1498,106390084321065884673318929),(1499,1148524020670529670),(1500,1715941284600668219),(1501,88521223381088),(1502,66527366250532),(1503,1139548159779242141),(1504,8892344074403931488409),(1505,65289853292827638014066824),(1506,136902687924377),(1507,110512261243000),(1508,139102986395805),(1509,136903694557337),(1510,210015244730465),(1511,1148522920890466438),(1512,1711437685778554909),(1513,1414197357163503642),(1514,13577312604387119996973),(1515,7822266263500544508056),(1516,7047484995257253568648),(1517,208915598639155),(1518,37783433377468487972831305),(1519,309519165554800374005033672729),(1520,4612100385331193708576),(1521,1076461477756739720),(1522,1148550410090700969),(1523,210015244501043),(1524,1414200105942532138),(1525,1477220814650114065),(1526,188022797279254),(1527,195720519704644),(1528,13577312604388260708369),(1529,13577312604388260847633),(1530,195720318345252),(1531,1720444884228038753),(1532,1148522920622030982),(1533,905324691983769753),(1534,1085478024068276377),(1535,130857387352233),(1536,4612149939770501816361),(1537,21476155457),(1538,210015244632115),(1539,1148557009375551696),(1540,1139548159443738805),(1541,1148557009039663285),(1542,1139531116543770772),(1543,68727665008753),(1544,869299193029795985),(1545,9335174021313602289812),(1546,4612235519708696518688),(1547,123616244075262640916799494),(1548,10920936392636995239944),(1549,10920936392637465042980),(1550,1711563579860025380),(1551,170427993702407),(1552,25569009712),(1553,563009331411771440),(1554,563012080190840877),(1555,1396172513025081385),(1556,14021128846213328371748),(1557,2629913),(1558,3514649),(1559,4464440851152175808532),(1560,544953148775776276),(1561,128655344099495),(1562,7748194939520539322846663527235590),(1563,10920688689159931633669),(1564,16980598910),(1565,1121531562246471833),(1566,1121531562246463641),(1567,10330505466592283009044),(1568,136905708282057),(1569,84628386370159656615223316),(1570,1531274456545697812),(1571,186922681573396),(1572,13135613051088314597396),(1573,1603343596663447593),(1574,12544222866020493402132),(1575,38386973823956482095521812),(1576,1603340846676647972),(1577,1121531560635834521),(1578,163284053950500),(1579,163284725039140),(1580,175926222757913),(1581,2398292924906760044552),(1582,3579051196402905620505),(1583,846776247694631065),(1584,1531305793096949842),(1585,66526628192276),(1586,139102248345788),(1587,16846364856),(1588,66527702081572),(1589,1441205213448609857),(1590,74357461157846844609806505),(1591,66524413354022),(1592,973128469445624129426561712164),(1593,31132238197548901095252000),(1594,4685981958109330333737),(1595,139102986404027),(1596,7859159753297432559773),(1597,9335011869184880951453),(1598,7859159753297432559769),(1599,76472417272896590869577881),(1600,1121531561441042585),(1601,1121531561441239193),(1602,1612358493171146822),(1603,1612358493171146825),(1604,12986944727638283100185),(1605,209464213651524),(1606,1612345298024734758),(1607,170427993702425),(1608,4612194984565083340848),(1609,4612235519711582486576),(1610,4612235508165166907412),(1611,4612235516961259495449),(1612,12101573072442572177416),(1613,828761849185280157),(1614,9076626847211916255271),(1615,72845935074565467380719792),(1616,1531291499445788692),(1617,136904298799288),(1618,176475307655193),(1619,2398342472200047820825),(1620,139100771557460),(1621,38387896287255459245973545),(1622,508963388446547988),(1623,209464213651492),(1624,563009333223645220),(1625,869295895300177948),(1626,4464621025928092917792),(1627,7969952814327645249689),(1628,116011094679700),(1629,12101501001654193168401),(1630,8301994210404001357972),(1631,9335025395928627650713),(1632,1112510068736827588),(1633,136903694753961),(1634,3984960620922673635364),(1635,154485746171936),(1636,2398292919958219440136),(1637,102816485318804),(1638,292764215704551449),(1639,101166411554855),(1640,4612235510914549817373),(1641,1711436584387567645),(1642,136904701575352),(1643,9334921800491069710505),(1644,16711614647),(1645,1121499673456353428),(1646,1139548160853246157),(1647,138001327235220),(1648,3468357225012204716100),(1649,140203907670214),(1650,17114734823),(1651,188026622459974),(1652,3088753),(1653,7416419876731041923225),(1654,1261038133911388168),(1655,1396146124410462255),(1656,210015244755038),(1657,188022998655046),(1658,7416419876731041923217),(1659,16040427691),(1660,68727665008732),(1661,69827377963100),(1662,140203706343622),(1663,1148550411969757359),(1664,13577312604388260913200),(1665,188022193176598),(1666,68727597793372),(1667,68727597662253),(1668,1531291499445788740),(1669,1878069770264944708),(1670,1697925785170124868),(1671,208915598639149),(1672,68727597662267),(1673,1337631218984419376),(1674,96722035251743392795787329),(1675,869299743725060230),(1676,869292046204256390),(1677,118761216090247),(1678,13577312604387119833129),(1679,72844901921771207070580870),(1680,995414278663643334),(1681,8744815141316982169778),(1682,14094420484829312180346),(1683,846773498579877997),(1684,186923151433748),(1685,1148550411634475184),(1686,631417430230437543553942134918),(1687,208915733127260),(1688,208922041376893),(1689,1441187617906622481),(1690,127006881472551),(1691,14094352912688194994215),(1692,114860497212371976095178772),(1693,229254349103124),(1694,1144019321196298385),(1695,1121523314231525544),(1696,89469587521550532156399652),(1697,1878051627853226020),(1698,314468810017930061360973086726),(1699,106115691405438),(1700,572025880273846364),(1701,855784546460819582),(1702,1148519072331473055),(1703,563016480385048635),(1704,8892199938323523223592),(1705,195720318378052),(1706,544994934244581412),(1707,68727597793339),(1708,1540282755311919129),(1709,75263602079690012673384598),(1710,1612358493171146790),(1711,1582191373794258791636246970105860),(1712,227053111009305),(1713,170979561619478),(1714,1139531664621740180),(1715,1531274456545304595),(1716,106179065807071620372715647736749119029252),(1717,10330613552982870097937),(1718,262472608284849956899566780422),(1719,3984960620922673668137),(1720,13135613051088650141716),(1721,196819494158374),(1722,1612345296145539113),(1723,34156139261161302376448008),(1724,30830265051100522454581254),(1725,1720444884832100455),(1726,137455463710854),(1727,139100905775148),(1728,95668787273831),(1729,4685981958109330366512),(1730,1914161240856166448),(1731,123314344747336099095494722),(1732,1080995317913796785),(1733,16711688375),(1734,101166412513425),(1735,1121523314097307816),(1736,136901815623861),(1737,1720444884228038715),(1738,210015244525627),(1739,12544222866021097381913),(1740,1878051627853185044),(1741,3468357198620704030740),(1742,15385021453372368330777),(1743,1008892082800304153),(1744,9076626847213796245656),(1745,49187115527853026433592443554419122184),(1746,1603340847548833833),(1747,1603411766048825385),(1748,2039991),(1749,2039862),(1750,8782892480497841726446253493133320),(1751,12433402761948549922820),(1752,3984938116670110089284),(1753,18611139252880031170941630281695674372),(1754,2271892346101135253292025345753104),(1755,11806208963692498034720),(1756,27917819952),(1757,119988322720105808019898372),(1758,153933305774087),(1759,139104127131760),(1760,16711688246),(1761,9076653868811559428119),(1762,1139548159443640477),(1763,4686022496006555140144),(1764,106115490046133),(1765,139101174423733),(1766,1657394489444884528),(1767,1531277205727518740),(1768,195720653922340),(1769,14093884496544566927454),(1770,1121523315909402808),(1771,101167217917973),(1772,13171191463953272438792),(1773,869290396399935622),(1774,572010483352559648),(1775,14610330273065281896514),(1776,65289410742128096308297865),(1777,1724939137335443526),(1778,9298028309594669809718),(1779,519972560624360835845756011787314062819334),(1780,1720444884227678255),(1781,572025880273657885),(1782,7951650389209365051927854758100998),(1783,1720444883153936415),(1784,1860086709849972795),(1785,210015244730447),(1786,1720444884831445023),(1787,572010482949873689),(1788,1139532212229275676),(1789,6004321182253595113821105285251080),(1790,10330604558978157584404),(1791,1441187618107891729),(1792,1441187617638129681),(1793,175926222905385),(1794,175926222774297),(1795,186922681524244),(1796,1531274456948449348),(1797,3791295481418417005295087090829540971006623764),(1798,9335173997121997349017),(1799,7971828805501675551770195547144212),(1800,1139534413400612990),(1801,544997681681211424),(1802,3448953),(1803,14905536726140376105006),(1804,1139514621720625180),(1805,175929444278313),(1806,66528037314601),(1807,1531270607986597908),(1808,67628086165540),(1809,202317723459632),(1810,74960485212607560323104916),(1811,869298094457921684),(1812,1333091880732483592),(1813,153933775577095),(1814,175928370536473),(1815,238050777505817),(1816,66526963572761),(1817,238050777505821),(1818,10920801276951391404057),(1819,1720444884831576111),(1820,66524815925289),(1821,1333091880732401669),(1822,175928370536477),(1823,4685936918815864070185),(1824,15237560105068705497138),(1825,195720317837347),(1826,846825342819697918683571273810),(1827,980472087565787576298069237766),(1828,544988886930268180),(1829,101553901382216658555822096),(1830,65968943047493840774076926791644233734),(1831,6346436628220253446184),(1832,66498742336053757865033852),(1833,508950193501503496),(1834,3791507817615253956627998588333557120564887568),(1835,170436516528135),(1836,136903694647398),(1837,186923151433795),(1838,76473782498593425981227052),(1839,14020088513050473889869),(1840,140204444491977),(1841,10330613560679854186504),(1842,959372835784401053),(1843,8264992624863697272860),(1844,8855288435223476666396),(1845,106115288703030),(1846,1878047776609304581),(1847,423385097908404249),(1848,462830544142487055252367311834356084015120),(1849,4612235519709703151657),(1850,386269332112014665571836854288),(1851,68725584339012),(1852,84627943648315082530856985),(1853,9187564039927376715936),(1854,13135613063734309331012),(1855,13135613063734309331017),(1856,25692699239097478362071048),(1857,7121271974301072072852),(1858,1603350193397669929),(1859,8892199939423304261792),(1860,4612235519711716933712),(1861,1720444884832075873),(1862,196271215165548),(1863,563017030207643689),(1864,9187564022332573196448),(1865,8892199942721302167709),(1866,886442146373812688432195690566),(1867,10920936392637465042952),(1868,7121294495048188510236),(1869,959369537115234457),(1870,463922443565064233),(1871,66524144779289),(1872,14499438109751106387972),(1873,508963386433052713),(1874,32039596730626463573786628),(1875,9076622342513851834518),(1876,8892344072205713907872),(1877,8117540287063797629128),(1878,463910897484873753),(1879,1013430876933709857),(1880,7969930299079226622021),(1881,102816686710957),(1882,136903694753975),(1883,187473980850212),(1884,1121499123700572329),(1885,3023169),(1886,1445717610041311280),(1887,175928370536479),(1888,1135009372893569078),(1889,7859258841836089974932),(1890,1603350193733214249),(1891,7969952807730373927046),(1892,76473782453572829649191112),(1893,89464679944441726964629529),(1894,1139548159779446972),(1895,1121531562246447257),(1896,197367840686102),(1897,10330613560679719968788),(1898,1148557009912217778),(1899,3991987215282628121530924177302627107003826180),(1900,1121531562246709432),(1901,37782068178780597851987990),(1902,13171304057792448725017),(1903,3984938123267985260612),(1904,2810197),(1905,423388948212531220),(1906,7121289990348245041297),(1907,76473782476090827786043592),(1908,12654930345463244161065),(1909,1441205211434975257),(1910,1585336894333091920),(1911,6287740115727451741438544965664772),(1912,136905708183753),(1913,136904701550793),(1914,139102919499964),(1915,1657386792661680173),(1916,111225344864155832655814697),(1917,136905707937961),(1918,1148555360442638431),(1919,5172633493308537641615927313563680),(1920,136905707823257),(1921,1724931987959316505),(1922,170982581739542),(1923,572010483352281110),(1924,1860047126156558406),(1925,1540401503171698713),(1926,9335038908376978964628),(1927,3394583760616230035526),(1928,6936804533563976556697),(1929,1477255999693332550),(1930,2576170576490284032236265043787782),(1931,1441214007527989280),(1932,119695462409371970223448070),(1933,14094708658023879335974),(1934,188022797279302),(1935,8117540287063797440665),(1936,65288783480752204265234568),(1937,1582216129874555527191914881269764),(1938,12987016787982039982112),(1939,33249260510085931900264473),(1940,106115154485421),(1941,572025879401078816),(1942,7969822186288816775177),(1943,136903694672025),(1944,17613609697087759711067297850243203076),(1945,210565000568940),(1946,229256698241132),(1947,9298280528214353739878),(1948,12987070831177568067609),(1949,292751569643028488),(1950,4686035998008270135321),(1951,1582191373794627758048966672064521),(1952,1121531561441304760),(1953,14021128846213328371780),(1954,136904701305001),(1955,195721325019204),(1956,463917495762599956),(1957,69827377766485),(1958,1148554808674230453),(1959,1441205211434917905),(1960,1950085029682266148),(1961,29058670640),(1962,980563363679120083354257047618),(1963,4686036004055852359716),(1964,208915598680155),(1965,1148554809278111897),(1966,1860056473280585831),(1967,572025879736934448),(1968,973114565064546966433114931204),(1969,8302007727799416561821),(1970,982944339723124794798035222532),(1971,10330559500991047294984),(1972,118780098020886115820675078),(1973,7971680246349215079729945590693894),(1974,136904701427878),(1975,103366240133141),(1976,12618036863913096044569),(1977,4686022494353596137494),(1978,170159296017521807157260203128828180086788),(1979,188021186387990),(1980,38387896215203361088258056),(1981,75264524615074624495222936),(1982,15973802119),(1983,12987070831177568526368),(1984,106390084249006641368277017),(1985,1121502422235496621),(1986,17114816570),(1987,837764097080401978),(1988,140204444491989),(1989,208915598762029),(1990,15385147566806989971524),(1991,3375225),(1992,170432557146137),(1993,5172611207969905655086658834776198),(1994,1148555360108077215),(1995,1711563579860025412),(1996,77077913200374232416256134),(1997,1085473625216458918),(1998,65288783480748355504734344),(1999,65288746528717261757423752),(2000,136901748301977),(2001,544961945942671396),(2002,208915598770227),(2003,66527701655588),(2004,195720318181444),(2005,13135613063733839429652),(2006,25502392427),(2007,959366238379024541),(2008,69827176636510),(2009,1531292598487195668),(2010,9298010296295671955500),(2011,84628386370172851560062996),(2012,905329640322965649),(2013,210565000568877),(2014,103915996815404),(2015,828761848849604756),(2016,1878069769794969629),(2017,1720477324317548641),(2018,1603350194404778020),(2019,9408965512754818982063),(2020,7121289991998519304368),(2021,101166882300039),(2022,990910679573217414),(2023,15053106174029839581250),(2024,8486367059600433004593),(2025,12544925518279790469140),(2026,1139515171880214682),(2027,4685981958109330366505),(2028,4612235504316674449433),(2029,846820507928148242157301145628),(2030,1121520015763841193),(2031,16711614590),(2032,208919692550252),(2033,1085484072389091504),(2034,1720444884832018479),(2035,1711437685778685997),(2036,563017031214751780),(2037,9408668240540568248489),(2038,1107986675685277831),(2039,196271215050844),(2040,77078245480485829914345663),(2041,9408965512754617909466),(2042,2924887),(2043,77076142290422958602297478),(2044,1544801748974714930),(2045,3800344563597367943203),(2046,126456656478375),(2047,563017030543188009),(2048,9076626847213796245663),(2049,495231632537538483588623163417),(2050,1720563082667499590),(2051,3800412125288359821337),(2052,196819494182950),(2053,229256563884124),(2054,12148170810),(2055,572019281996030025),(2056,136904298897534),(2057,1531270608053674004),(2058,4685909890619016626201),(2059,16712130686),(2060,65288783480757152201777297),(2061,463910897484898329),(2062,1139548159443689653),(2063,208915598770259),(2064,84631744164045148257460246),(2065,1139548160450330797),(2066,1121532109049372820),(2067,227056063922214),(2068,65288783350116474090496036),(2069,7969822186296534376471),(2070,76473671628931068318072905),(2071,2176963516271096414228),(2072,1400686560898859058),(2073,4501446951832281038873),(2074,1112518866104737967),(2075,99516339626008),(2076,99516339626068),(2077,139104126631980),(2078,16711876807),(2079,12148170806),(2080,16711876734),(2081,136904298537113),(2082,15237582618667923202089),(2083,102816485318677),(2084,74356059205296692592320662),(2085,544994935452311593),(2086,563017029335097364),(2087,572024229395660832),(2088,572025878662881309),(2089,63140905975317496875534738511374712838),(2090,208915598680141),(2091,117110539198621),(2092,9187564022333042925728),(2093,4612235508165166833709),(2094,75264524615074624495427752),(2095,136904298733721),(2096,75566755957381139312214060),(2097,103366643851412),(2098,13540261456164526620678),(2099,103366240927802),(2100,10330613552982870114321),(2101,13135613063733839470612),(2102,132507124736176),(2103,1878047776609345541),(2104,846779546632364180),(2105,139104999809212),(2106,136904701288617),(2107,9187293795358203912340),(2108,1603350194404491300),(2109,14094393462680584183930),(2110,210015244755041),(2111,1080962877890240561),(2112,227057674985569),(2113,139102516633757),(2114,544992185465511972),(2115,519972560441762195708086559295683961159686),(2116,9187491972986214842504),(2117,13134644792562733621253),(2118,572025876515258413),(2119,37782916796572980434305056),(2120,136904298930375),(2121,1396146123604959251),(2122,1121502422705283250),(2123,8117414157133011845148),(2124,572025879401078832),(2125,2398342472200047796249),(2126,17614096554156082120668578286408024070),(2127,139100905971740),(2128,144294678971646624732516993322805295824902),(2129,106115422920873),(2130,1878060425154306121),(2131,572025880273756189),(2132,1396172513025007638),(2133,1697925785170124873),(2134,1697925785505669193),(2135,1121523315305259161),(2136,1139513522411446420),(2137,846779546430840985),(2138,846777347407552660),(2139,900789752046608481),(2140,117108257234972),(2141,100617461899412),(2142,14124629646585805067005501169647878150),(2143,4169459600602197000224),(2144,1711436586065584219),(2145,74355948497810652570828952),(2146,869295895300251801),(2147,3579091724402445123609),(2148,115465033918162785513750550),(2149,1139548160517480635),(2150,119857371897885),(2151,1711436586065731629),(2152,421963096293697819982762478461981328277508),(2153,1711436585125912605),(2154,1711436585461456925),(2155,1603340847549161549),(2156,52178243294709244506054344116218904602),(2157,1540287703718445129),(2158,139103053717532),(2159,941353488532947089),(2160,187474987810884),(2161,20771398479258414525869332807241187356),(2162,9224480051020600803506),(2163,140203773485158),(2164,1121505171081592934),(2165,16845856894),(2166,104465954168967),(2167,68010268698602295073677446),(2168,1148553159004086455),(2169,208922041360443),(2170,128657491853509),(2171,121510330073116),(2172,9408947465916823945366),(2173,623976790610642107784422154281),(2174,1121520014555685017),(2175,905319193217540233),(2176,1148557009711120574),(2177,139104060137645),(2178,175929444278319),(2179,869290396399902854),(2180,1085497266528592017),(2181,812168457568843949980946464772),(2183,4686035998008269864989),(2184,572010483352559645),(2185,7822176161817625894952),(2186,76168968166219540813561921),(2188,972888031773270150),(2190,12986944728738600329247),(2191,139104396091436),(2192,86321931657300),(2193,13423386765),(2194,69827109331003),(2195,9298275998224702251048),(2196,7969822186296669536391),(2197,810742499047383081),(2198,69827377963105),(2199,14094447481683300024417),(2200,4464548950738714566685),(2201,14094150227615218933788),(2202,22951927815),(2203,227057674756163),(2204,1540300898059329606),(2205,119686534126683053747314694),(2206,186926976639049),(2207,1603338097897578532),(2208,175932330221633),(2209,792338753787517688032287793193),(2210,37782732329132242936193065),(2211,1441187617906696224),(2214,18611443550928946813727391438361403431),(2215,53171067135856878346886160816244195334),(2217,4237314471934369254640686395097267745790869510),(2218,136903761535060),(2219,12654930352060515270697),(2220,544988885588189201),(2222,102816485187732),(2225,1139511872942481556),(2226,136901547163750),(2227,284378992048635479809870439436870605564267391369854982),(2231,209461327536169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2294276,get4 s2294276 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2294276 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x634589865115a5 0x107c4d54ad389f6 0x1676304859c883f 0x296c67d8c6b1f61) (w 0x31ae33e868f10ce 0x443633f84af10b5 0x418a88bc3491329 0x36544ba911b8692)) (q (w 0x262c33e885b15a2 0x3944ac80c701ca 0x14fc40a5149883e 0x22644af89650cfa) (w 0x446e063911a902b 0x450406385ad10b1 0x219c5688a5b2236 0x443440a867d10b6))) (q (q (w 0x3948a4841f0212 0x20fc22d8702902b 0x110e22186150f96 0x110a22dc81513b1) (w 0x1b5c2b082570b32 0x204416c8a330962 0x1a6453687ef15a2 0x219432986510d2e)) (q (w 0x14fc33e8fb110b6 0x116e22d8b3c8887 0x43ec40ad12d1319 0x265475f916690b3) (w 0x23244eb89fb1d36 0x1e5c54585ad12a6 0x41f4443887f14b6 0x21644c58a2512de)))) (q (q (q (w 0x107c072845b224e 0xcd40b6833888b7 0x2584063818a82db 0x78c29f8ac28317) (w 0x199c70689608673 0x252447c4859997e 0x25266ca9111110e 0x31c189835f05a5)) (q (w 0x21644a4911111f6 0x107c084818b132a 0x454a0c5cb3d08b6 0x2a2c1c98ebf1c06) (w 0x2166443887f14b6 0x496092840b0451 0x227c4ac83131d8d 0x78c56189948817))) (q (q (w 0x25c479b853f0e6e 0x24ec857894e9293 0x38409243398672 0x7745be83290656) (w 0x1d1c3bc87970f3e 0x14fc39288871586 0xad444c89651f86 0x3afc143833920ee)) (q (w 0x3e844ca8e030726 0x1a3c06281330b5a 0x39420f840b1292 0x496084845b0316) (w 0x252409290810f45 0x116c08480e50816 0x41c2092c18b083e 0xc4c4ca8339a286))))) (q (q (q (q (w 0x25c448a9111018e 0x2df481583948f3f 0xce444389950f2e 0x23ec063831320fa) (w 0x411219cc79f1c7a 0x2b4483e8f370a7e 0x49420583390f46 0x116c20f810901ca)) (q (w 0x5d46ad41258316 0x26545be839501a6 0x296c3cb891b0e6e 0x116c084907d110e) (w 0x49448e818b126e 0x414447b410981ca 0x4940c589370212 0xf642da41099356))) (q (q (w 0x220c092c7d50f86 0x4244e6418b910a 0xa242ec90988213 0xa0c5ad89c48673) (w 0x333c1c9440b8bba 0x112422386d6883f 0x16d61878f1088b7 0x1cde1b080c30e59)) (q (w 0x1b5c5f3859905b1 0x29b429f87bb2272 0x19f442d8ad10fde 0x1eee57788188f3f) (w 0x158a32dc7eb0cb5 0x23e0ca8399011e 0xf6412b8aeb0281 0x28cc89c86d7032a)))) (q (q (q (w 0x1fbc29f84430f3e 0x2b4422d8a6d003a 0x44720a0c67d10b6 0x50478d479f8a86) (w 0x216c5688a6d0a7e 0xec459f41418cfa 0x1cdc48241418282 0x27640a084fb1293)) (q (w 0x26520a0c0e50212 0x5044b049fba222 0x50645d89ab13fe 0x4cc26587f322c9) (w 0x27fe0618cda8fe7 0x2414569c53f15a5 0x42418d896113fe 0x2bcc7ed49ff8282))) (q (q (w 0x177422f8bd495d7 0x44e41ec916495df 0xd3c7e188850faa 0x2baa5adc8fb12c6) (w 0xd2489988850faa 0xc6c2658b5b06c2 0x27fc08481411796 0xc6c56987f2910b)) (q (w 0x50418d88850d16 0x50645d89ab0212 0xb4c3f9c0c31209 0x1f9c5908496910b) (w 0x3ae44b049ff9036 0x5047a5800495a7 0x27fe4ff88728283 0x458a0a0c1411175)))))) (q (q (q (q (q (w 0x2412575c0c5061e 0xc3c8588aeb13f6 0x25840a080c70212 0x205640a898a95d7) (w 0x221c5618a5b083d 0x2454547912f134a 0x289429f8443031a 0xc3c4ed88cd13fa)) (q (w 0x107c63589d8883f 0x2c04576441f902a 0x2584063830f083e 0x50408480e515d6) (w 0x122c78640e59356 0x39607289cc8283 0xf6a20fc5e51e55 0x3944ef44438f72))) (q (q (w 0x20565868c2681cb 0x3afc7c590a10725 0x2bae84e83929587 0x2baa586c0c31f7d) (w 0x14ec36a4aeb9d7e 0x3944714b218d32 0x2f2e6cf839496b7 0x127a5eac5431345)) (q (w 0x1f0c3a04c6b8796 0x32fe2428aac8e83 0x4282667c02d01f5 0x11643034d5b9f16) (w 0x1b4c5ea86d48c0f 0x383638d87e097ab 0x387c1f28469007e 0x127c2b180fb0112)))) (q (q (q (w 0xafc17d82cc807f 0x2d441ea8de09e1b 0xafc17d8ade9bc3 0xd8481b8cda95bf) (w 0x3c6e81b88d29e23 0x2d2407d800d007d 0x1c1434b8610807f 0x11a43ed87d90fee)) (q (w 0x2d2671b8a3e8c23 0x38de1db83b10b25 0x18461f28bd50c21 0x2f5615f82f71735) (w 0xb32003c0071e45 0x25ca79bc2bf05ee 0x3c416f4fa19d42 0x387c1d886109f7f))) (q (q (w 0x116c07d849f1942 0x2b4452c873f1c56 0x2dd43d187a50f4e 0x296465046118ac6) (w 0x1e7c589880d1c3f 0x118407d479f8a86 0x1e9c3d5873f1022 0x20361448b3c88c3)) (q (w 0x64c6b58287198d 0x331e6c8897a9627 0x37b27e1c0cd20c5 0x116c4b98fa10ca6) (w 0x64c3cf86109fb7 0x1fea308c7ab1022 0x64c6ee479f83e6 0x1842815c9951bbb))))) (q (q (q (q (w 0x2e40c98e3d08c2 0x2b44899446189f6 0xd240c983950f46 0x418e230904586c2) (w 0x3cfa705ce0b1941 0x27fc35b4f3f83c2 0x41de64d88d293ff 0x3f6a667c0bb199d)) (q (w 0x2f9a7edc28704ea 0x40546ac8abf957e 0x94c7b950158a7e 0x3acc4a24f7384a2) (w 0x42064ee849e9d67 0x427616c8659092d 0x23cc1a384611229 0x3941608abb0596))) (q (q (w 0x42867a5838f0d9e 0x2d6e1c786cf16b5 0x13a400b81450379 0x2bc7168b130c22) (w 0x3942478d911606 0x6f67a5838f0d9e 0xb4c0578c4f12f5 0x18468508b5b037a)) (q (w 0xcac06b8e4d0e91 0xd7415a8b7d12aa 0x276c48a898d1fb6 0x1dcc3cc8a6d0d36) (w 0x1e8c5688def0f4e 0x333c5ba90451c5a 0x1eac39f88111c56 0x6f43088e2d0f4e)))) (q (q (q (w 0x3d2c5ad819308c2 0x234a0ded0a1132a 0x23cc46a8f112222 0x1184831800488c3) (w 0x6f41c786cf01ca 0x11867a590a1132a 0x1984308ca751679 0x6f60de84610596)) (q (w 0x25ea230cd990e79 0x2d6c0de82fb202a 0x25845ad8e3113b2 0x2b4443e41bd939a) (w 0x63c392474994da 0x2c4e1a48fb490fb 0x36925adc67518d9 0x17745b04b758afa))) (q (q (w 0x41dc46b4b6183a6 0x31b627886ba989f 0x393656d9091100d 0x123c16790370199) (w 0x9a43254f11857e 0x120486d4fb59026 0xecc1db859a9fb7 0x41163f982cea02b)) (q (w 0x251a831c5e31a89 0x41de4838b8f161a 0x2ccc42d8f5d1441 0x27b426380470cf2) (w 0x34ca850c59707be 0x2aa46bd4d338312 0x176474690789af7 0x26045584e8d878a))))))) (q (q (q (q (q (q (w 0x4e424b49818a0e 0x201e40387faa0f3 0x204a50cd0fd1431 0x40042d382691b1a) (w 0x19d40f982ef05d6 0x35120f9c2bf1432 0x327455642ef8a06 0x2866411857d1ae6)) (q (w 0x210a64ec2831ded 0x35ce64e85dd214a 0x3636439881b1529 0x2d42800cb8f0bca) (w 0x113651e8047089a 0x12725a8c4811301 0x44ec60a4fa99f52 0x2f405a80030df2))) (q (q (w 0x163432a8581093a 0x21cc74687e71036 0x17641e28ab10a0e 0x1f9c40d8faa982b) (w 0x17641e286b910e6 0x43ee16780af214b 0x192c32685ed0c55 0x446e5ce83d4a1fb)) (q (w 0x3d2546ca8d1561 0x5648a74b7196e2 0x263288ece03072a 0x24dc5108a1b18ea) (w 0x37cc5728e22a24f 0xcc01c824095cb 0x388e06f90a88483 0x44ce3d1912f94da)))) (q (q (q (w 0x29b485480ef1929 0x13c424186bb10da 0x1e5c3e18a3a992b 0x16cc36988871106) (w 0x70435d8503160e 0x5f464a912f10da 0x44cc70183951c02 0x17640e048878d1e)) (q (w 0x56414687549477 0x33c41c983950c1a 0x21e45688a5b0da6 0x2cf264ac68f10da) (w 0xbec4b051338672 0xec41db858ca273 0x450e00e889ca283 0x452619481c503d5))) (q (q (w 0x1f2a8a5c6310725 0xcac3698cf109b6 0x29b43cc8ad110d2 0x164a8a8c2b50d1e) (w 0xf340ea86150b72 0x1c947d086d3107e 0x29b4568881b0e06 0x21cc0be818f04ea)) (q (w 0x1ae4795909910da 0x44cc4ea45938d1e 0x44ce58689548b73 0x368a2dcc5b90009) (w 0x25ca6d1c73f0ee6 0xf14231858d0cae 0x1e945af87a314da 0x118c5718972a2a7))))) (q (q (q (q (w 0xe41e283ed0c5e 0x38ec3e087a314da 0xa241c987a70ee6 0x2b8e7148dfa88c7) (w 0x23626fdc17d1c8d 0x38a63378a61187a 0x2c5a723c3c516a1 0x236c4ac8b178992)) (q (w 0x5660ac8754a2b7 0x391e4be8e4711f9 0x167a8afcc411a7d 0xf0405a882316f2) (w 0x2d44826886d078e 0x167a1e0c3d91562 0x1e8c53688231472 0x3a742a283c1223a))) (q (q (w 0x239c47281e307b2 0x6f42aa88ed1112 0x456c58b8f7b0d1e 0x25840de83df14c2) (w 0x38a48af43c18b72 0xf060de83c10cda 0x61405c8b711561 0x2c5e80d897a878f)) (q (w 0x73410587770ec1 0xbc437c81dd056e 0x174c05980bb0f9a 0x37c2c98e810bc6) (w 0x23044fb89cf130e 0xe41e28e77162e 0x221a2c9c4810d1e 0x27844be89bf1162)))) (q (q (q (w 0x35d22c9c59313ce 0x18b42c9476195ba 0x164e1e085b91b52 0x221e262903d1ef5) (w 0x3b40de85b90b26 0x95c3e543c18782 0x16e63808fce8b27 0x2d462f185d30261)) (q (w 0x1e5c4408d3705bd 0x457a5b8c7f9157a 0x258433681bd14c2 0x16cc17743c18782) (w 0x33c43698fe50116 0xe4c1ca81c11a5e 0x2af452d8a8b1102 0x1a3c7b887f90fe2))) (q (q (w 0xb7c15b81ea85df 0x1bfc5368769191e 0x2e3c7b9828110da 0x2af606f868f211a) (w 0x2de63c888811a49 0x30f21e0c3c11679 0x348473d4c3d8cde 0xfd41fe810b07aa)) (q (w 0x40f423884c51946 0x34860c78a3e8217 0x12692cdd71e91 0x406c50d43c18782) (w 0x375e71481bc9a6f 0x25b44ac8c7512d5 0x2f225cccb990626 0x39ee47d8e298a4e)))))) (q (q (q (q (q (w 0x2e643368ecf12c1 0x2e666eb81bd11c6 0xd8e29383630d99 0x9ec0e98c551835) (w 0xd7c49e4c1b8afa 0x1204814902d03a6 0x25644be83131d9e 0x34926ebcc3d0992)) (q (w 0x24ec1898ecf0cc2 0x734010804e9a4b 0x35d44db82550b6e 0x2a542c88a6f076a) (w 0x1d7403087c30652 0x1e3c3c9879b16be 0x265434d82b516b2 0x306c69285f32206))) (q (q (w 0x78c0de83c50afa 0xad488b86c6809f 0x74c6b788150b96 0xd7c4a345b784f6) (w 0x3b3c32e85b720c2 0x1acc6eb804f12c6 0x3cb4107404f837a 0x296c3bb82db0722)) (q (w 0x1f8c3f682b514da 0x13a41a48497132a 0x306e18986c50d8e 0x1fac1c89079188d) (w 0x1654410881f14b6 0x9ec0e98c1b0b96 0x397260dc481078a 0x243c60d894f06be)))) (q (q (q (w 0x3b3c330865d150a 0x25ac4f389870626 0x2bf461e862d009e 0x238c1e081bd0992) (w 0xf6456e404f9732 0x36ba542c96d190e 0x108423580b30b02 0x2d342c88595031e)) (q (w 0x2084837839107da 0x1dc43d387c70fda 0x74c4358da31b5a 0x1f1e1e2803904f6) (w 0xfa41d9846322a5 0x1e9c83787c107da 0xa241c98e530f4a 0x3162231c3c50072))) (q (q (w 0x118473c4add9856 0x1b2448884e90172 0x118635383491c52 0x1e9c5ac8db71ae1) (w 0x1cfc5368a5916be 0x2e473c873b0e7a 0x315c4354b4d830a 0x172c81d827b03a6)) (q (w 0x149c1b08b998d9a 0x11844ca8b4d1222 0xf1401c81bd08c6 0x13c6d589610782) (w 0x38a45eb44619382 0x311a231c3490582 0x306e73c873d14b2 0xbec3e34c578172))))) (q (q (q (q (w 0x240c44688f90cde 0xd841af8c5711fa 0x1f1e3168cc70aaa 0x9ec43587110edd) (w 0x2e62388c0391c32 0x2d3438889050a4e 0xad401c862d078a 0x3b423189950f8e)) (q (w 0x6f41e08961091e 0x13e02784611382 0x11864888fd7121d 0x41fc49d8b611cb1) (w 0x1c461a4834d12da 0x17ec2e282c102d9 0x25844d788e28f8f 0xf47068466935f))) (q (q (w 0x18f40298423169b 0x1f440288245041e 0x1e9c3d4877f0ee6 0x9ec2ee85ad0f4a) (w 0x205450b4b9983a6 0x281c4c4866d056a 0x74c5cc88ef187a 0x118240ac27b0aaa)) (q (w 0xd9440a88d3215e 0xd964ca838f046a 0x281c7eb866d129d 0x20561af88d712a2) (w 0x2e664b68fd71cb1 0x26541b083651029 0x20565878a0686cb 0x20544774b0f91da)))) (q (q (q (w 0x2e641b28b0f1fae 0x26542628afd07c2 0xf040de804f135e 0xd94085888686cb) (w 0x6f402784c5091e 0x1c447e189608217 0x57419543659c52 0x18f421186570482)) (q (w 0x1b541228da5041e 0x1dfc5af87730fa2 0x1ea4306879915a2 0x371c3d187a50f4e) (w 0x17742d68ae51182 0x74c13d869b1fae 0x31cc53089888483 0xbec4c44423830a))) (q (q (w 0x19742e586871ade 0x149c1b08dc50d9a 0x90450b842308c2 0x90613d81bd0aaa) (w 0x38ec6e681c51e61 0x2fa41958b5916fa 0x1e643b987d11956 0x1e9c3d482b514da)) (q (w 0x23044e789870f46 0x1a6c1448fd70726 0x1e3c240875c8847 0x26242be82b5184e) (w 0x90458c8423142e 0x6f42628afd1732 0x123c1b289950d36 0x131408580ed110e)))))))) (q (q (q (q (q (q (q (w 0x2cf41e081bd009e 0x23bc34790fa809f 0x42e26488f311ca 0x1764120c2832131) (w 0x23cc47788d706cb 0x2ac42ec8d8c8783 0x18246b989550d1e 0x118684c8a1a8847)) (q (w 0x108c48a900111f1 0x1c461418f5e8847 0x108e21189ed128e 0x286c7e885d908c1) (w 0x108e1c784230ebb 0x27a450b900112a1 0x2a3c66a84231442 0x3ae4188810b0782))) (q (q (w 0x1c44476410b8582 0x375447988ef11ae 0x3ae408584c5089a 0x23ca085c311091e) (w 0x176400243c18e8a 0x364c43f8b5f152a 0x27b403290768847 0x13c18883c10846)) (q (w 0x364c43f8a8b0d36 0xf04262844c8847 0x364c43f8a8b0846 0x1a6c02781bd091e) (w 0x23946f48c148847 0x21b464a8dd515a2 0x238447383c111da 0x6f42aa88f31112)))) (q (q (q (w 0x1a6c027831103fa 0x9e460a8c948783 0x273c2ec84610382 0x279c50d89f71182) (w 0xf04264844d19aa 0x7f40de8555091e 0x108c34d804f0622 0x3f9451f83928783)) (q (w 0x2b4452d818902f2 0x141c43688791526 0x2544586891100ca 0x33544f48a172002) (w 0x27e447784c9089a 0x1a6c1e08a21118a 0x6f4247810b132a 0x196027831103fa))) (q (q (w 0xc440028ae71d65 0x9044a3410b8c12 0xc4434785d921f6 0x90600282c11d72) (w 0x42c1208dd50eb9 0x42e75c8311071e 0x21fc54587450009 0x9064ca869b1b26)) (q (w 0xf1485280f307d9 0x76c5ac898681e7 0x13146ea821715b6 0x18cc13680f31382) (w 0x1f043698393072a 0x21cc5368ad114b6 0x6f43a2886d10f2 0x265434d804f0622))))) (q (q (q (q (w 0xad45bc8c8e8783 0x393466a898d2122 0x9041e08a1b0cda 0x1a6c0278311037a) (w 0x13c0de810b132a 0x1b4a032c9d500ca 0x1a3c0e0886d15a2 0x2362085c6090bb2)) (q (w 0x6f44b58cd50992 0x2362120c0050216 0x90602782410636 0x3cc4b58dd512c5) (w 0x1b4c1c983950c66 0x21cc5688a5b0f82 0x6f40e0886d10f2 0x90408585d90d1e))) (q (q (w 0x25646bc8a368783 0x5f407987ef1132 0xe543068633051a 0x296c3e086d30726) (w 0x21b443c887315a2 0x42c2ec868f0382 0x108e0be887c81e7 0x13c1e0830501e5)) (q (w 0x131456d40f38482 0x19407989708483 0x313a032c06512da 0x12041e290011302) (w 0x328c33088ed11ca 0x410c1888a7520ea 0x13c82188d90d1e 0x339c50c40f3837a)))) (q (q (q (w 0x13a1e0c3d90fde 0xbbc4b14461970e 0x257c0798c410c67 0x6f40278a751132) (w 0x6f426286328e23 0x3f8a319c89912be 0x11c41fa8b330426 0x123c1ef82ef12c6)) (q (w 0x22644af8597037a 0x29d4388895885df 0x24f2388c461009e 0x25f472390011936) (w 0x400c4e0475d8d1e 0x410c1888ca30eba 0x1d76079804f037a 0x13c31982ef0d15))) (q (q (w 0x1c44330875d12b2 0xbbe03280f308c2 0x18ce5308f4512d5 0x179455e817d1e55) (w 0x1c4464d894e8e23 0x261c2408fd9121e 0x41d433089f71182 0x13c0fe831114ea)) (q (w 0x3482388c0f30d1e 0x1a3c1c983951ee6 0x3eb428185928ebb 0x2a2c68582df0da6) (w 0x1e8c3d28a6d15a2 0x152455e868f0eba 0xf145b88d590a8a 0x31044b183dd01be)))))) (q (q (q (q (q (w 0x3cc347862d03fa 0x25644b2889912be 0x18cc388896b0cda 0x19417781bd009e) (w 0x296489e82ce80cb 0x26344f68f710fe2 0x298465186611436 0x25c41888a7520ea)) (q (w 0x13c032904311e6 0x410c4714065837a 0x3b42079c1bd009e 0x2a14643849b01e2) (w 0xf6424083c512da 0x126e5be899485df 0x3dc43fc87971576 0xbbc188897b01be))) (q (q (w 0x251a177c461009e 0x2e6c2c9c7d1193a 0x40cc36982b31106 0x1e4c75c85928e23) (w 0x194c34d8c8f132a 0x25f44f486090e22 0x25842be83111946 0x6f423082ef0902)) (q (w 0xd845df42ef809e 0x25ec15a903288c3 0x40b41a489950d36 0x2e1c2be8a750902) (w 0x2e473d4593809e 0x29645be8c47132a 0x3dc43fc87f10f2e 0x2e1c2c9895901be)))) (q (q (q (w 0x40722c9c1bd009e 0x2df4694899509d2 0x1cec39e8a6d14b2 0x241c0c280b901ea) (w 0x19744be846101be 0x2e1c58a8a75098a 0xfd432e911a8e23 0x258c26284711882)) (q (w 0xbbc1ef85930e22 0x13c247859701e6 0x279a079c1bd00ca 0xbbe18890751946) (w 0x25ac2c9c4c515f9 0x311a177c2ef12c6 0x1c460c280b9156e 0x261c23080df121e))) (q (q (w 0x29d483a865d11da 0xbbc4b08b872086 0x6f4032804f01e6 0x1962f99102809f) (w 0x3ce28185e30d6d 0x3e2177c04f13b1 0x1944705475d9b86 0x1b5430687fc8fe3)) (q (w 0x1a643f848158da6 0x19d43fd47f18d2e 0x1b3c1c781f290fb 0x29220f9c30f037a) (w 0x19ec4338a5b2296 0x19ec42d8ad10da6 0x34c681487f8d1e 0x1d960c787649107))))) (q (q (q (q (w 0xbba473c60117fd 0x21fe00289d510fe 0x23b60c280b901e9 0x3bc4c0cea105b5) (w 0x26be1ca91050846 0x205250cc18514d1 0x258240ac6d51bfa 0xa241064a3795c2)) (q (w 0x2a1600d801f1122 0x235a547c5271209 0x29aa46bc8d917aa 0x195424e4a6b8692) (w 0x21fc51b88e2893b 0x2a4e1418134946f 0x1255bd0912079 0x1a9c8654abd8be6))) (q (q (w 0x2b9618590c495c3 0x188a573c3510fa5 0x19cc87c46238ce2 0x2dc63359100961f) (w 0x25825bcc51f1399 0x3f7482e4bbf8186 0x30f633990f0982b 0x1b22560c6611581)) (q (w 0x1141834c4f8d42 0xc1e0108d78808b 0x25d8c3031761 0x1a742e0400183fa) (w 0xbc61db82f08b83 0x1132003c081000d 0xbf403e40818996 0x113634787f080fb)))) (q (q (q (w 0x27223f8c45b210d 0x19cc5d84c578d42 0x17062e885c09763 0x1f2003c01b000d) (w 0x9fc5b0407d8cea 0x2d861388d5a8ba3 0xe541c9808b02b1 0xbe415f8b9a82b3)) (q (w 0xa0c48c907f190f 0x18b443f862d0512 0x325647182ef026a 0x13c4a98bd512dd) (w 0x21fc1c98283192a 0x239c83d49538c5a 0x2f544ad869b0da6 0xa0c316887f128a))) (q (q (w 0x254c33d885b15a2 0x32543168a370726 0x364c0f9896e91cf 0x2b44565867d132a) (w 0x325447387a30f4e 0x238c316804f146e 0x239e1878eb283e7 0x1fc428283cb167d)) (q (w 0x29b400e895f0a8a 0x435a3f8c67b10b6 0x1b5c61a864f0c62 0x2d7c00e87f10daa) (w 0x19ec42d885d14da 0x20344bd88e712be 0x2aa41418279051a 0xe540bc89d911c6))))))) (q (q (q (q (q (q (w 0x18c60f9804f0726 0x1fc61e585db1f51 0x5740ad8be705b5 0x10920adcad114da) (w 0x2b44536860d03c2 0x2b2c33e82ee884b 0x25ea318c6310f4e 0x387417741f383e6)) (q (w 0x1a6c8a48b58901b 0x44ec3b48d93056a 0x1e64568801d08b6 0x7cc1778f8f14da) (w 0xe548828995101a 0x18c617787ad0c62 0x55c6fa865305b5 0x239e34c89b082af))) (q (q (w 0x246a4a9c6311209 0x1fea4d8c34f2166 0x143472d45af8b5e 0x26c416085b48a1b) (w 0x238c406834f12c2 0x16d6316887f12a6 0x1d524a9c80d1679 0xe4c1ca828d02ae)) (q (w 0x2b4422d8a6d003a 0x18c44ec867b10b6 0x6f40f9804f0aaa 0x1d5c6e688e683e7) (w 0x65c4c986d30c6e 0x9e46f48f170c1a 0x116c0f9806300d2 0x216c4318ad10fa2)))) (q (q (q (w 0x18c42da89d90cf6 0x1a602781bd0aaa 0x244c49a873712dd 0x2b2c33e804f11e2) (w 0x18c440680690f4e 0xfda034c62d10fe 0x18b443f41f3a1fe 0x16d60c28904851b)) (q (w 0x29b45688c05191d 0x1cde3c688ec8c63 0x3b4247813317ad 0xa341a482c100d2) (w 0x1e3617b8b5a8eaf 0xa34359844d1029 0x296438781bd0aaa 0x216c568845b10ba))) (q (q (w 0x19f44338a5b0eca 0x1c3c6de8e0700d2 0x19f442e8a5910ce 0x1d5c52a876580d2) (w 0xbbc14682c10692 0xbbc50c80688eaf 0x20565168e18901b 0x37c243fcf3712f5)) (q (w 0x21fa473c9930d36 0x2b4422d8a6d135e 0x205479b88e70176 0x1d94057886714b6) (w 0x1d5c1468953101a 0xbbc034867d10b6 0x2bc40a8f372286 0x296c40689530eca))))) (q (q (q (q (w 0x19f442d886714da 0xe6a034c28d05de 0xa360c28ac51c9e 0x25823abc04f12dd) (w 0x1db441f406980d2 0x8400f859e8ecb 0x1db66f580048043 0x1db4406c2bf2089)) (q (w 0x207435d48159e22 0x1d3241fc57d0b22 0x12ec58c474d8856 0x244e1af8b5490ff) (w 0x3b62177c2ef1175 0x10d24a9c0c71602 0x9ec846496f8cce 0x238c4a982ee935f))) (q (q (w 0x238c367838f0212 0xf9431e410983fa 0x1dcc3e88595041e 0x1e943d387a916be) (w 0x10d24a9c5dd03a6 0x224c76349b1808e 0x28dc8128688946f 0xbbc08480c70986)) (q (w 0x238a084c9d911c6 0x40c461342ef8626 0xbbc4ec4a378afa 0x132407241098212) (w 0x197c32e8ec885df 0x42608489609553 0x1a1a177c2ef1e5d 0x2aa628f8ca31552)))) (q (q (q (w 0x1dc21b1c5f306c5 0x17ce2ec8ecb1e6a 0x2c0c0578add01f5 0xb7a565c109030a) (w 0x37c53686311a6a 0x2c062f28f5695bb 0x3de24a1c5e51285 0x40e41694bd781be)) (q (w 0x1b4c29d8b50980b 0x216479e8f2b18b6 0x16e242cc1930d1e 0x3cf479580d70a76) (w 0x259a2dcc1931e76 0x13c45d4b51809e 0x3e40ef8dba986b 0x296c38790091e32))) (q (q (w 0xf2443688791046 0xe4347883f1a5e 0x35146784c95830a 0x208c568859b0c1e) (w 0x82c0ef80dc9937 0x1cec3b780b701f2 0xa1c64a85091936 0x15f40c28c5b04ea)) (q (w 0x12c206ec3d90072 0x142a39dc4d7090e 0x208c39d859b0c1e 0x61479d476f8fde) (w 0x12ec89c8688992b 0x1d047154c9b8cde 0x6142be80dd0042 0x112441389f48e83)))))) (q (q (q (q (q (w 0x272c280883e9957 0x32ac34787410762 0x20fe1ae8c788e83 0x31e2663c53f1e79) (w 0x243473382bf05f6 0x1d04673ccc712d2 0x241a3a0c68f1ffe 0xbec29f8cd1107e)) (q (w 0x258c4a389e5057e 0x1a3c7ff8c9b0e82 0x296c6db90088e83 0x20fe43688791046) (w 0x3ba437c80d90969 0x162c2f187cd1d4a 0x20fc35c8fad09ea 0xf640e681d5030a))) (q (q (w 0x5d403583ea9937 0xf64439883f0f82 0xfa43b787bc80d7 0x1ae435d858b0bc6) (w 0x326c47d852100d6 0x22644af896507b2 0x155425d868905f6 0x19bc2be868f091e)) (q (w 0x272c64d406b8072 0x61441f8bd1117a 0x339c65581090d1e 0x1d043478fff00d6) (w 0x2792035c109186a 0x3b641a2890713f6 0xafc17d8d911f5e 0x19bc0358963128e)))) (q (q (q (w 0x1ae3478fff186a 0xfae60c8a630729 0x25fc4bc889d01b9 0x3760c2803907d6) (w 0x1a3c80d889d1935 0x3c9c4bf40dd81ba 0x25e21f5c449088e 0xe41d983b10ec2)) (q (w 0x261425d8f628e83 0x24f447e8cc706ba 0x1d0406e901b12b2 0x1a3c7ff857d07d6) (w 0x418c67840dd8212 0x3eb43a0ce011c06 0x2a2c3d188810d72 0x42a43c78a6d0f22))) (q (q (w 0x26fc458897d01be 0x1a3c61a806b01ba 0x12ec57e406b8212 0x25a429f911481bb) (w 0xe4565896b01ba 0x2c0a3b0c1090266 0x331c733476f8192 0x1f060848c79135e)) (q (w 0x2c0c41fc0c91209 0x1ac61a876112c2 0x259606f8c948ec3 0x25944c249fb930e) (w 0xe44fd80dd20a2 0x5d41ae815093f7 0x26bc79d9123129e 0x32429080df095a))))) (q (q (q (q (w 0x3744b5890f130e 0x5464fd80390976 0x27dc4e788591419 0x7f46c748599182) (w 0x17ce01c85f310b2 0x21664bc8bd71395 0x27dc50685b9130d 0x7540e68d8f1182)) (q (w 0xf740a888590be6 0x1d8401c81fd0d1e 0x5460358109186a 0x279482887c1120d) (w 0x30d417d82bf01ba 0x454466589948b73 0x1e8c2f185d30192 0x41447168f2b120e))) (q (q (w 0x251c06e89e50326 0x16e44be8339135e 0x5444f38963137e 0x1ae61a810900d6) (w 0x54643f8b871235 0x2f2a2dcd051141d 0x17ce5c7887914b6 0x25345d0802b1595)) (q (w 0x4cc084892f0be6 0x42c2dc905105f6 0x16e482889688b73 0x331c3b7890c8b73) (w 0x17cc66389688be7 0x54608481510b72 0x5443fd8f451679 0x151a0a8c06b186a)))) (q (q (q (w 0xbc01a87a30fde 0x178c2e981e503ce 0x3cac7568f3b072a 0x2474017c0df07b2) (w 0x15f41f588911246 0x257c01789588a8f 0x151c34583111132 0x3382017c57d07d6)) (q (w 0x11fc1df84530a6e 0x2bec256857b0aea 0x23dc1ec80c90a42 0xfae25d8b150976) (w 0x3aa4341865f1d55 0xfac4b688fb0a42 0x42c0178175030a 0x2c544b1402f8976))) (q (q (w 0xbe25d802f124e 0xfae0848cc71399 0x25a42a3c0df1e0d 0xbc1f545b992b2) (w 0x374498402f8212 0x1d8625d8b148be7 0x17cc3b080dd12d5 0x1dbe663892e8ec3)) (q (w 0x30d4017876107d5 0x3f32017c15100d6 0x5461de806b8a42 0x241c486803917ad) (w 0x80c16f476191fa 0x1f065eb8f05218e 0x54644d84bb02a1 0x316a42ccf77191d))))))))) (q (q (q (q (q (q (q (q (w 0xbc00248c184f6 0x251e3378682805f 0x216653687ef10b1 0x23ea18ec31d0d15) (w 0x5461ca818502a2 0x11aa42cc0df10b1 0x27624a7c7050fb2 0x74c460402f805e)) (q (w 0x33c426d90e29183 0x3eb40e08d2f18b2 0x2a2c3d188810656 0x1e3c53687910f36) (w 0x175c3a149cf8d1e 0x10ac28549f78bd2 0x27ee15f8fae8857 0x260a507c52b0955))) (q (q (w 0x3b42314a63970e 0x2b2c2678afc9597 0x260c4f1901b1406 0x3b456f804f125a) (w 0x1c247924adf96a2 0x37c29f8f051e16 0x1f1c6df8b790326 0x41cc36386c90a2e)) (q (w 0x2b7c6c8897b2106 0x431a384c6a70692 0x27a44f282890a7e 0x36444bd8709124e) (w 0x1a9c1a48adf1d9a 0x37c13d8cc88e13 0x2cf481d89c10072 0x18b465486c71b3e)))) (q (q (q (w 0x3b346c8897b0e12 0x2b7c24786a70692 0x13c502470992c2 0x2b7e02789e28f8f) (w 0x11ea5e5c04f1401 0x15c4609842f013a 0x3ec29b80af0aea 0x1e9c568873f0daa)) (q (w 0x147c25d83990f46 0x27601c82890b6a 0x2744c489651221 0x27643f80390d36) (w 0x12ec230866315f5 0x23dc4e8891c8b6b 0x304c23783d292cb 0x3ec29b80af0ae2))) (q (q (w 0x1e9c568873f0daa 0x3ee28f84bb0f46 0x3ec4e8cc591209 0x406c48740fb8d36) (w 0x61407d4bd191fa 0xe404e80dd17a2 0x30d42da887f12ca 0xd842968d64813b)) (q (w 0x37c4c240fb8192 0x29843b091111e76 0x1d8601c869b1b3e 0x3c344bd8bd71399) (w 0xe43b083610192 0x377449747618d36 0x27661a809d0ec2 0x16d44be909b120d))))) (q (q (q (q (w 0x3c0c6ca476190fe 0x21fe144876113ca 0x147c3b08ba71611 0xbec15f8c7a8ec3) (w 0x37dc888897d120e 0x21fc4f4876113ca 0x258461a809d124e 0xbc0848709132a)) (q (w 0x261413d909a813b 0x24b2384c90d129a 0x1a44ea4761809e 0x118462c890a90ff) (w 0x29d442c865d0f46 0x13c50183d914c6 0xbc084907515be 0x133c58a4461813a))) (q (q (w 0x259604e810901da 0x25924f2d03919b5 0x2aa2230cb5108c2 0x1b224b2c3110976) (w 0x298e1a490b10946 0x26544e68df712f5 0x2e1c53a865d14c6 0x11844b28311162a)) (q (w 0x298e084802f013a 0x220436a8eaf0729 0x1a6c53687910f46 0x19747734aa9911e) (w 0xbc25d86830cbe 0x2e1c2dc402f88c2 0x298c04e8109005e 0x2761ec8858805f)))) (q (q (q (w 0x3c2a017c02f13b1 0x11867828c8f157e 0x298e337804f1305 0xd1c20f81851215) (w 0x4240278a0912ce 0xd1c1a288f8957f 0x23ec1a5893a95bf 0x13c4a5434b95be)) (q (w 0x1d5c4b34b09868a 0x2d423abcabf1612 0x221a3abc7570692 0x1d1255fcca30622) (w 0x2814584c7a51516 0x1a6c0278c591412 0xd741b2894a962b 0x13c504890b140a))) (q (q (w 0x4240768abf162a 0x2d443ab8995005e 0xa0c6c18a02962b 0x13c4a58afd140a) (w 0x2d4455f8b1506be 0x4240768757132a 0x42223abc02f098a 0x16540158453077e)) (q (w 0x17740e988c10c7a 0x2a2c5af8fe7126e 0xe6c3d487d10f4a 0x18c2460c02f0506) (w 0x2e3c4c68a1b0c12 0x230418882411baa 0xe6c3d187a51516 0x2306084802f0506)))))) (q (q (q (q (q (w 0x2afc460841f1441 0x107e08480ed005e 0x2c4c4a885d91e55 0xbc55f8185083e) (w 0x107e1a2810901da 0x2b7c48a83651221 0xbc55f8347083e 0x16521b2c10901da)) (q (w 0x3f9c49b85dd03a6 0xe4c3d28b5f1516 0x26bc499441f8506 0xefc51e841f1442) (w 0x32457d8cbd0cbe 0x13141c7823506ce 0x424076802f157e 0x2c2462c436786ca))) (q (q (w 0x246220fc69b0212 0xe4a460c8f706ba 0x230456fc2891612 0x2c2220fc69b083e) (w 0x42c48748c18d36 0x197c57d88c118b2 0x107c1888a3d1baa 0x107e01784c50212)) (q (w 0x24dc4c682892135 0x286c3368a3d1632 0x31643d18ad11b26 0x107c4aa835d122a) (w 0x2654084802f098a 0x1c8a20fc36706ca 0xf3c2c881cd0452 0x285c7f2857d016e)))) (q (q (q (w 0x274c34d802f07c2 0x2b443cc8185118a 0x1cfc3d28b5f0f46 0x24cc0848c590f4e) (w 0x2c643a489888e47 0x230634d84c50cda 0x1c8c120888f1311 0x1f343be87b11182)) (q (w 0x13d42f187430de6 0x29b45458fad0d72 0x39a462c87a30f4a 0x107c51089d313f2) (w 0xd944ca869b06ce 0x3b40178abf091e 0x296c0a843658212 0x1a3c084874510f2))) (q (q (w 0x18c4436415192e2 0x192c2e586010382 0x90410989590c9a 0x328c4438ab707fa) (w 0x3b40a8896d08e2 0x25c401784c50212 0xd963ab836502a3 0xd9e7eb8e4f1b05)) (q (w 0x261c7e8909b121d 0x31ca1b3c38f06ce 0x26244888951030a 0x26541b38a171266) (w 0x16d41a4835f157e 0x42407689651632 0xbc1b28ef3098a 0x3aec14643678eae))))) (q (q (q (q (w 0xd3c53588fb193a 0x246c5cc8995069a 0x29aa1a6c62d0212 0x18c44ca8841193a) (w 0xd3412089591552 0x147c26281090c12 0xd94779836712d6 0x2bd2120c757005e)) (q (w 0x11432f8ba3028a 0x221c55b8c411656 0xd9c120896d08e2 0xe3c3ab83650a3e) (w 0xbc262810901da 0x9060278a08828b 0x252c828835d1215 0x13c500892d1286))) (q (q (w 0x5145a882410d1e 0x273c5be434d8212 0x25341a28995056a 0x27d44c280df135e) (w 0x23e21b2c1091396 0xd14347894320a2 0x1dbc1b2902b068e 0x12fc2478b190212)) (q (w 0xd960178145069a 0x37744ca90510695 0x246c4b489430212 0x514084868f06ca) (w 0xd9e2a3898c86cb 0xd944b88a131632 0xbc0a2834d097e 0x11d4024434d8212)))) (q (q (q (w 0x5141f5404987f6 0x12fc56d836686cb 0xd341b28a130482 0xd360a2802f0212) (w 0x2f2c5a883492055 0xd961a681450212 0xd941f5c4bf128d 0x1c244974365805e)) (q (w 0xd7c1b089951bba 0xd340a281090692 0x51408483650b72 0x107c59b8a00883f) (w 0x37740a2804f005e 0x4241a68349132a 0x51408483650b72 0x99407487c8828b))) (q (q (w 0x19bc15f8da100f2 0x5146c8434d85f6 0x13c19c892c86cb 0xbc0768abf0f8e) (w 0x14fc3e0441f8212 0x260c06f841f1796 0x1a3c1b2804f125a 0x2752120c1090482)) (q (w 0x42c49943658672 0x2afc89383651262 0x3b401781451b22 0x13d48a643658212) (w 0x29b43188a8b05be 0x1e8c3d285e30ba6 0x37c0c283951e56 0x107c7b18910883f))))))) (q (q (q (q (q (q (w 0x51419c89d31312 0x3b40178abf097e 0x117219cc5970212 0x152437f87cd0bb6) (w 0x2f9c15c86f90a8a 0x323c3028e3b056e 0x18c421287730fa2 0x1e9c3d48a6d15a2)) (q (w 0x263414483930f46 0x27f44ed88cd1442 0x3b40178abf0672 0x364412085f30212) (w 0xce61b28597028a 0x13a41b2c3bd1f99 0x107e0c9853f10de 0x1a3c0848985113e))) (q (q (w 0x3eb43a081c088bb 0x1e4454587a31102 0x2834854878f14da 0x37c2a388bd1396) (w 0x4243b7810908ba 0x11741b38a1288bb 0x415c47e43678212 0xce458c836688bb)) (q (w 0x3bcc0178241097e 0x2d44120c02f0482 0xce412081508673 0x226c20f896882a3) (w 0xbc34784bf0212 0x140a8824116a2 0x31d4531868282a3 0x221c3b087c71406)))) (q (q (q (w 0x2bf4027810901da 0x43d2120c02f098a 0x1a9419cc4a507a2 0x147c76686630d46) (w 0xbc1208367898a 0x252a120c151028a 0x9ec35387c716aa 0x37dc86389950512)) (q (w 0x364402789830a7e 0x9040a28bcb16a2 0x13e08481510ec2 0x1b245bc854712f5) (w 0x5140178ef10cba 0x3644084804f02a2 0xfac0274151828a 0x3b40a8831d005e))) (q (q (w 0x13c25f838f0212 0x36445a8404f805e 0x19bc1828f41028a 0x28f20a8c02f009e) (w 0x1182120c3111456 0x51412043058a7e 0xc7601784bf009e 0xc744b5810b0009)) (q (w 0x1ac5bb410b986a 0x170c31585fd04c6 0x84c1e8864d0c96 0x1141fa865f0046) (w 0x11c46518c411666 0x514367810b12da 0xbc25f83df009e 0x25c2022cc35063a))))) (q (q (q (q (w 0xc744b4806b998e 0x11661a8109008a 0x30d425f8241009d 0x1b22085c02f028a) (w 0x5444bd421396f2 0x5442dc81088483 0x51461a804506ce 0x25a2022c10b005e)) (q (w 0x12fc51e806b01ba 0x13c022866d186a 0xc12022c109005e 0x9044e6804f81be) (w 0x1140a283670212 0xbe4ec802f186a 0x35f2022c59905bd 0x3c2442d406b8cc6))) (q (q (w 0xbc17c881481bb 0x42e5238b8e8213 0xe3c07281bd11d1 0x1db401741458d9e) (w 0x258408488e282a3 0xa443ac81968213 0x90617c880c832f 0x44fa182c25302b1)) (q (w 0x2cfa18eca950476 0xd9e1e28c470272 0x327a1f5c02f14b2 0x131c238841f8a26) (w 0x5d41f589c11782 0x21741c9839504da 0x25821f5c86714b6 0x19f443f83eb0482)))) (q (q (q (w 0x238c084802f028a 0x9063478ab08213 0x453a1f5cea11ddd 0x116c701839502ae) (w 0x44340174461803a 0x15262788e088a8f 0x15544338a5b08c1 0x19ec42d8ad114da)) (q (w 0x5460a8897b005e 0x10242bf8a6f07d5 0x1b4392883d0c2a 0x1a4701839502f2) (w 0x2b4422d885d16be 0x744338a5b1366 0xbc33d885b14da 0x10042f5914087d7))) (q (q (w 0x78403688331dde 0xb6c16c8a6f02be 0x1b5c329864f0d2e 0x742a383eb0da6) (w 0x1a42d689b312f6 0x2d7c4338a5b14da 0x216c568845b10ba 0x544359802f0cf6)) (q (w 0x11844bd4151828a 0x29b45688a5b02a2 0x155433d885b10ce 0x25ea0a8c02f028a) (w 0xc7485043eb8212 0x12047508aac863b 0x18542bf8bef079a 0x163218ec9db063a)))))) (q (q (q (q (q (w 0x193c78a83cb0bce 0x102418e86d28813 0x5e40368725107a 0x34cc1c9839504e2) (w 0x2d7c4338a5b00d2 0x2b4422d8a6d003a 0x2a2c12089db10b6 0xc76017867b10ba)) (q (w 0x6240bc8739147d 0x116c00e8393072a 0x2a2c1208937063a 0x21745368ad114b6) (w 0x1a433d885b10ce 0xc141c94189805e 0x7422d8cf10da6 0x219c5368ad114b6))) (q (q (w 0x65a120c68f10b6 0x22c3698df504a6 0xbc120867c832f 0x29fc89942418aaa) (w 0x2b444b88157061e 0x23344fe885b14da 0x219c52d8395122a 0x155412089370cfa)) (q (w 0x238c0a28189005e 0x6261f5810902a2 0x2f02120c3670729 0xe541368175083e) (w 0x296412043058726 0x19ec433885d14b6 0xc1218ec02f0483 0x27043d68471098e)))) (q (q (q (w 0x238c0178145063a 0x29fa0c4c87f0312 0x2b4452d839502ae 0x116c42d886714da) (w 0x216c5368ad1003a 0xbc0a285550cf6 0x1d52182c18907d6 0x65c0ab865319de)) (q (w 0x116c1c983950116 0x29b45688a5b003a 0x19ec034885b10ce 0xbc0a28555060a) (w 0x6241f5810902a2 0x23ec1b1893a8213 0x42608488ba828b 0x8ba0a2c14512d9))) (q (q (w 0x3dd42c641518d5e 0x6262a482f10b22 0x2b2a0cbca19005d 0x512117c1bd091e) (w 0x6f40348235032e 0x38a44824305845e 0x8bc895802e863b 0x8be117891b060a)) (q (w 0xe540ba8a8f1ca1 0x8bc35980ed18b2 0x219c52d81bd091e 0x1b52117c02f0cfa) (w 0xc72182c44d0ffa 0x26221b3c1bd032e 0x2bc0778f3716fa 0xd843698253060a))))) (q (q (q (q (w 0x23144d089110d36 0x217452c8a6d13a6 0x216c568845b0d66 0x24121f5c08b0cfa) (w 0x1a6c5a4436386c6 0x116c1b1893f112a 0x116c703830486c7 0xaec1128be88813)) (q (w 0x11361b08f36883f 0x260420f88ff12ea 0x118605d80af1ed2 0x118420084070a19) (w 0x108c3eb840901de 0x217452c879914da 0xd8c138845b0d66 0x22c0be855507d6))) (q (q (w 0x216c56881fd072a 0x65c1c98069037a 0x219c52d8367045e 0x11321b1c02f0cfa) (w 0x36f4446889d015e 0x29b40cb8363003a 0x19f4433870f10b6 0x42f2117c22f005e)) (q (w 0x22c1298305083e 0x1b4c44c895f028a 0x381422d8393072a 0x8bc0cb895b0d36) (w 0x155403486b306ce 0x216c5688799037a 0x217452c886714b6 0x16420a2c02f0cfa)))) (q (q (q (w 0x514002419785e2 0x37cc34789fc845f 0x39d4057915c860b 0x140c12985b31caa) (w 0x33ec0e086d309e2 0x2a2c52c870f0d1e 0x2b440a2830510ba 0x6141c9808b10b6)) (q (w 0x219c52d839502fa 0x514002802f0cfa 0x22a43c5436392c2 0x45c78a3f0522) (w 0x13c428182530b66 0x33ec0e086d309d2 0x1a424780ed0d1e 0x514182885d1516))) (q (q (w 0x22c1b1885b15a2 0xe540be81750726 0xbc33e886714b6 0x1a4c6364069845e) (w 0x8be28185de828b 0xa461e386511db5 0x2e22182c5e90d7d 0x405c344436394aa)) (q (w 0x97e2e3825e86cf 0xc121e3d0171af9 0xd1c48243058a06 0x10065e8890687d7) (w 0x37fa203c2c11af9 0x173c1178b0710ae 0x217452d8a8b028a 0x34c133440990ce)))))))) (q (q (q (q (q (q (w 0x14dc2a789171026 0x3c72133c6730dd6 0x1e343fd444d888a 0x1a44ef445b857e) (w 0x15dc310819c88c3 0x3d44410450d8dda 0x24722a3cec503a6 0xa6c7c945b5963e)) (q (w 0x21522dcc54f0db6 0x15dc6a681b908a2 0x43ba286c6ed0a1a 0x1434238890509a6) (w 0x1ae427485cb0b72 0x21741488a8b0d76 0xbb47f5867d01a6 0x123c1c780ed05ee))) (q (q (w 0x352c33b868d0cba 0x1022148c66500d2 0x1ddc54289291246 0x3b847ed440990ce) (w 0x111c226450d988e 0x16e66cc885c889b 0x72e0e581df0b09 0x12622c2c1d3040d)) (q (w 0xf644f645df8906 0x17ce1b08e108bd7 0x189a2fece7912f9 0x4392131c5c704c6) (w 0x171e83986c70b86 0x138637486c909c2 0x18162f8852f1729 0x327230ac23519ed)))) (q (q (q (w 0x11942b14631908a 0x1b6e05c8e488d07 0x1c2633f8a4320d5 0xc16182814516c1) (w 0x186c872852509b9 0x194c65244dd8dce 0x14960c98a91072a 0x111423e82511011)) (q (w 0x37c42c8d5905be 0x25ec3f7913514da 0x5140be818f0326 0x296c54583950726) (w 0x19f442d886710ba 0x383a391c06913b2 0x71c23e88031ed2 0x71e26d815d0b7e))) (q (q (w 0x35f226dc7230009 0x16fe15f86730d5a 0x1c8e15f82f72185 0x1aa436e8a4b1249) (w 0x674541851509ba 0x1b761c2867317f2 0x1d067f682f71125 0x1b7615f86730dba)) (q (w 0x1d56340817514cd 0x2cf23a0c2bf0e81 0xafc13380710e46 0x2cf2133c6730e82) (w 0x99e07682670522 0x1b742a686df0919 0x19cc15f848f04ce 0xa4656788f684cf))))) (q (q (q (q (w 0x275413c8acf0811 0x5f41c9829104ce 0x19f44338a5b072a 0x1a544cc8b0684cf) (w 0x1afc72d84270d22 0x42748b3f0d76 0x1fbc89a8a59091e 0x2174545814510b6)) (q (w 0x352c2df42798cfa 0x99c13a827906fe 0xe4c15f806901da 0xe540c7817d02ea) (w 0x273433e886714b6 0x99e26d89d91c62 0x9e626e85151505 0x2732133c2670009))) (q (q (w 0x2a4c4ea42919c62 0x2664182893e8813 0x3bc68143059326 0x9c45b08e550766) (w 0x5f40a291351f16 0x140c4a2844d031e 0x5f418286950d76 0x2a2c89a83950726)) (q (w 0x1fbc52d870f14b2 0x19f442d886710ba 0x24141ae834713b2 0x323a077c267000a) (w 0x1e945368a8b1f4a 0xa0c2f083930f46 0x1a480b861084cf 0xcac89a81c6860b)))) (q (q (q (w 0x1e6c52c87d50652 0x1e3c3ca8447076e 0xad416d8e6f2066 0x29d20e3c48101be) (w 0x3ba246c069202e 0x1a540e34305860a 0x34fa26dc995038f 0xd8c3d244dd9cc2)) (q (w 0x26541c982c1068e 0x26244c28bdf0512 0x145605d8d5e86c7 0x9e22dfd01b0ff5) (w 0x1bac3108bcf033a 0x1f546ac85370dce 0x22cc4f390a90f2a 0x37c35682c10b7e))) (q (q (w 0x25ec2aa806909b6 0x3b455b8abf19c6 0x27520cec069202e 0x29b43d182799c36) (w 0x136e06f87fb2152 0xecc07b82b90a29 0x1cfc64782df089a 0x1e9c53687ef10b2)) (q (w 0x5f40c782790f46 0xe413cc0df1e76 0x21647d08442889b 0x1e8c016803314da) (w 0x27844588e1b04f2 0x165c22689e9137e 0x9e60ce84db0b26 0x3f6c25a815f08f9)))))) (q (q (q (q (w 0x261c730897d07b2 0x1bf440285550902 0x5144bf89790b9e 0x1fbc54584dd045e) (w 0x262470d87a30f4a 0x1a4077819d04f2 0x26da0cec30503fa 0x356429b86e70c02)) (q (w 0x1e4c3ca87c30faa 0x1a480b8a0d2152 0x4b213cc6ad01be 0x2f3c5b7809309be) (w 0x1b9c374864b0aa2 0x338c7ca84cf07de 0xd1c13c8afd0c3a 0x71c45f89950d5a))) (q (q (w 0x405c24780ed0a4a 0x392c2d1412d80d2 0x2f3c4c3807f03be 0x1b9c37586010c3a) (w 0x294c37985370fb2 0x2ec2138f810ac6 0x342c4088d670d7e 0x208c52c8a8b1712)) (q (w 0x3b043d187a50f56 0x1a3432786910d26 0x64c27c8a91072a 0x22744bf889f130a) (w 0x405c316812d12f2 0x1ab4203412d80d2 0x14940e388bf132a 0x4b41b18069202e)))) (q (q (q (w 0x4b618280ef033a 0x2adc55f8ce30801 0x108c667419d81da 0x7843e687f70df2) (w 0x8bc0a282b9056e 0x1cfc64782df0b9e 0x1e943d38a6d1516 0x6744888e1b0f46)) (q (w 0x23f406f8525121a 0x4b4481888d1212 0x7e2096c30501de 0x2984096419d869a) (w 0x34dc4f640ef81de 0x3b455b8abf19c6 0x12096c937131a 0x73437a40ef81de))) (q (w 0x8be718896883f3 0x258213cc80508f9 0x338c3fd40ef81de 0xd363398efa860b) (w 0x1a407785f31209 0xafc17b82ce86c7 0x803 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,163421384845592134983488684036),(2,2064508),(3,23576857594766550171230217),(5,1333091880732508165),(11,66498742336049359281422377),(14,20804198407),(16,196819494387719),(23,8523808833),(29,9740061028098951421956),(30,9740205143287027277828),(31,3925393985485653871756437195514511943075569684),(34,11437481281888174137366),(36,596752388641456837677311918232),(37,109961364504713),(38,534850550051423522048869318800),(39,69825498374169),(40,90673421170501635002310673),(48,15385134050510079746067),(50,139104395681965),(51,1333126515751460900),(52,69824693149721),(53,135254091645062),(54,14942214005766452543494),(61,9224218816401005355167),(62,69822587350208937536323718),(64,9187433422341425930393),(66,175926222659593),(67,1657386792527208457),(71,12987949033104771391505),(75,7121289990347640987785),(78,1860043275852242969),(79,132507124990097),(86,15237393441090730926099),(91,10330361346456203501573),(106,4464494889400304607251),(110,1697917539571220550),(113,1531277205324406804),(114,139653010686105),(116,10604445847),(117,12215107735),(119,9408974431431575175193),(121,1711436586065502285),(125,139102516584605),(127,210015244501051),(128,55617081717386495095152791),(129,109961968525449),(132,116556755902488),(133,69827377963053),(146,15829220501715585409062),(148,10404391531424638001170),(150,42374254149431299316361430879857246233),(152,277332120402588647808542720049),(154,8120705072),(158,6287740115727599337909132443385860),(160,1139531116745236628),(162,208915598630997),(168,8670816494189718904986),(170,96725650673923516201844767),(171,14094708658021261910047),(172,6490608786370943529358109058465798),(173,1860056468783620123),(176,15975303723791711158294),(181,119859250946199),(182,75565907353110007013261468),(189,1612345296346865705),(193,10330361344806667583505),(196,3969995450128375027600907176251991365756436484),(197,1724935288440561702),(203,7220760671683923733223743137300484),(204,1878068120326201379),(206,75264118597542821405974680),(214,869295895300423853),(222,123153825833025),(224,208915733127276),(227,38085775436271543822770201),(228,130869835760325128897200163),(229,15237474508084322050083),(232,999920077515260000),(236,12987016787981905403921),(244,10846928735012546469922),(245,10847144907794660253730),(246,10847144912193109418018),(249,534852968530387177594783252633),(250,69822587350213885338714246),(251,100067236446375),(252,118779396932022972971008004),(253,100067236438119),(256,6288240240178592523154040880807956),(265,1139548158973935712),(279,1008905280698195993),(281,477901681540660198305766285457),(288,544982289055490077),(302,9372031486712725946576),(303,131403183644839),(305,131957436235947),(307,4612194960923100028953),(313,1657386792661671981),(316,14757962765303624187934),(326,96720412005798554229776409),(327,1582186420220897410657437207363590),(328,123153423015961),(329,122105640140007374858846224),(331,1085464828586475654),(333,1085464828318040198),(342,1400671166863433753),(354,619044377214654560521313239220),(368,1396148323769171990),(372,855785096552431766),(375,1144051207436165273),(376,29924234800717893378031620),(386,140203907399782),(387,3763460089245669244944),(398,139103321939996),(401,614073272288864172512975716500),(406,1585320401322631191),(412,70730277996751719241498825),(421,103916398542876),(422,140204444147881),(433,77077322850464045346291737),(434,120960776315014),(435,136903694680190),(438,869299743993495686),(439,68009493651589786521206920),(446,9224218816401341014189),(465,58337570702943275355152518),(471,67),(476,1613958),(477,199),(478,1728646),(480,1022612828176856451694967013449),(483,1126036807986757758),(487,11953868503918762827780),(489,13691846853),(490,14228750533),(493,179227241021511),(494,1638599),(495,1884359),(501,103916399665180),(512,100617462030484),(514,12987079838376621506589),(516,131949516038189),(517,34155733455309678701813796),(518,14942340130748496445506),(519,1679494),(522,1794182),(523,1925254),(525,128657491853447),(527,1414200105942491171),(530,15237582624162864029737),(533,2211045119104011747347490360803356),(534,126941195970631135958433804),(538,972894631594885268),(542,8707858611021116997805),(544,207266465661022),(549,1080987070704001168),(551,139652943790238),(552,1076457628526428294),(555,485941997397821917650059541094018129641476),(557,855784546662424678),(558,7859155248598292545564),(560,139643681513497),(561,9335065927773974864024),(563,12396644407632368042000),(564,12396716465226405969936),(565,12396716473473078755344),(572,1008921229187940496),(573,1080978823225868432),(574,12913288357932669026334),(582,9187293793154348097561),(584,77078208348275562740187270),(585,1603328202158407701),(589,170436785004566),(590,12544231877068844466196),(599,1860056472005042217),(614,1585320401456996369),(624,77078356178969066445701298),(625,8154447273364238590130),(631,66527702040612),(634,208915598630941),(645,2150173130585465956269840052797468),(646,463922444370518036),(675,4612149915580306366502),(676,1531292598890307652),(677,13503584176538450182190),(680,123160269373598),(681,1144046262788374702),(706,1333091881000968230),(708,61146779985815408301875306058614030352),(718,15237582624166085640230),(720,4058747605464318885929),(726,175926222889001),(727,1108016363505762406),(730,9408960973966791852072),(731,626473224420313594604672098345),(732,1697907642758365204),(736,126941380505638513257439277),(739,76473782570679064679907506),(744,572019281995604009),(751,1531274456948449300),(757,1135017065582485575),(761,1139534412930850942),(764,138554573168812),(766,5679569920047442902537013427413017),(767,209465488916577),(770,1148557009375305885),(771,1260143205206608170497214324796108801478541316),(773,13577312601638340780073),(778,16040419373),(779,13503584177088541573166),(780,9187491964736656031880),(785,1148547113099509926),(787,1080995317913796782),(788,7),(789,1144045712696983726),(792,1891573973285085229),(793,136901479964774),(803,1085498366040080493),(813,1535794549719973938),(833,12987016787981905428497),(862,4612235516961729716292),(877,544988886930268185),(886,140203706269886),(887,62870636635070971071570060),(888,207996898847158477818741964804),(890,14499438098204019703812),(891,1926992330709070757955680631570436),(892,14647012050793696116740),(893,14794586003383372529668),(894,14794766178158820032578),(895,14610172612439680614406),(896,15089733908562725355524),(897,15089787958356128956422),(898,14351918195407746891782),(899,544982288719708180),(900,12544330965056739680276),(901,3088681),(902,2302073),(903,3547417),(904,3136275291039496085526),(907,3252489),(908,3318025),(909,3350793),(911,3219725),(912,10920675176161690656776),(914,14462598659850004201478),(915,126034132481866612198375459),(916,14794640053176776130566),(917,128451984121095870547787811),(918,846776247090618516),(919,381129212263185203158231723975436505612292),(920,128452353245149422426816524),(921,3252501),(923,25692071991265921446649878),(924,14094708658021262041135),(925,188022730219590),(927,3449113),(928,1107986125794893864),(929,15053020595190753755202),(930,208915598884977),(931,3219739),(932,124830667713696068486520887),(934,3501383072076983180706679829364910098244403218),(935,990906277969002591),(936,3547421),(937,128452869835063674763231274),(938,10805518401),(941,195720250761257),(942,5679683812952524867488520520015880),(943,1896082519909613618),(945,3481929),(946,3006759),(948,3252519),(953,3449129),(954,1107994371125469286),(955,3547433),(956,3219755),(959,3416365),(960,4612235483973226405900),(961,3547437),(962,869292046472691846),(963,3137913),(964,1396172513293557801),(971,3547447),(972,3383611),(975,100616656707686),(976,79),(982,2629753),(983,3187055),(985,3219781),(986,3252549),(987,3318085),(989,34155733486834876093431840),(993,3481959),(994,3514697),(997,277332120402588647808542720046),(998,14610298737421724516418),(999,1720444884832100459),(1000,3481969),(1001,869298094323605652),(1007,10884011393588184809488),(1010,4612231016110881415188),(1011,3449173),(1013,3514709),(1015,3383639),(1016,107606942240629460176576532),(1017,99516071190556),(1019,14499618272979467206722),(1021,1884262),(1023,7121285486748617646214),(1027,108863933456486),(1031,15495837047795760242773),(1032,3514721),(1033,95668115996806),(1036,12987016787981905764384),(1037,3449189),(1038,3121509),(1041,3383655),(1043,572017632728588361),(1044,990909030103941254),(1047,8117526766917590098068),(1048,1130522268021661844),(1050,4605269958905727660757503216924642522507034628),(1053,1112493574183149722),(1055,117110136283164),(1059,1860053723494629426),(1060,72845197015620544632070284),(1061,279807093454676733519435530269),(1063,4501469471480557748244),(1064,77077913200375880677007494),(1065,1697253593662491852804),(1067,517249969199395741771411336494911381028870),(1068,227053849206809),(1071,8892393589805610410105),(1072,9335174003719268614292),(1076,1396148323769245737),(1077,1333091881000968200),(1080,3791280509492611268153748137459308675190538244),(1085,1477227411921223688),(1086,16577388646),(1089,188026622484550),(1090,846777897163366428),(1095,170428262178841),(1105,837765198806908986),(1109,8855234388183685071007),(1111,10920801280799883427865),(1115,1585389670891225120),(1117,1736788),(1131,9334876752947775373336),(1137,1245208),(1139,1860088912900251715),(1141,94566120693801),(1142,10330559522981749661718),(1154,1277980),(1161,1139548160852926637),(1163,66526762410006),(1173,136902688120985),(1184,8892344075504718520480),(1186,1409068),(1188,1139510222869700636),(1191,2271867584580155762065474714730502),(1193,11843318642214821011497),(1195,120960574455942),(1200,180),(1207,972894630923624596),(1209,6287740115727451741438544630120452),(1213,1490998),(1216,118788399055730829789544452),(1226,1523770),(1229,121504424468539),(1233,2576145827663652890332513010057222),(1235,1477237307525857288),(1237,1572928),(1240,65289853518014216452341897),(1241,1441187617638162449),(1242,1396176911071592495),(1243,1612349146650828841),(1246,1134981331656056926),(1248,1638472),(1249,1441283826516303904),(1250,13134590733973237112868),(1252,1139548158973976733),(1254,1835104),(1256,175932329959449),(1258,1966192),(1260,2031736),(1262,103366442524693),(1263,2080894),(1266,9187325324954447355988),(1273,954858789118541908),(1275,123315045777652445849600045),(1277,959367338091978909),(1279,37783433354950489835864100),(1283,1121531561642467481),(1287,7859258844035113263252),(1288,6004246896784072951436411433779209),(1290,188021186142227),(1292,66524815794201),(1294,959367338091946137),(1297,1396148323769114649),(1300,1338772745269375909803418336673796),(1302,175929444278317),(1303,12987016787980898795549),(1304,1540401503171698710),(1305,1540401503373025311),(1306,13208377720165357772847),(1307,4501469469830417891369),(1308,170430946533414),(1309,208915733127281),(1311,2271823009066154195719340926566406),(1312,122610177753243),(1314,69827377963116),(1315,3121273),(1316,68727665008748),(1318,208915598770235),(1319,1139548160517480629),(1320,1139548160517644384),(1321,2150158270771006118228631549427716),(1322,103366241173525),(1323,864796144299327633),(1324,3416405),(1325,3547457),(1326,3481957),(1327,106180229023547274675281792488792834252806),(1328,16711606453),(1330,66526963572765),(1332,8120705056),(1334,3383607),(1335,1603335349118246917),(1336,31132238179531753806700576),(1337,2941285),(1339,828759099802067089),(1340,60453080175277036731432984),(1341,7121298999747328475305),(1342,3088695),(1343,6490608781232529090569229977190406),(1344,117110270763161),(1346,1333157856262234119),(1347,1148554808472903833),(1348,136903493345433),(1349,3416445),(1350,1445724208050642973),(1353,66528037314605),(1354,1603340847884705865),(1355,17114800312),(1356,1531332185201221714),(1357,136905708019893),(1358,136905708019881),(1359,1013416030708703366),(1360,37783433413482439839727661),(1361,66524815949856),(1362,1085473624947933318),(1363,12987070831177568092189),(1365,959370086871089309),(1366,1860053722890649650),(1367,136905708019865),(1369,3121467),(1370,4612235511464171552818),(1372,1855533629716447300),(1373,139100771778741),(1374,132507057365116),(1376,127005875396777),(1377,4237577169921632248848668246507116816924778502),(1378,11806425149668885504025),(1379,1585336894333091872),(1380,2941049),(1382,138005420974249),(1384,3383679),(1385,136901748433065),(1386,116010826244244),(1387,1139516820946329748),(1388,9335011874132884627609),(1390,15238051045258186645529),(1391,563017031214440489),(1392,139104060186811),(1393,732949363068065809792615391240),(1394,106115020071065),(1395,869294245496037524),(1396,196267188027424),(1397,53171270007002193323556708665327460358),(1398,1121531561441140889),(1399,13577312598339336282157),(1400,4612172457769041264672),(1401,16711999672),(1403,140204713017532),(1404,1139548158973935773),(1405,8302007727800892956829),(1406,16711999704),(1407,136905708282069),(1408,572025878729826340),(1409,136901480063124),(1410,16711614643),(1411,2150158270771006118235229424582662),(1413,9113650942499590938777),(1414,828761848849604761),(1415,1148520721598955670),(1416,136903694753973),(1419,819711761929543705),(1420,136903694672053),(1421,1085498366040219817),(1422,833265447134494760),(1423,140204444131497),(1424,210015244525659),(1425,833265447134036008),(1426,8892199939422498898056),(1427,8117540287062857916569),(1428,959370087072440473),(1430,3800443657084633423908),(1431,136903694753945),(1432,136903493427353),(1434,136903493492920),(1436,136902688047257),(1437,106115422945461),(1438,1376296),(1439,66526628192324),(1440,3407993),(1441,187473309761572),(1442,7121258459103539544200),(1443,106114751733872),(1445,72543814291110806080848008),(1446,237708971094869580593655521284),(1447,544988887400448032),(1449,990912329042010260),(1450,1139548160852983981),(1451,1139516820946329778),(1452,170428262178854),(1453,8523251547150365376681),(1454,4169401056556357099561),(1455,3416421),(1457,58337607600932823378354320),(1458,2576128492272046993798200480104454),(1459,101166412267655),(1460,869295345141883030),(1461,136905171460262),(1462,74355727132375418508853392),(1463,105015240040582),(1464,1148557009912447166),(1465,9224227823600461521050),(1466,1603340847884378153),(1468,139103053717600),(1469,118760745795718),(1470,170428262178838),(1471,195719982514212),(1472,1607853794636169308),(1473,2029367045683283148820),(1474,57430913249740898260172950),(1475,16711606441),(1477,208915598639163),(1478,486445390309695526),(1480,959366238378991769),(1481,2924665),(1482,140204713017564),(1483,1148557009375518910),(1485,1139511872942653613),(1486,139104999809221),(1487,9408668240540568117401),(1488,1085468676877262984),(1490,1139543211641413805),(1491,1139543211641315501),(1492,17114800344),(1493,1582191373794443236556237485244420),(1494,8892159402078050238600),(1495,1139543209493881005),(1496,9408663734191557648528),(1497,9076667381809868628118),(1498,106390084321065884673318929),(1499,1148524020670529670),(1500,1715941284600668219),(1501,88521223381088),(1502,66527366250532),(1503,10537345173),(1505,65289853292827638014066824),(1506,136902687924377),(1507,110512261243000),(1508,139102986395805),(1510,210015244730465),(1511,1148522920890466438),(1513,1414197357163503642),(1514,1139511323186798761),(1516,7047484995257253568648),(1517,208915598639155),(1518,37783433377468487972831305),(1520,4612100385331193708576),(1521,1076461477756739720),(1522,1148550410090700969),(1523,210015244501043),(1524,1414200105942532138),(1525,1477220814650114065),(1526,188022797279254),(1527,195720519704644),(1528,13577312604388260708369),(1529,13577312604388260847633),(1530,195720318345252),(1531,1720444884228038753),(1532,1148522920622030982),(1533,905324691983769753),(1534,1085478024068276377),(1535,130857387352233),(1536,4612149939770501816361),(1537,21476155457),(1538,846777897163399252),(1539,1148557009375551696),(1540,1139548159443738805),(1541,1148557009039663285),(1542,1139531116543770772),(1543,68727665008753),(1544,869299193029795985),(1546,9187564039926101622977),(1547,123616244075262640916799494),(1548,10920936392636995239944),(1549,25692367184202149270855700),(1550,1711563579860025380),(1551,170427993702407),(1552,25569009712),(1553,563009331411771440),(1554,563012080190840877),(1555,1396172513025081385),(1556,14021128846213328371748),(1557,2629913),(1558,3514649),(1559,4464440851152175808532),(1560,544953148775776276),(1561,128655344099495),(1563,10920688689159931633669),(1564,16980598910),(1565,1121531562246471833),(1566,140201826934967),(1567,10330505466592283009044),(1568,136905708282057),(1569,84628386370159656615223316),(1570,1531274456545697812),(1571,186922681573396),(1572,13135613051088314597396),(1573,1603343596663447593),(1574,12544222866020493402132),(1575,140204712886460),(1576,1603340846676647972),(1577,1121531560635834521),(1578,163284053950500),(1579,1148557007496159389),(1580,175926222757913),(1581,2398292924906760044552),(1582,3579051196402905620505),(1583,846776247694631065),(1584,1531305793096949842),(1585,66526628192276),(1586,139102248345788),(1587,16846364856),(1588,66527702081572),(1589,1531274456545730580),(1591,66524413354022),(1592,973128469445624129426561712164),(1595,139102986404027),(1598,7859159753297432559769),(1599,76472417272896590869577881),(1600,1121531561441042585),(1601,1121531561441239193),(1602,1612358493171146822),(1603,1139511323186798745),(1604,12986944727638283100185),(1605,209464213651524),(1606,1612345298024734758),(1607,170427993702425),(1608,4612194984565083340848),(1609,4612235519711582486576),(1611,4612235516961259495449),(1612,12101573072442572177416),(1615,72845935074565467380719792),(1616,1531291499445788692),(1619,2398342472200047820825),(1622,508963388446547988),(1623,209464213651492),(1624,563009333223645220),(1625,869295895300177948),(1626,4464621025928092917792),(1627,7969952814327645249689),(1628,116011094679700),(1629,12101501001654193168401),(1631,15237560097920403259411),(1632,1112510068736827588),(1633,136903694753961),(1634,3984960620922673635364),(1636,2398292919958219440136),(1637,102816485318804),(1638,292764215704551449),(1641,1711436584387567645),(1642,136904701575352),(1643,9334921800491069710505),(1644,16711614647),(1645,1121499673456353428),(1646,1139548160853246157),(1647,138001327235220),(1649,140203907670214),(1650,17114734823),(1652,3088753),(1653,7416419876731041923225),(1654,1261038133911388168),(1656,210015244755038),(1657,188022998655046),(1658,7416419876731041923217),(1659,16040427691),(1660,68727665008732),(1661,69827377963100),(1662,140203706343622),(1663,1148550411969757359),(1664,13577312604388260913200),(1665,188022193176598),(1666,68727597793372),(1667,68727597662253),(1668,1531291499445788740),(1670,1697925785170124868),(1671,208915598639149),(1672,68727597662267),(1673,1337631218984419376),(1674,96722035251743392795787329),(1675,869299743725060230),(1676,869292046204256390),(1677,118761216090247),(1678,13577312604387119833129),(1679,72844901921771207070580870),(1681,8744815141316982169778),(1683,846773498579877997),(1684,186923151433748),(1685,1148550411634475184),(1686,631417430230437543553942134918),(1688,208922041376893),(1692,114860497212371976095178772),(1693,229254349103124),(1694,1144019321196298385),(1695,1121523314231525544),(1696,89469587521550532156399652),(1697,1878051627853226020),(1698,314468810017930061360973086726),(1699,106115691405438),(1700,572025880273846364),(1703,563016480385048635),(1704,8892199938323523223592),(1705,195720318378052),(1706,544994934244581412),(1707,68727597793339),(1708,1540282755311919129),(1710,1612358493171146790),(1711,1582191373794258791636246970105860),(1712,227053111009305),(1713,170979561619478),(1715,1531274456545304595),(1716,106179065807071620372715647736749119029252),(1717,10330613552982870097937),(1718,262472608284849956899566780422),(1720,13135613051088650141716),(1723,34156139261161302376448008),(1725,572024231006445671),(1726,137455463710854),(1727,139100905775148),(1728,95668787273831),(1730,1914161240856166448),(1731,123314344747336099095494722),(1732,1080995317913796785),(1733,16711688375),(1735,1121523314097307816),(1736,136901815623861),(1739,12544222866021097381913),(1741,3468357198620704030740),(1742,15385021453372368330777),(1743,1008892082800304153),(1744,9076626847213796245656),(1746,1603340847548833833),(1747,1603411766048825385),(1748,2039991),(1751,12433402761948549922820),(1752,3984938116670110089284),(1753,18611139252880031170941630281695674372),(1754,2271892346101135253292025345753104),(1756,27917819952),(1758,153933305774087),(1759,139104127131760),(1760,16711688246),(1762,1139548159443640477),(1764,106115490046133),(1765,139101174423733),(1766,1657394489444884528),(1767,1531277205727518740),(1768,195720653922340),(1769,14093884496544566927454),(1772,13171191463953272438792),(1773,869290396399935622),(1775,14610330273065281896514),(1776,65289816597522066475122840),(1777,1724939137335443526),(1778,9298028309594669809718),(1779,519972560624360835845756011787314062819334),(1780,1720444884227678255),(1782,7951650389209365051927854758100998),(1783,1720444883153936415),(1784,1860086709849972795),(1786,1720444884831445023),(1787,572010482949873689),(1788,1139532212229275676),(1789,119686534126683053747281926),(1793,175926222905385),(1795,186922681524244),(1801,544997681681211424),(1802,3448953),(1803,14905536726140376105006),(1806,66528037314601),(1807,1878068670753316884),(1808,67628086165540),(1809,1396172513025007641),(1810,74960485212607560323104916),(1811,869298094457921684),(1813,153933775577095),(1814,175928370536473),(1815,238050777505817),(1816,66526963572761),(1817,238050777505821),(1818,10920801276951391404057),(1819,195720318050340),(1820,66524815925289),(1821,1333091880732401669),(1822,175928370536477),(1823,4685936918815864070185),(1824,15237560105068705497138),(1825,195720317837347),(1826,846825342819697918683571273810),(1828,544988886930268180),(1835,170436516528135),(1837,186923151433795),(1839,14020088513050473889869),(1840,140204444491977),(1841,10330613560679854186504),(1842,959372835784401053),(1845,106115288703030),(1846,1878047776609304581),(1848,462830544142487055252367311834356084015120),(1849,4612235519709703151657),(1850,386269332112014665571836854288),(1851,68725584339012),(1852,84627943648315082530856985),(1854,13135613063734309331012),(1855,13135613063734309331017),(1857,7121271974301072072852),(1858,1603350193397669929),(1859,8892199939423304261792),(1860,4612235519711716933712),(1861,1720444884832075873),(1862,4612235519710038925348),(1863,563017030207643689),(1864,9187564022332573196448),(1865,8892199942721302167709),(1866,886442146373812688432195690566),(1867,10920936392637465042952),(1868,7121294495048188510236),(1869,959369537115234457),(1870,463922443565064233),(1871,66524144779289),(1872,14499438109751106387972),(1873,508963386433052713),(1874,32039596730626463573786628),(1875,9076622342513851834518),(1880,7969930299079226622021),(1882,136903694753975),(1883,187473980850212),(1886,1445717610041311280),(1887,175928370536479),(1888,1135009372893569078),(1889,7859258841836089974932),(1890,1603350193733214249),(1892,76473782453572829649191112),(1894,1139548159779446972),(1897,10330613560679719968788),(1898,1148557009912217778),(1899,3991987215282628121530924177302627107003826180),(1900,1121531562246709432),(1901,37782068178780597851987990),(1902,13171304057792448725017),(1903,3984938123267985260612),(1905,423388948212531220),(1906,7121289990348245041297),(1909,1441205211434975257),(1910,1585336894333091920),(1912,136905708183753),(1913,136904701550793),(1914,139102919499964),(1915,1657386792661680173),(1916,111225344864155832655814697),(1918,1148555360442638431),(1919,5172633493308537641615927313563680),(1920,136905707823257),(1925,1540401503171698713),(1927,3394583760616230035526),(1929,1477255999693332550),(1933,815235105437220888),(1934,188022797279302),(1935,8117540287063797440665),(1936,65288783480752204265234568),(1937,1582216129874555527191914881269764),(1938,12987016787982039982112),(1939,33249260510085931900264473),(1940,106115154485421),(1945,210565000568940),(1948,12987070831177568067609),(1951,1582191373794627735529869023584265),(1952,1121531561441304760),(1953,14021128846213328371780),(1955,195721325019204),(1956,463917495762599956),(1957,69827377766485),(1958,1148554808674230453),(1959,1441205211434917905),(1961,29058670640),(1962,980563363679120083354257047618),(1964,208915598680155),(1965,1148554809278111897),(1966,1860056473280585831),(1967,572025879736934448),(1968,973114565064546966433114931204),(1970,982944339723124794798035222532),(1971,10330559500991047294984),(1973,7971680246349215079729945590693894),(1974,136904701427878),(1975,103366240133141),(1976,12618036863913096044569),(1982,15973802119),(1983,12987070831177568526368),(1985,1121502422235496621),(1986,17114816570),(1987,837764097080401978),(1988,140204444491989),(1989,208915598762029),(1990,15385147566806989971524),(1991,3375225),(1992,170432557146137),(1994,1148555360108077215),(1995,1711563579860025412),(1996,77077913200374232416256134),(1997,1085473625216458918),(1998,65288783480748355504734344),(1999,65288746528717261757423752),(2001,544961945942671396),(2003,66527701655588),(2005,13135613063733839429652),(2006,25502392427),(2007,959366238379024541),(2008,69827176636510),(2009,1531292598487195668),(2010,72845455337600367404908678),(2011,84628386370172851560062996),(2012,905329640322965649),(2013,210565000568877),(2014,103915996815404),(2015,11437229044571826200585),(2016,1878069769794969629),(2018,1603350194404778020),(2019,9408965512754818982063),(2020,7121289991998519304368),(2021,101166882300039),(2022,990910679573217414),(2025,12544925518279790469140),(2026,1139515171880214682),(2029,1540287703718469705),(2031,16711614590),(2032,208919692550252),(2036,563017031214751780),(2038,1107986675685277831),(2039,196271215050844),(2040,77078245480485829914345663),(2041,9408965512754617909466),(2042,2924887),(2043,77076142290422958602297478),(2044,1544801748974714930),(2045,3800344563597367943203),(2046,126456656478375),(2050,1720563082667499590),(2051,3800412125288359821337),(2052,196819494182950),(2053,229256563884124),(2054,12148170810),(2055,572019281996030025),(2056,136904298897534),(2057,1531270608053674004),(2058,196819964190787),(2059,16712130686),(2060,65288783480757152201777297),(2061,463910897484898329),(2063,208915598770259),(2064,84631744164045148257460246),(2065,1139548160450330797),(2067,227056063922214),(2068,65288783350116474090496036),(2070,76473671628931068318072905),(2071,2176963516271096414228),(2074,1112518866104737967),(2075,99516339626008),(2076,99516339626068),(2077,139104126631980),(2079,12148170806),(2080,16711876734),(2081,136904298537113),(2083,102816485318677),(2084,74356059205296692592320662),(2085,544994935452311593),(2087,572024229395660832),(2089,63140905975317496875534738511374712838),(2090,208915598680141),(2091,117110539198621),(2092,9187564022333042925728),(2093,4612235508165166833709),(2095,136904298733721),(2098,13540261456164526620678),(2099,103366240927802),(2100,10330613552982870114321),(2101,13135613063733839470612),(2102,132507124736176),(2103,1878047776609345541),(2104,846779546632364180),(2105,139104999809212),(2106,136904701288617),(2110,210015244755041),(2112,102765631471777038054629444),(2113,139102516633757),(2114,544992185465511972),(2117,13134644792562733621253),(2119,37782916796572980434305056),(2121,1396146123604959251),(2122,1121502422705283250),(2123,8117414157133011845148),(2125,2398342472200047796249),(2126,102770132062947079298146342),(2127,139100905971740),(2129,106115422920873),(2131,572025880273756189),(2132,1396172513025007638),(2133,1697925785170124873),(2134,1697925785505669193),(2138,846777347407552660),(2139,900789752046608481),(2140,117108257234972),(2141,100617461899412),(2143,4169459600602197000224),(2144,1711436586065584219),(2148,115465033918162785513750550),(2150,119857371897885),(2151,1711436586065731629),(2152,421963096293697819982762478461981328277508),(2153,1711436585125912605),(2154,1711436585461456925),(2156,52178243294709244506054344116218904602),(2157,1540287703718445129),(2158,139103053717532),(2159,941353488532947089),(2160,187474987810884),(2162,9224480051020600803506),(2163,140203773485158),(2164,1121505171081592934),(2165,16845856894),(2166,104465954168967),(2169,208922041360443),(2171,121510330073116),(2174,76776124683524217620529326),(2175,905319193217540233),(2179,869290396399902854),(2180,1085497266528592017),(2181,812168457568843949980946464772),(2183,4686035998008269864989),(2185,7822176161817625894952),(2188,972888031773270150),(2189,139104999866565),(2191,139104396091436),(2192,86321931657300),(2193,13423386765),(2194,69827109331003),(2196,7969822186296669536391),(2198,69827377963105),(2199,1860043274644168729),(2200,4464548950738714566685),(2202,22951927815),(2203,227057674756163),(2207,1603338097897578532),(2208,23891640387),(2210,37782732329132242936193065),(2211,1441187617906696224),(2218,136903761535060),(2219,12654930352060515270697),(2220,544988885588189201),(2231,209461327536169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2294276 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc203cce50ff5 0x1b1c58f8b3d2076 0xd8431689d912f6 0x170c7f88b708847) (w 0x1b9a221cdbf0bf6 0x204431b8601116e 0x3bac3d487ab0fa2 0x2cf414489cd0326)) (q (w 0x276480b848d0886 0x41cc274851b0b96 0x108c1b08dc50d8e 0x108e07780691872) (w 0x1bfa221c1670711 0x73c37c8a530a7a 0x15f45fa8a3503ae 0xd8c211444d8bba))) (q (q (w 0x171c2a886e68847 0x138428d838709b7 0xd840348c391b8a 0xd8c21182bf0ce6) (w 0x24141b1829101de 0x13dc63540ef92c2 0xd8e54683948523 0xe1e24080df1db5)) (q (w 0x108e1c88c2b1cf1 0x13764ec8a1901dd 0x265452c83491fa5 0x1cdc47682b50e7a) (w 0x387c3d2451581be 0xd8e283839506c6 0x17f2292c3870b69 0x3b6c3f680df0e1e)))) (q (q (q (w 0x141c29284811a52 0x2e46208b1f025a 0x24da096c069202e 0x2e41b1452586c6) (w 0x27b229ec0ef030a 0x288473082890846 0x4b424685250a7a 0x137407780b9030a)) (q (w 0x25c41c38958825b 0x1cda096c12d01de 0x26544bd82b501be 0xe1e24780ed08c6) (w 0x256406f871112c5 0x405c0778c41070e 0x4b6034812d09ba 0x1a461c80b90a29))) (q (q (w 0x4b453084dc870f 0x118e05c8fb28847 0x258c05c8c1b1235 0x405c0778b871882) (w 0x108c09684dd00d2 0x4b652c846280d3 0xe1e4c283871425 0x13ec1ca8d3b0f49)) (q (w 0x2e40c28363070e 0x25621b1c06901de 0xe543d3873f1da6 0x2e40c2836312d2) (w 0x13746d4806901de 0x3be6d7846880d3 0x11821b1c4e5089d 0x29f4647406980d2))))) (q (q (q (q (w 0x65a211c67f070f 0x118627b84eb092a 0x123649f8bd5123d 0x25a224acbe51a59) (w 0x22ea26ec9671f12 0x1a426e44e580d2 0xd1c4f244dd963e 0x1456808892e89d7)) (q (w 0x149636790171db1 0x24ba29ec06912cd 0x405c26e892d15fe 0x1376367806913b2) (w 0x13ac2c9c88f1329 0x415c2c944eb925a 0xe543d18a6d09d6 0x25aa275c0690326))) (q (q (w 0xf746718963013a 0x1e8c36790171de2 0x25b22c9c193072a 0x1429e859304ce) (w 0x251426e89d909d6 0x14b445d44dd92f6 0xf646b144eb9b8a 0x25ac23f80df191e)) (q (w 0x398457e8ec912c6 0x303229ec6a10976 0x17b405782c507a6 0x25b407a8ef10c0a) (w 0x329c3ca8283185a 0x25a40c980df191e 0x1b1436790170a7a 0x13ac2969083056a)))) (q (q (q (w 0x420c4ca80690d42 0x256426e89d909ca 0x1a426e86a109d6 0x137435084eb1276) (w 0x1a4c7aa44dd80d2 0x2e1c59e44eb8f9a 0x258226ec4dd13b2 0x265229ec9d9163e)) (q (w 0x38f44974593994e 0x21643d190410976 0xf74671893107b2 0x24b44998ef1124e) (w 0x24d480b891d00d2 0x140428a45a38d9e 0xa343d28a8b0d7e 0x1a449685a30bc2))) (q (q (w 0x23dc48c86cf126a 0x136a146c4dd0a7a 0x1b2427085170706 0x405c1a482c11d9a) (w 0x164c48d86a10d9e 0xa3449b85a30506 0x247447b8919030a 0x1a429e892d126a)) (q (w 0x2cf44ec834d09ba 0x12e42908494851b 0x2b4c146449588e2 0x64c666428d93b2) (w 0x25644b484db856a 0xa344ca8f89163e 0x27641a689d909ca 0x8c0378b4a851b)))))) (q (q (q (q (q (w 0x12ec4e6434d8776 0x138681387bc89bb 0x12ca146c28d1679 0x242406f872904f2) (w 0x121c86084b284f3 0x145673a80df0d26 0x9e228bca690519 0x145420185e9203e)) (q (w 0xe4a13cc88d1f16 0x11f4259440384e2 0x12ca23ec6510d26 0x1ae44fb848709ae) (w 0x1c0c402847d0d76 0x266406f847d8e52 0x100c82b89931142 0x216c43387ef14b6))) (q (q (w 0x155436789050cfa 0x11744ba4487948e 0x6140be818f090e 0x2a8222ec28d0a2e) (w 0x261a243c695056a 0x142c671873b07b2 0x3e2c35d86b90bd2 0x216c42e87ef1516)) (q (w 0x125433e83dd12fa 0x227c4bc897f11fa 0x1a545348185090e 0xa342aa806908ba) (w 0x415c447893e88bb 0x296c1ca818511f2 0x19f442d886714da 0xa3422e8495927a)))) (q (q (q (w 0x99e13389a088bb 0x2a2c201905704f1 0x219c42e87ef14b6 0x121c133867d10b6) (w 0x5f40c285550d9e 0x3b0435c4267831e 0x19f442e90571516 0x99c4c488fd0bc2)) (q (w 0x117424a8a69030a 0x12d2133c28d09ca 0x12da13cc3b3076a 0x226423e8445088e) (w 0x296c54582790806 0x216c433885d0fde 0x5f40c780df0cfa 0x25642aa86cf14d2))) (q (q (w 0x5f614682671276 0x1da425c85eb03d5 0xadc29b8dfb0aea 0x323c16f8a3104e2) (w 0x2454290839310b2 0x296c5348175030a 0x216c4338a6d0fde 0x37c46689fd0cfa)) (q (w 0x26344aa84e5051a 0x415c4cf417d82fa 0x145c0c98d9f090e 0x38c4146418f851a) (w 0x5f4272818f129a 0x63c117828c831f 0x5f6002897b02fa 0x63e22490650c2d))))) (q (q (q (q (w 0xbaa0f5cac92011 0x46a117c2bf05ea 0x28fa133c0c7097a 0xe4c11cc24f0472) (w 0x1e6452d832902aa 0x19ec524885b10ce 0x8e435c42718d2a 0x2a2c19481550726)) (q (w 0x219c42e879914b6 0x2aaa11cc69510b6 0x1a547c34279857e 0x43dc52386bb0d7e) (w 0x9e41a3835d0266 0x338c4ea427989d2 0x32458189d88767 0xbec7f6427984f2))) (q (q (w 0x111615f89d91afa 0x20a433982bf00d5 0x1fea035c2790192 0x23ac45342798766) (w 0x27ec339806b0e82 0xe44d3406b9cca 0xbec03589d88767 0x111e06482bf059e)) (q (w 0x2482224c02316cd 0x94894445d83a6 0x45e7ce811688fb 0x16aa243c5e51839) (w 0x3d0421a44958ce2 0x29455644358986 0x3e400480c1014e 0x9fc2c240a581ea)))) (q (q (q (w 0x104420c85fa814f 0x30ec35080e48833 0x1a447a44d78cba 0x3b4a285c02f1416) (w 0x6746d045158172 0x67617d82bf0cde 0x215a28bc18d0735 0x13d41c9839502f2)) (q (w 0xcac0ae86d48a7b 0x16166c58d3e82bb 0x1f7225bc53f096d 0x174c35b45938f6a) (w 0x178435f45a38d22 0x16d63368c528b57 0x16de1458277160d 0x443a2dfcc8b0d6d))) (q (q (w 0x207476245c7830e 0x17ae1a389008b9f 0x9722fecb43188d 0x367439e425d88da) (w 0x3062308c4810a2a 0x1b162be83c518aa 0x83236ec69b0da5 0xde01b86f38516)) (q (w 0x1c463f78ad12191 0x179c12284290b29 0xd9620d83648853 0x2762391c35f1289) (w 0x19ac77847379cc2 0x14f686a853c8e77 0x280a36ccde30db1 0x282c4f18af3104e))))))) (q (q (q (q (q (q (w 0x441c42883aa8e7b 0x3f2c566866b1f8e 0x180439e83190556 0xc645e290431402) (w 0x40245398bf48e7b 0x192c53b84788e7f 0xaac821873d20da 0x2cc418c8a05178a)) (q (w 0x1e4c09287948e7b 0x2cc450241258a7e 0x1d5e2f28b808e83 0xeb23accfbb20f9) (w 0x3b1450447618362 0xeb474883551296 0x1db618c8a968ed3 0x1f141048cbb14bd))) (q (q (w 0x20ac07086130eee 0xb8436c8ffb105a 0x49429f83d902f6 0x271c4f884c91402) (w 0x78c2be81d31172 0x5c44ce804d0d36 0x347c1d3898306da 0x282c18c8b3913c6)) (q (w 0x9b449689670eda 0x54c03a82a51296 0xabc14e89f3033e 0x28243478e8e809b) (w 0x282c2be804d06aa 0x252c49689670eda 0x41c430404d854a 0x2d7c83e87691412)))) (q (q (q (w 0x5ec29f88250316 0x28044c1866103c6 0x417c3458d8b0d0a 0x1db45058b3913c6) (w 0x13418c8af31406 0x24b44b38af31406 0x1cf43a08b310632 0x47c0908d68809b)) (q (w 0x38634d832b17d2 0xeb41d281b106d9 0x4963ab8ec4820f 0x2d6a0a9c5010b55) (w 0x10e41ea418b9582 0xf562738a4085c3 0x10e60f18a391919 0x16ae5af8a8b1851))) (q (q (w 0x121a309c5d90b19 0x121e5458b5f03a6 0x1994061830b1d05 0x1cf603481088db3) (w 0x2acc35c4741891e 0x8cc40947578656 0x4dc3a642338f0a 0x292435d80a909b2)) (q (w 0xb6c1958155072a 0x29b43cc8a5b1516 0xad442d886710ba 0x121c5a041378d2a) (w 0x13662f28f9682ab 0xeb41d383751a31 0x1da628f8c088e9b 0x3d208fc11f0655))))) (q (q (q (q (w 0x3d823b6c0db02ee 0xf6c18387b903c2 0x196424490d087b7 0x3dc01683db096a) (w 0x37c0c1876d185e 0xea467f8dda805b 0xf6e2f08d1c81ef 0x1dbe34984ed0d6d)) (q (w 0x2a2c4338a5b0a79 0xd5c07b453d90ba 0xfcc7da40f7854a 0x8721f9c167012a) (w 0xe941d683f31ffa 0xc5408343f38556 0xeb4157836c8efb 0xd0c364478b874e))) (q (q (w 0x3d2c7ef478d8d4e 0xe9c151836c8f23 0xa2428b4793875a 0x1e6e27c8d388f2b) (w 0x408a3d8c4f91715 0x207c61447b986b2 0xa2c31e47bd90ee 0xb0c19a47c188ca)) (q (w 0xc96192832106d6 0x1a9c1d1837d220d 0x9a4315437d86b2 0x18ae34a90ce8747) (w 0xdb23b2c7650a95 0xd0c08383a70552 0x348c20d47c7862a 0x296c71689aa8f93)))) (q (q (q (w 0x232c4e6867d10ce 0x41cc27187c88fab 0x1f541a186c90d8e 0x1bc03b88a30586) (w 0x227c337865d00ea 0x14fc33788cb137a 0x228c58788d1139a 0x9c03a806f00ee)) (q (w 0x392271c89f004a 0x2c3c271888b05fe 0x1d403780771146 0x227c8768025004e) (w 0x222c17c889a89c7 0x286448247c9a1da 0x233c69381c08fab 0xe6c463826d16aa))) (q (q (w 0x6148a38945158a 0x2dcc097841100ba 0x6148a38945068a 0x296c03a806f120a) (w 0x1a0442e8a8b10ce 0x22cc1df83b28faf 0x2bec81c84b90956 0x21943e287d70a42)) (q (w 0x226c17b88930d02 0x1bc4d5806913e6 0x2c3c468807700ea 0x197432f8025004e) (w 0x1f2487686750ff6 0x226a1d9c66f1196 0x43b427183b305ea 0x1d403780771146)))))) (q (q (q (q (q (w 0x1cf445d43b3913e 0x12f43aa811889c7 0x1d564658023004a 0x1d543e4ca1911c5) (w 0x1f5e465875589c6 0x26ac3eb80e50f91 0x27ca3ebc8cb11a2 0x1d403781bd15f2)) (q (w 0xd3c46889ab00ee 0x19743eb8905063a 0x1514307842a837b 0x2a2c36a86d30382) (w 0x33ec42d885d15a2 0x22b445a87410cfa 0xc7609985550d1e 0x1fec18e87551209))) (q (q (w 0x273218ec8cb119e 0x6f4467831d225a 0xecc1b582e51356 0x234433a866f1196) (w 0x1bc03b88a3161e 0x227c012802700ea 0x33ec21581c0837b 0x1a445688b50266)) (q (w 0x15145e6885d1516 0x2b44369860f0daa 0x26ac017867d10b6 0xb0c179868f06d6) (w 0x940138b0f11a2 0xc763e4802e85cb 0x241417285a91185 0x2b443698601063a)))) (q (q (q (w 0xa4471867d10b6 0xdac4d5802f0d1e 0x2c3c46882c305e6 0x226a172c025004e) (w 0x9c172831d9d4e 0x9c18e42e5804a 0x420c4f9431d804a 0x26ac18e88e300d2)) (q (w 0x9401382f306d6 0x1bc03b80750586 0x238c3ea82e5119e 0xdac4d5802f063a) (w 0x2c3c46882c305e6 0x228c0de8025004e 0x227c03b807500de 0xb9618e889e837b))) (q (q (w 0x9c6d082bf1135 0x226a18ec2e5113e 0xc7644f831d05f6 0xbcc1c5806b13a1) (w 0x219c52d889b207e 0x27cc18e88cb0cfa 0xe3c17288e300d2 0x1d40378027004a)) (q (w 0x6f4193889f00ee 0x40fc17a8fec80d7 0x1ac453889b113e 0xb965aa894480d7) (w 0x238a179ca971195 0x69c482431d9c62 0xd6e1ad8904869f 0xd540e98b01119d))))) (q (q (q (q (w 0x23447948dc9112e 0x19d43fd857d0ce6 0x2d521d9c89f00d6 0xecc44d442b8cba) (w 0x35ec7cd88c68767 0x1fec44d83b31126 0x1a6c33788cb0cea 0x6f4035867311a2)) (q (w 0x25121d9c89f004e 0x38e44f9890513f6 0x238c449806918b2 0x296c44d82f905ee) (w 0x19bc465806f10ce 0xecc1c590ed1356 0xc9c035867300ea 0x19f444f8077037a))) (q (q (w 0x227c035866f1196 0x6f67be88c280d7 0xbde063830f08f9 0x3ebc1c5d147112d) (w 0x296c44984a70cce 0x5421d9c67d10ce 0x1fec60088a3201a 0x233c1c5841b0c46)) (q (w 0x14ac0a485190286 0x296c1d984e90a5a 0x26ac07281bf10ce 0x224c18581750cfa) (w 0x31c17b847d0226 0x9c01180251136 0x1dc03a806f0052 0x2d54463414380d6)))) (q (q (q (w 0x40346a788cf1c26 0x26ac1ae82d10cca 0x2efc23e830f1126 0x11f418788930716) (w 0x1bc0ba81bf177e 0x296c0a188bb00ea 0x27344d5867d10ce 0x38e071890482a3)) (q (w 0x54408980af177e 0x9433e885d14b2 0x50c45d89cd0046 0xbde724890482a3) (w 0x46423e81a7015e 0x8c01281510616 0x50e0a188bb139a 0x5461fb83c51165))) (q (q (w 0x30c20a1c1431135 0x28c21c5c0db02fe 0x1ac06f80f50ab2 0x1c3c42d87ef14da) (w 0xd5c4a243b390ce 0x24145e488ce86af 0x2734035851509f2 0xdc4453451989d2)) (q (w 0x4bc46783951faa 0x3045a981330a02 0x1bec39a851913e6 0x226c45180f90012) (w 0xae415a855913be 0x323c785804f056e 0x1d403788ad0032 0x1ac06f84e900ee)))))))) (q (q (q (q (q (q (q (w 0x27341d989cd015e 0x296c42d87ef14da 0x238c33e88670e1e 0x2f6c64740c18286) (w 0x29b460488cf025f 0x226c03488a71516 0x1ac33e885b10ba 0x1ac5ed82da8767)) (q (w 0x112c0a845199516 0x14bc28d841b0bda 0xecc28c88cf15ee 0x14fc1df835313be) (w 0x2cfc48288a71136 0x8c28a80691ab2 0x29b44e6806f0052 0x219c387885b0fde))) (q (q (w 0x37c060867d10ba 0x5460a188e300d6 0x158c51784650899 0x225c46387fb0abe) (w 0x188c0c38ed30162 0x24142d885ef0bda 0x30242948c570836 0x22d400c814115ee)) (q (w 0x1ac0148027115a 0xece65c84a68283 0x4032225cae71289 0x50446782d11716) (w 0x1c3c42d8823139a 0x21745458b5f10ce 0x30433e88651022 0x5444f9814311c6)))) (q (q (q (w 0x506037807700ea 0x26544678cd31209 0x54619e835506a6 0x5440a0804f11a1) (w 0x19f442e8a8b139a 0x5060a188e300d6 0x3a2c30085990379 0x229c0a0889a837b)) (q (w 0xe6412887248283 0x2404482df1302 0x28cc07a80f90ac6 0x6406f81410326) (w 0x29b44e688ad116a 0x1c3c52d885b0fde 0x19f4432881110ce 0x304035814311c6))) (q (q (w 0x34a481c89048283 0x226c057806b1da6 0x2964433870f139a 0x50c471867d10ba) (w 0x37dc4ca42518182 0x1ac35486af11a2 0x1ac4418841a889b 0x37dc6ac88a313e6)) (q (w 0x1dc03a806f0a7e 0x233a28cc44d00d6 0x1a3428c8c390d76 0x2a2c06082510282) (w 0x19f442d885d0fde 0x3064e6814311c6 0x334c1e88a0f1209 0x1aac46789950836))))) (q (q (q (q (w 0x50633186a10d5a 0x19643fd859905b9 0x12dc30084b30b4e 0x5044688e8b0a7e) (w 0x9c32e868d089a 0xb720a0c06b01be 0x12cc32c8651037a 0x1ac06f853f096e)) (q (w 0x6f624a88c28287 0x1632128c029004e 0x1f4a00acc69002a 0x64c44d88a702a2) (w 0x219c387800901ea 0x113633e885d1516 0x216c5368659191d 0x3cfa24ac06b0cfa))) (q (q (w 0x12de03588ad116a 0x79e03581e704a1 0x13a42808c09119d 0x1cd42b180a5114e) (w 0x1bec0c880850112 0x224c0f3844d10a6 0xadc15c889b096e 0x323c16f86530cae)) (q (w 0x204452d88ad0032 0x50c4ef848f10ca 0x2a2c0a088670e1e 0x15045368ad110ba) (w 0x135426884950966 0x1fbc06f86770182 0x1ac471867d10b6 0x4bc0354085939a)))) (q (q (q (w 0x2174545885b14da 0x315c46785590cfa 0x24144ef8193114e 0x12cc04280f9030e) (w 0x50c26880df092a 0x219c38786770182 0x216c53687ef15a2 0x1ac4e688e30cfa)) (q (w 0x241481c889a810b 0x123c04280af1da6 0x3044e6867709a2 0x238c33e88670e1e) (w 0xaac10c408580d6 0x2aea052c0270046 0x30e4604412f8612 0x31c18582d28283))) (q (q (w 0x5420f3c0850287 0x79e4e681e7148e 0xd844ca8137119d 0xe540c68905068e) (w 0x219c52d88ad116a 0x79c4e689ab0cfa 0xa2431e421980d6 0x1b2c46385cb08be)) (q (w 0x233c87b86a1172e 0xc9c09b83891c7a 0x1dc03a88ad116a 0x218c3e8886714b6) (w 0x1ac16a89ab0cfa 0x224c21c90671186 0x31c06084c11166 0x208c536808501ca)))))) (q (q (q (q (q (w 0x79c4e6867d10b6 0x864396821900d6 0x30644d8085018e 0x226c5df830b0221) (w 0x69e0d38023004a 0x226a0f3c905010a 0x8c0128111061e 0x309c3ba4219810a)) (q (w 0xd8416882b30cc2 0x44410c8893063e 0xa40138023004a 0x19f442d8a6d010a) (w 0x300c03582d50cee 0x19f44338a5b120a 0x2120f3c1e71356 0x79e48281e7177e))) (q (q (w 0xd1c8068c5f0109 0x27346a788a31136 0x79c46780c11176 0x241403a806f00ee) (w 0x86627c8d0c83cf 0x27340f38a651355 0x13ec4ee8d2884a3 0xc2c52c80c11176)) (q (w 0x27341288151010a 0x19f40f3885d1516 0x31dc24d40859136 0x126446784e90183) (w 0x21745368a5908c6 0x19f406f80b910b6 0xe9a0a8c48100d6 0x5043678c77071a)))) (q (q (q (w 0x12647d984e9119e 0x1ac16a807700ea 0xc2c08880af0902 0x2140da8023004a) (w 0xfea0a0c1511116 0xf1445983f90ade 0x8c2748b3f077e 0x25120a8c0850052)) (q (w 0x1143fd41e79996 0x176431a86011efa 0x37c536857708a6 0x14dc4598941118e) (w 0x11603587ef1ab2 0x9460358bc90935 0x15d426983e10089 0x14dc0a88251119e))) (q (q (w 0x238c06f8d59096a 0x50448281af034e 0x29b43f78a590fa2 0x19f442d885d10c6) (w 0x123c042806b0cee 0x40dc1b740458902 0x5064458023004a 0x231c68684711d61)) (q (w 0x504482853d0a0e 0x22b445a8019098e 0x1a444580290046 0x22cc28390aa8283) (w 0x546042867d0282 0xa4013817b0379 0x504459885b1046 0x44418788930cfa))))) (q (q (q (q (w 0x8c01280850352 0x1ac0a88905206e 0x1144d580691116 0x1144d5874113be) (w 0x225c51688c682a3 0x144c20d85ef0bda 0x30e436386c920e6 0x219c52d89ab010a)) (q (w 0x54446780450cfa 0x123c02289ab0e7a 0x224c1878214808b 0x225c1c985ad04da) (w 0x296c013802306be 0x2cfa0a8c67d10ce 0x5044598507078a 0x1a44458151119e))) (q (q (w 0x506042867d008a 0x225c18785ad1125 0x40dc0d4835d0222 0x219c52d8141120a) (w 0x94034867d1116 0x50602280850046 0x26544678fc11209 0xcf41aa835310ba)) (q (w 0x1140a088a70cfa 0x50664788e2808b 0x5460da830b04cd 0x1d402289f30282) (w 0x8c042806f00ee 0xad433e885b14da 0x4e407c414180d6 0x2bc854802c81f3)))) (q (q (q (w 0x22b445a80191996 0x1c3c42d87ef14da 0x238c06f867d10ce 0x1d402289f302a2) (w 0x1ac042806f00ee 0x8c0138b451126 0x2a2c35c85e5128a 0x504451867d10ba)) (q (w 0x241403a806f00ee 0x19f442d8a6d1f22 0x1144f9815111c6 0x214037807700ea) (w 0xb6453806b0046 0x27cc01690571145 0x1bc03b8075008a 0x19f442d8a6d111e))) (q (q (w 0x27cc453815111c6 0x1bc03b8075008a 0xb60358023010a 0x233c1aa851f0181) (w 0x54447180df005a 0x229c33e885b14da 0x27cc042806b0046 0x1bc03b8075008a)) (q (w 0x24140c29020805b 0x1d455589f28183 0x4034060806f00ee 0x37c42d8a6d111e) (w 0x1ac33e88670e1e 0x2742060c045005a 0x223c45180c1068e 0x29b4037807700ea))))))) (q (q (q (q (q (q (w 0x19f44338a5b10b6 0x3452060c06b005a 0x30444584bd018e 0xb433e886714b6) (w 0x8c012804513e6 0x21403b807500de 0x13c42ef402d9136 0xe9c14f8320808b)) (q (w 0x2747c740858752 0x30630e8f7c813b 0x406c44983171649 0x1a445380c10ff6) (w 0x131445d88e31166 0x9c01184bb0992 0x410401688cb00d6 0x30601688cb0d9e))) (q (q (w 0xa34445831b0435 0x8c0fe80a51356 0x4e601688cb004e 0x238a0a0c02d05e5) (w 0x6f60358151a036 0xb446583131135 0x1fec449815104a3 0xa4035813919c6)) (q (w 0x1a447141418282 0x346c45d84cb04cf 0x5044598ef108da 0xb4465866b1356) (w 0x241430288ce8283 0xa9444b86110a8e 0x238c45d864d04da 0x19ac4958ef108da)))) (q (q (q (w 0x232c67187fb03c6 0x224c0358029005a 0x5443fd42f38272 0x224c035802919c6) (w 0x50417988b30272 0x50455780c1139a 0x54601688cb0cd6 0x9430c8e3f1399)) (q (w 0x29444988cb0046 0xb4468802f114e 0x238c05c8cb285e7 0xbc453830d05e6) (w 0x2bc01688cb11a2 0x976209825c85e7 0x224c03581e31e91 0x22cc45382f3014a))) (q (q (w 0x2344017859704ba 0xbce44d802d02a2 0xbcc18fcf6d1185 0xb44658029004e) (w 0xa40138f6c85e7 0x1fea1a3c02d1196 0x229c0528893037a 0x2cc401688d1005e)) (q (w 0x234401788a71196 0xd1c12e88b3005a 0x1bc0a882f313e6 0x23420a8c07700ea) (w 0x4e412ec9ab005e 0x4252052c02d014a 0x228c19f889b201a 0x1bc0538b59128a))))) (q (q (q (q (w 0xb4465807700ea 0x357441687770f2e 0x273209cc06b03c6 0x8c0128619201e) (w 0xbce468802d1196 0x9c2d481390ff5 0x104c2a988d10052 0xd760a888c700ee)) (q (w 0x1ac80d8afd1185 0x25121afc02d1196 0x34fc46143619f06 0x232c03582d52036) (w 0xdbe1f081fd005a 0x232c3358a9b1135 0x225a1aec35d005a 0x233c44d81ad1ce6))) (q (q (w 0x19943468c3908be 0x189c2658ff31166 0x104403b8af30d0e 0x19ac36788c70826) (w 0x8c30c89cd0632 0x6b601688cb004a 0x1ab446791451329 0x277c465806b09ae)) (q (w 0x106e01689ab005e 0xbc80b8ff313bd 0x10e601688cb1356 0x189c21c82510835) (w 0x22ec4e68d8f0ff6 0x1dc01484c30992 0x1044465806b05aa 0x94601681fd0826)))) (q (q (q (w 0x46423e9037037d 0x94444d8f5b0626 0x1bc01180251116 0x277c0a888cb00ea) (w 0xb41ae89ab005e 0x37c0c98cc88837 0x404445f443980d6 0x231c01782890872)) (q (w 0x27cc459803902a2 0xd744d5841b00d2 0x232c037807700ea 0x12fc1fd441b805a) (w 0x8c03489f307a2 0x1dc03a806f0052 0xd321e8c02d1196 0x26ac1e8888b0996))) (q (q (w 0x106c39b802d1196 0xd744d5802f13be 0x3420a8c151005a 0x3d6c08c847d0352) (w 0x1a44ef888b0636 0x232c0118025005e 0x229a068c8bb005a 0xb446580d11986)) (q (w 0x73c22b8a948353 0x401c1e285dd03ae 0x41d45a287fb112e 0x8c45688b50032) (w 0x22cc01688cb004e 0x1a4453806b01be 0x33042178570869b 0xc5c2928687089e)))))) (q (q (q (q (q (w 0x12ec28e841100ea 0x11221aec02d1196 0x232c0a88893062e 0xc5c10d43d1805a) (w 0x9c011802d1196 0x277a1fdc8930437 0x1046016802f051a 0xb4465831b0891)) (q (w 0x26ac208888b0837 0x54444983d1085f 0xbce17987fa82a3 0xf460168c831195) (w 0x117c1448ebd0f29 0x26ac0728141118e 0x314459890507a2 0x130c2568cc107fe))) (q (q (w 0x172c01688cb0046 0x54421984370876 0x31620d8893139a 0x226c189903708f9) (w 0x944144884b120a 0x172c4658141118e 0xbc4ef888b02a2 0xfda0a0c02d1356)) (q (w 0x232c01480230996 0x5442198437005a 0x74c75b849684a3 0x233c44b84f9078a) (w 0x5442e585f10bea 0x1126870849687a3 0x11361e284f917ba 0x231c0d68d8f05e5)))) (q (q (q (w 0x22cc0a0848107a2 0x224c06288bb04a2 0xb54014888b0836 0x273401688cb00d6) (w 0x224c0de831e818b 0x3b40148027014a 0x9e01688cb018a 0xd1c3fd901b07f5)) (q (w 0x6b6062814180d6 0x104414480390871 0x231c0a082519356 0x231c0d6825085e7) (w 0x9e06289cd004e 0x8c01383f91165 0x54421984370052 0x8c26283f6804f))) (q (q (w 0x10dc01688cb0052 0x31601381510866 0x238c062835f1165 0x232c01280230c32) (w 0x6a20d6c027005a 0x9c0d6889306ba 0x26ac01783668353 0x94601688cb0352)) (q (w 0x1a44458f5b1135 0xb401789df1196 0x37c6cd431f804e 0x2bc082847f11c6) (w 0x10dc21d84ad094a 0x416035817502a2 0x944082831f1175 0x26ac2bd85710a6e))))) (q (q (q (q (w 0x544219843b0352 0xdbc4494105804e 0x3141b788b282a3 0xb446584c911c6) (w 0xd3444d41a9804e 0x22ec0d4889304a3 0x41426484bb11c6 0x9c01688cb118e)) (q (w 0x6b412e40c5818a 0x29444981a90182 0x9e0168027018a 0xf7a060caf30ff5) (w 0x18743fd40c58b2e 0x6a62d287fa820b 0x1fea0d6c5a70ff5 0x165c313425d8b52))) (q (q (w 0xd3633687fa863f 0x1fea1aec6710ff5 0x187c3fd435f8c4a 0x7c60f887fa86cf) (w 0x1fea1b7cafd0ff5 0x35043fd43d19a56 0x7d60fa87fa87bf 0x1fea1fccb6b0ff5)) (q (w 0x3e543fd43fb99aa 0x10ce77987fa8837 0x1fea21bd0750ff5 0x1f43fd443999fa) (w 0x115e5ff87fa80fb 0x1fea236c59721f9 0x1d243fd447d95ba 0x62e0c587fa88ff)))) (q (q (q (w 0x1fea0cec5970339 0x16d43fd44958b0a 0x98e2cb82628937 0xfca25bc5971b11) (w 0x165c1d143f38b2e 0xd1e1a387fa8747 0x232a052c0a5118d 0xbc82084d5805a)) (q (w 0x1cda26bc02d1356 0xb0484a4519805a 0x4e42198de08a3b 0x9c014851913be) (w 0x940118619167a 0x1252013c4d509ae 0x9c4e08139a036 0x18644718b3d00d6))) (q (q (w 0x1354012802309ae 0x2cf409c806a804f 0x94011861911c6 0xa426a8c151382) (w 0x9e26b802713aa 0x4e60138cc309a9 0x34447190171901 0x4e44d58411005e)) (q (w 0x1354016802703fa 0x131412880a4804f 0x1dc03a84bb13e6 0x9c26488e300de) (w 0x2704471815109aa 0x135401384c50992 0x2961aa9094804f 0x1354342804f202d))))))))) (q (q (q (q (q (q (q (q (w 0x3460358027139a 0x34409cc30d12c1 0x27cc03489ab09aa 0x346037807700ea) (w 0x25841aa87910009 0x1dc03a89f309aa 0x94601389cd00de 0x1352208c45f1ce5)) (q (w 0x2bc77144959672 0x198480b82cd0a7e 0x135401389cd0d0a 0x69c48284fb07b2) (w 0xd1c4b08027139a 0x238c24a89c104a2 0x1dc03a89f301a2 0xbc7ef406f80de))) (q (q (w 0x1bc26a802d1356 0x1bc189896080df 0x1be06888e309aa 0xd1a03ac04f11c5) (w 0x130c5e14077a01e 0x6340c9890511c6 0x1354011802502ea 0x3c92011c027139a)) (q (w 0x643dd84fd1ada 0x204401389cd115a 0xdc011839b0f56 0x16cc1a381e30c16) (w 0x1dcc3e88ef90c7a 0x8c1cd87a70f52 0x2cf4037806b0512 0x6601389cd08be)))) (q (q (q (w 0x42fa012c02f13bd 0x405c61c8eff0c02 0xbc144802313be 0x1bc59e84d5005a) (w 0x8e01389cd08be 0x277c543814111c5 0x8c4d5806f09aa 0xd346418074806f)) (q (w 0x8c4d58037201e 0x1bc26a8027139a 0x1dc4e6402380d6 0xc3454b4037804e) (w 0x2a1c17988e280d7 0x644d5803713be 0x27343168023000a 0x6603784d5004e))) (q (q (w 0x26ac0a88b3111c5 0x1bc26a802d005e 0x6f457689608047 0x8c4ef9017060a) (w 0x1354014801913aa 0x277a00cc06f167a 0x270403784d50e76 0x2c444b040238032)) (q (w 0x644e08027897e 0xbc4d5806f09aa 0x10ba00cc02d0046 0x6410d801903fa) (w 0x194432a85be8033 0x13e41e285d9089a 0xd5418483ac8047 0xb613f86368053))))) (q (q (q (q (w 0xde76a82c9189d 0x241401b8a1913b1 0x1a445d89572072 0xef44b08c091356) (w 0xd9201bc0190d42 0x1be2aa84bd16f2 0x40fc2f981c70009 0x155445d80cf019a)) (q (w 0x3244b0407591c6 0x32634a8c0e80ef 0x1da4292800513b2 0x1d403b80cb058e) (w 0x3464ea866513be 0xea468c8cf70649 0x153c25d8085074e 0x6bc2908fcd0682))) (q (q (w 0x33c06586e90dd6 0x26548068c3d06e2 0x643328661077a 0xb1c1648f98810b) (w 0x3f1c54f80770196 0x277c042807501a2 0x1d600c86650cc2 0x61481f80df1705)) (q (w 0xacc05789050196 0x1a445d807711c6 0x1d603a88e31356 0x238c03480771175) (w 0x21600c83c680ef 0x30c2065c34918ed 0x61461e897b01be 0x2144ec8077120a)))) (q (q (q (w 0x277c1de89951f0a 0x644718075015e 0x1de81c89d080eb 0x22ec67d84e912ae) (w 0x25844338a5b00d2 0x1da042c0050032 0x2de2067ca5b00d2 0x296c06789571c5a)) (q (w 0x1a445d896110ce 0x277a042c019010a 0x38bc5bc40cf806e 0x22ec4338085019e) (w 0x5f2067c67d00d2 0xb740f18b3d1996 0x35f41ae80df17b6 0x13a47c28005201a))) (q (q (w 0x25ec03488bb12ae 0x644ca83bd187a 0x21745368a8b12c2 0x33c4ef867d10b6) (w 0x216042867c81a3 0x22ec4ab90f301a1 0x1dc00c808500d2 0x219c42e8a5b1516)) (q (w 0x1de33e896100d2 0x2bc3878fb71381 0xd944ab8879097e 0x24144e6853519a6) (w 0xbec2238f850a4a 0x103c20a8417088a 0x1a445d89610d66 0xbc4ef89d9202e)))))) (q (q (q (q (q (w 0x1d2042c01900ee 0x241429a8185205e 0x3f3425480af2072 0x1acc20783b9082a) (w 0x1dc01780df12c2 0xef407680691176 0x43a203ac01912f6 0x1d425f89c12036)) (q (w 0xbc4ef828d03fa 0x1a445d807713b2 0xa34042897b0776 0x1d603b802f13be) (w 0xa244a2891313a9 0xdc86e909b04f6 0x1a445d900d207e 0x1d40028ed50d42))) (q (q (w 0xbc4ef828d077a 0xde4b080190cee 0x1401b80cf13b1 0x1bc084403780ea) (w 0x3942078415082e 0xe3c01b88e30d9e 0x44844ab40758032 0x64247890521ee)) (q (w 0x1bc4e686b314ca 0x103c20b803711c6 0x157a037c019082a 0x355203bc5431bea) (w 0x1404682408583a6 0x34627c8d04819f 0xdb2072c0191025 0x6455241098032)))) (q (q (q (w 0x54600c84508283 0x10520bec019052d 0x645db41858032 0x6f600c8bce834f) (w 0x2dba10dc01917f1 0x6468b42518032 0xb1e00c840e852f 0x105a164c0190779)) (q (w 0x645bd42dd8032 0xc9600c83b885e7 0x347a1a3c0190f09 0x6414d436d8032) (w 0x7d600c81f48537 0x3f321dcc0190921 0x647cc43bd8032 0x103e00c8ff6878f))) (q (q (w 0x1ffa20ac0191a31 0x6403e44178032 0x10be00c910680fb 0x4462222c01912ad) (w 0x6408344478032 0x8ce00c8232820f 0xfca07bc01901ed 0x643be43f38032)) (q (w 0x114600c878a889b 0xdf2248c0190f25 0x643e3437d8032 0x6600c874c892b) (w 0x97225dc30b18fd 0x17e226ac3d70b32 0x14fc2e344d7846a 0x41c0cf83468a33))))) (q (q (q (q (w 0x26c072451f8922 0x26e1d3825902ca 0xf646818ff51529 0x149622983da84b3) (w 0xba2295c3170181 0x76c2d7452f81ce 0xeb415782968a6b 0xeaa29ec2ff074e)) (q (w 0x10414b4545852e 0x113203ec07d0316 0xdcc217418b8686 0x4021a1c53d074a) (w 0xc542178b6903de 0x96c10d83888203 0x191404f8173037a 0xa5a0dec6e90dce))) (q (q (w 0x2de463b421b94ee 0xce65bc833886e7 0x1b9a226c1330199 0x67c0a04553820a) (w 0x31421a1c343033f 0x5cc1d345599dba 0x1616283905a8aef 0x14764ca833d0a39)) (q (w 0x2a722cbc3131651 0x41437445a5a02e 0xc5467545a786ba 0x1a5452390ce8b53) (w 0xf3c2c984668b67 0xc942544593883a 0x76c110826a8953 0x29b415a82d90652)))) (q (q (q (w 0x58c5c242218f32 0xd4453d416382ca 0x29743094165853e 0x31ba135c7e90c9e) (w 0x1ddc1ef45b583c6 0xafc1a882cc87bf 0xcfc28f45bf85ea 0x171e01b89aa8a3f)) (q (w 0x944d545ef91c6 0xef616483bc8be3 0xaac2d445f389d2 0x105e20b89948b53) (w 0x2732262c4c51399 0x1a9419c45f9a022 0x273219cc6630d46 0x6bc4e644b98972))) (q (q (w 0x132626489cc835f 0x273225ec4bd1399 0x149c4e645658aca 0x148629089cc8a4f) (w 0x2732291c5231399 0x15344e6446f88de 0x153e2a789cc8a9b 0x27322b3c5671399)) (q (w 0x11c44e645698ad2 0x11ce23989cc88e3 0x27322b6c56d1399 0x15bc4e6447788ee) (w 0x131e26389cc8adf 0x27322b5c56b1399 0x14444e641b5836a 0x144e28989cc8a23))))))) (q (q (q (q (q (q (w 0x27320d1c1a31399 0x6dc4e641a18342 0x6ce0d989cc836f 0x27322bdc57b1399) (w 0x15d44e645718ae2 0x15ce2b989cc8aeb 0x15422bcc5791399 0x155423c45518aaa)) (q (w 0x133e2aa84ce88f3 0x14ca298c5550a61 0x15540df45338aaa 0x6ee2aa81ba837f) (w 0xce2268c55509a1 0xbf400c43398972 0x58e0b381628033 0x28a21a1c2ff0685))) (q (q (w 0x1a6c0ae4555803e 0x181634a875682bb 0x1a12305c5d90f79 0x6d42bd46138626) (w 0xd9c3254619898e 0x6dc30ec0e50282 0x187e2b8857b02d2 0x193219cc3390425)) (q (w 0xc94256462388e2 0x15a42bb844e8c4b 0x5a42bb46278a26 0xd8e31386c906c6) (w 0x1a2a2bbc4c90d15 0x6dc2bc4667898a 0x131c223466d88e6 0x19c60d180e4888f)))) (q (q (q (w 0x19d61548fb914f1 0x99e4d580c304cd 0xe9c1d68375068d 0x1ac623983f68d5f) (w 0x26aa1a1c3430a79 0x1e4455453d80ea 0x1cd601789aa8d77 0x15ea39bc1b7052d)) (q (w 0x1e845d5446f88de 0x4f63d0813c8e77 0x1bfa397c7a10e5d 0x1e843e646ff8f42) (w 0x1c163d087048e83 0x1c92036c7a100d9 0x1e8439447258f42 0x1c0e3d087028e53))) (q (q (w 0x1fda3a1c7a10e85 0x1e8437e47498f42 0x10363d0840c8dfb 0x20d23a6c7a118e1) (w 0x1e8458347558f42 0x1da63d089728eaf 0x3b5a3bac7a110e1 0x1e84752477d8f42)) (q (w 0x1e2e3d08f228f0b 0x37b23c8c7a11abd 0x1e846c347938f42 0x1eae3d090528f2b) (w 0x305a147c7a1051d 0x1e8417847bb8f42 0x1ef63d08a7e85e3 0x2b0a003c7a1000d))))) (q (q (q (q (w 0x1e8457547c78f42 0x5663d081588f93 0x253a0cbc7a1032d 0x1e8452947cd8f42) (w 0x1f5e3d089f68fab 0x11820c4c7a10311 0x1e8411c44618f42 0x9c63d082708473)) (q (w 0x3823ecc7a11b69 0x1e842db40e18f42 0x1fde3d08dde8b6f 0x13aa09bc7a1026d) (w 0x132450344eb8f42 0xf3c3da87408f43 0x1f4e1aa87d28ff7 0xea22a9c35d0aa5))) (q (q (w 0x19a23fec1b7055e 0x1a223ffc2bf10fa 0x1872344d0170992 0xdb230ec1b70346) (w 0x1872401c353035e 0x1a54092461d88e2 0x31c1858114824b 0x202626283dc900b)) (q (w 0x12441d281b70211 0xa6c325480d867e 0x98613080e48537 0x9c2409ca4719a5) (w 0x22e1c983950116 0x43a2138c1370cf5 0x11dc2bc48159012 0xff623883fc903b)))) (q (q (q (w 0x1ada413c5e518d1 0x176470a88731c42 0x1e1e3c386d09053 0x20ae0d181b701c9) (w 0xd1a416c17d0c91 0xbd424883a502c6 0x9821b5c36b068a 0x92c048824902ce)) (q (w 0xd1c0d383a48493 0x164a125c1a3036e 0x18f4043800d07ca 0x74c13f820f0b2a) (w 0x68c20a42618bba 0xf9618483a5074e 0x21143bb8b5f04c1 0x19ec70a886710ba))) (q (q (w 0x48409187d484c3 0xa5c0db80188243 0x124620a83aa8247 0x193c1e787b30f25) (w 0x117c22c8465001a 0x18f41078da50b2a 0x2204212877716be 0x216c433885d108a)) (q (w 0x1774130867b1c2a 0x20f23c9c27f03a6 0x342a583cf0f6e 0x1d6c2ca845f08b2) (w 0x18f431b820f00ce 0x2174422877716be 0x19fc70a826110ce 0x3a8c13f81d30bba)))))) (q (q (q (q (q (w 0x574070878a801b 0x195c0418de9001e 0x1e0472184290b2a 0x74c13f8e731d1e) (w 0x2b443cc868f0bba 0x20e29981b4801f 0x7aa070c313152d 0xf242c8415d83c6)) (q (w 0xafc5cf41eb83ae 0x1ede3ec85628f67 0x502418c1090669 0xcf41b68fc902c6) (w 0xf6406e416385ea 0x76c0d640dd8cfe 0xf7e1ef88669067 0x20d652c8b5f1cf9))) (q (q (w 0x124c41ec1cf0fa9 0x127c2418485017a 0x210652c8b5f092e 0x1c0427985050e85) (w 0x160400880b5092e 0x41ac2ca8d530caa 0x20f2380c3c50b1a 0x2eb241ec5e70baa)) (q (w 0x12143ea41f183e2 0x2fbc317818e9097 0x2fac1f3815f04ae 0x340c804859b152a) (w 0x208c5af87c51fb6 0x216c42e88650fde 0x18be1ec857d078a 0x77439d8f670f21)))) (q (q (q (w 0x83c10582770516 0xcc37948519cc6 0x1cec7b587248de7 0x214410681cd04ee) (w 0x2174837870f1cc6 0x214643387770de6 0x373c148838b0b6d 0x29b41028dd11f7e)) (q (w 0x21745af8a5910b6 0x18da102c67910a2 0xe2e3ba863d0c0e 0x29641c58fbf1b9d) (w 0x1ddc37988630fa2 0x29b4849885110ce 0x8147d181cd10b6 0x81633c885d20de))) (q (q (w 0x1c9a1c5c42f0235 0xbc40e682b703ba 0x127453742b78df2 0x13ba24ec0bd079a) (w 0x13be2be81d30bba 0x3c3a2dbc54b0c71 0xe92303c48107b2 0x6409181a3082a)) (q (w 0xa1c74b412385fa 0x1bce0da83aa8c73 0x1352046c08d0ab9 0x180416c84b103b6) (w 0x2f3436b8be70ca2 0x14fc53687ef15a2 0x31c47144d59f1e 0x11c260811a8abb))))) (q (q (q (q (w 0x143e287855e8e4f 0x2512046c08d0abd 0xeec0d4422d845a 0x237c18488d490a3) (w 0xa6421748539646 0x215674c89908533 0x17ae42a833d0bd5 0x15ea42ac4710c85)) (q (w 0x21be25c885788e2 0x15e2312c4bd0c49 0x1b1a239c1b308e6 0x68407248718b86) (w 0x1042a241a18366 0x85618182150202 0x258203ec30300f9 0x137c2a8487d857e))) (q (q (w 0x27a46ae89ee90ff 0x221e26489d89103 0x21f45d883771821 0xc0c076867490fb) (w 0x1f443e8a27201e 0x40614c81008ceb 0x216c4ef853f0b39 0x76c4ec859d8cf2)) (q (w 0x10541cf80e705d2 0x6443e807d0606 0x167433a42e98202 0x8541d581db052e) (w 0x21f403e830305d2 0x42dc4ef42e98202 0xba65c382e88b3b 0x39210dc21b0755)))) (q (q (q (w 0xb9e07382e71822 0x85420a839f0a5d 0x85608080190606 0x4041818b470435) (w 0x8540f782e68437 0x86e174821a85cf 0xba602384c70231 0xc0c02082110a89)) (q (w 0x2202108c2150202 0x22ec7a489eb1592 0x2bc0ed83ab0556 0x15141cf821e8a8b) (w 0x86c17484c9097a 0x85400c887d00fa 0xc0c10881110232 0x36c200cc10105ce))) (q (q (w 0x14ba03ec3c30bce 0x33a4577410186ea 0x131c1fe42118cf6 0x1ecc4ef4215808e) (w 0x31c271421b85f2 0x376210dc21b2176 0x220a10fcc4b03a6 0x6cc358811907ae)) (q (w 0x74208cc0e521fe 0x33d2173c54d0a26 0xbf41ba8297082a 0x19342e183a286eb) (w 0x2ee4315439f8c96 0x144e0db83aa87fb 0x144e28986710755 0x21cc3c1881b001d)))))))) (q (q (q (q (q (q (q (w 0x3e51d886d10f2 0x14be17f82f511b1 0x2aba2a2c4c506dd 0x2de47644671869a) (w 0x1ac62648b2e8ceb 0x2920b9c17310fd 0x12fc1fd40a5857e 0x12e4238857087f7)) (q (w 0x1ece29b853f16f2 0x7a243ec4b90779 0x167e2cd859f04ae 0x32142c683e30c69) (w 0xfb21f1c57d0c12 0xdd2213c4270842 0x68c0a043758f3e 0x26e04d83a48f3f))) (q (q (w 0x10c08c8a990235 0x46624084c700e6 0x1e7e1d3879f0749 0x32fa43fc3551c4d) (w 0x4410548818572 0x1a4c3a040098012 0x28c05f48838d22 0x120424b84990026)) (q (w 0x23c19686ff0e66 0xc3c393401380d2 0x150c0b0408f818e 0x83205fc0db02b6) (w 0x65434140db9422 0x1bfe0c08aa28d07 0x3d1a2ddc5bb1c81 0x176442e8a4916be)))) (q (q (q (w 0x13b467c47278cf2 0x5bc2a844ed8d26 0x10c1c5416f89ce 0x1cba021c30b018e) (w 0x1a8c364438b816e 0x3222273c35516f2 0x6d408d47338a02 0x5fc05f488b898e)) (q (w 0xa6614c8494817f 0x11fa24acdcf0fa9 0x344c457447f8d36 0x3ee07d89609127) (w 0x22ea44ac4d512b1 0x4e44d540fb81f6 0x226e1428bf0912f 0x4fa3c9c7930019))) (q (q (w 0x73c2f3823d0242 0x297489f8a9503ae 0x127c3f687e90ea2 0x13cc24b413f878a) (w 0x107c090423d8906 0x6f2195c69b0656 0xd7408286450282 0x396c42041bd8836)) (q (w 0x179c2ea8a59078a 0x442c38c876a8837 0x120c3ea441f8b3e 0x4d224fc497090a) (w 0x2d7c2c8858d0476 0x8ee2be867910ba 0x1c663a187bb072d 0x28cc55181950f15))))) (q (q (q (q (w 0x16ec05584b48f17 0x73c3c585550912 0x17542de8bf50486 0x1e0c52d8a6d0e32) (w 0x8442e8b5f10ce 0x8ec1e483c30762 0x166c12b87ef19e6 0x208c804857d07b2)) (q (w 0x436a055c67910b6 0x1b40afc4b502be 0x167c2aa876b0912 0xf642cd82570042) (w 0x3a8424485ba8487 0x28cc3e487250dea 0x219c52d8a6d0486 0x95c3f78cf30042))) (q (q (w 0x216c41183d90b36 0x1eec28742438cf2 0x1bf43a18d6d1002 0x90c0e18bf50baa) (w 0x21745af80ab0502 0xec401088651022 0x8ec1e483c3078a 0x166c12b87ef19e6)) (q (w 0x208c804857d07b2 0x185a055c67910b6 0x70e3a48837200a 0x8440e1875b0155) (w 0xec442e8b5f15a2 0x1fbc679823b0786 0x15f41ec859b04ae 0x19e442d88232012)))) (q (q (q (w 0x166c67982570f8e 0x296c3f783d92012 0x8442e8a8b10ce 0x15f433c885b1046) (w 0x2ae11d83c30762 0x6060c081950e49 0x219c52d8e3d0155 0x19d400240ab8cf2)) (q (w 0x123c39e862e8387 0x15f442d88230042 0x1e140af87cc8423 0x16341f38bef0bce) (w 0x2d7c3e280210b36 0x217443287ef1046 0x57e1ec857d10b6 0x8ee3b187c3083d))) (q (q (w 0x57c5af85dd0b19 0x73c055867f10ba 0xf642be859b04ae 0x219433c415fa012) (w 0xf640af8beb0f8a 0x2e4c2c8415f9592 0x7aa0afc57d02be 0x57e2be815f1726)) (q (w 0x1a1a0f5d0dd0d91 0xd644a2424389ba 0xc2c0da83a68793 0x96c072441f86aa) (w 0xe9c1d68d3d02e2 0x12d612d86e88913 0x143e280818d15e1 0xf1424b826b17b9)))))) (q (q (q (q (q (w 0xcfc4a2426b8902 0x9b413f83a90aab 0x14a62948cdc8b3f 0x25122ddc0390d89) (w 0xdc43744617854a 0xc5c34343718d5a 0x208c74a8fda8c5f 0x1ada33ac3d90fde)) (q (w 0x138443d46ad89f2 0x8a6127822889c3 0x2fda127c4fd1cbd 0x296c3e446c595a2) (w 0x17a42eb886709da 0x15e2068c0d10cfa 0x434c3a145d78342 0x1ef438184f50fae))) (q (q (w 0x17a61c982811f16 0x18da2c1c5830b81 0x149c48245c18bc2 0x14c23a1c0050e33) (w 0x1a2a298c2c7030a 0x165c2f7476389ba 0xa3614688d48ed7 0x11e486f807303f5)) (q (w 0x1e2e325906d0f0b 0x13e44f647bb8c02 0x105c48a47bd93c6 0x1c3c3cb851516fa) (w 0x169429f8bed0ff2 0x23cc25f80df1412 0x33644c68bc50d16 0x133c3454417862e)))) (q (q (q (w 0x123c20b831701da 0x169680d80c08a2b 0x26ea013c02713d9 0x1e5e33b802f1b16) (w 0xbc4dd81390b49 0x26ec013898d0cee 0x1e5c49b8677005e 0x4e640a836e804f)) (q (w 0xdbe4ca85eb20e1 0xcfe152833f0751 0x5822d2c6a310e1 0x150c196815b02ae) (w 0x19e20abcad114da 0x11c42eb415b8f0e 0x150e263866c82c3 0x175e3478a49005d))) (q (q (w 0x8e22f5cba71289 0x342407942398502 0xa065458a590796 0x2eba318ce150c61) (w 0x1eb4045466d868a 0xbec09c408b856a 0x3bf42d041398182 0x27122d0c3d91d3a)) (q (w 0xa5c1d247879726 0x1cc03c81ba8f2f 0x1f1e2ee8d1c8f87 0x12c23e6c27f1ded) (w 0x10f45d244b19ff2 0xa962fb8359054a 0xd6660490730a65 0x26da21ec7030fc1))))) (q (q (q (q (w 0x17de33d885b1046 0xeaa149c06d0525 0xd544b04703885e 0x1f861858ad88faf) (w 0xc2c3f6ce871289 0x63a400c1b50ff3 0x484197418f84fa 0x63e13f818e84fb)) (q (w 0x3ec23e7c6970f9d 0x251229dc53b0d32 0xa640c54247848e 0x15d4218847a8317) (w 0x318a14cc4c90af2 0x343433c44318172 0x3ca44a2447b878a 0x1c8601987208aeb))) (q (q (w 0x60401e8275041d 0xf343a487170ac6 0x51427587d90b16 0x42b435f8d0d1e9e) (w 0x2044433877714b6 0x2a2c2d1828110ca 0x25120a2c4f910ba 0xa8c4a2435186a2)) (q (w 0xa8615089448547 0x25121a2c3451289 0x8d41b444eb8bea 0x8c611a823086d3) (w 0x2512158c2350561 0x8d42fd429f853e 0x17e11a805e8beb 0x251214ac2951289)))) (q (q (q (w 0x16c4a242a7854e 0x17ee5a2894480b7 0x251240acba11289 0x5f44a248719736) (w 0x21ee5d2894482fb 0x25121a3c3471289 0xee44a2489f9d36 0x228e74989448773)) (q (w 0x2512453ccd71289 0x2f544a248a9957a 0x22b658689449157 0x97a459cc871289) (w 0x3dc4a2425f846a 0x8ce119894481ef 0x2512215c42b1289 0x1ee44a2437d86fa))) (q (q (w 0x5960b289448f73 0x2512357c6af1289 0x147c4a245bf8b7e 0xc8e19189448a3f) (w 0x251235dc2350d75 0xdac4a242498492 0x196032894486d7 0x251245ad0471289)) (q (w 0x20b44a2480d901a 0x92e1258944905b 0x251211ac2350831 0x19b44a2433f867e) (w 0xa9615289448833 0x26ac012c6770049 0x22de18689aa8cdb 0x22f601785f90a15))))))) (q (q (q (w 0x22de33b8313116e 0x90c34384c90a15 0x142e33b802f202e 0xd822fec3c50bf9) (w 0x1ee245fc8b7160a 0x22fc4d547b98d46 0xee2285c8b70a16 0x142c18683510496)) (q (w 0xee654b850a8497 0x62245bcba90a15 0x285452c8b5f0062 0x209427091570bc6) (w 0x5ec1ec8b8d1e92 0x79a0bdc3c503c6 0x141c4ca88d304ce 0x1764144826b1846))) (q (q (w 0x23940bd830513aa 0x236c45b84c51012 0x222447088d511e6 0xbec125850b11be) (w 0x5ee1dc83130622 0x92c0bd80691355 0x5ec2fc88ba82f7 0x17e20bdc50b0d9e)) (q (w 0x13944d542678d9e 0x5ec61c821311c6 0x142c36783b90626 0x168409c417b8496) (w 0xad45d484c511ca 0xbec18888db051a 0x22ec034866b0cee 0x273)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,163421384845592134983488684036),(2,2064508),(3,2804112281281264459785),(4,1333088032240345093),(5,1333091880732508165),(6,38085627938879597787324457),(7,314474553079610977658465492998),(9,479174071305113476825615848888710465773574),(10,13134626775416653496325),(11,66498742336049359281422377),(12,106115154387097),(14,20804198407),(16,196819494387719),(17,563012082338537545),(18,17047691329),(19,76171514073629433493684249),(20,9334921795542730481824),(22,13577312605488510509097),(23,8523808833),(27,532505),(29,9740061028098951421956),(30,9740205143287027277828),(31,3925393985485653871756437195514511943075569684),(33,534854479687639169636777533585),(34,1531292598890307604),(36,596752388641456837677311918232),(37,109961364504713),(38,1121502420355907668),(39,69825498374169),(40,90673421170501635002310673),(45,86321394720812),(47,112160656171053),(48,15385134050510079746067),(50,139104395681836),(51,1333126515751460900),(52,5704785945),(53,140204444229813),(54,1823983139865886726),(55,139102516092993),(58,16979583041),(59,115465402853049207104438303),(61,9224218816401005355167),(62,3615922168753358946349),(64,9187433422341425930393),(65,547235391643645406485945745561),(66,4464598501331611000873),(67,1657386792527208457),(69,309521583959751850183318896646),(70,1585320401457348625),(71,7859218298442515480729),(75,7121289990347640987785),(77,7121298999747529728151),(78,544992184660058137),(79,132507124990097),(82,1139547607875903669),(83,1333127615128870950),(85,4464575989930544078893),(86,15237393441090730926099),(91,10330361346456203501573),(95,130881457555898974932819993),(96,16711614566),(98,1630311),(100,68727597834299),(101,139102986395829),(103,563016481123344413),(104,309521583406439603813541584902),(106,4464494889400304607251),(109,732940295017587030204640067600),(110,544996034964373577),(112,140204444131481),(113,1531309641723191316),(114,11678236816),(116,10604445847),(117,12215107735),(119,18610835004355367077211853694760435716),(121,1711436586065502285),(123,77077913394031765574885420),(124,84628238598039886771691528),(125,16979828820),(127,210015244501051),(128,7121271975399778410649),(129,109961968525449),(130,140203907735654),(131,7121289991998519247001),(132,106115691405456),(133,69827377963053),(139,7969822202239789465736),(140,56831393336777907418676793794458550357),(143,11585104749883086331933),(144,2150123604822501335320604474130436),(145,869298094457823328),(146,4612149939770501734441),(148,10404391531424638001170),(150,1878069769794723865),(151,1139516821147656361),(152,277332120402588647808542720049),(154,8120705072),(155,113945870729669070262067255),(156,42374213584603325825084331479695630395),(158,767542773809922933037738360836),(159,144296839251115794708298107638681872531462),(160,132504104607902),(161,959372836119945369),(162,62642404879892505356689503299922231302),(168,131403519107230),(169,14020088508101597437981),(170,68727597277225),(171,1072180908599094366901618794527),(172,792310642867488260306873024518),(173,572024231006421086),(174,544992184660058153),(175,4464575976736069001261),(176,72845971959038166925779040),(177,1085473625619226805),(178,869299193835233324),(181,119859250946199),(182,75565907353110007013261468),(183,14966546529),(185,122610379120737),(189,1121499673455755308),(190,132503030710316),(192,14462684238689358585862),(193,10330361344806667583505),(194,219),(196,484618585220748904131680797555134530895876),(197,1139516821147558041),(199,2555858464787174035735602555764742),(203,881440511606343448655537684484),(204,1878068120326201379),(206,9187302806956243353703),(207,1085473624947957913),(208,95668317397088),(209,106113677910112),(211,140200686117008),(212,135255903748198),(214,135255903486054),(215,106113677893728),(217,88520954880096),(218,106113677860960),(219,106113677795424),(221,5940563246247708852321),(222,1148555360108118118),(223,7084274890716363227233),(224,208915733127276),(225,75565833678736348719054944),(227,38085775436271543822770201),(228,130869835760325128897200163),(229,15237474508084322050083),(232,999920077515260000),(236,12987016787981905403921),(243,102816485113900),(244,10846928735012546469922),(245,1139548158973935644),(246,10847144912193109418018),(248,8892159402078049992806),(249,534852968530387177594783252633),(250,7121267469050499432550),(251,100067236446375),(252,118779396932022972971008004),(253,100067236438119),(256,6288240240178592523154040880807956),(258,164715442902778879563173972199285389991942),(264,1697913690072358977),(265,1139548158973935712),(266,8892235975916099149920),(268,1697925785505669188),(269,824258248282677313),(271,34155954649589982230265864),(272,1022610410546546655262073643063),(276,10994736876432382058530),(278,102816082649132),(279,9076667383459068944550),(280,128654538793005),(281,58337607609942771277996076),(282,131957301927981),(284,62642404879882832990829828043765514246),(285,578497139563898020241910679883280415916036),(286,1531273906789842973),(288,544982289055490077),(289,1121531561441165408),(291,846773498378551340),(292,8707723493685641617452),(293,1121502422234824748),(295,14020088513050473930829),(296,12819243169),(300,486445390309695510),(302,130855172620390),(303,131403116503085),(304,4464621025377800003625),(305,131957435752551),(307,140204444393568),(312,4612230990270546010167),(313,1657386792661671981),(316,140201021014118),(318,3501383071578177821897209424914972315098333188),(320,1878069770264944717),(326,9408596165900206874664),(327,158471136067117589551607054342),(328,1531277205324800020),(329,277317913421027124641863434246),(330,106114751782956),(331,106115691372688),(332,616566683304551431273960308832),(333,1085498366040023198),(335,106114751733804),(336,132503030800428),(337,106114751537196),(338,1139543210634780716),(339,132503030603820),(342,1400671166863433753),(344,8855234388183416438829),(347,567656952789021234671028767241808050700292),(354,619044377214654560521313239220),(355,205),(356,211),(366,235),(368,14228693133),(370,1139548160852983852),(371,9408979008708079255648),(372,60755311598650549368701024),(375,1144051207436165273),(376,3652860692343604428804),(377,14497161352),(379,702628068833533972),(386,140203907399782),(387,3763460089245669244944),(398,83571004678209),(399,1080995317913337959),(401,614073272288864169763122872364),(402,197),(405,427415756497255400471982262258377563357188),(406,1585320401322631191),(412,1139527817203515488),(415,8892199942722241691692),(417,1085473625686335641),(418,103916399665196),(419,106114751643692),(421,103916398542876),(422,16712130662),(423,106113677860892),(424,106115557138476),(427,106115556941868),(428,5132068665637794765178741332344929),(429,139101174472732),(430,17114783846),(431,140203772993638),(432,1121502422235496492),(433,76776124602439082020634720),(434,8634067138275356352716),(435,132507191599206),(436,9298010295745849294893),(437,869297544702107692),(438,8892199941622461800608),(439,6789217052025824952348),(440,1148553160883183803),(441,1139527816331092064),(442,7416460417374965014630),(446,9334921798841734996012),(451,207261633232921),(453,46524318627693205042984780128455958548),(463,9372031471316677034087),(465,1144045712696664167),(471,67),(473,8117540287062321045652),(477,199),(478,14765719765),(480,1022612828176856451694967013449),(483,9408924951217557668000),(484,139101174472748),(487,11953868503918762827780),(488,1148550410090709094),(489,13691846853),(490,14966800539),(493,13577366650331427348521),(494,1638599),(495,113950335368675854444208164),(497,911232080909549191400424005705),(498,7121298999747328417888),(501,103916399665180),(505,4888598041212746152836058926358631),(508,136905170927718),(509,1121513418694000742),(510,4686036006804967088173),(512,100617462030484),(513,175926222905389),(514,12987079838376621506589),(515,17114734694),(516,131949516038189),(517,34155733455309678701813796),(518,1824016129241743426),(519,9408708775686396313757),(520,37783433377471235946291241),(522,106114751733918),(523,76171514019599984679157857),(524,1139543209426722860),(525,1032474939387175403576958885894),(527,9334921800490868220000),(529,66524144877593),(530,15237582624162864029737),(531,1477240606329217032),(532,13135432902703831162916),(533,1139546511585542188),(534,126941195970631135958433804),(535,106114550341785),(536,544986138151198745),(537,136903493492838),(538,75264709028477112924971156),(539,136901345747046),(540,140203706073190),(542,1517738365204692998),(544,207266465661022),(545,7084410014100092207265),(546,14765695124),(547,110512261242976),(548,4538385481475545514052),(549,869294245227429932),(550,116558434312221),(551,139652943790238),(552,8892199941622730260640),(555,130854166012006),(557,855784546662424678),(558,864783491727204389),(560,7220778007378277449372343489052676),(561,1531292598487195673),(563,12396644407632368042000),(564,12396716465226405969936),(565,12396716473473078755344),(566,76776124683512120845123687),(567,8892321554207039815776),(568,132505178546272),(569,8191327256757740380256),(571,132505178087520),(572,941364485729419361),(573,563016480049504329),(574,15237902387436142911513),(575,15238118560218256728119),(579,229256563367977),(580,628931877564583127919201878167),(582,76471421103678956757155880),(584,7121298997547499782302),(585,1603328202158407701),(586,462801633251024664778421683349437343121412),(589,1121506820281802854),(590,107606942146050016757915653),(591,56494339984083571381864900186630832132),(596,118761551708308),(599,1860056472005042217),(600,4501446958431162908722),(602,9408965512754617524399),(603,1080995317913362535),(604,119311307448416),(605,9335011874132683276441),(606,119311307055200),(611,119310501748832),(612,136903761535072),(614,1585320401456996369),(615,977397680794959969),(616,1117012018827821153),(618,69827109330999),(619,138554573168685),(620,1711563579859697709),(621,436884901942714393),(622,136903762026592),(625,14228119617),(626,14227611673),(627,9335110964320407036000),(629,132507057627180),(630,68727597703259),(631,544997684231381033),(634,208915598630941),(645,1144051206697254956),(646,463922444370518036),(647,4612172460517820334109),(648,121510733455456),(649,7121298997547969658976),(650,623997042553307058180427784217),(651,1441205211434975261),(652,572025878662586393),(654,136902151151674),(655,869297544768987180),(656,121510330343520),(657,139103053652064),(658,13577744959299410829353),(659,139103053258848),(660,1139548160853188813),(661,136902151053414),(663,106115288719384),(664,138553297895521),(665,8154442781860312612961),(666,1108016363505238055),(669,69827109331035),(670,16980115583),(673,8191259698365283311712),(674,136902687375456),(675,4612149915580306366502),(676,1531292598890307652),(677,13503584176538450182190),(678,140202699612256),(679,140202699120736),(680,122610177523809),(681,1148555360108003430),(682,106115557187628),(684,32644133404876682169712665),(686,117110136283160),(690,122610379333728),(691,122610379268192),(692,122610378874976),(693,122610110439520),(694,122609573568608),(695,121510599204960),(696,999920078052524128),(697,8191345279406278180960),(698,106115154485292),(699,136901546942560),(700,999917878492004448),(701,990910679237263456),(705,15495773987504701005869),(706,4612235504316070600733),(708,61146779985815408301875306058614030352),(713,29017319088586640263872516),(715,1121513417821560985),(718,1144024264099029089),(719,58337681401414966141394985),(721,208915598762076),(722,139104261857468),(723,1148555360107741286),(724,8892235973167320187033),(725,1878069771338743844),(726,175926222889001),(727,1108016363505762406),(729,563016481458577453),(730,544992183720534057),(731,61151911480016112704244389577857826862),(732,1697907642758365204),(733,31132976130362243992027161),(735,869295345544364076),(736,13577366650333440639021),(739,1572889),(743,1715940184417476649),(744,572019281995604009),(747,69827377856577),(751,1531274456948449300),(756,517282369375196765992921459146173446291462),(757,1139543211641315372),(759,1573016),(760,17047224440),(761,14497259613),(762,1080994218401955885),(763,544996034964021289),(765,7121258456904314716204),(766,441399497625731092),(767,209465488916577),(770,563009331009044506),(771,463921344858947657),(773,1927609367575363620),(776,436895896790343705),(777,136905707921561),(778,16040419373),(779,132504104607788),(780,8117504251668567629920),(782,8892235973166782791776),(783,72845898172065721652920416),(785,1085497266058690656),(786,990909026278735968),(787,628950012743307063451654226016),(788,7),(789,1711436585461309485),(791,1121531561642565801),(792,544997684701306925),(793,136901479964774),(796,89464310973525958196338696),(803,1085498366040080493),(813,1535794549719973938),(819,136902688047200),(822,17047691456),(824,136902150922342),(826,1022615550695204518671099273289),(833,12987016787981905698833),(836,1121497472553697376),(854,14020088513050138386517),(855,7121289990349184565292),(856,136902150922336),(861,1080961228623568941),(862,4612235516961729716292),(866,1860056472676524129),(876,1130509621490065561),(877,544988886930268185),(878,210015244632123),(886,140203706269886),(887,62870636635070971071570060),(888,207996898847158477818741964804),(889,7121298997547969486944),(890,14499438098204019703812),(891,1926992330709070757955680631570436),(892,14647012050793696116740),(893,14794586003383372529668),(894,1806001730732261442),(895,544988885588246559),(896,881516070650737565234219950086),(897,7121298997547969659033),(898,1751925545827958790),(899,544982288719708180),(900,12544330965056739680276),(901,3088681),(902,2302073),(903,3547417),(904,15237582624166085640214),(907,3252489),(908,139103052759068),(909,3350793),(911,3219725),(912,10920675176161690722321),(913,139100905971756),(914,1765436344710070278),(915,68727597834308),(916,1805968741356404742),(917,128451984121095870547787811),(918,846776247090618516),(919,46524318627693205042984780128187482116),(920,128452353245149422426816524),(921,12987070831176628543513),(922,12885942392),(923,869299743725199456),(924,14094708658021262041135),(925,163424709612943488351884935172),(926,116556756066369),(927,486445389504102436),(928,1783483732595408962),(929,121504357154844),(930,208915598884977),(931,3219739),(932,1769972933713297474),(934,118790096367874039236542500),(935,990906277969002591),(936,3547421),(937,128452869835063674763231274),(938,562166743030484333588488585902753862172676),(939,262470491963644309505084358662),(940,69827377766445),(941,195720250761257),(942,5679683812952524867488520520015880),(943,1896082519909613618),(944,7121289990348714746001),(945,136903493353568),(946,10884146518071693852718),(948,767542773662326462449925095428),(949,1121513418090053813),(950,10330424396301230874644),(951,1711436585126076507),(953,3449129),(954,462802796568922273944106480722142671454212),(955,3547433),(956,3219755),(958,487303126865555186989384510943087852388356),(959,3416365),(960,4612235483973226405900),(961,3547437),(962,517520599017615692877901127777),(963,4464621019329747853348),(964,1396172513293557801),(965,4888650034391832615484623940280417),(966,139102986444987),(968,163424709428498568361369796612),(969,36574175385835799182647302),(970,15053020599040051159106),(971,7121289990349184696464),(972,3383611),(973,114860497212371976430723092),(975,8892199942722308997216),(976,1121531559293427808),(981,7707630123940124076260107416109062),(982,2629753),(983,3187055),(984,1711436584387780667),(985,9335137985918707687519),(986,3252549),(987,479136183966797951541965136657409898709008),(988,139103993077804),(989,4888555946113069834123470122573921),(990,9298113886228289658952),(992,13577312604388260651025),(993,788218455946100833),(994,3514697),(995,1657386790648389673),(996,6490633545776634918179284158095366),(997,277332120402588647808542720046),(998,1657386792661655593),(999,210015244656747),(1000,3481969),(1001,1139516820744904852),(1002,262470491963644302907209203716),(1003,16980123837),(1004,277330608654923735874344075280),(1007,10884011393588184809488),(1008,1139527816666587289),(1010,4612231016110881415188),(1011,3449173),(1013,3514709),(1014,8892199939423304155180),(1015,3383639),(1016,107606942240629460176576532),(1017,99516071190556),(1019,1783487582161289282),(1020,8892199937772627370028),(1021,262470492258837264976979705860),(1022,8892199942722308677728),(1023,1126015367845945446),(1024,8892199937772157141036),(1025,8892199938873548316768),(1026,65289853441459620326613142),(1027,108863933456486),(1028,136903761911904),(1030,7121285486749086908460),(1031,15495837047795760242773),(1032,3514721),(1033,563016480384835613),(1034,1085468676608557100),(1036,12987016787981905764384),(1037,3449189),(1038,8892330561403274535008),(1041,3383655),(1043,563016480787374116),(1044,563016481458847780),(1045,106114550341728),(1046,8892402629995650072620),(1047,8117526766917590098068),(1048,75564985015906321535680656),(1049,135255902961703),(1050,1878060424416108612),(1053,1112493574183149722),(1054,269898131830327129139505577988),(1055,117110136283164),(1056,69288159443513386658564043142567534598),(1059,1860053723494629426),(1060,72845197015620544632070284),(1061,2150158272886884602024854072377348),(1063,4501469471480557748244),(1064,16510730342),(1065,833265441161150488),(1066,1085498367919333472),(1067,8892321554206771380320),(1068,227053849206809),(1071,8892393589805610410105),(1072,9335174003719268614292),(1076,1396148323769245737),(1077,1333091881000968200),(1079,8892321552557503938656),(1080,1139511872942653484),(1085,1139543211641413676),(1086,120960574890080),(1087,1139516820879220884),(1088,15237560097920403300371),(1089,1783494180170465346),(1090,846777897163366428),(1091,119307280253024),(1093,60755643707594021924831328),(1095,170428262178841),(1097,279807092827433378072276271129),(1098,819754096751747169),(1099,16711622720),(1101,13577312604388260683793),(1103,959369537115070508),(1105,8892199942720429727788),(1107,9334921800491069677612),(1108,132507056963628),(1109,1139511323186765868),(1110,828761847775830060),(1111,10920801280799883427865),(1113,1139511323186634796),(1114,102816484261909),(1117,1736788),(1118,9372067469322605035585),(1131,9334876752947775373336),(1137,1245208),(1139,1860088912900251715),(1154,1277980),(1163,66526762410006),(1173,136902688120985),(1188,1139510222869700636),(1193,11843318642214821011497),(1200,180),(1207,972894630923624596),(1213,1490998),(1216,118788399055730829789544452),(1226,1523770),(1229,121504424468539),(1233,2576145827663652890332513010057222),(1237,1572928),(1240,65289853518014216452341897),(1241,1441187617638162449),(1242,1396176911071592495),(1248,1638472),(1249,1441283826516303904),(1250,13134590733973237112868),(1252,1139548158973976733),(1258,1966192),(1260,2031736),(1262,103366442524693),(1263,2080894),(1279,37783433354950489835864100),(1292,66524815794201),(1294,959367338091946137),(1297,1396148323769114649),(1303,12987016787980898795549),(1306,13208377720165357772847),(1307,4501469469830417891369),(1308,170430946533414),(1314,69827377963116),(1315,3121273),(1318,208915598770235),(1319,1139548160517480629),(1320,1139548160517644384),(1322,103366241173525),(1323,864796144299327633),(1324,3416405),(1325,3547457),(1326,3481957),(1328,16711606453),(1330,66526963572765),(1332,8120705056),(1334,3383607),(1336,31132238179531753806700576),(1344,117110270763161),(1346,1333157856262234119),(1348,136903493345433),(1349,3416445),(1353,66528037314605),(1354,1603340847884705865),(1357,136905708019893),(1363,12987070831177568092189),(1366,1860053722890649650),(1370,4612235511464171552818),(1372,1855533629716447300),(1373,139100771778741),(1379,1585336894333091872),(1382,138005420974249),(1384,3383679),(1386,116010826244244),(1387,1139516820946329748),(1391,563017031214440489),(1392,139104060186811),(1393,732949363068065809792615391240),(1394,106115020071065),(1396,196267188027424),(1398,1121531561441140889),(1399,13577312598339336282157),(1400,4612172457769041264672),(1409,136901480063124),(1413,9113650942499590938777),(1419,819711761929543705),(1420,136903694672053),(1421,1085498366040219817),(1422,833265447134494760),(1424,210015244525659),(1425,833265447134036008),(1427,8117540287062857916569),(1430,3800443657084633423908),(1431,136903694753945),(1432,136903493427353),(1434,136903493492920),(1437,106115422945461),(1438,1376296),(1440,3407993),(1446,237708971094869580593655521284),(1447,544988887400448032),(1451,1139516820946329778),(1452,170428262178854),(1454,4169401056556357099561),(1455,3416421),(1457,58337607600932823378354320),(1458,2576128492272046993798200480104454),(1460,869295345141883030),(1462,74355727132375418508853392),(1466,1603340847884378153),(1468,139103053717600),(1470,170428262178838),(1471,195719982514212),(1475,16711606441),(1477,208915598639163),(1480,959366238378991769),(1481,2924665),(1482,140204713017564),(1486,139104999809221),(1492,17114800344),(1497,9076667381809868628118),(1498,106390084321065884673318929),(1501,88521223381088),(1502,66527366250532),(1506,136902687924377),(1507,110512261243000),(1513,1414197357163503642),(1516,7047484995257253568648),(1520,4612100385331193708576),(1521,1076461477756739720),(1526,188022797279254),(1527,195720519704644),(1529,13577312604388260847633),(1533,905324691983769753),(1534,1085478024068276377),(1538,846777897163399252),(1539,1148557009375551696),(1540,1139548159443738805),(1541,1148557009039663285),(1543,68727665008753),(1551,170427993702407),(1552,25569009712),(1553,563009331411771440),(1554,563012080190840877),(1555,1396172513025081385),(1559,4464440851152175808532),(1560,544953148775776276),(1561,128655344099495),(1563,10920688689159931633669),(1564,16980598910),(1567,10330505466592283009044),(1569,84628386370159656615223316),(1570,1531274456545697812),(1571,186922681573396),(1572,13135613051088314597396),(1573,1603343596663447593),(1574,12544222866020493402132),(1577,1121531560635834521),(1580,175926222757913),(1581,2398292924906760044552),(1582,3579051196402905620505),(1584,1531305793096949842),(1585,66526628192276),(1586,139102248345788),(1587,16846364856),(1588,66527702081572),(1591,66524413354022),(1598,7859159753297432559769),(1601,1121531561441239193),(1607,170427993702425),(1608,4612194984565083340848),(1609,4612235519711582486576),(1611,4612235516961259495449),(1612,12101573072442572177416),(1615,72845935074565467380719792),(1616,1531291499445788692),(1622,508963388446547988),(1623,209464213651492),(1624,563009333223645220),(1626,4464621025928092917792),(1627,7969952814327645249689),(1628,116011094679700),(1632,1112510068736827588),(1633,136903694753961),(1634,3984960620922673635364),(1644,16711614647),(1645,1121499673456353428),(1647,138001327235220),(1654,1261038133911388168),(1656,210015244755038),(1660,68727665008732),(1661,69827377963100),(1664,13577312604388260913200),(1665,188022193176598),(1666,68727597793372),(1667,68727597662253),(1670,1697925785170124868),(1671,208915598639149),(1672,68727597662267),(1681,8744815141316982169778),(1684,186923151433748),(1688,208922041376893),(1694,1144019321196298385),(1697,1878051627853226020),(1698,314468810017930061360973086726),(1699,106115691405438),(1700,572025880273846364),(1704,8892199938323523223592),(1705,195720318378052),(1706,544994934244581412),(1707,68727597793339),(1710,1612358493171146790),(1712,227053111009305),(1715,1531274456545304595),(1717,10330613552982870097937),(1718,262472608284849956899566780422),(1720,13135613051088650141716),(1723,34156139261161302376448008),(1727,139100905775148),(1728,95668787273831),(1730,1914161240856166448),(1733,16711688375),(1736,136901815623861),(1739,12544222866021097381913),(1747,1603411766048825385),(1752,3984938116670110089284),(1753,18611139252880031170941630281695674372),(1756,27917819952),(1758,153933305774087),(1760,16711688246),(1764,106115490046133),(1765,139101174423733),(1766,1657394489444884528),(1767,1531277205727518740),(1768,195720653922340),(1769,14093884496544566927454),(1778,9298028309594669809718),(1779,519972560624360835845756011787314062819334),(1780,1720444884227678255),(1783,1720444883153936415),(1784,1860086709849972795),(1786,1720444884831445023),(1787,572010482949873689),(1788,1139532212229275676),(1793,175926222905385),(1795,186922681524244),(1801,544997681681211424),(1802,3448953),(1803,14905536726140376105006),(1806,66528037314601),(1808,67628086165540),(1809,1396172513025007641),(1810,74960485212607560323104916),(1811,869298094457921684),(1813,153933775577095),(1817,238050777505821),(1818,10920801276951391404057),(1819,195720318050340),(1820,66524815925289),(1821,1333091880732401669),(1822,175928370536477),(1823,4685936918815864070185),(1825,195720317837347),(1826,846825342819697918683571273810),(1835,170436516528135),(1837,186923151433795),(1845,106115288703030),(1846,1878047776609304581),(1848,462830544142487055252367311834356084015120),(1849,4612235519709703151657),(1851,68725584339012),(1855,13135613063734309331017),(1858,1603350193397669929),(1860,4612235519711716933712),(1861,1720444884832075873),(1862,4612235519710038925348),(1871,66524144779289),(1873,508963386433052713),(1882,136903694753975),(1887,175928370536479),(1888,1135009372893569078),(1889,7859258841836089974932),(1890,1603350193733214249),(1903,3984938123267985260612),(1906,7121289990348245041297),(1910,1585336894333091920),(1914,139102919499964),(1916,111225344864155832655814697),(1920,136905707823257),(1925,1540401503171698713),(1929,1477255999693332550),(1933,815235105437220888),(1934,188022797279302),(1935,8117540287063797440665),(1936,65288783480752204265234568),(1939,33249260510085931900264473),(1945,210565000568940),(1948,12987070831177568067609),(1953,14021128846213328371780),(1957,69827377766485),(1958,1148554808674230453),(1959,1441205211434917905),(1961,29058670640),(1964,208915598680155),(1966,1860056473280585831),(1967,572025879736934448),(1970,982944339723124794798035222532),(1975,103366240133141),(1976,12618036863913096044569),(1983,12987070831177568526368),(1986,17114816570),(1989,208915598762029),(1990,15385147566806989971524),(1999,65288746528717261757423752),(2001,544961945942671396),(2003,66527701655588),(2005,13135613063733839429652),(2006,25502392427),(2014,103915996815404),(2018,1603350194404778020),(2029,1540287703718469705),(2031,16711614590),(2032,208919692550252),(2036,563017031214751780),(2039,196271215050844),(2052,196819494182950),(2053,229256563884124),(2054,12148170810),(2057,1531270608053674004),(2058,196819964190787),(2059,16712130686),(2060,65288783480757152201777297),(2068,65288783350116474090496036),(2070,76473671628931068318072905),(2074,1112518866104737967),(2076,99516339626068),(2079,12148170806),(2084,74356059205296692592320662),(2085,544994935452311593),(2087,572024229395660832),(2090,208915598680141),(2092,9187564022333042925728),(2093,4612235508165166833709),(2099,103366240927802),(2100,10330613552982870114321),(2101,13135613063733839470612),(2102,132507124736176),(2103,1878047776609345541),(2105,139104999809212),(2112,102765631471777038054629444),(2114,544992185465511972),(2117,13134644792562733621253),(2119,37782916796572980434305056),(2123,8117414157133011845148),(2126,102770132062947079298146342),(2127,139100905971740),(2129,106115422920873),(2131,572025880273756189),(2138,846777347407552660),(2139,900789752046608481),(2140,117108257234972),(2150,119857371897885),(2156,52178243294709244506054344116218904602),(2158,139103053717532),(2162,9224480051020600803506),(2163,140203773485158),(2165,16845856894),(2175,905319193217540233),(2180,1085497266528592017),(2185,7822176161817625894952),(2189,139104999866565),(2191,139104396091436),(2193,13423386765),(2194,69827109331003),(2199,1860043274644168729),(2200,4464548950738714566685),(2202,22951927815),(2203,227057674756163),(2207,1603338097897578532),(2208,23891640387),(2211,1441187617906696224),(2218,136903761535060),(2220,544988885588189201),(2231,209461327536169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2294276 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f41e286751571 0x4e4342426b8902 0x28dc13c41398cd6 0xa3446d82b515be) (w 0x4e434682fb0622 0x2ea4240880911e6 0x1c8c33b8345132a 0x19ac3d0806902f6)) (q (w 0x236a09cc50b1176 0x2ab4681900905ae 0x1f8c3f788230782 0x12041e2857d092e) (w 0x4e4342417b87b2 0x92c4d5850b0cd6 0x23ca09cc50b04ce 0xdc471424b89b6))) (q (q (w 0xbc80b8aed04cf 0xa364d582798cee 0x1434d8501209d 0x2414471818713be) (w 0xc341a88c050b2e 0x123c09c8995051a 0xb041b089aa85af 0xb3213cc27905ae)) (q (w 0x21ec34386650946 0xc34391842b05ca 0x30243328870859b 0x1c4216bc279061a) (w 0x1a1c4bd834d01be 0x167406042fb9d6a 0x2b1c40582fb097e 0x37e447181870a7e)))) (q (q (q (w 0x275416b84e90a5a 0x123c09c830d059a 0x9e439189df0b2e 0x9e4391876a8273) (w 0xc3416941398272 0x4e4035828c84f3 0xf3405d8c488273 0x11842c0849e851b)) (q (w 0x165462485910bb6 0x8c4e042cd9ba2 0xbee27288e285af 0x390a1dcc35105a5) (w 0x1a446d43c18b96 0x184a215c9771306 0x19dc0178461a02e 0x4e445d806911c6))) (q (q (w 0x131654d81399356 0x4e4262866106c1 0x276406182f68273 0x31c45d80af0272) (w 0xd863968b3c85ef 0x384c300855b0c75 0x4c4ea85af0512 0xb6416d82e503b6)) (q (w 0x21a44d587891c7a 0xc2c15986610cca 0x79c16982d1132a 0x216c53686290776) (w 0x217452c886714b6 0x218c3e888651022 0x42d44bd83610cfe 0xbdc09c89d90e46))))) (q (q (q (q (w 0xc9417b8ec31176 0x34444ca40138592 0x3b0c45d84f903ce 0x14164832505ee) (w 0x270409c89d90026 0x121405a84988027 0x6261e2818885a3 0x1c0a16cc39f0755)) (q (w 0x1ac4b042e58632 0x7ee0fd821c80d7 0x13241f385571659 0xf6481484811fb6) (w 0x1f1440b87ef078a 0x74c10ed13f103e 0x1ae03585ee85ef 0xd8647980691411))) (q (q (w 0x1ae03580e112c1 0x277a070cc831175 0x67c083439f80d6 0x38fc02644c5874e) (w 0x26ac495866f12fa 0x18b433b839f005e 0xbc4d583190d0a 0x41a1cfc677073e)) (q (w 0x258226dc3431aa2 0xc6426d84e1867a 0x1ac33b85f1073e 0x19dc03585f089b7) (w 0x444c3eb893689cb 0x641a18a891272 0xaec11d450b80d6 0x143425880110fea)))) (q (q (q (w 0x14fc1ec821d1fb6 0x130c45d83c50902 0x247434d857d1986 0xc64285898f12fa) (w 0x136c4ca84e51256 0x19c4076806b073e 0x263a008c06b0cda 0x19dc4d5802f05de)) (q (w 0x442648b2f00d6 0x9603580248023 0x30210ec6b109c9 0x270409c831905ee) (w 0x2774286423b9176 0x8ec49c89270a7e 0x30445d806b06aa 0x139410e89610632))) (q (q (w 0x42211dc4e51662 0x41e2628107055e 0xaee272831909c2 0x3841e284f90d79) (w 0x1d64035901713de 0x132070c6950bca 0x3844f6893705ee 0x18b44b081390182)) (q (w 0x8ec2728319043a 0x17c2026c2bb132a 0x1ac33b804d1256 0x9a43c58670809b) (w 0x24ac18d801105aa 0x13466184c90556 0x7c45f1878a81c3 0xb5407083ab021a)))))) (q (q (q (q (q (w 0xaac495831b0022 0x3860268cc30992 0x11e420983a320d9 0xaac0fd82d90082) (w 0x14ac26482e5085e 0x24ac66182ab01c2 0xc6c4ef802f1356 0x19dc00882d5009a)) (q (w 0xcf4083401180d6 0x13658b80c08083 0x4402681fd0339 0x241a026c0c112c2) (w 0x123c01380fb166a 0xab2013c1fd1fbe 0x22ec6e08e230a7e 0x3040268fdf004e))) (q (q (w 0x369a013c0251356 0x319c3f486c714ba 0x4e44c683551a52 0x944d580c10afa) (w 0x2e427d8d8b0c22 0x9c01289ab1176 0x21842518c08804f 0x198432e84bf13da)) (q (w 0x26ac01386850d16 0x9e4b0804d004a 0x238a026cdcb12f5 0x9c47140e18022) (w 0x43659e80278022 0x330c5c383f3099d 0x3044b08355021a 0x123c01289ab0022)))) (q (q (q (w 0x43428a8936821b 0x38401380251356 0x27b43dd8f26821b 0x2e1c20b853f131a) (w 0x9c7ef89370556 0x26ac060857d01c2 0x1f0c236419d804a 0x2724294878505b2)) (q (w 0xaac5668b87097e 0x304008806b1986 0x22ec59e80251356 0x9e013810d033a) (w 0x6bc4b0835320b1 0x40b2086c915126e 0x22ec34284810fae 0x9c01289ab09ba))) (q (q (w 0x944d58027021a 0x200c4b0410d8182 0x2944b0419d922a 0x74c2dd40a5833a) (w 0x3044b0897b0272 0x9c052801111c6 0x22ec08680251356 0x17f2052c02709ba)) (q (w 0x15f44b0813903a6 0x4447180c10172 0x29401384dd1176 0x1fbc7b88436821b) (w 0x2e462387e312c2 0x6764798937131a 0x198410ecb5712c1 0x67401289ab0d0a))))) (q (q (q (q (w 0x22ec052810d19b2 0x1a2c013801109ba 0x9601386671382 0x25ea013c60f0da5) (w 0x3d2c012404f809e 0x1a2c25f88bb0cce 0x1142052cfdf1382 0x2582086c109036e)) (q (w 0x1fbc7b8419d8272 0x30454a881712f6 0x6742f2896114c2 0x22ea052c025014a) (w 0x3f7c3ac80a50ec6 0x3844b080250272 0x1ac33b88bc804b 0x29601288970022))) (q (q (w 0x940528301009d 0x1ac4ef801111c6 0x2c407a401189ca 0x16aa027c0d9004b) (w 0x216a035c1d30bca 0xbca052c67d225e 0xf4421c83ef07e2 0x185c4e080b1820a)) (q (w 0x30fc05783228183 0x228c1d281750642 0x14dc79c890506ae 0x442d386ed0cca) (w 0x41438782d501da 0x20440fe86170182 0x30633e886710ca 0xd741b883570465)))) (q (q (q (w 0x240c09e40d9820a 0x3e142a940e191fe 0x204479c88130a6e 0x38207ac67d10ca) (w 0x1fc06c80f503aa 0x3041bd81a706f2 0xdc433e885b14da 0xa4a060c10506ba)) (q (w 0x22344578a2310d2 0x1fc07a890711fe 0x1ddc42d8a6d0c5a 0xa4a070c67d10ce) (w 0x22bc5118869099a 0x3ce448388ff111a 0x3840d386ed0a6e 0x1ddc42d8a6d0c5a))) (q (q (w 0x19f4432881110ce 0x4141ae8371071e 0x20ba070c6170162 0xf4c27488bb2072) (w 0x5d4275855f1efe 0x1bb445180f70a6e 0x36207ac357020a 0xc8407a837b06f2)) (q (w 0x3040708357081e 0x4430b80a50162 0xb540fe89df01da 0x29633e88651022) (w 0x19e44328811158d 0x43740c384e90163 0xc2443840c196f2 0x30447140d9967a))))))) (q (q (q (q (q (q (w 0x276429e80c18976 0x30e433285eb0022 0x38688f87230d8e 0x19fc42d8d610099) (w 0x4429e89d9132a 0x447c39186c71872 0x1b6404187ec81eb 0x17ac15288e30616)) (q (w 0x447c39186c70d4a 0x30e429e80f501c2 0x20e88f87230d8e 0x3862ec8caf0e89) (w 0x3c74259832d060d 0x444ec40f59ada 0x4f612483ac81ef 0x216c3f7811901c9))) (q (q (w 0x188a08cc85d14b2 0x1a74423419d8542 0x1b60368e168467 0x33c20a2c0690289) (w 0x41aa11dc4770e9e 0xa965af8a5913ba 0x32da156c3bf105d 0x14e43fd42bb861e)) (q (w 0xb662b1855f083a 0x10a15dc4c10575 0x4343cf404380e6 0xb960db881c821b) (w 0xea2177c82b067d 0x223c4d242f3868e 0x1d940f642f791e6 0x29c033875b1c86)))) (q (q (q (w 0x219c42e877716be 0x2412033c5dd03a6 0xc347ef430195ca 0x1960328082860f) (w 0x3402041c1af1209 0x24121b8c27f0bc2 0x3e7c08c439f8a42 0x1a2208cc4c7008e)) (q (w 0xd5c48243a38636 0xf4600889d486af 0x45541f7cb2f0cd9 0xa7c1e483ac87e3) (w 0x1c404c8f2087e7 0x19bc00882990af2 0x39204cc1b50632 0xd8c12d86bb0a86))) (q (q (w 0xa660da83a7075a 0x241204bc0970229 0x13241f741159776 0x1a3c2ff86ac87df) (w 0xfbc00285d907e2 0x6141ac43ef93be 0xd5410e8ae50cca 0xbc4b083131356)) (q (w 0xfbc1f8848f0cee 0xc6428f435993be 0x189c04c43199356 0x1e8460490a30532) (w 0x4418989ab06aa 0x13244ef8677005e 0xbc18c89610d4e 0xfbc1ac89df0cee))))) (q (q (q (q (w 0x26417482b08533 0xd8c244825b1a7a 0x107c58c81b5075a 0x4e44d583550f42) (w 0x132414c89610626 0x19dc017801106b2 0x444ea83ef13be 0x123c39e89aa8133)) (q (w 0x31640bc85e88533 0x296c5458403072a 0x38a158c86710ba 0x1c02061c0af0186) (w 0x13e435f40e38836 0x2642658f4c8633 0xd660a086f28133 0x19f21b1d11b07e9))) (q (q (w 0x309415a81350472 0xe5618289de8473 0x2e521f7c4d512f5 0xfc660385ed0ace) (w 0x1a44dc809d1359 0x19cc2a988e30856 0x29441f886e71176 0x186c00886a10bda)) (q (w 0x1f147898112813b 0x19fc6318865015e 0xe240b88b9509d2 0x2744e083d908a6) (w 0x19cc221857908e2 0x172419988bb206a 0x294437686c70dce 0xfc42a9861b0bda)))) (q (q (q (w 0x21043df409d8d42 0xf142be807d07ce 0x275c464896100ca 0x241427485b1013a) (w 0xf642298b950a4e 0x110c2bc84711382 0xccc45d90350ce6 0x1bb436386e70b92)) (q (w 0x186c00885ed14a2 0x1f635083f10aa6 0x69a04ec3c502bd 0xfc4376807d05ca) (w 0x15bc603407d8c36 0x1f62f68b9500fa 0x27044ec82110cfd 0x26ac03488e3098e))) (q (q (w 0x57e35085530022 0x7440b380fb0371 0x57c45d8b79097a 0x99c25e88ba81f7) (w 0xd24118816c82bf 0x1a844b082c10832 0x295c339826a82db 0xb9c274852702da)) (q (w 0x131c0d989c103a2 0x1f40af806911c6 0x3ec03986a10aa6 0x15f406e407d9356) (w 0x276413384c71382 0x26ac35085530022 0x1f603e86ed0c02 0x36c204ec09d13b1)))))) (q (q (q (q (q (w 0x172c1ec857d078a 0x22ec3508553172a 0x15bc2f784bd1382 0x1f603e845308e2) (w 0x1f603e85651729 0x270445d809d0609 0x99c1dd84c7097a 0x4403e911f1356)) (q (w 0x2cf41dd821480fb 0x2a5445d40dd84ce 0x2d7c06e89c100de 0x172c825867f10ba) (w 0x3dc4d58407223e 0x270207dcb9500df 0x1b9c310816104d6 0x22ec4d5826700fa))) (q (q (w 0x1a842a9806f14a2 0x19207dc0fb09d2 0x22ec0088961013a 0x15e40ba8a70813b) (w 0x2744e0847101ba 0x1941a48995056a 0x19cc363897b12c2 0x26ac03e855301f6)) (q (w 0x276350806f14a2 0x159c03786e10c85 0x12d432440dd813a 0x9ac45d40fb8c42) (w 0x7cc4e084e914a2 0x1a8403780dd01f6 0xeec04e854f0ace 0x1f44d58267064a)))) (q (q (q (w 0x2e54350806f037a 0x302c4b0406f80de 0xc2c4b0407d80de 0x1bc0da83c7013b) (w 0x10c203ec07d0d86 0x376359874309d2 0x238c5bc80fb9176 0x1f600889d900fa)) (q (w 0x1bc03e8c0912c1 0x12f41b2406f8d42 0x16d412e407d96f2 0xaac4ca8b3d03ee) (w 0x41c4bd863f04b6 0xc2c1aa836d075a 0x6d41dd8961083e 0x6bc10980cc820f))) (q (q (w 0xb2c3e980290cca 0x258418482ab06aa 0x447c2e5904b167a 0x372c4b0415f820e) (w 0x74c7d3838682db 0x25ec33f911f0b96 0x5c608388e302da 0x20ac0db804b03e1)) (q (w 0xaac18480290c3a 0x57c0b88b3d12c2 0x1f5c363404b820e 0x41e025821d0cca) (w 0x337a0afc7d70d99 0xd5418586c7019a 0x57c2938b7912c2 0x163a025c04b020e))))) (q (q (q (q (w 0x2762066c57f0baa 0x188a025c0110096 0xf343aa41078556 0x12c29e415f8796) (w 0x20f2025c06f13be 0x2d7c071406f83ae 0x89c3ea40e394b2 0xc5c2484171844a)) (q (w 0x6be1b089ba834f 0x17ec14f8c33048d 0x43619e810c8367 0x348a0dcc51b1209) (w 0x11d488441bd867a 0xdb439b879e83e3 0x99412e41f385ea 0x84614e83a506ce))) (q (q (w 0x1d5a020c30b0081 0x1d7a10ec39304ea 0x22b44824225856a 0x12f428884a68463) (w 0x254c28b425d8916 0x121c6dc426b84f6 0xa7c123429d84f6 0x11f442d424786a2)) (q (w 0x10842ca42cb8cfa 0xa240a242e5883a 0x13e442e8a591cb6 0x8bc04d82ec85cf) (w 0x87204dc2f5057e 0x277a10ed0551eb2 0x3afc10e422f8a9a 0x3dc50f421d9f5a)))) (q (q (q (w 0xcce32f8f1e860b 0x27521a4c72312c1 0x12f459343618096 0xc6e18d857686cb) (w 0x24dc4918271123d 0x4e44ec4367926a 0x40617f8100870f 0x11ca124c2510491)) (q (w 0x1a3c3694251898e 0x50e1a881428713 0x1fea0b0c4c702c1 0x9fc10f43c78762) (w 0xa062818280843f 0x26020c7c253031d 0x4e41914253803a 0x562be80148647))) (q (q (w 0xb621f8ce5b093d 0x19cc4ef42d98762 0x101e35489de8807 0x277a207c6ab13bd) (w 0xdfc4ef435d86ba 0x104e37289de86ff 0x277a082c10513bd 0x1b7c4ef44178c42)) (q (w 0x106e37189de8833 0x277a1bbc37713bd 0xe144ef435f86be 0xde61bc89de870b) (w 0x277a1bdc37b13bd 0xe044ef43838706 0x10e687389de8703 0x277a221c54f13bd)))))))) (q (q (q (q (q (q (q (w 0x1ba44ef44518dda 0x11ce37589de88db 0x113a23ac6e713bd 0x1b3c1c6444f8d9e) (w 0x4ae0958904871b 0x24121a9c3531209 0x69448243418682 0x6ae0d58904834b)) (q (w 0x24120a3c1471209 0x16c48241498292 0x66e0cd890480b7 0x241223ccd7f1209) (w 0x534482447d9f7a 0x53e0a78904829b 0x1720a5c14b1209 0x4cc02f405d8266))) (q (q (w 0xda6099836880bf 0x6fa244c1330a65 0x4cc0dd41bf8266 0x6ee20b846c8267) (w 0xfa212cc5dd04b1 0xf64656825901e2 0x2a5440f87c5078a 0x16c05040f18bba)) (q (w 0x42e41cf84ac8143 0xf661bf846c84b3 0x1f746fa80d50df1 0x390c17284670b12) (w 0x9fc05387c71c42 0x216c56885dd138a 0x1f4442e906f16be 0x219c3bb872110c6)))) (q (q (q (w 0x1b52172c1d30cfe 0xcc634d83310dee 0xfa612b8bef0f95 0x13ec245c35b0d99) (w 0x2bc66f449189d2 0x293c2488c45093f 0x19fc42e8a5906aa 0x74c3e98b3c895b)) (q (w 0x3eac2ca80af0963 0x29645af84ad0b96 0x27041e2867f10ba 0x258403288bb13b2) (w 0xe32256c04b0022 0xf0c39844b382ce 0xf0e2f384ff00aa 0x293c36686650181))) (q (q (w 0x12b43eb896101ee 0x1b043ff83ee8183 0x12cc1d244b58592 0xc2440382110052) (w 0x61c61f8b3d0556 0x1114057883f0aba 0x219c38784b50196 0x3044e0867f0776)) (q (w 0x1f5c4b0804b01ee 0x1ecc0ad40c1895a 0x1a341dd81a90c02 0x56e07b86c90cba) (w 0xfbc14b809b12c1 0x12c32e86c103e2 0x56e060815b01ee 0x13544bd87ff12c1))))) (q (q (q (q (w 0x12c07b815b0592 0x134402483f482b7 0x13544bd8343100e 0x56c060804b0022) (w 0x441dd832513b2 0x3060fb81ac8093 0x122058c1870161 0xd7442840498fae)) (q (w 0x6b6024815b820a 0x7c6201837708e5 0x26aa0fbc41708a1 0x11c458d421189c6) (w 0xdec1bc80e4852f 0x20c1a983ac87eb 0x12b641587ec888b 0x2354259c5f70209))) (q (q (w 0x12d6300806909c6 0x7ca25dc4e91a09 0xb2425441f386a2 0x12164c4bd018e) (w 0xc2c37944a98096 0x24dc04289ec8987 0x132615a8422898b 0x7de2b481f71055)) (q (w 0x6f2265c38712c1 0xf620dec2c11a8e 0x79c4cb43d98806 0x3dc2e584ba899b) (w 0x7da25dc04b000a 0x5020fbc82b06f2 0x19121bcc4510886 0x4041ac44cf8976)))) (q (q (q (w 0x38c5a044d185fe 0x137c227841281c7 0x113e25d85790c92 0x425a26dc4bb0c99) (w 0xe7c1d944dfa246 0x12270c83f08fa 0x14f4002407580ea 0x13ae20e83c689cb)) (q (w 0xeaa285c22d0669 0xabc1d5450d86ee 0x19fc385886a855f 0x1c8c36445158072) (w 0x12ec26b451b8cca 0x147e390876889af 0x1ddc42d8a6d03a6 0x11541e1452190ce))) (q (q (w 0x144cd900c8787 0x7740e6820a8a4f 0x41a401980d70df6 0x1c3405b420b8e52) (w 0x14b60da85788a53 0x4ae1a5812b066d 0x142a1a5c47d2169 0x4aa285d0eb0702)) (q (w 0xe4a095d0eb0706 0xb9e4338a5b05ce 0xbaa12fc25f05d5 0xfac16942eb870a) (w 0x344158867c8707 0x7441ea814e8563 0xe1622f8892829f 0xfd211ac2350911)))))) (q (q (q (q (q (w 0x6dc77243938552 0xe9c14a882a8a67 0x6ac0724539874a 0x6ac1a387968a87) (w 0x26a2a6c6af0336 0x116a04dc3770806 0x5bc228437586ea 0x3940d583a882df)) (q (w 0xb04285812b068e 0x12e426f445b86a6 0x20fc270839f105e 0x1386160850a89bf) (w 0xcd4239826306b9 0x12ca131d0eb08a2 0x15b432444b38c02 0x1ce4149450b8752))) (q (q (w 0x8363c8820d0a9f 0x154e0e884bb0c91 0x155e228844306b1 0xe9c1d6837b0281) (w 0x156e1858353069e 0x15ea021c4c10085 0x25c445444f889e 0x1d8204bc1b5098e)) (q (w 0x6e40b5455d8282 0xd3c84b81110296 0x1abc39b85388223 0x5ae11781f08297) (w 0x11b20dcc7190915 0x110c1a3448b9a8e 0xf561ea85728abf 0xeb41d3837b068d)))) (q (q (q (w 0x16c29890968adf 0x14c61fa846c80b7 0xf4e437846f07a5 0x20c6a38341074d) (w 0x405c18b824288df 0x58622181608ae7 0x11c442a84bb0c3d 0xda40738bb28b13)) (q (w 0x167617f834306b2 0x2da22b8c4bb0ae1 0x640d1882b01d2 0x14462888c9e81d3) (w 0x1f622d0c3170ccd 0x33e45a786910842 0x1404067915909da 0xe040dd4421831a))) (q (q (w 0x78400341bba1d6 0x15da003c20f040e 0xc4e4ec82078626 0x28c16d438192c2) (w 0x16340ea865705e2 0x29b41e28d550e12 0x21745af8a5910b6 0x3e342a485030d02)) (q (w 0xf14340885d14b2 0x258c1e2872685b7 0x138409580e485e3 0xd7430088508257) (w 0x2d7c3e88a950c6e 0xa24340885d10c6 0x308c26645038bb2 0xa2417887f30a06))))) (q (q (q (q (w 0x1fcc0f342f18bb2 0x152c0438638899b 0x1d243ed883708ce 0xf2c3298693136a) (w 0x45047a185a30d6e 0xa242ec863d0c6e 0x13a41ea814c8a07 0x18f422984cd0a06)) (q (w 0x1ddc5af8a8b0fa2 0x219c42e886314da 0x1764144867910b6 0x131c3f9847d07c2) (w 0xbe44bd43d5822a 0x140e3f9847d05a6 0x140a095c47d0255 0x2754178896107aa))) (q (q (w 0xf62178c3811356 0x138406083d5a1d6 0x306082835d08fa 0x3046aa8d57132d) (w 0x27c09543d998d2 0x80c1f6409f8582 0x3d4c1438a3908d6 0x15241db87490fb6)) (q (w 0x29b431683c50b22 0x2d7c52c886710b6 0x19fc43287c510ba 0x26fc09b89968407) (w 0x12cc33f809f0406 0x11dc153864c813f 0x245a09bc2c10256 0x22840cb81590146)))) (q (q (q (w 0x8a40f6832f0012 0x5347a9811d04ea 0x103427487670ef6 0xedc2c084970e92) (w 0x164424986570c9e 0x1ddc52c8b5f0a92 0x216c433885d0f32 0x42143d686810e0e)) (q (w 0x1fcc08a80ed078a 0x262f185d308fa 0x4dc00490b512f9 0x172c2e985e3013e) (w 0x258423e87f307b2 0x11dc153864a8013 0xb6a04fc2c10256 0x293404f89971142))) (q (q (w 0x12cc33f885d1516 0x29340608974813f 0x21745af8a8b152a 0x27e04f897d0d02) (w 0x4740c48bd31325 0x13a435a814d1102 0x178c2e9913507e2 0x296442d87ef0f32)) (q (w 0x28e33f885d16be 0x3064df8271132d 0x47486c40a38146 0x5343bd82bd1c06) (w 0x10343ea879914b6 0x39dc42d886709d2 0x25d476086811a1a 0x4dc051889d12f2))))))) (q (q (q (q (q (q (w 0x174c2f1858b0b0e 0xb4c17c809f0b96 0x11f400481d5039a 0x1acc08a89610fe6) (w 0x43fc05080e48013 0x110c0be882d082e 0x11c42bd85790976 0x4541788009098e)) (q (w 0xd9a004c9ab0702 0xb4c17c891d099a 0x1acc48d87f308fa 0x26ac1c080090cee) (w 0xe7c08a83d28013 0x275204fc4bd04b2 0x9641df809f0e4e 0xe0400488bb097a))) (q (q (w 0x2414e8b3c8013 0x2a2c26c40099356 0xf14340885d16be 0x1c6423c86c8813f) (w 0x427c36440a19872 0x289461c87190147 0x4560048961040e 0x2d3208ec5db07e1)) (q (w 0x1f44107863d010e 0x19ec43388630eee 0xa242ca83cb079a 0x240508004810f) (w 0x4de1ae88328143 0x13120a6c0670d01 0x2e4c04341598bba 0x74c076815907c2)))) (q (q (q (w 0x26ec51082610bba 0x21e05081150012 0x28c4ea8e1d12b9 0x4540438c390e32) (w 0x246a043c0090952 0x24dc61c87190146 0x262f78009010e 0x29b43bb906f0a3d)) (q (w 0x216c433885d00ce 0x179463486811f4e 0x74c70a88450b82 0x11f43f990b4810f) (w 0x45626388568143 0x16da0acc07902c1 0x20dc01e80630112 0x176468240638e2a))) (q (q (w 0xf14224905a8113 0x97c19d41618bca 0x100c87583d506fe 0x7b6283808883ab) (w 0x80e283847b1381 0x9b457881750229 0x215432585cb0976 0x2122114c471020a)) (q (w 0x3941eb83f705c2 0x105c0d0859b21fe 0x208c0be882d0c02 0x341442d85cb0bca) (w 0x564114857d0cfe 0x275410184c708e2 0x24283831303da 0x5f64b088bb1356))))) (q (q (q (q (w 0x3874101c3610009 0x238c4d5817d0702 0x5f64d588bb00d2 0x26ac4b0829d070d) (w 0x14242f18d048453 0x5e60bc8a6884b3 0x97e4c988a10ead 0x97c34a8df104e1)) (q (w 0x4d413a825902f2 0x26cc27a8fad113e 0x217452d8a8b090e 0x25ec33f885b10ce) (w 0x2411489611502 0x3aa004c17d1356 0x5d4089811b05c6 0x83c221802b0722))) (q (q (w 0x296c3bb847508da 0x165403e88210b86 0xd9419983bf173a 0x177461c8b7914a2) (w 0xe1c512825d03a6 0xa244b08207018e 0x5f400484bd1356 0x28940258a1e80fb)) (q (w 0x2403e8961040e 0x30e41a4821280fb 0x80c247826112e2 0xb2403e800902fa) (w 0x264d5826702fa 0x17d203ec4430af1 0x2459e4113858e 0x1fcc59182d28013)))) (q (q (q (w 0x4ae160812a8237 0x1c0209ac1ef05d5 0x19e442e8a5916be 0x1614328816082f3) (w 0x100c09a41618a0e 0x5f618d89d8826b 0x188a0f7c30f0461 0x7bc4b042299152)) (q (w 0x6760ce89c083df 0x27540ce85cb1a09 0x7bc283847b0112 0xc0c08c419d82fa) (w 0x67400241198342 0x22ec03488e31176 0x6862838d04833b 0x97623885710c45))) (q (q (w 0x676004819d1355 0x97e00483a313b1 0x85414d80c50209 0x276210ac47102b2) (w 0xe0c4cb427187a2 0x26fc15882390fe6 0x85404f897d1162 0x2a4c4ea8961061e)) (q (w 0x4644e0421583fa 0xc0c15f81350cf2 0x2410a809f12c2 0x27e002825f1356) (w 0x22ea060c0c112f9 0x26ac17d819d013e 0x4660f287d4813f 0x4d6034817d11c5)))))) (q (q (q (q (q (w 0x7bc12084471381 0x22ec09a806911c6 0x22ea0bec0091356 0x2600489ab026a) (w 0x5f44d5804b0811 0x23c2004c09f0012 0xb24004409f806e 0x26ac01b88e312c2)) (q (w 0x4d617f854c8013 0x25ea0becd4708b5 0x20ba0cec3530136 0x12e41d94215a246) (w 0xd4c41f9097042a 0x405c54d8960842b 0x157c13142398012 0x138441582ef0752))) (q (q (w 0x9061a88d470582 0x276212fc82b0751 0x3e467642398472 0xd4404d40f981be) (w 0x201403880ea84c7 0x4332038c1b5097a 0x43ac16181d502d6 0x100c2ce83690d76)) (q (w 0xbfc1bb83ab074e 0x185c4ea40eb836a 0x75618588e282d7 0x1f213ac477089d) (w 0xea431e834708a6 0xc840da84bd0b3e 0x256c6a385550a72 0x218c54587d1149a)))) (q (q (q (w 0x19dc33d85d910ba 0x9d41fa407d85aa 0x15ba13ac1b506f6 0xa1e1a881b50616) (w 0xa6e004896111c6 0xd74203843908d9 0xb0e6ab895a8563 0x246a385e50602)) (q (w 0xb6e6ab88dc85a7 0x242f28d4705a6 0x2114292861885a7 0x74c4148e1509d2) (w 0x45426b864885c3 0x12cc0ac84710282 0x2144b182e112da 0x4562f280091176))) (q (q (w 0xb86004830112c1 0x83c3ad908b00c5 0x21143bb8b5f0e9a 0x3854433885d09e2) (w 0x74c2f2867b1052 0x23bc259837880c7 0xea41368cc500c6 0x23a404288d906a6)) (q (w 0x238404181d30bca 0xe7c10a88d880c7 0x20c16982e100c6 0x18e14d82390012) (w 0x309c209858913a9 0x27043c784c704a2 0x21403588291962 0x74c2f288bb0a0e))))) (q (q (q (q (w 0x50413a421587ea 0x1c44b6425186f6 0x123c25e826104a2 0x241fa82d5042a) (w 0x412c0ad40718472 0x351c03882da842b 0xa6c11c85e50012 0x5640a0407180c6)) (q (w 0xeac41489c113aa 0x22ec1858507010a 0x6d40e985e5022a 0x2742ab40858012) (w 0x123c13089d50966 0x238c11c8009010a 0x2cf414d806300e2 0xbfc4bd4063800a))) (q (q (w 0x2161bb895880e3 0x110c1a380710755 0xc7c0fa4071836a 0x101c15182950c2e) (w 0xbfc0f8850d0cca 0x6d4038845112f6 0x1c60048287010a 0x45604183570751)) (q (w 0x1c6031807111c5 0x25f2080cd810201 0x12f426388bb02c2 0x15409086048283) (w 0x195c2bf858100a6 0x262413f80e10f02 0x214180814104a2 0x25d4760889d12f2)))) (q (q (q (w 0x18c0048d4706ee 0x21603881d30bca 0x256a090c30112b1 0x11bc1d383530192) (w 0x18c11c81210a5e 0x3260428009036a 0x564082873f12c5 0x13441ac855703b6)) (q (w 0xbfc1d3835312da 0x179403180c90242 0x1c40e98009036a 0x7b445d40c9810a) (w 0x4864bd80eb0592 0x155c22186410a59 0x50418584c306b2 0x27520a0c9591312))) (q (q (w 0xafc82480e706b2 0x50420182ff01d6 0x8e404280c90242 0x2cf4004807100c6) (w 0x3c2a031c00511c6 0x2e43f240718a6e 0x2a2c7f040858a0e 0x1764064c67b10ba)) (q (w 0x3ae0048d4701cf 0x8e2090cec1181d 0x361443140eb81d6 0xd1c221868108a2) (w 0x506004811504da 0x7841c580af0765 0x3a7c0ba85690ad6 0xd4422183470752))))))))) (q (q (q (q (q (q (q (q (w 0x9b41af825e82b3 0x114430086370bee 0x1f448a08e4302b2 0x218c1a8870f16be) (w 0x19ec03e886710ba 0x904090407d8bb2 0x21445d807d12b2 0x18c00480eb0282)) (q (w 0x258203ec5d90472 0x2403e80eb84c6 0x29b43f7807080fb 0x154a038c67f10b6) (w 0x1da2090c4b308ee 0x21a41498e3b13a6 0x4844d082b51446 0x219c5368777003a))) (q (q (w 0xe3c038867f10b6 0x1fc1bd83471a8e 0x742038c3f5036e 0x1c44bd412189b6) (w 0xd4419040718012 0xe2a0a0c3ab0752 0x12cc2858e5b0782 0x22ec4ea85070172)) (q (w 0x1c3c52c8b5f077a 0xd4433f886710ba 0x15a40ba811512c2 0x504415824d0ad6) (w 0x19dc0768443068e 0x17dc4c4411592f6 0x566300841706be 0x564415816b0281)))) (q (q (q (w 0x24038811508a2 0x1f407580ed0cee 0x1c6004823900c6 0x2cf203ec4770241) (w 0x21c3c9407180e2 0xddc4c988a112ea 0x21cc526827f1a8e 0x303a043c5e51c2a)) (q (w 0x1804043846d0d1a 0x31a4422835d0f9a 0x21e0e985e51c2a 0x29b40ad8c8f1311) (w 0x412c33f8fa710b6 0x3ae04381d30bca 0x3ac004411586ee 0x48604389d481d7))) (q (q (w 0x39120acd04b0209 0x25b432a82bf05ea 0x21743f78b5f1d0a 0x14dc10a867f10b6) (w 0x2408a80870bca 0x18c03880eb0806 0x56409040878472 0x2408a808708a2)) (q (w 0x1c42f280630472 0x23c2031c005167a 0x10540d383ab062a 0x21e1bb80e900e3) (w 0x221c075c3152031 0x5842224115836e 0x168447488e512c2 0x4544788573062e))))) (q (q (q (q (w 0x21c1fa84cb082a 0x21e00480630886 0x15ac47890170c5d 0x240438071036a) (w 0x25ea038c44300c6 0x26542b988bb038e 0x18c4ec80879a8e 0x1a2a038c00900e2)) (q (w 0x110c18b81a70ad6 0x24031807113b2 0xbf4074850c80e3 0x24221841500e2) (w 0x11144b0407180c6 0x416c4724115862e 0x22ec09c82070a0e 0x16842b9811512c2))) (q (q (w 0x265434a837b082a 0x5ea043c0871a8e 0x45647488e50a0e 0x20c08a8c971175) (w 0x14ac18d84b70756 0x1144239868d080e 0x15cc80b8011010e 0xc5c1e885d90b42)) (q (w 0xeac20384b6810f 0x3a40f8863308a2 0x4418b808706ee 0x24031807113b2) (w 0xe940d1815080e3 0x17941614087874e 0x4861848960822b 0x4520a8c00900c6)))) (q (q (q (w 0x105422283571a8e 0x544299807106f6 0x45600483f500c6 0x2752075c4bd01d5) (w 0xd444b0415981ce 0xfd403181510a66 0x6dc07541618012 0x3ac2d988dc81d7)) (q (w 0x3ae2f281a11176 0x303c32984231d81 0x10fc02f40eb81d6 0x19a202fc4150dde) (w 0x132481f82cf0942 0x17c26988e3132a 0x11dc14b8649089e 0x5841b480eb13aa))) (q (q (w 0x10640a88533022a 0x1c433b841b0826 0xdec20a83771a8e 0x241fa81b700c6) (w 0x351c0ac807080bf 0xdec20a807d0012 0x241fa81b700c6 0x428c4b0405f80be)) (q (w 0x170470a884480fb 0x105422184510c02 0x18c00483ab04da 0x39a075c07100be) (w 0x1c4031800900fa 0x1a5411088da81cf 0x198c236411591ba 0x118c45d8cc1094a)))))) (q (q (q (q (q (w 0x2d7c2c683bf022a 0x19fc42d885d14b2 0x15b432485cb0afa 0x20c0fb84510ad6) (w 0x144c37983ab082e 0xaac0ad807d02a2 0x18c00480e713aa 0x275202fc05f00e2)) (q (w 0x143414f82ab01d6 0x2402f82fd01d2 0x276202fc00500c6 0x18e0048961061a) (w 0x3022038c09d0011 0x1c4471832101f6 0xe7410980630cee 0x18e02f8c390012))) (q (q (w 0x169457090730be9 0x2762e185f480fb 0x39e221856905e5 0x405c4ec84311175) (w 0x13a438c80e708e6 0x238c1e482130d92 0x2461c806300e2 0x170c16240e780be)) (q (w 0x27452740e98d8e 0x1b24291807d01d2 0x18c23687d70096 0x39c02f80091872) (w 0x38c493407d845e 0x3a64918891126a 0x74c751855912f9 0xea44ea826d01d2)))) (q (q (q (w 0x15942b388bb06c6 0x172c27487190ad2 0xd545278c090426 0x405c1ae8321018a) (w 0x1c4471804b00fa 0x17c0048c3900c6 0x41cc04e407d81ce 0xc841aa8a4f013b)) (q (w 0x1f42288473202e 0x24031807101ce 0x18e02f804b1872 0x2582038c09d0d8d) (w 0x484004806305ea 0x1c640a740638012 0x11442b486c880fb 0x21e61c83a7010e))) (q (q (w 0xa8c04ec2dd0be9 0x6dc52783ad20e6 0x2404383f512c2 0x18c02f804b1872) (w 0x26004805f0fae 0x27b2025cf4f0439 0x2d7414e81af18a6 0x405c59e813913aa)) (q (w 0x384a02fc8bb0022 0x1c5c06d82570302 0x1a0c31b88830e92 0x396c2d186ad0ede) (w 0xa0440887d1150a 0x218c3bb8a591516 0x1a04433885d10ca 0xa7401185d9070e))))) (q (q (q (q (w 0x2892031c28909f2 0x17c45d80631c3a 0x244b08b3d1356 0x3166108d0e810f) (w 0x238a06dc38704f6 0x11f4095805b0fe6 0x1ec445082e681cf 0x1f62074c85d1516)) (q (w 0x158c23d84ed22b2 0x168c07480e7031a 0x2a2c14088111cb6 0x1a0442e886514b2) (w 0x22ec27c80db02aa 0x1e2409b8b5881b7 0x12cc07380e9934a 0x216c5368e3d131a))) (q (q (w 0x38e433e886714b6 0x36e4ea80db144a 0x247c4338e3301cd 0x24d4068808b0cfa) (w 0x248c4488937123a 0x22ec02f808701b6 0x17e00489611356 0x6bc4c68ea30935)) (q (w 0x27545ae806313da 0x22ec0088b3d0272 0x22e4508144810f 0x350c1e281ff2139) (w 0xf2c07740d194b2 0x191c5af88351c86 0x26cc1cc826d01a2 0x6344ed88cd0c5a)))) (q (q (q (w 0x2d7c27d849d05a2 0x312068c45314b2 0x3161c3827b09f2 0x296c28b87f31605) (w 0x27b424d8c4b1042 0x289400889d516ba 0xe1c13d80c5035e 0x26ac45d800912c2)) (q (w 0x108407340db80be 0x8641e2808b12c2 0x396c54587b102aa 0x1a0442e8a5909f2) (w 0x8c2073c96100c6 0x1a044338a5b1c7a 0x39c0d785ad05f2 0x2584340886714b6))) (q (q (w 0x26ac45d800901b6 0x275202fcb3d00be 0x36e30081050f9a 0x39e13d85e5211d) (w 0x69427a847b0fb1 0x6fa03fc5a300fe 0xb041a2812b00f6 0x1fc045807ba1d6)) (q (w 0x296472d828101ce 0x158c42e8a8b0f62 0x13e434088651022 0xa9c323408b82ea) (w 0x10ac25a807b2016 0x158c229808b11ba 0x219454588110f62 0x18c34089d510ba))))))) (q (q (q (q (q (q (w 0x13e407384cb12c2 0x17c0ba88bb0012 0x5d44e1408b9356 0x13ec0688b4e81d7) (w 0x29b40ba807b034a 0x21744338a5b10b6 0x12cc07484b30cfa 0x29b44b081af01d6)) (q (w 0x19f44338a5b10b6 0x451c51288bb131a 0x289433e886714b6 0x26ac0458961010e) (w 0x1ee02f81750012 0x2db40df80fd0695 0x100c17c821b00fe 0x396c1408a8b057e))) (q (q (w 0x20442b1885d14b2 0x5d427c868110ca 0x2584062806311c6 0x18e0ba88bb01ce) (w 0x27b424d8ae91895 0x9ec00889d516ba 0x282008c387144a 0x219c52d81af1c7a)) (q (w 0x219c52d91470d02 0x6bc4b080110d02 0x5d445d800900c6 0x2cf403d89ab00be) (w 0x1e945af8e848023 0x1dbc82a864f0f92 0x45bc2f28f8b0d72 0xfac2cb89d71192)))) (q (q (q (w 0x17e13d85e50a1e 0x179402f8c231329 0x12a02fc38704f6 0x264c33f886714b6) (w 0x43c11840639142 0x12ac2609123212e 0x11f40638cb90766 0x291c5c5806280f7)) (q (w 0x55403d84e900c7 0x1404031407f8012 0x17c0aa889f00fe 0x25844d580110012) (w 0x4659e800511c6 0xa0402281830fb1 0x1c3c05c8c5d010a 0x2a2c2d18a5910ce))) (q (q (w 0x2194408856310ba 0x11628081870d02 0x158c2d184eb1e85 0x171c008405f8ede) (w 0x18e3e887c68023 0x1fe01c875d1c69 0xa242e58d010025 0xc40e6811c810f)) (q (w 0x39fc77c8c9917de 0x2d7c52c83c51a86 0x21c36584e90026 0x1f4443287c50e46) (w 0x219c3bb8a8510c6 0x27544d5868110ba 0x30e44b0838700ca 0x26ac13380090022))))) (q (q (q (q (w 0x20fc03d8e248027 0x2994391813921ba 0x4c45d8961070e 0x4e4d580110012) (w 0x11b4018c17308e9 0xc4158407ba02e 0x1ec4c58ea306ba 0x427c05187f3216a)) (q (w 0x1c42fa88e31872 0x30e400490730d8e 0x2584009862d213e 0x1b2018c2710022) (w 0x307c37f89b51ba2 0x21740338a6d16be 0x9ec3408fa710b6 0x2fcc0e98c690c62))) (q (q (w 0x19e2ee8e15108a 0x31a41ae810507bd 0x275434086c70b96 0xc4033909f1872) (w 0x74c4d5827b0012 0x4600889610026 0x8ac15e869f023d 0x1de437a87490e0a)) (q (w 0x71401e87150e26 0x9542de80530762 0x165421480a70c6e 0x1f44028823f048a) (w 0x1e643bf8b5f0ee6 0x1e943d387a90036 0xe6c1358c5b0f46 0x17740c681d304f6)))) (q (q (q (w 0x1b1c11a86c88063 0x3f7c4ec4067a0e6 0x26ac018801080db 0xc613880090026) (w 0xc203dd01715d9 0x26ac00980112262 0x1eda008c5c70012 0x20440c18dcf019a)) (q (w 0x21943878a5916be 0x61c340886710ba 0x1c1c1e584fb18ba 0x2cf2009c1d30172) (w 0xf2c41a40118022 0xcb42a08bec8063 0x440f78266810f 0x405c780408b9356))) (q (q (w 0xdc47180a193b2 0x44004808b14ca 0x2c74442408b9356 0x28e4b0801103fa) (w 0x27fc24083cb01e9 0x20441948223044e 0x3fa40ca87990fde 0x1a545f0886d10ee)) (q (w 0x1ef445889bf0632 0xa0c2ee840b13da 0x1c6c01d40c5856a 0xe5c6a98795032a) (w 0x210c52d8b5f106a 0x2bbc22f8d77109a 0xb5c4ed89ed078a 0x177404080c503ae)))))) (q (q (q (q (q (w 0x27640fe80690506 0x4405183eb132a 0x25844d5808b0012 0x308418c403b9176) (w 0x22ec034803b11e6 0x22c14185dd0012 0x405c21a403b9356 0x2764034c83f15aa)) (q (w 0xec00881fd163a 0x3094125408192c2 0x20fc66d83eb132a 0x4401d8081013e) (w 0x25844d5808b0012 0x8c200897c8077 0x204200898c8103 0x1fcc5e280691176))) (q (q (w 0xec4ec83110012 0x26ac13389610022 0x52463e403b84e2 0x23c26084a7207e) (w 0x22c54989aa80d3 0x13e468340818076 0x2ac1ee8394811f 0xc3c1c180c1013f)) (q (w 0x27544d589610fe6 0x24045803b0102 0x45a051c2d50022 0xb5405180470982) (w 0x1fcc187808f1176 0x24045803b12c2 0x27c4e040478022 0xec04089d51356)))) (q (q (q (w 0x11c03480090116 0x1fcc04788bb15aa 0x22c01d8961061e 0xc7400280110012) (w 0xee004803b1356 0xdc47180a10021 0x444a48960806f 0x7ea008c5ef0076)) (q (w 0x794395403b97b2 0x445328036808f 0x33a008c9ab0012 0x115421640378bca) (w 0x5c4194405580aa 0x1fac62680bd00aa 0x194424184850f32 0x3b7c40b881f1036))) (q (q (w 0xf1427d857d152a 0x8f434f865a80ab 0xd4c08d40698906 0x7f41c789610103) (w 0x23e5fe80108117 0x302404fc43b0139 0x2860088c39149e 0x76437a80870e49)) (q (w 0x29644088a3505a2 0x276c4c687ef1046 0x21940e781d7119a 0x31a401b885b10ba) (w 0x17742be84fb0cf6 0x258405080191176 0x44045808f13aa 0xaea043cbc70012))))) (q (q (q (q (w 0x21e4b08087064a 0x392045c35b074d 0xddc21782af0202 0x21c59e408f85fe) (w 0x2ae20b808e8147 0x3061bd855d07e9 0xc12062c5010249 0x33e4b080110132)) (q (w 0x30e452785cb18d1 0x412c2f2800481a3 0x2634062897481cb 0x1e4207855081cf) (w 0x3fbc762407988a2 0x392074c5e50a02 0x33c05181d301a2 0x442067c9610022))) (q (q (w 0x87c1fa80930056 0xd3c3f983a7075a 0x26c4c581e30616 0x2c2c298409386aa) (w 0x6f404980670086 0xd5483980710bea 0xc2c0048c39149e 0x26449a80cf0c5a)) (q (w 0x10e043801112c2 0x54c52687f306dd 0x28947e2881b10e6 0x2449a81d30086) (w 0x2641858087071e 0x33c2ee801112c2 0x19e713897a8087 0x1774021904b0145)))) (q (q (q (w 0x8c4c14043819e 0x27644be898d1662 0x7940e4882080e3 0x1bc3ea8171227e) (w 0x175409f80b5017a 0xf1403480550bce 0x15615a857d09f6 0x9b410b81db2011)) (q (w 0x67c1d340698c7a 0x284037c0c1074a 0x258400883550616 0xe9c1c983ac810f) (w 0x24e185834f06a6 0x2cc445d84fb0c0d 0x9f2050c45f144a 0xed43cc83c31192))) (q (q (w 0x73c0eb82370c06 0x2ad4436887500f6 0x22ec7f48c931d12 0x8c34a81530a02) (w 0x265415a80930142 0x117c2ee857d2146 0x275400c80711382 0x10c4b0808701ee)) (q (w 0x8e59e80090022 0x156c038c0370009 0x4404389610012 0x441c7808080f7) (w 0x258402189ed006e 0x2060048023010e 0x218c41187d100d1 0x20433c845f10b6)))))))) (q (q (q (q (q (q (w 0x2403d89d50bba 0x8c00889610616 0x3144ca4023967a 0xdc450f855b0082) (w 0x2894762881b108a 0x209c4f6406993d6 0x1e4236407b83a6 0x100c1bb808f0156)) (q (w 0x1e40ae80e680f3 0x209c510855b0082 0x1184034807b09de 0x21c01181fd03a6) (w 0x44004804312c2 0x11cc0b485428047 0x351c1a081bb0752 0xb4424a4041a1d6))) (q (q (w 0x5ba021c4fb0172 0x198441d83350c2a 0x351c87583410082 0x293c07b809c8083) (w 0xea034c35520e6 0xa41d283f5012a 0xc241aa809b0556 0x258461c80688077)) (q (w 0x6ac1fa40798022 0x412c01d8b3c80f7 0x27461c8a4f0b96 0xd548398a4f00f2) (w 0xee61c801112c2 0x1e61d2807b0759 0x66c1d3407b86a6 0x1ec154841507ea)))) (q (q (q (w 0x1b203dc3530612 0x2892036cb3d0612 0x78c2a38081860e 0x9fc1a9809b12f6) (w 0xec07b806d13aa 0x54a043c01112c2 0x275404380810b9e 0x258401d80f700da)) (q (w 0x2cf2036c0090022 0xec038808180f6 0x24036801112c2 0x10451189a480e3) (w 0x17541368a6d031e 0x19e48258fa310b6 0x17dc0e988cd11e6 0x26c4bd882703c6))) (q (q (w 0x2882020c35303a6 0x104413808789de 0xad4290404183a6 0x34c01286f0811f) (w 0xafc17a82ed00fe 0x23c073840306ee 0x2ef419381cb0086 0x17542f3885b03a6)) (q (w 0x217452c87772096 0x19e4433870f016e 0x12cc0b74025830e 0xcf41608337131a) (w 0x26948758d4702c6 0x233447989db004a 0x10407480870082 0x258401d806d00e2))))) (q (q (q (q (w 0x8e00880090046 0x961fa819b0115 0x275401dc02302b5 0x10e875848a8083) (w 0x13e4016800d0299 0x179470a8829108a 0x10dc4ec400d83a6 0x30240d6809e805b)) (q (w 0x8c0088c39149e 0x8c016406d92c2 0x2582016c961167a 0x54a038c01100f6) (w 0xec4ea8005148e 0x1c4016806d0012 0x2a6c512402d967a 0x8c1ae801100da))) (q (q (w 0x1ebc38e403b92c2 0x422c11180570a96 0x15fc3c1881b047e 0x3843c0887910e6) (w 0x10c4ca86950c56 0x226c3e680db08b2 0x13e4035884307b6 0x8c1ae80111176)) (q (w 0xb413f85dd03a6 0x15e02080090076 0x16543b784fd078d 0x2a2c0358c371ba2) (w 0x2134421877716be 0x1c613f85dd03a6 0x1e3c3b88a23000d 0x265434a84870f02)))) (q (q (q (w 0x1f3422c86010086 0x2a6c478807107b6 0xf8413f81d306ba 0x20fc713897b091e) (w 0xe144f5400786a6 0xc04003827911e2 0x441a98057107e 0x17740e989610046)) (q (w 0xec004802d04fe 0xf410740078082 0x1ed438b83cf1b2e 0x14c32a854b1072) (w 0x163c6e8859504aa 0x206c3e6823f048a 0x119422c87eb0f06 0x21cc3b8884308be))) (q (q (w 0x121c648860b10f2 0xec003850102a6 0x17740e980230012 0x1e016804104fe) (w 0x104006806d0009 0xb400380090046 0xa8c0128346800f 0x4d2006c35700f2)) (q (w 0x6c41fa402386ae 0x9618a83f3114e 0x1222016cbfb13d9 0x9459e403b830a) (w 0x2541fb402591c6 0x112c19283f50946 0x270418483f3114e 0x1b6c45d8b3d0776)))))) (q (q (q (q (w 0x204465a856308a6 0x3024274868110ca 0xe1c03289d51872 0x240128081030e) (w 0xe1a012c0070022 0x754006403d800e 0xd44839803a801b 0x360068c391812)) (q (w 0x3400887e111c5 0x3600380110012 0x5f44ca84c912f5 0x1b6c45d403b84c6) (w 0x163430182d88083 0x14a465a857d0bee 0x204442e8b5f030e 0x323a021c67f10ca))) (q (q (w 0x10c1ae90e50566 0x25ec33f885b14da 0x1042478ef513aa 0x9401e800d0076) (w 0x302483985cb09d2 0x293c03282630f72 0x1c1a880091872 0x364b080050022)) (q (w 0x25412385c50365 0x351c1fa82490122 0xc241a88165075a 0x8046e84025853e) (w 0xa446e78e710e76 0x6ac02d403b9ad6 0x238c1858230807b 0x10600389610022)))) (q (q (w 0xc2c037808913a9 0x238c1c3850106a2 0x258400680090082 0x132a020c011000e) (w 0xc2459e4043800e 0x44040896080a7 0x351c409891e80af 0xd4430b8025074a)) (w 0x2cec064402580a6 0x15c01289d50bb2 0x34004804300a6 0x96008800712c2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,66498742336049359281397801),(1,163421384845592134983488684036),(2,2064508),(3,1032237),(4,1032288),(5,1333091880732508165),(6,1032316),(7,314474553079610977658465492998),(8,1572990),(9,2454448889930239415888800089612313),(10,1603347995045978117),(11,66498742336049359281422377),(12,106115154387097),(14,20804198407),(16,196819494387719),(17,869295343664463900),(18,1032232),(19,1720444884832051303),(20,9334921795542730481824),(22,76169115830267216539910216),(23,8523808833),(24,1878060424416108621),(27,563016480384720925),(29,146466981218811591394836848700141908496644740293050208660605796356),(30,5111692165034485386861302977495068),(31,3925393985485653871756437195514511943075569684),(32,1032216),(33,1032312),(34,309521583406439603811930841113),(35,1052280166848237874282691330083),(36,1139543209828933734),(37,940931148534581083136799875078),(38,139101174407222),(39,1261025489796145171),(40,90673421170501635002310673),(42,17115778049934218085626212847039258630),(46,112159850864669),(47,517288355505356591360459169331264799113220),(48,15385134050510079746067),(49,1914091969408507945),(50,139104395632684),(51,869298094323433526),(52,9335178507318895509549),(53,1878069770264617001),(58,8523841601),(59,115465402853049207104438303),(62,626460530957835909031850147868),(65,106113677393948),(66,4612231016110411194393),(70,1585320401457348625),(75,60755643725625463200186464),(76,1121506821087338649),(82,40046908190072768739946741187821772825),(83,1333127615128870950),(86,15237393441090730926099),(88,4686017983609626140697),(91,10330361346456203501573),(95,130881457555898974932819993),(97,12544601205777688698965),(101,139102986395829),(102,195720250761252),(106,4464494889400304607251),(108,9334921795542863675432),(110,9335047863341578625049),(113,299609297937188454586931978246),(120,4169428078154121322521),(121,1711436586065502285),(123,1974392),(124,10330595546281210486792),(127,210015244501051),(129,109961968525449),(131,8892393603553935302752),(132,106115691405456),(133,69827377963053),(134,8892199941072773095520),(137,131957302050861),(140,17614360255191490535188174702609743876),(145,869298094457823328),(148,10404391531424638001170),(149,6899897514273219641372),(150,1878069769794723865),(151,1139516821147656361),(152,277332120402588647808542720049),(153,5940563244048148340765),(158,71333744660766468464836652),(160,5030515483991470261188649588817964),(161,959372835649953836),(163,121506840616988),(165,7121289990349184041004),(171,1072180908599094366901618794527),(175,68623869998838419738208534123853791238),(178,869299193835233324),(182,16980123831),(184,1825605051164074658084740332044292),(188,36573990922908558728339462),(193,10330361344806667583505),(196,484618585220748904131865264995871626412036),(197,1139516821147558041),(203,881440511606343448655537684484),(204,1878068120326201379),(206,869294242340978716),(212,135255903748198),(214,139104395731046),(217,4746561748936031561917209710231596),(218,106113677860960),(220,1139540461049610268),(224,208915733127276),(225,75565833678736348719054944),(236,12987016787981905403921),(243,102816485113900),(244,10846928735012546469922),(245,1139548158973935644),(246,563016481458790429),(247,92919000563740),(249,8892199938873547817004),(252,118779396932022972971008004),(257,8322416736),(258,164715442902778879563173972199285389991942),(259,136901345615968),(261,4471702353152771740646971525840581986887974916),(262,19184723419317468175417426226676011906172728084833969721360388),(264,14228652159),(265,1139548158973935712),(274,15532708003099554832439),(276,8892235963818450878508),(278,102816082649132),(281,1860045475479511090),(285,945859035911950359526405808224),(289,1121531561441165408),(295,14020088513050473930829),(297,14500536994107767308292),(300,68727597539357),(302,8892330561406026252384),(304,4464621025377800003625),(305,869295345544183852),(307,1245249),(312,983152),(313,1657386792661671981),(320,229256563695693),(326,13135613051086167023621),(327,158471136067117589551607054342),(328,1531277205324800020),(331,8892402610753190043744),(332,12885942357),(335,106114751733804),(336,132503030800428),(338,126037453499358650741465161),(342,8117526762519073554501),(347,567656952789021234671028767241808050700292),(355,205),(357,7305482676868957528089),(358,484618584977389702168886695724531958464516),(360,1531274456545337363),(366,235),(370,21103948884451047568879682774544621574),(372,60755311598650549368701024),(375,72844901930780604878290988),(379,11438116335070802313271),(384,106115020038172),(401,55012803315553413157257260),(405,427415756497255400471982262258377563357188),(406,1585320401322631191),(408,34896852981145886203534134798568532585007242330116),(412,1139527817203515488),(415,8892199942722241691692),(417,1085473625686335641),(422,16712130662),(424,106115557138476),(425,106115557138460),(427,106115556016156),(429,139101174472732),(437,869297544702107692),(438,8892199941622461800608),(439,6789217052025824952348),(441,1139527816331092064),(442,7416460412976784285798),(446,9334921798841734996012),(451,12147687468),(452,210015244755054),(454,7047494005754975993983),(463,121510329843740),(471,67),(476,869295895300177964),(477,199),(478,14765719765),(481,15680169354153070796829),(483,32039855012065095822385156),(484,139101174472748),(497,911232080909549191400424005705),(498,7121298999747328417888),(500,7220815151020249631569547677417511),(503,100064081944673),(505,9334921797191528087596),(508,136905170927718),(509,1121513418694000742),(510,4686036006804967088173),(514,12987079838376621506589),(520,37783433377471235946291241),(527,9334921800490868220000),(530,15237582624162864029737),(531,1477240606329217032),(532,13135432902703831162916),(535,106114550341785),(537,136903493492838),(539,136901345747046),(542,1517738365204692998),(544,207266465661022),(546,7121271974300937355292),(549,869294245227429932),(550,116558434312221),(555,130854166012006),(558,864783491727204389),(563,12396644407632368042000),(564,12396716465226405969936),(568,132505178546272),(571,132505178087520),(575,15238118560218256728119),(582,76471421103678956757155880),(584,9335115456918474956885),(585,1603328202158407701),(590,107606942146050016757915653),(591,138001327235093),(596,16174252128),(598,72844901903755708579184684),(599,1860056472005042217),(600,9334921795540850417701),(604,119311307448416),(606,119311307055200),(613,983084),(615,1085498366912495712),(618,69827109330999),(622,136903762026592),(623,64382236685490218271604764),(625,14228119617),(626,12885942396),(627,9335110964320407036000),(634,208915598630941),(648,596753900057039821689136218208),(650,4464440855001808838681),(652,572025878662586393),(653,1139531664151961644),(654,136902151151674),(659,1135028614280405113),(660,4464296731016566087685),(665,7121289990348244918368),(666,1108016363505238055),(669,69827109331035),(670,16980115583),(674,136902687375456),(676,1531292598890307652),(678,7121289990349183615004),(679,520002966816173975239515968084953863946246),(681,72846562281873971820626016),(698,106115154485292),(705,15495773987504701005869),(713,29017319088586640263872516),(720,1121506821087240288),(724,8892235973167320187033),(730,544992183720534057),(732,1697907642758365204),(735,869295345544364076),(744,572019281995604009),(747,69827377856577),(751,1531274456948449300),(759,1573016),(761,14497259613),(762,1080994218401955885),(773,1927609367575363620),(779,132504104607788),(785,1085497266058690656),(786,990909026278735968),(788,7),(854,14020088513050138386517),(861,1080961228623568941),(866,1860056472676524129),(877,544988886930268185),(878,210015244632123),(892,14647012050793696116740),(894,1806001730732261442),(903,3547417),(908,139103052759068),(911,3219725),(912,10920675176161690722321),(914,1765436344710070278),(919,46524318627693205042984780128187482116),(921,12987070831176628543513),(922,12885942392),(928,1783483732595408962),(929,121504357154844),(930,208915598884977),(931,3219739),(934,118790096367874039236542500),(936,3547421),(937,128452869835063674763231274),(939,262470491963644309505084358662),(941,195720250761257),(950,10330424396301230874644),(951,1711436585126076507),(954,462802796568922273944106480722142671454212),(955,3547433),(958,487303126865555186989384510943087852388356),(961,3547437),(963,4464621019329747853348),(964,1396172513293557801),(966,139102986444987),(968,163424709428498568361369796612),(972,3383611),(973,114860497212371976430723092),(975,8892199942722308997216),(981,7707630123940124076260107416109062),(992,13577312604388260651025),(994,3514697),(997,277332120402588647808542720046),(998,1657386792661655593),(999,210015244656747),(1000,3481969),(1002,262470491963644302907209203716),(1004,277330608654923735874344075280),(1007,10884011393588184809488),(1011,3449173),(1013,3514709),(1014,8892199939423304155180),(1015,3383639),(1016,107606942240629460176576532),(1019,1783487582161289282),(1020,8892199937772627370028),(1022,8892199942722308677728),(1024,8892199937772157141036),(1028,136903761911904),(1030,7121285486749086908460),(1031,15495837047795760242773),(1032,3514721),(1034,1085468676608557100),(1036,12987016787981905764384),(1037,3449189),(1041,3383655),(1048,75564985015906321535680656),(1055,117110136283164),(1061,2150158272886884602024854072377348),(1063,4501469471480557748244),(1065,833265441161150488),(1068,227053849206809),(1071,8892393589805610410105),(1076,1396148323769245737),(1080,1139511872942653484),(1086,120960574890080),(1087,1139516820879220884),(1095,170428262178841),(1098,819754096751747169),(1109,1139511323186765868),(1113,1139511323186634796),(1114,102816484261909),(1117,1736788),(1131,9334876752947775373336),(1137,1245208),(1139,1860088912900251715),(1173,136902688120985),(1200,180),(1207,972894630923624596),(1213,1490998),(1226,1523770),(1233,2576145827663652890332513010057222),(1237,1572928),(1240,65289853518014216452341897),(1242,1396176911071592495),(1248,1638472),(1258,1966192),(1260,2031736),(1262,103366442524693),(1279,37783433354950489835864100),(1292,66524815794201),(1294,959367338091946137),(1297,1396148323769114649),(1303,12987016787980898795549),(1314,69827377963116),(1322,103366241173525),(1324,3416405),(1325,3547457),(1334,3383607),(1344,117110270763161),(1349,3416445),(1363,12987070831177568092189),(1373,139100771778741),(1384,3383679),(1386,116010826244244),(1387,1139516820946329748),(1392,139104060186811),(1393,732949363068065809792615391240),(1424,210015244525659),(1438,1376296),(1452,170428262178854),(1455,3416421),(1457,58337607600932823378354320),(1458,2576128492272046993798200480104454),(1466,1603340847884378153),(1468,139103053717600),(1470,170428262178838),(1471,195719982514212),(1477,208915598639163),(1480,959366238378991769),(1498,106390084321065884673318929),(1543,68727665008753),(1559,4464440851152175808532),(1560,544953148775776276),(1569,84628386370159656615223316),(1584,1531305793096949842),(1585,66526628192276),(1586,139102248345788),(1587,16846364856),(1588,66527702081572),(1591,66524413354022),(1616,1531291499445788692),(1633,136903694753961),(1645,1121499673456353428),(1647,138001327235220),(1656,210015244755038),(1661,69827377963100),(1688,208922041376893),(1698,314468810017930061360973086726),(1700,572025880273846364),(1705,195720318378052),(1710,1612358493171146790),(1715,1531274456545304595),(1717,10330613552982870097937),(1720,13135613051088650141716),(1736,136901815623861),(1753,18611139252880031170941630281695674372),(1758,153933305774087),(1764,106115490046133),(1765,139101174423733),(1766,1657394489444884528),(1767,1531277205727518740),(1768,195720653922340),(1769,14093884496544566927454),(1778,9298028309594669809718),(1779,519972560624360835845756011787314062819334),(1780,1720444884227678255),(1783,1720444883153936415),(1787,572010482949873689),(1793,175926222905385),(1795,186922681524244),(1811,869298094457921684),(1813,153933775577095),(1818,10920801276951391404057),(1819,195720318050340),(1821,1333091880732401669),(1825,195720317837347),(1835,170436516528135),(1837,186923151433795),(1845,106115288703030),(1846,1878047776609304581),(1848,462830544142487055252367311834356084015120),(1849,4612235519709703151657),(1860,4612235519711716933712),(1861,1720444884832075873),(1862,4612235519710038925348),(1887,175928370536479),(1890,1603350193733214249),(1910,1585336894333091920),(1933,815235105437220888),(1945,210565000568940),(1957,69827377766485),(1966,1860056473280585831),(1967,572025879736934448),(1970,982944339723124794798035222532),(1975,103366240133141),(2001,544961945942671396),(2006,25502392427),(2036,563017031214751780),(2053,229256563884124),(2057,1531270608053674004),(2058,196819964190787),(2099,103366240927802),(2101,13135613063733839470612),(2103,1878047776609345541),(2112,102765631471777038054629444),(2131,572025880273756189),(2139,900789752046608481),(2140,117108257234972),(2194,69827109331003),(2202,22951927815),(2203,227057674756163),(2208,23891640387),(2220,544988885588189201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2294276 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x275201ec03d0255 0x440038053814a 0x240218025001a 0x444b0819d0082) (w 0x20fc3cd88ba80af 0x21745458a59015e 0x1ab445d405b8d02 0x217454585d90d2a)) (q (w 0x13e4805406d8d02 0x1b401e899c80df 0x176403783510d66 0xf602d868110ba) (w 0x1d5c27482ad1aa5 0x288c12786b71cae 0x450434a82b510d2 0x419c16a85d90ede))) (q (q (w 0x218c3e885d90f82 0x29b442e8b5f1516 0x16c01e868110b6 0x16c033403d86a2) (w 0x25841a88057007a 0x940068011000e 0xf602080090086 0x98c45d89790089)) (q (w 0x2a4094404580a6 0x1c7c3a380590276 0x17c2f184690fb6 0x310c6b58c31065a) (w 0x2d7c43387510e1e 0x21745458b8b0a52 0x1ccc0c38aa70a02 0x15e34088651022)))) (q (q (q (w 0x2bc2df81e712e9 0x14c022848f00ae 0x217454585011716 0x206402f40458d02) (w 0x14a402285d9010a 0x204401e8501030e 0x21744328b5f1516 0x10401280430d02)) (q (w 0x44003800d12c2 0x2627280078012 0xc2006c10b000d 0x4ca008c4f70bce) (w 0x2aec0b3838d00e6 0x22012c029074a 0xc647189610602 0x1845be81710661))) (q (q (w 0x2b201ec69b056a 0x1f543a58041824e 0x2c8408c40438dfa 0x11634d806116b2) (w 0x19640b8804712f5 0x12644ca836d0faa 0x124457081471ace 0xa3406685cb0d9a)) (q (w 0x381c2be835318d2 0x9a023c0af1b9e 0x2fc01e80430d2e 0x73c0eb8dcb12f6) (w 0x2bc7038dcf008e 0x29b443188670012 0x2d7c52c8ad10f32 0x208c010885d0022))))) (q (q (q (q (w 0x15f4018867910b6 0x9e4b08271000e 0xec457080451329 0xa340668b7f0b96) (w 0x29645688a6d18d2 0x8442e801116be 0x15f433c885b1046 0x21fc4bd84b1000e)) (q (w 0x240188271004e 0x12013c00512c2 0x1c00480270092 0x20fc66f81ea804f) (w 0xfba018c3531176 0xc4504883f1c4e 0x25840048353004e 0x1a013c00704e2))) (q (q (w 0x3413840318532 0x13ec071400d804e 0x2964408803e804f 0x219c42e88650e1e) (w 0x2e40c384fb0cfa 0x276c013802c807b 0xaac1858355119a 0x270413285a8805b)) (q (w 0xebc4bd842f00aa 0xa41d289950c52 0xaac18581ad0316 0x13544c640298032) (w 0x1c00c802d0052 0xd5489289a48053 0x9c40038961067a 0x217452c80c2805b)))) (q (q (q (w 0xfe1858ad70cf2 0x1f62021c4d5000d 0x3bb4220808d0d32 0x44408875b0a7e) (w 0x19e442e886516be 0x23344ed8937004e 0x1c4b08029007e 0xc400684fb04e2)) (q (w 0x9c400390a711c6 0x4c01e4011801a 0x19e442e8a591cb6 0x4400684fb04e2) (w 0xb41a1897a8023 0x9c400488e30086 0xc241aa80248027 0x3b41aa8dc90556))) (q (q (w 0x340048005000e 0x3d92012c01312c2 0xf1c71a8c4303be 0x2dd45bf85e70e82) (w 0xf1c0cb40278eb6 0xf84058804f09fe 0x1c3c29488a50053 0x101442e8b5f10ce)) (q (w 0x61c33c88651022 0x2d9436b402d800e 0x14541e1826f0262 0x9c01689ad0063) (w 0x2044390875b080a 0x2b44387877716be 0x219c42e886510c6 0x248433c852910b6)))))) (q (q (q (q (q (w 0x444d488a508ba 0x61c138800700ea 0xb6012800d0026 0x2dc5bf83b1004d) (w 0x2d7c4088021080a 0x2194411870f0eee 0x19e442d886710ba 0x74c0c380070afa)) (q (w 0x23342948028804f 0x21745af88670e1e 0x19e44328811080a 0x27b2014c007030e) (w 0x1d6c20280290062 0x1ddc5af88110e42 0x218c46689db15a2 0x216c433885d10ca))) (q (q (w 0x74c01386790092 0x61c012802d167a 0x3400382710026 0x9c400680370022) (w 0x26c2006c4a913aa 0x2752008c0c715aa 0xaac222400d801a 0x42c07b40138612)) (q (w 0x364ea800d000e 0x9601d817f0e5d 0x1a2013cf1b19b5 0xbc4d5830d18ce) (w 0x25844ec8005000e 0xb621f807c8053 0x17743048f331d15 0xc600680070d1e)))) (q (q (q (w 0xdd44bd8df70a39 0x26459e80270062 0xbc4d5896106a6 0x9e4ec80070052) (w 0x12041b787e718c1 0x23a400784f9101e 0xbc006888911c2 0x1e440534031800e)) (q (w 0x1dc46b38bb502ae 0xec41e687eb1022 0x1ac436887912f6 0x1ab46c889ff0c16) (w 0x74c34785dd09f2 0xbc4d58353001a 0x3c28e4037800e 0xc401b89c71172))) (q (q (w 0x9c4958961061a 0x1c014802f1356 0xfea007c9d9001a 0x20fc186836f07fa) (w 0x26ac4ec800f12c2 0x340038029005e 0x177443681c0801f 0x1512013c00d000e)) (q (w 0x27642d08b3d0ba2 0xbc4d5800d001e 0xf2c195400f800e 0x96c1c64031879a) (w 0xc2c20f83ad0d76 0x164a01bc355036a 0xee2c681d7050a 0x168201ec5a11679))))) (q (q (q (q (w 0x10743a98b3d16ca 0x9cc2c68285046e 0x374c0108e89202a 0x15f47628fe91ebe) (w 0xbc4d585dd0c12 0x21b4568882313b2 0x21d43e888731036 0x1c347800d0e8a)) (q (w 0x3d2c28c88e88043 0x26ac014892b001e 0xf44ec8007005e 0x1c4ec802f1356) (w 0x20245b286d4807b 0x82400d802b07fe 0xefc1fc81a903b6 0x165422986010c1a))) (q (q (w 0x1d6c3e68e370852 0x74c13f8e7300a2 0x1f44010834d007a 0x2b443c187771036) (w 0x21b443c887310ea 0x1c014868f0e8a 0x2764007800d0bba 0x12fc6618b3c801f)) (q (w 0xbc4d5800f13b2 0x1744006401b800e 0x10cc4ec4021800e 0x3e00d8021001e) (w 0x6e1858abb006d 0x1b32010cc650059 0x842fa402b8226 0x6e43c686c90d46)))) (q (q (q (w 0x18b4041871906b6 0x1c01789ab001a 0x3485b84368043 0x2cf44ec8007001e) (w 0x160c018402d92c2 0xad4112884f0f3a 0x2aec4be89950d36 0xd5424080b90246)) (q (w 0x27b445889bf0042 0x238c186800f001a 0xb421b857d040e 0x2cf4003802f1356) (w 0x3c44ec89611176 0x10dc10388e31176 0x27644b08b3d005a 0x19740e14021801a))) (q (q (w 0x8426e82430cbe 0x2764186800f005a 0x2584003802f1356 0x10dc7ae80268043) (w 0x258459e80210d1e 0x864ec8007001a 0x1044007c00f1381 0x1c347800d0042)) (q (w 0x3a3400740278052 0x258418682431176 0x1a3c2e8834d004e 0x276401081d30052) (w 0x34003802f1356 0x1df412987da801f 0x73c142841d08ce 0x5431b86350b1a))))))) (q (q (q (q (q (q (w 0x1774304857d18d2 0x2d7c42d882314da 0x19e443187d110ba 0x56007800d000e) (w 0x31a431b803b0c69 0x2d7c2ee86090afa 0x19e443187d110ba 0x86003800f001a)) (q (w 0x9e00384d5001d 0x22014cdcb1239 0x140138961009a 0x2d8c17489c0805b) (w 0xc241aa8533036a 0x21641eb82ca805f 0x3c003867910b6 0x19e442d88e7002a))) (q (q (w 0xf94084802f11c6 0x1c00783090a66 0xb44b0835505aa 0x37406540158012) (w 0x216c536888f123e 0x5400d88e30cf2 0x34316800f000e 0x24016896105aa)) (q (w 0x22ec19c89c0802b 0xb44b08355002a 0x25ea00ac0050012 0x5401683550246) (w 0x1f7a017c9610012 0x9cc0f483cb050a 0x35742c686370c6a 0x208c5af87d1039e)))) (q (q (q (w 0x216c42e886318d2 0x182400785dd0cf2 0x842be8007001a 0xbc4f6898d06ea) (w 0x54004802d12c2 0x8401489368043 0x564b08009002a 0x1c1aa8dc90035)) (q (w 0x2584002800d0c5a 0x2400a81fd005a 0x450400f82e48037 0x98442e8b5f1f46) (w 0x9fc00d88e30cf2 0x1774016801503a6 0x560068007001e 0x3400385dd07c5))) (q (q (w 0x21745af885b1046 0x25ea00dc8630fa2 0x180400d802708ae 0x117c43187d10c6a) (w 0x342ee80150cfe 0x1354014401b801e 0x2584003800f0036 0x2de4015401b8012)) (q (w 0xc2415288bb09ce 0x5400685dd0c5a 0x217459e896106aa 0x24007801b0cf2) (w 0x29b417b401b800a 0x117c0318862803f 0x74c3c382610cfe 0x3400780150036))))) (q (q (q (q (w 0x3c2ee8a44802b 0x360038015001a 0x25ba007c68f181d 0x1b4a00acb91018e) (w 0xbf42a6401b9346 0xb7402e81b28043 0x1fb429982c70206 0x112c184810d0026)) (q (w 0x2754006896106a2 0x14dc79986d0804f 0xa5c12e85cb0c02 0x1a3c01384b9020e) (w 0x3415080070406 0x2582013c5ef13aa 0x4440a4029943a 0x344ea8961061e))) (q (q (w 0x4659e8027097a 0x3514369825705bd 0x96407c86d5006a 0x29b43478cfb1f5a) (w 0x219c387885b15a2 0x1c33f885d1516 0x127c618402781be 0x1ff40ba822d1062)) (q (w 0xd4430b814105de 0x422015c2c1001a 0x1c01583a10476 0xae0068617101a) (w 0x44016c00f000d 0x2632017c00d0996 0x146c438401f803e 0x141848b790063)))) (q (q (q (w 0x26ac01ac00d12c2 0x2582017c267005e 0x5601784bd002a 0xd2017c5d71355) (w 0x16844ec8011005a 0xde0048035802a 0x176425c85f31a91 0x540088037000e)) (q (w 0x2cf400380350e6a 0x561e483388023 0x263452a80df185d 0xd44160837313da) (w 0x11fa01ac011001a 0x265432e897b0f12 0xd4401a801f0426 0x216c536800d12c2))) (q (q (w 0x4447180070cf6 0x3400a8004803f 0xd4404184de802b 0x5400f4035801a) (w 0x5600689610aea 0xd44b0401f805a 0x2034447895a806b 0x25b419089590c2e)) (q (w 0x7c33b81fd001a 0x4433d885b14da 0x30bc06b820c806f 0x342a78e3b0072) (w 0xebc4e0803b800e 0x2bc0c18dbd0eda 0x149c1918ad114da 0x1acc1c781fd077a)))))) (q (q (q (q (q (w 0x1ddc387885b003e 0x4400a867b10ce 0x27a201ec00d006e 0x265a01dc9d30076) (w 0x223c06f8c2f0056 0x60c6de876d0076 0x7c33b838f03fa 0x1c3c42d8ad114da)) (q (w 0x5433d88670eee 0x79a015c0370022 0x265a01dc0af001a 0x1f2a013c8a1004e) (w 0x21a436e82591f5a 0x239c01384f50f12 0x29b400f802b0076 0x2174545885b15a2))) (q (q (w 0x4400380150cf6 0x149c1914027806e 0x3401e80270946 0x4400a86b303fa) (w 0x46471897b006e 0x444b081f313a9 0x1442008c01f001a 0x275430b887d08e2)) (q (w 0xd4008800d0972 0x341c34011803e 0x7e00684ca802b 0x50c4b040118022) (w 0xcfa008c011001a 0x4400440278212 0xae00889aa8013 0x21745458d310779)))) (q (q (q (w 0x2600480070cf2 0x12f44718a190055 0x99c01540098012 0xac85c86248057) (w 0x4439a8009073e 0x1c1088009800e 0xae3e787d48023 0x1a01ac17701aa)) (q (w 0x2f4736402b8056 0x6d41f98b3c806f 0x7b400680050616 0x44006880113aa) (w 0x734425403b92c2 0x276c4ee8d712026 0x13cc28286cd119a 0x172c2e6908109d2))) (q (q (w 0x29645af82a5006e 0xf61e2867910ba 0xc2c27480310009 0xfe00689610022) (w 0xd4404b80af18c5 0xf44e0803f0616 0x275401d83510616 0x4400689611002)) (q (w 0x258440089d503da 0x19fa01dc011001a 0x10f201ec3c50b72 0x18d431b846704ee) (w 0xd672180351346 0x1db46f385cd1c85 0x1c0c18dbd0056 0xd4409e81648057))))) (q (q (q (q (w 0x113201fc29f0612 0x44225803b0012 0x10e49b8961001a 0xa5a022c51b01b1) (w 0x27543cf84ad04d2 0x13a40228042808f 0x318c008800d12c2 0x10e01d88e30172)) (q (w 0x235449380b90079 0x346a485cb007e 0x141c4b08011000e 0x217201fc03b0086) (w 0x10c024c67d025a 0x214c0f68046809b 0x24271804d11aa 0x25841a8803b000e))) (q (q (w 0xfc0218011001a 0x5e40e68774807f 0x2d7c27989c11ae2 0x219c3878dbd20de) (w 0x19fc42e8a591c0e 0xec47180b9007e 0x10c2428db28087 0x404c1f68427039a)) (q (w 0xe46b8803d20d6 0x41bc5af89c1078a 0x60c6de88650f8a 0x296470388670e1e) (w 0x2e401f867f10ba 0x1d5a01cc03b11c6 0x60c6de84250eda 0xf40a5898c807b)))) (q (q (q (w 0x344b083510b9a 0x219c387885b0022 0x19fc42e8a591c0e 0xec47180b9007e) (w 0x10e28284f3000e 0x2d7c42d8ad10069 0x36f443187d120de 0x381c433870f0306)) (q (w 0xfc33f885d14b2 0xf8401d88e30172 0x141427980070072 0xf46f28042806b) (w 0xd42e585cd0d9a 0xd4427484f30a0a 0x216c008800d12c2 0x296470388670e1e))) (q (q (w 0x2e401f867f10ba 0xd6003803b11c6 0x34004844d0771 0x177c3f8802b1cd6) (w 0x258401a8ca105a2 0x1c3c42d8ad10022 0x381c8378b5f10ce 0xfc33f885d14b2)) (q (w 0xae01d88e30172 0xac4ea86170451 0xae008800d0072 0x124015403583da) (w 0x239416881888073 0xe447088890c46 0x178c52c8b5f093a 0x19ec6a4885d0b96)))))))) (q (q (q (q (q (q (w 0x141c01a89d50c2e 0x1c01d803f0056 0x2445d8011001a 0x1438c80448057) (w 0x3c01ac00d0056 0x16641f4400f800e 0x247c2a483e718de 0x11dc4938027078a)) (q (w 0x14dc2a9845308e2 0x1f141c48cf10c02 0x2b4452c8b5f0502 0x19f442d885d10ca) (w 0x7cc009897b1246 0xd400789d50c2e 0xac00680070106 0x32a007c9610022))) (q (q (w 0x5a009c0050e32 0xac04180090e86 0x4c4b04017801e 0xc2009c02b002e) (w 0x1438c89610616 0x4e009802b001a 0x18042674017805a 0x44ea86170712)) (q (w 0xac041800d0012 0x3c33d885b15a2 0x600b8013000e 0xb64ad87f91341) (w 0xc618587ed13a9 0x258c1e2854907d1 0x180429b855308e2 0x2d642da86dd01fe)))) (q (q (q (w 0x25b430b802312f6 0x2b44536802d12be 0x3cc5af8a5910b6 0x3c33d885d1516) (w 0xc400980070d1e 0xac04180170002 0x14dc2a94001801a 0x11dc1c48cf10c02)) (q (w 0x20c0068617004e 0x2b444ea80070056 0x5c009867b10b6 0x2445d80110002) (w 0x1c7a58001803e 0xb32002c0050013 0x3e6e8849302be 0x400384d5003d))) (q (q (w 0x37244b0401192f6 0x4e006801106ae 0x123c27180179356 0x7e43a64023800e) (w 0x2d7c29d8725004f 0x76452c8e5b05a2 0xdc432881109f6 0x2b446f78de910ba)) (q (w 0x7c000867910b6 0xdf44ca9135000e 0x216c3f7800d000a 0x44011801f0cf2) (w 0x1c24784e31356 0x22cc48d402391c6 0x4400680050032 0x123c27189ab0046))))) (q (q (q (q (w 0x235c46a4019800e 0x44011801911e6 0x1f02008c009001a 0x43c886f90fee) (w 0xae4012401983ba 0x8140ee80190166 0x8e29d80bf084a 0x2446689db131a)) (q (w 0x219c387885b14da 0x218c3e88b5f14b2 0x19e442e801120de 0x96003801f0002) (w 0x29b44af802312b1 0x2964433870f10b6 0x41bc43187d116be 0x433c885d0022))) (q (q (w 0x62011c007003e 0x82c102874b0082 0x1c3c42d80bf084a 0x218c3e888670eee) (w 0x19e442e801120de 0x400f80070a76 0x35c00c402b92f6 0x1f445368c6f16fa)) (q (w 0x2174008906f10c6 0x216c5688def0a76 0x1c00f80010cf2 0xcc1458ae28033) (w 0x39c2016c7670e4a 0xaf43e082330522 0x7343ba84850166 0x64016874d004e)))) (q (q (q (w 0x1ddc5688de91bde 0x21748378b5f14b2 0x216c00886c50a76 0x219c38788630fa2) (w 0x1c00f80010cf2 0x6436d802a8033 0x9e00f80010022 0x9c47388b51c0d)) (q (w 0x296442d800d0046 0x1c00f867910ba 0x22647b78e568047 0x341e480231b7a) (w 0x219c387885b14da 0x94008801f0cf2 0x1c24784e31356 0x25c41b589a48047))) (q (q (w 0x640b68009001a 0x372c4af40198046 0x96011800913b6 0x36f444c80af10fd) (w 0x240128019119a 0x7c33c88670e1e 0x138c4d580230022 0x2cf200cc007091e)) (q (w 0x25844ca8023825e 0x2012c0050032 0x9e003801f112a 0x14d2015c0191679) (w 0x19841dd86010c12 0x25ec43886dd18de 0x94013802b0612 0x19e442d8ad1001a)))))) (q (q (q (q (q (w 0x26ac0028007003e 0x96003848f09c6 0x640048021126d 0x860068357004a) (w 0x8e4b080230919 0x2d7c52c800f10b5 0x7c29d867910ba 0x2ec003869b0002)) (q (w 0x662007c0110166 0x2cc00780030902 0x1a6c008885d0176 0x3401280210046) (w 0x64003801f0cf2 0x64429f85608007 0xa3c6e68756801f 0x1f4424784e3001a))) (q (q (w 0x37a429d801910c6 0x19e442d8ad11bde 0x9e003801f0002 0xa440138465001d) (w 0x204442e8a590006 0x84011801110ca 0x19e40068019004a 0xe003801f0002)) (q (w 0x328451780770035 0x13ec0c380b903b2 0x216c568853b0006 0x2194408885d14b2) (w 0x1c00f80010cf2 0x216c3f791350022 0x257a001c01f0cf2 0x3e4ed89231156)))) (q (q (q (w 0x26ec49088ab12b9 0x94007800309c6 0x3424780090032 0x1944ea4003800e) (w 0x144b08003001a 0x41f780068007 0x342ba8960800b 0x3e00985ee8013)) (q (w 0x1d44dd401181da 0x340f74019800e 0x4600888e3167a 0x95415c800b056d) (w 0x1f2c3a089b503c2 0x741c48b210262 0x216c5688a6d10ba 0x433d88670eee))) (q (q (w 0x178c2e985d9000e 0x4c008801912f6 0x4c00c89ab0bae 0xa8442f400b800e) (w 0x27542e5800d167a 0x1c00980190bb2 0x25ec2578006801b 0x2c006867910b6)) (q (w 0x1c0098019005e 0x2e00980070a7a 0x22ec00780291679 0x1eaa006c00b0006) (w 0x296c70191591d7e 0x64c715885d1516 0x19ec433870f0002 0x12c000400f800e))))) (q (q (w 0x3c4718a811132 0x219c42e8a5b1516 0xc45d800d0cf6 0x5c00980190016) (w 0xe00980070a7a 0xc33e913710b5 0x400380130e6a 0x26ac00480048007)) (q (w 0xc8538074800b 0x540028001000e 0x12c2 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h28 h30 h31 h43 h44 h50 h52 h58 h59 h64 h66 h73 h81 h82 h113 h116 h122 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2294276 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3746,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z4133,Z973,Z973⟩,(R u37 Z1874 37),Z2806⟩,⟨⟨(R u7 Z335 7),Z3883,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1196,(R u57 (R u43 Z2067 43) 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z577,Z3965,Z577,Z577⟩,Z1427,Z2345,Z3327⟩,⟨⟨Z768,Z4040,Z768,Z768⟩,Z1594,(R u57 (R u50 Z2497 50) 57),Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4163,Z1023,Z1023⟩,(R u37 Z1908 37),Z2841⟩,⟨⟨Z386,Z3907,Z386,Z386⟩,Z1221,Z2147,(R u121 Z3132 121)⟩,⟨⟨Z605,Z3984,Z605,Z605⟩,Z1444,Z2368,Z3380⟩,⟨⟨Z791,Z4061,Z791,Z791⟩,Z1638,(R (R Z2619 u52 52) u59 59),Z3613⟩⟩,⟨⟨⟨Z184,Z3826,Z184,Z184⟩,Z1099,Z1958,Z2895⟩,⟨⟨(R Z465 u26 26),Z3929,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u121 Z1268 121),Z2264,Z3192⟩,⟨⟨(R Z678 u30 30),Z4002,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1529,(R u43 Z2389 43),Z3436⟩,⟨⟨Z810,Z4080,Z810,Z810⟩,Z1723,Z2722,Z3654⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3861,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u71 Z1169 71),Z2029,(R u121 Z2938 121)⟩,⟨⟨(R u43 Z509 43),Z3946,(R u43 Z509 43),(R u43 Z509 43)⟩,(R (R Z1367 u31 31) u59 59),(R u101 Z2310 101),Z3254⟩,⟨⟨(R Z728 u31 31),(R Z4021 u26 26),(R Z728 u31 31),(R Z728 u31 31)⟩,Z1545,(R (R Z2460 u44 44) u64 64),Z3483⟩,⟨⟨Z922,Z4103,Z922,Z922⟩,Z1818,Z2768,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3757,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z993 u52 52),Z4138,(R Z993 u52 52),(R Z993 u52 52)⟩,(R u37 Z1883 37),Z2811⟩,⟨⟨(R u7 Z341 7),Z3895,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1200,(R u57 (R u43 Z2080 43) 57),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z588,Z3969,Z588,Z588⟩,Z1431,Z2349,Z3333⟩,⟨⟨Z772,Z4046,Z772,Z772⟩,Z1600,(R u50 Z2551 50),Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1046 u5 5),Z4167,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1912 37),Z2856⟩,⟨⟨(R u1 Z398 1),Z3911,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,(R Z2167 u122 122),(R u121 Z3142 121)⟩,⟨⟨(R Z625 u5 5),Z3988,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1469 u30 30) u31 31),Z2372,Z3386⟩,⟨⟨Z797,Z4065,Z797,Z797⟩,(R Z1656 u128 128),(R (R Z2643 u113 113) u116 116),Z3617⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3830,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1124 u82 82),(R u37 (R u7 Z1974 7) 37),(R Z2909 u128 128)⟩,⟨⟨Z485,Z3933,Z485,Z485⟩,Z1320,Z2268,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z694,Z4006,Z694,Z694⟩,Z1533,(R u43 Z2401 43),Z3445⟩,⟨⟨Z833,Z4086,Z833,Z833⟩,(R u50 Z1728 50),(R Z2748 u113 113),Z3661⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3866,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1175 71),Z2034,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z3951,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1388,Z2329,(R Z3259 u128 128)⟩,⟨⟨(R u71 Z740 71),(R Z4027 u26 26),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1551,Z2465,Z3501⟩,⟨⟨Z938,Z4110,Z938,Z938⟩,(R (R Z1842 u44 44) u52 52),Z2773,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,Z4150,Z1002,Z1002⟩,(R u101 Z1891 101),Z2821⟩,⟨⟨(R u71 Z362 71),Z3899,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1205,Z2122,(R u57 Z3110 57)⟩,⟨⟨Z593,Z3976,Z593,Z593⟩,Z1435,Z2356,Z3341⟩,⟨⟨Z776,Z4050,Z776,Z776⟩,(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3575⟩⟩,⟨⟨⟨Z157,Z3806,Z157,Z157⟩,(R (R Z1072 u69 69) u81 81),(R u101 Z1933 101),Z2863⟩,⟨⟨Z441,Z3915,Z441,Z441⟩,Z1231,(R (R (R u43 Z2191 43) u44 44) u59 59),(R u121 Z3150 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z3994,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R Z1473 u31 31),Z2376,Z3403⟩,⟨⟨Z801,Z4069,Z801,Z801⟩,(R u37 (R u1 Z1666 1) 37),Z2700,Z3632⟩⟩,⟨⟨⟨Z261,Z3835,Z261,Z261⟩,(R u7 Z1135 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z3938,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R Z1339 u82 82) u122 122),(R Z2272 u107 107),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z704,Z4013,Z704,Z704⟩,Z1537,(R Z2430 u107 107),Z3458⟩,⟨⟨Z876,Z4094,Z876,Z876⟩,Z1749,Z2757,Z3668⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1184,Z2054,(R u121 Z3036 121)⟩,⟨⟨Z548,Z3957,Z548,Z548⟩,Z1392,Z2335,Z3317⟩,⟨⟨(R u71 Z748 71),(R Z4032 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1583,(R Z2482 u128 128),Z3509⟩,⟨⟨Z950,Z4114,Z950,Z950⟩,Z1851,Z2793,Z3718⟩⟩⟩,⟨⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨(R (R Z1019 u82 82) u116 116),Z4159,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u101 Z1901 101),Z2832⟩,⟨⟨(R u71 Z367 71),(R Z3903 u26 26),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1213,(R (R Z2140 u44 44) u58 58),(R u57 Z3117 57)⟩,⟨⟨Z597,Z3980,Z597,Z597⟩,Z1439,Z2362,Z3357⟩,⟨⟨Z782,Z4054,Z782,Z782⟩,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2613,Z3589⟩⟩,⟨⟨⟨Z161,Z3821,Z161,Z161⟩,Z1080,(R u101 Z1938 101),(R Z2882 u52 52)⟩,⟨⟨Z453,Z3921,Z453,Z453⟩,(R u57 Z1251 57),Z2260,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z665,Z3998,Z665,Z665⟩,Z1498,(R u43 Z2383 43),Z3427⟩,⟨⟨Z805,Z4076,Z805,Z805⟩,(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z3644⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3854,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1161 71),Z2025,(R u57 Z2928 57)⟩,⟨⟨(R u43 Z497 43),(R Z3942 u26 26),(R u43 Z497 43),(R u43 Z497 43)⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u37 Z2285 37),(R (R Z3237 u31 31) u59 59)⟩,⟨⟨(R u7 Z714 7),(R Z4017 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1541,Z2439,Z3472⟩,⟨⟨(R Z885 u26 26),Z4098,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u43 Z1773 43),(R u50 Z2764 50),Z3689⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3879,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1191,Z2059,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3961,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1423,Z2341,Z3322⟩,⟨⟨Z761,Z4036,Z761,Z761⟩,Z1588,(R Z2486 u128 128),Z3519⟩,⟨⟨(R Z966 u81 81),Z4124,(R Z966 u81 81),(R Z966 u81 81)⟩,(R Z1867 u116 116),(R Z2801 u114 114),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3752,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z976,Z4135,Z976,Z976⟩,(R u37 Z1875 37),Z2807⟩,⟨⟨(R u7 Z338 7),Z3884,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1197,(R u57 Z2070 57),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z583,Z3966,Z583,Z583⟩,Z1428,Z2346,Z3328⟩,⟨⟨Z769,Z4041,Z769,Z769⟩,Z1595,(R u57 Z2499 57),Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,Z4164,Z1025,Z1025⟩,(R u37 Z1909 37),Z2843⟩,⟨⟨(R u1 Z389 1),Z3908,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1222,Z2156,(R u121 Z3136 121)⟩,⟨⟨Z609,Z3985,Z609,Z609⟩,Z1445,Z2369,Z3382⟩,⟨⟨Z794,Z4062,Z794,Z794⟩,Z1653,(R Z2620 u59 59),Z3614⟩⟩,⟨⟨⟨Z185,Z3827,Z185,Z185⟩,(R Z1100 u30 30),(R u37 (R u7 Z1962 7) 37),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,(R u121 Z1274 121),Z2265,Z3204⟩,⟨⟨Z682,Z4003,Z682,Z682⟩,Z1530,Z2392,Z3437⟩,⟨⟨(R u1 Z814 1),Z4083,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u50 Z1724 50),(R u101 Z2729 101),Z3656⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3862,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),Z2030,(R u121 Z2940 121)⟩,⟨⟨(R u43 Z512 43),Z3947,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1373,(R u101 Z2311 101),Z3256⟩,⟨⟨(R u71 Z733 71),(R Z4022 u26 26),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1546,(R (R Z2461 u44 44) u64 64),Z3486⟩,⟨⟨Z926,Z4105,Z926,Z926⟩,Z1819,(R u50 Z2770 50),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3758,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z4139,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u37 Z1885 37),Z2813⟩,⟨⟨(R u7 Z342 7),Z3896,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1201,(R u121 Z2096 121),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z589,Z3971,Z589,Z589⟩,Z1432,Z2351,Z3335⟩,⟨⟨Z773,Z4047,Z773,Z773⟩,Z1603,(R u50 Z2560 50),Z3551⟩⟩,⟨⟨⟨Z141,Z3791,Z141,Z141⟩,(R Z1049 u5 5),(R u37 Z1913 37),Z2858⟩,⟨⟨(R u1 Z401 1),Z3912,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1226,(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z628,Z3989,Z628,Z628⟩,(R (R Z1470 u30 30) u31 31),Z2373,Z3388⟩,⟨⟨Z798,Z4066,Z798,Z798⟩,(R Z1657 u128 128),(R (R Z2644 u113 113) u116 116),Z3618⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3831,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1128 u82 82),(R u101 (R u71 Z1988 71) 101),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z3934,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R (R Z1336 u82 82) u122 122),Z2269,(R Z3209 u122 122)⟩,⟨⟨Z699,Z4008,Z699,Z699⟩,Z1534,Z2406,Z3446⟩,⟨⟨Z865,Z4089,Z865,Z865⟩,(R u50 Z1729 50),Z2753,Z3663⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3868,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1177,Z2035,(R u121 Z3026 121)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z3953,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1389,Z2330,(R Z3260 u128 128)⟩,⟨⟨(R u71 Z742 71),(R Z4029 u26 26),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1580,Z2468,Z3505⟩,⟨⟨Z940,Z4111,Z940,Z940⟩,(R (R Z1843 u44 44) u52 52),Z2777,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1013,Z4151,Z1013,Z1013⟩,(R u101 Z1892 101),Z2824⟩,⟨⟨(R u71 Z363 71),Z3900,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1206,Z2126,(R u57 Z3111 57)⟩,⟨⟨Z594,Z3977,Z594,Z594⟩,Z1436,Z2358,Z3351⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R u50 Z2566 50) u58 58),Z3577⟩⟩,⟨⟨⟨Z158,Z3816,Z158,Z158⟩,(R (R Z1075 u69 69) u81 81),(R u101 Z1934 101),Z2869⟩,⟨⟨Z444,Z3916,Z444,Z444⟩,Z1235,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3158⟩,⟨⟨Z652,Z3995,Z652,Z652⟩,Z1475,Z2377,Z3415⟩,⟨⟨Z802,Z4070,Z802,Z802⟩,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3633⟩⟩,⟨⟨⟨Z264,Z3837,Z264,Z264⟩,(R u7 Z1139 7),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z493,Z3939,Z493,Z493⟩,(R (R Z1340 u82 82) u122 122),(R Z2273 u107 107),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩,⟨⟨Z705,Z4014,Z705,Z705⟩,Z1538,(R Z2434 u107 107),Z3467⟩,⟨⟨(R u50 Z877 50),Z4095,(R u50 Z877 50),(R u50 Z877 50)⟩,(R (R Z1761 u66 66) u114 114),(R u50 Z2758 50),Z3670⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1186,Z2055,(R u121 Z3038 121)⟩,⟨⟨Z557,Z3958,Z557,Z557⟩,Z1393,Z2336,Z3318⟩,⟨⟨(R u71 Z751 71),(R Z4033 u26 26),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1584,Z2483,Z3510⟩,⟨⟨Z952,Z4115,Z952,Z952⟩,Z1862,Z2794,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4160,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,(R u101 (R Z1904 u69 69) 101),Z2834⟩,⟨⟨(R u71 Z368 71),(R Z3904 u26 26),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1215,(R (R Z2141 u44 44) u58 58),(R u57 Z3118 57)⟩,⟨⟨Z598,(R Z3981 u26 26),Z598,Z598⟩,Z1440,Z2365,Z3359⟩,⟨⟨Z787,Z4055,Z787,Z787⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2615 u52 52) u59 59),Z3591⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,Z1089,(R u101 Z1939 101),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z455,Z3922,Z455,Z455⟩,(R u57 Z1253 57),Z2261,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z674,(R Z3999 u26 26),Z674,Z674⟩,Z1499,Z2385,Z3432⟩,⟨⟨Z806,Z4077,Z806,Z806⟩,(R u101 (R u65 Z1698 65) 101),(R u37 Z2714 37),Z3645⟩⟩,⟨⟨⟨Z287,Z3858,Z287,Z287⟩,(R u71 Z1163 71),Z2026,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z499,Z3943,Z499,Z499⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u37 Z2291 37),Z3251⟩,⟨⟨(R u7 Z716 7),(R Z4018 u26 26),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1542,Z2450,Z3475⟩,⟨⟨Z917,Z4099,Z917,Z917⟩,Z1788,(R u50 Z2765 50),Z3690⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3880,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1193,Z2060,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z3962 u26 26),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1424,Z2342,Z3323⟩,⟨⟨Z762,Z4037,Z762,Z762⟩,Z1589,(R Z2487 u128 128),Z3524⟩,⟨⟨(R Z969 u81 81),Z4126,(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z1868 u116 116),(R Z2802 u114 114),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3754,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z982,Z4136,Z982,Z982⟩,(R u37 Z1880 37),Z2808⟩,⟨⟨(R u7 Z339 7),Z3885,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1198,(R u57 Z2074 57),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z584,Z3967,Z584,Z584⟩,Z1429,Z2347,Z3330⟩,⟨⟨Z770,Z4043,Z770,Z770⟩,Z1597,(R u57 Z2503 57),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,Z4165,Z1028,Z1028⟩,(R u37 Z1910 37),Z2850⟩,⟨⟨(R u1 Z395 1),Z3909,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1223,(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R Z621 u5 5),Z3986,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1446,Z2370,Z3384⟩,⟨⟨Z795,Z4063,Z795,Z795⟩,(R Z1654 u128 128),(R (R Z2641 u113 113) u116 116),Z3615⟩⟩,⟨⟨⟨Z186,Z3828,Z186,Z186⟩,(R Z1102 u30 30),(R u37 (R u7 Z1971 7) 37),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z479,Z3931,Z479,Z479⟩,(R (R Z1282 u73 73) u81 81),Z2266,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z690,Z4004,Z690,Z690⟩,Z1531,(R u43 Z2394 43),Z3439⟩,⟨⟨(R u1 Z823 1),Z4084,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u50 Z1726 50),(R u101 Z2736 101),Z3658⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3863,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1172 71),Z2031,(R u121 Z2941 121)⟩,⟨⟨Z514,Z3948,Z514,Z514⟩,Z1374,(R u101 Z2316 101),Z3257⟩,⟨⟨(R u71 Z736 71),(R Z4023 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1547,Z2462,Z3495⟩,⟨⟨Z932,Z4107,Z932,Z932⟩,Z1831,(R u50 Z2771 50),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z4148,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨(R u7 Z343 7),Z3897,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1202,(R (R Z2112 u73 73) u107 107),Z3105⟩,⟨⟨Z590,Z3973,Z590,Z590⟩,Z1433,Z2353,Z3337⟩,⟨⟨Z774,Z4048,Z774,Z774⟩,Z1605,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3572⟩⟩,⟨⟨⟨Z155,Z3792,Z155,Z155⟩,Z1051,Z1931,Z2859⟩,⟨⟨Z410,Z3913,Z410,Z410⟩,Z1227,(R Z2169 u122 122),(R u121 Z3144 121)⟩,⟨⟨Z635,Z3990,Z635,Z635⟩,(R (R Z1471 u30 30) u31 31),Z2374,Z3390⟩,⟨⟨Z799,Z4067,Z799,Z799⟩,(R Z1658 u128 128),(R Z2645 u116 116),Z3619⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3832,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1129,(R u101 (R u71 Z1997 71) 101),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z3935,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R Z1337 u122 122),(R Z2270 u107 107),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z701,Z4010,Z701,Z701⟩,Z1535,Z2411,Z3449⟩,⟨⟨(R u50 Z868 50),Z4090,(R u50 Z868 50),(R u50 Z868 50)⟩,(R u50 Z1732 50),(R u50 Z2754 50),Z3665⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3873,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1182,Z2049,(R u121 Z3027 121)⟩,⟨⟨Z546,Z3955,Z546,Z546⟩,Z1390,Z2332,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z745 71),(R Z4030 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1581,Z2470,Z3506⟩,⟨⟨Z943,Z4112,Z943,Z943⟩,(R (R Z1844 u44 44) u52 52),Z2781,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3764,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1017 u82 82),Z4152,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u101 Z1898 101),Z2829⟩,⟨⟨(R u71 Z365 71),Z3901,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1210,Z2135,(R u57 Z3112 57)⟩,⟨⟨Z595,Z3978,Z595,Z595⟩,Z1437,Z2359,Z3352⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3578⟩⟩,⟨⟨⟨Z159,Z3818,Z159,Z159⟩,Z1076,(R u101 Z1936 101),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z447,Z3919,Z447,Z447⟩,(R u57 Z1248 57),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3166⟩,⟨⟨Z653,Z3996,Z653,Z653⟩,Z1495,Z2379,Z3417⟩,⟨⟨Z803,Z4072,Z803,Z803⟩,(R u37 (R u1 Z1677 1) 37),(R u37 Z2706 37),Z3635⟩⟩,⟨⟨⟨Z267,Z3840,Z267,Z267⟩,(R u7 Z1145 7),Z2022,(R u57 Z2926 57)⟩,⟨⟨Z494,Z3940,Z494,Z494⟩,Z1341,(R Z2274 u107 107),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4015,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1539,Z2435,Z3469⟩,⟨⟨(R u50 Z880 50),Z4096,(R u50 Z880 50),(R u50 Z880 50)⟩,(R (R Z1763 u66 66) u114 114),(R u50 Z2760 50),Z3674⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3877,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1187,Z2056,(R u121 Z3040 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3959,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1421,Z2339,Z3319⟩,⟨⟨Z758,Z4034,Z758,Z758⟩,Z1585,(R Z2484 u128 128),Z3512⟩,⟨⟨Z961,Z4118,Z961,Z961⟩,(R Z1865 u116 116),Z2795,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1021 u116 116),Z4161,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R u37 Z1906 37),Z2837⟩,⟨⟨(R u71 Z369 71),Z3905,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1217,(R Z2142 u58 58),(R u57 Z3123 57)⟩,⟨⟨Z599,Z3982,Z599,Z599⟩,Z1441,Z2366,Z3372⟩,⟨⟨Z788,Z4056,Z788,Z788⟩,Z1633,(R (R Z2616 u52 52) u59 59),Z3593⟩⟩,⟨⟨⟨Z163,Z3824,Z163,Z163⟩,Z1095,(R u101 Z1940 101),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z458,Z3925,Z458,Z458⟩,(R u57 Z1254 57),Z2262,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R Z675 u30 30),Z4000,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1527,Z2386,Z3433⟩,⟨⟨Z807,Z4078,Z807,Z807⟩,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3652⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3859,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1165 71),Z2027,(R u121 Z2935 121)⟩,⟨⟨(R u43 Z500 43),Z3944,(R u43 Z500 43),(R u43 Z500 43)⟩,(R (R Z1365 u28 28) u59 59),Z2299,Z3252⟩,⟨⟨(R u7 Z720 7),(R Z4019 u26 26),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1543,(R (R Z2456 u44 44) u64 64),Z3477⟩,⟨⟨Z919,Z4100,Z919,Z919⟩,(R Z1813 u107 107),(R u50 Z2766 50),Z3691⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3881,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1194,Z2061,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z573,Z3963,Z573,Z573⟩,Z1425,Z2343,Z3324⟩,⟨⟨Z764,Z4038,Z764,Z764⟩,Z1590,(R u57 (R u50 Z2490 50) 57),Z3525⟩,⟨⟨Z970,Z4128,Z970,Z970⟩,(R Z1869 u116 116),(R Z2804 u114 114),Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4137,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u37 Z1882 37),Z2810⟩,⟨⟨(R u7 Z340 7),Z3886,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1199,(R u57 (R u43 Z2076 43) 57),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z585,Z3968,Z585,Z585⟩,Z1430,Z2348,Z3331⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,Z1598,(R u50 Z2548 50),Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z4166,Z1032,Z1032⟩,(R u37 Z1911 37),Z2855⟩,⟨⟨(R u1 Z396 1),Z3910,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1224,(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R Z623 u5 5),Z3987,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1447,Z2371,Z3385⟩,⟨⟨Z796,Z4064,Z796,Z796⟩,(R Z1655 u128 128),(R (R Z2642 u113 113) u116 116),Z3616⟩⟩,⟨⟨⟨Z187,Z3829,Z187,Z187⟩,(R Z1123 u82 82),(R u37 (R u7 Z1973 7) 37),(R Z2908 u116 116)⟩,⟨⟨Z482,Z3932,Z482,Z482⟩,Z1317,Z2267,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z691,Z4005,Z691,Z691⟩,Z1532,(R u43 Z2395 43),Z3443⟩,⟨⟨(R u1 Z830 1),Z4085,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1727,(R u101 Z2742 101),Z3660⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3864,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1174 71),Z2033,(R u121 Z2944 121)⟩,⟨⟨Z525,Z3949,Z525,Z525⟩,Z1384,(R u101 Z2317 101),(R Z3258 u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z4025 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1550,Z2463,Z3500⟩,⟨⟨Z935,Z4109,Z935,Z935⟩,(R (R Z1839 u44 44) u52 52),(R u50 Z2772 50),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z4149,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u101 Z1890 101),Z2817⟩,⟨⟨(R u7 Z344 7),Z3898,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1203,Z2117,(R u57 Z3106 57)⟩,⟨⟨Z591,Z3975,Z591,Z591⟩,Z1434,Z2354,Z3339⟩,⟨⟨Z775,Z4049,Z775,Z775⟩,Z1606,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3574⟩⟩,⟨⟨⟨Z156,Z3805,Z156,Z156⟩,Z1058,(R u101 Z1932 101),Z2862⟩,⟨⟨Z440,Z3914,Z440,Z440⟩,Z1228,(R u43 Z2188 43),(R u121 Z3149 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z3992,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1472 u30 30),Z2375,Z3401⟩,⟨⟨Z800,Z4068,Z800,Z800⟩,Z1659,(R Z2646 u113 113),Z3620⟩⟩,⟨⟨⟨Z247,Z3833,Z247,Z247⟩,(R u7 Z1132 7),(R u101 (R u71 Z1999 71) 101),(R u57 Z2923 57)⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z3936,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R Z1338 u82 82) u122 122),(R Z2271 u107 107),Z3211⟩,⟨⟨Z702,Z4012,Z702,Z702⟩,Z1536,Z2418,Z3452⟩,⟨⟨(R u50 Z871 50),Z4093,(R u50 Z871 50),(R u50 Z871 50)⟩,Z1734,Z2755,Z3666⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3874,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1183,Z2051,(R u121 Z3029 121)⟩,⟨⟨Z547,Z3956,Z547,Z547⟩,Z1391,Z2333,(R Z3262 u128 128)⟩,⟨⟨(R u71 Z746 71),(R Z4031 u26 26),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1582,Z2472,Z3508⟩,⟨⟨Z948,Z4113,Z948,Z948⟩,Z1849,Z2788,Z3716⟩⟩⟩,⟨⟨⟨⟨Z61,Z3775,Z61,Z61⟩,⟨(R (R Z1018 u82 82) u116 116),Z4158,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R u101 Z1899 101),Z2830⟩,⟨⟨(R u71 Z366 71),Z3902,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1212,(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨Z596,Z3979,Z596,Z596⟩,Z1438,Z2361,Z3353⟩,⟨⟨Z780,Z4053,Z780,Z780⟩,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2594,Z3579⟩⟩,⟨⟨⟨Z160,Z3820,Z160,Z160⟩,Z1077,(R u101 Z1937 101),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z451,Z3920,Z451,Z451⟩,(R u57 Z1250 57),(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z656,Z3997,Z656,Z656⟩,Z1496,Z2382,Z3424⟩,⟨⟨Z804,Z4074,Z804,Z804⟩,(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3639⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3841,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),Z2023,(R u57 Z2927 57)⟩,⟨⟨Z496,Z3941,Z496,Z496⟩,Z1355,(R u37 Z2278 37),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4016,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1540,Z2437,Z3470⟩,⟨⟨(R u50 Z883 50),Z4097,(R u50 Z883 50),(R u50 Z883 50)⟩,Z1765,Z2762,Z3675⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3878,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1189,Z2057,Z3052⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3960,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1422,Z2340,Z3321⟩,⟨⟨Z759,Z4035,Z759,Z759⟩,Z1586,(R Z2485 u128 128),Z3515⟩,⟨⟨(R Z964 u81 81),Z4122,(R Z964 u81 81),(R Z964 u81 81)⟩,Z1866,Z2799,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1022 u82 82) u116 116),Z4162,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R u37 Z1907 37),Z2839⟩,⟨⟨(R u71 Z370 71),Z3906,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1219,(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57)⟩,⟨⟨Z602,Z3983,Z602,Z602⟩,Z1442,Z2367,Z3373⟩,⟨⟨Z790,Z4058,Z790,Z790⟩,Z1634,(R (R Z2618 u52 52) u59 59),Z3596⟩⟩,⟨⟨⟨Z164,Z3825,Z164,Z164⟩,(R Z1098 u30 30),(R u101 Z1941 101),Z2889⟩,⟨⟨(R Z461 u26 26),Z3926,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u121 Z1265 121),Z2263,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z677 u30 30),Z4001,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1528,(R u43 Z2388 43),Z3434⟩,⟨⟨Z808,Z4079,Z808,Z808⟩,Z1712,(R u37 Z2719 37),Z3653⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3860,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1167 71),Z2028,(R u121 Z2937 121)⟩,⟨⟨(R u43 Z503 43),Z3945,(R u43 Z503 43),(R u43 Z503 43)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u101 Z2304 101),Z3253⟩,⟨⟨(R u7 Z723 7),(R Z4020 u26 26),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1544,(R (R Z2458 u44 44) u64 64),Z3479⟩,⟨⟨Z921,Z4102,Z921,Z921⟩,(R Z1817 u107 107),Z2767,Z3694⟩⟩,⟨⟨⟨Z334,Z3882,Z334,Z334⟩,Z1195,Z2064,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z576,Z3964,Z576,Z576⟩,Z1426,Z2344,Z3325⟩,⟨⟨Z765,Z4039,Z765,Z765⟩,Z1592,(R u57 (R u50 Z2493 50) 57),Z3528⟩,⟨⟨Z971,Z4130,Z971,Z971⟩,(R Z1870 u116 116),(R Z2805 u114 114),Z3743⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
