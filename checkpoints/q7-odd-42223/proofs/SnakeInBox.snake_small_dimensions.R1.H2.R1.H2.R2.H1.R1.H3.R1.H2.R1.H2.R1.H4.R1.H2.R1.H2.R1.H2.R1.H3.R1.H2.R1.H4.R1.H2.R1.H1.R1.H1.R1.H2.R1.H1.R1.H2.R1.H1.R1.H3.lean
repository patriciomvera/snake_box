import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2446299 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16107823216) (lf 286725) (lf 286725)) (lf 128104447385737) (lf 6510321741) (lf 3293455)) (node (lf 1302663) (lf 30239992635415) (lf 1603340847750594596) (lf 3342675)) (node (lf 18143619751945) (lf 6912925767) (lf 69826572574823) (lf 3539321)) (node (lf 15100813471) (lf 5839167571) (lf 206716776947768) (lf 13087604776))) (node (node (node (lf 2483200005) (lf 136353804124246) (lf 2483200005) (lf 2483200005)) (lf 7315218469) (lf 69825498701911) (lf 3359011)) (node (lf 7674638256168252833928) (lf 11585104751532957909034) (lf 1612349146651181094) (lf 3318163)) (node (lf 972865490711117960) (lf 1794253) (lf 9372022478413690945710) (lf 3539327)) (node (lf 2751766533) (lf 120960776315028) (lf 208915397443676) (lf 116560447045686))) (node (node (node (lf 1237127) (lf 139654620758136) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 1843297) (lf 3424567)) (node (lf 5704425477) (lf 12819292319) (lf 1117024664621465768) (lf 3408231)) (node (lf 1279072873453092876) (lf 14832771277) (lf 132507057856689) (lf 14362001415)) (node (lf 56628003282983) (lf 136904298930391) (lf 70927023808625) (lf 15435874362))) (node (node (lf 92919001391241) (lf 132503030849705) (lf 123709890961569) (lf 3408201)) (node (lf 47832447049751) (lf 1613893) (lf 7584194661) (lf 3441009)) (node (lf 14966579355) (lf 1712209) (lf 2089209) (lf 10201022488)) (node (lf 8486322024707295297670) (lf 8255168603) (lf 3350935) (lf 16107724912)))) (node (node (node (node (lf 1335429) (lf 17047347326) (lf 1335429) (lf 1335429)) (lf 1044931881915957384) (lf 6241820749) (lf 3211543)) (node (lf 1187857) (lf 11437233557518980268054) (lf 130307766132933) (lf 3473749)) (node (lf 10330428900450345598984) (lf 4765294601) (lf 69826438291503) (lf 3391869)) (node (lf 15100813457) (lf 5839151123) (lf 1007723) (lf 117659019165736))) (node (node (node (lf 11074084997) (lf 131956428636256) (lf 11074084997) (lf 11074084997)) (lf 1351106279309082636) (lf 69825364418591) (lf 3309863)) (node (lf 5570224147) (lf 94905178124557991190806554) (lf 132506789404901) (lf 3490145)) (node (lf 6107389979) (lf 1794243) (lf 70926084202577) (lf 11274616839)) (node (lf 11342749859) (lf 1761367) (lf 69826438225983) (lf 126456051843126))) (node (node (lf 1140924421) (lf 16040452267) (lf 53332555735073) (lf 3309881)) (node (lf 10268876933) (lf 1144019320927797406) (lf 7181459499) (lf 3539303)) (node (lf 4228128799) (lf 13758931085) (lf 1085498367919587504) (lf 15301640199)) (node (lf 88858040197222780681601030) (lf 123709622493337) (lf 8658034785) (lf 1597519))) (node (node (lf 139277) (lf 132503030800529) (lf 1013431976714764448) (lf 3539273)) (node (lf 87421443301523) (lf 6778691653) (lf 893029) (lf 3359091)) (node (lf 8191210140627843104918) (lf 62128917192781) (lf 2089191) (lf 13892780056)) (node (lf 31339370061863) (lf 14967087323) (lf 3457285) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 126458065109076) (lf 1335443) (lf 1335443)) (lf 3959775267) (lf 123709890928845) (lf 3408153)) (node (lf 5436088337) (lf 12819292327) (lf 129757943210180) (lf 3424599)) (node (lf 119307280507017) (lf 180324605132808) (lf 132507192090855) (lf 3506557)) (node (lf 87650737709102135901454371) (lf 1531274456545771540) (lf 8523833435) (lf 131952670539816))) (node (node (node (lf 13221666949) (lf 131956697071716) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 140202833862875) (lf 3457321)) (node (lf 84672462880915) (lf 69823216705591) (lf 136904835915945) (lf 3342691)) (node (lf 2214813717) (lf 5436448837) (lf 13577380161132323012656) (lf 475143)) (node (lf 15369314469) (lf 1540278906820018198) (lf 14093889002892771967038) (lf 548922))) (node (node (lf 22541666230281) (lf 8781505959783715651750) (lf 12987084341976316379168) (lf 3522875)) (node (lf 954846693886673028) (lf 12752126112) (lf 16040943787) (lf 3211631)) (node (lf 4228112407) (lf 663631) (lf 1085497268139327664) (lf 16107044871)) (node (lf 127004935774371) (lf 1008925627905638552) (lf 3187075) (lf 14362894422))) (node (node (lf 385041) (lf 3691405331) (lf 6913040483) (lf 3260747)) (node (lf 118208171548823) (lf 55530505150469) (lf 132507057823949) (lf 3539315)) (node (lf 53328528793625) (lf 7583965201) (lf 1892535) (lf 125354526933016)) (node (lf 10920724719606218145800) (lf 1810525) (lf 3547567) (lf 14362992726)))) (node (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 15704899755) (lf 123160135106764) (lf 3391773)) (node (lf 14026940553) (lf 66524279136281) (lf 1892455) (lf 3359067)) (node (lf 720660063086346376) (lf 745551) (lf 132507192058031) (lf 3408255)) (node (lf 1351717) (lf 121510599237781) (lf 8658051165) (lf 12214362166))) (node (node (node (lf 188423) (lf 136354877866086) (lf 188423) (lf 188423)) (lf 7449468967) (lf 140202833862815) (lf 3522861)) (node (lf 5704425491) (lf 69823216672799) (lf 136905372803241) (lf 3457381)) (node (lf 2214764557) (lf 5167947789) (lf 132507192107185) (lf 1105999)) (node (lf 1368103) (lf 999917878962077846) (lf 140203706269886) (lf 14227767354))) (node (node (lf 79790579942186610048679940) (lf 3288670225) (lf 123710025179345) (lf 3547567)) (node (lf 30238650343447) (lf 680003) (lf 7315742821) (lf 3309935)) (node (lf 10805829783) (lf 1712335) (lf 811091) (lf 17046683655)) (node (lf 100617059360931) (lf 1794139) (lf 3260675) (lf 15302418532))) (node (node (lf 9961593105864873607174) (lf 1343636) (lf 6913024035) (lf 3457357)) (node (lf 7896026205551489900678) (lf 125908377182341) (lf 131957302001868) (lf 3424633)) (node (lf 53328528744465) (lf 123709085556881) (lf 25233981561) (lf 139648178307096)) (node (lf 97318121824393) (lf 6241869909) (lf 3162383) (lf 15302516836))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16643981391) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 6510321741) (lf 3326223)) (node (lf 1433735) (lf 34638307581975) (lf 1603336999258325028) (lf 3375445)) (node (lf 10330320810210796666888) (lf 963883583311200390) (lf 62129856897071) (lf 3187075)) (node (lf 10805780625) (lf 6107603027) (lf 16712016089) (lf 11274936360))) (node (node (node (lf 4630683653) (lf 139652339056726) (lf 4630683653) (lf 4630683653)) (lf 7315267621) (lf 53332690001951) (lf 3391779)) (node (lf 1204243) (lf 11585104751532957909018) (lf 1612345298024710182) (lf 3375457)) (node (lf 1269787) (lf 1925325) (lf 1974385) (lf 3211649)) (node (lf 6778331173) (lf 118761551593620) (lf 208915800096860) (lf 117659958689846))) (node (node (lf 1368199) (lf 16040468655) (lf 53332690051153) (lf 3473719)) (node (lf 10268876947) (lf 17114325175) (lf 1925227) (lf 3424615)) (node (lf 1279072873855746060) (lf 15906513101) (lf 132507057660081) (lf 14362402902)) (node (lf 56628540153895) (lf 123709622509721) (lf 70927023808609) (lf 16107044922))) (node (node (lf 684626317392527492) (lf 16174686383) (lf 123709890896033) (lf 3424585)) (node (lf 84022336846697872777953286) (lf 5704884293) (lf 7584194637) (lf 3457393)) (node (lf 12819095703) (lf 6510223437) (lf 2040039) (lf 10201096216)) (node (lf 1384489) (lf 6376087579) (lf 3391749) (lf 16643981379)))) (node (node (node (node (lf 1597573) (lf 117661971955796) (lf 1597573) (lf 1597573)) (lf 1044931881915941000) (lf 761941) (lf 3277079)) (node (lf 5435957261) (lf 11437260579666835849238) (lf 130307766132901) (lf 3490133)) (node (lf 10330428900450345582600) (lf 5436399625) (lf 110620845065368920025317422) (lf 3416479)) (node (lf 1335331) (lf 102157552558725185994768402) (lf 1007707) (lf 123156577386536))) (node (node (node (lf 13221568645) (lf 136354475212896) (lf 13221568645) (lf 13221568645)) (lf 1351139265060618276) (lf 105784551419033653416149022) (lf 3326247)) (node (lf 82814444134824463330082835) (lf 1564735) (lf 128108608659625) (lf 3514795)) (node (lf 120407194820755) (lf 1925315) (lf 13577380161132323242064) (lf 11275395112)) (node (lf 125905424130211) (lf 52232641372183) (lf 14093889002893577404510) (lf 131953610063926))) (node (node (lf 22541666164741) (lf 12819226791) (lf 12987084341976450695248) (lf 3359035)) (node (lf 117108257235077) (lf 1564849) (lf 109412288176133265261609002) (lf 3359083)) (node (lf 6375612447) (lf 15906611405) (lf 8892402629997261095088) (lf 15301927012)) (node (lf 88859811084653856798556166) (lf 136903762026649) (lf 8657969249) (lf 14227767363))) (node (node (lf 106501) (lf 16174686353) (lf 1013431976714698912) (lf 3162443)) (node (lf 100615582834835) (lf 5704818693) (lf 7315693645) (lf 3391859)) (node (lf 1318945) (lf 53331750395921) (lf 2089175) (lf 116558433779736)) (node (lf 10920724719606218145828) (lf 14832853147) (lf 3482023) (lf 14227767375)))) (node (node (node (node (lf 1597587) (lf 131955623329876) (lf 1597587) (lf 1597587)) (lf 7181131819) (lf 123160135155924) (lf 3424537)) (node (lf 82209907429036952849055752) (lf 104465886920854) (lf 129757943210148) (lf 3473751)) (node (lf 88520954912905) (lf 180325276237832) (lf 140203907735787) (lf 3539325)) (node (lf 11208532131) (lf 1531270608053633044) (lf 8523833403) (lf 136350717116456))) (node (node (node (lf 13221798021) (lf 136354743648356) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 123710025195679) (lf 3506473)) (node (lf 1220629) (lf 69823216705583) (lf 136905372803301) (lf 3375461)) (node (lf 6241394715) (lf 7315529805) (lf 13577380161132188794928) (lf 1105978)) (node (lf 125905424130181) (lf 1540282755446259734) (lf 17114718399) (lf 1597498))) (node (node (lf 1677860873) (lf 1450033) (lf 123710025212121) (lf 3309887)) (node (lf 1237015) (lf 1597507) (lf 130857723322538) (lf 3244399)) (node (lf 6375596055) (lf 647239) (lf 1007715) (lf 16107233392)) (node (lf 100617059377319) (lf 1117012018962530456) (lf 3195139) (lf 15033172035))) (node (node (lf 647185) (lf 3959840803) (lf 7181475939) (lf 3293515)) (node (lf 118209782161559) (lf 55531042021381) (lf 131957302051044) (lf 3252619)) (node (lf 2214797329) (lf 62128917192721) (lf 1761463) (lf 126454038577176)) (node (lf 10920724719606218129416) (lf 53332555817045) (lf 3178761) (lf 15033172047)))) (node (node (node (node (lf 1409359877) (lf 125358687682646) (lf 1409359877) (lf 1409359877)) (lf 15704875170) (lf 1826911) (lf 3522845)) (node (lf 11879587985) (lf 66524279021593) (lf 56631493189671) (lf 3391835)) (node (lf 972865490711134356) (lf 876623) (lf 140203907735727) (lf 3441023)) (node (lf 2751766563) (lf 119311307415701) (lf 1711438235333132380) (lf 13087719478))) (node (node (node (lf 319495) (lf 139653412798566) (lf 319495) (lf 319495)) (lf 7449600047) (lf 8265145767599913156766) (lf 3522863)) (node (lf 1677893637) (lf 11732696719070832476190) (lf 1117024664621465828) (lf 3506533)) (node (lf 6241394709) (lf 7315628109) (lf 132507192074417) (lf 1695879)) (node (lf 30239321546787) (lf 123709622509781) (lf 8658083961) (lf 14362001466))) (node (node (lf 84122371432581) (lf 7583703081) (lf 123710025179297) (lf 3178821)) (node (lf 47830836387863) (lf 811075) (lf 7315742821) (lf 3342703)) (node (lf 12819112095) (lf 1695943) (lf 811059) (lf 17046757502)) (node (lf 6715398561535624495238) (lf 6376104027) (lf 3285391) (lf 15435874371))) (node (node (lf 1187975) (lf 1499191) (lf 106993846205060452603936802) (lf 3178833)) (node (lf 7896026205551422750854) (lf 954875284410613892) (lf 1957999) (lf 3449251)) (node (lf 10625756950164884619280) (lf 132506252353681) (lf 206716776947768) (lf 100066832859176)) (node (lf 128104984289447) (lf 761947) (lf 3211535) (lf 15435874383))))) (node (node (node (node (node (lf 1106053) (lf 16644694136) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 794717) (lf 3490065)) (node (lf 1433759) (lf 11437260579666835947558) (lf 13134568224772871192612) (lf 3391829)) (node (lf 10330428900450345598996) (lf 1035941177349128326) (lf 69826572574767) (lf 3219847)) (node (lf 123705863905425) (lf 5704933395) (lf 16712007896) (lf 13892911144))) (node (node (node (lf 78582687194285503361908741) (lf 125359358771296) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315267597) (lf 69825498701855) (lf 3211559)) (node (lf 1543675923) (lf 11585104751532957843482) (lf 1612349146650951718) (lf 3408225)) (node (lf 3959676955) (lf 1794255) (lf 70926084202605) (lf 10200743943)) (node (lf 55528088969221) (lf 120960574849172) (lf 2089087) (lf 123157516910646))) (node (node (lf 1630343) (lf 11745452199) (lf 70925010329693) (lf 3506487)) (node (lf 117108257235091) (lf 17114325167) (lf 7449976939) (lf 3457383)) (node (lf 1302559) (lf 14832738501) (lf 132506789224625) (lf 15033171975)) (node (lf 56628540137507) (lf 136903762043033) (lf 70927023743073) (lf 16643981370))) (node (node (lf 756683911430455428) (lf 11879653521) (lf 123709622460577) (lf 3457353)) (node (lf 84023517438318590189256710) (lf 6778626117) (lf 925805) (lf 3482023)) (node (lf 14966579351) (lf 7583965261) (lf 2040023) (lf 13087473688)) (node (lf 31338833174565) (lf 6107586587) (lf 3416479) (lf 16644595832)))) (node (node (node (node (lf 1204359) (lf 123159530176596) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 761933) (lf 3326231)) (node (lf 3288473609) (lf 11437260579116744491030) (lf 128108474179749) (lf 3359063)) (node (lf 88520954929301) (lf 5436383241) (lf 110621361578709332567638062) (lf 3441021)) (node (lf 2617548835) (lf 1744981) (lf 1007675) (lf 125355600674856))) (node (node (node (lf 10000375941) (lf 139653010145376) (lf 10000375941) (lf 10000375941)) (lf 1351139265060569100) (lf 105785658228184424664121374) (lf 3375401)) (node (lf 10134659219) (lf 34638576148527) (lf 136905372803303) (lf 3539297)) (node (lf 14631026843) (lf 1925339) (lf 13577380161132323242032) (lf 12214255623)) (node (lf 15369281699) (lf 1540282755446358086) (lf 14093889002893577404478) (lf 136351656640566))) (node (node (lf 1677795333) (lf 16040452263) (lf 12987084341976450695200) (lf 3391803)) (node (lf 14295441557) (lf 1564833) (lf 16040960235) (lf 3441003)) (node (lf 2080595991) (lf 14832738445) (lf 1085498367919390896) (lf 15435874311)) (node (lf 96218610196643) (lf 136904298930329) (lf 70926621089889) (lf 14228676692))) (node (node (lf 630797) (lf 3959873587) (lf 1013431976446263456) (lf 3195211)) (node (lf 118207768879251) (lf 6778560517) (lf 893005) (lf 3424627)) (node (lf 2214846489) (lf 7584096337) (lf 2089143) (lf 117657945423896)) (node (lf 10920688686960707141640) (lf 14967070875) (lf 3514795) (lf 14228774996)))) (node (node (node (node (lf 1597603) (lf 136353669906516) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 123160135155916) (lf 3490073)) (node (lf 10805715081) (lf 31339772715033) (lf 127558718357668) (lf 3490135)) (node (lf 119307280490633) (lf 180325276221448) (lf 132507192090799) (lf 3359103)) (node (lf 11476983971) (lf 12544200348022960848916) (lf 8255266875) (lf 139649252048936))) (node (node (node (lf 1105927) (lf 139653278580836) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 140202833862871) (lf 3522857)) (node (lf 1677893651) (lf 69823216705567) (lf 132506789388457) (lf 3391845)) (node (lf 6241345557) (lf 6241755205) (lf 132507192107241) (lf 1105987)) (node (lf 15369281669) (lf 12617996332616565440534) (lf 17114587327) (lf 647226))) (node (node (lf 2751602697) (lf 3288719401) (lf 123710025212113) (lf 3326271)) (node (lf 30238247673875) (lf 565315) (lf 1941613) (lf 3260783)) (node (lf 6375858207) (lf 778319) (lf 1007699) (lf 16643981319)) (node (lf 127005338443943) (lf 1117015867454570648) (lf 3227907) (lf 15033983072))) (node (node (lf 647199) (lf 3959840787) (lf 6778806307) (lf 3342667)) (node (lf 100615985488019) (lf 97926681115943859833552900) (lf 131957302051020) (lf 3375481)) (node (lf 6509830169) (lf 101553901350691461298487312) (lf 1144050660230742198) (lf 131951596797976)) (node (lf 92919941079177) (lf 6510321755) (lf 3227913) (lf 15034081376)))) (node (node (node (node (lf 4630585349) (lf 126458199326806) (lf 4630585349) (lf 4630585349)) (lf 3288686629) (lf 53332690034775) (lf 3440927)) (node (lf 14027071633) (lf 1405189058262908952) (lf 61029808136231) (lf 3211615)) (node (lf 972861642219094152) (lf 12175328519692063703106) (lf 140203773452463) (lf 3473791)) (node (lf 55528088969251) (lf 121510330671253) (lf 208915800211564) (lf 12214460470))) (node (node (node (lf 581639) (lf 136355548954736) (lf 581639) (lf 581639)) (lf 91277957943850287122169894) (lf 9371954918371161129118) (lf 3359031)) (node (lf 5704458261) (lf 11732696719070564040734) (lf 1080992019110461608) (lf 3539301)) (node (lf 1279072873855795220) (lf 100344827939109294114897932) (lf 132507191877809) (lf 14227767303)) (node (lf 56627600613411) (lf 136903762043093) (lf 8658083953) (lf 15033172026))) (node (node (lf 92918464454789) (lf 7583703057) (lf 123710025113761) (lf 3227973)) (node (lf 47832447000599) (lf 1614019) (lf 893035) (lf 3375473)) (node (lf 14966595743) (lf 1827023) (lf 679987) (lf 92369177608216)) (node (lf 8486285992611741450374) (lf 6241869907) (lf 3293443) (lf 15436636262))) (node (node (lf 1302673) (lf 34638441930791) (lf 1876069) (lf 3211601)) (node (lf 1253401) (lf 1026932878448541828) (lf 62129856929895) (lf 3473785)) (node (lf 10805829785) (lf 1008921229322190992) (lf 206716776947768) (lf 11274764328)) (node (lf 128104447402121) (lf 6510321749) (lf 3244303) (lf 15436734566))))) (node (node (node (node (node (lf 1204357) (lf 17046683727) (lf 1204357) (lf 1204357)) (lf 1044928033423917192) (lf 6241820749) (lf 3522835)) (node (lf 927837191354318982) (lf 11437260579666835947542) (lf 1603340847750348836) (lf 3424597)) (node (lf 10330428896601853558792) (lf 5436399685) (lf 69826438324327) (lf 3375485)) (node (lf 15100813465) (lf 6107619411) (lf 1040507) (lf 116559507521576))) (node (node (node (lf 10000343173) (lf 126458870415456) (lf 10000343173) (lf 10000343173)) (lf 7315169293) (lf 69825364451415) (lf 3227943)) (node (lf 5570207763) (lf 11585104749883086422042) (lf 1071984270166769830) (lf 3440993)) (node (lf 3959644179) (lf 1925327) (lf 62129856946257) (lf 10201653272)) (node (lf 6778298373) (lf 990910679573102740) (lf 70927023726687) (lf 125356540198966))) (node (node (lf 1122313) (lf 12819226795) (lf 70925010329681) (lf 3522871)) (node (lf 14295408787) (lf 17114325151) (lf 7449960491) (lf 3506535)) (node (lf 2214846487) (lf 15906480325) (lf 1085498367919587536) (lf 15033491552)) (node (lf 56628540203047) (lf 136904298930389) (lf 8658034801) (lf 17046683706))) (node (node (lf 756688309476966532) (lf 16174686377) (lf 1013431976714764496) (lf 3490121)) (node (lf 84023517546408279781031942) (lf 5167947781) (lf 7315693645) (lf 3539313)) (node (lf 14966841503) (lf 5436448785) (lf 2039991) (lf 10201194520)) (node (lf 22542605918217) (lf 104576584825608357357961242) (lf 3449251) (lf 17046683715)))) (node (node (node (node (lf 1335431) (lf 125358553464916) (lf 1335431) (lf 1335431)) (lf 3959808043) (lf 123709890978005) (lf 3375385)) (node (lf 5435957257) (lf 105015642742935) (lf 130307497435301) (lf 3408215)) (node (lf 88520954929289) (lf 180325276237892) (lf 110621361574202983892762670) (lf 3473789)) (node (lf 6644129827) (lf 1531274456545771588) (lf 8523833451) (lf 126455112319016))) (node (node (node (lf 11074183301) (lf 126459138850916) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 123710025195735) (lf 3408169)) (node (lf 10403094675) (lf 34638576148511) (lf 132506789404841) (lf 3309923)) (node (lf 14631002258) (lf 1053962173398220994) (lf 111225898279995991998988336) (lf 12214919222)) (node (lf 11342749829) (lf 1540282755446358038) (lf 14093889002893577273406) (lf 139650191573046))) (node (node (lf 2751537157) (lf 16040583343) (lf 12987084341976450596896) (lf 3440955)) (node (lf 14295408773) (lf 1450145) (lf 15906726059) (lf 3539307)) (node (lf 6375596059) (lf 15906480269) (lf 1085498367650955440) (lf 15436144742)) (node (lf 100616656707747) (lf 1117015867454570708) (lf 14167680482238152966240) (lf 14362001475))) (node (node (lf 13691363460) (lf 3691405347) (lf 1013430876934635680) (lf 3244363)) (node (lf 100615985504407) (lf 55531042086981) (lf 132507057873125) (lf 3506547)) (node (lf 6509830175) (lf 6510223377) (lf 1892567) (lf 123155503644696)) (node (lf 10920724715757726105608) (lf 122060556427418) (lf 3522821) (lf 14362001487)))) (node (node (node (node (lf 873787397950718084) (lf 139652204838996) (lf 873787397950718084) (lf 873787397950718084)) (lf 11678343330) (lf 121510666338508) (lf 3522841)) (node (lf 11879456905) (lf 66524279136297) (lf 129757741613220) (lf 3539287)) (node (lf 119307817394313) (lf 647245) (lf 140203907735783) (lf 3383707)) (node (lf 93469629776035) (lf 1531274456545656852) (lf 8255135803) (lf 12214288438))) (node (node (node (lf 73735) (lf 131956831289446) (lf 73735) (lf 73735)) (lf 4228243495) (lf 123710025162911) (lf 3457325)) (node (lf 46730922074131) (lf 69823216672815) (lf 136904835899561) (lf 3424613)) (node (lf 6241345549) (lf 7315497029) (lf 132507192107217) (lf 1597575)) (node (lf 1026913085091496068) (lf 122610110881991) (lf 140203773386943) (lf 1695802))) (node (node (lf 2751668233) (lf 7583703087) (lf 123710025212065) (lf 3350935)) (node (lf 47830433718291) (lf 581699) (lf 7584194667) (lf 3285391)) (node (lf 86441664369572614550798358) (lf 909391) (lf 1007667) (lf 16644104312)) (node (lf 127005875314855) (lf 1117015867454554264) (lf 3252619) (lf 15301640259))) (node (node (lf 647215) (lf 1351829) (lf 7181492323) (lf 3440973)) (node (lf 7895918115861830975622) (lf 125908377247941) (lf 130307833233612) (lf 3408249)) (node (lf 6509830161) (lf 132506252353741) (lf 2039929) (lf 136349643374616)) (node (lf 128104447402149) (lf 6241869909) (lf 3293449) (lf 15301640271)))) (node (node (node (node (lf 4630618117) (lf 131955757547606) (lf 4630618117) (lf 4630618117)) (lf 7315267627) (lf 69825498701915) (lf 3178785)) (node (lf 14027202705) (lf 11584834533905444192282) (lf 1612349146651181126) (lf 3277151)) (node (lf 972865490711134344) (lf 1695949) (lf 8855513644349823500462) (lf 3506559)) (node (lf 6778298403) (lf 120960776315076) (lf 208915800211548) (lf 13893025846))) (node (node (node (lf 1122439) (lf 139654083887216) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 9371950412022486253726) (lf 3408183)) (node (lf 46730922074117) (lf 12819292335) (lf 1117020816129425576) (lf 3359079)) (node (lf 1279072873855795212) (lf 14027432133) (lf 132507057856721) (lf 14228185172)) (node (lf 30239724216359) (lf 119311441764505) (lf 8658083937) (lf 15301640250))) (node (node (lf 92919001325701) (lf 11879702697) (lf 123709890961617) (lf 3375433)) (node (lf 47832446984211) (lf 1630403) (lf 7584194661) (lf 3408241)) (node (lf 12819095707) (lf 1958095) (lf 1666398938913718322) (lf 100065759117336)) (node (lf 8486322021408760414342) (lf 6241869851) (lf 3326211) (lf 16107044931))) (node (node (lf 1433745) (lf 31339772698647) (lf 1603340847750594628) (lf 3277139)) (node (lf 31337759301641) (lf 1630279) (lf 69826572574827) (lf 3506553)) (node (lf 123705863954585) (lf 1080978823360118928) (lf 25233924152) (lf 11274838056)) (node (lf 97318121808009) (lf 6510321749) (lf 3260687) (lf 16107044943))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x210e1b4840308a1 0x21161d7855d050d 0xe3a423c0dd0761 0x1efc3dc884985d2) (w 0x213638586f69097 0x21462bd884f8e12 0x9a42a748538b3a 0x16342ce485586f6)) (q (w 0x82c0c981e090af 0xcb420b48598412 0x19ba42ec4f710b7 0xc18e85d50de6) (w 0x2186385868490bf 0x1752431c6e50d71 0x17ea2ebc0030bae 0xc03c85d30e0a))) (q (q (w 0x1ac093812510cb 0x6da433c143027a 0x15420dbc0070022 0x12d4134820b0132) (w 0x21ae38b863c90d3 0x1acc35fc7170d7d 0x21be43586f490db 0x1c22438c37b08d5)) (q (w 0x17b434548738e16 0x21d612985508bdb 0x99c043806110b1 0x6240434859858e) (w 0x101422648778302 0x5f40c1808690f3 0x1e42f0860290f7 0x12842ad82888bc3)))) (q (q (q (w 0x7ac0cc84928c07 0x21f6129853b0a72 0x157a43dc87b05a1 0xb0c42c487f8dd2) (w 0x2206205859e90b3 0x1c1a441c0c50741 0x167c37488858e2e 0x13542ce46e98abe)) (q (w 0x22263858610910f 0x1a42445c1c30941 0x223e38d888d8df6 0x1c6c320c6fb0c81) (w 0x224e210844c9123 0x128444ac6bf0de9 0x226637d86f8912f 0x1c5244dc6fb0e35))) (q (q (w 0x17c432347158e2e 0x1b0e37d86c28c8f 0x1b7a44ec7150db9 0x1c2c352489f90e6) (w 0x228e22688a18e12 0x1aa2452c48d0745 0x22942c246a98d56 0x22a6382866c914f)) (q (w 0x22ae03c831d0bf6 0x18f631e87170c1d 0x18b2456c2b10b5d 0x1c5435148af90d6) (w 0x22ce25b85849163 0x82245ac2670a9d 0x61c3c548b784ce 0x1ecc39980169173))))) (q (q (q (q (w 0x1ade37d86b68f67 0x22ee39f87ed010d 0x1bda3e6c7cd002d 0x22fe1c988bd90c2) (w 0xe5a460c0c70161 0xe041c948c387fe 0x179e2f386a6918b 0x1b7c463c70b0d69)) (q (w 0x232e12f80869193 0x18da35ac84d0d69 0x186a31bc70f0dca 0x74c104461b8be2) (w 0xafc149484d84be 0x233e3558710919b 0x2332468c1cf0525 0x1b9434448cd83a6))) (q (q (w 0x1a9422848d38d72 0x61c1e6811e91ab 0x2366238848291af 0x1c3a46dc1cd0405) (w 0x18dc2ce48dd8dca 0x21b42414637845a 0x23862c6859e91bf 0x1672471c86d0945)) (q (w 0x239e2c388e589d2 0x1794474c6f70af1 0x23b62f586fc91d7 0x1862477c51b010d) (w 0x98410446198e16 0x8240c9820a91e3 0x21a47ac26711e7 0x1c1a47bc2c5058e)))) (q (q (q (w 0x23ee2d788f98e2a 0x16ba2f2c5e511a9 0x6e40cb48d58842 0x23fe0d8827891fb) (w 0x14aa480c66d0639 0x99c10549038a02 0x241e2ab859e920b 0x1a1a484c2b1050d)) (q (w 0x242e38686878df6 0x243612682430411 0x98628d82610a9d 0xa82487c5570b5d) (w 0x23c18749118b26 0x161c2ce49138622 0x245e1b98532922b 0x120248cc7050ba5))) (q (q (w 0x19ac18e491b88e2 0x90c04345d18ba2 0x98c043409b8136 0x32c1d1466b84d6) (w 0x247e2778490923b 0x192a490c86b0e0d 0x6244774885910a 0xbe424a48ef8302)) (q (w 0xbdc1cf49238366 0x15e4427859c924b 0xb42494c4df124f 0x1a32495c18304ca) (w 0x70c0f7468d8e2e 0x24be0e181ea925b 0x24c624085530b39 0x1672499c8f90b3d)))))) (q (q (q (q (q (w 0x16342de82b111f6 0x24d60e1828491f7 0x160249bc36d0625 0xac17d49398b92) (w 0x81c2498495068e 0x120249dc9230366 0x185249ec5a10aa6 0x24fe37f86158d56)) (q (w 0x176e18e85db0ce1 0x80a338c1a103e5 0x99c2a84941821e 0x251625584929287) (w 0x5d44a3c0570215 0x252e17483969293 0xe4a4a6c2e91189 0x252a4a7c4830ab2))) (q (q (w 0xba4243495187fe 0xe3c22183ac92a7 0x11c423f4955861e 0x2566463862e92af) (w 0xc72342c8890d09 0x2f44a4466f8cde 0x252625484929113 0xe421a4c349092d)) (q (w 0x22f61c0857f117a 0x18c24adc86f0afd 0x23b431845eb8bd6 0x23b617083108c63) (w 0xc044aec471093d 0x17ee2fd807892bf 0x184a2f8c5f10c2d 0x137c2ce46138df6)))) (q (q (q (w 0x237646e86b88c2f 0x5d422849618b36 0x259618084a292c7 0xa1a4b3c4b70929) (w 0x227c299496981ba 0xe424b6c59d12d7 0x25c62d0896f9216 0x25ce17084d5092d)) (q (w 0x21924abc2e912ad 0xa4bac0d901aa 0x175637985d5016a 0x217a4bbc5550721) (w 0x11fa4bcc47708f2 0xe04174839311a6 0x25f646e848092f7 0x25fe2ab855b0b42))) (q (q (w 0x260614981f504f1 0xfc4372870f0b41 0x256424046b98d72 0xc72497c471125e) (w 0x10142cf46758cea 0x15324c2c58d1307 0x1afc383498789a2 0x9c08980629313)) (q (w 0x17943844113812a 0x179c34845e586da 0x1a46346865e8bcf 0x41a2fac6f30be9) (w 0x1bec370498b81aa 0x37408346e18df2 0x1976379865c931b 0xeb24c7c5c90af1))))) (q (q (q (q (w 0x21a4c8c387083a 0x99c16849938e66 0x265e428859e932b 0x104a4ccc5870b76) (w 0x15ea209c4190642 0x139441844198b8e 0xe041d8499b89d2 0x1a2c46785a2933b)) (q (w 0xd7c1ac854e8d17 0x216e191885a919f 0x168a4cfc0610141 0x1a3437a49a190a2) (w 0x232e13288ca9347 0x269647b84390b71 0x115421c866b0a99 0x16e41558934934f))) (q (q (w 0xd743cf87850ffa 0xafc04349a986be 0x34c08c49ab8582 0x26be0758118935b) (w 0xe42384c8eb0e11 0x84c15048eb8702 0x23dc28d85b89363 0x26ce22b818910ee)) (q (w 0x1eea4dac5870b5d 0x26de3de87c70842 0x17fa1d5c3ab0945 0x161c2cf45ff8dae) (w 0x26ee427859e9373 0x26f61ae835908d9 0x26fe03f807d0591 0x187e2fc87030c3d)))) (q (q (q (w 0x270622583070759 0x152230fc61f00f1 0x109c45549c38a2e 0x213c2d049c58852) (w 0xdec2a649c78afe 0xd2c2a649c984d6 0x213c2cd49cb8682 0x264e3db8992939b)) (q (w 0x167a4e7c0f30771 0x146c2a6496f92de 0x171c2dd883e93a3 0x2be057812e93a7) (w 0x4841a6802d00dd 0x1bd2097c061133e 0x1c1436849d58e2a 0x19b618e850b0cda))) (q (q (w 0x1ac24ebc0e90161 0xc23d85df0cae 0x21fe38b887e8d63 0x11ac4ecc53d0b71) (w 0x161c428859a93b7 0x192e38b864a93bb 0x121a328c6590ca1 0x16b24efc6fd10c6)) (q (w 0xc4237cc6f91136 0x174c001489b85d2 0x278606e87ba8ba7 0x22a618e88a90d39) (w 0x246600189190c11 0xeba2ffc5ff00f1 0xb424f1c38101ba 0x25dc2cf49e58586))))))) (q (q (q (q (q (q (w 0x27a623884a093cf 0xfc08949eb8a02 0x19e01f80668227 0x77a182c2df0609) (w 0xd7c29041df8086 0xb7e16f83028a43 0x10fa181c35d0875 0xb7417e443b86ba)) (q (w 0x10f61ae843c85fb 0x76a0f0c04303c1 0xd7c28f41db8086 0x77602181dc887f) (w 0x3ea07cc04101f1 0x10407b40fb8082 0xdf61ac837c81ef 0x18a1bfc35906fd))) (q (q (w 0xfc0324063807e 0xbee16e82fa80cb 0x39204dc35f0135 0xe407340e58072) (w 0xdd61a8837481cf 0xbd201bc03700b1 0xd54216405985aa 0x10ae1aa842a85eb)) (q (w 0x142a216c3570a1d 0xd5c286450b86ae 0x11ee16d847a8a1b 0x72a1c5c2d90715) (w 0xe407141cb8076 0x72601d81c881c7 0x25e2287c26d1211 0xd5c336451f85b6)))) (q (q (q (w 0x2426005893a8cdb 0x269a49dc03912e9 0x177c001497586ba 0x17662ec80028bbf) (w 0x92001c5dd0005 0x17a401245dd8bc6 0x962f780248bc7 0x1e22f4c5fd00f1)) (q (w 0x180403c45ef8bf2 0x24e302809280f3 0x55a055c6070155 0x188c0c841578c3a) (w 0x64631081908bf3 0xc7211ec63b0479 0x19e419e431d8ce6 0xcf633b833c8bfb))) (q (q (w 0xe2a300c67f0715 0x1a6c1f3438b8d02 0xf9e34c83e68c0b 0x132a23dc6af08f5) (w 0x1b2c26546078d9e 0x132e36684ca8c3b 0x157a310c6eb0abd 0x1bc42af46238dda)) (q (w 0x157e377855e8c77 0xf9a0c8c7170321 0x1c5c30e43e78e2e 0x199637286648c3b) (w 0x1b8a339c6e50d89 0x1b942f146778dca 0x17f637285fc8bc7 0x1a52333c6ab0ccd))))) (q (q (q (q (w 0x1aac04946798d56 0x1936385864c8127 0x17e22eec70b0bb9 0x1c2c30245f98e16) (w 0x188638586208c0b 0x188a331c6fb0cc5 0x196431c46238df6 0x18d632c86348c73)) (q (w 0x2aa012c6590049 0x196411e40ab8cb2 0x17be38185ee847b 0x24022e9c7050ba5) (w 0x1bcc31346598e0a 0x19fe36b86d48c4f 0x17da2ecc6d70bb1 0x1a8400145f78d42))) (q (q (w 0x1e635080788007 0x183218ec6a10639 0x195c315460d8cae 0x195632b86548c57) (w 0x5a2efc6570bbd 0xcac00b42dd85ba 0xb4e16980168657 0x5a194c329002d)) (q (w 0x1e0400b46578f92 0x1a563f480168d03 0x5a34cc7d9002d 0x1f4400b469b8fba) (w 0x1aae3cd80168d43 0x5a357c7e5002d 0x1f5400b46c58eca 0x5e3f080168d97)))) (q (q (q (w 0xcba009c013065d 0x54197400b8016 0xcbe39b832e802b 0xb7a182c35b0609) (w 0x1cd416942df86b6 0xd6e39c865685a7 0x1a02197c73b065d 0x1d6c34a46578e56)) (q (w 0x1a563a586988d03 0x1a8234cc74f0d35 0x1cfc3e6469b8e86 0x1aae39786aa8d43) (w 0x1b12357c7570d5d 0x1d1c36546c58e4e 0x5e3a980168d97 0x24a2366c5bb13b9))) (q (q (w 0xb1442c46cf8b8e 0x1b5e00986a08dab 0x1b8e1a583470749 0x1b961dc856f0609) (w 0x11ba375c37b0aa1 0x6fc14246ed86f6 0x68c0f946ef84da 0x1a41b780928de3)) (q (w 0x1bce1a382fa8127 0x207237dc4950926 0x7ba381c5630aca 0x7c2382c1bb0336) (w 0x1c2e49d81bf04aa 0xe5a38bc25b0a65 0x18f4287473785d6 0x6ec49d463d820e)))))) (q (q (q (q (q (w 0x1d9610788648e77 0x1e0600a80130d5d 0x10aa377c2ad0ddd 0x6fc39d479b8d3e) (w 0x1f26109866c8e77 0xbac02781a10bb9 0x1b5a2eec0c100d6 0x4c3d946d7802a)) (q (w 0xda445547cd802a 0x1f461c2839086d3 0x1f5612c80690459 0x6423ecc04b03dd) (w 0x7ca0c8c21108f2 0x109445547dd80ae 0x2c3c047e1883e 0x1f3600587cc8f03))) (q (q (w 0x16b23f2c4710945 0xd8c3f047e98a02 0x90c21f47e186de 0x16ac44783ac90b3) (w 0x24a62c987e89203 0x25e6008800901a1 0x14b24d3c59311a9 0x4c35548c99192)) (q (w 0x27763cf80150016 0x10fa4f6c0ad01ed 0x68c24049ef899a 0x1844430894a93e3) (w 0x27ce35e84829297 0x2222330c8c70cc1 0x252e05e83ff1296 0x27d62b085670f5d)))) (q (q (q (w 0x14b236bc00b0dad 0x106c1f749f7913a 0xad42d749f98246 0x27f628085aa93f7) (w 0x2c00a80130cad 0x14142d649ff8f0a 0xb6416d887e9403 0xd5c1aa85aa9407)) (q (w 0x5240a585ae940b 0x164c0a989fa8297 0xe1448c80e693f7 0x107c1f349198702) (w 0x4121f9c38307e6 0x281e2c9814b13f6 0xe4a504c69d0855 0x7c2505c391066a))) (q (q (w 0x282c32c4a0d84b6 0x284602b81f0941f 0x284e501826d0f31 0x114250ac05703dd) (w 0x6742404a1782ee 0xae415b85fa9433 0x286e0dc84a0856f 0x287602881730215)) (q (w 0x1b5a50fc25903e5 0x106c2d746d78fda 0x288e13a85d69443 0x281a512c2af050d) (w 0x1c042f886f50e2a 0x7cc0c681f0944f 0x66c0dd81ea9453 0x19c602586709457))))) (q (q (q (q (w 0x22aa511c2731445 0x28b63fb87d70e92 0xaa250cc4751431 0xe3a154c151029a) (w 0x1672517c2d905aa 0x1bdc4398a3189ca 0xa6c519c58d0b02 0x28de27f85ac946b)) (q (w 0x5c60b880d90211 0xa6c50e8a270bc1 0x22aa513c7010be2 0x22aa51cc7450fa6) (w 0xe3a51dc7590fce 0x21cc42b4a3d8706 0x16b251fc5810dee 0x8441534a418562))) (q (q (w 0x21cc4404a4384e6 0x16342c08a458dee 0x29261fe8998948f 0x218417981a5129d) (w 0x1634522494f918e 0x292e3b58a458af2 0x196415b8a011155 0x19bc23a85d69403)) (q (w 0x293e2ac84a2949b 0x289613680d91449 0x19b2528c47308fd 0x51c0834a538466) (w 0x22062c68880828f 0x295611c823303d5 0x291a52bc8731101 0xa6c51f4a478536)))) (q (q (q (w 0x142c33f869e94b3 0xfec455467f8856 0x28943f587cb0e7a 0x66c1144a5b8dde) (w 0x19c409381370bae 0x4de1078255054e 0x205c0a2866b13c9 0x1fb439e8a270bc2)) (q (w 0x17c450e87eb0e7e 0x288a114c29b0e02 0x8a412a81370ce2 0x296c33a866f0f42) (w 0xcec50e83fb09ba 0x1f2c39e858d0b3e 0x1bd4325886b0fd6 0x1c042f886350c72))) (q (q (w 0x204c2c086f710e6 0x142a09bca590536 0x290c2ef42298da2 0xfec09a84dd0cea) (w 0x167c19d80bb016a 0x1cf42c68a59026e 0x1bd432587eb0f96 0xa6c2c086f710e6)) (q (w 0x15e209bca47146a 0x4dc525473f9132 0x145628a854c826f 0x279a511c47313e1) (w 0x21cc43080bd0816 0xa6c3dc85810dee 0x28e209bc1370ec2 0x1a1c1c74a278fe6)))))))) (q (q (q (q (q (q (q (w 0x1a1c1cb4a358e1a 0x4a41f94a398e1a 0x290e439859e87e7 0x291e27884ef0f99) (w 0x292e15782ad0bd1 0x9b44d3889112d1 0x5b409e4a598562 0x19e43224a5b824a)) (q (w 0x139412d896c94bb 0x11fc2ac838e94bf 0x1a16342810694c3 0xf42531c4e913e1) (w 0x96449d4a658aca 0x1c1414481f10342 0x299e02b81c3125a 0x14aa534c29514b1))) (q (q (w 0x16aa535c59d113e 0x1c3c2ce4a6d8842 0x298c2748a6f90c6 0x29ce27d849e94e3) (w 0x1a9a53ac2e10921 0x227c29646138c26 0x227429546a7922a 0xa54533489d8b56)) (q (w 0x9bc13885d294cf 0x96c270892e84df 0x8441544a778346 0xe1c1c4885e8553) (w 0x288e26d8a2294f3 0x42a53dc5570b59 0xbf2025c04b0176 0x29f61cf83a10062)))) (q (q (q (w 0x12f253fc6730c85 0x149c1874a818932 0x1a2435f8665093e 0xc044bd88c50d06) (w 0x278a293c2e908e2 0x121a462c96914ba 0x182c07249e391a6 0xa2414285d902a2)) (q (w 0x2a16311870c9507 0x1132543c58d0f2d 0x12342c24a89936e 0x1ef41de8a889517) (w 0x34c20d86e49513 0x2a3e33c86c6951b 0x212a548c1750209 0x1f0a549c381071a))) (q (q (w 0x57421d4a958972 0x234e469838e952f 0x17b43224a9988fe 0x2a76430868e9537) (w 0x2a7e1c08391075a 0x29b2481c5c51205 0x19e438d83ad0aaa 0x2a8624f86c70d86)) (q (w 0x120c18881e70945 0x1a4c46386650ce6 0xc0424f41e78d1e 0x79e23881e69547) (w 0x2352552c03305f5 0x1482553c3af0aaa 0x90e2a885470486 0x2aa62598491067e))))) (q (q (q (q (w 0x1acc23886bf093d 0x2ab62ac84849557 0x2abe4b4855d075d 0xdcc1b44ab181ba) (w 0x2ace015811c86d3 0xee255ac559093d 0x11c1894ab781a6 0x2aee172847e9573)) (q (w 0xe7a55ec5911155 0x1afc32f4abf87e2 0x2b0e187849f1583 0x2af2562c3810759) (w 0x3341d04abd8b1e 0x48405680fa958f 0x2a942484ac9823e 0x19e438d8aa6954b))) (q (q (w 0x127a553c6450c82 0xeca565c7e90aa6 0xb8423f4a8f951e 0x2b3e0668278959b) (w 0x154c4e6c9cd0af1 0x2b4e26f87be95a3 0x25724afc50112bd 0x179c1d6495d8a02)) (q (w 0x1aa44e0838e95ab 0x1c34388868d0d0e 0x26dc2c3859f0e0e 0xe043de83fd0f8e) (w 0xc041894ad78f76 0x257c4c4891495b3 0x137c4b64adb89be 0x2b760dc84a492db)))) (q (q (q (w 0x1aa456fc17510f1 0x2b8e1b6890295c3 0x2b960158033040d 0x2b9e013802f040d) (w 0x167a574c8a10b3d 0x13fc45548a39146 0xb841d24aeb8a0a 0x1f0456d87be95db)) (q (w 0x245256dc4b1096e 0x13ec50d4aef8b7a 0x25ae4b585a29437 0xdb452f4af184b6) (w 0x2f4205897095e7 0x19cc3444af58702 0x11c454984a315ef 0x15844db4a9388fa))) (q (q (w 0x1a0c3468af9875a 0x2bee1c083010752 0x2bf6211841d1155 0x15457e8ad50895) (w 0x172c1b689370a06 0x21cc34749378602 0x13542df83ad0b36 0x158424887c7136e)) (q (w 0x11dc49b87c30966 0x19cc25184a50aa6 0x1cc43d887b50cca 0x159c3cb81c30752) (w 0x2be249bc7bd0602 0xea449bc9370d26 0x2bec1c782e305c2 0xc041fe8a930f7e)))))) (q (q (q (q (q (w 0xe042b387970386 0xf343de83cb0f72 0xb84171893695ab 0x2a4c3df8afb071e) (w 0x70c1d4844107fa 0xe0418085670f2e 0x2cc0238120926f 0x199c1b0839115b2)) (q (w 0x1b04363846d10c2 0x140448084a50836 0x15843e385870b7a 0x2a4c3df84b30f86) (w 0x102c2c283810602 0x70c49b87bd030e 0x24de56a85670f2e 0x1f404c843b08d9))) (q (q (w 0x4841d1802b00ca 0x1584563840f019a 0x2a4e1d481e3030e 0x34c18886910765) (w 0x1a46090811b008e 0xb84348816b1145 0x26dc2c385bf0746 0x1ef418083a90f8e)) (q (w 0x24dc3dc8a930ac2 0x24dc3dc80cd15aa 0x1ee454987bd080a 0x1612348cad5126e) (w 0xb8c28f49378966 0x128c1c780df05d6 0x1afc34383b11322 0xc04383870d0d1a)))) (q (q (q (w 0x12b42c24a938702 0x2be62b187c095ab 0x227c48146918d22 0x15943dd489f8b36) (w 0x1a463b086911207 0x1f0a57dc58b0b3d 0x12c425c87c10a02 0x161c2d6858515ff)) (q (w 0x25743e14b018f8e 0x161445984b90f7e 0x15943e087bb0602 0x16fc56b4b038ac6) (w 0xf341e587bd0f72 0x161256bc7c7078a 0x1f0a54ac5bd152a 0x2b4e25c84b715a6))) (q (q (w 0x1afc5814b058b0a 0x12e42c24b038e0e 0x2c1656b8b04960f 0x2a545828b031229) (w 0x2b5e2b087c715ae 0x198623f8661061d 0x1d843488ad70ef9 0x2b5e13782888d23)) (q (w 0x2c0e05b80bf0ba5 0x26724fbc9f70b59 0x217a582c0dd0602 0x11320cec4d9033a) (w 0xec2226c5af1162 0x19e455744d98aba 0x2354390871f0c8e 0x3741d487bd136e))))) (q (q (q (q (w 0x16942b387970d22 0x15741da48b18b0e 0x128a1dac0dd12d2 0x191c33982890ab6) (w 0x128a557c6970d26 0x15742ac828914fe 0x3741808aaf0762 0x1a4414a890314ff)) (q (w 0x2be42b387970386 0x2bb61f88aec955f 0x6fe0df81bb10c9 0xbd2432c2c510ed) (w 0xc041d94b098d3a 0x25a40aa85630f82 0x1a4406c886b0d1a 0x422585c5670f2e))) (q (q (w 0x364585860f02da 0x2c2e2b387970d22 0x1f1a586c16d0d21 0xebc2148b0f8ac2) (w 0x2c34084860f0d1a 0x2c2c2ae869101b2 0x2c2e48185670f2e 0x22aa586c5bf161d)) (q (w 0x5e41fa84010a0e 0x1c6c084859f14da 0x1a3c44685f110e6 0x161c18083b30d2e) (w 0x26dc458823115f2 0x1cc43d887b50f8e 0x159c3cb80dd1616 0x158422086910f76)))) (q (q (q (w 0x1f1a57ccb0d0aca 0x2abc3be8561152a 0x12e456d87c29617 0x161456dcaaf0efa) (w 0x15943dd83c71616 0x15843e387b90f7a 0x2f43484af995f2 0x2c4620588ea9617)) (q (w 0x2c2c3428b139616 0x159c3cb868581ba 0x2be64818af90d22 0x18a58ac4e90f7d) (w 0x2bac2974b178052 0x422224c1790892 0x1004224856513c2 0x1cc43d887b507ea))) (q (q (w 0x2be434885670f2e 0x1c3c33b87130be2 0x17921fac5870b3a 0x167434883f502ea) (w 0x5ac16843f58b0e 0x22c408484018556 0x99c2b287bb01ba 0x11040b883f50f86)) (q (w 0x1df434885670f2e 0x167438985f1155e 0x2c4c3dc41718b0e 0x1ee21fac3c70f76) (w 0x16141e381071616 0x159c3cb80dd15b6 0x167438985f10d22 0x240c0b887bd0b0e))))))) (q (q (q (q (q (q (w 0x1eec34287b882e3 0x1e5c2c283c1078e 0x1f02224c6910ace 0xa240dc849d094e) (w 0x29b42ae82ff09f6 0x1a3438a83af0766 0x1a8c56f449d90d6 0x1eec4db80dd093a)) (q (w 0x169434885670f2e 0x2b4c22487bd0b0e 0x1594557877d02e2 0x16f45874171961e) (w 0x1df422484b90f86 0x1ef2224c171155e 0x5c60b88449161a 0x1672186c30d08fd))) (q (q (w 0x1a9a224c58909ba 0x12762de84e50a02 0x1f0412982670f86 0x14be557877d0ac6) (w 0xa242ae83010761 0x15940dc87bb01ba 0x5c402386910412 0x158c3e085670f2e)) (q (w 0x2c3c2978aaf0efa 0x29aa2f2c68d10d6 0x1efc2de895d0616 0x12dc5698aff0f86) (w 0x5c435f85e50972 0x158c3e08b0f0b0e 0x16722f2caaf0efa 0x12e456987c30b7a)))) (q (q (q (w 0x1a162c38aaf0efa 0x1ee42df83c70f79 0x1eec3df8b1311ce 0x161410585650362) (w 0x179434187070d0a 0x11c557877d0a5e 0x2aa20b8cb0f02e2 0x2c522f2c2fb0646)) (q (w 0x1ed6557877d0362 0x13943da89050f85 0xfd2458caaf0efa 0x16fc1fac7bd0aca) (w 0x1a14458859d152a 0x2abc3be886110e6 0x15944db49038b0e 0x2c041fa85a50882))) (q (q (w 0x1c3438a8687136a 0x1694557877d0e0e 0x9e4013806287eb 0x1ed43e185510132) (w 0xfd448a84d509ca 0x16b24dbc69101fa 0x1a1657f868511f2 0x1ee45898a9d1609)) (q (w 0x1f042b283c70f76 0x2a542df85630f7a 0x1e5c3488aaf0efa 0x22c448a46918ace) (w 0x1a1434883f5136e 0x161c557877d0a5e 0x44c13c43f58d22 0x24543da868585a2))))) (q (q (q (q (w 0xaac34888731206 0x1a14458490387ea 0x10143de47b58f6a 0x2c4c3dc83c71512) (w 0xb442b2816b0f76 0x167438686870b0a 0x240c35285870f6a 0x169434883f50556)) (q (w 0x1f044f487be8d23 0x1a4425884b715fe 0x2abc3be89030d82 0x1e5c0b883f504fa) (w 0x5c6587852f0ace 0xa641fac56d0f2d 0x231c37b857f0a5f 0x12bc3df87c112ae))) (q (q (w 0x1a460b887c5096a 0x1a9616888ef0b71 0x155c43883f10b41 0xb1447b893510ee) (w 0x10d412986a50556 0x2c140e187bb03e2 0x18d4439856d0f2e 0x1c0437b886b0d1a)) (q (w 0x1ccc3e0857f0dea 0x1df414d80570f6e 0x1f0c2dd87c70d22 0x1f142e487bd0b8e) (w 0x16ec3e3856902e2 0x1682348c1710f8a 0x21841c787b58aaa 0xa5c49a48b190e6)))) (q (q (q (w 0x12a425a87c10efa 0x168417485570f7e 0x5c43e288731162 0x1c343da884a9163) (w 0x255c35d86b70bda 0x12d425787bf0f82 0x21ac45847b5871a 0xa5c2bf86f50dee)) (q (w 0x1e5c20587b50efa 0x1f1c16889e50556 0x1a443b081870b76 0x17243de85c70f86) (w 0x2692348c1710f8a 0x1ed6135866b0a76 0x1ef43db87330d22 0x1f1c2e387c30b92))) (q (q (w 0x1a460b887c50b76 0x212e43d856b07a5 0x15fc43dc8950949 0x16cc42548b18602) (w 0x153c28d887708da 0x17243de87b70e66 0x16ec3e385c70f86 0x212e1c681710f8a)) (q (w 0x212c1bd88f70d49 0x17243de87b70e66 0x16ec3e385c70f86 0x212e34881710f8a) (w 0xba423883010cc1 0x13bc2b487bf0f82 0x21c3e6851b0a92 0x1ccc1b0837b06ee)))))) (q (q (q (q (q (w 0x1bd42bf48ef8f6e 0x16dc43b82d09207 0x1ccc477854f0a36 0x1eec21884390f6e) (w 0x17243de884b086a 0x16ec3e385c70f86 0x1a4634881710f8a 0x21cc24f85530b41)) (q (w 0x212e37a86f70d7e 0x15fc477c29707e9 0xfc427d83011096 0x99c3be85170f82) (w 0x23dc2dc853d08d6 0x19ac0c0843904d6 0x1f1c34887b70e66 0x1ef42e387c30b76))) (q (q (w 0x1a460b887c50b92 0x1f1c348856b0f75 0x1a460b887c50b76 0x246c4d2c6b50afd) (w 0x29b62388a62936f 0x2a5637b8a89918e 0x103c2dc886508d5 0x1edc52348658862)) (q (w 0x151c3da854c948f 0x1edc3998865148e 0x115422c839e90cb 0xc3c47b82e10b72) (w 0x1efc432836106f6 0x15ac3dd8301152a 0x171c3e185bb0f8e 0x5c43e285c90f7a)))) (q (q (q (w 0x1bfc33387330f6e 0x12940e183f488ab 0x1eec180845509f6 0x1f142dd87c70ad6) (w 0xfd637a86bf02e2 0xd8429b8a75061d 0x1efc20d84b508d6 0x156423883f1075a)) (q (w 0x146c24f884b10ee 0x15ac3dd830109f6 0x171c3e185bb0f8e 0x5c43e285c90f7a) (w 0x1afc34687330f6e 0x1df437f86670dea 0x115634887b907ea 0x16843b0855712d1))) (q (q (w 0x21c423683f10792 0x23dc3cb887706f6 0x16e415582c3058a 0x17243de87b70e66) (w 0x16ec3e385c70f86 0x1a443dc81710f8a 0xed406687609097 0x18940e483a50506)) (q (w 0xb84176818d0ba6 0x21943df847f1236 0x231c43587310f62 0x8e41c483b30dee) (w 0xeb42ac849f0946 0x1bd435f83010d1a 0x1eec0b887c50afe 0xb841cf418d8ad6))))) (q (q (q (q (w 0x6341b08459061e 0xeb42aa85a107e2 0xfd422a884b0836 0x21ac34688730cce) (w 0x15fc37a86f70dfe 0x1ee42b587bb0602 0x1f0c2dd87c70d22 0x1f142e487bd0b8e)) (q (w 0x334090418d82e2 0x1df43b083c900c2 0x1e5c43b82970532 0x1ccc16182c511ee) (w 0xed60b887c50f6e 0xb440c3852f0ec1 0x1edc39984390cd6 0x16e41da81710f8a))) (q (q (w 0xf243b043f5876a 0x1df421c846d0536 0xb44133866b0a7a 0xed41fa851b10ee) (w 0x1ef43db8733031a 0x1f1c2e387c30b92 0x1ee40b887c50b76 0x15a43e0418d8d22)) (q (w 0x1f142dd87c7031a 0x156c250418d82e2 0x2c521dac9350386 0xa5c1fac77d096a) (w 0xfd222ac1710f8a 0x1bd443586bf076a 0x145c3e084550afe 0xdec375854d09f6)))) (q (q (q (w 0xb1c47b87970cd6 0x1edc39982ab0586 0xfd626a81710f8a 0x1a9443b845d13a1) (w 0x99c297c2d108ab 0x1ef40c684d507ea 0x1f0c39987b70b92 0x1f142dd87c70b8e)) (q (w 0x70c43d469182e2 0xc043cb86a58afe 0x13ec2b587bb0ada 0x1f142dc85170f82) (w 0x1edc297484b82e2 0x293c1d648658e66 0xfd426a886493a3 0x2cc02389ac90cb))) (q (q (w 0x19ac21c884a935b 0x1ccc348877d10ca 0x1f1c0c683f50f6e 0x1ef42e387c30b76) (w 0x1a460b887c50b92 0x14bc13388ef0ef9 0x63426a83f50d22 0x16ec3de87c30f8e)) (q (w 0x1edc39985c90b8e 0x1620c6c1710f8a 0x23c29943f5803a 0x3a408c408d811a) (w 0x1a461338204811f 0x472399c6270bd1 0x47a425c12102b2 0x1ad4240486581de))))))))) (q (q (q (q (q (q (q (q (w 0x18c6318857e91df 0xfec57d4a4783d6 0x2a564be88e694eb 0x80a526c4731499) (w 0x156423f4aaf8372 0x25a43b94ad38726 0xd3c1a44adb926a 0x91c12581968693)) (q (w 0x76c2b881dc95f3 0x154c2ac890095f7 0x240618084211542 0x228a550c5871305) (w 0x25c10348a3880a 0x9c08f4aff840a 0x19408f4b018236 0x2c3626f89149617))) (q (q (w 0x2c3e13682b10519 0x1482589c87311cd 0x15442a7824d099a 0x26264c4859a9633) (w 0xac4587889111a9 0x23cc0f0489181ba 0x137c48d4b1b8412 0x2c7e0ba88a2963b)) (q (w 0x102c590c4e912e1 0x239a591c381017a 0x2c9658e86b70e1a 0xe841cf80c705b9) (w 0x2ca61588928964f 0x2cae05e840b12dd 0x2f4205868b0721 0x2cb626f86a68d17)))) (q (q (q (w 0x15424d3c2b1134d 0x6cc1054b2f868e 0x2cce2c689709663 0x2c72527ca4f0761) (w 0x168a537c4df14de 0x5d420284511142 0xe841a282fc9143 0x23742d14b1d8746)) (q (w 0xb841f8847f166b 0x255a59bc3a30742 0x5c259ac3fd166a 0x1adc5304b398b1a) (w 0x29862d0870d0d0e 0x22861b685cb1141 0xc0406e8a8f093d 0x2cee05e8526951f))) (q (q (w 0xeca59ec6790d75 0x137c45040ff81fe 0x13f410984ca967f 0x157e33c855e8997) (w 0x17e43604b418762 0x714108819f0946 0x2a622fcc26d08e2 0x167254cc5530aaa)) (q (w 0x1c341d985a1088a 0x111635986b70d1a 0xb42530c2e914c1 0x18c4794b438b6e) (w 0xb4412581e10012 0x99c58c846506f6 0x14842668550968b 0x18c03f885506f6))))) (q (q (q (q (w 0x2d1410282090052 0x2741be485584ce 0x2d162a4854f0686 0x243458bcb170409) (w 0x148458c807f168f 0x2c6a58cc4cd0a6e 0xc8c1be8b1b8132 0x9345a34b498a42)) (q (w 0x2c642a88b4900fe 0xdf403f8b1a9633 0x2c642a4854f0686 0x16142b1856710aa) (w 0x2c6625c856104ce 0xba45828b3d0905 0xbb442f4b1b88e2 0x9fc2514b3d85ca))) (q (q (w 0x2d260138278968f 0x113a5a5c47112c9 0x84c30e444f86de 0x2c4e58987188c3b) (w 0x2542494c8f91251 0xc424a4b4d817a 0x124c1cd86f2969f 0x6c447f8b4f092a)) (q (w 0x2402379c4b71166 0x82a5a8c5010b8a 0x81a02ec26500ba 0x21325a9caff00c6) (w 0xb7a5aac07f00c6 0xa410242df808a 0x21340e9825f16aa 0x2d5626a852a909b)))) (q (q (q (w 0x1a3435f8ab50761 0x1a025abc301156b 0x2d6640480150026 0x2d6e25b83c70b09) (w 0x46c08e809500c9 0x2296452827896bb 0x1a041e38585018e 0x31c58e4b5f8ac2)) (q (w 0x2d7c2b08681078e 0x103c208801496bf 0x18407d811e96c3 0x14942cf4b6380fa) (w 0x2d960e187948a4b 0xa545b3c1c314fd 0x159441189f516d3 0x2dae2b085631076))) (q (q (w 0x2dac3bc80cd1639 0x16725b5c561078e 0x1c341d885290aaa 0x1acc35b868d156a) (w 0xc04238847f0cc2 0x2ce42d0452989be 0xec4347887316db 0xfc45b084c314f2)) (q (w 0xb8417282ed073e 0x62c1e384df0a52 0x201c3ac87e70602 0x3742b1883b1012) (w 0x6a413c80cd0ef2 0x20fc4fa85651046 0x1e542b083c7160e 0x14a62b0883516d6)))))) (q (q (q (q (q (w 0x1de45ad8b690f29 0x14a40d68279019a 0x208c2b1883b13ea 0x14a65af85610aca) (w 0x9b443382ad050d 0x18640a180690f8e 0x414307861110d6 0x101440387590fce)) (q (w 0x1394450460f82ea 0x1e5458c883f16b7 0x62c06e860f052a 0x31c06686810ef2) (w 0x228441f460f8166 0x1e540d88b191336 0x1682450c0fd052a 0x11c42428b5f91ba))) (q (q (w 0x2a2e5458834890b 0x20ec3e3858d090a 0xb840cc84050ac6 0x22843bc83cb0746) (w 0x14a4416860f04f2 0x15844fa85651046 0x2dac2748a8a96d7 0x22843bc83cb0746)) (q (w 0x14a4416860f04f2 0x15844fa85651046 0x121659c84849143 0x11143468555108d) (w 0xc0448d80dd0d66 0xb841d183cb0ef2 0x158c41d89f5090a 0x11162b085651046)))) (q (q (q (w 0x12161e58b670ef1 0x20d40d88795114e 0x10142b1883b088a 0x20b430782790332) (w 0x27d42b288230a52 0x1612222c8a10ac2 0x6c42598795090a 0x13a42728835107e)) (q (w 0x183c13c88a1088a 0x208c2b1883b13ea 0x1584294882d0aca 0x14a61b6830e888b) (w 0x3e2307c0dd1521 0xa54242484782c6 0xf2c3bc81af0f2a 0x27d4019802f0746))) (q (q (w 0x159441185631076 0x9e2242c4450ac2 0x121422288a1819e 0x121635f87e4888b) (w 0x29e2425c84b01f5 0xec427e830f06ca 0x1aec3468b570cce 0x9e2453c3010d66)) (q (w 0x2a460648a8b835e 0x1f5407085030bf5 0x18e41d884a50ba6 0x1c4c34686bf0322) (w 0x25c42d080c10e0e 0x102c0e1838109ca 0x20fa59cc58d04da 0x28c3e38b39126e))))) (q (q (q (q (w 0x27d40d681b50d02 0x20ec40387590fce 0x205c2b288230ac6 0x2ce60cc8561088a) (w 0x2dae105823f03c1 0x139424885e5107d 0xff45498b6d09aa 0x208c4038759036a)) (q (w 0x160c22288170aca 0x27d40e183cd105a 0x17962b085631076 0x11c417488df0fc9) (w 0x27d40e185e5106a 0x208c1808445102e 0x15842b1883b0aca 0x17b44aa45e58332))) (q (q (w 0x1acc35d868d0cce 0x20d423882e90906 0x6642f287950362 0x20b422288170702) (w 0x208c3bc8301079a 0x15842b1883b0aca 0x20d40dc87e48bcb 0x1f9246fc6f3040e)) (q (w 0x1a0c35f88df16ca 0x45437d883512a2 0x179413c80b30192 0x160c1e6882d0602) (w 0x208c2b1883b13ea 0x1de422288170aca 0x81c3ca45838ac2 0xc440dc81c3008e)))) (q (q (q (w 0x1a2435f86650fca 0x20d417483930d06 0x9e405980c90df6 0x20ec180838113ea) (w 0x208c22288170ac6 0x472103c5610aca 0xe4c06980470166 0x199c2f683b10622)) (q (w 0x120c35986bb0d1a 0xc041c0847105d2 0x6c459c87948bcb 0x81c0cc85e5106a) (w 0x205c2b1883b0602 0x160c2b28823088a 0x20fa103c5610ef2 0x22cc25c88350a4e))) (q (q (w 0xe4e57b83928a4f 0xe0418082e90946 0x1e540e185ed88e2 0x81c13c80b30a4e) (w 0x208c22288170b06 0x158c41d89f50aca 0x14944b848df8ac2 0x1c3425184a50aa6)) (q (w 0xe4434186870d7e 0x12cc41f83010816 0x1e540e188df106a 0x27d413c80b30a4e) (w 0x205c1c085631076 0x15842b28823088a 0x20d2103c2070b06 0x208c18085e51672))))))) (q (q (q (q (q (q (w 0x1de422288170aca 0x20ec10381990b06 0x20d2292c5610ac6 0x14943ca88b30bca) (w 0x20ec2c182070332 0x205c2b288230ac6 0x81e2b08779088a 0x205a292c0ad023d)) (q (w 0x15841038445017a 0x25a4323863a8a4f 0x158c5b3883a8b07 0x81c2b28823052a) (w 0x2cca31dc56113ea 0x20fc3e384e50816 0x81c07e83811632 0x111440b85651046))) (q (q (w 0x149c2b0863b0f2a 0x20240058b58840f 0x149e0b887c4888b 0x1e02182c0450609) (w 0x1edc3e6463b900a 0x64613981908f03 0xaa21f9c59707e5 0x16f459242a984e6)) (q (w 0x24e0bb80928f8b 0x24623e6c8071475 0xb6453c48df8072 0x22462c988909233) (w 0x1a9a4a8c5bd1659 0xd544e246a78b7a 0x6fe01d81be92ab 0xda24e2c35515f9)))) (q (q (q (w 0xd5c575436986a2 0x1f861aa87e093eb 0x280251dc2d51679 0xc8c27c4a01940a) (w 0x1aa44e044f389e6 0x1c34343838f0e22 0x1c1c34683810842 0xff42df85870b3e)) (q (w 0xb6616c88de89f3 0x46246fc4f11551 0xf345834a7980c2 0x2aa648789349527) (w 0x269623889a513e1 0x2bae205838112dd 0x2bde2ff860b01cd 0xbea57ec4ef0925))) (q (q (w 0x2cb624b8b25868a 0x1612599c4e914c1 0x1e436c4b39879a 0x2cf602881088db3) (w 0x8ec2d5417982f2 0x144c2dc4b598b5e 0x2d9e37b857c96cb 0x18de27481a30c6d)) (q (w 0x1532569c2e915a5 0x27325b6c4ef0a26 0x213c4734b6f87fa 0x153c1a1854896e3) (w 0x232628088c896e7 0x253a3e8c0b70fa1 0xac4142494f817e 0x2dde26f848696eb))))) (q (q (q (q (w 0x20f25bcc58711a9 0xa125bdc83309be 0x1c642d64b7d8ab6 0x8e411981ec96ff) (w 0x2326464891a9703 0x15ea5c1c64d0c7d 0x16ec5ba8b8590de 0x3541444b8784da)) (q (w 0x1c2448a4b8984e2 0x12d413388ce9717 0x12d40d88690919f 0xc7c46784f6971b) (w 0x233e3c28801064e 0x16e25c7c0a50511 0x16ec4048b918586 0x1e025c9c35d06be))) (q (q (w 0xc94193831f0b1a 0x2e5e427857e972b 0x25861fe896112ad 0x11c418088e312ad) (w 0xc7c23e84f691c7 0x2da43b44b99864e 0x2e6a5cec3cb1737 0x1fb427c87f51672)) (q (w 0x16142b287f1173a 0x202425985630ffa 0x1fe42b3879f0ac2 0x2e6646788011732) (w 0x2e2a4dec1871379 0x256c4d44b9b8b76 0xb0c3cf829704da 0x20242b485b90f6e)))) (q (q (q (w 0x78c1ae835f1736 0x2e6440288cf09aa 0xd741af8b90919f 0x26a413687b69723) (w 0x277c2bf49a98f3e 0xfc452149df85d2 0x61c2bc846b0dee 0x2a82521c35906ba)) (q (w 0x1fd42bc86f710e6 0x2e445c988091486 0x1e7c14d8769172a 0x21cc4dc4a43852e) (w 0x26625c9c5790dee 0x20243fa8b99880a 0x20225ceca431722 0x26625cfc5c31722))) (q (q (w 0x2e44235880907e2 0xd641ae8b9d030e 0xb3c2354b9d9486 0xd641ae899907e2) (w 0x15345218b911012 0x20041ac88cf06be 0x15fc57086fe9743 0x2e444048421173e)) (q (w 0x2e843fa85730fe2 0x2b865218b9d0ed2 0x1e025bac26d16e9 0xc94193831f170e) (w 0x20244ad89a8973b 0x12a43fe81c3173a 0x24524d4c79f03c6 0x2024428c5bb10a2)))))) (q (q (q (q (q (w 0x68c49787fd0ad2 0x1e7c4d487f909d2 0x290c570854d04a6 0x233c400835906be) (w 0x2dc42bc492f900a 0x1e14133854c9353 0x20041ac835f125e 0x70c145492f919e)) (q (w 0x2b860cc8a469487 0xe94246803305f9 0x20044978546973b 0x24be1af8359119e) (w 0xd641af84b30a8d 0x2e7e49788cf1002 0x20225d0c0d30765 0x2e445ca8a710b7e))) (q (q (w 0x1ff423884b90f0a 0xd644678547095a 0x1fe4497880106be 0x15943f84b95973e) (w 0x1e7c0e184a30602 0x298c35986bf172a 0x1fe425687fd08e2 0x151c25c8785173e)) (q (w 0x24bc1af8359119e 0x159c3cf4b959002 0x12e43c28b69173f 0x12b43fe85650fe2) (w 0xd7c1ac88cf0a8e 0x26f21acc801125e 0xd643b48801879a 0xd664978b950fea)))) (q (q (q (w 0x1ff20cac19503b5 0x81c1ac8b510ac6 0x1fd2467c5650fe2 0x149a400c8cf1002) (w 0x2da43fe48cf94d2 0x1da42b3879f0ac6 0x20062b287f11002 0xc9c192831f0f01)) (q (w 0x16342728926864b 0xd642e387b70f03 0x168a400c801100a 0x2612271c4e3081a) (w 0x24be2bf86f710e6 0xee25cac58d1461 0xc041d64ba3878a 0x2e9e0318202974b))) (q (q (w 0x2e7a3c2c8010f09 0x1c543db87e90562 0x161c26f89150e0e 0x158c3fe82070b7a) (w 0x13d4249480186b2 0x20043fc84b70362 0xd642918327063e 0x172c44f431f8f0a)) (q (w 0xc9e1b683fd0b0e 0xa0c15582930f3d 0x12943f480d30372 0x1bd435f871516ae) (w 0x161c2e383010af2 0xd64280831f100a 0x227e2e385789003 0x2e7e1ac831f100a))))) (q (q (q (q (w 0x124a5d4c1b10f09 0x1e142558ba9110e 0x20142c383590b8e 0x239c3fc4887863e) (w 0x2e7c37b8873110e 0xd642e388010ffa 0x26a2400c31f100a 0xc7c40283590b8e)) (q (w 0x1fa444387fc9753 0x1bd437b871510e6 0x171c15882990afa 0xc7c402858706b2) (w 0x6c456787690f6e 0x15cc3cf47858f0a 0x1fc45d487f90f0a 0x2e4a3c2c7ed1002))) (q (q (w 0xd642e387f98816 0x1e1618f88050f0a 0x22023fec5c71489 0xd6418f88050b8e) (w 0x20142e383250e12 0x1fc2192c359063e 0x1bd443589690ad6 0xd642e382990afa)) (q (w 0x16e4155831f100a 0x1e7c136835d06be 0x1e1440487b71722 0x1da41e489bc86bb) (w 0xc9619287ed06ba 0x20142e389850f6d 0xc943fa8359063e 0xc7e5cf86f710e6)))) (q (q (q (w 0x25a2192c0d30525 0xdcc50b43598532 0xd7e180852886bb 0x8221b9c421154d) (w 0xe8204fc099013e 0x21a294c39f0062 0xc7c36a4087863e 0x1da618f88768dab)) (q (w 0x26ca335c31f0cd5 0xc7c47b4785863e 0x1ede18f89aa8f3f 0x4a00ac31f0029) (w 0xc7c0054013863e 0x1ed618f87b48017 0x14ba22ac31f08a9 0xc7c5b0452f863e))) (q (q (w 0xc7e18f88ca8fdb 0x1fc612983610aa1 0xa4a3fac19303b5 0x20160dc88018556) (w 0x544084480981a6 0x20944ab882690ef 0x1040218292910f 0x5400586989197)) (q (w 0x5416e48f78026 0xbe417b832f0026 0x4c00a869a85ef 0xbdc24a49ab8016) (w 0x26f60e980869367 0x285e2578517094d 0x16e2553ca351371 0x2d8615584fb0836)))))))) (q (q (q (q (q (q (q (w 0x4840788061010d 0x4c3624b918236 0x13c4277863a973f 0xe8c0158b1c9753) (w 0x2eb61b083149757 0x2ebe0c1817d010d 0x2e7a48ec2f91239 0xda5cfc00b002a)) (q (w 0x2c725d8c3111226 0x1aba5d9c279035e 0x16aa5dac1a9035e 0x1aba5accb590cda) (w 0x1925dbc0c30192 0x26743a040298052 0x2b125dcc039007a 0x5dc2274bbb8842))) (q (q (w 0x2ef62c385ac889f 0x2efe41083cb1015 0x2dfa0f3c2e903cd 0x2dfe23b85070c42) (w 0x11c417488d30905 0x6d40d686ca91a7 0x232c4de82929783 0x26f639f871a9197)) (q (w 0x128a5e1c1b90525 0x15542ac85af100a 0x201634686bf075a 0x1a6a5e2c0c904f1) (w 0x1a825e3c1a9035e 0x20125e4c1a9035e 0x6bc36548058e2a 0xe4c4af4bcb8352)))) (q (q (q (w 0xec21c9c38105d2 0x14325e6c389014a 0x1c242cf4bcf8da2 0x2f4e106819697a3) (w 0x1bd43468ba11009 0x32c35748058af2 0x2f5601f811c9743 0x472402c3011009)) (q (w 0x27f25ebc0c301d6 0x1afc38a84a10aa6 0x6a416e83a297b3 0x47413c8a910082) (w 0x199437e4bdb819a 0x2c725efc31117bb 0x17c06682790362 0x2f845eb8bda97c3))) (q (q (w 0x2c7401983a297af 0x236617488d897b7 0x195a5f0c1b50d55 0x2aa25f1c1b5035a) (w 0x120a554c86b0e2a 0x6e425342f385e6 0x37c0df4be589f6 0xeaa5f3c285050e)) (q (w 0x70c5548a4316fa 0x2f821d5c6bf10d6 0x70c5a54b7d835a 0x6b40da869897c3) (w 0x6b40da86ae97d3 0xbce0d282f297d7 0x27a25f6c1c316e9 0xbfc55b49e98386))))) (q (q (q (q (w 0xbfe0e184a50c06 0x39255bc0c9002d 0x244a5f7c381070a 0x2af42d64bf18cc6) (w 0x14045ec4abd93ea 0x1b6c1b585e097b3 0xda61b4850b0cda 0x27421b5ca8d0b5d)) (q (w 0x2f6c13c49d18602 0x19e433989d0951b 0x16c238fc71f0e3a 0x1f822d8c35706aa) (w 0x2ab41c74bf38426 0x1c34556c6b70d0e 0x9e40d88bb297eb 0xe2a5fbc0cd1767))) (q (q (w 0x30c13c438b8bbe 0x2d043608b4697f3 0x2d0618084710c42 0x140435f87151595) (w 0x2d1e02a81be9597 0x1a025fdc6670625 0x16ba5fec0c30192 0x12822c8c591083e)) (q (w 0x6a400b4bff846e 0x2fd42cd4c01835e 0x223c4874bf585d2 0xe601c8af6911f) (w 0x124a57bc26d0a4d 0x255440c4c03835a 0x301e23889f0980b 0x1e4a5f1c1b117c5)))) (q (q (q (w 0x13844644c09976a 0x14044a848c98346 0x16a443d857892a3 0x2e9243dc8050602) (w 0xb6c24f4c0b8702 0x6d400b4c0d85ae 0x26f43f44c0f835a 0x304e03081209823)) (q (w 0x2d4a572cb6b15c9 0x944f94ae795ce 0x9603581a7009a 0x1e9a026c3cd126d) (w 0x25541d749f396d2 0x237e19188de96d7 0x2d4a60ac2530a91 0x305e25b81b11212))) (q (q (w 0x80a60cc5711071 0x9140ca4c1b80c2 0x9160c18a78832b 0x2a8253cc5bf16f1) (w 0x6cc5a74aa18b7e 0x132e2ca84ca96f3 0x3042526c2db1499 0x17245b74c118b82)) (q (w 0xda61ab836896df 0xbfa012c2ed0049 0x16c455e42ff852e 0x132e26b84ca8b63) (w 0x232226bc58f16fd 0xa5c1d548c984b6 0x9605d80248757 0x53c0a6890f050d)))))) (q (q (q (q (q (w 0x25a20a6c71510d6 0x29ee435871514f6 0x2af63d885931425 0x128a5bfc4e708fd) (w 0x9e201ec03d0076 0x306260ec0c9036a 0x31c3624c198ace 0x17c58e4c1f819e)) (q (w 0x2d1e0278b469843 0xb72071c12701c5 0x7641494c238066 0x2e860628ba0984b) (w 0x21ac53d8be50515 0x13a454a4a7b81ba 0xf6c1c383ac952b 0x33c063801697cb))) (q (q (w 0x30a62948b26984f 0x143a26cc4d912d1 0x1c54435859306d6 0x21ac34684d886d7) (w 0x11dc24f44d981ba 0x1e945b488269857 0x31c3654c2d9032 0x13c42484c2f819e)) (q (w 0x17bc33d83749863 0x13b426e86749867 0x33c06386ae986b 0x30e62ef8c34986f) (w 0xdcc4b4888f1561 0x109448782a286e7 0xdca212c593024a 0x24ea1b9c0dd0842)))) (q (q (q (w 0xa1414381c7038a 0x19645048b58911f 0x14362490f940a 0xfdc51e4a09801a) (w 0x2a965528492947b 0x2934241819d08fd 0x844488419d947a 0x161c502448384e6)) (q (w 0x2ac62f08c34940b 0x30ee3e787411155 0x30f61a98ac50fdd 0x302a61dc7ef1875) (w 0x30f24a6c94d153a 0xfb41814a9d86aa 0x6f40c8416182c2 0xe0c1c84c3d8336))) (q (q (w 0x1344124843e987f 0x1a745818a0e8493 0x53c264818f05ea 0x2642a7418f87c6) (w 0x9a40d884b50416 0xa8c5dc818e84d3 0x193443086790542 0x18fc322835505b6)) (q (w 0x9b414388c50b06 0x16341c083a901ba 0x10fe1a1837e831f 0x2184264c0bd1621) (w 0x1a7644a857e8b07 0x22562bf886f06b1 0x231610982111475 0x21c2507c20f0541))))) (q (q (q (q (w 0x2ec2ea4b038b6e 0x6ae0d582049773 0x30c250bc1d7142d 0x106c1d94c3185ee) (w 0x121432f4c4181a6 0x310e2788550890b 0x15542c582f5075d 0xe1c1ed83ae988b)) (q (w 0x31142cf859d186a 0x31162ff85e10d3e 0x31141a983550765 0x311e053887e988b) (w 0x1b661ab86d90a19 0x16c2624c69d1695 0x21da2d8c36506e2 0x12d410541498292))) (q (q (w 0xf2409048778362 0x23742434c4b819a 0x5660ac80f6989b 0x2c52627c0eb0235) (w 0x2c562cf85a30b1a 0x2f52628c579109e 0x212c08e4bd58082 0x24c627489309097)) (q (w 0x2c72572c02b15c9 0x3ec1224c538796 0x2f4262ac007005a 0x13da62bc4050b92) (w 0x8aa62cc321065a 0x219c62dc20f04aa 0x1c4c30d86390faa 0x1014274858d0b42)))) (q (q (q (w 0xef41cf4c5d82ea 0x318644c857a98bf 0xacc15082350b59 0x318e2dd8914846b) (w 0x30aa123c247042d 0x13a45fa4c2b89fa 0x1b86370857897eb 0xad4151814f0b5d)) (q (w 0xa840dc8bd298cb 0x9b43288647050a 0x2f4e21083b28c8f 0x279e430887313cd) (w 0x212a633c4e50b45 0x2a142d04c698056 0x237646e8a6c950b 0x136455a8b610765))) (q (q (w 0x161226cc0dd0d1a 0x147a532c4b314ca 0x21cc2d0862109da 0x2fe05f87368c43) (w 0x1cde49c85c91375 0x55a1dbc3b705bd 0x108c09283b3111a 0x108e2c6887e82af)) (q (w 0xdaa4ddc5931481 0xce4243436b8562 0xe7a19cc4eb045a 0x54005801305ba) (w 0x31c5d9432f865e 0x1e7c58189c89483 0xa140a880e49393 0x26fc1be4b038512))))))) (q (q (q (q (q (q (w 0x2dcc5a2854f05a2 0x2a864398aa0968b 0x205c2df8bbd0e32 0x2a4c40684fb0ac2) (w 0x158c2b381e0977b 0x2d2c436891a98d7 0x1844798c6a90db 0x153c1be807f013e)) (q (w 0x12e45498bbd16e6 0x2dfa549c81304ce 0xe241c389191476 0x2a4c1e58bf6977b) (w 0x2fde24682789527 0x158c25e80cd1149 0x12f640983cb0b0a 0x2c741d1800718d1))) (q (q (w 0x2d7e2748b5e914b 0x3344524c6994c6 0x159c2c284b318d7 0x29e2636c3cb0aca) (w 0xb42637c5bf1626 0x2a243604c718cd6 0x2c2a639cbe11513 0x31cc4054b0b9602)) (q (w 0x20442b285670f42 0x29e2639c7870ac6 0x202c0e184210e3e 0x81c2b287a1101a) (w 0x12cc2b388111672 0x1e1c639880f0ac6 0x12f654984bd18da 0x244409281270ec9)))) (q (q (q (w 0x29b23b2c5930546 0x6d424b4a9396be 0x172c63342f985f2 0x6cc02e4b5f880a) (w 0x66c0d0885e80bb 0x6ce56884808337 0x24f2568caed090d 0x136249ec8c710e6)) (q (w 0x11fa26cc2990602 0x2ce442a4aed89be 0xf2c27c881090ab 0x1c0c42a88271632) (w 0x215610385610ace 0x21cc46381a31261 0x1c2e382870a9263 0x221615188850b39))) (q (q (w 0x2bca639cb33105d 0xad42124af38b96 0x2d9e4988b66884b 0xe841d1840f05ed) (w 0x26be06189ae98eb 0x317263bc5bb10a5 0x163462b4c5d8346 0x31de2748c7698f3)) (q (w 0xdd263dc58d17a1 0x15c3ee831504b2 0xe941e482e10ee6 0x6c40d6878f1852) (w 0x209c2e8882f0cf6 0x103427484e51022 0x261453a844907e2 0x199c2cf859d1102))))) (q (q (q (q (w 0x1bdc37f863510e6 0x1f6c3a7857d0e02 0x16342b388390ff6 0x20ea63ec2770332) (w 0x31f463fc5bb0ada 0x20e263ec5671072 0x2eb263fc56718fe 0x106c233877300ae)) (q (w 0x2d64170839b019a 0xcec27284971022 0xfc420583fb09aa 0x2d9c2cf859d105e) (w 0x15b413c883b0892 0x1bd438a858d0fb6 0x1bfc33386f710e6 0x20e463e8c7f0afa))) (q (q (w 0x22844084b678ace 0x320663f86991102 0x9e2641cc7f1309 0x22044088c85818e) (w 0x300a640cc7f1902 0x13544178837096a 0x31fc2ce84e909ca 0x32045b3878f190f)) (q (w 0x1bdc4398c83104e 0x20e463e8c7f0afa 0x1dca5b3c58d0ace 0x321c066878f0536) (w 0x3204440881104f2 0x31f62c685671072 0x220a472c8e5105d 0x261440888270792)))) (q (q (q (w 0x13a44178be91102 0x1dcc2cf859d07e2 0x16342b388390536 0x6c44724be998fa) (w 0x163463e8be90f1e 0x2d9c2b388390e12 0x15f2472c7c118fe 0xa644294b678532)) (q (w 0x31f614b857e97d3 0x25a263fc1730285 0x102c4cc4c818c7e 0xa5458c878e9907) (w 0x21542c24c8781fa 0x16fc53448558972 0x1e3c2b2881d040e 0x2042534c7a910aa))) (q (q (w 0x81c1e3863d017a 0x2a32644cc87126e 0xf1c103863d0166 0x20bc2748af51022) (w 0x1c0c06e80571912 0x21543c78a69104e 0x163447287a9190e 0x231423f48558f82)) (q (w 0xfec09a8a4d054e 0x231c43985a1081a 0x15fc37a86f70c96 0x2ec05a84e90b1a) (w 0xa6413687fb0e9a 0xb44133878e826b 0x41c155816b00ae 0x21ac2f88359020a)))))) (q (q (q (q (q (w 0x4d42bf86f50e02 0x1f04136881d01ba 0x20e447287a90532 0x15ac41d413590aa) (w 0x163463b48c598ee 0x1634462813494d3 0x215441c82990f82 0x16e209ac8e50f52)) (q (w 0x144c2698975048e 0x6d45938c7509de 0x91e3a78279035a 0x23dc5b282cb16d9) (w 0x1044207845308be 0x13bc21888f6918b 0x1e7c4e4887109e2 0x31c2438c74f059a))) (q (q (w 0x11aa4e4c45b0872 0x146c3b482d10a7a 0x1da643889c90b72 0x1152462c74f118a) (w 0x119c2dc82cf0a6e 0x13bc47b445588d2 0x10e4335852f09e2 0x1d3c43884550862)) (q (w 0x1fb4277849688ab 0x31c34c8455073a 0x23141238277019e 0x14be2b5881c848f) (w 0xb4234cc4d515ea 0x11b41bd879f13b2 0x25d43358b428fdb 0x1e1434c87ed0872)))) (q (q (q (w 0x2c9222ac74f08aa 0x1a662498491036a 0x1d3c16885390f6a 0x91c408845508c2) (w 0x1f042c68135105e 0x14ba3c2c8270b66 0x1e142dc82ab031e 0x23943d4829908a6)) (q (w 0x215441c84550b4a 0x4d441782471022 0x1da43e0858d104e 0x1d3c123881108aa) (w 0x4d441787c10b1a 0x11244874135904e 0x1c544398359144a 0xfec37a86f710d6))) (q (q (w 0x9b44cc857d081a 0x16ec15882990b1a 0x1ea43ed81351076 0x20e429187c111ca) (w 0x101439b413590aa 0x20e414c8135031f 0x163447287a910aa 0x31e43e041358f82)) (q (w 0xac4637882e88ab 0x14be2c282070966 0x204439bc4f9040d 0x20e4381852f0796) (w 0x1f0447287a908aa 0x2cca22ac1350ee6 0xac425e852f8816 0x1342b0882f1076))))) (q (q (q (q (w 0x163447287a91072 0x4d43b985230f82 0x17f2026c455104e 0x178438782e706ce) (w 0x1b4c36d89b90bae 0x142c206806d09da 0x8d410981270cda 0x16b448884830546)) (q (w 0x1cfc32743678b1a 0x26d4213842906ce 0x148c3fd87db0e9a 0xac413689bd0b76) (w 0x1ea43e0804d0b76 0xfa420b436791ca 0x12fc12384168da7 0x1bb4097854f1396))) (q (q (w 0xb443cf85b706f6 0x1fb421884390cd6 0x209c0268577030e 0x1d3c09a877308aa) (w 0x2f9c09282a2848f 0x1bd4060886b0c96 0x1e3c14b857f117a 0x9b43fd87db096a)) (q (w 0x168414b8b96897f 0x1bac36a84d50f1e 0x31ca36ac74f0f3e 0x1e7c04486d5097e) (w 0x16343a782d10556 0x1a6225fc40b030e 0x1b5622985b90a72 0x20bc36a89c913b5)))) (q (q (q (w 0x12fc16587b51666 0x91c1e488110816 0x1ea43a783671076 0x61c3e0858d11ca) (w 0x115441381350ee6 0x10d43f64247809a 0x84c094867e86cf 0x8d415189b50b5a)) (q (w 0x192c38a891118ca 0xfc456344bf8b1a 0x1c1c440859f1022 0x20ec15885bb097e) (w 0x91c40e83c306ce 0x11544138187009a 0x1d3c29181350ee6 0x163447287a904da))) (q (q (w 0x171c493404d8f82 0x13943e0858d026b 0x20e2123c04d106e 0x2fa2123c2470e06) (w 0x169410343678b8e 0x20dc27283671072 0x1ea43e0858d009a 0x1242f1445591ca)) (q (w 0x2cc03681a705e2 0x19642e98079105e 0x189431484b71766 0xa540e582130f1e) (w 0x2c3c4888483046a 0x21ac325871512d2 0x1c3c2138429024e 0x2bbc47d88850e0e)))))))))) (q (w 0x9b43fd87db0e9a 0x1dcc1b3883901ba 0x1ea4158858d09ca 0xf1c2c285bd11ca) (w 0x23943d483671072 0x2bd440884551076 0x20dc27282470ee6 0x1263e0858d009a)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(18,55531914076165),(20,92370050875529),(27,9740061028098951421956),(28,212949262803023434589264822288),(30,196819494387719),(36,126458937933926),(37,10330428905398617710597),(38,16175120486),(44,11953940565911115702276),(46,1044961018973921413),(49,83572548509828),(50,92368641532036),(51,92369178402948),(60,14942214005766452543494),(67,95668115996806),(70,13577380161132188278793),(71,5903674260050381267080),(73,1932097569677254664),(77,1076457628526428294),(79,1044950023857815697),(85,130869245464505973024653331),(87,14631002261),(95,1531274456545304581),(113,84022521422228299733729303),(114,10256777031044749778962),(115,10256777044239291965458),(123,963857191877664914),(124,963870386419859607),(125,963870386419851410),(127,103366625956788306146697225),(137,10805747849),(151,547234787033035532597908938897),(154,67078330392684),(155,7822140146764703801385),(163,84626873556996129510555656),(164,10330460438842279403528),(165,14093889002893576773663),(166,1022577162761704023889407107099),(171,240186664340763817448954912790),(172,963858841145106578),(176,123160269340827),(184,2039866),(188,84628386293598462681464849),(198,1056826),(199,67078330261560),(200,15237474508083852247075),(202,100067035119783),(205,2150158270771006118232481115291654),(206,3969995446140691040246159557540570184915402756),(213,8560320671284265795747),(217,107599120857179801512542244),(219,125355601207443),(223,1582191373794258791636246970105860),(228,10846928735012546469922),(237,819750800968704162),(238,1035923583082487970),(239,1035927981128999074),(240,1035927981531652258),(243,12654930360857413599273),(259,2039934),(276,14462751817976563679278),(282,945881095413808785509635735599),(286,130870278536229392593797158),(289,76775681939150651088748752),(290,761192459732680849),(291,15435874390),(292,131957436235947),(304,9408924972659376513193),(308,1085498367449309329),(311,14499438109751106387972),(340,11585104749882079698967),(347,118479416146543790589607942),(361,89070240825411),(364,25692736069540179337207812),(366,887298196832829572),(367,1753287),(377,13134536697925339521029),(378,12913288357932669026334),(379,1053968221517553861),(380,129757741752453),(381,116561924366468),(382,125358017388676),(383,59489240908062784699889769356160589865),(385,1008928926708973726),(386,1884359),(390,13134568224772871299081),(398,14942340130748496445506),(399,97318121750662),(402,104465886920727),(403,4685981960860659884117),(404,986377388634980484),(405,1058434982672908420),(407,8634067138275356352716),(412,13135432915899916877860),(414,126941195970631135958433804),(420,125907840041101),(428,93696215524046854884311065),(429,89070240825423),(430,12987084350772745043985),(431,12101573075742717829188),(436,18445188629502782599727253331441336326),(437,8377170021389818277597618754748471),(441,316951037030890312406325977113),(442,12396716473473078755344),(446,123159329734800),(447,131955422757008),(453,1825629815405912092242252031639556),(457,38387564200851427451117588),(469,8376952117346056291189497501507625),(474,886458763938100011655152197673),(475,14967054535),(499,124826092304153396034289690),(505,15237582615369187237947),(506,11953940565911115702281),(512,11811676193),(521,15034196180),(524,206716307120184),(529,1860040527677186098),(530,115464000905005953584685087),(533,12913153249393756520478),(534,13503584176538450182190),(541,1144036915530088606),(542,1144037465621479582),(543,131957301846160),(546,1144042962843959422),(548,25502417003),(550,316951037953272569682679283744),(551,1585337444088922129),(554,140203168415769),(573,14905446649199623692322),(577,1414200106143932451),(578,1481740909032292390),(590,69826572509232),(606,1121480427371659326),(612,186922815889433),(613,15495773987504701325371),(619,38690312182604646297616434),(620,124830999259680239759319065),(625,208915800137805),(633,16108069092),(636,69825498636373),(645,13503521126143666995246),(646,13503584177088541573166),(647,11437553315291949621270),(650,8892393622246639665327),(655,255045572327589054522597621764),(656,1144045712696983726),(658,7969714099905545527432),(659,983098),(660,120960776315013),(663,8188108885),(687,1544801748974714930),(705,229254013558809),(712,14093889002891899527230),(728,519972726879272352142463111992895160434694),(744,14352044320389790793794),(745,14499438098204019703812),(746,119988322720105807885680644),(747,14647012050793696116740),(748,14794586003383372529668),(749,14794766178158820032578),(750,229253878980613),(751,15089733908562725355524),(752,15089787958356128956422),(754,65287639426802823352459300),(755,2892119),(756,14610172612439680614406),(757,3481897),(758,3800484190580992426004),(759,14351918195407746891782),(760,3547417),(762,3252489),(763,3318025),(764,3800484181233398898723),(765,14462598659850004201478),(766,128452353245149422426816524),(767,14794640053176776130566),(768,14757800630218742456338),(769,886458763938100008356550066198),(770,126035018123768025208995866),(771,130568490019389275818967082),(774,3350807),(775,84628386433218299480449044),(777,2892057),(778,3514649),(779,1711438235333173349),(780,3416349),(781,3547421),(782,124826092376219787239112763),(783,10662569380665836568582),(784,567611260840377074371177750556511704236036),(785,1896082519909613618),(787,3252519),(789,3350823),(792,19932323896),(794,3547433),(795,4722915977552743178252),(796,3547437),(797,1117021365079736440),(798,314454603700608953585051533320),(800,3449143),(803,1072105645993931559131477901367),(805,3383611),(806,3416379),(808,3547451),(810,3350847),(811,756693807639068712),(812,14499618272979467206722),(814,3252549),(816,3984951637365066612804),(817,3449161),(818,3481929),(819,3514697),(821,132503030710406),(822,277332120402588647808542720046),(823,14610298737421724516418),(824,10920724719606218039301),(825,3481959),(826,15053020595190753755202),(827,3481969),(828,3514711),(832,1144003375592931454),(834,104465417142409),(835,3449173),(837,576520131636248601),(838,3383639),(840,1085495064887869604),(842,1026909785281298532),(844,1062977070777999572),(845,963859390498111574),(846,24093073464),(848,954852191243370580),(850,36574064790947996920897577),(851,572019282465882160),(852,3514721),(853,819744202422255670),(855,1116981777828708472),(856,2150187987981889525463080228667396),(858,3088741),(859,3449189),(860,196277657616492),(863,3383655),(865,3449191),(866,729666712316706840),(869,1008895386771816544),(870,572023680378044472),(871,67078330392677),(873,122610379292876),(875,1053962173800874068),(876,311994743918519630106273644550),(880,24764219513),(881,130306423758996),(882,999917878961684614),(884,4722915975906428862514),(887,11437247068867953811497),(888,10920927385987966115848),(889,16711983273),(892,13909421562156481888318),(893,1044961021859758212),(898,10920724723454508818440),(900,25569525881),(901,402907283746127743420049323207190059745284),(906,3383679),(907,13577380161132188794921),(911,1724935288440676390),(921,10883930309550351187974),(923,136895707930709),(925,1582191373794258791633498526580740),(946,427415755929323171560023963161679183790084),(960,70376865275963),(973,14757827656764711682078),(975,140200551514246),(985,89070240825402),(987,105015642554502),(994,572019281996062756),(996,2271904729128637598319290947584043),(998,628911625031406149845175746576),(1000,1531274456545304595),(1002,1351139264590807057),(1004,89462576871487292257280005),(1006,10920724719606218129433),(1008,314468810091802614296410963974),(1010,1612345298226036774),(1012,115457138711704186299146302),(1016,1085497268138287153),(1018,819750800968704165),(1020,70377267994709),(1022,66528037478459),(1024,100616455241791),(1026,55313079185875834430537815),(1028,100609542119447),(1057,12987084350772744921120),(1058,846844682090599974905636642838),(1059,963875335832797335),(1060,1531279404817883218),(1061,65289890285392777876488328),(1062,1044935730609332376),(1063,3121529),(1064,69827109421112),(1065,576527830633775160),(1067,208915800096827),(1068,1080995317913796785),(1069,15772393684),(1070,1067478470845169868),(1071,2150158270771006118228631549427716),(1072,3416405),(1073,3481957),(1074,7969817686545936883848),(1075,386576056526328996030301003998396661497862),(1076,8892393618945487437969),(1077,3383607),(1078,3984960646214058295332),(1079,3088695),(1081,3416445),(1082,1085497268139327537),(1083,1085493416090214536),(1084,1585337444088922144),(1085,453124744690694835654495821862),(1086,732933349856151993006428594214),(1087,1860053722890649650),(1088,208915799908411),(1089,990910679572750483),(1090,38690127719644967297499162),(1091,107602884474919770533920853),(1092,10330613577174206455833),(1093,13208364209366475661353),(1094,3449175),(1095,421967250374600801396880600083942627999748),(1096,316951037030890310756991287321),(1097,106390195064580722184085536),(1098,36573216056065324910788633),(1099,1697917539571220518),(1100,3449209),(1101,1477236208819552264),(1102,316951037953344636073884237904),(1103,25233924209),(1104,14295531653),(1105,576527829023047712),(1106,68916741675361135945261204),(1107,485941997397844202081923952457252782260228),(1108,12950091770787864870978),(1109,2150158270771006118235229424582662),(1110,115457138711704185023717431),(1111,2548009),(1112,4464607518427410006054),(1113,136904567357609),(1114,1085498367650955433),(1115,1085495064887869576),(1116,756693258352721960),(1117,954858789118541908),(1118,4464526444837890097172),(1119,1697903794266341396),(1120,117108324352147),(1121,1531277205324726292),(1123,3416421),(1124,4722938502151641276457),(1125,7010586999660775391376),(1126,100617059377302),(1127,316951037879485589537067180057),(1128,855784545857069206),(1129,3800484193329771855908),(1130,115457138711704185225273406),(1131,1121520012542263432),(1132,1603338098971418660),(1133,6494042136800291741832),(1134,209463878131753),(1135,9372067518258255536333),(1136,208915799965755),(1137,3984960646214058680358),(1138,15436537958),(1139,208915800252517),(1140,27918336121),(1141,1531274456680013844),(1142,180333127974920),(1143,1697916439925375012),(1144,8892375574860164022408),(1145,1044931881915932808),(1146,1085495064887845000),(1148,3137917),(1149,4685981960860055593015),(1150,93469495549991),(1151,15369314452),(1152,4722938500502373802071),(1153,27649843256),(1154,1085495064887853192),(1155,208915799965747),(1156,1044961018974093445),(1157,3121493),(1158,1076487866035806344),(1159,34894779011851728526658842801992958729246810325022),(1160,11585127269531094761514),(1161,180324605132817),(1162,208915800252524),(1163,111225898279994891748900881),(1164,262469585527588075253608267780),(1165,1603340847884836900),(1166,1031443076219084933),(1167,1085496718383685828),(1168,3121463),(1169,1044961021926908037),(1170,1031445275444158669),(1171,70376932450412),(1172,115154907256795580531720251),(1173,104464947290257),(1174,89464310932993561550159880),(1175,576527279266947128),(1176,229256765153321),(1177,210565067653212),(1178,93695551328666912121307177),(1179,136905372770520),(1180,206716306989112),(1181,1582191373794443236556237485244420),(1182,1878060425020145700),(1183,3088665),(1184,53198971810228306418278551),(1185,1085497268139327657),(1186,1062976521021759652),(1187,10330428905398617710612),(1188,1085497268072390820),(1189,3726679198786186977305),(1190,3800484194429417725972),(1191,15385039467768126316549),(1192,572019281996062768),(1193,1603340847750488100),(1194,2576128491667288936085706539925510),(1195,1603340847884836949),(1196,2924841),(1197,20871847992),(1198,13208440776058035019846),(1199,13208440776058035019863),(1200,38690127719667510104825941),(1201,12987084341976316379161),(1202,1612345298024849446),(1203,1121522214451355812),(1204,93694961032856553415655449),(1205,4722875449007340650544),(1206,4722915984153370034224),(1207,4722915972607424217108),(1208,4501491993328126410772),(1209,125905088127045),(1211,1531291499445788692),(1212,116559172534421),(1213,3984951637365536497684),(1214,1715930838434856996),(1215,486444291267649572),(1216,7010586999660238504073),(1217,208915800211553),(1218,208915800006715),(1219,8892393622246639665323),(1220,1616862643158351964),(1221,84626873656072022442270728),(1222,84628017358724685071810568),(1223,25233924193),(1224,1540284404982276166),(1225,95668115996730),(1226,132503903215776),(1227,576527830633644088),(1228,69827109290040),(1229,16107995245),(1230,1540278907021344790),(1231,62870636635070971071570060),(1232,576527280005414968),(1233,3088727),(1234,4464598511229094789161),(1235,115457138711690440658608183),(1236,70377267994725),(1237,1053962173935091798),(1238,720660054562480137),(1239,824246703007883400),(1240,11585104776272170934322),(1241,8634121187518332969124),(1242,1720445434923302974),(1243,4464598511229094789156),(1244,208915800252508),(1245,14093889002892771680311),(1246,25703743609),(1247,139650796011665),(1248,7140254970161464508744845044105285),(1249,9408924974860010840240),(1250,2150175607069896720337866078683142),(1251,549505682241191992),(1253,1085498366912733360),(1254,576527830633775196),(1255,8191327264457341984921),(1256,13209409044479757443110),(1257,139654083911801),(1258,3137913),(1259,716157013416116371),(1262,1053962173263822902),(1263,4464598510128509419556),(1264,963802209785683991),(1265,1535786853339791396),(1266,140200014905504),(1267,1878071419532386324),(1268,13208364209366676987945),(1269,13208440776058035019814),(1270,963857191877664917),(1271,1080995318115123374),(1272,1603340847750594601),(1273,68915486796802436274397209),(1274,2576145827663652890332513010057222),(1275,316951037953344636073883975728),(1276,120960976674843),(1277,14093889002889348898839),(1278,115457138711704186299146334),(1279,1053962173263708200),(1280,34894779011851728546941248778129192442921580888070),(1281,227057338966066),(1282,210015311880271),(1283,7748573753707249881307815738548244),(1284,89070643503128),(1285,1531270608053706772),(1286,10920981429183024775176),(1287,11585104751532957909039),(1288,10920724719606218145817),(1289,1860086709849972795),(1290,10920724715757726105625),(1291,9408924972108949676201),(1292,1603340847750127651),(1293,1612420069446180962),(1294,10330428905398147907601),(1295,10920724715757591732232),(1296,14094316845408269058110),(1297,195720251220009),(1298,11437247068867953680409),(1299,554629177676250378731163729936),(1300,10920724719606218121224),(1301,10920724723454978629667),(1302,564532698138107373520033136656),(1303,186923151433795),(1304,208915800211569),(1305,576527280340688952),(1306,1715922041267961924),(1307,115457138711704186299179070),(1308,1715922041267847188),(1309,262473817026211139639362863110),(1310,186923084324932),(1311,576527280005144632),(1312,118761551372435),(1313,93695551328666912121233430),(1314,70376865046587),(1315,4464364293807875080228),(1316,572023679639789624),(1317,119686534117683002794442758),(1318,250093812170447533423001124868),(1319,108211478892374323542409238),(1320,1603340848153272388),(1321,277332120402588647808542720049),(1322,10920972421984172711972),(1323,229256765022267),(1324,316951037030890310757058535449),(1325,10478164997470417002516),(1326,2810167),(1327,576527830096674857),(1328,549498534945849429),(1329,195719848542249),(1330,9187564042126668497048),(1331,51513588684947395550956777070414602265),(1332,572023679908012088),(1333,4722915984153974243408),(1334,195719982784553),(1335,4722915984153504423972),(1336,576527829291515945),(1337,1612420065151172678),(1338,25502416987),(1339,4169428086949073575977),(1340,1720444883154165822),(1341,562185022450994985591214032912816332529689),(1342,1026941675816788172),(1343,3800421123141765742617),(1344,1080992018975752295),(1345,3456732573873734306121345474368300143268118532),(1346,4501491996627131056178),(1347,12214820918),(1348,197369250226217),(1349,11342610565),(1350,125358822826132),(1351,33249260510085932839788569),(1352,11342651525),(1353,549495786166779945),(1354,576530578070585380),(1355,1144036915530088609),(1356,4538385486423817625668),(1357,2793783),(1358,188030850342991),(1359,3468402264857574424596),(1360,27985436769),(1361,1612349146651181143),(1362,1062977070777925836),(1363,4722938490605561069636),(1364,8376952117345392167856703013314601),(1365,1607845547023835206),(1366,127243427466073787505082404),(1367,792726454156722215),(1368,269898132273143567449317310470),(1369,7969880733091825352837),(1370,15237506057473788264470),(1371,8855166822642858737776),(1372,180329101525062),(1373,1603340847750594637),(1374,227061365989443),(1375,118761551593565),(1376,2941257),(1377,4058747620859159560260),(1378,1540282755446382662),(1380,65289890285396626838331528),(1381,124826313813712613929435198),(1382,1603389776487817314),(1383,14295531673),(1384,107602256925269522075328548),(1385,13135613063734913310740),(1386,136905372786904),(1387,7971754517008805719078215767605252),(1388,1477237308465479688),(1389,6288116475492480264428802510569513),(1390,1612380483202375750),(1391,1585337444088922137),(1392,6087970510668611002406),(1393,13577375657532561612897),(1394,574473698731881201824223740037),(1395,8560050449808729768085),(1396,194072393236572),(1397,576527828351885332),(1398,1603343596529664068),(1399,208915733028972),(1400,4722875449007340650537),(1401,67077793390633),(1402,549498534006267929),(1403,8053514291),(1404,105015105847459),(1405,95668787273890),(1406,1085496718383685796),(1407,1044928033423917201),(1408,972865490711134341),(1409,6288235297787831907632744384102418),(1410,12618036865013412978713),(1411,136905372663977),(1412,14462814860124271362078),(1413,7969750132551123648656),(1414,1711438235668717669),(1415,11437553315291882373142),(1416,186922815889428),(1417,210565067694181),(1418,208922511147100),(1419,70124191552762044587573385),(1420,136905372278936),(1421,31133566489239491094806553),(1422,1026939476591673476),(1423,576527829023047705),(1424,4501460468130734817300),(1425,549494685715570713),(1427,8117540287060575830148),(1428,115457138711699237825372215),(1429,576527828217643033),(1430,8707894648615839498372),(1431,8892375593004522053808),(1432,8560320671284265549957),(1433,67076988043349),(1434,4722852928261028847701),(1435,65289853238768496546717794),(1436,136904768757913),(1437,4169428086951154196505),(1438,84626873593025476285349905),(1439,62129185759257),(1440,302088503152122024917348048946),(1442,76775681948156750294597808),(1443,193138595433869481400909053961),(1444,11006976133),(1445,1612345298226176038),(1446,1531279405153427481),(1447,1044961018638409861),(1448,572019281996030039),(1449,8560050449808729768068),(1450,13577871061738245177424),(1451,1860047126156468246),(1452,519972726879294641713184756069171007684674),(1453,7584096281),(1454,7969750128702631608452),(1455,25502294113),(1456,140195182403647),(1457,534854781218009700555769921681),(1459,1693423836756107289),(1460,463918594066292761),(1461,465527381592427747897075036471949531414534),(1462,9408924974310053511344),(1463,549505682241232981),(1464,207266532810853),(1465,1085498367650930864),(1466,11437553315291949621286),(1467,1603343596529418276),(1468,1044961018973954181),(1469,1117024664285020269),(1470,1031424381300129846),(1471,1603336999258398788),(1472,10920972417035967692808),(1473,2580791),(1474,170982649045048),(1475,4686017962716489506854),(1476,11437233557518174855187),(1477,70377267994732),(1478,132506520461478),(1479,93693817303195486355890195),(1480,534855083154316699033710788742),(1481,70377267994716),(1482,208915800137787),(1484,69827109331000),(1485,8523817068),(1486,8597173647378352480404),(1487,1053962173263577112),(1488,9150544416351278243960),(1489,9187478466035421749398),(1490,1540287703718486098),(1491,53198971810228305814225028),(1492,9150670558377631498360),(1493,1026939476591673481),(1494,180333933264904),(1495,95668317397126),(1496,99141657404559870964989956),(1497,118761551372436),(1498,1116985627394588792),(1499,1116981778298609784),(1500,14647012050794166001670),(1501,12618144956902162473030),(1502,59152795997940253249619037013284012036),(1503,8006850782430895980628),(1504,1031447471044313184),(1505,104465886789671),(1506,11007107205),(1507,963863240063991894),(1508,954856040809250900),(1509,1008899236337696864),(1510,1540278906014310419),(1511,14462814868921438257198),(1512,70376932450396),(1513,12618144956902162350102),(1514,118757524668551),(1515,972894629782691993),(1516,124826313813712613929631782),(1517,1026939476591812756),(1518,3088713),(1519,207262640013320),(1520,13208332683068834242601),(1521,125905155538984),(1522,1540282205959020614),(1524,4722915988551886102553),(1525,1117018612743422072),(1526,93696436957031684236566569),(1527,10256772556582583205911),(1528,231451895824401),(1529,2576106208746360393272029276889094),(1530,4722915977555696328740),(1531,128108474179732),(1532,11007107219),(1533,235850613440520),(1534,1144003376062832766),(1535,13208364209366475726895),(1536,1080956830375624816),(1537,129757943210147),(1538,304928560186176601732599363992270003109894),(1539,1603340847884836905),(1540,1116983427096051752),(1541,1540287703718486101),(1542,196819964190787),(1543,1080989815724458096),(1544,4686022500404802936894),(1545,7969754636150751002769),(1546,1085498367919587377),(1547,1121522212639391896),(1548,12281905254),(1549,6494015113553259995281),(1550,15369183365),(1551,959355791273533464),(1552,68916741670833345115881609),(1553,887299847174111366),(1554,855784546259722390),(1555,1080981019430133872),(1556,990910679572824198),(1557,1612350796187099206),(1558,69521499733056581682929689),(1559,1008923425392205920),(1560,72846414752968926109016269),(1561,2271867584580155762065474714730502),(1562,1837528577391312962),(1563,1117009816449097848),(1564,269898132273143560851442155524),(1565,529870376669163829950157144080),(1566,1860043274912604195),(1567,1531274456948449300),(1568,1540353678241357894),(1569,8892375604549595537584),(1570,4237607115268969994589302559747516435049611270),(1571,15237560097918054211603),(1572,4464575992130506784806),(1573,1013427024885391496),(1574,1715930838434611236),(1575,7969817686545534189715),(1576,125352916492380),(1577,9187505486530654404740),(1578,529893349174646373061598748805),(1579,8188272737),(1580,15906668763),(1581,11068532865424234455076),(1582,16783471033654712688885118260884963334),(1583,1121517267924459716),(1584,231455788572728),(1585,208915733094508),(1586,945881095413808785509635735583),(1587,208915800137820),(1588,549494686453825577),(1589,8412688192793107415193),(1590,136905372639385),(1591,572012684523528254),(1596,8120967227),(1597,70376865103931),(1598,206716306645033),(1599,10478164978777981067276),(1600,125731495252644226545369113),(1601,69827109232696),(1602,14295531667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446299,get4 s2446299 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446299 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101421081750899 0x91c2c68049104e 0x23943d487c10562 0x1dcc22a883b0b7a) (w 0x2c72024c04d106e 0x9e41d18033091a 0xd9e0668b390397 0x11563c78297050d)) (q (w 0xc42f82ef08f5 0x192c48884830426 0x1c1c21381270182 0x2a9c47d888512e2) (w 0x102c1c088810dd2 0xac4272858d04da 0x6c422a42ef8b7a 0x20bc383827910d6))) (q (q (w 0x20e406986cf15de 0x3341e483670236 0x1d340c382ef1022 0x163413687fb0fb6) (w 0x91c026883709ca 0x1ea43e082b10092 0x23e453c404991ca 0xac4024882716be)) (q (w 0x20dc3e088e50f52 0x20e2024c247009a 0x12441d8561026a 0x1634026883709ca) (w 0x5b408240498f82 0x5cc59e404d81b2 0x4d62c988ac81b3 0x1c5a123c25b0ce1)))) (q (q (q (w 0xf2c2c242ef89ca 0x11561df83a086cf 0x2cc20d5c1cf0355 0x93c29044bf80be) (w 0x19fe2e388528bc7 0x20c040807b1325 0x68c2dd8a948dab 0x159c3ab856d0eb6)) (q (w 0x1cbc2b8804908e2 0x1bae2058bd08dd3 0x1400680cd0d42 0x164c2b38757001e) (w 0x1b54397856d0eb6 0x1ba6374874a8ddb 0x16b450e850912a9 0x137438a85f1136a))) (q (q (w 0x214c37a8701081a 0x282414d857917a2 0xd400780b30dda 0x164c2b987430e6a) (w 0x10c14982ab0daa 0x16ec2b880490082 0x159c3ab856d0eb6 0x2fdc2a446ed8e5e)) (q (w 0x1c541d285ad09f6 0x1bd41f884d51176 0x15e45e888531906 0xb2c08c8a090536) (w 0x3c2dd86ed059a 0x20c040807b007e 0x1b542b6875b0b26 0x10402182930556))))) (q (q (q (q (w 0x1ba439785670eae 0x1ba460887528dd3 0x159c3ab85710092 0x1b542b6875b0b26) (w 0x10402182930556 0x2dc43a546e98e5e 0x30443a98b8d0af2 0x124374872b0b76)) (q (w 0x164c2b387570ae2 0xaac36a856d0eb6 0x1cbc02080430526 0x1ba609a89928dab) (w 0x1c5437446ed8eb6 0x33422a46e98dea 0x344c287b28e07 0x1bdc439800f000a))) (q (q (w 0x1cbe52c89928e2f 0x15e239fc0571259 0x1400686cb0e2e 0x2d842524717801e) (w 0xc0460589350386 0x1d3636a85690092 0x15e437b8a570f65 0x1da60078005001a)) (q (w 0x106c3ad86e90af1 0x1041dd83b90ad6 0x22ec38b86d5008a 0x1ec04180810ed2) (w 0x20437686d48dd3 0x1bd438a807b0106 0x61c62546ed8af2 0x3645c6872a8ee7)))) (q (q (q (w 0x13a462287530e96 0x16743d98a251462 0x15742aa8289046e 0x1bb42d283af108a) (w 0x1cd401a8005001a 0x1a3443584410086 0x21cc38085f10dea 0x37414c85790dee)) (q (w 0x1da445d87731412 0x1c5c03d80830102 0x1d0c36a800f007e 0x103445440d98dd2) (w 0x112453a859f05ea 0x1ecc287858d144a 0x1ce40078005001a 0x42211bc6d50e6a))) (q (q (w 0x8dc06c42f58276 0x21cc37a886b0882 0x37414c85790dee 0x1da445d87731412) (w 0x1c5c03d80830102 0x1d0c36a800f007e 0xfdc61f40d98dd2 0x99c25a8550846f)) (q (w 0x1ba61338202875f 0x240a376c043007e 0x1da614c871789b2 0x1caa2a3c4ef0a8d) (w 0x246c60381990dd2 0x171c3a98043007e 0x9dc08c46e981b2 0x1c9c39581870dda)))))) (q (q (q (q (q (w 0xfc0208299052e 0x1d4c2e487470daa 0x1a02376c0d90b8e 0x1400685bb0ad2) (w 0x1ba23c2c0d9001e 0x1d2c274857f0d6a 0x1d4c0218b8c8d6b 0x1a02374c0d90b8e)) (q (w 0x1400685bb0ad6 0x1a823c7c0d9001e 0x1c9c2ad87730e9a 0x1a0401f8b6912ca) (w 0x3c002800d0b76 0x70c06c85c90e8e 0x1cac3c787430daa 0x21ac34686bf0dd2))) (q (q (w 0x12435a857f0dea 0x22da06cc6ed0f0a 0x1d5c25c8043007e 0x2da43a146b581b2) (w 0xa544a546e98aca 0x1d5a3a3c6d50ddb 0x1d2a3a6c0d90ac2 0x2eec0f3877391be)) (q (w 0x1b2c1e287430602 0xfc02088d717aa 0x343ab800f000a 0x1d6c35a872b0932) (w 0x2f4504478581b2 0x1e16059800f0f0a 0x1d2c2f685650e85 0x1b540e182430966)))) (q (q (q (w 0x1e1419186b50e56 0x1d3406c87570932 0x1d0c5d187268487 0x11402085ed0e8e) (w 0x1b540e180d90eae 0x10f43b986b50e56 0x1e1412183770d96 0x1424c83210102)) (q (w 0x1d5c3a6800d001e 0x158c3a7424381b2 0x3643ab82430e8f 0x3642b187568487) (w 0xf2c066884a8e9f 0x15943a18b690e4e 0x90c45d874f0092 0xfc00686b50e56))) (q (q (w 0x9ec041808100f6 0x90e06c87570daa 0x10f45a88ba30e85 0x10400688d70d96) (w 0x11401f800f000a 0x1d6c06c87570102 0x1d5c37486d4808b 0x114393443d81b2)) (q (w 0x3643ab8747087a 0x158412187530642 0x222221ec0d90eae 0x2da43a346e98c2a) (w 0x12459d874a8ee7 0x161450484b1096e 0x1d5c01f804111ae 0x3400286a101b2))))) (q (q (q (q (w 0x229c4ab4785801e 0xba427081a7033e 0x1bcc024874b1636 0x1cd439c80350ac6) (w 0x1b5406e80d90eae 0x1e141e68a09006b 0x3c002800d0d42 0x119a39ac0d90eae)) (q (w 0x158421d839f067e 0xf1c20883210102 0x1d0c39a80d90eae 0x10f439582430ea6) (w 0xcfe06c87570aca 0x10f606c85650ead 0x1163a680450e8d 0x1d1a39ac0d90eae))) (q (q (w 0x3643ab875b16a2 0x1b2c121874d0ea6 0x1d0c0078005001a 0x112121c33f087a) (w 0x1d5c35a87530642 0x1143a9433f81b2 0xe9e06683a6808b 0xd2c06c87570796)) (q (w 0x258239cc243068e 0x1d2c02485870b7e 0x1cd43a984f115aa 0x1354190874d0eb6) (w 0x1b2c39c86a10486 0x1d5c0078005001a 0xe3a39ac72701b2 0xff417481a313c6)))) (q (q (q (w 0x90c26a84f10e96 0xf143a18381008a 0x1cac39c86a10e6a 0x3643ab8727067e) (w 0x1400686cb0642 0x1dcc36a4045801e 0x284219fc0d90eae 0x12437381c30c6a)) (q (w 0x158c14a825b05de 0x10c2e58c170e56 0x3f406c87570daa 0x34365836d008a) (w 0x13ca021c00f000a 0x10e12180430a46 0x13c439586ed0e95 0x1b5402187530d6a))) (q (q (w 0x1400686cb0486 0x1cba021c045001e 0xa542b0875b0b7e 0x3436586b50e56) (w 0x1d0c022800f000a 0x90c1a5834718be 0x20c04080431176 0x1b5406c875700f6)) (q (w 0x2d443a68680808b 0x14006874f0092 0xd1c62f8743001e 0x10c45d82430696) (w 0x1d5c03d80830102 0x1b2c022875301b2 0x10e0078005001a 0x119c3a685650875))))))) (q (q (q (q (q (q (w 0xd0c1a580d90eae 0x20419080430486 0xf0419f8742808b 0x3643ab83cd1412) (w 0x1caa121c00f0086 0x1a843a18243006a 0xf341e383c11412 0x140068753008a)) (q (w 0x10c06c8757001e 0x1cac12180448087 0x15d2021c0430d6a 0x158c02440458932) (w 0xd0e24c84c08487 0x122256c4ad0091 0x126418244a98952 0x12ee24c84ba860b))) (q (q (w 0x14820efc49903bd 0x145c02444c18932 0x129e253804889e7 0x7720f0c49903c1) (w 0x15c402441dd8932 0x12c625880488a2f 0x122255c4ab0091 0x15bc02444af895e)) (q (w 0x158e2b480488a43 0x1220ebc1d70091 0x147402445118a22 0x146628c80488a3b) (w 0x1220e8c1d10091 0x270c02441d583aa 0x15be24c88de8ad3 0x2b6a2b8c9490091)))) (q (q (q (w 0x126444345758932 0x1c9e56a80488ddb 0x30b2395ca7b0091 0x285c024472f8932) (w 0x1ce624c89ee8e6b 0x1223a1c49915c9 0x12641244747928a 0x1d2e24c88588493)) (q (w 0x12224cc4990bc5 0x1ad43a940498e9e 0x1ad606c87568bc7 0x1d3e2c28a810485) (w 0x90c5b4843d0d35 0x235c36286570daa 0x1435a8041007e 0x26223a9c00f001a))) (q (q (w 0x137c2c385bd07e2 0x1584340839f12be 0x1a6c34a82fd0f0a 0x161421e84b70962) (w 0x10c0078005001a 0x12c63a985e30d6a 0xf0434d80350bc5 0x20c04083c71176)) (q (w 0x12c41e686c500f6 0x1ad4007800d000a 0xd419f8656806b 0xf041e6869b0d8a) (w 0x3c002800d0962 0x252c34a40358d6a 0x1b5414a80350d96 0x1ec04180811176))))) (q (q (q (q (w 0xcfe007800d000a 0x96c0f886e90c65 0x20445d86cb052a 0x299400b807b0106) (w 0x1b540e180fd006a 0x1ad419f80570486 0x14007800d0cae 0xf1439b869a867f)) (q (w 0x1ad401f8041023e 0x1ec04180811176 0x1400680350d96 0x13bc26044b1801e) (w 0x15442a785610dd3 0x1a5435a80830966 0x124002800f001a 0x12457980168093))) (q (q (w 0x364293858d1666 0x3c002800d0d96 0xd403d804306fa 0x1b2c25882cf07fe) (w 0x3c002800d006a 0x1ec04180811176 0x1419f86c50cae 0x90a021c00f001a)) (q (w 0x1a6c35a804996a2 0x81c35a407b887a 0xf2c066811c8103 0xfe35a803f0082) (w 0x16fc01f88cf0d89 0x1b2c06c86d50102 0x10f434d8657006a 0x3400780050086)))) (q (q (q (w 0x1d3403d8680807f 0xd4365803f0bc6 0x160078005001a 0x362ab855d12e1) (w 0x16e2007c9770b41 0x15ea01ac51b058a 0x2004565403f8b76 0x14045ab80d30b82)) (q (w 0x74425340418602 0x15c38581068087 0x1ee31a85f1143a 0x20614b81a313bd) (w 0x19aa041c005010d 0x1404d4087800a 0x366002879e8137 0x1b9208ec0050f6d))) (q (q (w 0x14195433f800a 0xca600283288657 0x2c9a16ec00505b9 0x1418f443d800a) (w 0x12c60028b90863f 0x30a22f1c005175d 0x146114657800a 0x16002836a8cd7)) (q (w 0xdae41e84bd0ee9 0x1f0a35ac265133d 0x293a36ac36b0562 0x46a372c68d0d7e) (w 0x37436a470b819a 0x15dc10385670f56 0x1a3a36ac565103e 0x159c3d546058c0a)))))) (q (q (q (q (q (w 0x1b561c686d48e6f 0x143a3a6c0d7020d 0x2b74020475381ba 0x10635f85010602) (w 0xb423abc0ef0525 0x5cc49d475b823a 0x1d923b9c10b020e 0x22fc2bf47858906)) (q (w 0x1e7e12d849c8f1f 0x12dc259878b1052 0x15841218585105a 0x1ed62b3872e8f53) (w 0x1bcc3d483bd0f16 0x1cbe397878a8f53 0x90a3dbc39b04f1 0x12e439747a98f52))) (q (q (w 0x20a42b385650b0a 0x554399472f8486 0x1fa44dd89fd0392 0x67c35f871513d6) (w 0x5c412e82570e0e 0x1fcc4a88aef14de 0x16f426f85870e8a 0x16f446487338a02)) (q (w 0x20942b0882d0e5e 0x1ed2397c2430f52 0xef63978243077a 0x20a2397c5611059) (w 0x3f439787331632 0x20941de878b0486 0x159c3d243bd8f52 0x1ea62c6852e8e67)))) (q (q (q (w 0xef440687b582e2 0x1f6e25b86fa8f83 0x6c425b827916f2 0x1e2c3e08825077a) (w 0x9b43778a668f83 0xa545f647ed852a 0x20062b288188ff7 0x9b41588a9b0ae9)) (q (w 0x20643d284c9052a 0x5c42b28567040e 0x1f041de880d01fa 0x102c2d043bd8486) (w 0x14042de89f68aeb 0x1f062c384e504b6 0x64431c87d50ec9 0x1c1c38980c10c96))) (q (q (w 0x2a9426a85a112e2 0x31b42b783810816 0x1f0441484bd0966 0x20640b8826d0562) (w 0x158410385650b0e 0x90c2b387a50386 0x1f4c3f981b10f16 0x6641de876f0e8a)) (q (w 0x12e41338b448323 0x9ec0e1878b0ac2 0x13ec39988290486 0x21b435986bf093e) (w 0xc0423881990902 0x13a42b288190486 0x81a408c191104a 0x209440ec1990f8a))))) (q (q (q (q (w 0x209440e8810904f 0x102c1c741918322 0x6460c882429023 0x15d636088730ae9) (w 0x6445fc8bc50d95 0x6720c8c3bd0ede 0x2f3443088c705e6 0x17b417486c109ce)) (q (w 0x11c45f081e711c6 0x1bea179c1c30602 0xbcc41284b3035a 0x1d143e987f3071a) (w 0x159440c88290012 0x9e40d68b1c85e7 0x207600480cd0796 0x207440682f30e65))) (q (q (w 0x1cba179c3bd0ede 0x255c35b870d15de 0x644179882509be 0x159447588188e5f) (w 0x13942d0870d0d0e 0x2cc17981710b1a 0x1cbc0d682790816 0x6b4413472f8322)) (q (w 0x1cbc40680cd04f2 0x6441de876f05e6 0x11c44bd880085e7 0x1f6c406882509be) (w 0x9e406680b30012 0x44179878b1796 0x1cbe1de876f0322 0x12e42c2811511e9)))) (q (q (q (w 0x2f2c13c872f1052 0xef43b782f30f16 0x64612181910022 0x26e2179c0ef1615) (w 0x16ec4d443bd8b76 0x1cce49888e88e5f 0x102c384c7090b45 0x13a4066880d0fb7)) (q (w 0x462400c1911056 0x9142f1811d1302 0x16343de481d919a 0x20743c58a71104f) (w 0x209428b84711002 0x20a41be854a9003 0x24545188b9d09aa 0x1bdc2058873101a))) (q (q (w 0xc841f5857917a2 0x8fc12680b1025a 0x774365807f010a 0x161c40e82790326) (w 0x20b42dd8801183a 0xa4c0c8882b0ada 0x2bac406423f8a2e 0x8fc2a5c0b3019a)) (q (w 0x16ec2c385731032 0x644415856d105a 0x52c30f817a847f 0x186c2d6850910ce) (w 0x220438387130e2a 0x20340c585170816 0x2cc06180cd0d96 0x3f43f987d30e8a)))))))) (q (q (q (q (q (q (q (w 0x64441585bb0b0e 0xefc5c08c048297 0x20342d689b50892 0x103438a863510e6) (w 0x1bd438086f70816 0x664023857917a2 0x9e408d81190f16 0x178c044814b103a)) (q (w 0xaac15f811d0f7a 0x1d144008c1d047e 0x20b42dd85870fa6 0x52e0c8882b0ada) (w 0x168438686871091 0x5ee205838109d2 0x20a4416808713c9 0x25c44b784e50b76))) (q (q (w 0x334406840b0702 0x64441580b3021a 0x52c079881901de 0x16ec2b6882c821b) (w 0x1e2c5e088250e66 0x3ac08682791796 0x209c0c8882b0296 0x29d41d5866c821b)) (q (w 0x1ef415886ef1376 0x245422484e509da 0xa5c41685bb0fa6 0x644415810d0f4a) (w 0x1bdc439871510d6 0x16ec40c857d0dea 0x1e943c58297105a 0x52e0c8882b021a)))) (q (q (q (w 0xfc420587031019 0x161c0a58997047f 0x1e2c14b882d0b76 0x644415810d0f4a) (w 0x6442bc882a8297 0x8fc2cf870d1132 0x20ac41685bb0b0e 0x161c2a5461f8322)) (q (w 0x20640c8882b0b76 0x1cbc47f88248a97 0x20ac416861f0a96 0x16720a5c14b0322) (w 0x954286454b904e 0xc040cc8a47094a 0x20642b182790386 0xa5c0a585a5047e))) (q (q (w 0x20ac08687a50f16 0x209c2cf423f8322 0x13b432c86d1047e 0x29d4224854b09ca) (w 0x1bd437b86bf10e6 0xa5c2bd87f30fa6 0x20ac08687a50f16 0x15fc415423f8322)) (q (w 0x1e943c582970322 0x14360c8882b021a 0x16e42f1887d05a1 0x2c45e0461f806a) (w 0x9b43de470384f2 0x2062400c2ab126a 0x34c381482f8ad6 0x5843de826d0512))))) (q (q (q (q (w 0x70c2b588010c3e 0x1c0443586350ac6 0xa5c0a5850d0dea 0x20a408687a50f16) (w 0x644415823f0b8e 0x1e9414b89a482c3 0x13a40c8882b021a 0x158c3c58161104a)) (q (w 0x209c2d041618296 0x11fc2388562847f 0x102c40683a505c2 0x66413c450d87e2) (w 0x52c2b1891b0c3f 0x304a381c70d0d6e 0x9b421148018306 0xa8c0928c32904f))) (q (q (w 0x9f40e3830f1226 0x1bdc2bf8b4b0602 0x231c32586bf0cce 0x14342b186b30d76) (w 0xe9422a82e11032 0x9b4205840d101a 0x1d142e385990f7a 0x52c08687a50fe6)) (q (w 0x8fc1f881911056 0x52e381854b0e06 0x58222ac84f113d 0x13a40a5416191fe) (w 0x8fa0a5c161104a 0x2cc17483971216 0x52c066880d0816 0x11542d1416189d2)))) (q (q (q (w 0x20ac286c4e50b8e 0x334406840b0322 0x12a437d45998296 0x2f0406685991052) (w 0x3240618161104a 0x2a461c45998296 0xa2461f8391047e 0x218443985dd04da)) (q (w 0x1bd437b87bd10d6 0x1e2c14b81c30afe 0x1f4c3a286fb096a 0x20ac08687a50fe6) (w 0x203420580b30322 0x20945e0818b019a 0x32406186cb02c2 0x20a2054c5990296))) (q (q (w 0x203420580a90a1a 0x644415814b019a 0x1ef42c689268153 0x64441585c709ca) (w 0x30bc13c410d9052 0x154c47785788297 0xe941f881b282c3 0x644415848705c2)) (q (w 0x152c38686b70c3e 0xa6c47f878a8367 0x2a43b781911056 0x1bdc439854a8b33) (w 0x6cc41285990afa 0x6ce61781911056 0x1fcc3e987ed0f79 0x1bd443580a90ede)))))) (q (q (q (q (q (w 0x1e2c2b187010c6a 0x6c40a5454b8f4a 0x52c2b6854a8297 0x64441585990afe) (w 0xa6c2bf4599985e 0x1b2e14c857e8c3f 0x2a43b7856d0f4a 0x64441585bb105a)) (q (w 0x11c456683a48e07 0x30bc11f856307e2 0x1bdc43988c7104a 0x16ec41685990e06) (w 0x24f22ccc1911056 0x16640d9470395a2 0x16660d482788367 0x1e2c14d89a50ac5))) (q (q (w 0x2a43b781911056 0x21bc44747ed904a 0xaac14c826d0afe 0x2244f282d10f4a) (w 0x80c0318113004a 0x2a43b787f30fa6 0x644415810d04ce 0xfec1c5482988e2)) (q (w 0x168406a80dd034e 0x231c43982891236 0x1bd437b886b10fe 0x1e9414c826d0afe) (w 0x11c441481b9039e 0x16643de858d0ac6 0x1f4c3a287ed0352 0x2a43b781911056)))) (q (q (q (w 0x6cc0c58009071a 0x2e6c415438b904a 0x12bc34847ed8322 0x20b2414c1a903a2) (w 0x20b21c5c38b0fda 0x1bdc439856318c6 0x20a43c5829b0afe 0x2a43b781911056)) (q (w 0x152c41647ed821a 0x1dbc14d857f10a2 0x644415878b0152 0xa6c428882d0ada) (w 0x644415876f0f16 0x20bc416454b8152 0x1ef414c8b8714fe 0x2e340d581b90f4a))) (q (q (w 0x1fb42a58267096a 0x64441581b30716 0x6ae08680a90ede 0x43425a8c030295) (w 0x52e274882509aa 0x18d40f782231421 0xa6402b857f0e02 0x2a43b781911056)) (q (w 0x6ac0a5878b0386 0xc0447683a28367 0x199c2b9881907aa 0x30bc02b857f0dfe) (w 0xa6c2748825035a 0x52c3c580a90ede 0x1e940c8882b0356 0x15cc40c438b8366))))) (q (q (q (q (w 0x1bfc33383110602 0x125c17080570afe 0x13540d987a50716 0x1e2c14d84e9104a) (w 0x2a43b781ab0296 0xc520d9c1911056 0x199c1c5c7dd0fe2 0x15fc38086ff0c6a)) (q (w 0x12440cc82e100ae 0xa6c0d984a90ae2 0x13a4412814b0f16 0x64441581ab09aa) (w 0x52e08680a90ede 0x8fc38682e91559 0x6640d8882509d2 0x9e40a5880d0816))) (q (q (w 0x8dc558800e8357 0x21cc51286ef143a 0x1bdc43585f110c2 0x1e942bf86f50e02) (w 0xa6c3f987d30e8a 0x1ef40c8882b0f16 0x102c054876f017a 0x20b42b6814b101a)) (q (w 0xa6c0a5880d1906 0x2a43b781ab0f16 0x2020d5c1911056 0x102c11f41b389d2) (w 0x15fc37b8873047f 0x1fb6205800e8a97 0x152a3f8c87310c2 0x1dbc0a5880d0536)))) (q (q (q (w 0x152e0c8882b0152 0x15640e08a550941 0xe4452d8a270336 0x1ef42058a1d0fa2) (w 0x8dc2a584dd09da 0x17c430d863510c2 0x1bd438086f70d7e 0x1d143c5829b0afe)) (q (w 0x52c40687f30fa6 0x6ac05980a90ede 0x124a11bc1911056 0x13a4412854b896a) (w 0x6ac13b810d09aa 0x1e2e25a84948e8b 0xe5c1708277021a 0x1d1411f870d0d0e))) (q (q (w 0x102c0d580b3046e 0x1adc376814b101a 0x20343a2823f0e1a 0x20b2086c2370296) (w 0x1e9414c8c830ac6 0x6440a5880d1056 0x145c08680a90ede 0x156457640a9821a)) (q (w 0x2332086c2e9072a 0x52e2f181d31282 0x16aa0c8c1c3170d 0xac432341ab8b76) (w 0xd4c1ab849e846f 0xe562dd8a04847f 0x16ae5d289a30afd 0x1afc1d68559047d))))))) (q (q (q (q (q (q (w 0xc4c32f86ed8d1a 0xd541a9835100ae 0x1dbe238823e8e8b 0xd4423882e91585) (w 0x1fdc3d2c35706a6 0x161c2de889c8f7b 0x1f4e1aa835706a2 0x15c1898bdd0afd)) (q (w 0x20360598a9e8fe7 0x54009800b06b5 0xf1e1e380a89033 0x2a21e0c3c10151) (w 0xf2405443cd879a 0x114e22980a88793 0x2a2208c4110151 0x10d4054437786ee))) (q (q (w 0x10c621880a8886b 0x2a2219c4330151 0x10dc05444398872 0x115e22b80a8886f) (w 0x2a222ec45d0151 0xde4054437b86f6 0x119623280a886f3 0x2a222fc45f0151)) (q (w 0x1164054446388c6 0xf0e1e180a888b3 0x2a21ddc3bb0151 0x61c054445b88b6) (w 0x118623080a8830f 0x2a2207c40f0151 0x604054442f885e 0x5fe0bf80a88303)))) (q (q (q (w 0x2a20c4c1890151 0x11bc0544185830a 0x119e23380a888df 0x2a2234c4690151) (w 0x11b4054446b88d6 0x104e22084128153 0xdf2181c4410605 0x11041e8437d8882)) (q (w 0xf5622083d487a3 0xf5a20ac4410829 0x11041e743d78882 0x11062de8b0c879f) (w 0x30c2236c1830d69 0x164c63246b58642 0x8d62c98234904b 0x55a415c58d1109))) (q (q (w 0x14642a7415782de 0x624416c083010e 0x576233846f02ba 0x1bb2417cbdd0af1) (w 0x119a376c35506a6 0x227204ec469013a 0xd5c1a8858709ca 0x1e7241bc5c706aa)) (q (w 0x13943e948398ada 0x20ee3ff856b100e 0xd442e386e10a55 0x1ffc422c4df06ae) (w 0x212e2b088069093 0x212440187d38fa6 0x21263ff87f709be 0x212a42ac5bd1095))))) (q (q (q (q (w 0x1b0c38d8855140a 0x1e743c181c3094a 0xf1c2b388b30486 0x14aa425c35706a6) (w 0x1ffc1ab835109ca 0x215437686dc90ab 0x212c40185c70fde 0x158c3ff883b1092)) (q (w 0x1b7441b88068dbb 0x1ffc424884b1006 0x16ec4de8a048dbb 0x20ee2b18837900e) (w 0x12d40d880471209 0x1d1432f87830626 0xd4c1a8883b0dda 0x15fc33c80fe8e8b))) (q (q (w 0x197c37a86c70626 0xd4c1a886ed0ede 0x20e440340ff86aa 0x15e42bf85bb0532) (w 0x1e7439a87828edf 0xc4c06e880700ae 0x1c5433383b3072a 0x1dbc37a86ff0d1a)) (q (w 0xb7c3a287f701fe 0xf2440187ef0ece 0xd4c1a883c70776 0x201a424c6dd06aa) (w 0x1c541ca88558ac6 0xdec06c48598dea 0x61c27980a90b72 0x1dbc2dd8767100e)))) (q (q (q (w 0x1c9c40188590af2 0x119a3b7c8490dba 0x47a42cc3770822 0x34c0238767030e) (w 0xd441d9831301fe 0x19e4333835506a6 0x21b6238823f0d8e 0x201c436856b1875)) (q (w 0x8fc361871b072a 0xc5c03b807500e6 0x11c4424831b0632 0x1d9a11fc7f70ede) (w 0x15943f78a8f18d6 0x1fdc238835506ae 0x8fc40185670f3a 0x200a11fc8490ede))) (q (q (w 0x90410b476f926e 0x1bd210bc5491806 0x1bd463e42418dda 0x12d4376878310e3) (w 0x134c3f7879d042e 0x158c2b5856d0b72 0x1dbc41b84ef0a26 0x85e424823f0dba)) (q (w 0x300a442c29b128d 0x1e0c25a88770a86 0xc3c33485f1110a 0x2cc06681130ece) (w 0xe7c1d0816b05c2 0x103c23484670cae 0x8fc3b782171032 0xd4436e884910b2)))))) (q (q (q (q (q (w 0x2b04187421786a6 0x74424a84a505c2 0x31c573835b0372 0xd4413c80cf019a) (w 0x8fe0d8835706a6 0xf243f787450ecd 0x12d411f46698776 0x1b7614d87f2847f)) (q (w 0xfa3a2c35306a2 0x15fa3f9c39513aa 0x10d43f785630482 0xd6a120c7f3100e) (w 0x6d40d68187189e 0x90414b82790f3a 0x1e0c3a28767019a 0x8fe10b8669047e))) (q (q (w 0x8fc40183c70edd 0x19dc5aa8746847f 0x1bd437e81b10dda 0x171c3a285790f06) (w 0xf2440187ef0ece 0xd5c1a883c70776 0xc3c4b9852a8483 0x1bfc37e86670cee)) (q (w 0xd5c1a983510af2 0x1bb60d886698b8e 0x1e0c3a28acf0ecd 0x21cc633476f8dda) (w 0xbbc44186df07e2 0x1dbc0da81ad06b6 0x1bb43c187450ece 0x90612083510b8e)))) (q (q (q (w 0x8fc3ff884b1005 0x8fe11f87ff0482 0x90611f88450fed 0x20ea1adc1870235) (w 0x1fbc11f87f710da 0x201c39a879c8dbf 0x15fc2dd82990ddb 0x1d143c180ff0af2)) (q (w 0xe5406e86ec8e6b 0x1bd434687150766 0x3fc3a287830e6a 0x1b7c1e483b70ece) (w 0x1fdc1aa83530fde 0x9043ff8217047e 0x16ec589839481ff 0x1fdc07f8435100e))) (q (q (w 0x1fba07fc217047e 0x1e743b3856516d2 0x3342b288a4842f 0x1c9c5838783042e) (w 0x137c3e942178ace 0x200c1e382170ffe 0x3fe11f87f701fe 0x1bfc35484050895)) (q (w 0x17241aa83510af2 0x2a3211fc0ff042f 0x1fba120c0cd0796 0x81c12185651202) (w 0x8fc40180ff06ae 0x1b7e2df8206876f 0x3fc11f8803076e 0x90c37987bc81ff))))) (q (q (q (q (w 0x129211fc0ff0fd6 0x1a4c3c186730386 0xd5c1a98c0b047e 0x90c07f87eb06aa) (w 0x15943f785670f3a 0x8fc3348802847f 0x19a60d88bf8876f 0x1bb611f87f31005)) (q (w 0x1ffa393c5bb1725 0x1bec1db84bf04ce 0x1d9c3c184ab0362 0x145c3ce8299052e) (w 0x1cd607f823f1006 0x1bb639a86ed10a9 0xb1c39ac4390b71 0x85c401476f810e))) (q (q (w 0x2a743f54217847e 0x197c346852101fe 0x1fac1748353061e 0xd4437687f701fe) (w 0xd4c14b86a48ddb 0x8fc40186ed06ae 0x11c5fd86c68d4b 0x99c0dc8877094a)) (q (w 0x6c41db87ff171a 0x28b41ab835306a2 0x3fc3f586ed0f4a 0x1dc18b831900ea) (w 0x273a039c31b00e6 0x1a943b3879d0786 0xc1403987830e8a 0x1d611f88030dda)))) (q (q (q (w 0x200c03a8435106d 0x1a9441c4075847e 0xe5440380730f06 0x1fbc562888d0e36) (w 0x1fac1aa835300ea 0x85c11f880301fe 0x140c12b853080e7 0xdb4417831480eb)) (q (w 0x31e43e140778b9a 0x16cc134807701ff 0xb841ce839b08de 0x2642cc84950df6) (w 0x82c0f08047012a 0xb14161805d15fe 0x1760d880d904ca 0x1de2bf86470e01))) (q (q (w 0x21843f88973072d 0x102c4f342178816 0xec424d8288847f 0x21ac1c080dd10fe) (w 0xa0425143178d1a 0x27843b042818ab6 0x22f218ccb750512 0x64c0ee431b8532)) (q (w 0x77603988668327 0x147a1a8c0731275 0x1cc2f4435380e6 0xd5e039866e86ab) (w 0x17ba1cac0730e75 0x1cc03c43b780e6 0x126e03985fa80f3 0x178228fc0730bfd))))))))) (q (q (q (q (q (q (q (q (w 0x1cc33a45e180e6 0x17be03986588bd3 0x17422edc0730bb5 0x1cc18e45d180e6) (w 0x17ee03988aa863b 0x292a15bc073056d 0x1cc53345ff80e6 0x196603989188c8f)) (q (w 0x28ea0dfc073037d 0x1cc526466f80e6 0xe603980388ceb 0x223a352c073168d) (w 0x1cc61946ed80e6 0x1d16039885e8e77 0x6723b3c0731869 0x1cc0cd419d80e6))) (q (q (w 0x1d9603987648337 0x18823c1c07318b9 0x1cc5de462180e6 0x1ee039807a8f3b) (w 0x1e123b9c0730ee5 0x103c4ee407380e6 0x19741ab47858822 0x151e28885468cbb)) (q (w 0x12540d680b10651 0x102c63347a587d6 0x49c05a813c8f7b 0x104420784448fa7) (w 0x1fae57e89b2888b 0x1fbe0c481811059 0x16e064805b0231 0x11123f9c0cd1519)))) (q (q (q (w 0x151e254846f0a8e 0x2a4a3fbcc7d0f5d 0x14bc40b47ff8b1a 0x1fcc40b48038792) (w 0x163441a88030a5e 0x263c30f87790f8e 0xbce03e82f29007 0x2a41f485730875)) (q (w 0xb4408e837b08de 0xbce0c382f3010e 0x194180880d0231 0x10ec03e80ef0a2e) (w 0x2bc08c48078836 0xb4404380ef02d2 0x12a2057c11d00ca 0xd2c4e585510982))) (q (q (w 0x9ac235885b082e 0x201c057807f06f6 0x6b434040af830e 0xfac403c2790162) (w 0x2842358111022a 0x20360c3837b04d6 0x11ac37d853f092d 0x5a414983eb0326)) (q (w 0xb44043826301de 0x61c4068517023a 0xc8403783c905f6 0x454403480d983a) (w 0xb4408e80a10222 0x11641f68433010e 0x2bc190806f101a 0xf0c40b88230816))))) (q (q (q (q (w 0x274c60e82f30792 0x1de40f181870af2 0x200c3fb898f0c3e 0x1d1423d8c46815f) (w 0x13c436b4111863a 0x2ae410142f389de 0x312437f81b90cce 0x24ba18ec3010afe)) (q (w 0x12f458c447b8b92 0x205c29187b90562 0x1b5e2b387a10ac2 0xac425e8b690ed5) (w 0x148c36b87870f72 0x1e841218561102e 0x1b5e2b2880b0ace 0xa123fbc5bf1121))) (q (q (w 0x9b414a873f115e 0x11943ad48038386 0x11ec0c3446586f6 0x95412c8350900f) (w 0x1cfc50887050342 0xb421a8c1c300ae 0x15ac40b4807900e 0xa5c3dc8bed101b)) (q (w 0x206643586d7102a 0x240a416c37b0151 0x1b5c40a82971032 0x205c53487b89033) (w 0x242437d482f81b2 0x20a41bc1b10956 0x24e241cc1810312 0x145a41dc76b0532)))) (q (q (q (w 0xa5c3d048459236 0x212e14b88529093 0x2ad2429c2970af5 0x1be401f485589f6) (w 0x15a427d88170b76 0x16ec2d645698a92 0x49c09487448df3 0x204c2c686ce90bf)) (q (w 0x171c3c04867901e 0x9dc557828c90db 0xb2c08f812101a6 0xb42443c2ab059a) (w 0x219c3dc4889863e 0x219c2b0881490cf 0xfec2d483e6911f 0x20944fa876510be))) (q (q (w 0x156c2ac808b003e 0x286419c84870d4e 0x297c53886371446 0x16f427081a304b6) (w 0x7e38a864b0b0e 0x257423f830714d5 0x1adc12184710a02 0x2e54383870d0d7e)) (q (w 0x205c2de85870f72 0x203c40984e1111e 0x1b5c045c867102a 0xa5c0e18c488673) (w 0xaac4d8879c87cf 0x17e40d382d11682 0x246c0c3858d04da 0x99c274898f0f72)))))) (q (q (q (q (q (w 0x1dac32888c70dea 0xa6436486c10d7e 0x22c39e8c4912ca 0xf9c3c3830108e2) (w 0x17e64078339102a 0xd3c35988550a99 0x31540cc806f1236 0xdec030846d0406)) (q (w 0x61c16880d9058e 0x13a43dc858d18ae 0xa6413f876b04ce 0xce440a880f0116) (w 0x11b60dc87a10752 0x201c0cc8c1b105d 0x99c27487b91236 0xce440a880f0116))) (q (q (w 0x1bdc26c88c70ed6 0x6e4236857f0dea 0xf9c3c383010bf2 0x203c19c88150f42) (w 0xf9c397881687cf 0xf9e19c8815101e 0xce440a872f101d 0x170c210880488db)) (q (w 0x1b262b688168bf3 0xf9e1f3846d88da 0x1cf623483410151 0x1ee2376c0890dd9) (w 0x2032403c4e910ae 0xf9c40588070b76 0x203c2bf86f710e6 0x1e8419c88150532)))) (q (q (q (w 0x2052403c76b08da 0x1ee42c6833918ae 0x16ec4de89b4901b 0x20be20d8435102e) (w 0x314406c85bb102d 0x11a405483f106f6 0x61c16882ab105e 0x99c403880d0786)) (q (w 0x11b43d088190f0e 0x205404583e71016 0x10dc054408b8672 0x21243c343e78302) (w 0x201e28b87a088db 0x158c40b480d8532 0x2054045872f1033 0x201a045c80f0672))) (q (q (w 0x13da19cc787052e 0x2a8437b48078696 0x20be40b87870c3e 0x2a943ee837710e9) (w 0x22c25484930332 0x161c2ce84d5105e 0x1c0431a88170b76 0x1e1c30f86f710e6)) (q (w 0x1b5c40a482f8ac6 0x90c40a482f905e 0x20be3c3882f0536 0x1ee448a892116e9) (w 0x2e340dc81d70f42 0x6c43a384d50b76 0x22c4178243102a 0x90c40a880d1032))))) (q (q (q (q (w 0x1a8413384be83af 0x6c441b8bf903a2 0x90c40a83390952 0xce60eb876b0116) (w 0x214415884d50ad1 0xce42548563102e 0x145c3d087b90b1a 0xce604586d7102a)) (q (w 0x21c047c065011d 0x30c19c826b059e 0x6b40d881b50d42 0xce60eb876b0116) (w 0xce42b4cbc50df5 0x75c3b5808b0952 0x124c26a8b8a83af 0x16ec0d884b50673))) (q (q (w 0x203636b88150116 0x1e840c8c2970321 0x16ec19c48198f72 0xce636b88150116) (w 0x474417c0f50525 0x98c13580870326 0x20be160882e9093 0xdec2a886e90a9d)) (q (w 0x64c417808318ae 0x2a92374c849102a 0x214426a855106ee 0x1e1c0c3876b0536) (w 0x1ba415f82d1102a 0x21242d286d70b0e 0x22c0da81ad0d42 0x315c0eb880d0672)))) (q (q (q (w 0xce636b88150b0e 0x2062374c1910f71 0x75c40687870672 0x1e1a19cc6d7102a) (w 0x20540eb880d0dd2 0x2f0c0f746e98dae 0x34c13c8199059a 0x5ac44281090166)) (q (w 0x1c042f88635026e 0x1dac14d861f00ae 0x206662b8186826f 0x2f4420d83f108d5) (w 0x151440585f9100a 0x4dc40c82d10ae6 0x1ba43d085bb0672 0x20542c3880d0f0e))) (q (q (w 0x11aa19cc1d70dae 0xfc41bd87151442 0x15e45e88c570dea 0x202e08e85870b76) (w 0x4dc40c83390556 0x20343c386e90f42 0x1b5c40a85bb0b0e 0xa2219cc6c9026f)) (q (w 0x21cc0e1890706a2 0x1e1c14d886b0c6a 0x1dac37a87010dee 0x1724202883b10ee) (w 0x9ac0c480950306 0x60e36b88150f96 0x10c422e82f30a99 0x604041851b006a))))))) (q (q (q (q (q (q (w 0x22c0c187b908f6 0xa5c0eb8137102e 0x1b5c40a83390f42 0x73435042f3859e) (w 0x6c425f85e317f2 0xd422e82608d43 0xa640c781810106 0x1ee42c686a10ed6)) (q (w 0x1e1c25a8b8d04ce 0x4dc40b818305e6 0xce43d081d7102a 0xb420c1c08b0dae) (w 0x63e25a826700ba 0xb44155895b1269 0x2b842494261852e 0x94c3b785390a76))) (q (q (w 0x70c14b847b04c2 0x1ee4136818f0f0e 0x75c09b88170306 0x1e8436b88150116) (w 0x159c40a41378672 0x205c15887c08307 0x22a0c7c8150ac2 0xbba045c8150de6)) (q (w 0x1ee20ebc5cb06da 0x90c0458787031e 0x1e8440a81371026 0x2e543dc408b8306) (w 0x13945c5418390e6 0x15e40c186f6831f 0x22c09b88130b8e 0x1d2c39a831e8117)))) (q (q (q (w 0x106c1b08466826f 0x2b644d688ea8307 0x1a343318687133a 0x98618087070e1a) (w 0xbce06180eb1039 0x20fc42087fd0f8d 0x15a219cc4b5096e 0xce619c838d0362)) (q (w 0x205a2b4cc790f8d 0xce60d88339159e 0x2f6c350cc570791 0xce43e3858d0d93) (w 0x2f3a374cacf019a 0x314c42047358bde 0x33456781af0dd2 0x13a454c46e98672))) (q (q (w 0x1ee6174840b0a5e 0x1cee0a982390e75 0xce441a87a90f8d 0x17a219cc6e9102e) (w 0xe3c2ef83f90812 0x156423a80210172 0x11fc569848714a2 0x102c1cb43f985d2)) (q (w 0x1ea60ea88f08dd3 0xce43bc80bd0dd1 0x1b2c3d747c190c2 0x90c58288228d97) (w 0x1ebc36588410aca 0x1bdc34783390ef2 0x22043e346cb8f82 0x1b2a3e0c6f710e6))))) (q (q (q (q (w 0x100414246cb85d2 0x159442082990216 0x13540238af51046 0x6e424988770b1a) (w 0x2f425a8b8d04ce 0xce43bc87c704da 0x42e308863f0362 0x1bdc08589d316cd)) (q (w 0xce43bc82071082 0x20fc4e987bc8217 0x124c26a87ec8803 0x21844398401096a) (w 0x6c410388410216 0xce43bc8835017a 0x2afa085c7af0d96 0x21cc23f85a105c2))) (q (q (w 0x11c42bf86f7118e 0x1304134440189d2 0x21dc0e68afd00c6 0x20a41338b8d096a) (w 0x9a4200883484d3 0xa6413b87c70b1a 0x21043d783390ef2 0x33c3408829040e)) (q (w 0x9a60858817018e 0xc7406e830d020d 0x1bdc41185f1118e 0x11ec2bf83bb0e02) (w 0xc3614c84e908e2 0xe6c186878b1069 0x1f1c133882904d2 0x33c34082770166)))) (q (q (q (w 0x1ebc19c8779018e 0x42c40b82071082 0x20fc4e98a3284d3 0xce43bc829904d2) (w 0x81c42087c70f5e 0x274c2728be884d3 0x1de41038841107e 0x1f1c2c687af0672)) (q (w 0x2d433a847e861b 0x5ac41a81050176 0xaac0dc82d1171a 0x208c06e83590512) (w 0xe941d082e10776 0x16841f883fb081a 0x21ac2f888c710e6 0x1d6437a87010dee))) (q (q (w 0x1724133858d04da 0x1f1c134830d147e 0x1de414c810b102e 0x81c42087af0672) (w 0x1ebc3bc82990afe 0x42e19c82071082 0x13a441a81b10a95 0xc34085826989aa)) (q (w 0x163462b88408217 0x261a186c10b0ace 0x1fc1bd8219099e 0x73c101819700c6) (w 0x9e406780c70d02 0x246a18ec10b0672 0x12bc27d83011556 0x2112200c5510a9a)))))) (q (q (q (q (q (w 0x1b8c17e83a50d72 0x20d458e84650802 0x6640d881af04ee 0x1de457a8817063a) (w 0x1634133810b0672 0x21b441f830d04d2 0x15cc41142698f8e 0x2102085c10b04d2)) (q (w 0x42e0858269840e 0x1c06382fd0749 0x6960d287d8861b 0x4040b681bf03dd) (w 0x4060a0813f0176 0x2d4084816d037d 0x5060dd8773072a 0x1ba18ec37705f5))) (q (q (w 0xce60508551069e 0x68c53689590e7d 0x176c3cd4395852a 0x61c168454b82a6) (w 0x84c10785fa8d73 0x12ac25487908d97 0x97e12f85e28dc7 0x124a3b9c58718ad)) (q (w 0x11aa3c5c4a70fea 0x59c21d479b8fde 0x1ef6190837708d6 0x20a3e5c37f08d5) (w 0xc3a0bfc18502fe 0x1d6a19bc3370666 0x80c0a587d980c2 0x20f42e1883e8fdb)))) (q (q (q (w 0x17342e288408b87 0x170441a45c38b86 0x27ac40d45c59066 0x1bea3fac81f1046) (w 0x1bd42bc480d969e 0x15b45a888409033 0x97c0a5481d8a2e 0xea45d083ce8297)) (q (w 0x7e408c886511a2 0xc7c07782cb0526 0x10845ec425f8296 0x170c4c786f517fa) (w 0x46412f85c38a46 0x234414981b903f2 0x145c18f82cb01de 0x91212fc14b0ada))) (q (q (w 0x474147881d0b86 0x1fb416881b9039e 0x52c2b6851704be 0x15b4085425f8ace) (w 0x99c122875a8b87 0x17e428b481d81d6 0x1aba41dc5c30bf3 0x52c41d883d103a)) (q (w 0x24ac041481d84be 0x464147c0ef051e 0x73c066881d00be 0x20762b3814b03a6) (w 0x1fb418f82cb0ead 0x1d5c0e9828e8eaf 0x1fb640e8756851f 0x47c58081fd0df5))))) (q (q (q (q (w 0x1d5c0a58567079e 0xf3c432481d851e 0xb4446581f90ace 0xa3c3ab814b1256) (w 0x21162f688309077 0x2cc1e784b9097a 0x184122811f0416 0x20ec155811d0596)) (q (w 0x52c28b87ed103a 0xea414787570372 0x7e43ad424584be 0x7e63ab814b00c2) (w 0x22a12fc8451025 0x10440c475b8bda 0x1d6c41988350b8a 0x99c0fd880d04be))) (q (q (w 0x10605981b905a2 0x30442bc8553112d 0x42c280c5010b82 0xf2402082ab0372) (w 0x1d5c08c811f079a 0x9140fc85170ada 0x73c5db814b051e 0x46408f8245079a)) (q (w 0x7e40a58757051e 0x1bc1a687bc8b8b 0x11944cf802d0eb7 0x104165811d0752) (w 0x47c12283cd0792 0x15b43ab828f0232 0xb60fc814b0a2e 0x73c01682f3156d)))) (q (q (q (w 0x1d5c14781f90232 0xb42016c5c50296 0x52c3ab82670522 0x314065869a8083) (w 0x1fd40fd880c8197 0x1bd415586bf05a2 0x170406585790a02 0x6e42b68573103e)) (q (w 0x7e408c8757039e 0x104016828f0296 0x2eda020c5c30a2e 0x4643ab81cf078a) (w 0x52c0fc811f0082 0x159c41040cb851e 0xb601680410196 0x7d4030811d0525))) (q (q (w 0x3341e74041805a 0x23342f180410232 0x1d6c4cf40cb8ace 0x10408c802f08ca) (w 0x99401688cd0bc6 0x6c4419402f823a 0x145c017883d0726 0x4642b688410166)) (q (w 0xb446685e30082 0x208406583c9102a 0x23445db402f8ace 0x10408c8567005e) (w 0x10408f88cd0bc6 0x11ba017c8cd0bc6 0x3ac5da40cb825e 0x15cc2b3802d005e)))))))) (q (q (q (q (q (q (w 0x23342f18118805f 0xb2097c0eb018a 0xf24090414b8352 0x13ac33041f9830e) (w 0x6bc016424585ca 0xa462fc802e851f 0x2f1c14883c917ad 0xa460978573005a)) (q (w 0xa440a5856d0d01 0x2f22097c12f051e 0x4be016812f05e6 0x2f8c34a819911b1) (w 0x25fc43f429183c6 0x1ecc274858d0816 0x1a5423882910d66 0xa3c34d838117c6))) (q (q (w 0x145c016819903c6 0x15cc0a582f3025e 0x10408787d8825f 0xb6016812f03fe) (w 0x282020c0c50161 0x155c152410f86f6 0x154c151412f853e 0x4942fd414b8ab6)) (q (w 0x17bc58441ff8252 0x32e0c280ca851f 0x2bec058815f0525 0x145a148c011010a) (w 0xc0a0c9c2930326 0xbc3c9429f865a 0xbce61b8278854b 0x145c2b6849d1081)))) (q (q (q (w 0x1e4c133883d04a6 0x3dc03e80628607 0xc0c3c98203054a 0xe6c05443938ae6) (w 0x20f425d8b51092e 0xb3421d80990a9a 0xe4c46882c1023a 0x145c19684cf09a2)) (q (w 0x1e4c10182051082 0x208400480110606 0x3dc46643938ae6 0x3441c98219010a) (w 0x242b9819704f2 0x15b43c982a50022 0x29e420d80a881ef 0x1a3438a83d3174a))) (q (q (w 0xaac34180950132 0xa4c1c084c90106 0x20bc0568821119a 0x1ddc01380d10ae6) (w 0xbcc40a856d1082 0xa9410180f704f2 0x2563c983030a2e 0x149c20585931641)) (q (w 0xa943bb8381017a 0x6c4419856d1082 0x1e4c04a85731042 0x11941a3840081ef) (w 0x10141d083a5061a 0x246a10cc83307e2 0x8642d0870d0d6e 0x164c27487c5107a))))) (q (q (q (q (w 0x3dc40a8c370a4e 0x6a441985731042 0x2540cc81b11812 0xc0c28b856d1082) (w 0x133424c40958f26 0xdec07bc54f0aa2 0x24a45ca4219896a 0x100623082d08727)) (q (w 0x1dda24ec83905a1 0x10842c385bf163e 0xa94268c5731042 0x472280c56d1082) (w 0x1354168883d10d2 0x2cac57a88330b7a 0xbcc40a83811646 0x20822e0c8410b0e))) (q (q (w 0x1ddc41c85c10ae6 0x15b40e78303054a 0x1e4c04a81d30a02 0x4741bd8338854b) (w 0x20cc3e282d1107a 0x7d40fb81b1035e 0x140441c82a50332 0x2540e9856d1082)) (q (w 0x2563c985170606 0x84c30386511221 0xf742d041d38a0e 0x193c32586230e0e) (w 0xf7c1f28a8483eb 0x16820fac1f50546 0x1adc383847f066a 0x1ca0fbc64f0c96)))) (q (q (q (w 0x1ac03482a584da 0xc0e2de839280d3 0x127406c85b71059 0xd6a19cc51b1072) (w 0x1adc00f435b8792 0x1c1c389870d0c72 0x13c3a2401f8882 0x11e423b83630727)) (q (w 0x128c06f830f0622 0x1afc37286651322 0xe3c34186890d1a 0xf7618081c30702) (w 0x264425180df06a5 0x37e34686bf0dca 0x2e942f780db1611 0xf7e1808be50762))) (q (q (w 0x127c25182390391 0xf961dd839e8473 0x222a220c29b1429 0x9c45c745018d3a) (w 0x6c01081ee8b83 0xe145bf819c8037 0x106c2d541ef8ab2 0x170e1908b9c8b57)) (q (w 0x125424b84a909e9 0x17e631383548b8b 0x1bbc14480bb0281 0x41c37a886b04da) (w 0xe820a0c7010be2 0x15643ce46078776 0x1a5620289628c4f 0x164c15189f90269)))))) (q (q (q (q (w 0xada34dc26d0562 0xdc4299469d80a6 0x1d6e04a87ac8eaf 0x11aa3cec1d50405) (w 0x97448b47b38836 0x8de2c982368f7b 0x164c151848310bd 0x1f661dd80048f8b)) (q (w 0x8e45d885f70c51 0x18a611d8bfe8bef 0xe3c1c283830e89 0x1dac1dd876c8fdb) (w 0xe1c06d85fa8feb 0x36e1808ba50766 0x17de33286730bed 0xe1c43f83e11749))) (q (q (w 0x197402c43878d1a 0x17e40e4405985aa 0xff40d18bf487c3 0x2c2a2fcc5bf0b0e) (w 0x197603e817d02ca 0xe3a406cae90895 0x2184463894f03de 0x6fc56b41ef85d2)) (q (w 0x2eea40cc2b9056e 0x226a40ec30103ce 0x318438d4485890a 0x2442214c4290b5e) (w 0x214a2d7c26d0562 0x11dc265483b8dea 0x171c272852c8997 0x171c272868a8a5b)))) (q (q (w 0x1e243c8875d0702 0x15c3bd468b8f26 0x21262728af0908b 0x78242ac5650ed9) (w 0x1fc04c886591e6 0x153c5b9837d013e 0x1db448084fb013f 0x99c12185670aca)) (w 0x2002433c5bf0972 0x292cb630a4a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(2,1022603762376659779312469606455),(5,128657491853445),(6,486439342995562516),(7,14021056779272367808532),(9,128657491853459),(10,128657491853475),(11,1080952980809744496),(13,10920724715757725982725),(15,38387564191824984863481862),(18,55531914076165),(20,92370050875529),(22,12282306713),(23,100616656593016),(26,140203907596463),(27,9740061028098951421956),(28,25993897577256564964868112),(30,196819494387719),(31,206716709838904),(32,959351393294139539),(33,8781695123062290407526),(34,1144050659156738151),(36,1121466133787713623),(37,10330428905398617710597),(38,10330428913095131996180),(44,32040223973972566092587012),(45,720660063086321797),(46,77077581321112140490154087),(49,83572548509828),(50,92368641532036),(51,92369178402948),(52,777464730501241050458788831238),(57,6368991072266166685355649527758852),(58,13577380161131853250607),(59,406093601114304549934644789303),(60,1823983139865886726),(61,1072076023363446016220665643012),(64,4464598510128509411369),(65,11678236816),(67,16174686366),(69,1736788),(70,13577380161132188278793),(71,415996216099426105089445724292),(73,1932097569677254664),(74,136351723749416),(77,131403519107230),(78,999920078052008032),(79,596759038581929365039051759713),(84,999917878492004448),(85,130869245464505973024653331),(87,1693493106324742185),(95,1531274456545304581),(101,65289668897451092026204256),(108,17114325136),(109,465523892308108916353660922548709799100422),(111,68623484610772122622873478985722937348),(113,84022521422228299733729303),(114,10256777031044749778962),(115,10256777044239291965458),(123,76775681921121956176199783),(124,963870386419859607),(125,963870386419851410),(127,131949516423265),(128,27040947121674773629075971189352133175983135129612),(133,17047036030),(134,107606942240634408448729108),(135,72844274606351017906864224),(136,37726371503357715204032227153418223024574346346500),(137,10805747849),(142,12819292304),(151,1414164371814563866),(154,14093889002891697938487),(155,631421964218652825692427575392),(160,62641208086491853147315874918983401480),(163,84626873556996129510555656),(164,10330460438842279403528),(165,1414184712981143578),(166,1022577162761704023889407107099),(171,29319661174409645684678678),(172,963858841145106578),(174,72846340911942288244785248),(176,4722920492151513849892),(184,2039866),(188,84628386293598462681464849),(189,67076988002389),(191,95668317397088),(192,10805829728),(193,990910671720538193),(194,88520954880096),(195,10805780576),(196,10805715040),(198,1056826),(199,70377267994737),(200,4686017986905946644521),(201,7010587002410225672342),(202,100067035119783),(205,262470491963644306756775067654),(206,484618584733971073644040707380400500031492),(210,89464237146009569929142277),(213,14093884496545103855710),(217,544991085953736745),(219,125355601207443),(223,163424709428498568361369796612),(228,10846928735012546469922),(229,128107601895572),(232,92919941062758),(233,2576168109678292973379779710902322),(234,96218610196582),(235,202317723607081),(237,819750800968704162),(238,47189459995473967980527260616219557894),(239,819747502366670951),(240,819750800901554279),(243,12654930360857413599273),(247,1032472521535536170470050308102),(250,36876222436368906514292786),(251,11621998264971963416653),(252,959350843202666592),(255,262466260354309251631188934662),(259,2039934),(267,1878126949701427220),(268,5152328795644510462875233386553440),(276,14462751817976563679278),(282,115464000905005951034474543),(283,130872271239496347104510007),(284,886453927976544622506294968354),(286,130870278536229392593797158),(287,229256765022228),(288,136904500224153),(289,2039910),(290,454917443803521094),(291,10920981429183024668677),(292,131957435752551),(303,594280135450624512856340873236),(304,943358672613411962540236906576),(308,17046683768),(311,14499438109751106387972),(320,13208332666024256495639),(327,311992929976338370547667189790),(328,6752265023136336085139),(335,1058468522341154913),(338,6368991072266166685358398306828292),(340,11585104749882079698967),(347,14462819345579271913478),(361,89070240825411),(364,25692736069540179337207812),(366,108312768168068),(367,1753287),(375,1657395039200477225),(377,1117009816583422072),(378,84628238719637076710694920),(379,1053968221517553861),(380,129757741752453),(381,116561924366468),(382,125358017388676),(383,59489240908062784699889769356160589865),(385,572019281995743291),(386,1630311),(390,1026941675615387795),(395,8376937254810775489259575221567513),(396,767587507496667339448700518438),(397,36573400636111995608965140),(398,8892285521561193054304),(399,11879653534),(402,104465886920727),(403,4685981960860659884117),(404,120407396073604),(405,129203489095812),(407,8634067138275356352716),(411,180327222452294),(412,9408924976508204089440),(414,126941195970631135958433804),(415,122060287959190),(417,1117024664620957799),(420,125907840041101),(424,732891635532022648989645217815),(425,31133492715769044853112836),(426,1783450743219552262),(427,1783483732595408962),(428,93696215524046854884311065),(429,959350843336982624),(430,12987084350772745043985),(431,12101573075742717829188),(435,136904768659609),(436,18445188629502782599727253331441336326),(437,8854977648914158043160),(441,316951037030890312406325977113),(442,12396716473473078755344),(443,132505178579040),(444,114912723607648),(445,132505178087520),(446,114912656490593),(447,131955422757008),(451,15237474529527886176306),(453,446499651724760398250046744539388381962248),(457,2150158270166174160949852086804486),(458,463926290647687193),(467,990910679573102745),(469,8376952117346056291189497501507625),(471,1085497267938001065),(474,886458763938100011655152197673),(475,1751925545827958790),(477,119311441764448),(478,208915733094492),(480,136903762042976),(481,119311441272928),(483,136903762026592),(484,119311307055200),(486,136903761535072),(487,1117012018962530401),(488,977398781111894113),(490,1117012018962038881),(491,1117012018827821153),(494,17115778067269610577007001143332904966),(495,465527215438967893095715708209959012941849),(496,133711428365661822900557185030),(498,990910129817288800),(499,972895730971959392),(505,15237582615369187237947),(506,11953940565911115702281),(508,107606942218116409841958918),(512,995414827412619360),(519,121510733455456),(520,121510330736736),(521,14832795745),(522,121510666272865),(524,206716307120184),(529,1860040527677186098),(530,115464000905005953584685087),(532,316951037953380652223432163359),(533,12913153249393756520478),(534,13503584176538450182190),(535,122610245099616),(536,140202699612256),(537,122610244640864),(538,140202699579488),(539,122609976205408),(540,140202699120736),(541,1144036915530088606),(542,990910679572824196),(543,131957301846160),(544,10921017449733505187865),(546,9371999953267587006560),(548,25502417003),(550,316951037953272569682679283744),(551,1585337444088922129),(553,122610379333728),(554,25569468529),(555,122610378874976),(556,122610110832736),(557,122610110439520),(558,122609573568608),(559,121510599204960),(560,121510598811744),(561,121510061940832),(562,8892308039558390743136),(563,999920078052524128),(564,999920078052130912),(565,999920077515260000),(566,7822239234752128909369),(567,990910679237263456),(573,66526963523640),(577,1414200106143932451),(578,3800484189480474165256),(588,1144045712696664167),(589,1765436344710070278),(590,104465417224288),(595,1071984267951915110),(596,132506789388390),(597,128108473950310),(598,136905372803174),(599,132506788896870),(600,65289927142860925175013524),(605,1117024664621449319),(606,1121480427371659326),(607,8560320671284265689221),(608,1144045712696524903),(612,186922815889433),(613,1891573973084069947),(616,9150409302863153922145),(619,38690312182604646297616434),(620,124830999259680239759319065),(625,208915800137805),(633,140203907735654),(636,69825498636373),(640,36574064790963390083686441),(645,13503521126143666995246),(646,8121098332),(647,11437553315291949621270),(648,132507192090726),(650,8892393622246639665327),(651,1499238),(652,132507191599206),(654,140203772993638),(655,1805968741356404742),(656,1761382),(658,534854781218009700555769913480),(659,983098),(660,120960776315013),(662,1657391190910025776),(663,8188108885),(675,42207877493927386863481213422842724448),(677,262472306053458114634186244119),(687,1544801748974714930),(689,2089062),(692,139646433435745),(695,9372067518258188230759),(696,1085497267937640550),(698,197370525352021),(705,229254013558809),(712,14093889002891899527230),(716,11342733460),(725,8227792849060059824184),(727,1414200105942573098),(728,519972726879272352142463111992895160434694),(736,11437233557518174822419),(737,8597173650677491343508),(738,8634107662974078713958),(744,1751958535203815490),(745,14499438098204019703812),(746,119988322720105807885680644),(747,14647012050793696116740),(748,14794586003383372529668),(749,1806001730732261442),(750,229253878980613),(751,15089733908562725355524),(752,1841997538375368710),(753,11678261401),(754,65287639426802823352459300),(755,2892119),(756,1837526928123854914),(757,3481897),(758,3800484190580992426004),(759,1769972933713297474),(760,3547417),(762,3252489),(763,70617326606920238280846616931952951300),(764,572012684523511849),(765,262470491963644309505084358662),(766,128452353245149422426816524),(767,14610105065593773359110),(768,14757800630218742456338),(769,886458763938100008356550066198),(770,103669890460897385476931610),(771,990910129816895584),(774,3350807),(775,84628386433218299480449044),(777,2892057),(778,3514649),(779,1711438235333173349),(780,3416349),(781,3547421),(782,124826092376219787239112763),(783,206716306530329),(784,69288483989303842086325393608170061828),(785,1896082519909613618),(787,881445348232044705090231123972),(788,1612345298024652847),(789,3350823),(792,19932323896),(794,3547433),(795,4722915977552743178252),(796,3547437),(797,1117021365079736440),(798,314454603700608953585051533320),(800,3449143),(803,6288279868767549849566289473118233),(805,3383611),(806,3416379),(808,3547451),(810,3350847),(811,120960776315042),(812,32039744327097051387052036),(814,1004421475435012249),(816,3984951637365066612804),(817,3449161),(818,3481929),(819,3514697),(820,125905424031891),(821,108312969625746),(822,277332120402588647808542720046),(823,32040260867452464355491846),(824,10920724719606218039301),(825,3481959),(826,30529029805961730265759748),(827,3481969),(828,3514711),(831,549505682576867384),(832,1144003375592931454),(834,104465417142409),(835,3449173),(837,74962256217125078851821608),(838,3383639),(840,1085495064887869604),(842,1585337444088807449),(844,1062977070777999572),(845,945881098808424029541009678391),(846,118479416078985396119216134),(848,977398227396411513),(850,19949305350158516645675017),(851,572019282465882160),(852,3514721),(853,819744202422255670),(855,1116981777828708472),(856,2150187987981889525463080228667396),(858,8892384613399527071949),(859,3449189),(860,104465417052256),(863,3383655),(865,3449191),(866,729666712316706840),(868,68916630774187324316008569),(869,222852179097177081185350844422),(870,572023680378044472),(871,67078330392677),(873,122610379292876),(874,1121528262905692183),(875,136905372631124),(876,311994743918519630106273644550),(878,544979540074897433),(879,16711164001),(880,24764219513),(881,1049464614775734312),(882,15237474523479162535958),(884,186922681532436),(885,70376932450389),(886,51510526041093617223694470906944626692),(887,11437247068867953811497),(888,10920927385987966115848),(889,16711983273),(892,14093884496545103855678),(893,1044961021859758212),(897,126043651735953664402825252),(898,10920724723454508818440),(900,70376865235036),(901,972894628239057046),(906,3383679),(907,77073485576417041732526105),(911,1724935288440676390),(915,8523817052),(917,562185021781502156762055163576728391442457),(919,8523817061),(921,70376865177641),(922,311994743918519654298616873006),(923,136905304703030),(924,1080995318114664551),(925,18611443526168030075794052166996590598),(926,999917878290677856),(927,89464310932993561550159897),(929,574463724540408509378176524391),(930,262470491963644302907209203716),(931,1062975417483559014),(933,1080995317913362535),(934,84628017358708192061841416),(935,1121528263913177256),(937,93696436884974090198638617),(939,13577380161132188532753),(941,136347495350312),(946,52174774864004437486433490827676270596),(947,224307687669826),(948,9408384469777470906393),(951,1148550412103983200),(953,8523817057),(960,70376865275963),(961,2048763550285893000700360017477638),(962,8634071639123921993782),(965,4827797863493787298636242756108390),(967,4464494916890578583572),(973,72846340920951686522781792),(974,6494042136800291520614),(975,69826572509225),(978,574473397386036661733668585604),(980,8892375574860163776614),(985,990906277969002591),(986,16710934613),(987,119311307415716),(988,827477),(990,13577380161132188934161),(992,1697996706086371413),(994,52174774963043872127941037995356897284),(996,2271904729128637598319290947584043),(997,72543740522150556469428320),(998,628911625031406149845175746576),(1000,1531274456545304595),(1001,10478164997470484111379),(1002,1351139264590807057),(1004,8377167544905055431580227796926519),(1005,70376865235029),(1006,10920724719606218129433),(1008,314468810091802614296410963974),(1010,1612345298226036774),(1012,115457138711704186299146302),(1013,8892375604550266691748),(1014,56494339984083571381864900186630832132),(1015,8892375593001568485472),(1016,229255422844948),(1017,125358822826137),(1018,8006571527915635900440),(1019,38386973832960382815485977),(1020,70377267994709),(1021,93696436957031684169343001),(1022,66528037478459),(1023,463926293130862633),(1025,31132127517084458569465881),(1026,55313079185875834430537815),(1027,130307833233629),(1028,100609542119447),(1029,72844828112264266087604286),(1030,4722915975356807348304),(1032,186922681647172),(1036,3456788380182051319373970375968583368340193284),(1038,38387195256960554982088745),(1042,115464000905005951034474527),(1043,1860040527677186103),(1044,132502493880422),(1045,4722852905718221520922),(1046,8892330561403274535008),(1047,100616455315603),(1051,1031440874243145830),(1052,11678261344),(1053,1855553423341445161),(1057,12987084350772744921120),(1058,819747494782246921),(1059,963875335832797335),(1060,576522880885063721),(1061,4722915988551886102569),(1062,1044935730609332376),(1063,3121529),(1064,69827109421112),(1065,1693423836756107305),(1066,136899398909976),(1067,208915800096827),(1068,8892330561406831796320),(1069,15772393684),(1070,1067478470845169868),(1071,262466260354309245034119086084),(1072,3416405),(1073,3481957),(1074,574459190847246546381508247655),(1075,75264524362846102562283544),(1077,3383607),(1078,8121098299),(1079,3088695),(1080,226507515945001),(1081,3416445),(1083,1085493416090214536),(1084,1585337444088922144),(1085,453124744690694835654495821862),(1086,732933349856151993006428594214),(1087,1860053722890649650),(1088,208915799908411),(1089,990910679572750483),(1090,10330721639374396792852),(1091,767588113398612389028732264498),(1092,104464947347614),(1094,3449175),(1097,106390195064580722184085536),(1098,36573216056065324910788633),(1100,3449209),(1103,25233924209),(1104,14295531653),(1105,576527829023047712),(1106,68916741675361135945261204),(1112,4464607518427410006054),(1113,136904567357609),(1114,1085498367650955433),(1116,756693258352721960),(1118,4464526444837890097172),(1120,117108324352147),(1121,1531277205324726292),(1123,3416421),(1124,4722938502151641276457),(1126,100617059377302),(1129,3800484193329771855908),(1130,115457138711704185225273406),(1132,1603338098971418660),(1133,6494042136800291741832),(1134,209463878131753),(1136,208915799965755),(1137,3984960646214058680358),(1139,208915800252517),(1141,1531274456680013844),(1149,4685981960860055593015),(1150,93469495549991),(1151,15369314452),(1152,4722938500502373802071),(1155,208915799965747),(1158,1076487866035806344),(1159,34894779011851728526658842801992958729246810325022),(1160,11585127269531094761514),(1161,180324605132817),(1162,208915800252524),(1165,1603340847884836900),(1166,1031443076219084933),(1167,1085496718383685828),(1169,1044961021926908037),(1170,1031445275444158669),(1173,104464947290257),(1174,89464310932993561550159880),(1176,229256765153321),(1177,210565067653212),(1178,93695551328666912121307177),(1180,206716306989112),(1182,1878060425020145700),(1183,3088665),(1185,1085497268139327657),(1187,10330428905398617710612),(1190,3800484194429417725972),(1192,572019281996062768),(1193,1603340847750488100),(1194,2576128491667288936085706539925510),(1195,1603340847884836949),(1197,20871847992),(1202,1612345298024849446),(1203,1121522214451355812),(1204,93694961032856553415655449),(1205,4722875449007340650544),(1206,4722915984153370034224),(1207,4722915972607424217108),(1208,4501491993328126410772),(1212,116559172534421),(1213,3984951637365536497684),(1214,1715930838434856996),(1215,486444291267649572),(1217,208915800211553),(1218,208915800006715),(1221,84626873656072022442270728),(1222,84628017358724685071810568),(1224,1540284404982276166),(1226,132503903215776),(1227,576527830633644088),(1228,69827109290040),(1229,16107995245),(1230,1540278907021344790),(1231,62870636635070971071570060),(1232,576527280005414968),(1235,115457138711690440658608183),(1237,1053962173935091798),(1239,824246703007883400),(1243,4464598511229094789156),(1244,208915800252508),(1245,14093889002892771680311),(1247,139650796011665),(1248,7140254970161464508744845044105285),(1250,2150175607069896720337866078683142),(1251,549505682241191992),(1253,1085498366912733360),(1254,576527830633775196),(1256,13209409044479757443110),(1257,139654083911801),(1259,716157013416116371),(1262,1053962173263822902),(1268,13208364209366676987945),(1269,13208440776058035019814),(1270,963857191877664917),(1272,1603340847750594601),(1273,68915486796802436274397209),(1277,14093889002889348898839),(1278,115457138711704186299146334),(1279,1053962173263708200),(1280,34894779011851728546941248778129192442921580888070),(1281,227057338966066),(1283,7748573753707249881307815738548244),(1285,1531270608053706772),(1286,10920981429183024775176),(1287,11585104751532957909039),(1288,10920724719606218145817),(1289,1860086709849972795),(1292,1603340847750127651),(1293,1612420069446180962),(1294,10330428905398147907601),(1295,10920724715757591732232),(1300,10920724719606218121224),(1301,10920724723454978629667),(1303,186923151433795),(1306,1715922041267961924),(1307,115457138711704186299179070),(1308,1715922041267847188),(1310,186923084324932),(1311,576527280005144632),(1312,118761551372435),(1313,93695551328666912121233430),(1314,70376865046587),(1316,572023679639789624),(1321,277332120402588647808542720049),(1322,10920972421984172711972),(1326,2810167),(1327,576527830096674857),(1328,549498534945849429),(1329,195719848542249),(1332,572023679908012088),(1334,195719982784553),(1335,4722915984153504423972),(1336,576527829291515945),(1337,1612420065151172678),(1338,25502416987),(1339,4169428086949073575977),(1340,1720444883154165822),(1342,1026941675816788172),(1345,3456732573873734306121345474368300143268118532),(1346,4501491996627131056178),(1347,12214820918),(1348,197369250226217),(1349,11342610565),(1350,125358822826132),(1352,11342651525),(1353,549495786166779945),(1355,1144036915530088609),(1359,3468402264857574424596),(1360,27985436769),(1361,1612349146651181143),(1362,1062977070777925836),(1363,4722938490605561069636),(1364,8376952117345392167856703013314601),(1369,7969880733091825352837),(1370,15237506057473788264470),(1373,1603340847750594637),(1374,227061365989443),(1380,65289890285396626838331528),(1383,14295531673),(1388,1477237308465479688),(1391,1585337444088922137),(1392,6087970510668611002406),(1393,13577375657532561612897),(1397,576527828351885332),(1399,208915733028972),(1402,549498534006267929),(1403,8053514291),(1404,105015105847459),(1406,1085496718383685796),(1409,6288235297787831907632744384102418),(1411,136905372663977),(1413,7969750132551123648656),(1415,11437553315291882373142),(1416,186922815889428),(1418,208922511147100),(1419,70124191552762044587573385),(1420,136905372278936),(1425,549494685715570713),(1428,115457138711699237825372215),(1430,8707894648615839498372),(1431,8892375593004522053808),(1434,4722852928261028847701),(1435,65289853238768496546717794),(1439,62129185759257),(1440,302088503152122024917348048946),(1444,11006976133),(1445,1612345298226176038),(1446,1531279405153427481),(1448,572019281996030039),(1449,8560050449808729768068),(1451,1860047126156468246),(1452,519972726879294641713184756069171007684674),(1453,7584096281),(1454,7969750128702631608452),(1455,25502294113),(1460,463918594066292761),(1461,465527381592427747897075036471949531414534),(1462,9408924974310053511344),(1463,549505682241232981),(1465,1085498367650930864),(1466,11437553315291949621286),(1467,1603343596529418276),(1469,1117024664285020269),(1470,1031424381300129846),(1473,2580791),(1474,170982649045048),(1476,11437233557518174855187),(1478,132506520461478),(1482,208915800137787),(1484,69827109331000),(1485,8523817068),(1487,1053962173263577112),(1489,9187478466035421749398),(1490,1540287703718486098),(1491,53198971810228305814225028),(1492,9150670558377631498360),(1493,1026939476591673481),(1494,180333933264904),(1497,118761551372436),(1498,1116985627394588792),(1499,1116981778298609784),(1500,14647012050794166001670),(1503,8006850782430895980628),(1510,1540278906014310419),(1512,70376932450396),(1513,12618144956902162350102),(1517,1026939476591812756),(1519,207262640013320),(1520,13208332683068834242601),(1521,125905155538984),(1524,4722915988551886102553),(1525,1117018612743422072),(1527,10256772556582583205911),(1528,231451895824401),(1529,2576106208746360393272029276889094),(1530,4722915977555696328740),(1532,11007107219),(1534,1144003376062832766),(1536,1080956830375624816),(1537,129757943210147),(1541,1540287703718486101),(1542,196819964190787),(1543,1080989815724458096),(1546,1085498367919587377),(1547,1121522212639391896),(1548,12281905254),(1550,15369183365),(1551,959355791273533464),(1552,68916741670833345115881609),(1554,855784546259722390),(1555,1080981019430133872),(1557,1612350796187099206),(1563,1117009816449097848),(1566,1860043274912604195),(1568,1540353678241357894),(1569,8892375604549595537584),(1574,1715930838434611236),(1576,125352916492380),(1578,529893349174646373061598748805),(1579,8188272737),(1580,15906668763),(1581,11068532865424234455076),(1587,208915800137820),(1588,549494686453825577),(1591,572012684523528254),(1596,8120967227),(1597,70376865103931),(1598,206716306645033),(1599,10478164978777981067276),(1600,125731495252644226545369113),(1601,69827109232696),(1602,14295531667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446299 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a400caf712d1 0x21a6288852105be 0x21d65d4849105ee 0x15442358433010d) (w 0x13a42d044338fde 0x2e0c151488b8b0e 0x161c13682b10a1e 0x5d421088a2911f)) (q (w 0x31ba448c5870b7e 0x1b5c40948978562 0xc4c1fa830e9137 0x5de0bb85e087eb) (w 0x1fca44ec5bb18f5 0x8cc29548a38786 0x148441045338a66 0x9743ab48a78486))) (q (q (w 0x157e2af83ac8eaf 0x1402122c3630489 0x2a244f44501852e 0xa5c2a989969153) (w 0x22ae2e48501080a 0x17ea456c55318ad 0xc240f8823104b2 0x182458180a50f1e)) (q (w 0x18d41fb84070bde 0x70c14481510e02 0x15fc37a886b126a 0x2a0a052c301052e) (w 0x2941c8801b0b82 0x1bd443581c30602 0x1bdc43087010c6a 0x1c943b182970afe)))) (q (q (q (w 0x156c23b84790ab2 0x1de420d81aa8037 0x1db43fa856b05fe 0x1294455801b0602) (w 0x154c43586bf0e2a 0xa5c2bf85010dea 0xa5c318401b8386 0x18d414b8350814b)) (q (w 0x21ac35f8603181a 0x70c14b86f50e02 0x6e14b857f0036 0x2e120d5c5e305a1) (w 0x1afc41d4231852e 0x8c414b83b505ff 0x29443e876e8463 0xb443dd81911046))) (q (q (w 0x1afc1da82ab030e 0x22ac438886b052e 0x206a052c1c30036 0x22c440f80a51152) (w 0x2832052c2970386 0xa5c20c87010c6a 0x14c20c8c1c3014a 0x129412d85c70616)) (q (w 0x1bd435f86fd0cee 0x6440e182970832 0x1bf42bd40a5814a 0x4820c8c2970bd6) (w 0x2c2a056c11f015a 0xaac4df8a4301a6 0x61c0f1827b0d72 0x21c0788b0a8617))))) (q (q (q (q (w 0xf0c0f1830b04d6 0xa5c4e9830b830e 0xed605288ab0036 0x47c06982ff0c05) (w 0xb4412981f1008e 0xed411881910556 0x2941e181c3052e 0x256c00d88ab030e)) (q (w 0x6e052856b052e 0x1684110821f03d5 0x193443985eb0542 0x70c49a863f0c86) (w 0x17a2052c58d04da 0x47e1c18bef0c1a 0x167c262840d0e69 0x6462c68a750b3a))) (q (q (w 0x642118c2590db1 0x1bbc37b8873172a 0x284c0e1886b16ea 0x6c13d858d0dea) (w 0x96c1184191852e 0xb5c16d84a28463 0xa5c0c8858085ff 0xe0e0d6866a8323)) (q (w 0x28da1dacab316b9 0x72425243f78b1e 0x131616e83a28833 0x1b440468ad90859) (w 0x23629585ef0bf6 0x216042817d0961 0x8560e68215032d 0xd06234834106fd)))) (q (q (q (w 0x309a216c3cd0152 0x30044188b4b11fa 0x90c52088b31766 0x16bc53c820d078e) (w 0x190432686730e36 0x159440f863f0c86 0x7dc32c45018562 0xa84274802503a6)) (q (w 0x30046138197041a 0x2d040e284711766 0x22441e382431482 0x2c3c0dc8c171062) (w 0xdac25e850112d2 0x15dc3a882b10b26 0x226c2b2881f0daa 0xec20fbc20704da))) (q (q (w 0x2d41c480ab0d2e 0x1cda055c275024e 0x7de2bb852703ee 0x1a24431899b12ad) (w 0x11f40fb8243169a 0x244c39d830e84eb 0x199427383b1093e 0x1a244bd868d0d7e)) (q (w 0x253418082e90d06 0x207c1c088eb04be 0x11c420582750aca 0x2f41c6875108fa) (w 0x20c212fc1f70486 0x108a12fc25f0de6 0x1afc29383b10502 0xba41c786830d1a)))))) (q (q (q (q (q (w 0x20c41c0830108e2 0x90c2b286f3103e 0x1dd42bb802f0f56 0xbe0fb825f0816) (w 0x7de1dd843508d1 0x274a12fc9d30dd5 0xbc41e82758ada 0x1f0c017883d148a)) (q (w 0xbc63c883c86d7 0xdac3d544238f86 0x97c41e436b9026 0x1adc1fc425f805e) (w 0x13a42d0870d0d0e 0x7ec60143f98816 0x19a454886b9002e 0x1da44b8877509aa))) (q (q (w 0x102c2b5881f0702 0x20f40d882790166 0x283c36c4501805e 0x1a0c25284770c96) (w 0x23ac180896501c2 0xa3444383c3103e 0x25e410b863f0d82 0x17404481e103fa)) (q (w 0x140415580d9058a 0x20c40d882790166 0x1f7c3a881b907f2 0x9b4017883d04f6) (w 0x1f0c2c685a506d6 0x1dd202ec8130816 0x2cc03088bd0532 0x20f40d882790406)))) (q (q (q (w 0x11c454243f9805e 0xe041fc88311336 0x15ac40f43f98816 0x204c06c82cb07f2) (w 0xc6e05e831a87f3 0x10e4191885b0f95 0x1ae4495831f026e 0x207c18d8775030e)) (q (w 0x20f402e83f90ad6 0x16341b5826d005e 0x176409840b0f86 0xa6426483170d05) (w 0x1f0c63c805c826f 0x204a02ec02f107a 0x1f0c41f859304be 0x5dc228405d80ba))) (q (q (w 0x131c28583690db6 0x16bc11a88251376 0x192c38a83f30d52 0xffc13687070e22) (w 0x97e297883082ef 0x97a18bc81311fe 0x32400b81d1106e 0x1f0c2c683170186)) (q (w 0x1ba200bc05d1026 0x15fc17486f710c2 0x20c405e802f107a 0x5c3ba82991026) (w 0x30e017883d06d6 0x102c12fca390b41 0x125426a82e10b1a 0x30c0d887470dc6))))) (q (q (q (q (w 0x78c00b8775017a 0x5e02e88130f86 0xfa02ec3c308d1 0x125a061c2370e02) (w 0xe641cd846b087e 0x2a4208837e862f 0x99421c831708d2 0x236a18bc2d1063e)) (q (w 0xda616788390226 0xda418b82ab00ed 0x1dd414c80c3107e 0xbc41e8c27019a) (w 0x6c43e180170b1a 0x231c381407791fe 0x1dd414c857f0dee 0x20f413c81990d92))) (q (q (w 0x20c43e1858d005e 0x30e00b80771336 0x207c18bc7170ac5 0x21cc2d083f103ee) (w 0x16341b4857f0dee 0x20fc13b8c271336 0x3343ba829914d2 0x5c03b88310186)) (q (w 0x1de017883d0f86 0x8e41808573103d 0x1bd435f818b0ab6 0xfec3b3862b0a2e) (w 0x78c2c98bd10fbe 0x15e437b8873122a 0x20f44e9883f0f86 0x1eac2b68c27005e)))) (q (q (q (w 0x40a061c01700ee 0x49c099805301ce 0xa9c2fd81c910f6 0x30c41282351222) (w 0x65c306862b041a 0x245422487670a2e 0x192c38a85f110e6 0x1c0437b83fb081a)) (q (w 0x73c2bc8bd10dea 0x309c13b89d30316 0x2cc2b6883f0b26 0x1f0c0f187df0ea2) (w 0x1dd4017883d002e 0x5e03b87ab005a 0x20f447f872f1061 0x15b441f8017005e))) (q (q (w 0x5e21180770f56 0x1c0437b85dd00f5 0x5c3c8829b0fbe 0x1e4414d857f017a) (w 0x262a017c813002e 0x20641454053816e 0x20203bc179037e 0x5c3c888311336)) (q (w 0x7c4111859c8103 0x2de02b829b0882 0x9542eb814906a9 0x1c140d08a4304b2) (w 0x15c39f83511422 0x18d42f880c38386 0x1bd44358b890e02 0x39e14d81c30afe))))))) (q (q (q (q (q (q (w 0x187c37b8275047d 0x1eac05e80170f22 0x287a017c813005e 0x31f43d5405180a2) (w 0x1e442bc89d30ada 0x28c3524103802e 0x88410f8c0f03e6 0xa8c1538497055e)) (q (w 0x6ec3f6885f05c2 0x5c3c887df0ea2 0x125a0a4c26d09aa 0x1ae4170825315c2) (w 0x54408f82ab071e 0x17740a48289050a 0x2184325886b0fbe 0x5c3c8829709aa))) (q (q (w 0x1eac3ba87c304da 0x274c26e84ed0ada 0x102c2c688810b42 0x1eaa08fc8730f86) (w 0x239a040c56d0102 0x20c4040883f13a6 0x1c0431a86f5023e 0x3fc08186f710e6)) (q (w 0x220442788528103 0x204c017808081ff 0xb8c32587c4805f 0x2a9c26b80230e0e) (w 0x102c2c3896f0b3e 0x302c2d384a48103 0x40e180868d0d7e 0x34c327888d0761)))) (q (q (q (w 0xb8c26e811b0f8a 0xe3c2d080b30046 0x40c341870711d6 0xc0413682b10102) (w 0x90c0e1840b0a4e 0x1f7c3a883cd030e 0x20fc2c380170f22 0x20f42b2881f0702)) (q (w 0x143c2c1863e8103 0x159440f80dd107e 0x149c00b8791052a 0x20f440980810eea) (w 0xbc41e8737005e 0x47e2b3883c8103 0xbc41e85610101 0x188433c89908103))) (q (q (w 0x26420a4c6c10d8e 0xd4c42f841d0c0a 0x13740a484a308f2 0xbc2b0883c8293) (w 0x34c5d187748317 0x70c182828d0ff6 0x1e443ef875102ee 0x21ac158826d002e)) (q (w 0x1c1c38a81350836 0x5dc27c881e82ef 0x1eac29385bf130a 0x2040c5883f023e) (w 0x47e017883d1026 0xe7a0bbc1b717f1 0x18f20c5c3470696 0x6720ddc29501ba))))) (q (q (q (q (w 0x2f3443088c7009e 0x1b0424281e709ce 0x2f8418088e30bda 0x307a0cec2e90386) (w 0x184c30741cf819a 0x28ba0f3c1751126 0xe420fbca030d06 0x225210fc3850172)) (q (w 0xc32442218532 0x8e625a8afc8007 0xb4211fc0170f21 0x21cc4c140f781ee) (w 0x180213ac0af0dee 0x5242d040a7814e 0x37c3418707043e 0x82206fc2e305d6))) (q (q (w 0x110c469414990ca 0xe0460583cd061e 0x1a3417483010bca 0x236435d86670d66) (w 0xda62eb85fe854f 0xa9a1b5c2dd0929 0x27cc3b843f98346 0x12e43c643ff9036)) (q (w 0x1a3406d44238966 0x7140de877a81b7 0x207412087a0838b 0x159c2b287a70f46) (w 0x9cc2fb4241840e 0x25342af80210d26 0x108418082a71816 0x226c3d182e90702)))) (q (q (q (w 0x11c458383cb078a 0x1ebc3d3877b0b26 0x148c12085270ace 0x90c07e85610aee) (w 0x151432e80a88043 0x2c2a120c187010e 0xb22139c07d02c6 0x9cc2b0807f0ace)) (q (w 0x2c1c2c282410d72 0xa9e01083cd030e 0x1dec2b283f90f45 0x12f4153811d0f4e) (w 0x12b412086b90556 0x841e68b070b0a 0x19405640218a46 0x159407d40ad800e))) (q (q (w 0x8413d8b0b015a 0x90435c818704e6 0x1ae44df83cd0b0a 0x9ec2b085850482) (w 0x12f2153c3cd0042 0x81c15885bf166a 0x84121852309d2 0xfe62bb8527054e)) (q (w 0x12f427c85651035 0x148c1fc88350562 0x149c15380210ac2 0x27c12142a78aee) (w 0x12e4010827b049e 0xa9c58383cd04ce 0x1ea4486809e87f3 0x9ec1fc82d1022e)))))) (q (q (q (q (q (w 0xf3413384b90042 0x2dca08bc2a7160e 0x1841be83230932 0x178c133814901ee) (w 0x45c12183cd0356 0xa9c25c8b0704ce 0x862b0802104f6 0x26ac209869b02e1)) (q (w 0x192c38a84f90f46 0x161c1fe859b0e0e 0x1594291889b0b7e 0x2a9427784d5040e) (w 0x16141e6856f06ce 0x8425982430ace 0x2c643c640218ac2 0x11942a840f78042))) (q (q (w 0x6ae2c3852e822f 0x1e342b2856707fd 0x12cc25c84ad0f6a 0xa5406142a78042) (w 0x184431787410f46 0x2bd40fb83850c7e 0x135400689710fe2 0x841ff856f154a)) (q (w 0x90c1c682070b0e 0x3620585610ace 0x2a943c484d515e9 0x3407b86f30ade) (w 0xe3410385870ac2 0xa9c12185850782 0x2c5c104400d817a 0x161c297800c81ef)))) (q (q (q (w 0x2a5c237400d840e 0xbf4190837710b2 0x19ba0fbc39f0a52 0x11fc0e284270712) (w 0x1adc3f283b30762 0xc0406e868d0d7e 0x1e24383870d0986 0x222c3bd89ff0e52)) (q (w 0x11c42c384e91526 0x2c1c2b38243040e 0x7dc208840f07e2 0x15941e385850966) (w 0x71600686d70ac2 0x12cc0e283ff0845 0xf1c12185670b0a 0x8400686d70aca))) (q (q (w 0x1e8c31a873e801b 0x16fc48388910e26 0x18b44358318838b 0x1a8a104c1c30e7e) (w 0x141c1b1836f01b6 0x240440688930a12 0x1cb43d187990842 0x82206dc5bf0b0e)) (q (w 0x7160ba80db038a 0x712104c7b70929 0x36c10482950332 0x16141e8820702ea) (w 0x101400680210966 0x1594006802107fe 0x224c2f38bd281b7 0x1dec3c4830101ba))))) (q (q (q (q (w 0x1bcc448881a838b 0x15940ba8405038a 0x81c00685bf01b6 0x27a06dc2430ace) (w 0x12e4133856714e6 0x224c2288789060e 0x11c4103800d0b7e 0x5d42b280db0486)) (q (w 0x1adc3548a6d08fe 0x1c1c38687110d7e 0x342df85870b36 0x13a41218471040e) (w 0x36006840501b6 0x161c379852f0ee1 0x219c58383c71136 0x148c0068021040e))) (q (q (w 0x7162b3875e81b7 0x6763b18725033a 0x17ea153c6831021 0x1424203870d17e2) (w 0x2a9c48a80e108ee 0x40c37284a3094a 0xa9c18083810d7e 0x70c1c087630e4a)) (q (w 0xd4c2ba84a2854f 0x6d40d686c50146 0xb8417182eb092a 0x13bc5cf83d9054e) (w 0x15bc0e18aa509aa 0x1dc425985670ebe 0xe341218301033a 0x1db439282070b0e)))) (q (q (q (w 0x8406d875d0ac2 0xfc4634419d801a 0x12cc3b881f708e2 0x1dac1e382430b0a) (w 0x81c2c38561033a 0x3401080db0eba 0x1c7c4d38170833b 0x36c3ae84210386)) (q (w 0x343b6819d0b7e 0x90c0e282070042 0x362b28021001a 0x1272010c5e10ecd) (w 0x36e13384b5109a 0x251a0b8c3771885 0x1c042f8829b017a 0x1e5400688410c3e))) (q (q (w 0x22120cec8170216 0x27c40258675016a 0x9e20e2c29b0eb2 0x221405983a5091e) (w 0x10341fd81c5106a 0x67426a85a107e2 0x1bdc43988c70be2 0x42c3ca861f0e02)) (q (w 0x45a0fbc00d1082 0x1f741d28253091a 0xbe40cc81ad087a 0x208c06e87af04f2) (w 0x42c3ca829b0c0e 0x1f32153c00d1082 0x1443ee82a904aa 0x1f9c3ac819b0e8a)))))))) (q (q (q (q (q (q (q (w 0x89c3ee42a98536 0xaa4094813f044a 0x11142d084c309da 0x2cc05a82a707e2) (w 0x15c442804b0212 0x1bd4325819d0536 0x21cc31a861b0be2 0x1e5430f87010dee)) (q (w 0x7dc00688410216 0xfec0e2419d8b1a 0x20d427485a1081a 0x1c042f8858d033a) (w 0x187c37b8873118e 0x42c3ca800d1082 0x2d4082419d8f8e 0x1bfc057410581ae))) (q (q (w 0x210408587950c2a 0x6643ee41c5801a 0x34420829b0ae2 0x1f7405a819a83ef) (w 0x7143ac829b110a 0x1f9c53a87010c6a 0x1aa434a83330892 0x21cc2e485a30dfe)) (q (w 0x1e5430f86f7080a 0x67400688410216 0x1f340a7813e838b 0x71412c8255044a) (w 0x29d422485a30666 0x1724202869515be 0x21cc380861b033a 0x187c37f86a90dee)))) (q (q (q (w 0x42c3ca800d1082 0x7dc2888c14827f 0x187c38086350952 0x53e277800d1082) (w 0x247c0cc82e10715 0x15c277829b0fd6 0x117c050811c833b 0x1ebc06383a305a2)) (q (w 0x1cfc03780670d02 0x6640da81ad091a 0x1044085879501fa 0x125c1ce8278838b) (w 0xa6c0b581c503ef 0x11140ce814f09de 0x18d437f8667081e 0x42c3ca861f0e02))) (q (q (w 0x53e0068841027e 0x94c0f9819903ed 0x11142778057029e 0x187c38086350536) (w 0x34420810b0f2a 0x6760488374829f 0xd543d781c10a2d 0x28a42eb81f1037e)) (q (w 0x1f9c31a810b0f2a 0x1ec01c41bf8eb2 0x17c402b810704aa 0x5cc26480bd037e) (w 0xa6c09f87e702da 0x218405f87d10e02 0x1e5402b861f0dee 0xe600688410216))))) (q (q (q (q (w 0x53e1f8814f102e 0x11ac043843707a5 0x102c01c41c588de 0x7de1708bac8073) (w 0x8961dd83e508de 0xc5404881410f8d 0x41c05983a505c2 0x199c112882301ba)) (q (w 0x15c38086ff0be2 0x1f9c08587950c3e 0x205c0a7813f02d6 0x3442082990072) (w 0x4bc10987cc8123 0x1d9c2d08133081a 0xdec235843b07b2 0x1f1c160811d0b1a))) (q (q (w 0x178432982bd05a2 0x1d64129825500f2 0x1e63d7816b0fce 0x6fa097c0b50e99) (w 0x192c04880790ce2 0x1bdc43986350dea 0x208c097817302da 0x53c37f8667044a)) (q (w 0x1c042f8813f02d6 0x205c14d80570c3e 0xe600688410072 0x36c08e82190a2d) (w 0x1ebc01c879504ce 0x7ba01cc0fd0122 0x20d43f387590816 0x42c3ca861f0dee)))) (q (q (q (w 0x24600688410072 0x4e409881a30201 0x186c3f380dd020e 0x17c409781730c6a) (w 0x1e603c86f081b7 0x37406d813b020d 0x15c112882300f2 0x5b40b98091102e)) (q (w 0x192c41a829b02d6 0x1c0431a85f10dea 0x1bfc33386f710e6 0xe408587950c3e) (w 0x1e60068841027e 0x2460d184e91279 0x1e5430f86f7106a 0x3442080390216))) (q (q (w 0x4fc0ba807907e2 0x137c4be861680f3 0x1bec004874281b7 0x159c45983c712ce) (w 0x2322080c4b70486 0x14c06141338b7a 0x320a029c057052a 0xaac24e40c38532)) (q (w 0x161c27d85190df2 0x32402f81208273 0x4fe5ca87c68277 0x1eca0a0c7c1015d) (w 0x12a424c8c0b10b6 0xdec0c981170a9a 0x46c032807f04d6 0x15cc4d780eb1046)))))) (q (q (q (q (q (w 0xe345fe868104f2 0x1e43bc8c1d030e 0x9e40598216822f 0x135441a8117035a) (w 0x163420585a10122 0x5044e985c90f8e 0x1bd437b868d10e6 0x1fca08bc1e3015e)) (q (w 0x172413a41418792 0x1de453185530282 0x1bdc463883500f2 0x9a40858795015e) (w 0x53c4e98930829f 0x1e5405786f7106a 0x1eba0a7c2690216 0x53c40b81170366))) (q (q (w 0x9a40858795106a 0x5ce2b48268829f 0xfc406683c90741 0x21cc44088e1102e) (w 0x42c3ca80af0dee 0x151a0c9c17304d2 0x2b4023892d06f6 0x1c0431a83c903f2)) (q (w 0xa5c0578173030e 0x64c4e9810b0f2a 0x1a040cc82690f8e 0x6ce0a781b5035a) (w 0xe5c1298a2b0221 0xb840b885dd147a 0x1d642548491154a 0x1bd40a7847d0fce)))) (q (q (q (w 0x5cc43087010c6a 0x137427684d5052e 0x21cc40b840b0b42 0x42c3ca80af0dee) (w 0xabc118411184d2 0x70c00d80a503d6 0x102c2d084dd0222 0x1d640cc81b3102e)) (q (w 0x21cc2c687010c6a 0xa5c377826d0dee 0x1e5405786f510d6 0x1f1c0c989d30216) (w 0x208a0d9c27904d2 0x205c0888b110616 0x274c0d980b3019a 0x21ac14b826d0326))) (q (q (w 0x16340b988610dea 0x1e5405786f70f8e 0xe0a088c2690216 0xd6c1d1827901d6) (w 0x45c40b80cd0792 0x42c3ca81110f5e 0x4460b9814f04d2 0x2bc37b8873027d)) (q (w 0x274c41f810b0f2a 0x9a4088877900f2 0x2be1b6884880f3 0x42e387867715c5) (w 0x161404580cd0395 0x204c0248bbe8223 0x4441e583c5079a 0x12603c8577001a))))) (q (q (q (q (w 0x47a088c4e5064d 0x444024838d001a 0x45e121804900f2 0x2a403e80991591) (w 0x15942b3800d085a 0x24cc4fe413f830e 0x16f42c3813f0836 0x4fe024840b00f2)) (q (w 0x4fa0a7c0610a49 0x3408f8243022e 0x90a08bc049071a 0x45c1e6811f0222) (w 0x1241c6800d00f2 0x7e00f85268093 0x1e2088c3fd17e9 0x2f8c13c41178ac6))) (q (q (w 0x5ce2b08048827f 0x1c3434384c90eba 0x1e24205858d0b42 0x8fc27285650a4e) (w 0x319a0c9c793001a 0x143411f41b388aa 0x14f43b741bf8816 0x72e1bd80d905a2)) (q (w 0x11ac29786990f19 0x1dbc21c85390a76 0x72c1c682d1010e 0x129413f857e83d7) (w 0x22343618899133a 0x4a4092802083df 0xa8415185a1041e 0x862c6864f0e1a)))) (q (q (q (w 0x27fc27d89cb08d5 0x302c1ec81ef0836 0x158c5b683530602 0x30417482e30f1a) (w 0x188c588821f071e 0x2240108687111a 0x1dfc15580d90596 0x9b42c6840b0e52)) (q (w 0x7ac0e587890702 0x6fc2b6877b0ad6 0x3663be858d0326 0x1baa0dfc0870d71) (w 0x7ae2c680790b76 0x1df40c988b901b2 0x1df40c98c790eba 0x7ac2b5878881b3))) (q (q (w 0x7be2b6877a83d7 0x16ec2e480390636 0x2c8c345896f0f1a 0x2f40f583a90702) (w 0x102c2c680d901fa 0xe60c985770efa 0x1df206cc58d0d41 0x15b403c419398f2)) (q (w 0x427d841883d7 0x244c16780590a9a 0xd841ba846b00e2 0x189433e865b07ea) (w 0x215c2f785d109aa 0x1afc43986670892 0x103437a86f70dfe 0x15e420d83db07e2))))))) (q (q (q (q (q (q (w 0x16ec397880517a2 0x145c180856d00f2 0x1df42c6877f0a46 0x1e1c0c983bb0f12) (w 0x158a000c27b0072 0x21ac287807909b2 0xa643be857d0dea 0x1e2038c78901ba)) (q (w 0xa6403885bb062e 0x21b411f80010ef6 0x1d740c983bb0f12 0x1df401c878701b2) (w 0x3662dd81168003 0xd6c0e58c410151 0x13643ae80cd1172 0xe43c380d90602))) (q (q (w 0x16ec03c85c90002 0x1b9206cc6f50d1a 0x3640f742178602 0xe8a06cc5bb00f2) (w 0x153c2a687f30912 0x1d7406688b90396 0xe43c3877b0532 0x42e480870672)) (q (w 0x10e42b685bb00f2 0x8662dd80790b92 0xd441c81cb0151 0x1e42e480010432) (w 0x3642bf40358b76 0x1e42b58789006a 0x1c40f740358b76 0x9dc1d040d98ad6)))) (q (q (q (w 0x36601a80d883df 0x72c23783f117a1 0x3643ae8c571172 0xd4000877d0b1a) (w 0x334441813e81b3 0x15f43ec86f48397 0x1c63be829900e2 0x13543c681ef0ae1)) (q (w 0xfc4439885711ce 0x1e1c2bc8bd10dee 0x43be858d0072 0x7be06c8079006a) (w 0xc04402818307e9 0x1dec32d85730f12 0x1d7422480710ba2 0x1bfc0e588730cce))) (q (q (w 0xfc41fd840d0dee 0x1cbc5e885790f1a 0x1e1c3bf819303de 0x43be858d0072) (w 0x606c8079006a 0x1df4000886d047d 0xac418182428003 0x81c2b3877b006b)) (q (w 0x1e4c006823f0a4e 0x3411f40018002 0x1f12038c7930073 0x83c0ff40d98426) (w 0x12020c1c2a10546 0x14520c9c47309b6 0x12c20e5c83908c6 0xb7a0bfc17f0786))))) (q (q (q (q (w 0x65a021c0430a42 0x84c3a241ef83a2 0x1d4c3d341ff8422 0x1522108c7bf1036) (w 0x10bc02e42198a32 0x89e208892480bb 0x1dda118c0ed16b9 0x9a63d68295159e)) (q (w 0x8b4115806d0d95 0x4c609881088457 0x6ec44786450c2a 0x15c06e852716ea) (w 0x1eb403c8acf0eee 0x30640dc800d04d2 0x3416f8821094e 0x30640ca84d2845b))) (q (q (w 0x3417b88750a22 0x17c403b41958922 0xae435186ad10d6 0xdcc56f80bb016a) (w 0x108414a80dd03ce 0x1aba03bc4050b7e 0x1f520f3cbeb032e 0x2e43b285df0ece)) (q (w 0xa8c09484830182 0x136c30e42698b0e 0xa9e1f8888a84eb 0x23a154c40f0741) (w 0x1ca047c08704d6 0x1ce136806918fe 0xa843e284c70b59 0x1c1c171864b0e2a)))) (q (q (q (w 0x2a9c4b7826d0182 0x1f5c20587bf162a 0x16ec40785870e92 0xbde4358210857b) (w 0x203c1c082ab0579 0x1bac40742bd8f4e 0xc2e2c385bb060f 0x96452982b70b59)) (q (w 0x101462843158bde 0xc6621a8078862f 0x36218dc3230d69 0x193c44585af081a) (w 0x36613682b10e1a 0xfba193c377165d 0xe8404184590256 0x65428c837b081e))) (q (q (w 0x2fac24785490aa2 0x65619382fd04f2 0x57429b85210459 0xe7460181ad0ac6) (w 0xbf40ca8c370736 0x9e20cac3270f26 0xce0ca80cf0066 0x164c52a82b30df1)) (q (w 0x1f8c00687de832b 0x1ddc0068774845b 0xbf621880788567 0xcce3aa800d0ea1) (w 0x12219cc3c9074d 0x345d440498ada 0x53615c814c86ab 0x15e215cc2950e7d)))))) (q (q (q (q (q (w 0x56c13943678b9a 0x9ce2ca827482b7 0x1d3a13ac02d18a9 0x3d4148436f801a) (w 0x2ae06b80aa81eb 0x74a06bc2db0d61 0x162c0fa41d38b2a 0x1ee14a807a83eb)) (q (w 0x1e2148c56b00f1 0x16cc03c42db8b6e 0xdd6279807886e7 0x1e21bec51300f1) (w 0x16d403c43838a36 0xb0e1618078870b 0x1e21c5c51d00f1 0xb1c03c42c5858a))) (q (q (w 0xe3621c8078858f 0x10ea03cc5b900f1 0x169426043978b4a 0x1162d28044874f) (w 0x232164c5a50591 0x30ac1ef408d8a66 0xf06180868d0d7e 0x232181c2b10605)) (q (w 0x251a046c35f05c6 0x1e20a3c057028e 0xfc404843c589f6 0xf4618083108797) (w 0xcfe1dd8319067d 0x8a21edc4af1285 0x120c4dd82130ba6 0x192c38a82350b5e)))) (q (q (q (w 0xed41d142298562 0x3ce41083bf01e6 0x100c03682e50bf9 0x96404943b589d6) (w 0x98c10c409380aa 0x4c09589d68433 0x30e06187708257 0x149c41087f70565)) (q (w 0xacc2c38af487bf 0x1b343d643ef9042 0xfe6366863a87eb 0xffe006852307dd) (w 0x101e14b82990eb9 0x27fc31d829b173d 0x106614d80008827 0x1634211ca930a2d))) (q (q (w 0x1d743b88761085b 0xfc420384190ebe 0x1eb42168526885f 0x20cc3c982b3052a) (w 0x341f88523085e 0x341a5841309de 0xdec1d3854e8827 0xafe08e82bf0596)) (q (w 0x16340f585bb17a1 0x1ddc203875f0ec2 0xffa216c00d07e2 0xa543d681eb0ae6) (w 0x10b420c8793102a 0x13540068413081e 0xf241f584168827 0x20ca20cc0a902d2))))) (q (q (q (q (w 0xe341aa85870846 0x150c077841907d2 0xd2c1f886b9037e 0xe5a20cc187001a) (w 0xb041f484238ae6 0xa72216c4190586 0x8c24180b90006 0x1c343258687071e)) (q (w 0xe042d089710e0e 0xf241e188151042 0xdec293842d0152 0xaac161811d0b0e) (w 0x13541f887ad0832 0x343aa87e301fa 0x6641344003830e 0xd4c08b85c50562))) (q (q (w 0xe3c06082e105c6 0x20841c088eb104e 0x1d543f183c3043e 0x341ec832d04da) (w 0x70c29040238c96 0x20c07d82c5161e 0x2c2c056815b01a6 0x2a42a1837b05a2)) (q (w 0x21ac31c86870046 0x168438387130e1a 0xfc42078c59102a 0x61c3c9834b09aa) (w 0x34293858d04f6 0x3345d581208047 0x8c1aa84170792 0x3ea011c1870696)))) (q (q (q (w 0x1c2c0bb81651146 0xfa42298355082e 0x61c001827b0046 0x343c984130696) (w 0x61c0b481be8007 0x2a408a827882d3 0xafc1bd80a10916 0x4560c3811d0596)) (q (w 0x4540df80ef02d1 0x7ac60e806f0a2e 0x105c19683eb18b2 0xd2c36981158696) (w 0xdec21180a882d3 0x61c161811d0582 0x3bc38542698792 0x103c1e48269037e))) (q (q (w 0x105a0b4c18702d2 0x2a41f481650e16 0x1c9c03c4165830e 0x14e42a1816508a6) (w 0xd2c1f886b9037e 0x9a639382c682cb 0x7940f481530455 0xd4c25183b10112)) (q (w 0xb8c60583010106 0x1c9c1c78117058a 0x87c1ec83810182 0x1e8420b87a311d6) (w 0x1cb41a583c90786 0x1afc34687970f32 0x1a1c38986390e0e 0x135454385a10e1a))))))))) (q (q (q (q (q (q (q (q (w 0xa5c0b4816504d2 0x54e1f884130006 0xdec04187270589 0x105c27787f283cb) (w 0x79405483e913ba 0x9a40c3834b02a6 0xc14b816902ca 0xe00083f10826)) (q (w 0x1e20a9c1b109ed 0x127422b81658706 0x2520f4c2c305a2 0xfc40f1800d0e4e) (w 0x8ae001826703d2 0x9a62c385bb1399 0x153c105837b00c5 0xafe1338002853b))) (q (q (w 0xa7437d804105b9 0x58c0af85c50056 0x118c1bd82d10106 0x7440ea820b0a9e) (w 0x13bc15f84af040a 0xc0d8834b0006 0x22d20afc8070083 0x33c5d54205895e)) (q (w 0xafe0d784170416 0xafc1958a41082d 0x8142a1845f0086 0x10400184af0696) (w 0x105a020c15f065a 0xc1a581af1142 0x33c5454043865a 0x58e0b180fa82bf)))) (q (q (q (w 0x20a0d7c7f3082d 0x105a102c2c7058a 0x13bc15fc1af0792 0x20a1a9c34b065a) (w 0x20e405080a902ce 0x85429f81fd093a 0xcac0d4829d032e 0x133c1a58a4100de)) (q (w 0xc1a982670086 0x114050820482cf 0xe642a782790402 0x118422f84010776) (w 0x99c037841702ce 0xd2c006832d0086 0x10e020822b0006 0x1e1431d8299173d))) (q (q (w 0xf4c0544045881e 0x814148883906f6 0x2860068079058a 0xa74125800903c1) (w 0x13dc25a81b1171a 0x13da0b3c26705a2 0x59c231854f096a 0x8ac001834b04ce)) (q (w 0xbea020c0430082 0x13dc60e8495159e 0x10c0a980410a82 0x1bea0b3c34b0006) (w 0x12d40d4cacf097e 0x1040b384f703fb 0xd2c001804302a6 0x52403082048083))))) (q (q (q (q (w 0x1bea021c24f074e 0x6a402284950056 0x54c27b820b001a 0x10429a84cd0a72) (w 0xe1a580030456 0x7a408a857307dd 0xfa429c84d50a46 0x133431d840f0116)) (q (w 0x1ca020c00d0696 0x1d543f182b1017e 0x1c4c30d87070c96 0x2f42d0870d0d0e) (w 0xa4426a800d0b1a 0x149c2c68af51042 0x6a205fc4d5001a 0x1ddc011814982a6))) (q (q (w 0x14e429a83f1017e 0x103c04583e909ee 0x1eb41a584cd0c76 0x522020c00d0082) (w 0x2fe29c84cd0a6a 0x52600d8a87138d 0x5a40a486cd06e9 0xc26a83f10002)) (q (w 0x13dc05f804109f6 0x2df205fc34b099a 0x7a41ba8be30036 0x103c00986cd0fd6) (w 0x13ec00184d507e2 0xd2c27b85390a6a 0x9e20b3c041099a 0x3460688329035a)))) (q (q (q (w 0x7845c681490001 0xfc40f4838306ea 0x14e427d800309aa 0x104266834b09ee) (w 0x13541f886cd0293 0x4600880410006 0x4406880090291 0x13dc05f8167082e)) (q (w 0x1b32004c4cd0696 0x10400184d507e2 0x21cc00740098012 0x4c262400f90c2) (w 0xf24066800b002a 0xfe408b400b881e 0xc26a83f1001a 0x3202008c34b081e))) (q (q (w 0xacc41988210796 0x1354006852310a2 0x4e13682b10006 0x56414815f0655) (w 0x135400988510a4d 0x21443c940138006 0xfc400683f50026 0x504009c00309aa)) (q (w 0x13bc2908117002a 0x4a00ac5170022 0x145c27784af02ee 0x4400a81170a42) (w 0x13bc0db82788027 0x460088015018e 0x99c5d9845f0a9d 0x5406380130022)))))) (q (q (q (q (q (w 0xac14e40118012 0x13dc0d4820b0b8a 0x99c20b832d02a6 0x4e00880090696) (w 0x171437d803104f1 0x2b42908846802b 0x6b413b83290f4a 0xcb400a848f036a)) (q (w 0xb4420b8c59023a 0x150c231837b08be 0x4e00980110696 0xfa4054852107a5) (w 0xc61a5800d082e 0x105c19482770255 0x440da81ad0062 0x4c2a780870fde))) (q (q (w 0x541a5800909de 0x2174008834b09de 0x2172009c0110696 0x4c25480110696) (w 0x20cc2c38a608023 0x9a426a83f1001a 0xa72009c4d507e2 0x12d40d888771692)) (q (w 0xfc4134401584ce 0x15cc3d6403189aa 0x18fc308862f00a6 0x1e4c05e800f07de) (w 0xc43f187550566 0x342918013002a 0x4400484d507e2 0x13544288354801f)))) (q (q (q (w 0x1b3454988328027 0x3426a85870026 0x11fc06a866e8027 0x1adc143848303ea) (w 0xac4136886b0c96 0x168429387070e1a 0x25423884c307ea 0xd5415988330c76)) (q (w 0x4c2c386cd0eaa 0x148c007808b081e 0xd2c26a83f1001a 0x7f2007c0110006) (w 0x561968c5902a6 0x105c15f84ef0015 0x2e1a58267002a 0x4400183f10025))) (q (q (w 0x4e007800b0002 0x45442880230f59 0x2c00983e9081e 0xc26a800d001e) (w 0x4e2c6818c801f 0x5622b81651071 0xaac10280250dd9 0x21ac16882b304da)) (q (w 0x1c1c133800b0f5a 0x2a4c2d08793012a 0x13541f8852308e2 0x163400887e30006) (w 0x2c0114011801a 0x3c0f580a10f5a 0xd541f4840f0012 0x3841474009801a))))) (q (q (q (q (w 0xd2c00484f68017 0xb3400a4009865a 0x20cc2938011002b 0x3c006800906aa) (w 0x168400985a28013 0x15fc26a86f710e6 0xe004800307e2 0x60a004c2b10305)) (q (w 0x4615882a505e2 0x15341f4839705b5 0x772009c0030152 0x8e15685ff0baa) (w 0x1d1442f85970545 0x1061b183b48063 0x14e025893f0b01 0x9a2050c1870151))) (q (q (w 0x1544aa8337066a 0x1e9a05fc313061e 0x1efc2b38207006a 0x20ca01ac00d1062) (w 0x20ca068c0350ee6 0x1efc2c6803518ae 0x2ad42d4848281ab 0x85c18088050392)) (q (w 0x23342b980d31036 0x1e9c28b849d045e 0x20cc2bc86f50c96 0x4563c68267006a) (w 0x45415582cd1015 0x245441887670c56 0xfec37b8873172a 0x1efc3eb87270af2)))) (q (q (q (w 0xd441985bb0f4e 0x4563d381eb01aa 0x5ac16683250211 0x17ec15a84288257) (w 0x4bc0cd819500a2 0x6e409582251036 0x21cc3338057016e 0x137438a85f10c6a)) (q (w 0xfc420683fb101e 0x1bd438086f70dfe 0xfc4cc8c83147e 0x7ac2dd81150536) (w 0xd441987d70e92 0x1e9c06a87bf0b1a 0x4dc148881a822b 0x9b42c680fd0186))) (q (q (w 0x16ec002412b8f7e 0xf12002c3bb0522 0xaac1d98ab50836 0x84406e83590602) (w 0x4ac40780051036 0x15fc37a886b0d1a 0x1efc136829904f6 0x45406a80351066)) (q (w 0x1bd43ec82f6800b 0x16ec061803f101e 0xa6413d87bf01fa 0xd44198005022e) (w 0xdd2002c11501aa 0x1532061c4fb0036 0x45a08ac46b0006 0xd441987bf0322))))))) (q (q (q (q (q (q (w 0x1e41c681be8257 0x22642058020825f 0x4de1e4857f101e 0xdec2a6800308de) (w 0xaac102808904d6 0x4ac2e48187025e 0x1f5c3a4826d0186 0x1dc43df80351066)) (q (w 0x172418b40c3800a 0xd441986b90257 0x1e3413380050ee2 0x5260f587a70186) (w 0x3541bd81370195 0x52415582050112 0x9b4061878d04ce 0x1f5c3a481eb0f4e))) (q (q (w 0x1dc43df80351066 0xb6c23540c3800a 0xd3c1a6854d01ab 0x32c1e1827500de) (w 0xdec14b878d133e 0x81416387a704d6 0x61c01a88330586 0x6c0f587a68197)) (q (w 0x99c27d83750f1a 0xd441986b9025e 0x1dc4061812b0196 0x30e01a8833000a) (w 0x2c2c065c3c90615 0x99c01a88330186 0x1dc413185e304d6 0x21bc01f412b800a)))) (q (q (q (w 0xa5c13682b1050e 0x4ac06980ef0f4e 0xd441987bf01a2 0x99c3c680870186) (w 0x1ae2077c0050ee2 0x143b880ef01a2 0x22743df40d18186 0x101406180351066)) (q (w 0x228c07f880e81df 0x30c01a88330b76 0x143b880ef0f7e 0xf240b1870a81ff) (w 0x3fc641880f02ee 0xd4419827b052e 0x3bc0c380d10186 0x3fe0f180050ee2))) (q (q (w 0x15cc009c01308dd 0xb04165837b0196 0x20cc07f87a7023a 0x61c06880c3006a) (w 0x32e002877101de 0x16ec2c388a3060d 0x3bc01a88330186 0x229207fc0050ee2)) (q (w 0x206c15e80cd0792 0x32c3c6802d01fe 0x34406180351066 0x16002877101de) (w 0x1efa014c0970051 0xd441985c70f02 0xcf2002c0051062 0xb8c50583650d0e))))) (q (q (q (q (w 0x1c2201ac40900da 0x614416409789be 0x32e51a85a08187 0x34600287b50115) (w 0x3be38686b712a5 0x13a4293858d0b42 0x205420580050346 0x2632068c0d10f26)) (q (w 0x208207fc0dd05ea 0x4ae06980dd067e 0xf2c24382e10671 0x4de27481a3118e) (w 0x81407d83190185 0x96c168883d058e 0x45a0a4c18704a6 0x18bc0a481ed0386))) (q (q (w 0x5dc0908047026e 0x68c13d870b019a 0xf240c380050f26 0xa409040478eee) (w 0xb0c16880cd04f2 0x61c1e480470f5a 0x11e10380d10eee 0x18cc048861501fd)) (q (w 0x24602b82950c5e 0x173a09bc2ab1001 0x155c1378a710e46 0x21ac31a8289034a) (w 0x29b40e186b30d7a 0x4ac08b847114ee 0x1d543f18793052a 0x7ac3d6412b800a)))) (q (q (q (w 0x34410380470256 0x30c18c8012808f 0xc643b6401386f6 0xb1c009820481a3) (w 0x4e1638087030e 0x4ae0d189b7022d 0x142748047052e 0xdf43c241498002)) (q (w 0x1ee404541538f56 0x20aa0b1c3c902bf 0x11d4035806d10be 0x36c31b855b08e6) (w 0x4c3d585c704b6 0x2a1c396879902c6 0x52415582c30f2e 0x140d1804709d2))) (q (q (w 0x2a1c53781168027 0x1ae0d181eb0b8e 0x4bc1c6853d0141 0x1eac0b186b9037e) (w 0x14009806b03d6 0x4e0008149008e 0x52400981eb0ebd 0xa6c274812a8027)) (q (w 0x40238013000a 0xba420580ca8027 0x205441080478702 0x13a40a783c9079a) (w 0x1dda035c189000a 0x1634035806d840e 0xc640f582050a4e 0x61c036406b8026)))))) (q (q (q (q (q (w 0xe34009806b1112 0x84c206818280d7 0x14a40e68ba680db 0x23045da80fd0cae) (w 0x4b42c68af5102a 0x81c41084e90a4e 0x20e40c4845708b6 0x1407c838505a2)) (q (w 0xe3418f82fd0632 0x7ac03580fd0026 0x434066881480d7 0x168438686870d6e) (w 0x2cc00b8b7b07e2 0xf0c0bf80c3013a 0x814293858d058a 0x14009806b040e))) (q (q (w 0xf240bd8814813b 0x1ddc04e8821029e 0x78c0028207012a 0x163410281890026) (w 0x1b4150409d8a4e 0x18fc320864d0042 0x2ed4101406d8b1a 0x2a452080990143)) (q (w 0x26418680a08187 0x2aea050c46b06f2 0x192c0c1811708e2 0x11435b87070986) (w 0xfc420880210b42 0x25a414681b90142 0x13a4591881500da 0x3f4148882101ba)))) (q (q (q (w 0x6242c6826d013a 0x814293831f0112 0x1d543f182ab058e 0x1ac10380950eb6) (w 0x25600981e3000a 0x24ac1e1834107cd 0x2760c382d104ce 0x6ba023c58d008d)) (q (w 0x33439e84690552 0x149c02388150792 0x2224274809d1042 0x1ac1038777030e) (w 0x11e04a8013000a 0x2f420582e904bd 0x1c1c5ab8116813b 0xdfc23583f10b42))) (q (q (w 0x30da050c07909f6 0x1d2c08b40db83a2 0x99c13280a10646 0x1e4293858d05a2) (w 0xe0c25d80f68143 0x62404d838b049a 0x1e405081811072 0x1d6c41080dd01fa)) (q (w 0xa4400284e903c6 0x1ac1038095008e 0xf240a740478026 0x2562e387da80d7) (w 0x1d82035c18900d5 0x254045806b10da 0x8843dd406b89d2 0x1b3c2ab858d150e))))) (q (q (q (q (w 0x4c148800500d6 0x81416182ab008e 0x57c208804480d7 0x6e40cc820300c2) (w 0x2264250891b0afe 0x1c1c38686bf0d6e 0x1c240c6858d0b42 0x11ac27d837d07e2)) (q (w 0x45c1bd811508e2 0xe14274806b002e 0xb1c102831f0312 0x15dc00280130586) (w 0x1b842964045808e 0xc7c1c6807909f6 0x11400982d104a6 0x412030c0470b8e))) (q (q (w 0x1eec2f887450532 0x69c3d887310ec2 0x2a1c2068701033e 0x5842c5858d0b12) (w 0x171c36780970af2 0x5ac0c3829109be 0x11e023800500c2 0x1ee4045818b14f9)) (q (w 0x1e422d845d0a9a 0x12741688383002a 0x14023801704ce 0x4e0f580450026) (w 0x563d6800d0f55 0x1c22022c3d514f9 0x11e27485c9080a 0xa8433082ed03fd)))) (q (q (q (w 0xecc2aa8389088e 0xe1c13f827d0762 0x11c4180824504da 0x1afc5a5868d0c96) (w 0x149c20287fe80c3 0x30845ed820a80d7 0x664567808a812b 0x1c3435b891b12ae)) (q (w 0x149c274858d0b42 0x25e0028013080a 0x11e00280470025 0x81c41e4097812e) (w 0x13a42c6809c8137 0x4f40948600813b 0xe941ea80b30752 0xa0c08440a1873e))) (q (q (w 0x128424f80310612 0x192c136847104e6 0x4dc03c40f78d7e 0x18ec1ec83e90c02) (w 0x28407b84fb1396 0x11fc0cf82e10bb2 0xccc012891b0082 0x1c3435b85f10e1e)) (q (w 0x5d4389861b0fa6 0x209c435809d102a 0x13a42c685a10e0e 0x41338471080a) (w 0x8b404b82b30eb6 0x3400280130a46 0x1054148804481ef 0x205407b8323065a)))))))) (q (q (q (q (q (w 0x148c04b82b3013a 0x11600680050026 0x9cc250827d0061 0x1afc325826d08e2) (w 0x180403086948063 0x18ec2a683d906c2 0x1c44354882709ee 0x67c01884fb0bb2)) (q (w 0x10438686b71236 0x1f4c23880250e1e 0x1c1c0ba87130c36 0x1014274858d0b42) (w 0x148c1168333001a 0xcb420a4061800a 0xc427d89cb00c2 0x67c17085d90142))) (q (q (w 0x9448d804108fe 0x1adc3878333045a 0x1f4c38388270e1a 0x16342d087130c36) (w 0x114202817509d2 0x1d6c133809d102a 0x25c29182b30002 0x34002801308e2)) (q (w 0x4c002806b0a4e 0x13f44e288548063 0x1ef429585330896 0x19dc354836d0082) (w 0x2d7c202870f0e22 0x1ddc3b187250dbe 0x1b0c615404189c2 0x2cfc02040458996)))) (q (q (q (w 0x23745af4041847e 0x25c01880410136 0x27a009c0050026 0xc613386911436) (w 0x4e08b80470025 0x48418f879d0bc5 0xefc5ed8c21010a 0x1c3444c83668083)) (q (w 0x5cc41e404796be 0x1ae44d881480c3 0x4c2df8b350009 0x20841df8b36810b) (w 0x20540668527112e 0x13a40068471010a 0x21600985bf000a 0x69c2ae82290a4d))) (q (q (w 0x44417480cb043e 0x1a1c2748333045a 0x167c38380850e1a 0x16fc00284050b0e) (w 0x269c29340978026 0x205404a8041177e 0x20a42578bb7012e 0x340388267010a)) (q (w 0x161c2cf87070e2a 0x10600985bf080a 0x149c00980110009 0x1f54243897f0326) (w 0xccc11680410346 0x18e4383864b09d2 0x167c38686b70e26 0x16fc00284050b0e))))) (w 0x118026 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1376296),(1,132507057758304),(2,1867876),(4,427415756821848233555338955849528015716358),(5,20937491106743614927114548052754882583),(6,2040049),(7,1085497817156280416),(8,72846193036195740533923895),(9,1867902),(10,100063612108854),(11,16107511920),(13,544996034964021289),(15,38387822500304454248898566),(16,1039897440728820040731788967942),(17,3166831053069784294576761143482018683238268932),(18,55531914076165),(20,97318054699145),(22,12282306713),(23,131955623403632),(24,7261699395330646478755443640123489),(25,41210956504515432909711007656008532064),(26,4169450596152862416916),(27,9740061028098951421956),(28,16711024680),(30,196819494387719),(31,206716709838904),(33,4848075321335879802928595576496231),(34,508965588677738555),(35,8121098337),(36,16711606425),(37,10330428905398617710597),(38,10330428913095131996180),(40,10920724715757591797777),(41,38690090591958092570894341),(44,32040223973972566092587012),(45,720660063086321797),(46,8117553798958835507296),(48,131951663972464),(49,83572548509828),(50,92368641532036),(51,92369178402948),(52,777464730501241050458788831238),(53,116556286525524),(54,93996417724510763839782918),(56,92367030714408),(57,3501603578041490597511503311224510935558307844),(58,13577380161131853250607),(59,314466089639642981222054043654),(60,130856783429758),(61,130868655191221858994388996),(64,131955623329888),(65,11678236816),(67,16174686366),(69,1736788),(70,18481798238920486104565888034950859789473567604755738193543174),(71,596740600101897908671720087684),(72,10957820891178285211673),(73,235851754053649),(79,596759038581929365039051759713),(82,31133234335241880054718505),(83,14757800630218742456341),(84,999917878492004448),(85,391851654447833107),(86,7969750132551123624080),(87,576522881220706345),(91,940923895090456480029652336665),(95,3657495096108141638851041398343137290407452678),(97,337596998443981877215608885014056471036000),(101,4501491993328126410820),(104,8227932473293496041496),(106,72241435226220261983371360),(107,262474119626695481120495026180),(108,1039908020121031768295581204484),(109,74961259890282565347508326),(111,747934906554279674405287488319758926636795549309714350086),(113,84022521422228299733729303),(114,10256777031044749778962),(115,36573806369889531430379526),(119,1715930838434750500),(121,614082641537708115191185473622),(122,824251101457055891),(124,963870386419859607),(125,963870386419851410),(127,84628238859265709804036104),(128,1121522212639375456),(129,124826350707195262716780582),(133,14056991003449009954913),(135,72844274606351017906864224),(137,10805747849),(138,72846562281873971820626016),(139,1032294),(142,12819292304),(143,16107864176),(151,8892402604703191384160),(152,84626873529971233010130952),(153,572019281996062761),(154,14093889002891697938487),(156,945859036612998682025399205984),(157,972870438983245957),(159,125904014688296),(160,125358621007968),(163,10330428905398550601748),(165,1414184712981143578),(166,124826313813681274626498587),(169,591802139789078179472883843126),(171,29319661174409645684678678),(172,963858841145106578),(173,972882534148071577),(174,72846340911942288244785248),(184,8892375604549393973344),(185,2039961),(188,84628386293598462681464849),(192,10805829728),(193,52174673550995853869588918259100549126),(195,10805780576),(196,10805715040),(199,70377267994737),(200,4722911475053365747753),(206,12396716473473078755361),(213,8523653205),(217,70376865275996),(221,314463066292026729227826135048),(223,1085471974405382240),(226,5030634335303292253569317166317664),(229,72846488553451618963824736),(231,117108861214744),(232,92919941062758),(233,314469414923683341227788820530),(234,96218610196582),(235,202317723607081),(237,819750800968704162),(239,819747502366670951),(242,72845492231078616735940700),(243,74961850190595973723488376),(245,1499262),(247,765704856392720486),(251,180333934321672),(252,959350843202666592),(258,12818972798),(259,2039934),(260,1044961022195703972),(266,1058442131042238627),(267,1860043276791627798),(268,1085497268139057254),(271,186923151433747),(275,1031443076219510880),(276,4605278129172203514741285007741054517438889988),(278,8053981251),(280,65289927115830530512412804),(282,115464000905005951034474543),(283,130872271239496347104510007),(284,1085496718181867684),(286,130870278536229392593797158),(287,16107044904),(288,72846377787394593993728096),(289,2039910),(291,10920981429183024668677),(292,131957435752551),(304,943358672613411962540236906576),(320,13208332666024256495639),(328,1761406),(334,4888650044062943965943084618907744),(335,1058468522341154913),(339,208922041376869),(340,986407079945338976),(345,83570937692184),(347,14462819345579271913478),(348,10920936392636995239961),(355,12819095678),(356,860287596064129151),(361,89070240825411),(364,25692736069540179337207812),(365,131406606360702),(366,108312768168068),(367,1753287),(375,1657395039200477225),(377,1117009816583422072),(380,129757741752453),(382,122610244370528),(383,196819494133798),(385,572019281995718711),(386,1630311),(390,1026941675615387795),(394,285858029665089360090389240232112412581650323992813574),(397,1085495068914786509),(398,8892285521561193054304),(399,11879653534),(403,8892375591354717569120),(407,8634067138275356352716),(409,8053981191),(417,1117024664620957799),(420,125907840041101),(424,732891635532022648989645217815),(426,1085497817693896824),(427,1783483732595408962),(429,959350843336982624),(430,12987084350772745043985),(431,12101573075742717829188),(436,1338795032119645340191328261160964),(437,8560320664686726103172),(439,136904500248744),(441,16040583294),(443,132505178579040),(445,132505178087520),(446,132507192090750),(449,132507191599230),(450,14966841470),(454,122606217838688),(457,2150158270166174160949852086804486),(458,463926290647687193),(467,1076488965479981159),(469,8376952117346056291189497501507625),(471,1085497267938001065),(475,1751925545827958790),(477,119311441764448),(478,208915733094492),(480,562167407786491283944875789688211943997465),(481,119311441272928),(483,136903762026592),(484,119311307055200),(487,1117012018962530401),(488,1477237308465381384),(491,1117012018827821153),(493,1085497266528395366),(494,17115778067269610577007001143332904966),(495,5030567465986295566740740454670374),(496,133711428365661822900557185030),(498,990910129817288800),(503,614082942625280220549406883925),(505,15237582615369187237947),(507,14093889002892973400126),(511,72845676522861925866766421),(512,995414827412619360),(515,756688308402593847),(519,121510733455456),(520,121510330736736),(530,115464000905005953584685087),(533,12913153249393756520478),(537,596758434119190718152421720160),(542,990910679572824196),(548,25502417003),(550,316951037953272569682679283744),(551,1585337444088922129),(555,122610378874976),(557,122610110439520),(559,121510599204960),(562,8892308039558390743136),(563,999920078052524128),(564,999920078052130912),(565,999920077515260000),(566,7822239234752128909369),(573,66526963523640),(577,1414200106143932451),(589,1765436344710070278),(590,104465417224288),(596,132506789388390),(597,128108473950310),(599,132506788896870),(607,8560320671284265689221),(612,186922815889433),(616,9150409302863153922145),(625,208915800137805),(636,69825498636373),(651,1499238),(655,1805968741356404742),(656,1761382),(659,983098),(677,262472306053458114634186244119),(696,1085497267937640550),(712,14093889002891899527230),(716,11342733460),(725,8227792849060059824184),(727,1414200105942573098),(728,519972726879272352142463111992895160434694),(737,8597173650677491343508),(744,1751958535203815490),(745,14499438098204019703812),(747,14647012050793696116740),(748,14794586003383372529668),(749,1806001730732261442),(750,229253878980613),(752,1841997538375368710),(753,11678261401),(757,3481897),(759,1769972933713297474),(760,3547417),(762,3252489),(764,572012684523511849),(765,262470491963644309505084358662),(766,128452353245149422426816524),(767,14610105065593773359110),(771,990910129816895584),(774,3350807),(778,3514649),(780,3416349),(781,3547421),(785,1896082519909613618),(787,881445348232044705090231123972),(788,1612345298024652847),(794,3547433),(796,3547437),(797,1117021365079736440),(800,3449143),(803,6288279868767549849566289473118233),(805,3383611),(806,3416379),(808,3547451),(810,3350847),(811,120960776315042),(817,3449161),(818,3481929),(819,3514697),(820,125905424031891),(821,108312969625746),(822,277332120402588647808542720046),(823,32040260867452464355491846),(827,3481969),(828,3514711),(831,549505682576867384),(834,104465417142409),(835,3449173),(838,3383639),(842,1585337444088807449),(846,118479416078985396119216134),(851,572019282465882160),(852,3514721),(853,819744202422255670),(855,1116981777828708472),(859,3449189),(860,104465417052256),(863,3383655),(865,3449191),(871,67078330392677),(878,544979540074897433),(881,1049464614775734312),(882,15237474523479162535958),(887,11437247068867953811497),(888,10920927385987966115848),(889,16711983273),(893,1044961021859758212),(900,70376865235036),(906,3383679),(911,1724935288440676390),(915,8523817052),(917,562185021781502156762055163576728391442457),(919,8523817061),(921,70376865177641),(924,1080995318114664551),(930,262470491963644302907209203716),(931,1062975417483559014),(939,1657395039200706577),(941,136347495350312),(947,224307687669826),(953,8523817057),(961,2048763550285893000700360017477638),(965,4827797863493787298636242756108390),(973,72846340920951686522781792),(975,69826572509225),(985,990906277969002591),(994,52174774963043872127941037995356897284),(996,2271904729128637598319290947584043),(1001,10478164997470484111379),(1002,1351139264590807057),(1004,8377167544905055431580227796926519),(1008,314468810091802614296410963974),(1012,115457138711704186299146302),(1013,8892375604550266691748),(1016,229255422844948),(1020,70377267994709),(1021,93696436957031684169343001),(1022,66528037478459),(1025,31132127517084458569465881),(1026,55313079185875834430537815),(1028,100609542119447),(1030,4722915975356807348304),(1036,3456788380182051319373970375968583368340193284),(1042,115464000905005951034474527),(1043,1860040527677186103),(1044,132502493880422),(1045,4722852905718221520922),(1047,100616455315603),(1051,1031440874243145830),(1052,11678261344),(1057,12987084350772744921120),(1058,819747494782246921),(1060,576522880885063721),(1061,4722915988551886102569),(1064,69827109421112),(1065,1693423836756107305),(1072,3416405),(1076,1085496718383169638),(1077,3383607),(1078,8121098299),(1081,3416445),(1082,5030634338930696946767498700587110),(1083,1085493416090214536),(1084,1585337444088922144),(1085,453124744690694835654495821862),(1087,1860053722890649650),(1090,10330721639374396792852),(1093,208915732930652),(1094,3449175),(1096,69825498636313),(1100,3449209),(1103,25233924209),(1104,14295531653),(1107,8053899350),(1110,8120983649),(1120,117108324352147),(1121,1531277205324726292),(1130,115457138711704185225273406),(1139,208915800252517),(1141,1531274456680013844),(1149,4685981960860055593015),(1151,15369314452),(1152,4722938500502373802071),(1155,208915799965747),(1159,34894779011851728526658842801992958729246810325022),(1160,11585127269531094761514),(1161,180324605132817),(1162,208915800252524),(1165,1603340847884836900),(1166,1031443076219084933),(1169,1044961021926908037),(1178,93695551328666912121307177),(1180,206716306989112),(1182,1878060425020145700),(1192,572019281996062768),(1194,2576128491667288936085706539925510),(1195,1603340847884836949),(1202,1612345298024849446),(1204,93694961032856553415655449),(1205,4722875449007340650544),(1206,4722915984153370034224),(1208,4501491993328126410772),(1224,1540284404982276166),(1226,132503903215776),(1227,576527830633644088),(1228,69827109290040),(1230,1540278907021344790),(1232,576527280005414968),(1235,115457138711690440658608183),(1244,208915800252508),(1245,14093889002892771680311),(1248,7140254970161464508744845044105285),(1256,13209409044479757443110),(1262,1053962173263822902),(1269,13208440776058035019814),(1270,963857191877664917),(1277,14093889002889348898839),(1278,115457138711704186299146334),(1280,34894779011851728546941248778129192442921580888070),(1283,7748573753707249881307815738548244),(1288,10920724719606218145817),(1292,1603340847750127651),(1294,10330428905398147907601),(1301,10920724723454978629667),(1313,93695551328666912121233430),(1316,572023679639789624),(1326,2810167),(1327,576527830096674857),(1329,195719848542249),(1334,195719982784553),(1335,4722915984153504423972),(1336,576527829291515945),(1338,25502416987),(1347,12214820918),(1350,125358822826132),(1353,549495786166779945),(1359,3468402264857574424596),(1360,27985436769),(1361,1612349146651181143),(1362,1062977070777925836),(1364,8376952117345392167856703013314601),(1370,15237506057473788264470),(1374,227061365989443),(1383,14295531673),(1388,1477237308465479688),(1397,576527828351885332),(1399,208915733028972),(1402,549498534006267929),(1404,105015105847459),(1415,11437553315291882373142),(1428,115457138711699237825372215),(1430,8707894648615839498372),(1448,572019281996030039),(1449,8560050449808729768068),(1452,519972726879294641713184756069171007684674),(1453,7584096281),(1454,7969750128702631608452),(1455,25502294113),(1460,463918594066292761),(1461,465527381592427747897075036471949531414534),(1463,549505682241232981),(1467,1603343596529418276),(1470,1031424381300129846),(1478,132506520461478),(1482,208915800137787),(1484,69827109331000),(1485,8523817068),(1490,1540287703718486098),(1499,1116981778298609784),(1500,14647012050794166001670),(1519,207262640013320),(1524,4722915988551886102553),(1525,1117018612743422072),(1529,2576106208746360393272029276889094),(1532,11007107219),(1537,129757943210147),(1541,1540287703718486101),(1550,15369183365),(1554,855784546259722390),(1563,1117009816449097848),(1566,1860043274912604195),(1574,1715930838434611236),(1579,8188272737),(1581,11068532865424234455076),(1587,208915800137820),(1588,549494686453825577),(1601,69827109232696),(1602,14295531667)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446299 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10600985f90009 0x33407984211381 0x121c2ac8041102a 0x540f181a314e2) (w 0x1adc35480110eb6 0x1c1c38687110d1a 0x161c2df84050b3e 0x4c002800d09d2)) (q (w 0x9b4114401180c2 0x106199822d0a4e 0x18600981ab0009 0x176423880a7104d) (w 0x120c0a180bb0082 0xac43e9859100d2 0x8b43ad80610a4e 0x10140ba800d0666))) (q (q (w 0x192c00882b31122 0x1c4c30d87070e2a 0x1400985bf11ce 0x174c62d849a810b) (w 0x10943e987830176 0x192c20281751432 0x1adc30d87070e2a 0x13a40d187d50e1a)) (q (w 0x16fc47387130c72 0x25629380050026 0xacc199822d010a 0x25411f40858022) (w 0xccc00882b3010a 0x8d43e44011845a 0x9b42d789bb083e 0x1fc1644085826a)))) (q (q (q (w 0x4c3b98010812b 0x25e1c080ca8023 0x46c09d80ed0d5d 0x208204dcbb70786) (w 0x255c414809b012e 0x102c445870d0d6e 0x161c00284e905d2 0x4400681870026)) (q (w 0x26e0a08814812f 0x25e008800d012e 0x13a420580ef1115 0x400281a30026) (w 0x343bb809b012e 0x1cbc00240978022 0xa9a04bc0970026 0x208432583e50e0e))) (q (q (w 0xb8417286270f8a 0x188c48d847f033e 0xac406c81d30d6e 0x78c3ad852704da) (w 0x8b42c384e90022 0x3403088150666 0x11c404b80250026 0x141c3374025800a)) (q (w 0xc041e88aa30156 0x149c61e85731042 0x1aec1fd86bf0cce 0x29b454980150d66) (w 0x94000839500ae 0x4c2c3800508e2 0x960068333012e 0xc9c13c830d0cd5))))) (q (q (q (q (w 0x26e0068c37074a 0x26c007845f07b5 0x12bc4148c37151a 0x26e006801304ce) (w 0x24f204ec0250a41 0x1a5c34785f101fe 0x1af42f880fe8143 0xa5402b8a6318d2)) (q (w 0xb9462685a0814f 0x9545b540d9881a 0x144050855908e6 0x24406e80a70de2) (w 0x68c06c8057052a 0x1427480130b0e 0x14428b801480a3 0x8b4199809d1042))) (q (q (w 0x9404d8001012e 0x440068061102a 0x1427480131736 0x20f41e3836e801b) (w 0x340088081002e 0x442dd87328023 0x4c002800d047e 0x13843838aee801b)) (q (w 0x46002800d0026 0x19bc4b6821d16ed 0x8d409381290b62 0xa8424183f7104a) (w 0x192c38a86b71056 0x1c1c38682b104da 0x13843ad89150a4e 0x161c00287550fc6)))) (q (q (q (w 0x7c00680130b7a 0x3400287e30eaa 0x9741f0401f8026 0x29bc4a88303033e) (w 0x27f431481550a4e 0x1c5401e89eb0fd2 0x90c23880110d7e 0x3400285870b7a)) (q (w 0x90a008c01f0026 0x4c00f80110266 0x12008c005001a 0x161c00680110d9e) (w 0x3ac1ad40058026 0x9c440c400d818a 0x1d7a008c2890516 0xa8a009c29b052e))) (q (q (w 0x191432686150262 0x3740dd89690c7e 0xac4136829500ae 0x960ce8052803f) (w 0xf650e8a070bf5 0x14605a80bb0e89 0x14e27d841b0229 0x1863d681730ebd)) (q (w 0x12027c04f0621 0x3214355409188fa 0x1dec49181b11052 0x14371823f0532) (w 0x3fc34e872a812f 0x243c0d8877b0e52 0xeec04182df028a 0x20e43cd846906f6)))))) (q (q (q (q (q (w 0x2d642b882190836 0x245422484d50bde 0xfec38a85f110e6 0x1c0437b83f1081a) (w 0x2e642be89970dea 0x8fc37185870b76 0x20e04b8117000a 0x1e4c0d8882905e5)) (q (w 0x20e002823f0106 0x45c04bc5c7031d 0x36c5a940838106 0x12ac49181b104f2) (w 0x1407e80830f26 0x26e07f83bc8107 0x3f40098b99022d 0x207c02b809a813b))) (q (q (w 0x1bdc43987010be2 0x14f409c409b807e 0x12a410c879b0f16 0x1c540f182df0136) (w 0x13544cc83f10dea 0x1bdc43985bb122a 0x1407e8013007e 0x10ac059804c8137)) (q (w 0x1a7c04d83a90c0e 0x10345ac85db0836 0x26642248a7507e2 0x1bd438a85bb0b0e) (w 0x1bdc43987010be2 0x27407e8013007e 0x12440fb8432809b 0x21a41f884d513ba)))) (q (q (q (w 0x2dc0dc8999122a 0x1eac42284a90636 0x18d44398667009a 0xfc38086f70dfe) (w 0x4c0f185870b76 0x45c002809d01fa 0x26e2728914809b 0x1cc43a280b500f5)) (q (w 0x112451584e314ea 0x18d412d8b95048e 0x160437b88730e02 0x2e543cb407b8b8e) (w 0x160437b887300f6 0x3f4009804d0b8e 0x8640ed404d8106 0x14254887506aa))) (q (q (w 0x150c0ae407b907a 0x1254207839b0066 0x20f425487eb0ae2 0xce0028c37035a) (w 0x1eb43aa8077114d 0x12a40d687ea80ef 0x1ee002883d00f6 0x16f463387d90e0d)) (q (w 0x181c15483f100f6 0x119a03dc3bb0f5a 0x4d41b083f10836 0x1c4c39082ef18ce) (w 0xcc11b85bd0dce 0xeec03d8c3704ee 0x149c03b801f1042 0x1eb414a81e30b0e))))) (q (q (q (q (w 0x7e041804d022e 0x2d4c0e881cf04f1 0x1425589230362 0x7cc05183928067) (w 0xc540cc866b1456 0x12a424984911806 0x1dd2026c0050a46 0x1354276804d0136)) (q (w 0x21cc425844914ea 0x1c0437b87150c6a 0x1d7420388530dea 0x1ddc39285bb0066) (w 0xdaa019c5870ebe 0x248c0d886690b32 0x13600280cd0956 0x10427682e70bf9))) (q (q (w 0x84c093866d0fc2 0x8d409a859103ae 0x1a42d782a31376 0x1c3c32587150cee) (w 0x1d542df85870e0e 0x101429382b104da 0x192c38a80848083 0x1de1df823080d3)) (q (w 0x113c39086510305 0x1dc410842111aa 0xbe45f580690d46 0x135427684dd0ae2) (w 0x1045af85a3107a 0x149c13682b1080a 0x1dcc3aa87ad0f26 0x13406685870b7e)))) (q (q (q (w 0x1a6002801f0066 0x1fc03e82c905a1 0x7e40da80650052 0x1340348acf030e) (w 0x1400f8033019a 0x6c4002401f822e 0x1a625a80048067 0x1203dc4970009)) (q (w 0x124400240838926 0x26e2468004810b 0x1204ec48f0009 0x6b400240a189e2) (w 0x29e0da80048147 0x1205ac4950009 0x1bcc00240bb89de 0x3661a48004818b))) (q (q (w 0x1206dcb2d0009 0x247400240ed971a 0x3ce37d800481df 0x1207bcb7d0009) (w 0x2fac00240ff9806 0x4365528004820b 0x12088c8770009 0xbe4002411b91fe)) (q (w 0x4ae2b880048243 0x12098c4a90009 0x12ac00241338e8e 0x4de60e8004826b) (w 0x1209cc4bf0009 0x19a4002413d906e 0x16604880588283 0x120a1c3550009))))))) (q (q (q (q (q (q (w 0x5c400241458412 0x24604880d68293 0x1206bc13f0009 0x404002413f8472) (w 0x53e1d780048203 0x120aac1e70009 0x145c00f4005844e 0x1a400b401f8486)) (q (w 0x15f455e86f482bb 0x1f8c2dd87990532 0x2f7a0afc01f0ec6 0x45a0b0c57f00ae) (w 0x5820afc51702be 0x57a0b0c2d505ae 0x136026815f8486 0xa5c55e86f5007d))) (q (q (w 0x1f8c3cc804d0efe 0x34169403f803e 0x161c13c80a318ae 0x57c00f80cd026e) (w 0x1f8c00f403f807e 0x57c0b98117007e 0x292401fc08b003f 0x4ce0198132809b)) (q (w 0x4cc23683fd0e4d 0x3c408c415f803e 0x4e402f83cf063e 0x178c16e813b0192) (w 0xcc0ea81d1016a 0x17e00f813d0282 0x57c26a858716dd 0x13600f804d0116)))) (q (q (q (w 0x45a078c2970001 0x1a1c461404d809a 0x1ddc2d080bd0e1a 0x17c26a82e10b1a) (w 0xcc09980b50a4e 0x13440a83fd026a 0x1044dc405f803e 0xff43d687e30b7e)) (q (w 0x17c3c9801f102a 0x172c0574041809a 0x1060208116809b 0x442027c2eb009d) (w 0x7c13380f30056 0xae0198135016a 0x7c015889f005d 0x102c2cd870d1132))) (q (q (w 0x16ec09984d5007e 0x320c045402f8b0e 0xbe01780f1003e 0x7c01787f90f41) (w 0x102c0d9402f8b76 0xbe0178116807f 0x3ca02fc03303dd 0x186c05e80730032)) (q (w 0x1684383864b0e26 0x102c2c3813309aa 0x4d4019801f102a 0x1f8c3d685270562) (w 0x9e200cc02f0eaa 0x17c00c8777176e 0xac1a384f5099e 0x4d40198133016a))))) (q (q (q (q (w 0x20e40e24019805e 0x8641bb8149068a 0x4c40a1810d010a 0xbc020801f107a) (w 0x135429083fe8057 0x205441e8131021a 0x17e190801f005e 0x53427f87151401)) (q (w 0x1a9c383836506e2 0x96c5ca8a5f1056 0x161c3f1875509ca 0x16f429382b104da) (w 0xa541ec805f00e7 0x643c987ad0eee 0xf8c415405f805e 0x9b4272807311f6))) (q (q (w 0xac2de85270562 0x1eb43bb829500be 0xae01780190f26 0x209c10980c10121) (w 0x120c2d7821f11d6 0x208432586870702 0x168402e87070e1a 0x4c408684d50006)) (q (w 0x61c2c38755107a 0x1eb429382b10082 0xbc40a802b0816 0x16c202ec321003e) (w 0x49402fc5050e2a 0x20ac353896b0e0e 0x16f4272825b172a 0x1f8c3aa83d900ba)))) (q (q (q (w 0xac413680190f26 0x205420587ad0a4e 0x23a02ec01f005e 0x29c0828149176e) (w 0x50c095810d01fe 0xbc00f883d0262 0x17a020c041030e 0x25ac38381250252)) (q (w 0x96c5ca882b0d4e 0x17402085bd09ca 0x149c13682b10816 0x1d5400c87930056) (w 0x1eb400f88150fc6 0x1c9a00cc117005e 0x171c01f401f8816 0x90c28b80188057))) (q (q (w 0x17c40bc80108033 0x70c383871310d6 0x62008c019052a 0x6843ea402f9652) (w 0x18342e9851f0ece 0x49c07286090c16 0x2c3c21282a3046a 0x1c5461e83f30c72)) (q (w 0x1c1c389886b0c96 0x10142df89b90562 0x6413681c30b1a 0x10627289a0807f) (w 0x149a02ec24d074d 0x643cf875b0606 0x2e942ac8aa280bf 0x1ce00c868d0d7e)))))) (q (q (q (q (q (w 0xb4404f837d0085 0x10e00c815d04ce 0x10c04f83830bc5 0x10e00c815d04ce) (w 0x1d40e3823d0dcd 0x17fc12b820f0a06 0xdc2f985f5076e 0x100c421835d02de)) (q (w 0xd7c4c8801d00b2 0xdb4333867915b2 0x7600c8301008a 0xde15780e102ad) (w 0x7c203ac1610ec5 0x70c15b825900aa 0xc06a40558032 0x8141bd814f0a9e))) (q (q (w 0xa443dd408584ce 0x15642d580788123 0xa0414289650556 0x1bd4372886b0d7e) (w 0x35600c857f0602 0x57400b80851329 0x1f416440e1830e 0x2c4ce407d80fe)) (q (w 0x2a7c34785890b16 0x102c3f8803512e2 0x641c0830109ca 0xecc40488d48017) (w 0x1a3435f871513a2 0xd600c83010842 0x1a5203fc2991731 0x1c6c2d7823517e6)))) (q (q (q (w 0x1914320864d0d52 0xac4226826d0c7e 0x5d42df8587080a 0xee40a283d681cb) (w 0x106c0728b0f01a6 0x149c1ef82b1089a 0xcc0ae80ed0372 0x10142df8587060a)) (q (w 0x1fc3f1875502ea 0x400a82b30032 0x101401c823f0e4e 0x319c272810a8073) (w 0x16fc202803900ff 0x33408d40398032 0xcc0ae813701e6 0x101403f80e58002))) (q (q (w 0xe600c85bf0072 0x17ac2d7821d1421 0x18fc32188030c9a 0x70c29387fb0562) (w 0x2e6203fc019052a 0x2a8431740f18026 0x88c00885a28217 0xae450883510342)) (q (w 0xacc0e182950216 0x3c41168333002a 0x6420280390b7e 0xe42df8405015e) (w 0x108438f89a68023 0x412078c0190386 0xefc56780ef00ee 0x205203bc821019a))))) (q (q (q (q (w 0x149c0788077007e 0x315c07e81e30b7e 0xccc00a81730b0e 0xe40088c57045a) (w 0xe420280af0b0e 0x17400c40118b7e 0x1c01380d68073 0x99c0888039053a)) (q (w 0xcc0ae813f01da 0x1e008823f0002 0x13941818be90ec1 0xfe00c85bd0b0e) (w 0xfc02ec86d0f2d 0x1d5c004403f800e 0x16bc27184e50426 0x1c7432888730cee))) (q (q (w 0x9b401787210e32 0x149c3d687550fc6 0xfc00080330202 0x442c380070b7a) (w 0x1c04b80e4800f 0x1c0b980e500be 0x2aa41d5854a800f 0x2dc39280551486)) (q (w 0xef453a833b0bde 0x70c00d85071096 0x21ac03a80110b0e 0x21cc38086350dea) (w 0x1c009857b0dee 0x1782004c0190b76 0x1444428a1d02da 0x7040de840d0ece)))) (q (q (q (w 0x26e4428844914ea 0x24396875f016e 0x1bdc2f8863510e6 0x16ec03a857b0e02) (w 0x6400385870026 0x5403f82b28013 0x10f2004c0070012 0x2b3c1e481210146)) (q (w 0x13541f8840b0116 0x1bdc439884b077a 0x1c004858710a6 0x6fa017c5bb0022) (w 0x3dc0748065012a 0x2b3c1ad81f9014e 0x1eac00f87a1019a 0x1c0f18009005e))) (q (q (w 0x40c341402f8022 0x2be40ad82c8807f 0x3cc5db82410d72 0xbc41e82790192) (w 0x2b3c003817303c6 0x23aa028c0090022 0xf0c4108aeb007e 0x102c13c80b300a2)) (q (w 0x5cc2c38acf00d6 0x540e180110012 0xfe00c8007005e 0xc044ce8a5d161d) (w 0x464035882101a6 0x2b403283c90786 0x41404786b900fa 0x149c01f80a704ee)))))))) (q (q (q (q (q (q (q (w 0xbc00a883d0386 0x440048173030e 0x1e7c00c800703c6 0xc2003c019000e) (w 0x64019815d115a 0x15e437a86bf0002 0x212004c23f0b92 0x99c0888685059a)) (q (w 0x4008c03302ba 0x26003823f0012 0x8cc05b85570c8d 0x17240e1801b1422) (w 0x18d443987610032 0x1bd438086f710d6 0x1d42e489390322 0x5600c80090026))) (q (q (w 0x1d8400c873101cd 0x1e41a880d0805f 0x9b449a82890556 0x21ac31a80d5005e) (w 0x542bf86f50e02 0x4c0e184fb00ea 0x6400380090036 0x15541e080908013)) (q (w 0x319c272867f09c6 0x21cc37a82990f62 0x642e385790dee 0x1c43680470ec2) (w 0x443d540098012 0x1e5c5438c5710da 0x5600480070ef6 0x92017c47b0f2d)))) (q (q (q (w 0x29d42e880590cf6 0x41a012c3310892 0x102c0a3839105b2 0x218402b85dd017a) (w 0x28405d89dc8063 0xfe03c82fd00f6 0x54c03988390f65 0x1e8c3d584fb0706)) (q (w 0x2772023c0070522 0x45405080bb05fa 0x81404381890a9a 0x2302028c007058e) (w 0xe3407b812d01f2 0x14403c803f05fa 0x1b741708361008e 0xa443d1830107a2))) (q (q (w 0x1e5c61e80310f42 0x15c00387ab005e 0x1c042f886f50ebe 0x15fc37f86670dee) (w 0x6400a80130012 0x422004c00900ba 0x19142f5861506a2 0x4e00c80570c86)) (q (w 0x2b3c045802b01c9 0x5600480010066 0x19540a8823b0575 0x241c3b38289126a) (w 0xbfc2028a750e12 0x1bdc43586bf10e6 0xa5c42981910dea 0x54003801b0386))))) (q (q (q (q (w 0x315a015c0190b92 0x2a2015c02b150e 0x19404c82d1070a 0xf240fc80a70052) (w 0xa60c380cd159e 0x35415580a50f75 0xa5c0e1811f025e 0x102c148801b09f6)) (q (w 0x640f180290116 0x6c2e380408037 0xa404582970816 0x14ec041401b83c6) (w 0xbe35c812f0a72 0x11ac001805b01b5 0x79407d805105b6 0x2fe401782c7040a))) (q (q (w 0x1ff43d5840b0522 0xa404581870f2e 0x54015801b03c6 0x142001c0070012) (w 0xb4416381e506e6 0x29c07b8277011e 0x102c3fe87ab0006 0x22c0c3801b0f2e)) (q (w 0x2400a81e30052 0xa42001c0070056 0xdcc1684009800e 0x44401982790226) (w 0x640038267013e 0x1ddc5ad823f02ba 0x560018001018a 0x1854049804b0045)))) (q (q (q (w 0x18bc3198c3d0c32 0x1bbc49a86470c5a 0x1014009852704da 0x5414a8333045a) (w 0x6400182b302ea 0x4e00a8405009a 0x565b482911041 0x4c291801100e2)) (q (w 0x640018777000e 0xb440fd80828023 0x5540e688390e72 0x6e00c80330492) (w 0x116c10a8005065d 0xc7c168883908ae 0x6c03c82fd071a 0x30dc06780c7000e))) (q (q (w 0x16001803304f2 0x6e136806d0519 0x80c1cc809908d5 0x22400d81b90186) (w 0x81416582cd070a 0x205413c80050556 0x2441080dd15ea 0xcc29384e50b1a)) (q (w 0x1d543bb80070026 0xc008883d0fc6 0x1400a8000800b 0x6400380030eee) (w 0x1eb2002c007040e 0xc0038005040e 0xe0406f83dc800b 0xc042c6826d080a)))))) (q (q (q (q (q (w 0xb42008c0190386 0xa7c10d4013811e 0xb3c1c1825100f2 0x77c00985e302fa) (w 0x1400385230086 0xfac2e140158032 0x2c404c812d0a9e 0x22400d80d30232)) (q (w 0x8141b982cb059a 0x41400a82ab058e 0x33413c80a3014e 0x3940e1801100d6) (w 0x1f8c3aa80070a46 0x2441080050a4e 0x72008c0190006 0x198c33b86a9011a))) (q (q (w 0x1c3c3888045083a 0x2d7c424880d0e1a 0x20f41b684e50b96 0x208418080370022) (w 0x1014293858d0012 0x3f400387550fc6 0x81c00c8003000a 0x1407e8061000e)) (q (w 0x9dc00940098006 0x61c01780a7020a 0x148c070800302e6 0x4600280070012) (w 0x1b0c60580530949 0x2241bd8021111a 0x4415582050596 0xa4420588210602)))) (q (q (q (w 0x39401481c30116 0x1c0c3852301c2 0x149c13687e30eaa 0x1400481730f5a) (w 0xa2008c0190006 0x1400380cd0236 0x11e41b440138012 0x192c43f83710306)) (q (w 0x98406080b905c6 0x168400580cb0e0e 0x4c045840b0702 0xa444108301008a) (w 0x1634008883d09ca 0x1d543f1852704da 0x240b981870f5a 0x640038003000a))) (q (q (w 0x153c04c80628007 0x44408d8039004e 0x4fc076826700d2 0x36403740058066) (w 0x262b98002800f 0x2e001877309a1 0x2e00585670005 0x1354082808f0a99)) (q (w 0x21e42d1827902d6 0x1a8c3838361019a 0x203441e84fb00d6 0x2d4448084f9006a) (w 0x1dcc00488210842 0x16fc2c3802d026e 0x6400584050006 0xa005c00b02e6))))) (q (q (q (q (w 0xf2005c00b03d6 0x38c0a540119772 0x21ec4b2860d13f6 0x1d843b68767042e) (w 0x161c13d80b705fe 0x1afc32583fb0002 0x1c0431a86f50e2a 0x21cc48a80050012)) (q (w 0x1c9c2dd85790dee 0xd5a009c0190006 0x1db43e7829b0022 0x1d401240118f76) (w 0x15c14d86dd07a2 0x199c37b88730016 0x6418085790dfe 0xa4c4f683a4802b))) (q (q (w 0x11ac08e82e10302 0x25541b080891226 0x106c00a8763017e 0x6f40088301100a) (w 0x4c01d81b90382 0x21cc33384490012 0x1bdc37f87150be2 0xfec20686f50e02)) (q (w 0x16ec393857907e2 0x22c00280010016 0x1600c8003003e 0x13541dd80ff0cad) (w 0x1c9c428881f07e2 0x5c14d80150686 0x2c0028775047e 0x6400f808b0b76)))) (q (q (q (w 0xb340874005812e 0x2c001811d0596 0x5142a284648023 0x2c001846908d6) (w 0x3c1ce807a8027 0x76413c88390026 0x23040aa81050d5e 0x52c4888123041a)) (q (w 0x15641d6841b0b52 0x128c25280d30ab6 0x192c34686bf042e 0xc0400580030a4e) (w 0x1bc00840138032 0x94c1d284110802 0x9e41d1819903da 0x56461240158016))) (q (q (w 0x1bc008849d05a2 0x1ec05a80a10a82 0x5413b8c37018e 0x18b432f83d105c2) (w 0x2c3bb80570026 0x1d6c0f180671042 0x4e00c800304f6 0x119404d809d0aa1)) (q (w 0x9e400583a1074a 0x72c16840158006 0x103c037863b0022 0x21c00a800f0822) (w 0xc13c8105105e 0x564149400f8016 0x244200ac00305a2 0xecc1d885a90aba))))))) (q (q (q (q (w 0x4414980d3156a 0x30dc0cb820d000e 0x192c346800f04ee 0x5e00c80030a4e) (w 0x2d400885410029 0x9dc063807b000e 0x197c1e882e1001e 0x19c00981b9002e)) (q (w 0x1d6c3bb805703c6 0x2084180800304f6 0x29c45040078032 0x13c2eb4007800e) (w 0x109c1ab8c3d0cca 0x13b426e86830d12 0x2f420584c9153e 0x2ac003881507de))) (q (q (w 0x149c00488210602 0x1f8c3aa87770a46 0xc13d80050eb6 0x1e7c41e40078032) (w 0x64001827b0eb6 0xc2b38005000e 0x19aa002c00303d6 0xf2400683a30146)) (q (w 0x2c00180cd159e 0xfb41f5846a800f 0x2d740588465025a 0x414075808f01ea) (w 0xb409b804904f2 0x2600581870006 0x1ec06d831d08d5 0x25c454f84d50836)))) (q (q (w 0xe0400480b304ee 0x102c00f88210602 0x61c09b85730116 0x1c001800b0092) (w 0x2600c8587000a 0x4004879f0101 0x2c0028007005a 0xc0f580190006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h22 h36 h44 h52 h58 h59 h62 h92 h93 h94 h100 h122 h123 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2446299 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4125,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1012,(R u62 Z2343 62),Z3388⟩,⟨(R u71 Z327 71),Z1355,(R (R Z2563 u52 52) u58 58),Z3706⟩,⟨Z557,(R u36 Z1773 36),Z2811,Z3864⟩,⟨(R u96 Z794 96),(R u57 Z2067 57),(R (R (R Z3077 u44 44) u52 52) u59 59),Z3986⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4144,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u22 Z1083 22),Z2388,Z3477⟩,⟨Z386,(R Z1469 u30 30),(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R Z598 u92 92),(R u101 Z1891 101),Z2858,Z3886⟩,⟨(R u22 Z876 22),(R (R Z2166 u105 105) u122 122),(R u62 (R (R Z3183 u30 30) u58 58) 62),Z4041⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4166,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1163 71),Z2435,Z3575⟩,⟨(R u14 Z458 14),(R u96 Z1585 96),(R Z2698 u100 100),Z3786⟩,⟨(R (R u14 Z677 14) u30 30),(R u101 Z1933 101),Z2898,Z3923⟩,⟨Z924,Z2255,Z3269,(R Z4060 u93 93)⟩⟩,⟨⟨Z184,Z1215,Z2474,Z3653⟩,⟨Z512,Z1712,(R u22 Z2766 22),Z3828⟩,⟨(R u71 Z746 71),Z2011,(R u123 (R u121 Z3026 121) 123),(R Z3944 u93 93)⟩,⟨Z969,(R u37 Z2290 37),Z3328,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4131,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1021 u92 92),(R u14 Z2347 14),Z3424⟩,⟨Z334,(R Z1365 u59 59),Z2579,Z3712⟩,⟨(R Z571 u44 44),(R u36 Z1822 36),Z2824,Z3874⟩,⟨(R u96 Z804 96),(R u57 Z2080 57),(R u62 (R u57 Z3110 57) 62),Z3991⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4149,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u22 Z1097 22) u30 30),Z2401,Z3505⟩,⟨(R u1 Z402 1),Z1473,Z2674,Z3762⟩,⟨(R u14 Z609 14),(R u101 Z1898 101),Z2867,Z3899⟩,⟨(R u90 Z892 90),Z2170,Z3231,Z4045⟩⟩,⟨⟨(R u36 Z154 36),(R u71 Z1171 71),Z2450,Z3586⟩,⟨(R u90 Z480 90),(R Z1605 u93 93),(R u37 Z2719 37),Z3792⟩,⟨(R u7 Z713 7),(R u101 Z1938 101),(R Z2907 u128 128),Z3927⟩,⟨Z938,Z2262,(R u62 Z3276 62),Z4083⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z1227,(R Z2484 u128 128),Z3660⟩,⟨Z520,(R u36 Z1726 36),(R u62 (R u22 Z2771 22) 62),Z3833⟩,⟨Z754,Z2025,(R u123 (R u121 Z3036 121) 123),Z3950⟩,⟨Z975,(R u101 Z2304 101),Z3334,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u22 Z1028 22),Z2366,Z3433⟩,⟨(R u7 Z343 7),(R u123 Z1385 123),(R (R Z2588 u113 113) u122 122),Z3719⟩,⟨Z581,(R (R (R u36 Z1842 36) u44 44) u52 52),Z2833,Z3878⟩,⟨Z833,(R (R Z2140 u44 44) u58 58),(R u57 Z3117 57),Z3995⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4154,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1137 7),Z2411,Z3512⟩,⟨(R (R Z436 u89 89) u105 105),Z1566,Z2682,Z3774⟩,⟨(R u14 Z653 14),(R u37 Z1906 37),(R Z2884 u52 52),(R Z3907 u93 93)⟩,⟨(R u90 Z905 90),(R (R Z2194 u44 44) u59 59),(R Z3236 u59 59),(R Z4051 u93 93)⟩⟩,⟨⟨Z158,Z1177,(R Z2461 u44 44),Z3596⟩,⟨(R Z488 u78 78),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R u101 Z2742 101),Z3820⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1962 7) 37),(R Z2911 u128 128),Z3931⟩,⟨Z947,(R Z2271 u100 100),Z3318,Z4088⟩⟩,⟨⟨(R u7 Z305 7),(R u57 Z1251 57),(R u57 Z2490 57),Z3666⟩,⟨Z526,Z1731,Z2791,Z3841⟩,⟨Z765,(R u36 Z2030 36),(R u123 (R u121 Z3040 121) 123),Z3954⟩,⟨(R Z995 u52 52),Z2329,Z3339,Z4117⟩⟩⟩,⟨⟨⟨⟨Z35,Z4140,Z35,Z35⟩,(R (R (R Z1073 u69 69) u86 86) u93 93),(R (R Z2381 u78 78) u126 126),Z3452⟩,⟨(R u71 Z367 71),Z1404,Z2594,Z3733⟩,⟨(R Z593 u92 92),(R u37 Z1879 37),Z2839,Z3882⟩,⟨Z864,Z2156,(R u62 Z3161 62),Z4036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4159,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1148 7),Z2418,Z3534⟩,⟨(R u14 Z447 14),Z1572,Z2691,Z3780⟩,⟨(R u14 Z663 14),(R u37 Z1912 37),Z2889,Z3919⟩,⟨Z917,(R Z2218 u105 105),(R (R Z3261 u125 125) u128 128),(R Z4056 u93 93)⟩⟩,⟨⟨Z162,(R u22 Z1194 22),Z2466,Z3620⟩,⟨Z499,(R u37 (R u1 Z1677 1) 37),(R u62 Z2758 62),Z3824⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z2926 57),Z3937⟩,⟨Z954,Z2276,Z3323,Z4092⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u57 Z2503 57),Z3675⟩,⟨Z544,Z1758,(R (R Z2805 u86 86) u126 126),Z3860⟩,⟨Z776,Z2052,(R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59),Z3959⟩,⟨Z1002,(R u14 Z2336 14),Z3382,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1017 u92 92),(R u14 Z2344 14),Z3390⟩,⟨(R u71 Z328 71),Z1358,(R (R Z2565 u52 52) u58 58),Z3707⟩,⟨(R Z568 u44 44),(R Z1813 u100 100),Z2813,Z3866⟩,⟨(R u96 Z801 96),(R u57 Z2070 57),(R u123 Z3086 123),Z3988⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u22 Z1089 22),Z2389,Z3479⟩,⟨Z387,(R Z1470 u30 30),(R (R Z2618 u52 52) u59 59),Z3758⟩,⟨Z599,(R u101 Z1892 101),Z2859,Z3888⟩,⟨(R u22 Z877 22),(R (R Z2167 u105 105) u122 122),(R u62 (R (R Z3184 u30 30) u58 58) 62),Z4042⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1165 71),Z2437,Z3577⟩,⟨(R u90 Z469 90),(R u96 Z1586 96),Z2700,Z3787⟩,⟨(R (R u14 Z678 14) u30 30),(R u101 Z1934 101),Z2901,Z3924⟩,⟨Z926,Z2256,Z3270,(R Z4061 u93 93)⟩⟩,⟨⟨(R Z189 u100 100),(R u96 Z1217 96),Z2476,Z3654⟩,⟨Z514,(R u36 Z1723 36),(R u62 Z2767 62),Z3829⟩,⟨(R u71 Z748 71),(R u36 Z2022 36),(R u123 (R u121 Z3027 121) 123),Z3946⟩,⟨Z970,(R u37 Z2291 37),Z3330,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4132,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1022 u92 92),(R u62 (R u14 Z2348 14) 62),Z3427⟩,⟨(R u7 Z338 7),(R Z1366 u59 59),Z2580,Z3713⟩,⟨(R Z572 u44 44),(R u36 Z1825 36),Z2829,Z3875⟩,⟨Z811,Z2086,(R u62 (R u57 Z3111 57) 62),Z3992⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4150,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u22 Z1098 22) u30 30),Z2404,Z3506⟩,⟨Z410,Z1553,Z2677,Z3763⟩,⟨Z638,(R u101 Z1899 101),(R Z2880 u52 52),Z3900⟩,⟨Z894,Z2188,(R Z3232 u59 59),Z4046⟩⟩,⟨⟨Z155,(R u71 Z1172 71),(R Z2456 u44 44),Z3589⟩,⟨Z481,(R u96 (R u94 Z1634 94) 96),Z2722,Z3801⟩,⟨(R u7 Z714 7),(R u101 Z1939 101),Z2908,Z3928⟩,⟨Z940,Z2265,(R u62 Z3278 62),Z4085⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u96 Z1228 96),(R Z2485 u128 128),Z3661⟩,⟨Z522,(R u36 Z1727 36),(R u22 Z2772 22),Z3835⟩,⟨Z758,Z2026,(R u123 (R u121 Z3037 121) 123),Z3951⟩,⟨(R Z992 u52 52),(R u101 Z2311 101),Z3335,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u22 Z1032 22),(R (R Z2378 u78 78) u126 126),Z3434⟩,⟨Z360,(R (R Z1388 u89 89) u92 92),(R (R Z2589 u113 113) u122 122),Z3721⟩,⟨Z583,(R (R (R u36 Z1843 36) u44 44) u52 52),Z2834,Z3879⟩,⟨(R u65 Z840 65),(R (R Z2141 u44 44) u58 58),(R u57 Z3118 57),Z3996⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4155,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1139 7),Z2412,Z3514⟩,⟨Z440,Z1568,Z2684,Z3775⟩,⟨(R u14 Z656 14),(R u37 Z1908 37),(R Z2885 u52 52),(R Z3908 u93 93)⟩,⟨Z906,(R (R Z2195 u44 44) u59 59),(R u123 Z3255 123),(R Z4052 u93 93)⟩⟩,⟨⟨(R u36 Z159 36),Z1182,Z2462,Z3611⟩,⟨Z493,Z1659,(R (R Z2748 u113 113) u125 125),Z3821⟩,⟨(R u7 Z723 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z2923 57),Z3932⟩,⟨Z948,(R Z2273 u100 100),Z3319,Z4089⟩⟩,⟨⟨(R u7 Z306 7),(R u57 Z1253 57),(R u57 Z2493 57),Z3668⟩,⟨Z529,Z1732,(R (R Z2801 u86 86) u126 126),Z3854⟩,⟨(R u14 Z769 14),Z2031,(R u123 (R u121 Z3041 121) 123),Z3955⟩,⟨(R Z996 u52 52),Z2330,Z3351,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4141,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1074 u69 69) u86 86) u93 93),Z2382,Z3458⟩,⟨(R u71 Z368 71),Z1414,Z2610,Z3735⟩,⟨(R Z595 u92 92),(R u37 Z1880 37),Z2841,Z3883⟩,⟨(R u22 Z865 22),Z2158,(R u62 (R Z3179 u58 58) 62),Z4037⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4161,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),Z2430,Z3543⟩,⟨(R u14 Z451 14),(R Z1577 u32 32),(R Z2694 u100 100),Z3782⟩,⟨(R u14 Z665 14),(R u37 Z1913 37),Z2892,Z3920⟩,⟨Z919,Z2250,(R u62 Z3265 62),(R Z4057 u93 93)⟩⟩,⟨⟨Z178,(R u22 Z1195 22),Z2468,Z3632⟩,⟨Z500,(R u37 (R u1 Z1678 1) 37),(R u22 Z2760 22),Z3825⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2927 57),Z3938⟩,⟨Z964,(R u37 Z2278 37),Z3324,Z4093⟩⟩,⟨⟨(R u71 Z319 71),Z1341,Z2511,Z3689⟩,⟨Z545,(R Z1760 u100 100),Z2806,Z3861⟩,⟨(R Z783 u32 32),Z2057,(R (R (R Z3074 u52 52) u58 58) u59 59),Z3982⟩,⟨Z1003,(R u62 (R u14 Z2339 14) 62),Z3384,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4127,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1018 u92 92),(R u62 (R u14 Z2345 14) 62),Z3397⟩,⟨(R u71 Z330 71),(R Z1363 u59 59),(R Z2566 u58 58),Z3708⟩,⟨(R Z569 u44 44),(R Z1814 u100 100),Z2815,Z3868⟩,⟨Z802,(R u57 Z2074 57),(R (R (R Z3104 u92 92) u122 122) u128 128),Z3989⟩⟩,⟨⟨⟨Z61,Z4147,Z61,Z61⟩,(R u22 Z1092 22),Z2392,Z3500⟩,⟨(R u1 Z389 1),(R Z1471 u30 30),(R (R Z2619 u52 52) u59 59),Z3759⟩,⟨(R u14 Z602 14),(R u101 Z1895 101),Z2861,Z3895⟩,⟨Z880,(R (R Z2168 u105 105) u122 122),Z3211,Z4043⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1167 71),Z2438,Z3578⟩,⟨Z470,(R u96 Z1588 96),(R u37 Z2703 37),Z3789⟩,⟨Z705,(R u101 Z1936 101),Z2904,Z3925⟩,⟨Z932,Z2259,Z3272,(R Z4062 u93 93)⟩⟩,⟨⟨(R Z190 u100 100),(R u96 Z1225 96),Z2479,Z3656⟩,⟨Z515,(R u36 Z1724 36),(R u62 (R u22 Z2768 22) 62),Z3830⟩,⟨(R u71 Z749 71),(R u36 Z2023 36),(R u123 (R u121 Z3028 121) 123),Z3947⟩,⟨Z972,(R u37 Z2294 37),Z3331,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u62 (R u14 Z2349 14) 62),Z3430⟩,⟨(R u7 Z340 7),(R Z1367 u59 59),Z2583,Z3716⟩,⟨Z573,(R u36 Z1831 36),Z2830,Z3876⟩,⟨(R u1 Z814 1),Z2117,(R u62 (R u57 Z3112 57) 62),Z3993⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4152,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u22 Z1102 22) u30 30),Z2406,Z3508⟩,⟨(R u65 Z415 65),Z1564,Z2678,Z3764⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u101 Z1901 101),(R Z2881 u52 52),Z3905⟩,⟨(R u90 Z899 90),(R (R Z2191 u44 44) u59 59),(R Z3233 u59 59),Z4047⟩⟩,⟨⟨(R u36 Z156 36),(R u71 Z1174 71),(R Z2458 u44 44),Z3591⟩,⟨(R u90 Z482 90),(R u96 (R u94 Z1635 94) 96),(R u101 Z2729 101),Z3805⟩,⟨(R u7 Z716 7),(R u101 Z1940 101),(R Z2909 u128 128),Z3929⟩,⟨Z944,Z2268,Z3281,Z4086⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R u57 Z1248 57),(R Z2486 u128 128),Z3663⟩,⟨Z523,(R u36 Z1728 36),(R u62 (R u22 Z2773 22) 62),Z3837⟩,⟨(R u14 Z759 14),(R u36 Z2028 36),(R u123 (R u121 Z3038 121) 123),Z3952⟩,⟨(R Z993 u52 52),(R u101 Z2317 101),Z3337,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4137,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1062,(R (R Z2379 u78 78) u126 126),Z3437⟩,⟨(R u71 Z365 71),Z1402,(R (R Z2591 u113 113) u122 122),Z3722⟩,⟨Z587,(R (R (R u36 Z1844 36) u44 44) u52 52),Z2836,Z3880⟩,⟨(R u65 Z849 65),(R Z2142 u58 58),(R u57 Z3123 57),Z3998⟩⟩,⟨⟨⟨Z88,Z4157,Z88,Z88⟩,(R u7 Z1145 7),Z2414,Z3515⟩,⟨(R u14 Z441 14),Z1569,Z2686,Z3776⟩,⟨(R u14 Z659 14),(R u37 Z1910 37),Z2886,Z3913⟩,⟨(R u90 Z910 90),(R Z2196 u59 59),(R u123 Z3256 123),(R Z4054 u93 93)⟩⟩,⟨⟨(R u36 Z160 36),(R u22 Z1183 22),Z2463,Z3612⟩,⟨Z496,(R u37 (R u1 Z1666 1) 37),Z2753,Z3822⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z2924 57),Z3933⟩,⟨Z950,(R Z2274 u100 100),Z3321,Z4090⟩⟩,⟨⟨(R u7 Z315 7),(R u57 Z1254 57),(R u57 Z2497 57),Z3670⟩,⟨Z531,Z1737,(R (R Z2803 u86 86) u126 126),Z3858⟩,⟨(R u14 Z771 14),Z2035,(R u123 Z3050 123),Z3956⟩,⟨Z999,(R u62 Z2332 62),Z3353,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4142,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u22 Z1077 22),Z2383,Z3463⟩,⟨(R u71 Z369 71),(R (R Z1417 u26 26) u32 32),Z2613,Z3752⟩,⟨(R Z596 u92 92),(R u37 (R Z1888 u5 5) 37),Z2850,Z3884⟩,⟨Z868,Z2161,(R u62 (R (R Z3180 u30 30) u58 58) 62),Z4039⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4162,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1151,Z2432,Z3572⟩,⟨(R u14 Z453 14),(R Z1578 u32 32),(R Z2696 u100 100),Z3783⟩,⟨(R (R u14 Z675 14) u30 30),Z1931,Z2895,Z3921⟩,⟨Z921,Z2252,(R u62 Z3266 62),(R Z4058 u93 93)⟩⟩,⟨⟨Z179,(R u22 Z1198 22),Z2470,Z3635⟩,⟨Z503,(R u101 (R u65 Z1692 65) 101),(R u62 (R u22 Z2762 22) 62),Z3826⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z2928 57),Z3940⟩,⟨Z966,(R u37 Z2281 37),Z3325,Z4094⟩⟩,⟨⟨(R u71 Z320 71),Z1346,Z2541,Z3690⟩,⟨Z546,(R Z1761 u100 100),Z2807,Z3862⟩,⟨(R u96 Z790 96),(R Z2059 u100 100),(R (R (R Z3075 u44 44) u58 58) u59 59),(R Z3983 u93 93)⟩,⟨Z1006,(R u62 Z2341 62),Z3385,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4130,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1020 u92 92),(R u62 Z2346 62),Z3410⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1364 u59 59),(R (R Z2567 u52 52) u58 58),Z3710⟩,⟨(R Z570 u44 44),(R u36 Z1819 36),Z2817,Z3873⟩,⟨(R u96 Z803 96),(R u57 Z2076 57),(R u62 (R u57 Z3106 57) 62),Z3990⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4148,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u22 Z1095 22),Z2394,Z3501⟩,⟨(R u1 Z396 1),(R Z1472 u30 30),(R Z2643 u113 113),Z3760⟩,⟨(R u14 Z605 14),(R u101 Z1896 101),Z2862,Z3896⟩,⟨(R u22 Z883 22),(R Z2169 u122 122),Z3219,Z4044⟩⟩,⟨⟨Z141,(R u71 Z1169 71),Z2443,Z3579⟩,⟨(R u90 Z476 90),(R u96 Z1589 96),(R u37 Z2716 37),Z3791⟩,⟨(R u7 Z710 7),(R u101 Z1937 101),(R Z2906 u128 128),Z3926⟩,⟨Z935,Z2261,(R u62 Z3275 62),(R Z4064 u93 93)⟩⟩,⟨⟨(R Z191 u100 100),(R u96 Z1226 96),(R Z2482 u128 128),Z3658⟩,⟨Z519,(R u36 Z1725 36),(R u62 Z2770 62),Z3832⟩,⟨(R u71 Z751 71),(R u36 Z2024 36),(R u123 (R u121 Z3029 121) 123),Z3949⟩,⟨Z973,Z2299,Z3333,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u22 Z1025 22),Z2356,Z3432⟩,⟨(R u7 Z341 7),Z1384,Z2586,Z3718⟩,⟨Z577,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2832,Z3877⟩,⟨(R u1 Z830 1),(R (R Z2138 u44 44) u58 58),(R u57 Z3116 57),Z3994⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4153,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2409,Z3509⟩,⟨(R u65 Z418 65),Z1565,Z2680,Z3773⟩,⟨(R (R (R Z650 u69 69) u78 78) u93 93),(R u101 (R Z1904 u69 69) 101),Z2883,Z3906⟩,⟨(R u90 Z904 90),(R (R Z2193 u44 44) u59 59),(R Z3234 u59 59),Z4049⟩⟩,⟨⟨(R u36 Z157 36),(R u71 Z1175 71),(R Z2460 u44 44),Z3593⟩,⟨(R u90 Z486 90),(R u96 (R u94 Z1646 94) 96),(R u101 Z2736 101),Z3809⟩,⟨(R u7 Z720 7),(R u101 Z1941 101),(R Z2910 u128 128),Z3930⟩,⟨Z945,(R Z2270 u100 100),(R Z3289 u32 32),Z4087⟩⟩,⟨⟨(R (R (R Z298 u69 69) u78 78) u86 86),(R u57 Z1250 57),(R Z2487 u128 128),Z3665⟩,⟨Z525,Z1729,Z2780,Z3840⟩,⟨(R u14 Z762 14),(R u36 Z2029 36),(R u123 (R u121 Z3039 121) 123),Z3953⟩,⟨(R Z994 u52 52),(R (R Z2325 u105 105) u125 125),Z3338,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4139,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1070 u69 69) u86 86) u93 93),(R (R Z2380 u78 78) u126 126),Z3439⟩,⟨(R u71 Z366 71),Z1403,(R (R Z2592 u113 113) u122 122),Z3724⟩,⟨Z590,(R u37 Z1873 37),Z2837,Z3881⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2143 u44 44) u58 58),(R u57 Z3124 57),(R Z4034 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4158,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1146 7),Z2415,Z3531⟩,⟨Z444,Z1571,Z2688,Z3778⟩,⟨(R u14 Z661 14),(R u37 Z1911 37),Z2888,Z3914⟩,⟨(R Z913 u86 86),Z2201,Z3257,(R Z4055 u93 93)⟩⟩,⟨⟨(R u36 Z161 36),(R u22 Z1186 22),Z2465,Z3613⟩,⟨Z497,(R u37 (R u1 Z1672 1) 37),(R u22 Z2757 22),Z3823⟩,⟨Z728,(R u37 (R u7 Z1974 7) 37),(R u57 Z2925 57),Z3934⟩,⟨Z952,(R Z2275 u100 100),Z3322,Z4091⟩⟩,⟨⟨(R u7 Z316 7),(R u94 (R u90 Z1331 90) 94),(R u57 Z2499 57),Z3674⟩,⟨Z541,Z1755,(R (R Z2804 u86 86) u126 126),Z3859⟩,⟨(R u14 Z773 14),Z2051,Z3052,Z3957⟩,⟨Z1000,(R u62 Z2335 62),Z3357,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4143,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u22 Z1080 22),Z2385,Z3469⟩,⟨(R u71 Z370 71),(R Z1468 u30 30),(R (R Z2615 u52 52) u59 59),Z3754⟩,⟨(R Z597 u92 92),(R u101 Z1889 101),Z2855,Z3885⟩,⟨(R u22 Z871 22),(R (R Z2164 u105 105) u122 122),(R u62 (R (R Z3181 u30 30) u58 58) 62),Z4040⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4164,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),Z2434,Z3574⟩,⟨Z455,(R u96 Z1584 96),(R Z2697 u100 100),Z3784⟩,⟨(R (R u14 Z676 14) u30 30),(R u101 Z1932 101),Z2897,Z3922⟩,⟨Z922,Z2253,(R u62 Z3267 62),(R Z4059 u93 93)⟩⟩,⟨⟨Z181,(R u96 Z1213 96),Z2472,Z3652⟩,⟨Z509,(R u101 (R u65 Z1698 65) 101),(R u62 Z2764 62),Z3827⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z2000 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3943⟩,⟨Z967,(R u37 Z2285 37),Z3327,Z4095⟩⟩,⟨⟨(R u71 Z321 71),Z1349,(R (R Z2562 u52 52) u58 58),Z3703⟩,⟨Z554,Z1765,Z2808,Z3863⟩,⟨Z791,(R Z2060 u100 100),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3985⟩,⟨Z1008,(R u14 Z2342 14),Z3386,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
