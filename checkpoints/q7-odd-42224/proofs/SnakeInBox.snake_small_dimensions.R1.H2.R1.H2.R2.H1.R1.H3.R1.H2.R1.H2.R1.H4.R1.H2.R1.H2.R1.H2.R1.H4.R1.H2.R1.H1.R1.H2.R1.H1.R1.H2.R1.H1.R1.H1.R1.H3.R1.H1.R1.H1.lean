import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s1662487 : Store4 := (node (node (node (node (node (lf 286725) (lf 35737416622125) (lf 8389369941) (lf 138550679928886)) (node (lf 7748434236364146507923) (lf 35738356244535) (lf 16040911075) (lf 7748434236364146507923)) (node (lf 119857371898002) (lf 1630279) (lf 1144050110474928310) (lf 119857371898002)) (node (lf 11611185315) (lf 50583239802948) (lf 3326223) (lf 11611185315))) (node (node (lf 13221601413) (lf 12282405043) (lf 69825364418591) (lf 1572928)) (node (lf 117110136283283) (lf 106115691405495) (lf 9224444023324234498218) (lf 117110136283283)) (node (lf 14966579355) (lf 14027399365) (lf 16846250171) (lf 14966579355)) (node (lf 11745419427) (lf 51682885648406) (lf 3227973) (lf 11745419427))) (node (node (lf 3020038157) (lf 12148162708) (lf 9445746396616225063072) (lf 1753174)) (node (lf 10256777031044749778962) (lf 35738356162593) (lf 1957999) (lf 10256777031044749778962)) (node (lf 53330676293657) (lf 14027432133) (lf 69827176546366) (lf 53330676293657)) (node (lf 10994736874783114616866) (lf 123709622395033) (lf 3309933) (lf 10994736874783114616866))) (node (node (lf 10805715081) (lf 855784546461073558) (lf 55531914428452) (lf 10805715081)) (node (lf 17593863929864) (lf 55531042054213) (lf 2023651) (lf 17593863929864)) (node (lf 12013838499) (lf 123159329734856) (lf 3187075) (lf 12013838499)) (node (lf 1062946280693858444) (lf 9224371956933029675162) (lf 117659287601196) (lf 1062946280693858444)))) (node (node (node (lf 1335443) (lf 12953460911) (lf 139103053766869) (lf 116560715481146)) (node (lf 3556941843) (lf 35738356211759) (lf 1876169) (lf 3556941843)) (node (lf 50579682574356) (lf 179227241136199) (lf 8389615707) (lf 50579682574356)) (node (lf 12148121765) (lf 121510599237843) (lf 3195163) (lf 12148121765))) (node (node (lf 1122313) (lf 12550856883) (lf 140202833862815) (lf 126457259802696)) (node (lf 117110136283269) (lf 106115691372719) (lf 68726792429645) (lf 117110136283269)) (node (lf 1318945) (lf 181426532859980) (lf 8389607516) (lf 1318945)) (node (lf 127005875364007) (lf 8191327264458147414166) (lf 3162443) (lf 127005875364007))) (node (node (lf 148437157003280) (lf 1499191) (lf 7181492323) (lf 138553498501216)) (node (lf 118207768879251) (lf 4362469408) (lf 1648378493627318318) (lf 118207768879251)) (node (lf 123708011454623) (lf 15906480325) (lf 9445881521099734106302) (lf 123708011454623)) (node (lf 102816082649251) (lf 1794139) (lf 3309935) (lf 102816082649251))) (node (node (lf 7674638256168252833928) (lf 1107989974220062870) (lf 15369789637) (lf 7674638256168252833928)) (node (lf 119307280507017) (lf 55531042021381) (lf 2056403) (lf 119307280507017)) (node (lf 15235080355) (lf 5839167571) (lf 3293443) (lf 15235080355)) (node (lf 7449485359) (lf 6510321755) (lf 109963242962996) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 12953460881) (lf 139103053717709) (lf 126456320278586)) (node (lf 29138736029701) (lf 69823350956063) (lf 7449960491) (lf 29138736029701)) (node (lf 4228128799) (lf 15436792007) (lf 8523833403) (lf 4228128799)) (node (lf 15369281669) (lf 990910679573217476) (lf 3211559) (lf 15369281669))) (node (node (lf 84122371432581) (lf 12550824083) (lf 1843297) (lf 123159530176596)) (node (lf 1237015) (lf 140200686117023) (lf 139104127639781) (lf 1237015)) (node (lf 53330676293663) (lf 15705260236) (lf 140754468946156) (lf 53330676293663)) (node (lf 1450151) (lf 9076798001593970114710) (lf 3342667) (lf 1450151))) (node (node (lf 11678236816) (lf 34088551858198) (lf 15772475619) (lf 139653278580836)) (node (lf 118209782145171) (lf 140750441922736) (lf 1007715) (lf 118209782145171)) (node (lf 123708011454609) (lf 15906480269) (lf 9408965512754617893054) (lf 123708011454609)) (node (lf 1417261) (lf 6107586587) (lf 3219847) (lf 1417261))) (node (node (lf 5570207763) (lf 549473243359494170) (lf 1892455) (lf 5570207763)) (node (lf 972861642219094152) (lf 117111747322053) (lf 1728691) (lf 972861642219094152)) (node (lf 29140078338083) (lf 14430150867) (lf 3227913) (lf 29140078338083)) (node (lf 12819243183) (lf 53332555767885) (lf 125356405981236) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 3557187619) (lf 69825498701915) (lf 109964048269376)) (node (lf 5704687637) (lf 69823216672815) (lf 16040943843) (lf 5704687637)) (node (lf 12819112095) (lf 43985364631620) (lf 16980598971) (lf 12819112095)) (node (lf 56628540137507) (lf 990910679573102740) (lf 3309873) (lf 56628540137507))) (node (node (lf 10268844169) (lf 29140413874196) (lf 53332488618016) (lf 138552693194836)) (node (lf 47830836387863) (lf 140200551833775) (lf 139104127393965) (lf 47830836387863)) (node (lf 6509830161) (lf 5436448781) (lf 2089087) (lf 6509830161)) (node (lf 1450121) (lf 123709622509721) (lf 3162463) (lf 1450121))) (node (node (lf 5435957257) (lf 105015642841239) (lf 1876069) (lf 2080894)) (node (lf 1253401) (lf 140750441808032) (lf 811059) (lf 1253401)) (node (lf 2885984291) (lf 53331750363153) (lf 141304224555201) (lf 2885984291)) (node (lf 130303739125925) (lf 14832853147) (lf 117657945423896) (lf 130303739125925))) (node (node (lf 14161191059) (lf 1126004372998078618) (lf 60480052543558) (lf 14161191059)) (node (lf 10404369013426501148690) (lf 125907840311429) (lf 17114783927) (lf 10404369013426501148690)) (node (lf 55528894341157) (lf 14430134419) (lf 3211535) (lf 55528894341157)) (node (lf 12819226791) (lf 6510321741) (lf 139650057355316) (lf 12819226791))))) (node (node (node (node (lf 141839281831940) (lf 35737416605713) (lf 8389369933) (lf 139650191573046)) (node (lf 1220629) (lf 35738356244527) (lf 9076870067985174806694) (lf 1220629)) (node (lf 6241394715) (lf 56630687899719) (lf 2056315) (lf 6241394715)) (node (lf 12148056227) (lf 50583239802900) (lf 3211543) (lf 12148056227))) (node (node (lf 11074183301) (lf 12550840499) (lf 12913153249393756520478) (lf 138551351017536)) (node (lf 99516071190661) (lf 106115691405487) (lf 1941613) (lf 99516071190661)) (node (lf 12819095703) (lf 14564335817) (lf 16846119099) (lf 12819095703)) (node (lf 12282290339) (lf 47834259308566) (lf 3342661) (lf 12282290339))) (node (node (lf 9887797121270329483268) (lf 99517749035156) (lf 1859683) (lf 138552827412566)) (node (lf 10256777044239291965458) (lf 4362584112) (lf 69826438324327) (lf 10256777044239291965458)) (node (lf 53330676293649) (lf 14832771277) (lf 69827176415294) (lf 53330676293649)) (node (lf 102816082665643) (lf 1008925627905638600) (lf 3211631) (lf 102816082665643))) (node (node (lf 11879456905) (lf 1107989974220161190) (lf 486444291670442020) (lf 11879456905)) (node (lf 88520954929301) (lf 46734143692805) (lf 2023635) (lf 88520954929301)) (node (lf 15235063971) (lf 114912656949392) (lf 3195139) (lf 15235063971)) (node (lf 3288719403) (lf 1810525) (lf 1409068) (lf 3288719403)))) (node (node (node (lf 10872832132) (lf 12953460909) (lf 123709890928845) (lf 117660227125306)) (node (lf 46732801122323) (lf 35738356211743) (lf 15436906696) (lf 46732801122323)) (node (lf 50579682574348) (lf 127008023060679) (lf 8389615675) (lf 50579682574348)) (node (lf 15369347237) (lf 121510330785941) (lf 3244315) (lf 15369347237))) (node (node (lf 40133852274697) (lf 12282388643) (lf 1008928926708973726) (lf 1638472)) (node (lf 810731505810817156) (lf 106115691372703) (lf 68726792429613) (lf 810731505810817156)) (node (lf 2214846489) (lf 1794253) (lf 8389492828) (lf 2214846489)) (node (lf 11208532105) (lf 9076798002144061571222) (lf 3195211) (lf 11208532105))) (node (node (lf 1302673) (lf 34638307680279) (lf 6913024035) (lf 139653010145376)) (node (lf 100615985504407) (lf 141300197744817) (lf 139654017663206) (lf 100615985504407)) (node (lf 106113677861009) (lf 13758931085) (lf 9445881521099733975230) (lf 106113677861009)) (node (lf 129205167055019) (lf 6241869907) (lf 3342703) (lf 129205167055019))) (node (node (lf 1204243) (lf 9076653868811560468630) (lf 130307497681093) (lf 1204243)) (node (lf 119307817394313) (lf 11953868503918762827780) (lf 2056371) (lf 119307817394313)) (node (lf 15235113123) (lf 6107603027) (lf 3326211) (lf 15235113123)) (node (lf 7449468971) (lf 68725718605909) (lf 116560312827956) (lf 7449468971)))) (node (node (node (lf 2483134469) (lf 1466419) (lf 1008927827197329612) (lf 1523770)) (node (lf 46732801155093) (lf 69823216705591) (lf 16040960235) (lf 46732801155093)) (node (lf 4228112407) (lf 1646665) (lf 17114833147) (lf 4228112407)) (node (lf 99517413499013) (lf 990910679573217428) (lf 3309863) (lf 99517413499013))) (node (node (lf 9731907717) (lf 6863008549520194945170) (lf 53332622934096) (lf 125358553464916)) (node (lf 30238247673875) (lf 105015911309487) (lf 139104127639725) (lf 30238247673875)) (node (lf 4362346521) (lf 1679437) (lf 140754468946140) (lf 4362346521)) (node (lf 1368201) (lf 123709622509781) (lf 3178833) (lf 1368201))) (node (node (lf 1187857) (lf 30239925518358) (lf 15504007331) (lf 1884262)) (node (lf 118209782210711) (lf 140750441922720) (lf 1007699) (lf 118209782210711)) (node (lf 1008911880453079184) (lf 1712209) (lf 141304359002337) (lf 1008911880453079184)) (node (lf 26941055082509) (lf 14967087323) (lf 102264782405656) (lf 26941055082509))) (node (node (lf 3422740499) (lf 105015911276699) (lf 61029808365639) (lf 3422740499)) (node (lf 972865490711134344) (lf 125908377215173) (lf 1126035161941164210) (lf 972865490711134344)) (node (lf 55528357404707) (lf 14698586323) (lf 3326217) (lf 55528357404707)) (node (lf 11745452199) (lf 68725987057749) (lf 126455917625396) (lf 11745452199)))) (node (node (node (lf 13221568645) (lf 3557187603) (lf 69825498701911) (lf 116561118134336)) (node (lf 46732801122309) (lf 69823216672799) (lf 16846282987) (lf 46732801122309)) (node (lf 14966595743) (lf 40136872591368) (lf 17114816747) (lf 14966595743)) (node (lf 56628540203047) (lf 1761367) (lf 3277119) (lf 56628540203047))) (node (node (lf 110511187435657) (lf 29140413874196) (lf 123710025179297) (lf 139652204838996)) (node (lf 47832447000599) (lf 140200551833759) (lf 1135037413930598572) (lf 47832447000599)) (node (lf 6510092321) (lf 6241755205) (lf 69827243663423) (lf 6510092321)) (node (lf 96768164659336) (lf 119311441666201) (lf 3211615) (lf 96768164659336))) (node (node (lf 3288604689) (lf 105015642742935) (lf 59930162520101) (lf 139654889193596)) (node (lf 144128933447761928) (lf 1613893) (lf 679987) (lf 144128933447761928)) (node (lf 3422855203) (lf 1513254010118275088) (lf 141304291885280) (lf 3422855203)) (node (lf 792728653582860428) (lf 14967070875) (lf 123155503644696) (lf 792728653582860428))) (node (node (lf 10403111059) (lf 1126004372998013082) (lf 60480052543526) (lf 10403111059)) (node (lf 102815008776339) (lf 125908377182341) (lf 16577781975) (lf 102815008776339)) (node (lf 55528357404677) (lf 981902380739747986) (lf 3244303) (lf 55528357404677)) (node (lf 16040583343) (lf 8389402717) (lf 102266795671606) (lf 16040583343))))) (node (node (node (node (lf 1204357) (lf 1369121227842879504) (lf 123709890978005) (lf 105565599039546)) (node (lf 29138736029715) (lf 35738356244511) (lf 1892581) (lf 29138736029715)) (node (lf 6241394709) (lf 179226167279687) (lf 8523849851) (lf 6241394709)) (node (lf 15369281699) (lf 46734747664404) (lf 3227927) (lf 15369281699))) (node (node (lf 13221666949) (lf 12148170915) (lf 12913288357382577635358) (lf 139650862661696)) (node (lf 117108257235077) (lf 106115691405471) (lf 68726792478821) (lf 117108257235077)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 68727664902236) (lf 14966579351)) (node (lf 12282355879) (lf 51682885550102) (lf 3227975) (lf 12282355879))) (node (node (lf 112159850864772) (lf 99517749035156) (lf 6913040483) (lf 139652339056726)) (node (lf 87421443301523) (lf 4362584096) (lf 69826438324271) (lf 87421443301523)) (node (lf 106113677910169) (lf 15906513101) (lf 69826371108926) (lf 106113677910169)) (node (lf 102815948431523) (lf 1008925627905540248) (lf 3244399) (lf 102815948431523))) (node (node (lf 14026940553) (lf 1107989974220161174) (lf 59380406452260) (lf 14026940553)) (node (lf 88520954929289) (lf 55530236715013) (lf 2023603) (lf 88520954929289)) (node (lf 11476983971) (lf 123159329734800) (lf 3227907) (lf 11476983971)) (node (lf 3288719399) (lf 53332555817045) (lf 102266661453876) (lf 3288719399)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 139103322218709) (lf 123157785346106)) (node (lf 3556974613) (lf 69823350956087) (lf 1925227) (lf 3556974613)) (node (lf 50579682525196) (lf 14362935495) (lf 8523833451) (lf 50579682525196)) (node (lf 12148056197) (lf 121510599237829) (lf 3277083) (lf 12148056197))) (node (node (lf 1188963496839159812) (lf 12282388627) (lf 1144037465621479582) (lf 138551887888456)) (node (lf 954846693886673028) (lf 140200686117047) (lf 68726792233005) (lf 954846693886673028)) (node (lf 4362346527) (lf 1925325) (lf 141304224653533) (lf 4362346527)) (node (lf 1368229) (lf 9076770979996205891734) (lf 3244363) (lf 1368229))) (node (node (lf 1433745) (lf 34638307581975) (lf 15772459235) (lf 126459138850916)) (node (lf 118208171548823) (lf 141300197744801) (lf 131407344877742) (lf 118208171548823)) (node (lf 123705863905425) (lf 15906611405) (lf 9445881521099197104318) (lf 123705863905425)) (node (lf 129205167022243) (lf 6376087635) (lf 3252619) (lf 129205167022243))) (node (node (lf 1543675923) (lf 1531963) (lf 15906676933) (lf 1543675923)) (node (lf 720660063086346376) (lf 11953940561512800755716) (lf 1859795) (lf 720660063086346376)) (node (lf 8338730055520019054755) (lf 5704933395) (lf 3350935) (lf 8338730055520019054755)) (node (lf 7449468967) (lf 6241869909) (lf 117659824472116) (lf 7449468967)))) (node (node (node (lf 2483200005) (lf 3691421747) (lf 1826911) (lf 138550948364346)) (node (lf 3556941829) (lf 69823216705583) (lf 16846266603) (lf 3556941829)) (node (lf 6375858207) (lf 44535120453701) (lf 16980599019) (lf 6375858207)) (node (lf 125906229436549) (lf 972894631594852500) (lf 3309867) (lf 125906229436549))) (node (node (lf 10268778629) (lf 3557179428) (lf 53332622934048) (lf 126458065109076)) (node (lf 47830433718291) (lf 105015911309471) (lf 139104127590605) (lf 47830433718291)) (node (lf 6509830169) (lf 5436448837) (lf 139105000063196) (lf 6509830169)) (node (lf 1450149) (lf 119311441764553) (lf 3211601) (lf 1450149))) (node (node (lf 2214731785) (lf 34088551759894) (lf 15772442787) (lf 138553901154406)) (node (lf 963857191877664914) (lf 1153027620231053472) (lf 1007667) (lf 963857191877664914)) (node (lf 1335331) (lf 53331750395977) (lf 141304359002305) (lf 1335331)) (node (lf 59926672416805) (lf 14832853203) (lf 109961363914776) (lf 59926672416805))) (node (node (lf 10134659219) (lf 855786745484361882) (lf 61029808365607) (lf 10134659219)) (node (lf 972865490711117960) (lf 117111478853765) (lf 17114783975) (lf 972865490711117960)) (node (lf 55528894275619) (lf 14295916691) (lf 3178765) (lf 55528894275619)) (node (lf 12819226795) (lf 6510321749) (lf 1474612) (lf 12819226795)))) (node (node (node (lf 10000375941) (lf 3959873587) (lf 69825498701855) (lf 117660629778496)) (node (lf 99516071190675) (lf 96111964126363120197550110) (lf 16040943787) (lf 99516071190675)) (node (lf 10671579287) (lf 43985364631560) (lf 17114816731) (lf 10671579287)) (node (lf 1324087980348203042) (lf 47834326425623) (lf 3350935) (lf 1324087980348203042))) (node (node (lf 13490069641) (lf 3557064724) (lf 141302345474257) (lf 125358687682646)) (node (lf 47832447049751) (lf 9371810785588751483038) (lf 1067481769849749676) (lf 47832447049751)) (node (lf 35736342700049) (lf 7315497029) (lf 69826438225983) (lf 35736342700049)) (node (lf 1400875) (lf 123709622493337) (lf 3277151) (lf 1400875))) (node (node (lf 5436088337) (lf 135802505322663) (lf 59380406698052) (lf 5436088337)) (node (lf 17593863946260) (lf 46734412161093) (lf 67076786634802) (lf 17593863946260)) (node (lf 6644080675) (lf 1513262256791060496) (lf 141304291655872) (lf 6644080675)) (node (lf 1062946280693907620) (lf 14698569883) (lf 1245208) (lf 1062946280693907620))) (node (node (lf 12013723795) (lf 1126002723126591642) (lf 56631426072614) (lf 12013723795)) (node (lf 120409073901723) (lf 1026932878649892996) (lf 16577781943) (lf 120409073901723)) (node (lf 55528894275589) (lf 1744981) (lf 3260687) (lf 55528894275589)) (node (lf 8781505959783715651750) (lf 68725718556749) (lf 116560447045686) (lf 8781505959783715651750))))) (node (node (node (node (lf 1335429) (lf 106114751783085) (lf 139103322218715) (lf 109963645616186)) (node (lf 46730922074131) (lf 69823350956091) (lf 1892553) (lf 46730922074131)) (node (lf 17593931038732) (lf 179227241021511) (lf 8389615723) (lf 17593931038732)) (node (lf 125906229436579) (lf 50583239688212) (lf 3326231) (lf 125906229436579))) (node (node (lf 13221798021) (lf 12148170899) (lf 140202833862871) (lf 117661166649416)) (node (lf 117110136316053) (lf 140200686117051) (lf 68726792478765) (lf 117110136316053)) (node (lf 14966841503) (lf 876621) (lf 8389607532) (lf 14966841503)) (node (lf 15503646887) (lf 9076798002144061571270) (lf 3342663) (lf 15503646887))) (node (node (lf 112161729912964) (lf 12148048020) (lf 6778806307) (lf 1835104)) (node (lf 100615582834835) (lf 35738289045536) (lf 69826438291503) (lf 100615582834835)) (node (lf 123705863954585) (lf 14832738501) (lf 9445881521099734106334) (lf 123705863954585)) (node (lf 129205167038635) (lf 1008925627771322520) (lf 3285391) (lf 129205167038635))) (node (node (lf 11879587985) (lf 1107986125593821334) (lf 15906676963) (lf 11879587985)) (node (lf 119307817394327) (lf 55531042086981) (lf 2056419) (lf 119307817394327)) (node (lf 12013854883) (lf 1728595) (lf 3252619) (lf 12013854883)) (node (lf 4228259887) (lf 68725987057755) (lf 105565196386356) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 106114751766673) (lf 139103322218701) (lf 125356808634426)) (node (lf 5704458261) (lf 69823350956079) (lf 7449976939) (lf 5704458261)) (node (lf 2214846487) (lf 15436677319) (lf 8523833435) (lf 2214846487)) (node (lf 15369412773) (lf 121510330671253) (lf 3178789) (lf 15369412773))) (node (node (lf 1188989885118226436) (lf 12550824099) (lf 1144036915530088606) (lf 117661971955796)) (node (lf 954862087049461892) (lf 140200686117039) (lf 13429720636300764741676) (lf 954862087049461892)) (node (lf 35736342749209) (lf 1925339) (lf 1153060609606910172) (lf 35736342749209)) (node (lf 11879637129) (lf 9076798002144061472918) (lf 3293515) (lf 11879637129))) (node (node (lf 1433759) (lf 34088551858214) (lf 15369789603) (lf 1867876)) (node (lf 118209782161559) (lf 106115624206496) (lf 139654017630382) (lf 118209782161559)) (node (lf 123708011454617) (lf 14832738445) (lf 9445881518900173848766) (lf 123708011454617)) (node (lf 1053937981860438178) (lf 8255168603) (lf 3187075) (lf 1053937981860438178))) (node (node (lf 1812111379) (lf 549473243359494186) (lf 1062975421309026468) (lf 1812111379)) (node (lf 972865490711134356) (lf 11953940565911115702276) (lf 1859763) (lf 972865490711134356)) (node (lf 1351717) (lf 6107619411) (lf 3178761) (lf 1351717)) (node (lf 7449600047) (lf 8389369947) (lf 123157382692916) (lf 7449600047)))) (node (node (node (lf 4630814725) (lf 3959857203) (lf 53332690034775) (lf 139650460008506)) (node (lf 5704425477) (lf 69823216705567) (lf 15906726059) (lf 5704425477)) (node (lf 10805829787) (lf 44535120437257) (lf 16980599003) (lf 10805829787)) (node (lf 1368103) (lf 990909030104334484) (lf 3178801) (lf 1368103))) (node (node (lf 110511187370117) (lf 3557179412) (lf 53332622835744) (lf 1736788)) (node (lf 30238650343447) (lf 140200551866551) (lf 139104127590573) (lf 30238650343447)) (node (lf 4362346513) (lf 6241787981) (lf 140754468831452) (lf 4362346513)) (node (lf 1351817) (lf 119311441764505) (lf 3342673) (lf 1351817))) (node (node (lf 3288473609) (lf 105015642841255) (lf 1053968771944571042) (lf 2064508)) (node (lf 963870386419851410) (lf 1153027620231053472) (lf 811091) (lf 963870386419851410)) (node (lf 2617548835) (lf 53331750395921) (lf 141304358772929) (lf 2617548835)) (node (lf 130304007577771) (lf 16846135515) (lf 116558433779736) (lf 130304007577771))) (node (node (lf 10403094675) (lf 1126004372998078634) (lf 61029808136231) (lf 10403094675)) (node (lf 1269787) (lf 125908377247941) (lf 17114783959) (lf 1269787)) (node (lf 29140078338053) (lf 14698602707) (lf 3162383) (lf 29140078338053)) (node (lf 16040452267) (lf 68725987057741) (lf 138550545711156) (lf 16040452267)))) (node (node (node (lf 11074117765) (lf 3959840803) (lf 69825364451415) (lf 126456722931776)) (node (lf 117108257235091) (lf 96114251522628260181950494) (lf 15772442795) (lf 117108257235091)) (node (lf 12819095707) (lf 43985364615176) (lf 17114816699) (lf 12819095707)) (node (lf 1324114368627269666) (lf 51682885648454) (lf 3178821) (lf 1324114368627269666))) (node (node (lf 13490135177) (lf 12148162724) (lf 8302034753247350751392) (lf 126458199326806)) (node (lf 10256632915856673923090) (lf 1581121) (lf 1135037413527748780) (lf 10256632915856673923090)) (node (lf 53328528744465) (lf 7315628109) (lf 69827176546398) (lf 53328528744465)) (node (lf 32438613270563) (lf 119311307448473) (lf 3318163) (lf 32438613270563))) (node (node (lf 5436219409) (lf 135801968320663) (lf 59380406698020) (lf 5436219409)) (node (lf 17593863946248) (lf 55530505183301) (lf 2056439) (lf 17593863946248)) (node (lf 11476967587) (lf 123709085524113) (lf 3162371) (lf 11476967587)) (node (lf 1062944631225090188) (lf 16846119067) (lf 138548666662936) (lf 1062944631225090188))) (node (node (lf 14161240211) (lf 1564735) (lf 60480052314150) (lf 14161240211)) (node (lf 120409073868947) (lf 1026937276964839556) (lf 16577650871) (lf 120409073868947)) (node (lf 10773348923200854310916) (lf 46734814781461) (lf 3293455) (lf 10773348923200854310916)) (node (lf 1450033) (lf 6241820749) (lf 1490998) (lf 1450033))))))
set_option maxRecDepth 524288 in
private def p1662487 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13b41d345a789720cc2184c5a70611035e08e807b01ad166e27483928567065c2cd8252838b08a40e28181034605b4270826704c6032c1598051007208340dd47bb813e031c06280ed0dd61ee601c80508f6f0a843dac20b059d1ece1ba839087570ea41d584fb061d1ec622684f28f5f08c4117800a8e9f027c3a747ad8432086c2b247798a4603f439346fd869a0d241cb46d78a46163c13c46bf84520adc2e8c51f04ed00ce01980688b9f147c35f40fb89ca1b5a062c23106ea031407d80808b9b14ac29383ef0806141c2d645bf81ea03b41db80d68b7313c41cb45af842a09422cec215049d163e07f800a82ff1ddc2b2858f0b5a12a40bf43e18a2e0f822b9c59d0ae50ca62df8328809316fc02440038b7e000a2c2c5cd0b0916962e685a48aff174437e45638ba2158a2bbc5cf0aed15ee2e785b8865316bc19440498afe01222bbc577009115a62bd8048800715a400145518a4615421f0c37307c1077e25981de8df708a437d46eb84521baa383c21d0e0d1c5e0fb87788d9310043be427b84f601222bec0030e2e160a14ec57d0539158e2b1800280cf019c36447ab812608da3d4c4d908bd1e9e28285248f4b034413247a388021dea2afc00302fe157c2e7858e8f030b6c3c0479d88021e723d0c1c504ed1e7e29082768b870d7c21f45ab865213242d585d10b85034e27f80d304c90f5e1eb83d30a951e7604c877a8f3700342b24799845214840e38276884314842498497084215223cbc03901d910862728276883f108420f86a486ff0dfc1c0479388660c541cf43af8aae1e4a1d4c3a909c60eba2e3c3e30eb9166e05880ee8afb166c024427b8b8e15f213ac27b09d609d21ecc3d707b209e23cac60d0c2e106c3054793854e0b523c8c0990cdd1e3e1b4838086ff135c1bf84608f1b0f8c3be478b84ca098c06586e2815f008c0574789824601421eac3d507a60e9a3c3c2ab05520142361c2110d85126e27c854d0a9613ac24d8263034e133215dc2b9057601423c2c0cf01e5153e01c80688a9b153c26f854c8f0702643a447818a52134c1c0477f8956193a3bec5050a511dee38182368ef312740e7441786de105c1cf47778b9e157c00145a18b9a16821d1c0b1074515c62e685708e4b13a4299853107aa1c923bac3ad075e0ddc21647738102002a3aec0990eba08da3b8c50b0edf0fec29445b18b620ca23b6c22304891b1e271839087c310241f041f984ce09940fc86c6835709840d582428ed7024c0704769816203723b3c449089619aa3b2c3f307051d8e26983828ec3085411a475f816e02cc2b3474185c21d023aec4db07051d6e05d82508eb30c0c23e4207841e081c0284757826a10e22bcc57900911d5604182368ea7029c120475186b601242d985cf0aed1d3e06480808e9b069c131474b82760b223a4c36907051d1e0c7823e86970d2c237474581a2099a2d6c5ad06511d0e275823e8e83111422e473f819e0eb239ec09907ea1ce239dc2e10d711ce617083868e6f09fc1314735819e0992399c09307091cc628986588e5f03940dd472d8346098a0efc1c703bd1a3e0a3868e8e57033c133471d88121c72394c09304791c9e11482a104f11c961a6849706611c8e1ec8100853f012414f859b8afa171c2cd472182361c7e03380508e3b0dcc1cb471b819601422d4c0a5072915862b085a906511c66222845e8e2f17442b1430d8622121c186455184f20f6c2a847158a0a149a389c12107b610b2388c36907411c3e18d805906311c3611b84db07091c2e288826e8e1313542a145878416161a383c29304a11c16261853e8e07135429446fb83861bea380c4e70a691bfe27f82648d47155435146fd8b560ca237dc2b304ed1be611082408def13e413246f5844608fa379c5530de3109c27b854a8b0f06040dd456d8b0e0ca42b685b08ddf085c11d46d185461b42376c41b0a851b8608b827904fa046437046eb834a0acc13046e9855e0ac402846e785420992372c1a304cd1b8e0d280508dc307d402846df89460f8c29746dd861613ec1d646db8a1614a236cc4d30a511b5e26f82788dab068c11582668da7085411c46d1854a0142367c1a50d8b1b1415486cd89ca09a2365c1a304560982364c1f10d8f046402846c585520982361c20900a11b060c1823e8d7f0a9c13c46bd86e60e4a35dc4ed089e1aa41ca46b986d20e1235bc4890c9d16262e885888d6b089c359c09d04811ac62f1820b0c411abe1df809f01e11ab61fa83868d57111423046a9813e002a353c12102011a9602483290af217442d546a38a2614c2350c37107591a7e11380a104811a761fa869b827610d234cc51909e51a5e113822500151a561b883a68d27027c1ba83928d231004294468f829a0142346c36709b91a2e1b4868988020e0a343c049005e15dc2e7856e8d0b1994122467d888a19f22d3c5a70b0301242b685808d070fec21a468182f208d233fc14902a2014233ec4ab08bd19ee10b82368cf30504162467782660b1233ac099046d19ce09d82c48acf000c02485630ba215e22b2c0030ace1592338c217046919be10a82368cdb102420883308cd7000c19485650b9a16b22b5c0030ada15aa334c049040a15dc2e785968ccf062411f46658306063400546638742136c128466187d2105c21a465f85e60e4232ec1830015) (q (ReplayFast.packedGroup 6 0x28605080a90015233e0ba85628dcb1abc07880a5100e1b94005470f86361c3c016482b819e0edc415800a8d8b033c1db8019100d06a646481a90d8916a617d85a8919b069c13448cb834e0982464c14b028a01423dcc0ef01ea03343dc4483909615a215dc2bb0f1501360268152807700ec0284067806a00640788067004606ea0d9c1b301e50c361868482896312c423742f785ee0cc2463c2f50015154e2a98656918b0bd41cc48c38a3e08a427948c18106037245fc1e7106d22f60cb827f04c1118e23182db073122ee1c88025072522e616682649123224432b48b785e60e6219bc435066e10da45ac287058922ce1148266916308843a3473589fe08a439a48af81320e0a456c18d114522ae181839e8acf055c2b346d78dae09e2443c263110e0982454c41b0e2116562ca823c914f146429a437586ea002a452c41b0d39228e0518246914302c41d2489f8a3214c244ec28d0ce5226e02f86a4823b085c14b86710cf60a1c2888271002a0b0c162806f023920f6101883c874f0e9c241439d873a11f234ac3b70d2902b63e280ad0df1226610a828d049d203610e880c83f707ec2674897894605bc22f475b842a1d6a44ac13305912196298834d0a652036149824e9013088c1204595812a1eb2043c0870b29174615385d08f3f128c293478982ee1eb2344c2e110c9151e0bc823c83df150c0f7853e83e3125c3cf406385b20b4c0f880630f1114760478688897f14742a3445588aa202225dc4bb065a12fa2a3c32f0a8d148e10b880c81ff148c07f42b989f20ae239fc4ff0e7d202611788088e9f0de43a746e18b4e178a025c04b0dc11d1627f8744910713fc44145a78966169a449c4b10ff122463f585e2818b027c062488f825203ba230c44505c21182446c0a3031a090a445c2f3072921c605d881c86c70d041b146d7854609f40af81ce81ff03fc1188009000a0cbc36b887104f912de15181ce83c312dc0f04889854208a4131488789fe0352182c41b08320c12442c2fb08de1c04226866c91070de406883b091030d6421b42e5888a1d6216fc2df05ca19aa43fc41b0dda134c1cf487d8a0a14fa1a3c39507260d1c17e42b9834a0ae41314499893213ca396c22b0e5921ee0d3826690f305c42b240d580f6035243bc28f098e1502360c2250d8121d613f85428d9b1464366487387c614ca343c2e90d0d21c60fa81ce90df0a8416842c1883a150a08dc0510dd20b5c08d854a823b050c160826f02b2078c2b340d5823a0352436c1c902d90066077801901e521ae04c808d0bad1dbe282876e8e8b08b43a246cd844609e2130c6cd04c11c7e181841b08f2134429f4351822e1c7a1a5c351069521a63b1852490cf141c252852690cb0e1426b845c90c7085434043e987d2106421a4269842208243c38051019609a2430c0c70d5d1a8606784ff076e1a82381c3fb0a5614a43818509094a12ac11a877b02ea05f4044817e90bf0fec046877a906b21740ba817d106a08dc04485650b9a12a425285ad10870fbc421483589aa1c0c3d6883490bb08f411a8089012a135410c87030aca20d629383ef080620d2405c179095608d426a85268eef13f440542eb8eee167c175485b87ea1d7242cc057053d215e06580f2867b0cf4175485583ce10e421a805f022a15a2429c09905c21c320f4c1e903ca11ea428c17502fa1eb42b1884f811208da426c23509b21182425c1750ac921260bc82049047026439d454787a60f5c411854680ab016402a84368ecb141c25385268db30fcc36c8764908f130c352484586060e92421c5090a5121062948527067e0f9c2d6483f82520b3a41ec143059120ee09480ec907308f411a80910f5920de2bc85690ac61eb40428236906b12942d6483385221a92418c06d017d1dd62c280be87530b6c22e412787520eb43ba84f1024e034a416c50d105920be1b4839e905b143c352402980520c72228c45109e520ae0528395003603c2414c4090725209e17a85a8904b02ec3ad84db0741208e15784cc904312cc336481f8a2a19b240ec13501b9206e0588415075520660c78246902f0a2c40ac131058905960f98164902705f411c47a1845e1e820b2c165039d204610a828d04a1203e0c486f4815b008c05646e784521b9a182c3050b4a16b2406c08d046d202e3c3826304ca06a438d4809839a05b2403c22b017308b400540b5817202d42b34805883614fa16ec3870faa0b7435245c18a161a42257c2930a810ca625783290b81131626285409007057426e46f7855a1bda400c13d0ad11ffe227846e8ffb13e411082ad04c51fee20a85428ff312d419847f7816209923fac29b053215e23f9c11301b90f961f284348fe319643f7c5530c8d1fb619b8335070d1fae25b864e8fd30cf41c347e787060cec1c247e58ab2191a3f1c12f050a0b123f0c6210fbf155432c45bb896e14d2211c5bb08451f7620d80c28afb15f406142978a22107414b47018e0211ba3edc4a30a5d1f6614385428faf09fc16747d586d60f941c14297852e150a3e9c515096214d23e8c2870ced1f3e14782910ad11f3628882870dd9124e24984cc8f97023c3e4c3f507051f1e28886ec8f8b088411f47bf86b20d543df47c38ad2169418347c1888a11f23dfc419083a1a922cac36d07050706001859503811ef60b7823e874f) (ReplayFast.packedGroup 6 0xe8405888cb0daa099c03380b88233069c27e80cf0e8a232c36a806700150316062811909fe0c4426f804b0272106c0fc85f3062a111409d803f086e10d41a983e3064a0b6c2ae87db08b907e620d813b086e02fc16482c500be0a3c3e785770b2a165c4244139823213fc32040c5823213fc02581f90a7e13fc06283150bd9031627f824901b2031431f8629083604e409d8205102a02fc3ba82c4818b0f9427f84e309ca138431e85a9023a04ec3a5860b058a07fc13f83010072031406380cb04be002c028818510d9031636586e3018a002a180c4e30b520c04063825f001606140dd430181e21b2c35441f9823213fc1b741198bea012c08c81f906020dbc188803f063618fc08e841b0276184c11482c5086e09fc1a9872d04ca0c9406388c6863711141f280bf023a04ec3a5860b058a07a4114827f04c61e2c0cb805308f614f418d436f8c5e0f941f44301819e012c0fc803f01e601340cb81190daa112c09383010f820fa2026c8b3009a09820fcc04b061e049c0fc836f0ce60a1c30941198232120c29fc4890c9a0f9431e4483807e033c36a8489089617c442d86328897033c1b886af10550466025830f024e07e41b7811911ad0c5620d83150be5046608c844b09e208b411585a900150dbe114844a83f317b431f874b027620540ff811d0c160b14241822904fe14f43c5826500a600e4063836f0f9d046631783e90232112c114867310b607e2225c41b040a02c4132827f0ce50fe620d82dd8606228416e4127819e049a1bdc3dd06f50fa63ec863487cf0da43c9878e83f30a1c304403789fe033c093806101e20c3c01b880680c313fc06780f101de01840fc43e58276106c16480bf058a10dc19b866107d10d6602f8436857b10641f2404b8096196208cc5ed0bd2237c2f5404d8232013415e404b8096191a14bc4c3033a11ea074c5630b220672025c04b01031be436080a28097220402585e701d2105420d861d09fe033c1db83bb0c360c3c1d88367010103a602588810c3e03a405880cf0c3a0a5c30d83bf108a186214bc7110c3903a602585e71102187c074861d052e186c1df861906060b761cf84d309ae150c45e847c852f1e0c30e40e9876e186c440861f07761864074827f0e6a18142888297052a14fc26183f5013204e416e40e991020eec18784ff0ff602061fa88ae80970204440804b07f203a405880cf040a106c15ac76f0c8503a60258081110220ec1e1835900e7092406c80e9040a01cc3b7865480e71bac12480d9062a16c405f848300e6161415a8083046e135426d8805073e130c18188410c590ad615a827f0d96002c01a80ed025210dc164805f0f9d03a630386110f9a234405f87150efa21f4039833f07ce130c2b6404b8102220402580b1019e031c06580e907f21a9428c8205083618fc2f6813b102a1d2c0ff82c50a7a0dbc3e780530406014437d85e086df16540b781bb032e068c23d800b08961e6a102c36f0be618a431f813b102a0b241d080bf058a04e426d828f0f9e012411b82350b32025443c820486df120c1d084d306de150c29f887702760a4426182c9086e0cdc44d44838c4e04ec09c84828d4b181c3ca841b023a17b2303c6110d4a150c1438607108a182a352c4d30a220e84305404b8102012c1fcc3bf0c6d0fa6147805f105a1c14352404b8102220402583598836106441d863f0bda189c09d8815058a09fc147853d04c2065c23d84d9089208dc3df809508720fe43b3404b9102194c040883b0786012c33980bf02760fa4143828f086e0cdc303860b06b2211c38f404b862a1bac2d8804b010602943dd883384fe22923ddc709046d16c63dd80c5025201440298483858a0a44147831b866e20b42c083e90a7e130c2d843158bd217b4181813b0e3e130c263887f082e04e419b88328097146411480d9056a09fc148828f0d960994271800b001a00d40768129086a10dc19b83e3072e0b6c17d83150636012c0a9431b80a615dc2b785b3005a0c6c1ad43158c4e18f41ac881509061aaa15ac3150dd600d401c8051056a2296365800a90770edc09d88b5058a182413f87348f9b17943e685ec86370c0c18d47c981621c42040c7c901011b8e37182608f930eec1be88a50c5d02061be83c3019e13fc4408081010620ec11487c9050e216c2f2483b86fa220404080830786033c27f826504fe1f2618787c90ff70d9c26987fb07610206440837d0786033c27f830f010213c4116822b076210541fa88e0862b20ec162408186fa0f0c06784ff04ce068c0cb8881061e0204005803501da04a40fc80530fb20c5442d85e88fb3216c2f9431587ea10d421c8415083210741aa83b106ce0e0418a847d08fe112426386a48c23184428887d891c310d409480ed006a002a46fc30311a923763b786388eeb1dd43e7462f8bda216c31748db84060b2246cc5850f9d028e04e80a30015235e3e6860e8f070fd43c148818c42191c32c84fd034e04ec45a82c504fe098c1148612909f106c0d384fd0dda14fc13f84c104c613bc186413982722202418c12d026e15a240ac21b109d02fe148881480e720c405f8073046d235620d882e8b2b165411a48d38aba14ca468c6430f9a185239cc42d07610dfe170837f0e71220e09884348e2707bc2d5853e81030de406880810e26220a228c51508a1))) (q (ReplayFast.packedGroup 6 0x1d7440a879101821c3411b83ff07da16b417184d509b2086424280030ca6164c43b8296820b122401d40c18132107438640978aca1eb40b88234807718dc01d864e8103087428882c3058a080409688310b0a1c1c406854108ea030201dc0810bba00ec2f182b50f2217d201dc03b0102177401b8431026e194c04b84870c55025e16182c5020a025a09bc3950bea0b0c16283e5025218ac1e0803f01e603d4058809d0e0e0c72040c5ff0102193a04bc12d026e0b841f2820110620c242b883190e1e0d7404b87ec820b0b8439d81050f1d020601d85dd010217d404c82c3058a15fc11e8237026e04b4243817909aa15d432943e58e820754230403b8c6e0a342ff82870c26193c01b827f050e0f942ee84230afe09fc2c58099078208f40bc803b0bc5162e13f8287084617d22bfc62b10a617d2211c0c30c2501b614386c90c2900de29c82bf006e01b42eb43e587ca18da0cdc57f08461c4a0ccc24f04a2066c0cc875e8b07106c4124581892e09f22bcc16f047909ae0b2826a8aeb21dc33444798a421ec21aec5770b660d72224c48f089211e212ac51104aa1c1a2b9c5190b7515b605288c48acf0bec0528398841b009c005410d807e00d41a340c181821372045c4fd034e09aa020c2910116023c099820d0b161f3c0208107021a0fb407c456389fa21ea29fc6ff047e090436080d10a7b008c005449f893e05ac22b40c38446030a1bdc07f06f507960bb81e4857713e415d404383ce010a022c32d008914ee1b8882a8a4b13f446644e1877e209a258c4f91185120e0a5879688ff1164448444b807206ea045c08b086f086c11b403b807e08a428c86fb04f21a3c01d885700ee0404028872307b6170a20ec595074e08da1f4c133011e03721f2c6c90cad0e5640882c50cde0e543b043d189fa098a1e7c4ff0e550f3610a87aa825f04bc40043a7802e1eb21cac10f00b50dd601c80f480770f0434780ef01ea032c01d436f831e1bd218ec6650dea184a0fcc13703f1028e02f80570639018611083b909fe033c03086d501450b7616e83030a7a11fa1b6c101009e073a1acc4fd0e99021e1e8836d01f101b60438539057e0df4364806d0c91050e24885aa810f14e415f837d006e01b40a1835907ea021a0a1c14306b31b242ef42c7894a1492036c36f06b201b409987d10c1a0af611182c504fe030e3668809047e01dc332408785220a340a08087086a10e420d808f01ba0384061805911b1050e1fa8141057a0b1c21c8143011e1ab43f680e1062e0d6c2da85b30afe15dc28684c480db01b42f7836f86b2050404783f50d5a0384008802e86b300dc2ee406d80da1882017c3870872038402c87ed062e0d6c01785730b6d0d5e28c853281bf015406f420d8f561e2439441278966071c0ee410b85ce0e1a05fc4b90a6901b601b806d0bb618c40498237047a136c39980170f5a04cc16282c901c2015c3e7406d806e02fc42d85d7028219e4164828f00da023411b80e1043201ce02b800f106d01b61468141046a08f441c8219043602443e7856300ae049c2c187dd01bd00de106810b041a189401b860300e6196c32583fb0ef6205c3b086db0a52142402d82890276205402182c880b700542d7806d00b501ce106807302170c2c2fc4073806e083430186250c9601cc31d813b06ae0a2c14482810c2e14641ac810b06e20a04144828b0276085411b88150592020c04a83930ec20f8c21a804310aa0f341e788030ac90d661068625006e180c039863b06ae0a0430b851905120a2c325813b076e042e40a82c90c8a198408543578ce6192a039c20d00e507960b88563107a15e202dc2c3058a167402d81e50acd083610686468673089c04e8242866f1134258425f86e620a2106c25f0c41077e041866e808b12cc0e381df03ba0834022431b814e091c34f866483a715e42b488510b29042e18d80438872215402f859504f615dc2c6857501f2042408580950672074c021431b87c6234a18ac083048d097e44e825e858f1074441414382860b1c02f84388137026c409430b8d821ad4456800a8603121432942b58cce0624451869684bf00dc2ff42559036150a08fc277023e09f2102c4c90b56172c1ab8580832b1b74185819481830da41b680c0823f047c08041f984060b1a0cac0b103f1061e0c38195001507e627d825504a2065c26a87090a82105426083a682a7088c34c412780b60d6208cc4dd0a7611ea062c347004e0e5201bc0370cb101ce42d864a80cf031c005404b8442012c0338072809700fc01a80a70486060c0c78375068d00de025803704421acc01a80b98d82002a039c0a70486223432e404b809600dc03382210cca08fa033c09d018e03c2026c09f03f100de3238067006e1dbc311403780ce012c01b81190172013409c403780ce012c01b80c5056a106c093803f00e602c41024127856a106c09c8673051e0a4406281270162032c10283a10626136c11b808301ea04a40a98437066e014c3a8412781e2029404f88330ce500de02584ff019e00dc09386d5061e00fc06286af03f3029400540c5818a04e63b785f6818b216c46e406780ce188205cc1a709fa17b409d811d0c160b141148736809b106c02584fd0232069c42784d509a608dc1d080830162013407740678096031408c81a709fa190420d884f09a6) (q (ReplayFast.packedGroup 6 0x13ba07dc621054e02dc07d842107b60cc41a6834902121ecc04341098c420a9c07d8121021210ec28041098c420a9c07d83db082a191c08484f70932169c0eb865705aa04a434140fb854e108428f80fb04f206fc2a481f1045e17d40fb83570e2e195c18a81d70c8e0b54464833683e30d341eb8330816f1884153851f03e617d411181f1016e12bc1a681d987b20cc205bc223016e07641f8831583ae070c1c741d98cae02dc11186370946191c1f983f103b20c5443443f18e8e12ea0f9c6370c420a9c0f987910bfd0ebe200852a86671d8433785cd02ee022404b42638aae191c1fd852a83e7147c3108727066607440f9865708ea0f6c37041f38c421afc19981d70a3e1bec1c7864703e6098c2fa438f8cfe0eba0f9c62103e60cde42f85dc86671afc11481f109f2059444441f3845201040f886bf02ca07cc1c7426389f208a405b826303e205940ec87c48033201c0678018850714d40fc864f08da1c7209ec13d05050bbe181830085c7193c31b82db05de1c7419b833306610a0e10b823502e208dc3f183f105060b8a28dc08d1039140636182d488e313fc39f80cf07721ce20fdc47103f5127e238849e826f11c409b43b5876a194a0cac1950ca50f9623883e4892711c4249408b8116194a27ec5630ca50d661ac865288a3114432944fb8a4a194a0d4c1a90ca50c361868652897f11c425f44f58eee194a229c4530ca5069e0d3865289df13d432944cf89f6194a243c4870ca5133627e8652899711c426644c588e2132a240c4810ca5115e2388456862311c4188448b88e2122a187c471061d0fae2388500837f088c2e7413f87d606fa087c10f0589037e09f80de8123024440944af8aaa14ca250c0a7103112760e082d304221b4224cc51f0a92152c24c871704ee09d4118808689330024117808704f1124604684a50952021411b823d043205f4335848587de1dea037c28700dd0c5e01f80cf062e1b3c464447589f2144c15685550a95118e28c87b70df623221c7c8c90f6d01be288806e871b0e341c780f483f70cbc08f84ef094207ec2678275009e1c8a230c2a1045209da073c8c901ce1b3a212c6d3119e1fd21ddc27b0b590c5e1dd8784841f0b64169820f0da10bb61b883b70725050611b8219047a050406e80e1058a0b240898057001e22fa021c3fb102a210c021412b87e614aa05bc2230ba1016605b812b01b900461fa808f01c2037435687d50ec610d4230831700b202dc008833505da167c2bd85770ac2109414c84c4848f0824168402f870e0ba4017418d8d3e1b04005818d0152091a230c3f50ead112e16c82d305561b0a224c69f001510de11581a308960aea081c50b0502087413882c5020614a2148c37d0007005c001428f8fa60bec38e833080e704cc0468677046e0b24148828f043208f403980e0810b021421b43cb87961372211c03f076e13fc06786e483830b64168814b0da101be0f580150e1609c42a0849102b201bc0e0441f8a3612642a4441d85e615e423743ff84be0cc21f8c015106d0e8e27883670746099a12ac29304a90fb628884ae87d3023443842c78a0e0b1a1f2c51f04ee04dc2a443d1847a08d404184d908c50f3620d83a4876b08a41e8404189f201021d3c5270a520cfc2248328872b085c34042958da207c20f5c29504de07ac2a0438386560cbc25e435d8a42047a18ec3a1073e02f43e142638442098a0cac371076a065218cc33b08b90c2608a8682827b04f446d42e384020b0a16ec89f104214ca15ec22d0f490ad6046866e852f0584119427b82fa212a04dc09b005d005e099801684cb085410b85fa843f19bc2ff41f99126193a088c2e10d121b7c1c34017802e0b12020c2b704c5005e02080170cb10106099804081a3084c11b404182220104049801701a104461e6804081a308dc164821703ce041442c876a8083034402085f5022213e400b873104fe07e42a584150f92088413241f986d21f2c3f74137893a07dc2664111822217fa020c0d1008217dc09b84f907d2088413f87f6826f0104300811181760fa2068c641026e044406885f4837f0dac1c140d184fe005c39880d1028206fa068c27f050203442ff41bf8de6191a068c22109ee1bfc39680b101a2002c0c688c1048504de0208656822309fc08885f50c82184c111853e822309fc02081110bfe0a241458647011e0504164801701c21f5402b827b0b7a109434e410b87e2042a088c1110aa61bc432041118a26147c30a410982420f6c215410582221fca060c0930f45021e1ed86a680db13e439640418d22134c28e40178cee0104036867705220a3c04386c9008217dc04987290f561c3410c8017018220dc09782c900ae1daa060c3a70e51021e1368223008204cc04786c907d20b1416480e1016209fc1468291051e015c30087cf04f616842c680870cd20d6437f82610caa190c0cb86b905ba004408282ec810f0ffc3f380870211020610f81bf0e15010602087d10c250106040826d00820302082c05707ca1a1a020c133058a01042fa40c18266023c16282c901c20a4414780570cd1020609982bc80c307b42a040378a421602001c03b0bba00dc082862b000617d40c782b506de178c30982870a220b0c2a1854103f2080424286530102130c2ff8061044219041218369083e020c3f340038132) (ReplayFast.packedGroup 6 0x139c25a846f05f20d041a5800301561cc428c80830a0613a427584e701b221ac01580b501ee05b205ac4df09d602d20b6c0990bf903de3838293101a02c4138826f032e03dc0de816d0ee5036604c8608800718840558731000618da055c5150a2e0bdc27380ab0ff211ba055c191030a06b40c780ab01b20a72055c5150cda145428b82f709d20e5c2fa816f0106146426f84eb015601d4133826504710a7640f85dd0a2a145c17b84e90d520e5a14ac3dd07be13ca147c5550d460b4416982090e42124c2a64285831e0ce2141c14f01dd09ce0b48532802304d400841eb8a2207aa015c14b005509ae1df856c84c710c42ad424588620f0a108c431078d083e2188412840f10c42ae41f788620d920fac43106c107ce218842c83e310c421541ef887e191a0efc4410c8d05360a6864682a305443234147828e191a0a4c1490c8d076e203864683af1014323414f829e191a0e8c3b90c8d073e1e08646839310f432341ab86be191a0ccc4290c8d065621386468327102c3234187881e191a0b5c3bd0c8d05a62068646825b155c323412186aa0fdc21c40e1810a146c291808d026a08dc070823d0cde135410c800f024215f420d86ed00aa07bc14e4121820a0b0208bc3bb0651043e17983bf0d75042646481a50e5e1b3a07fc229056e13e41f24037842a1d8411b803704a103f6046823709aa124429340fb899a2222079c40110d1037e0a5837481bb0884367848311921e1c0d580ec808311f40cb82290081035628c886f05421c9c169820906a102d63c3878a814b2324079409188460c3c3504087850a04b416240618d7e127c258405b85961b0c01ec0cb04c100de087805a8063083c0e08145040d00ae108854e8037021c07d800d8c261884043800d003619640188037007a00ac2298448807b00dc22c84ed088619b41ab80690a321ebc25185f5007a002c22b806b012209f439382790bfe09fc03086410e9e17740ca859d0c56117425b85a707920f8420a808d0a861b4c0ab850d05bd0246005858f00ee042201ec45902c605a40b5845304ee1b4416581bb007a122a01bc64f0fd607e422780ff001500c604386590c261884006801b0cda01a43d785190062193c3f581f901fe0dcc00584f3006e17d404880a5049211843bc84ff03921904028841b046e014c26a84db0a8607bc1d081130539029628c821f0123020c14140378f5e1d1a018c66d00d214643d78459006e177404885f5005600c4320841b016a17fc2c180bb014a0a6414d83a501be0d2417e83130f8502d628c84610242057c3e240a5883610c42c180bb05320a6c1d283a101be1f0c1b38313078a0e42015c7af094600aa048c5dd0a321ebc05281d100f609fc36882a100a617fc10a875b012219040cc8030814b19b403485dd08b2146425185e3097a05e41a487190062190420d80a50bfe0a843938461099a035413540a58da602ec04183a106ce0e5a01bc66d00d214643d784a30ea617d401b8641014a17fc150846108c601ec0b281790e320ed2052c4a3042a018413f868100f71ebc28c82790bc61b843d0858e806f0dc401b84f280c3106c2d780bd0b3a1bb42a284d109a6143c28681ed073e11dc10285ab063210ca01bc3b7099e1b1c22283a880630dc426784f280571ef438c401b803617743d78037052a125c24a832f023e01dc03d84828037125c24a84610bfe0cbc00d869f00430ad42fa401b8f5e047a006c65909461884006801b092a11842ff802104fa09d4111827f05461b4415285f50062195c0ef802b0ede191a015c5f50bfe13c4002867f005601841d9875b0c81018645d83e30f4d00c600d8495001a008413e82230bea084c19781f90d021b82010c621001a006c1978005004200c4080811706ba01840418213044608dc2fa40698c8e1f94206835680c309cc2dc852d05a500c619780210dc207e400284a305b60cbc1ae82230bea05e4232402180620bec01380210976082c0ed4031892a11842ff80310bea077c32c80050cae0cbc1ae878d0b71006e0068621003603ea018c007000a088c0508245030e064c25d401b800a1464336835708c217fc00d86d1054a0b340f888090bea0ad4015c5dd006216fa00dc51908c207c428c827709e209d433683970dfa0bec0138021066212f407e820703b5003600386590c42125c07d85190cda0d5c3f28559005608a439381210bea0184198877906e622ec006828f072e12f4010801b05ea070c0eb846306c20f1402885dd00d213fc09a808d0ed222e2006c2a10452125c00680070946020c05285dd026a037405881cf0fd6070c028805306b2221c3738719088a065c27f817508f6190426380b4839f1b3c0e74061892e001c002832b09720db2015c4970cda1464003800500560cac1a484b9039e013c0fa810104f21b342dc85f50106087a015c4970cda0cc41b985ff06ae15643f2800d094607c414783970c9e12f416d802700420bd40e181d70eda18ac1b085f508ba134422380610bba023401540619192153c36887b4805704d406e80e1016600ac212875f00c216720f8c083015206fe10f85f4826f102419841218142090207dc6590cae14143cf40878c42184c04385550cae128c13140878c420a9c28f80fb0ba209d42728231010e152a084c6fd066103ee31082a70a3e03ec2a6854b026e)))) (q (q (ReplayFast.packedGroup 6 0x8042ff821f0ec202240f24029807618dc02085dd00260c04244862b008601141018201001e195c12480910c820fe414f86710cf6020c0144043902e04c42ff82c50122044c08a88450c8101060468140805315c42d0845902de05dc17182ef0e1d004e327801310c617fc340821b0432136410983950c26151c0bc803b0e9619cc04a808d03ce09fc2b585dd01d2168c39a835903c6117c32082e50679004e01d8637001e195c15f85e3002a17fc339827f0026184c28c822904f20b743cc82070cda13e429a86e106e60a542a880610901004e32786730e96079c0ff80150bfe00ec31b8523023a021c33885dd0cb219a40b7843700a6017c15d84f1045a002c29d84e1006a190431581bb0052069a007c00f07f604ec29482c90ce6142c1848042801f01042ee808d0266004c33b82c9056a021411e823704fe17fc0ad821309aa022c29380b10922075406d800f0abd004e02085dd011a08dc26c84d5047a056c2918085056a03f409982c90a4e07543bd855f03d219dc42180d9001e004c23d80db020e067408985910b1203e2020c03b0c6e028402b816b0082159c34980b90016020c10f815508b218ac11581a3079e1904180877b102a08dc181840307de13541d3823d0eca02f60bb866a8083028402b862b007618dc1f1819303ae0cc405e85ff0602024432083030efa14a436d865909a2010430940bd891a005410a8761046e0ccc0bb8171011212b4421866a817300ec31b80a100ae18ac0b585670d260e641c986bd05da002c17b8641015217fc10a80b903420acc0a6814700a102e60c284550206184a054c4e30602068c18183a2814320d4327405781421adc02b885c8143202c35b403b80761e7432b403b80760284148885b0fe100ee00b837d0e62000c01d40a18b8e14ca03fc18703b60cc2022c203040215a200ac015006f1e4431b4015842a1d8411b80150476184a00ac015006e1164044855f008a055c44c8658808b05bc01b85e300fe195c23f8573110a0114336407f806e11642af82b50bba01ec244862b08b20c04187884302ba055c3ac847b0c82036427b81950d2901ee29585cd07c60fec2b2816b02aa1a4c2b3800a806f085432780370cae08d402bc17502fa08e413240378476184c03f85190bc6193c10a8791056a19bc11a80370c6e1774041816f04fe0a34144828b0fe2074c3a581ff00ae017c093866d017e229c198807b0e3a09ac16d831f0c5501fe28c85e30f220b7431b405d82d605a434940498ede012432b402d8ede00b402483e90bbd00b605e804900020a4c03f802d07f6185431c82230482020c05388710bbd00b605e807f00920004149841b086a04d4016887d0c2a177c31c82230ea500b6000829b083602f414c805d0aee16cc219802d01420f341cf8417049a135c1ad832708fa0812050c41b01720a6414d87c3015211dc050407f8836000405c829905360da41fa882f01ae0e0402e843300fe0cd441684dc805b106c01683f507cd00b631b804900020a4c34f876f005902f6024813880ab0824464404980020a34149805505320a6c309841b0a3202f4219805d0092172406b8637003614d4336848d09922014269882d06aa0c7206bc05d06d20e043c9831c817b14641f183f50c6e006c29a40bb816203c202ec05d08690156000841b00aa02ec05c83a1074a094c2698477100902e626d824b0741028605082528153106c26b807f073d02861ce811880ab01541b4800108361c4446a824b049a046403fc4d108e6201202ac24900020a4c146827f00aa085430985190a720e6c1f5841b00fe028431b801b091214d4315866d11560d9c23c40a18c6e006c3d78191110901fe29c83eb00fe193c11885190a7218dc00d85350cda07ec0e386810bc501fe2ee851904ee09e431b801b093e035c29a84f307c60e2c1c4888f0869015600082930a7209241cd83eb04fe028422c80a90bea146411186cd04ee127c279807f06f6015434240a98bca182418d85d2814302842f286090ba6128430740a18bea1bd440486c1031e02843194055815202e2016c6650dea1852000c5830836198c37685450e1202f4269850f0a1a093c1cf81ed08ee081421980550aee012418e882d0ade164c19d831f005a00040cf405588361bb428785450a1a198c05e8709049e07b4269839f08ee081421980f700aa0c7c19d85aa80bb017421940f788361bb42a284d30a1a0e7c18385a501ed03763f280dc81f7069c07d42658a4e135426885070a1208dc22e852b075e022419d82df05d508e625484a51086205408b40dd8472052204ec09d018e03720f1c179109905660b4852e825f085c13782c3058a19c433d808503c6056409780150ac908ee1408036832b105434d8194842313fc0ed83d306ee0f541d880cf0421054615886e90d86054416c42398f0e0544225414985a20b4c0a486c2837b0ac4361416d82920544028402986060b940cb8029037501c613d845b04361374038823681ef171426440d9867e123c19440ab86e6075c32f400381b202ac31b85f5000606440c2800b09be13ac0b6809302de03dc3b085fe82db14640b682170c2505b6001816f047503de0d68267018e177206cc18f00071d0c2fa85170a2a0cc427384b508de0b6c0558519000608dc26d8217070a1822001c0ab0a32000c10b80d88007) (q (ReplayFast.packedGroup 6 0x144027837107560324391827503960cc2022c045038101b62aa803a80cf088c0a9849f04f901962998865041d0176096805c80bf144c2a585490996124c196832f083e14bc107837103e101760a8814880b7073408f40278d4614641538555004e108409b835680af1f7c02487e480ab053c09682d680a70874149870a80470664011403b80762324157824680770b4c0de82d8803b037400a822901aa0a8407d85190186118439388870076014c0b2844d00aa12243ef82bf0bea015c00e80e10bb1015e07085d48077005415080c30076178c2ee864f0bea02342a3403b8542146407d80c301ba118424f805504da0afc3cc803b0cda00344534055854208a428c872709fe034c15e82950201014e2dd820b031607841a782290542049c0ec404b826a0fd4049821501360042023c51909e20ddc1bc8725023d011602a849c8087094410987bd0f5101062828715094a12a411a877d00e2116c1e585ac807b0c3c18040138026077a019c5070a1216b2015c3fd0fd1009e2aa886480471b0c011402582d60a0a011c12d02da0b5a00fc2cf05a2098c0b640198dee049423a401580a6006401e8015019e13fc3a280570daa14f200ac019003e016c06380250a7a009400f805b018e006400a81910015005600f80f50252006402d80c7004a08340138023002a0c44245832506a60fd421c40258046007c00a8311007a00ac361802706fa0064003815f02c2061402e80250086037c15482b903fa131419682ff03ee0c92012c03d00561b0c0138023003e016c05880e3059e0ab432c88a90c81008e00f8023004e00640a780f500b6031c1be8183015d008e00c801f029e03d4011806700b5007e01e8025003e031c13082a100ae020c04e806c804b00640c280e7007a00ac36180150916073c167827f055a0a840228640803f039c01e802b0d86005400c800b004a064400f83230915007e00f8032807b06b400c402b855600f2013c015003206d402f83170622009c31b83bf10c200ac1928041008e037c041804b00ca0a84036c01902de17d4377861280cb052c16740478f0e07dc00583430d8e1cb2020c015062e0c441df832510c2053c0d5878700820724363872d001500ae43083bf09120c5c00c81ad036a0b6c106880706420bc40af818100ca00ac156806c80570c5c00a801902de00ac0a588c9016a1e1c0fe84c104ee1aac328863d0c1e1444402402b808e00ac0124065802a053c42b838d03be07bc023812d085e00ac197878700a213140fe40278622009c0118637077e09ac03080df064a0d0c0fb405f8c6e019402f805d0015019600a80190322122a030c14f02d603d202ec019030a017202fc0c7013e015a02ec48b0029016e36780a480af1b3c46480ec80a706dc00c40458cb21f1c30940198032112c02a810880830b5c42b86c2803301040d2801901961b0c464825b059d006600c8041034a23240d940439192037c38d80ee8083016c08481bb007200963c382ce803b0fe43f2401981ce00640e8816b0fca010c1678787007206ec12d80ed0106195c320868b0c6d0066021801500820c3c0738019059e1e1c15582ad0072098c0dd81a304b6097424580ed00060074005807909e6119c2348701013e09141088470803b009400e803303ea0d141a18700808706c402d4041877e0c5c3e2803b8c8218dc3c185f480530f4c0f84019803200a40dd810904ae0b3a014c4e5036209a200cc4e5003206bc134401980721e1c08482ce802b121c31584cd034e03ec27d8613002a190400c835909ea099c13f82ad0072031c32c81bb0a221f1c33285410bea130410b830d0886058c26e800b06d2008c31b816b01bd006631580150602193c32084fb034e13c4110822d045617d400580350376008c4118637018a039c167825901d900560d383cf019e00541108301035218dc2fa864f00321cf40e84015879e033c0d486c480270e641b1806501e9003e01d8637001e195c0098169002a00a410b80410bfe010c2ee816b00ba011432080530c5608dc04183930d02193c2b380a90015014e0078657002600ec31b80430bba00a400a8053072a193a029c16904d605ac22c88b70156043c0fc808308390116009803b0c6e010c2ee8029042e003c32b81690eaa0bb2021c029027a0052020c23b0053184c00786570026146401d8637008200a40b4853480830054009803b0c6e05ac2ee808d00e6225433b866f0402080c082829e8053003c32b8519007618dc00981690052193c0fc80ab06e6097c31583911176020c23587af09e6087c00a8249099a12c427f86590c8208dc26a84d90432086c43b8759047a05dc07440298946003c32b8015007618dc009816902f20f4200ac0150bba01040148612808300542ee803b0c6e003c32b801300861b8428b82730fe214440204043807618dc0078657002605a429a85370a061fc4020c287025d00a62f1803b0c6e003c32b80130a320b7403987f0802b004c01d863702d600542ff85e3001e195c0b480290c26146445380bf09660ffc0e2804c805300ec31b800f0cae004c0b482170ce219ec041825f0b361b840ac806f0fe1004e01d8637002601042ee8029002a17fc3a5867303ce1224180862b012219040218303014619a2014c74b008a00a43394045807618dc02085dd00260c04244862b0086) (ReplayFast.packedGroup 6 0x18843278703000e04b432c400b8002002c40785e28017006400d80170015006e0008223000622342ee40198006177403582850c9e004c33e817b02e615942e640178002088c0c182430026000c2ee80a7075e18da009c0030bba000425180130bea088c00b85e30efe0a140c78051111a029c00586370ffe10043c04017901e0002009c0030bba003c3108001000e1964153801309561c0c35880548027003c31080030bba00542ff8215046e000c2ee800f0c42001c32c864f0106026431b8489002618ac04a808900020a9c42185290a0e005c00c86b1065220fc0904019895a025c019401780020a9c00185dd00de0182009c3e307f605ac0a7812d0025001e00185dd001e188400a85ff042a141433787910106022404a863710861df43b783e3080605ac1c987670d19000e0018657000e193c00b85f5011a151c00c80410e2a217410d84a9094a121408b40198002005c2fa800f0c42000c32b885f0cb204b407f8010802f000400380030cae1bd433281890d3e178c31b877f011e03ca008c08d043d001e00380030cae17d400780110bc61ac400b80c10c6d005e0c580010bea003c3108657011a217c136801b03ba070c10f82a10452008c00f40118bea023406880030cae17d4046885f002e004432c4017801e18840468023043d004611b87150436086425684a7047a210c05e400786de0002002c6590002188401380108007000428c80030c4200742ff80050c6e001c2fa880904461d1c33386f50022199403b807900ce09f436b83eb092e0e6c44f802f0fc9001e00286370002000c310801d0bfe004432c80070fca01941ab81db03f2218c37040118c4202dc35140078092012a002c001000618841368069001a063444f85f501c21f7a001c00f002e01c42fa4001810a0afc0088005000e17d400085ff002a177442f80e10cae19643f082ad09f20ae400c805f06b1000600385f50c26148c00886130116000c2ee80070bea184c10b8011004a19641498001046e19040418371076e0954445810d01761c1a012c08500da1772003c18d0005001600180870c26026c002807d004a021400880930bfe13ac2728613000e1b0c06681250246190402486590a961f7c04540258126199414b4007800e001403e8093000606ec0b38024800f001403e80b1010a024c2ff80e5006a002c11285f50372016a002c085002200fc04985ff09e2139410980030c260014003822502ce05842fa87710cae00ec01c804d009e00f4320804900ae00a432c404f810a084c002816702c208942fa81b9007501361098005044a1d542fa403b83761b0c0a2875501d900160498003004a0214001804d090600fc27884e5000a00ec0278641007b0edc1d6803d068d013e3098011012617fc3b88657010a000c1cd804900ae19640dc802989d61394374854b09e2046c16b804f01d600a41c9403b8c26004404985ff0ee2195c0428003009a03c41db86410092015c01d8658807f000c031805300fa01d42ee803f0d5d01d60318053044e17d4291861280c7122432780930bfe08942fa861302ce021429185dd007e161c43185e280a7024c0018025831a08ca008c0110bfe000c0438613010a005404d40118006021c3098003010a0044041808d0bba00940588053025a1c1c32c4053810a000c0088083011a17740a7806100c60092008c613043a08da001c003013e17d2001c00306020c2c2ee86370022021432780530c56000c24340658a6214dc28a807e80a7023c1708689070e128c1f184010cae1f9429b4011810a000c309863707ea004402986db0cad014e32c87310aaa0c2c2ee8301090e023c32781110c55004603a86130526000428886370006087418585dd011e00442a1841900a607ac1f6810b0285000e30980750c6e019432c82930006000401785dd0f22010e18585f4805f0fd40478135005e0042001c0650cb218dc040809f008617d427586c90cae000c28a864f00fe08fc22288970a6d02063098637010a1f9404e40438c2601d403286590526144410e86370122177404786c90cae027c2fa853307c6076c03f8531091a128c0fc86e10086111405984dd01020dac1c382e705d219aa04fc6130122026e29185dc8123184c03a821d0c6e0c2c33a85f480cb021402e809109d6139404286130ee2195c2aa8533097e0192048c0850c26024404d85f5011614e439885550e8e1a8c333838300c9026e31b885b012301740424075813e18dc04285ff002a177404d80930c9e023c03a819701220ab414786570db2008e0968022812311143098085002a177429185f5011e196428880910f8a05bc06e83f5026a0dfc23d847d021610d4261830480eb184c31b80850bfe00542ee85230bea02b430980850ffa196428887450c82027437c807501ba098420d8874813f184c04285ff002a177404985230bea13f405680750df102762e086568127021400a85dd0c260884049409b8c6e17fc04280150bba023c30988b10cf617d2049c5230be9008e15682b90046126a048c6910cad022e3b88656810f06342fa40858c4201ce00785f50616177400b8071831a18da037c1b900a9016e3eb85ae80a3063c3b64009881210440b4851900a20024117805b066101461b883b7009a037c03786d100a200fc27080f10192002a037c04f028a1ee2028c3b703e6))) (q (ReplayFast.packedGroup 3 0x1b5c26784508013000403986210a32000c3f280090c82133c023800b044614cc228807e801700040398621000e177400180fb00d218dc04781be8013001c2ee800100e618840348637011e1f9428c88730e91001e02180030602002432b800f0c4200542ff8843042a08d43378095102a193c431817510ce05fc13240038006177402180070cae000c2ee80098002003c310801d0bfe00dc3108001003a17fc02280570c8201b428c826d001a002429a40078006177400585f5001e188400a85ff00260ccc00185dd001617d40078621002a17fc00980010bc600c4003866f0112025404c807b0c6d001e00585f5001e) (q (ReplayFast.packedGroup 2 0x1d1c02e864f0cb20b1c0cd400b800e1774000800300e6188407d85ff031a0082004c001000a195c00385dd10be17d41118747101e06342f186370efe04aa002c0050bea000400180730c4203ec00380110bb900160048001000601cc31080fb0bfe146400382230cce1bd440480050cca00b403b80790c82) (ReplayFast.packedGroup 1 0x400180070bba001432b800900e6188407d85ff001618dc04784010cde17d4434822300b21a2c015813f0ec6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1662487 : (runProg 6 (evenMask 217) (s1662487,get4 s1662487 0) p1662487).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h116 h120 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1662487 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1184,(R u14 Z2348 14),Z4048⟩,⟨Z436,Z1554,(R u116 Z2621 116),Z436⟩,⟨(R (R Z647 u69 69) u78 78),Z1765,(R Z3050 u124 124),(R (R Z647 u69 69) u78 78)⟩,⟨(R u84 Z891 84),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3390,(R u84 Z891 84)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1265 121),Z2401,(R (R Z4075 u56 56) u120 120)⟩,⟨Z476,Z1580,Z2748,Z476⟩,⟨(R u71 Z746 71),(R u116 Z1856 116),(R u121 Z3149 121),(R u71 Z746 71)⟩,⟨(R u84 Z944 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3635,(R u84 Z944 84)⟩⟩,⟨⟨(R u14 Z261 14),(R (R (R Z1337 u92 92) u94 94) u122 122),Z2487,(R (R Z4143 u56 56) u120 120)⟩,⟨(R Z515 u3 3),Z1614,Z2806,(R Z515 u3 3)⟩,⟨Z777,(R u101 Z1932 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z777⟩,⟨(R Z1046 u5 5),Z2267,Z3816,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1388 u92 92),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u71 Z365 71)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1726,(R u121 Z2936 121),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z845 65),(R (R Z2058 u103 103) u120 120),Z3318,(R u65 Z845 65)⟩,⟨(R Z1128 u94 94),Z2325,Z4009,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u84 Z1213 84),Z2361,Z4056⟩,⟨(R u14 Z446 14),Z1558,(R u116 (R u84 Z2689 84) 116),(R u14 Z446 14)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R Z1791 u3 3) u33 33) u39 39),(R u57 Z3111 57),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,⟨(R u84 Z901 84),Z2144,Z3443,(R u84 Z901 84)⟩⟩,⟨⟨Z141,(R u121 Z1274 121),Z2418,Z4109⟩,⟨Z486,Z1584,Z2770,Z486⟩,⟨Z758,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z758⟩,⟨Z961,Z2218,Z3661,Z961⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1341,(R u57 Z2499 57),Z4151⟩,⟨Z523,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2829 u39 39) u56 56),Z523⟩,⟨Z794,(R u101 Z1937 101),Z3259,Z794⟩,⟨Z1060,Z2276,Z3824,Z1060⟩⟩,⟨⟨Z386,(R Z1392 u92 92),(R u116 Z2570 116),Z386⟩,⟨Z581,Z1732,(R u121 Z2940 121),Z581⟩,⟨(R u65 Z853 65),(R u57 Z2067 57),Z3325,(R u65 Z853 65)⟩,⟨(R u7 Z1139 7),(R u14 Z2333 14),Z4022,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u84 Z1225 84),Z2372,Z4060⟩,⟨Z454,Z1563,(R u37 Z2716 37),Z454⟩,⟨(R u7 Z713 7),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z3118 57),(R u7 Z713 7)⟩,⟨(R u84 Z906 84),(R Z2164 u122 122),Z3500,(R u84 Z906 84)⟩⟩,⟨⟨Z178,(R u121 Z1280 121),Z2435,Z4133⟩,⟨Z493,Z1589,Z2784,Z493⟩,⟨Z768,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z3206 u94 94) u122 122),Z768⟩,⟨(R u116 (R u84 Z1003 84) 116),Z2222,Z3670,(R u116 (R u84 Z1003 84) 116)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2525 121),Z4157⟩,⟨Z535,(R (R Z1654 u92 92) u94 94),(R u57 Z2923 57),Z535⟩,⟨Z804,(R u101 Z1941 101),Z3263,Z804⟩,⟨Z1076,(R u37 Z2294 37),Z3868,Z1076⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z1470 u30 30) u157 157),Z2594,(R u1 Z396 1)⟩,⟨(R Z596 u92 92),Z1749,(R u121 Z2944 121),(R Z596 u92 92)⟩,⟨Z869,(R u121 Z2093 121),Z3353,Z869⟩,⟨(R u71 Z1163 71),Z2340,Z4028,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1244 57),Z2385,Z4067⟩,⟨(R u14 Z459 14),Z1571,(R u101 Z2738 101),(R u14 Z459 14)⟩,⟨(R u71 Z739 71),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z3138 121),(R u71 Z739 71)⟩,⟨Z932,(R Z2169 u122 122),Z3550,Z932⟩⟩,⟨⟨(R u84 Z184 84),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4138⟩,⟨Z500,Z1597,Z2799,Z500⟩,⟨(R u14 Z773 14),(R u37 Z1909 37),Z3211,(R u14 Z773 14)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2256,Z3750,(R u116 (R u84 Z1015 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),Z1379,Z2541,(R (R Z4164 u56 56) u120 120)⟩,⟨Z546,(R (R Z1658 u92 92) u94 94),(R u57 Z2927 57),Z546⟩,⟨(R u1 Z817 1),Z2029,Z3306,(R u1 Z817 1)⟩,⟨Z1109,(R u101 Z2311 101),Z3952,Z1109⟩⟩,⟨⟨(R u65 Z422 65),(R Z1496 u94 94),(R (R (R Z2615 u52 52) u59 59) u179 179),(R u65 Z422 65)⟩,⟨(R Z625 u5 5),Z1757,(R u121 Z3038 121),(R Z625 u5 5)⟩,⟨Z882,(R u121 Z2106 121),Z3384,Z882⟩,⟨(R u71 Z1172 71),(R u14 Z2344 14),Z4033,(R u71 Z1172 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1196,(R u14 Z2349 14),Z4049⟩,⟨Z440,Z1555,Z2646,Z440⟩,⟨(R u14 Z656 14),Z1773,Z3105,(R u14 Z656 14)⟩,⟨(R u84 Z892 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3424,(R u84 Z892 84)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),(R Z2404 u39 39),Z4077⟩,⟨Z480,Z1581,Z2753,Z480⟩,⟨(R u71 Z748 71),(R u116 Z1861 116),(R u121 Z3150 121),(R u71 Z748 71)⟩,⟨(R u84 Z945 84),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3641,(R u84 Z945 84)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1338 u92 92) u122 122),Z2488,Z4145⟩,⟨(R Z519 u3 3),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2817,(R Z519 u3 3)⟩,⟨Z778,(R u101 Z1933 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z778⟩,⟨Z1051,(R Z2270 u124 124),Z3820,Z1051⟩⟩,⟨⟨(R u71 Z366 71),(R Z1389 u92 92),(R (R Z2566 u58 58) u178 178),(R u71 Z366 71)⟩,⟨Z573,Z1727,(R u121 Z2937 121),Z573⟩,⟨(R u65 Z847 65),(R (R Z2060 u103 103) u120 120),Z3319,(R u65 Z847 65)⟩,⟨(R u7 Z1132 7),Z2329,(R (R Z4013 u56 56) u120 120),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u84 Z1219 84),Z2366,Z4057⟩,⟨Z450,Z1559,(R (R (R u116 Z2694 116) u120 120) u124 124),Z450⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1799,(R u57 Z3112 57),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨(R u84 Z903 84),Z2150,Z3445,(R u84 Z903 84)⟩⟩,⟨⟨Z159,(R u121 Z1276 121),(R Z2430 u103 103),(R (R Z4110 u56 56) u120 120)⟩,⟨(R Z487 u78 78),Z1585,Z2771,(R Z487 u78 78)⟩,⟨(R u14 Z759 14),(R u101 Z1891 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u14 Z759 14)⟩,⟨(R u84 Z999 84),Z2219,Z3663,(R u84 Z999 84)⟩⟩,⟨⟨(R u71 Z320 71),Z1353,(R u57 Z2503 57),Z4152⟩,⟨Z525,Z1641,(R (R Z2853 u103 103) u120 120),Z525⟩,⟨Z801,(R u101 Z1938 101),Z3260,Z801⟩,⟨Z1064,(R u37 Z2281 37),Z3825,Z1064⟩⟩,⟨⟨Z387,Z1393,Z2573,Z387⟩,⟨Z590,(R Z1734 u33 33),(R u121 Z2941 121),Z590⟩,⟨(R u65 Z856 65),(R u57 Z2070 57),Z3327,(R u65 Z856 65)⟩,⟨(R u7 Z1145 7),Z2335,Z4025,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1235,(R Z2377 u78 78),(R (R Z4061 u56 56) u120 120)⟩,⟨Z456,Z1566,(R u101 Z2729 101),Z456⟩,⟨(R u7 Z722 7),Z1818,(R u121 Z3132 121),(R u7 Z722 7)⟩,⟨Z907,(R Z2166 u122 122),Z3505,Z907⟩⟩,⟨⟨(R u84 Z179 84),Z1282,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4134⟩,⟨Z496,Z1590,Z2788,Z496⟩,⟨(R u14 Z770 14),Z1905,(R (R Z3207 u94 94) u122 122),(R u14 Z770 14)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2250,Z3689,(R u116 (R u84 Z1006 84) 116)⟩⟩,⟨⟨Z334,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2529 121),(R (R Z4158 u56 56) u120 120)⟩,⟨Z538,(R (R Z1655 u92 92) u94 94),(R u57 Z2924 57),Z538⟩,⟨(R Z808 u78 78),Z2011,Z3293,(R Z808 u78 78)⟩,⟨Z1088,(R u101 Z2304 101),Z3944,Z1088⟩⟩,⟨⟨(R u1 Z401 1),Z1485,Z2606,(R u1 Z401 1)⟩,⟨(R Z597 u92 92),Z1752,(R (R u121 Z2945 121) u122 122),(R Z597 u92 92)⟩,⟨Z871,(R u121 Z2096 121),Z3359,Z871⟩,⟨(R u71 Z1167 71),Z2341,Z4029,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1245 57),Z2388,Z4070⟩,⟨Z460,Z1572,(R u101 Z2740 101),Z460⟩,⟨(R u71 Z740 71),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u121 Z3142 121),(R u71 Z740 71)⟩,⟨Z935,Z2170,Z3610,Z935⟩⟩,⟨⟨Z185,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2468,Z4139⟩,⟨Z503,Z1598,(R Z2801 u120 120),Z503⟩,⟨(R u14 Z774 14),(R u37 Z1910 37),Z3226,(R u14 Z774 14)⟩,⟨(R (R u84 Z1017 84) u92 92),Z2258,Z3752,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u7 Z342 7),Z1384,Z2548,Z4167⟩,⟨(R (R Z567 u28 28) u140 140),Z1712,(R u57 Z2928 57),(R (R Z567 u28 28) u140 140)⟩,⟨(R u1 Z819 1),(R (R Z2034 u39 39) u56 56),(R (R Z3311 u120 120) u124 124),(R u1 Z819 1)⟩,⟨(R Z1123 u94 94),(R u101 Z2317 101),Z3953,(R Z1123 u94 94)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1497 u94 94),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u65 Z424 65)⟩,⟨Z637,Z1758,(R u121 Z3039 121),Z637⟩,⟨Z883,(R Z2112 u97 97),Z3385,Z883⟩,⟨(R u71 Z1175 71),(R u14 Z2345 14),Z4034,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1205 u20 20) u56 56),Z2356,Z4050⟩,⟨Z443,Z1556,(R u116 (R u84 Z2677 84) 116),Z443⟩,⟨(R u14 Z665 14),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3106 57),(R u14 Z665 14)⟩,⟨(R u84 Z894 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3425,(R u84 Z894 84)⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1270 121),(R Z2408 u39 39),Z4078⟩,⟨Z481,Z1582,Z2758,Z481⟩,⟨(R u71 Z749 71),Z1866,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u71 Z749 71)⟩,⟨(R u84 Z948 84),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3645,(R u84 Z948 84)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R (R Z1339 u94 94) u122 122),(R u57 Z2490 57),Z4146⟩,⟨Z520,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2821,Z520⟩,⟨Z790,(R u101 Z1934 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z790⟩,⟨Z1054,(R Z2274 u124 124),Z3821,Z1054⟩⟩,⟨⟨(R u71 Z367 71),(R Z1390 u92 92),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u71 Z367 71)⟩,⟨Z577,Z1728,(R u121 Z2938 121),Z577⟩,⟨(R u65 Z849 65),(R (R Z2061 u103 103) u120 120),Z3321,(R u65 Z849 65)⟩,⟨(R u7 Z1135 7),Z2330,Z4018,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨Z35,(R u84 Z1220 84),Z2367,Z4058⟩,⟨(R u14 Z452 14),Z1560,Z2700,(R u14 Z452 14)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z3116 57),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,⟨(R u84 Z904 84),Z2154,Z3446,(R u84 Z904 84)⟩⟩,⟨⟨(R (R Z162 u3 3) u20 20),(R u121 Z1277 121),(R Z2432 u103 103),Z4112⟩,⟨(R Z488 u78 78),Z1586,Z2773,(R Z488 u78 78)⟩,⟨(R u14 Z761 14),(R u101 Z1892 101),Z3198,(R u14 Z761 14)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z2220,Z3665,(R u116 (R u84 Z1000 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z1358,(R u121 Z2519 121),Z4153⟩,⟨Z526,Z1642,(R (R Z2855 u103 103) u120 120),Z526⟩,⟨Z802,(R u101 Z1939 101),Z3261,Z802⟩,⟨Z1067,(R u37 Z2287 37),Z3854,Z1067⟩⟩,⟨⟨(R u1 Z389 1),Z1447,(R u116 Z2579 116),(R u1 Z389 1)⟩,⟨(R Z593 u92 92),(R Z1735 u33 33),(R u121 Z2942 121),(R Z593 u92 92)⟩,⟨Z859,(R u57 Z2074 57),Z3328,Z859⟩,⟨(R u7 Z1148 7),(R u14 Z2336 14),Z4026,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1239 57),Z2382,Z4063⟩,⟨(R u14 Z457 14),Z1568,(R u101 Z2734 101),(R u14 Z457 14)⟩,⟨(R u7 Z725 7),Z1819,(R u121 Z3136 121),(R u7 Z725 7)⟩,⟨Z910,(R Z2167 u122 122),Z3524,Z910⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4135⟩,⟨Z497,Z1591,Z2796,Z497⟩,⟨(R u14 Z771 14),(R u37 Z1906 37),(R (R Z3209 u94 94) u122 122),(R u14 Z771 14)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z2251,Z3690,(R u116 (R u84 Z1009 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2532 121),Z4160⟩,⟨(R Z541 u67 67),(R Z1656 u94 94),(R u57 Z2925 57),(R Z541 u67 67)⟩,⟨Z811,Z2022,Z3294,Z811⟩,⟨Z1089,(R u101 Z2307 101),Z3948,Z1089⟩⟩,⟨⟨(R u65 Z415 65),(R Z1494 u94 94),Z2607,(R u65 Z415 65)⟩,⟨(R Z598 u92 92),Z1753,(R u121 Z3036 121),(R Z598 u92 92)⟩,⟨Z873,(R u121 Z2100 121),Z3372,Z873⟩,⟨(R u71 Z1169 71),(R u14 Z2342 14),(R (R Z4030 u56 56) u120 120),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u57 Z1248 57),Z2392,Z4071⟩,⟨Z469,Z1574,(R u101 Z2742 101),Z469⟩,⟨(R u71 Z742 71),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z3143 121),(R u71 Z742 71)⟩,⟨(R (R Z938 u3 3) u20 20),Z2185,Z3613,(R (R Z938 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2475,Z4141⟩,⟨Z512,Z1603,(R Z2802 u120 120),Z512⟩,⟨Z775,(R u37 Z1911 37),Z3231,Z775⟩,⟨Z1023,Z2262,Z3754,Z1023⟩⟩,⟨⟨(R u7 Z343 7),Z1385,(R (R (R Z2562 u52 52) u58 58) u178 178),(R u7 Z343 7)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1723,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,⟨(R u1 Z821 1),(R (R Z2035 u39 39) u56 56),(R (R Z3315 u120 120) u124 124),(R u1 Z821 1)⟩,⟨(R Z1124 u94 94),(R u101 Z2320 101),(R (R Z3956 u56 56) u120 120),(R Z1124 u94 94)⟩⟩,⟨⟨(R u65 Z427 65),(R Z1498 u94 94),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u65 Z427 65)⟩,⟨Z641,(R Z1761 u97 97),(R u121 Z3040 121),Z641⟩,⟨Z884,Z2117,Z3386,Z884⟩,⟨Z1177,Z2346,Z4041,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1210,Z2358,Z4053⟩,⟨Z444,Z1557,(R u116 (R u84 Z2683 84) 116),Z444⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z3110 57),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,⟨Z899,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3430,Z899⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),Z2414,Z4106⟩,⟨Z482,Z1583,Z2762,Z482⟩,⟨(R u71 Z751 71),(R u37 Z1876 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u71 Z751 71)⟩,⟨(R u84 Z952 84),Z2217,Z3651,(R u84 Z952 84)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2497 57),(R (R Z4149 u56 56) u120 120)⟩,⟨Z522,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2824,Z522⟩,⟨Z791,(R u101 Z1936 101),Z3258,Z791⟩,⟨Z1058,(R Z2275 u124 124),Z3823,Z1058⟩⟩,⟨⟨(R u71 Z368 71),(R Z1391 u92 92),(R u116 Z2568 116),(R u71 Z368 71)⟩,⟨Z579,Z1729,(R u121 Z2939 121),Z579⟩,⟨(R u65 Z851 65),Z2064,Z3322,(R u65 Z851 65)⟩,⟨(R u7 Z1137 7),Z2332,Z4019,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1222,Z2369,Z4059⟩,⟨(R u14 Z453 14),Z1562,(R u37 Z2703 37),(R u14 Z453 14)⟩,⟨(R u7 Z710 7),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z3117 57),(R u7 Z710 7)⟩,⟨(R u84 Z905 84),Z2161,Z3488,(R u84 Z905 84)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R u121 Z1279 121),(R Z2434 u103 103),Z4132⟩,⟨(R Z491 u78 78),Z1588,(R Z2776 u56 56),(R Z491 u78 78)⟩,⟨Z764,(R u101 Z1901 101),(R Z3205 u122 122),Z764⟩,⟨(R u84 Z1002 84),Z2221,Z3668,(R u84 Z1002 84)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 Z2523 121),(R (R Z4154 u56 56) u120 120)⟩,⟨Z529,(R (R Z1653 u92 92) u94 94),(R (R Z2857 u103 103) u120 120),Z529⟩,⟨Z803,(R u101 Z1940 101),Z3262,Z803⟩,⟨(R Z1072 u69 69),(R u37 Z2290 37),Z3866,(R Z1072 u69 69)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1469 u30 30) u157 157),(R Z2592 u122 122),(R u1 Z392 1)⟩,⟨(R Z595 u92 92),(R Z1737 u33 33),(R u121 Z2943 121),(R Z595 u92 92)⟩,⟨Z864,(R u57 Z2076 57),Z3351,Z864⟩,⟨(R u7 Z1149 7),(R u14 Z2339 14),Z4027,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1242 57),Z2383,Z4064⟩,⟨(R u14 Z458 14),Z1569,(R u101 Z2736 101),(R u14 Z458 14)⟩,⟨(R u71 Z733 71),Z1831,(R u121 Z3137 121),(R u71 Z733 71)⟩,⟨Z917,(R Z2168 u122 122),Z3545,Z917⟩⟩,⟨⟨Z182,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z4136 u56 56) u120 120)⟩,⟨Z499,Z1592,Z2797,Z499⟩,⟨(R u14 Z772 14),(R u37 Z1907 37),(R (R Z3210 u94 94) u122 122),(R u14 Z772 14)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z2253,Z3696,(R u116 (R u84 Z1012 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z1378,(R Z2537 u97 97),(R (R Z4163 u56 56) u120 120)⟩,⟨(R Z545 u67 67),(R Z1657 u92 92),(R u57 Z2926 57),(R Z545 u67 67)⟩,⟨(R u1 Z814 1),Z2026,Z3300,(R u1 Z814 1)⟩,⟨Z1106,(R u101 Z2310 101),Z3951,Z1106⟩⟩,⟨⟨(R u65 Z418 65),(R Z1495 u94 94),Z2613,(R u65 Z418 65)⟩,⟨Z599,Z1755,(R u121 Z3037 121),Z599⟩,⟨Z881,(R u121 Z2102 121),Z3382,Z881⟩,⟨(R u71 Z1171 71),Z2343,Z4032,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u57 Z1253 57),Z2394,Z4074⟩,⟨Z470,Z1579,(R u101 Z2745 101),Z470⟩,⟨(R u71 Z745 71),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z3144 121),(R u71 Z745 71)⟩,⟨(R (R Z940 u3 3) u20 20),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3632,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2483,Z4142⟩,⟨(R Z514 u3 3),Z1606,(R Z2805 u120 120),(R Z514 u3 3)⟩,⟨Z776,(R u37 Z1913 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z776⟩,⟨Z1028,Z2264,Z3756,Z1028⟩⟩,⟨⟨(R u7 Z344 7),Z1387,(R (R (R Z2563 u52 52) u58 58) u178 178),(R u7 Z344 7)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1724,(R u121 Z2935 121),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,⟨(R u65 Z843 65),Z2055,Z3317,(R u65 Z843 65)⟩,⟨(R Z1127 u94 94),(R u101 Z2322 101),Z3958,(R Z1127 u94 94)⟩⟩,⟨⟨(R u65 Z431 65),Z1553,(R (R (R Z2619 u52 52) u59 59) u179 179),(R u65 Z431 65)⟩,⟨Z644,(R Z1763 u97 97),(R u121 Z3041 121),Z644⟩,⟨(R Z887 u20 20),Z2126,Z3388,(R Z887 u20 20)⟩,⟨Z1182,(R u14 Z2347 14),(R (R Z4046 u56 56) u120 120),Z1182⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1662487 ok1662487)
