import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2478241 : Store4 := (node (node (node (node (node (lf 286725) (lf 1062946280693858444) (lf 778271) (lf 3359063)) (node (lf 7674638256168252833928) (lf 483357) (lf 136904835670185) (lf 3506559)) (node (lf 6241394717) (lf 128107132035271) (lf 3080313) (lf 136354743648356)) (node (lf 125905692565667) (lf 118761551708356) (lf 3424537) (lf 125905692565667))) (node (node (lf 882795696314450053) (lf 401455) (lf 9445746397716005126304) (lf 3375461)) (node (lf 17044108140563) (lf 105015911309487) (lf 7315693613) (lf 116558702215196)) (node (lf 6375596059) (lf 6241787981) (lf 2072701) (lf 6375596059)) (node (lf 96218610196643) (lf 136904298930329) (lf 3326247) (lf 96218610196643))) (node (node (lf 110512261111941) (lf 11289668611578869858322) (lf 59930162274341) (lf 3375473)) (node (lf 18143619768341) (lf 55531042021381) (lf 7449960551) (lf 123156845821996)) (node (lf 53328528744465) (lf 6510223437) (lf 17249042680) (lf 53328528744465)) (node (lf 1333091880732508196) (lf 68725987057749) (lf 3359035) (lf 1333091880732508196))) (node (node (lf 1433745) (lf 1107989974220062870) (lf 1612349146650951718) (lf 3506553)) (node (lf 972878685320454280) (lf 1630279) (lf 1007667) (lf 116560715481146)) (node (lf 6644097059) (lf 14295916691) (lf 3547567) (lf 6644097059)) (node (lf 129205167038635) (lf 123709890928797) (lf 3227975) (lf 129205167038635)))) (node (node (node (lf 1335443) (lf 7449468967) (lf 53332689952801) (lf 3539287)) (node (lf 10403111059) (lf 1024029) (lf 7449960547) (lf 94568200896536)) (node (lf 121506572230797) (lf 7969930299079227113608) (lf 136905775325369) (lf 138555109113976)) (node (lf 125905692565637) (lf 188022797254726) (lf 3195163) (lf 125905692565637))) (node (node (lf 40133852209157) (lf 3288670225) (lf 7181475939) (lf 3506533)) (node (lf 2080579607) (lf 516145) (lf 130307900350637) (lf 1376296)) (node (lf 10805829783) (lf 7315628109) (lf 17181941996) (lf 10805829783)) (node (lf 127005338443943) (lf 6376104027) (lf 3457321) (lf 127005338443943))) (node (node (lf 900803498022609028) (lf 1396146124410372118) (lf 1603340847750348836) (lf 3482023)) (node (lf 10330320810210796666888) (lf 125907840344261) (lf 16040902830) (lf 1736788)) (node (lf 88521357631641) (lf 6510223377) (lf 3187075) (lf 88521357631641)) (node (lf 6789194545579406164104) (lf 68725987057693) (lf 3277117) (lf 6789194545579406164104))) (node (node (lf 2214731785) (lf 136901614182553) (lf 9076843046387410583718) (lf 3375485)) (node (lf 102815008792731) (lf 15436677319) (lf 1666398938913718322) (lf 123158724870216)) (node (lf 11476983971) (lf 51132995624981) (lf 3211535) (lf 11476983971)) (node (lf 1053937981860438178) (lf 139103053717709) (lf 3490121) (lf 1053937981860438178)))) (node (node (node (lf 4630585349) (lf 11745452199) (lf 1585320401457250336) (lf 3318163)) (node (lf 15944596496403) (lf 4228309023) (lf 16040943787) (lf 116558433779736)) (node (lf 990879889489084556) (lf 8560262142083443753096) (lf 1153058410315055288) (lf 990879889489084556)) (node (lf 30239321546787) (lf 123709622493385) (lf 3178785) (lf 30239321546787))) (node (node (lf 40134926016521) (lf 97318524526761) (lf 15772459235) (lf 3457383)) (node (lf 10256632915856673923090) (lf 1613893) (lf 130307497500845) (lf 123156577386536)) (node (lf 12819095703) (lf 15906480325) (lf 8255299679) (lf 12819095703)) (node (lf 127005875364007) (lf 999920078253867162) (lf 3260715) (lf 127005875364007))) (node (node (lf 86321394720901) (lf 135802505339063) (lf 1044961022799544484) (lf 3391859)) (node (lf 1261025489527668744) (lf 125907571875973) (lf 7315529777) (lf 2031736)) (node (lf 123705863938201) (lf 123159329734800) (lf 3260675) (lf 123705863938201)) (node (lf 8560118009301034107016) (lf 105181121531399715726917660) (lf 3408193) (lf 8560118009301034107016))) (node (node (lf 82209907429036952849055752) (lf 94905178124557991190806554) (lf 128108608659657) (lf 3473789)) (node (lf 102815008776339) (lf 40136939708425) (lf 16510632146) (lf 138551887888456)) (node (lf 55528088969251) (lf 1531270608053633044) (lf 3326223) (lf 55528088969251)) (node (lf 130303739125901) (lf 1826911) (lf 3260747) (lf 130303739125901)))) (node (node (node (lf 13221568645) (lf 16040452263) (lf 141302345441441) (lf 3473761)) (node (lf 46730922074117) (lf 34638576148527) (lf 7315742821) (lf 94568469331996)) (node (lf 2214846487) (lf 1925339) (lf 8389615707) (lf 2214846487)) (node (lf 56628540153895) (lf 119311307448473) (lf 3309861) (lf 56628540153895))) (node (node (lf 9740205152083120300036) (lf 3691405347) (lf 15772442787) (lf 3391851)) (node (lf 100615985488019) (lf 55531042054213) (lf 7449960551) (lf 138549740404776)) (node (lf 2214830105) (lf 8707854109071898083468) (lf 210014909087806) (lf 2214830105)) (node (lf 1384489) (lf 53332555816989) (lf 3424567) (lf 1384489))) (node (node (lf 112711552835717) (lf 855785096552431766) (lf 61029808136231) (lf 3408249)) (node (lf 972865490711134344) (lf 954875284611965060) (lf 202317522141232) (lf 126456051843126)) (node (lf 1335331) (lf 5704933395) (lf 3350935) (lf 1335331)) (node (lf 96218878664867) (lf 139103053766869) (lf 3522881) (lf 96218878664867))) (node (node (lf 14026940553) (lf 12752216218) (lf 128108608430249) (lf 3383707)) (node (lf 981886983952621714) (lf 1477220814650114056) (lf 2039929) (lf 138552693194836)) (node (lf 10773096719422698307588) (lf 119311307530437) (lf 3227927) (lf 10773096719422698307588)) (node (lf 1062946280693907620) (lf 6510338079) (lf 3244369) (lf 1062946280693907620))))) (node (node (node (node (lf 141839281831940) (lf 1433647) (lf 14967062686) (lf 3424599)) (node (lf 1543675923) (lf 1024059) (lf 1049465172316979368) (lf 3539327)) (node (lf 6241361941) (lf 119310502125705) (lf 3080313) (lf 138553766936676)) (node (lf 95119098552453) (lf 120960574963908) (lf 3473689) (lf 95119098552453))) (node (node (lf 1122313) (lf 3288703017) (lf 9445746396616225063072) (lf 3391845)) (node (lf 30238247673875) (lf 105015911309471) (lf 8389501005) (lf 123155772080156)) (node (lf 4228112407) (lf 7315529805) (lf 8389501021) (lf 4228112407)) (node (lf 100616656707747) (lf 136903761928345) (lf 3375401) (lf 100616656707747))) (node (node (lf 92919001391241) (lf 1499191) (lf 1603340847750594628) (lf 3408241)) (node (lf 13745439023113) (lf 11953868503918762827780) (lf 7449927727) (lf 1490998)) (node (lf 6509830169) (lf 6510223433) (lf 17249042656) (lf 6509830169)) (node (lf 1333091880732508168) (lf 53332555767837) (lf 3391803) (lf 1333091880732508168))) (node (node (lf 1433759) (lf 101717107875993) (lf 9076870068535266394310) (lf 3539321)) (node (lf 1269787) (lf 6912811079) (lf 811091) (lf 126456320278586)) (node (lf 11208532131) (lf 14698569875) (lf 3178761) (lf 11208532131)) (node (lf 102816082649251) (lf 139103322218701) (lf 3342663) (lf 102816082649251)))) (node (node (node (lf 10872832132) (lf 11879702695) (lf 1585320401457348688) (lf 3359067)) (node (lf 14161207443) (lf 1423205655862673436) (lf 109412288176133265261609002) (lf 1245208)) (node (lf 87971467575436) (lf 8560226109437932765320) (lf 141303956185305) (lf 87971467575436)) (node (lf 774711505958748292) (lf 188022797254678) (lf 3522845) (lf 774711505958748292))) (node (node (lf 40134925950981) (lf 401449) (lf 6778806307) (lf 3539301)) (node (lf 3691192343) (lf 516129) (lf 139104127639725) (lf 100066832859176)) (node (lf 12819112095) (lf 14027432133) (lf 17181941980) (lf 12819112095)) (node (lf 127005875314855) (lf 104576584825608357357961242) (lf 3506473) (lf 127005875314855))) (node (node (lf 900812294652502148) (lf 1396149973036613654) (lf 130307766132901) (lf 3506545)) (node (lf 1261025489527685140) (lf 112713432342661) (lf 7449976913) (lf 1835104)) (node (lf 123705863954589) (lf 12396644407632368042000) (lf 3195139) (lf 123705863954589)) (node (lf 8560081976655523119240) (lf 68725718556749) (lf 3326269) (lf 8560081976655523119240))) (node (node (lf 3288473609) (lf 101717040758936) (lf 9076870068535266164902) (lf 3391869)) (node (lf 102814874558611) (lf 1884359) (lf 2023651) (lf 125357748158536)) (node (lf 1017906985415508131) (lf 51132995510293) (lf 3244303) (lf 1017906985415508131)) (node (lf 1417261) (lf 121510330736797) (lf 3162443) (lf 1417261)))) (node (node (node (lf 2483200005) (lf 12819226795) (lf 1585320401323032608) (lf 3375457)) (node (lf 46730922074131) (lf 516151) (lf 15772442795) (lf 125354526933016)) (node (lf 120956816408716) (lf 181426532859980) (lf 1121531562716496056) (lf 120956816408716)) (node (lf 56627600613411) (lf 136904298930389) (lf 3277089) (lf 56627600613411))) (node (node (lf 40134926082057) (lf 97318390276241) (lf 15369789603) (lf 3506535)) (node (lf 87421443301523) (lf 46734412161093) (lf 139104127393965) (lf 125355600674856)) (node (lf 1318945) (lf 13758931085) (lf 8255168575) (lf 1318945)) (node (lf 819750800968704162) (lf 1810525) (lf 3309867) (lf 819750800968704162))) (node (node (lf 95118293082253) (lf 105015642742935) (lf 1062975421309026468) (lf 3506547)) (node (lf 101715631349897) (lf 125908377247941) (lf 202317522370640) (lf 2064508)) (node (lf 123705863938193) (lf 1728595) (lf 3285391) (lf 123705863938193)) (node (lf 1400875) (lf 123709890978005) (lf 3440961) (lf 1400875))) (node (node (lf 9731940489) (lf 105015911211163) (lf 128108608659625) (lf 3506557)) (node (lf 120409073901723) (lf 44535120453641) (lf 16712130791) (lf 125358553464916)) (node (lf 55528357404707) (lf 12544200348022960848916) (lf 3457297) (lf 55528357404707)) (node (lf 130304007577765) (lf 6510338139) (lf 3342667) (lf 130304007577765)))) (node (node (node (lf 11074117765) (lf 16040583343) (lf 141302345375905) (lf 3490145)) (node (lf 46731190509573) (lf 4228341815) (lf 8389501035) (lf 1277980)) (node (lf 4228128799) (lf 15705260236) (lf 1007723) (lf 4228128799)) (node (lf 56628540203047) (lf 136903762026649) (lf 3211559) (lf 56628540203047))) (node (node (lf 92918464454789) (lf 3691405331) (lf 1053968771944571042) (lf 3457387)) (node (lf 86871620378770) (lf 46734143692805) (lf 909419) (lf 1409068)) (node (lf 53328528777233) (lf 1712209) (lf 210014908956734) (lf 53328528777233)) (node (lf 26940786663461) (lf 68725718605909) (lf 3473719) (lf 26940786663461))) (node (node (lf 112711552966797) (lf 1107989974287311014) (lf 1612349146651181126) (lf 3424633)) (node (lf 972878685320454294) (lf 1026932878649892996) (lf 202317387923504) (lf 136351656640566)) (node (lf 2617548835) (lf 745555) (lf 3449251) (lf 2617548835)) (node (lf 102816082665643) (lf 121510733455517) (lf 3547567) (lf 102816082665643))) (node (node (lf 11879587985) (lf 12550750362) (lf 136904835899593) (lf 3408255)) (node (lf 1286173) (lf 1477224663142154248) (lf 3080313) (lf 126458870415456)) (node (lf 10773348923200854310916) (lf 121510330785989) (lf 3326231) (lf 10773348923200854310916)) (node (lf 8707655931444491223180) (lf 6510338079) (lf 3375445) (lf 8707655931444491223180))))) (node (node (node (node (lf 1204357) (lf 3288719399) (lf 1843297) (lf 3473751)) (node (lf 3422740499) (lf 368669) (lf 1117020815994978472) (lf 85772107743256)) (node (lf 85837127537679366701088780) (lf 128107132035269) (lf 141303956299993) (lf 136354877866086)) (node (lf 125905692598437) (lf 120960776315076) (lf 3490073) (lf 125905692598437))) (node (node (lf 22541129293829) (lf 3288703017) (lf 1859683) (lf 3424613)) (node (lf 1677910035) (lf 105015844126878) (lf 110016824868412175078228012) (lf 126454307012636)) (node (lf 6375596055) (lf 6241755205) (lf 1711436586065690716) (lf 6375596055)) (node (lf 127004935774371) (lf 1117015867454554312) (lf 3408169) (lf 127004935774371))) (node (node (lf 110511187435657) (lf 1396149973036711974) (lf 1603340847750594596) (lf 3441009)) (node (lf 18143619768329) (lf 11953940561512800755716) (lf 131407411994799) (lf 1523770)) (node (lf 6509830161) (lf 53331750363153) (lf 17249009888) (lf 6509830161)) (node (lf 1333091880732491784) (lf 68725987057741) (lf 3506491) (lf 1333091880732491784))) (node (node (lf 11678236816) (lf 136901614297257) (lf 9076870068535266394278) (lf 3187075)) (node (lf 10404368998033204142098) (lf 179227241021511) (lf 811059) (lf 138550948364346)) (node (lf 11476967587) (lf 119860996235410) (lf 3227913) (lf 11476967587)) (node (lf 129205167055019) (lf 123709890863261) (lf 3424585) (lf 129205167055019)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 1585320401457348640) (lf 3178845)) (node (lf 14161240211) (lf 1564735) (lf 16040960235) (lf 102264782405656)) (node (lf 990879889489084556) (lf 8560262138234951729288) (lf 1153058410315186392) (lf 990879889489084556)) (node (lf 1026915284114751620) (lf 188021991850006) (lf 3359007) (lf 1026915284114751620))) (node (node (lf 22541666230281) (lf 3288670225) (lf 7181492323) (lf 3359079)) (node (lf 3691175955) (lf 401441) (lf 139104127590605) (lf 109962437656616)) (node (lf 10671579287) (lf 15906513101) (lf 16980476124) (lf 10671579287)) (node (lf 127005338427555) (lf 14832853203) (lf 3522857) (lf 127005338427555))) (node (node (lf 1155085) (lf 105015777091751) (lf 1062977070778040516) (lf 3539313)) (node (lf 1261021641035644936) (lf 125908377215173) (lf 7449976881) (lf 1867876)) (node (lf 123705863954585) (lf 123709085524113) (lf 3227907) (lf 123705863954585)) (node (lf 8560118005452542083208) (lf 51132995575837) (lf 3350935) (lf 8560118005452542083208))) (node (node (lf 5435957257) (lf 136351858360472) (lf 9076870067985174806694) (lf 3416479)) (node (lf 120407060603027) (lf 1646665) (lf 2023635) (lf 126457259802696)) (node (lf 1351717) (lf 1531274456545771588) (lf 3260687) (lf 1351717)) (node (lf 3288703013) (lf 139103053717661) (lf 3195211) (lf 3288703013)))) (node (node (node (lf 4630683653) (lf 16040452267) (lf 141302345490649) (lf 3408225)) (node (lf 46731190509587) (lf 516143) (lf 1071986469458690218) (lf 136349643374616)) (node (lf 120957017759884) (lf 1794253) (lf 1153058409375531192) (lf 120957017759884)) (node (lf 30239724216359) (lf 123709622493337) (lf 3178789) (lf 30239724216359))) (node (node (lf 9740061028098951421956) (lf 97318457376912) (lf 15772475619) (lf 3539303)) (node (lf 100615582834835) (lf 55530505183301) (lf 1067481769849749676) (lf 126455112319016)) (node (lf 2214846489) (lf 15906611405) (lf 7449862207) (lf 2214846489)) (node (lf 1035923583082487970) (lf 53332555817045) (lf 3277107) (lf 1035923583082487970))) (node (node (lf 95118293049477) (lf 135802505322647) (lf 1062977070777794724) (lf 3252619)) (node (lf 119309428072601) (lf 117111747289221) (lf 202317522370608) (lf 109963377180726)) (node (lf 123705863905425) (lf 696403) (lf 3293443) (lf 123705863905425)) (node (lf 10994520702001000833058) (lf 139103322218715) (lf 3473729) (lf 10994520702001000833058))) (node (node (lf 10805715081) (lf 104466155389082) (lf 136904835915977) (lf 3539325)) (node (lf 120409073868947) (lf 44535120437257) (lf 16712130743) (lf 126458065109076)) (node (lf 55528357437477) (lf 1531274456545656852) (lf 3490065) (lf 55528357437477)) (node (lf 130303739076749) (lf 6510338139) (lf 3178833) (lf 130303739076749)))) (node (node (node (lf 13221601413) (lf 1450033) (lf 9445746397716005191888) (lf 3514795)) (node (lf 10182981046450943836164) (lf 4228341807) (lf 8389501029) (lf 100066027552796)) (node (lf 6375612447) (lf 1679437) (lf 1007707) (lf 6375612447)) (node (lf 10847144907794660253730) (lf 136904298930377) (lf 3227943) (lf 10847144907794660253730))) (node (node (lf 92919001325701) (lf 3959840803) (lf 1876069) (lf 3195245)) (node (lf 100066162565266) (lf 55530236715013) (lf 909415) (lf 102266124582956)) (node (lf 6509830173) (lf 53331750395977) (lf 210014103650366) (lf 6509830173)) (node (lf 22542605918217) (lf 51133398294557) (lf 3506487) (lf 22542605918217))) (node (node (lf 148437157003280) (lf 1107989974287310998) (lf 1612349146651181094) (lf 3449251)) (node (lf 972878684850667656) (lf 1026937276696404100) (lf 1007715) (lf 138550679928886)) (node (lf 2885984291) (lf 679955) (lf 3482023) (lf 2885984291)) (node (lf 102815948431523) (lf 139103053766813) (lf 3227973) (lf 102815948431523))) (node (node (lf 14027071633) (lf 104466155389082) (lf 136904835899561) (lf 3441023)) (node (lf 6241361947) (lf 1477224663142137864) (lf 3080313) (lf 138553498501216)) (node (lf 95119098552483) (lf 990910679573217476) (lf 3375385) (lf 95119098552483)) (node (lf 1062946280693907596) (lf 778331) (lf 3391829) (lf 1062946280693907596))))) (node (node (node (node (lf 1335429) (lf 7449485359) (lf 53332690051153) (lf 3490135)) (node (lf 5570256915) (lf 1024045) (lf 7449976939) (lf 92369177608216)) (node (lf 121506840682651) (lf 8560262142083443769540) (lf 136905775456473) (lf 138553901154406)) (node (lf 125905424130181) (lf 6375923735) (lf 3522841) (lf 125905424130181))) (node (node (lf 22541666164741) (lf 401453) (lf 6913040483) (lf 3457381)) (node (lf 30238650343447) (lf 105015575691422) (lf 139104127639781) (lf 136349911810076)) (node (lf 86441664369572614550798358) (lf 5167947789) (lf 141304224653533) (lf 86441664369572614550798358)) (node (lf 100617059377319) (lf 1794139) (lf 3424553) (lf 100617059377319))) (node (node (lf 110512261243017) (lf 1396149973036711958) (lf 1603336999258325028) (lf 3457393)) (node (lf 18143619751945) (lf 117111747322053) (lf 16040935598) (lf 1638472)) (node (lf 87046200935750735069642768) (lf 5436416017) (lf 3162371) (lf 87046200935750735069642768)) (node (lf 101716705222823) (lf 53332555702301) (lf 3195197) (lf 101716705222823))) (node (node (lf 1187857) (lf 136901614297241) (lf 8781695141208057757862) (lf 3219847)) (node (lf 87421711769747) (lf 1638599) (lf 679987) (lf 116561655005256)) (node (lf 15235063971) (lf 1744981) (lf 3162383) (lf 15235063971)) (node (lf 129205167022243) (lf 139103322218653) (lf 3457353) (lf 129205167022243)))) (node (node (node (lf 2483101701) (lf 16040468655) (lf 12986944728738600452128) (lf 3277149)) (node (lf 115459056910483) (lf 516155) (lf 15906726059) (lf 109961363914776)) (node (lf 120957017759898) (lf 8560262142083443769480) (lf 1153058410315186360) (lf 120957017759898)) (node (lf 1368103) (lf 188022797156374) (lf 3490079) (lf 1368103))) (node (node (lf 40133852274697) (lf 401425) (lf 15504023779) (lf 3424615)) (node (lf 3691241495) (lf 175926021586976) (lf 139104127590573) (lf 116559507521576)) (node (lf 12819095707) (lf 14832738501) (lf 140754468831452) (lf 12819095707)) (node (lf 127005875298467) (lf 14832853147) (lf 3195179) (lf 127005875298467))) (node (node (lf 15944059559941) (lf 105015777091735) (lf 1062977070778040484) (lf 3359091)) (node (lf 1261025489527685128) (lf 117111478853765) (lf 7449747505) (lf 1884262)) (node (lf 88521223381137) (lf 123159329734856) (lf 3252619) (lf 88521223381137)) (node (lf 8560118009301034123400) (lf 105180088500219139439820828) (lf 3375425) (lf 8560118009301034123400))) (node (node (lf 5436088337) (lf 1531963) (lf 136904835916005) (lf 3441021)) (node (lf 120409073885339) (lf 44535120453701) (lf 1859795) (lf 136352864600136)) (node (lf 24741763391523) (lf 1531274456545771540) (lf 3293455) (lf 24741763391523)) (node (lf 130303739125925) (lf 139103053652125) (lf 3244363) (lf 130303739125925)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 141302345474265) (lf 3440993)) (node (lf 46731190542357) (lf 516127) (lf 1941613) (lf 92369446043676)) (node (lf 1302559) (lf 1925325) (lf 1024123) (lf 1302559)) (node (lf 56628003282983) (lf 136903762026697) (lf 3195173) (lf 56628003282983))) (node (node (lf 9740205143287027277828) (lf 3959873587) (lf 15504007331) (lf 3359083)) (node (lf 100615985504407) (lf 42336097181701) (lf 1957999) (lf 136350717116456)) (node (lf 6509830175) (lf 14832738445) (lf 210014909087838) (lf 6509830175)) (node (lf 1035927981531652258) (lf 68725987057755) (lf 3359031) (lf 1035927981531652258))) (node (node (lf 112710479093893) (lf 135801968320663) (lf 1892455) (lf 3375481)) (node (lf 828750302635278472) (lf 125908377182341) (lf 1657385143260282928) (lf 123157516910646)) (node (lf 1008894837821472912) (lf 6107603027) (lf 3326211) (lf 1008894837821472912)) (node (lf 10994736874783114616866) (lf 123709890977949) (lf 3506497) (lf 10994736874783114616866))) (node (node (lf 11879456905) (lf 12752216234) (lf 136904835915945) (lf 3359103)) (node (lf 981871590655615122) (lf 1477224663142154308) (lf 16577781943) (lf 136353669906516)) (node (lf 55528088969221) (lf 121510599237843) (lf 3227925) (lf 55528088969221)) (node (lf 792728653582860428) (lf 794719) (lf 3211601) (lf 792728653582860428)))) (node (node (node (lf 13221798021) (lf 3288719401) (lf 8302034753247350751392) (lf 3539297)) (node (lf 1237015) (lf 4228341791) (lf 7315693645) (lf 102265050841116)) (node (lf 2080595991) (lf 5436448837) (lf 1007675) (lf 2080595991)) (node (lf 10847144912193109418018) (lf 123709622395033) (lf 3309863) (lf 10847144912193109418018))) (node (node (lf 110511187370117) (lf 3959840787) (lf 59930162520101) (lf 3285391)) (node (lf 1253401) (lf 55531042086981) (lf 909359) (lf 116559775957036)) (node (lf 2214797329) (lf 5436448841) (lf 141304224751841) (lf 2214797329)) (node (lf 10920688686960707141640) (lf 53332555767885) (lf 3522871) (lf 10920688686960707141640))) (node (node (lf 1302673) (lf 1107986675685179542) (lf 1612345298024710182) (lf 3473785)) (node (lf 7969822190145161576584) (lf 1026937276964839556) (lf 1007699) (lf 109963645616186)) (node (lf 2886000675) (lf 14698586323) (lf 3514795) (lf 2886000675)) (node (lf 129204227498147) (lf 139103322218709) (lf 3211591) (lf 129204227498147))) (node (node (lf 14027202705) (lf 483373) (lf 128108474212521) (lf 3473791)) (node (lf 2214830101) (lf 114912455614661) (lf 3080313) (lf 126459138850916)) (node (lf 125905424130211) (lf 120960776315090) (lf 3408153) (lf 125905424130211)) (node (lf 1062944631225090188) (lf 6376087583) (lf 3424597) (lf 1062944631225090188))))))
set_option maxRecDepth 524288 in
private def p2478241 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c621884f08c23184413c461d81d20a8c13a40b386c202cc078808e88cf119c275846a8c2303d4005460b83c20c6a2e6c21b1061155e2e685568b9717342e545a18b9a16822bdc5cd0af50176308805c8007184400145518c7e15422cec6550b3915e632a85788aef19542bb45e18caa17822f6c6670bd9152e333854a8bb7199c31e45c78cce171a2b3c6650acd16b62ed85ac8bcb19742f2458d8cda16322b9c66d0ae5170e33685c28adf18742b7456b8c3a15aa303c61d0c0d17a630e85e88aeb19242ba40718c9201c22f3c6490c8d16d632486308b1f19242f3448b8cf2122a1d5c6790755049e33c812689d3194c274458d8ca213a2245c637091515d631d848a8ae718e424543ab8c160eaa120c5b50481049e2c681268adf163c09340718ae601c22b5c57500e101762b7805c8acf159c02e45558ad60172001c555000515462a880028aaf155c0014831891a131a2acc42f0ab11fee1af87fa8f6f08dc3db482f897a1eea3c4c35501560e2a2b6c56d00b9152e2a58002807700ec0e4455989ee13c2189c3130ab216822e0c6790b8101ee03d8788905b10cc0b5482b84660192327c6790c9d20a60ee8276904f0ac41b641df83be05aa412c7510cad208e13981f6866f0cd419b81fc9043078413b47198a2e13fc38c8524903f10041fe87688b23164402e42ef88160bbc1c4481d896e11b22c8c5670cca164240dc18508a9206625e86e2902f166c2cbc6670b2d15b631f856c902b014c085460386aa180c27f481386aa0dba408c09f0715203e3008656901b0d541c6480b8686136a3e7c0410f9d20260be81dd03ed201e0ee816a87e70d6c1f98388900b145c29d480380a6053c08a45478cca151c00145dd8caa17723bbc0ab0199196e32d865d0c8917f633682b10bfa0db22b2c6550ac9180e3bb836c8ab710342ad86028be717cc18948018a8614420dfc1bf031e09823e8c4270fa2169422247ff892e14b23fec3ed06fd1fee1ec83b08ff30d1417d471784be097410b87168f030d0c28187810cb51fde1d18481008e0c323fac3c106dd1fce26f836e8fc3029c051854e8f1f0ae43f046278156091a2c3c5250f1e189a2c0c65d0b0115862b085868ad315a402e47f185c61fbe213845a8f2711d428645a98f2616a22aec55d0b511fb602e85f50cca159a3f5c1ab04b51fa61aa85010eee0dba2d3c65d0b4d1f9e04f828d04b91f963af84128b0b063c2afc5850386157c2d547e38686104a2f7c5ef062516963c285a48fc3109c22147df857211223eec143019503e604480f88fb70a3412d47d9806603423ebc2d308a517c630785538626154c2f84299832a0a6412240f9825a03e23eac61d0b091c8e391858080331f2c0c381cd089e1144198801905b11cbe0a6872e8fa7066412247d183320702300c6790c010ebe1d780f68f9f061c0e647cd885e0b3423884508f97061c16b84508bd70d7c1be45498a9217ac18947c9897a0fdc29e47c7884e11123e2c22f0692136a3e1c2eb08f20b9a10ac48d098e086c10a82768f830a4c25e87108f7f01ac03482ae890f121c24484428f7b0d541c547bb884e11723dcc4e10a7517fe32e85fe8f6f0a6c12347b58f5201943d7c1db0f5d1ece166844c8f6303ac3b845ed8bda0c4a3d7c2a104ed1eb62a2852a8f57077413d47a981d20a8c13c45598ab217ca3d3c3f70a751e9611880648f47069c15082588a2b09a424085148f430e6406c479f89de0dfa0e8c1cf02c607423cec4f50a2514561d185148f3705fc0e64799885e11323cbc4af089d1e560d581cc8eeb0e843ba47938aba197a311c62309f91e4628984f305d51e3e324867083970b3422841a182fa08c40d081ca8f1b068c12f478b834609623c4c20d0e2f04ac032458b8ac2162a311c7170c451e1e26d84490c861e1633686228f070d7c1bf47818826156e2ad86168eff13bc1c0477d86aa0dc23bdc55b0cb613f2393c2af0bb31c9c2ec45898cce16223adc75b0bf91de625785288b5f199c2d747778e3e19623bac53f0a291dce1d183990ded1dc61b0808e8c4b197431245b18c7e16c23b7c4f308de14323b6c7510c251dae2db85a2897312e43b4c05d062615a433385ec8ecf096c12f813101750de6277837908a11d961f0837e8ec70fb4295476189e611bc287475f8bae186e30e861a8ebb0e6c289475b8cda18523acc4d50a6e1cce3a886408cef1ccc33b47438bb21d0c29d462f8cba18ba2dfc5610b7d1d5e1e18755827a10323a9c6210ea319e433b474f84560aba3a6c62f0cba19f23a5c65d0cb51d26217847308c91d1e25e84d48e8b0fdc20647438ac21a0a3a0c3ed0a591cfe33e85b98cba16e239ec38b0e7719f439cc65d0c051cde1af84f08e6b050c15747338cf2173a398c36106fd1cbe0aa80648c9f193c274472d80ba00e42b386650ac51cae02982008ae301742ac85708e53014c03243c987921032393c5010ac2198a335c66d0cd51c96133839b0a210d8e1b184f08c5b19e431645b78cf216da391c65d0ba5153e001805d0a96199c2b4454d8006153c2a647218ac2176238fc66d0bf91c7600183130a9a19542f7471b81de09ea38cc66b0e2f19b432c471584e607f2389c15302960192388c19908ba1394122470f81560e32148c0af07f20a44386c38b09ce091a1dcc3b907e61032385c2cd06f9) (ReplayFast.packedGroup 6 0x14e2485c5d30c2e191433e82af0a7a1e9c09b8145097e12ec28e8769109620cc194840a8b7b16f42dc86070cfa242a39ec25b04be0a3404f873d0a790b6642e82d9089924ae2e782ae924f12bc49344d7855e239426b48c7852a12fc11088c70a79227e1df82b3113e1d6e3ad836c923b146c48e492986aa0e22493c18510b9249614a8221055d248e04f80de92430214058491f9156075248ec51d0ed1246e2b485c705152466011821d0391245e21a84f0922b0f641bf4913859e0e02419c34910652446271845a921f02ac486c62709ce0e2a485c38b09be1e9a16cc01f05b1242627984770a1d1d7e3af82ae8cef0abc33b87c8920f0d0c26c490589421352481c3d90a55240619a852a91ff0ecc29548fd8e3e0dba47dc45b0c6618bc303867d071223e626f88ce91ef133422248f587ce14aa288c3930a2123ce17188568a6b050c1158033068603442c185810bce174c30b84d9055e14d420848678716219c065463585c618d2478c6070c6523be1ef853f0a55163e2c7861891db06040c4800a91d7150c3b748e9885e11a2473c2830d8923962f385d491c708440b481e891c3063c3ed48df8bc217ba46ec5b50b75236e270853891b3079c0b548d7815202942a748c9847208ec2a546358c6a139427187d311920e2231ac19908be18d431985bf0c0e1f4c273838891ab145c25e853711a71ccc26948d18bce136a467c3f70a6d0866279846908c606ce10c81b2919b0ae422184e306d9232e1f883889193181c2de48c78e661362339c3c10a4a19a433786730c0217fc3fac61b07820d541fb87f50716030420648c58d8e11d436748c3904a14ea460c23d0856163211fc23f06b2163245fc209040e070214cc23705311656271845e8a8f151c2ca48bd831e096a45dc5ef0856153245cc4f7086e06bc23245f1897614e21e7c5f1079d22de1e588a189461492162c8a1058922ae21588aa810f021c354416f82de06440e04655848a195412345958b2a05ea043c0870da51bce37980ce916b10cc00548b38866114a458c02702ee0712457c1c502b6070a43cc20903851fb60168743833e070a379c87903851a460cf81c08ccb135426d82090cbb1fb41a545c189aa03b625b8494810f1d0c0768691010e14aa0ebc3f10a75021e370852d010e1bcc2578664810f199424b81eb09fa195c3a8829d0cbe179c32c87850cc616b439086010b8216dc27c828f0456217c2a287270452136c4428405026a159c2fa80871076112418f834a810f15a42d785550b3a178428f817702e219742a6819f03ae08fc0e182710066031404382e5071922b625984ab063503b607686c4915705c422240ed81da1a2a425c4db10960d242b443d18c1e0f42454c1c1001e070a453c3b508192296190831f06e9228e11587269143009c00b81c4913f0d041df840a8c1f0dbc192837087a3154c30783d08c1b22642b3860d06aa1df41b7832507a1226e080836e82b300b409f80d081db1d0c27f86630e42195c3a8828f050209fc34d86bb0452226c0498099022a043c02d805501da152c0ac81350e9d056614e856881db056400580ed063612ac296489b89fe198c390828f0452147c32b87510a76158444e889a845308a409f82ae913b04d409280ca913713fc32c871f0a3e195c3a8828f0a76226429c829d097615a42f687e9064a1df244cc35707520dba44bc4050a890eae1ab83b507ea0eaa14fc51f024a0a7a44ac11b023a14ea425c4db09aa0d04425429d8a3e0a7425f853891270b042a547438e861aa240ec18f1039217e147885e8e871d0c369484d86862132448c39d10911d0e3a186d0911f12f429b488d8822133c29e488b893210a4222488986ae0ed41b7488789b2102429e48858976126426a429f853e14ea441c61b0b550b26164847108991d6625e87589103018c02f823490ff1ccc26a487d894e14b243dc75110d921e60c7809f04c121de2e787510a7921d614a82970aa921ce257852c8e871d0c2954871895a21be253831a90db147c14787a690d705d42224869828604e435148318456050c41882ae8e871d0c36248678c0215f2426c84d09b1219630d864a90c7025c1e1836e8e871d0c3454861842e06d242ec42f08de113a3a1c22b0a7e1b2c28f828f07ee1d0c42e485f8a3e211a418c5d70c36174c2f285811061217629f82af02861b2a42dc2d10899216623184690432131a42bc53710ab1cec1c44787844a12841a1878690a70ed41df85f290a30cec210484f8f0a190c3a3484d8c96186c209484b897617b217bc42f0b1e179c26d84d9092e12dc226846305620b8417b484988ea144a423c4bd0a7121162aa85e105c9210e2f286448037006c08a484188ea119241fc4970a5d20f6016814101a120ee01981c490730d641b7483789421f7a41ac51f0f4d0aee1a1802b05760bf2419c3410ed11e4e27987929063050c01983430fb20bf41b584128d7f125c26d4679806608ac3ef85a5038919b635d866784fe1b12332c27f0d7d197614d82370f6e091432ac19503221f82329c22709b51946237842f0c931144227833105b102f609680890179191e02981f68c7f07740be81a302d613ac12f825b016e0a84032804304660722059c0b50166035c3d1804300c918f612c825d09ee09dc0ee81b48c77208418d463981d609e231bc34d0101)) (q (ReplayFast.packedGroup 6 0x20a2225c18109621f5a024c08103ba112c0ff8167009201ec10e868f1342191a378c68b0d8e20ec3544647851a1b2c02585cf0baa1d442f3811507d60c6c24a84b709b20d0c37885058a2e1e9a225c4970092087414686cb009617542f3880b0d8d012e02582ae869f12a439f404b82861a2a024c08103a20774024804b03fa07dc225816302ce120c0fac21503430b9c236408183ba268402d8053063610e413d812f0f6a0a9c4bb821b03ea1252025c1dd134205f4404864700b60c6c21c827b12ee0202024c1dd000e012c0be86470092068413d8081825e0192025c28d03a20774003804b0a0a1874150806500a6191c0fe816302ce0b9c23489a5069e0cb4040434f80a60d3c040c08102661b3c3658677845619da4d3c7510f911416347826b0a091a3e4d0850987da141e456852c8a0b07442a1850e83a3077427684f5021209dc13d839307360e5c28485070a0a0a340978763135a074434749358d621ab435c86ab0d6a1a1c1fb82e3015624d2347c4f30d1e26920e8c00703a2202403980488e7f12c418d468f8d9613cc36784f513161bc434786d50a2e1cfa4d2c6b10d5a262c35a410983ba268439489a5063620a421c827b051a04bc27884f5134e26b408489a903fa05b4255810903fa125c1c082b109e61b4c28b86cd089218843a889af908e1b3a39fc0ab0e7d0426084837e935b083415349ab8d621acc35a84490ea61f224d4c977054d269e16689a88e5307744d08829134e0604219897713520b4c18d84a904f607fc0978728935310cc0c0837d08a60fac254831a934f001c09649a5858e0fac1be49a387460b9a480c9010a511fe601887f885370a6c12249a181de1eaa41cc0931071132e28e83f5099516a628185a910751e1e15c87868283050401680ce92eb1c7c3358974933f076c0fb499d81de09e24cdc48f04ed2666028811492770fdc4b045918b22051a2d2c5a50fbd201e21b817d100d242e07783b08c0b00b430242d989e60b62116c22d12751e1e0ba8786831b13dc0c648d988722362479c3f7121518161a486048167098c0594041830e01023b3c51d11e518fe131863e80331d9c00c403b846600ea4cbc26512f90636132818c88d713cc23543ab8a3a0eaa164c42f059122462798890932b0a0c369463780a618da4c9c1690369264611581c09223078413d4723859a0e02308c723019509260cc82488427262c363400581ea002400283190c22084c13d48e985c60e36300862d12220e32020c47f05a201044c28454862f06ac27b831691a7234c29e403b830600ea3e7c7ff09a91d9e23f87ce862f11cc474408b81161d9a16cc42f08c6216418b848d05b1263e0d382a104b518a6314861b126126361fb8930931712f447d4989868a0514209471d868a1042197c0eb02250af615a82bd0e390c2e1fb87a709be0e22098c25f0262096a096c38106fe0cbc16d404180820b441854089811204b24c3c4bd093a1cf426a828d0c82096c316818f0f752616196835091fb04f41e188fc8e7b145c24e895a8c670f041fb85170cde185c33e85250997102c26588ce85bf0cc416f462f86aa0fdc31784bd031e1cf2317c4bd0f7618cc317809f0cfa097414687c88427084c0f449838c26260630087bc92ff12743e348fd91fa10320dbc1d1036d1d6e24e85170eb523e628988f90a1d1d6e3ad852491f30e742a1475b897a19a431687ba8c670fdc25e87bb0c6618bc303867d11f20e2a181c1430fb104b609680ba839b06bc12f418d8356063412d84770a260c0c0d5821b128607342344303835611ac0e6c2e707461d9a0c6c4770a2606ac002800904be096c098875b08d61194181842f039a073c0c6882b841a20aa3adc1ab0117096c10d825f0116250c2784491830e05fc005430386060b9a13ec75b08150236279842f08de11a442c8463035e123424884f110ba113413e808d003e002a4bec4f308ee144a47dc2e307ee23ec26e84e310ad25ee27f8293118525e61a984df03ae0ec24bbc213042e05aa4bac7f30a4925ce1b8897189c6110a45dc42911751e56131879492df038409480dc80d701ac03684da92db01b403484108b2b16541c448dd843a073a304c2e3071d18160a0822d019e136c2f385828a9f06540c8854e89cf0ac4011830c849302ac1718605071a139c271824911ba117a302c6090c0a16fc2da824909ca117a3e0c6830cfe16fc2da87c092d7127422149678286259a4b4c4250885259e1e0840c8e7f066439f8846921b1e9c34186810b7e181c486496582861e9c06785610d05258e273838c92c314ec3b6840c8e7f1cfc125495f81560b8c406487f90fe14e23b5c1c30ed6092a4aec0930132152a421c4db10860bf24adc847097a21fa4acc47d0a25255e38f836c92ab1274224495389e611bc289493d897a24f2392c4f50e49254627a8265129f11f428748f386b60ff425e88f2929b0a544a5c2970ed125262408947872e144a4a2c4bf09761da24a1c435098d11ae23b846a9283063c23048fd91fa185249fc4810a2524ee01883471276210c26c493d908e1d3423040b1810602c249dc2e305f524e630d82ef06d924de2bc80b08fdf12f43f747f1897a1fc245ec28d117a070a49ac8050e760e3a499c4f7035e0982498c34308211cce29e8733120d24be42384dd08b524b626788330a36) (ReplayFast.packedGroup 6 0x12841138746818b13cc21b84f1042a0312098c131131e0192076c39d05cd03a61a184d2818b10dc29683ad07de0c6c0f3827b092a131413b80e9054d01de076805f80ee017a05ec65b09a9020642787c680bf02040ee805f0c3a0c0406289a1107602f20d0c133055d02f605e8167893a1b3205ec0bd0d51017e02f81dd0102059c0d081ad00f607cc0be830103fe03a419a41f382ce1aa20d6c8090d5106860b381dd010209d407483010d51059e06289a103ba020441d86cf04561b3436182930e79017e4d081dd01020c6c414843900be07f424a820d099203b602f81dd04f603a40b381ac80bf02040ee827b01d20c04354805f018a125c414828d017902ee0bb82c112a9017e06281a1093a069421b85210102077402f80bb03ee05ac1058234817702ec076405f82ce018402f82a71051051e0a38593097e15b20d0c9a103ba020441d86cc8177058c27980ba82cf07744d08081107610dc0d7816b09ee069406285210d9a1aa424e80bb01db1b44076882881a713cc42040bb81020124062816d02ce05f400389a103ba20ec10781f301760b7c29081a108ea1194246831b066e0cb447c826b07460c44069811483430124062816d02ce05f410780bb092e1b243eb86c30d8e145c14987df10fe18843158625097e12ec3a887210b5a19bc40282af038a149445b811d075201a43b440bb892e14840ee861d01761b243eb86c70fbe189432284d5096e068205dc00908ea119424684c7043623e449982670175083e02489a103ba020441d817d02ce05b406281fd043a0dec24e86c90a2e083c146820d046a01fc16e847508ca12dc43f42dd8d92127400386c705ba1f7c18d86250c8a1702107c21d08ae05f40b6882104b6083c13388b908ea23142d286f0835b077404081ad03f90b76364849d05ba1b1c19c87df0766161a1bdc1dd010207f40be8881035b26b441440c5934203140d64335866a0442182c3550e1d06b60d686d2841f083c26341ad8a5a077404081fd03fe09dc106827b025e059c02489a100120f9c29482a70a8a13d41b284f0818b22b43694077851a20a2024c68f0da607740408077034a1aa40628049105207f424b86d10d1e03b614685410ef61c6411587270c8a19f41d984db0266201419d840907e2108436540c583ba20a40408049134220ec03d80c50da204541d986cd093a1c62062c829010201ec0ee8077086e03140b581f3043a0a34347804913421c2427f87270cae197c3a885e7022a0f841f586fd063603b444340c590520a3403b81a501021aa4347804903ba063c0b181ad035e07dc0ff821d092e1eac09780650da61b4436184fd0e4e195c33186590b6e16b433582450496070c27080c50a4a1a2c1d988028103020441441a5834a201a180c80903a308cc3d2407780ee20a20e3c1fd03ee125c0b6844480ef01dc34780490a8101de04087ab025e01dc415880880ef02043b189a103ba20ec03b816d03ee087414686cd0da61cf4367407781021d8c4d081dd1076012403b89a103ba020441d86cd009226840ee808110761eac0e3849703fa04bc106806500fe07fc0b3849d0e0e140421386590f0a111c15884c9092a0c6c1f58338838f1c0424e870880ef1d8c14686a900ee02f438187070213188c3e340778e0a01dc38440bd8d9e01de28b822b12b501260ee89a103a201241cb810909de09dc13d828d010204bc41d81c7017a05b40b1807703fa125c1bd83010266041c1c282b1090614341828403083a1b2c4d586770d9d120e0e880490d1e07741cb810904ee13bc04081c7017a058c13d812f00ee07f41bd83010906251c4d0883b051a0bb436986cd118a1f5c39e44838a86054438982a104d50dee23a85cd08c90c064d0868f00920e5c08481dd04ee09ec09780811076074427781c7017a05b403b81fd0602120c14684030c6e0dec35886b30d721ad4282875312fd0dee024839713421a3c08481dd04ee09ec09780811076074427781c7017a05b403b81fd0602120c20186370046125c1bd463787c2107a241c07909050dee146837b045607142d385d300961b2a1bdc73f0fa10c0602483970212077413b808106f609ec097807703fa125c05e816302da074427781c7134220ec146868f06220cec196831b091a0c0423684830c6e18fc3d087290df91e8611584db0c821b2c3a885048e531c1c1fb84bd11a518fe35886b90d6a0fdc46a4483892e1ed43e84301860211941754077872e01ec106806500ee01fc1bd831186220c2423a82ea817b07440248397021213bc0ee82770102071c13d812f03ee25dc0b5807b00ca01dc03f80bd128e11d4175830906f70dec08a40bd849a02f43d0826a838f07744a4817d1012071c0b5404983ba01241c9872909de09dc13d8081025e120c0be8809046625dc03244839342077402483930e5209dc040883b09de0f8434781d10c7e120a41dc181069e07fa31fc1dd04ee09ec09784030c7e01ec106841f00fe019231fc1dd03fa07dc0b181f489071aa414686cf04561b3439e86d280931a3c0e881dd134201241cd872909de09dc13d8081025e18fc32381fd03ee0d3c0b184828fa31f443ebc22b0d511f4636686c30d521f443674483873607d424185430a191cfe2a187248c8f04bc03d820d00ca01dc06c80e1049e02f231fc081101218fc4d640498092))) (q (q (ReplayFast.packedGroup 6 0x354440804704c61e8c06b879b82921e6a49bc2890da5131e3688937013e131a4a1c7bd101e13fa263c50107ee131a49bc9370da124e60a780d6926f035443280471253098c06b85e182660fdc2f089218b9a1032381c70304b1235646a84fe8a631374298845c920f1c14371851f051e230e46184fe91ff0b8c09e83c30ab623f2430c2e311f9035636580d504361b4436783a3042520661e086fc902b097c430825c8d4f1a9c1cd86a0902309dc12d8211132512560f0849481ab1b2c06a821b048602fc36786a90da613fc32b86610c021d442f483f70a0a0a5c40886c907321b1c17183890ff20e3c1ae893710e920461e088fe8dfb201421dc2ab0819035636580d5013e086c21d44c79302195a21dc6cf07ee140c32b8601071e1ef417186c907321b1a06ac0d50d9501a603485908537204437e40d58d52035410d80bf05360e6428186570cc2180430d83f703ce0a5c14a86cf0d8e1a6c47d82e3027604f426083f30ae20c842f9429b8d9213fc36784f9048606d648388d481ab13e426280d50369094641284fe836b13e410d8243017e13fc0da828f120e1b820dac4ff0cae1d441fb886d103214f206ac4f901aa06d414686a9041713fc0f3c74b053506d613b81e704161eb206ac6a9043613fc3a580d5049e06d421d8258849f0a8412c821104ed035610d80d504a2093a21dc28d053708ac479425189f2094413c882101de131c139c4b3063509463d487af08760944139829a887703ac40a806484e709cc085805500150a6e13d80ef06ca13c414d84ab095e10ea14dc4f9098d093e10d84ff09f20e9412180bf049e18e414d86c9120f173447fc6610c360a5c32b860107ee1fa43de840d016205142bc8874853713fc33185ad0e42195c3a8860105da02fc14d424f89fe198c2d687210cae1d4430082ed017e0a3447f824f05371b3c36486bb001623f411183f7001a0abc29e8137028a130c22c829a91ff0d4c17685ad0d9e1aec11183f70a060abc32b8137028a18043a883890a7a116426188a905370a6c0e148d5934e195a459c4af11652046130816904ed201e14086c48fb71aec142869a8e3b0f7408746fd84c209dc10881b48dcb0a2437e46bd8cae1d4437282870d79178e49885e18ef6185a01dc263035613dc14282810d761b14403825f026202d401d800a8af7098c0d584f707ee13ec32b86010ea20ddc26f881104bd122632b84fe86ef06ac27b87db0f4d04ee09d871c84371b2c10d8457048602fc1bb82ed07321b241fb835509fe195c32c86610c021d4438f861b11fa1ef417285df0bc617842bd848911aa103419083b50bd912263a8851b119e1e9c24482971242193a47ec3f7125123e6259852c91cb198430d86570ea218041fb87a70616180c205851b0a3a0b9418f88de91ab0d5409b82ab01621e9c444860f0a3617ba1bbc8d506ee2376369887985121a6a415c28f0d890dde46a821b09ee1a6c27c882b06ee1b22415c6c7027a0f0c3c0421f8aaa21d410f82ae86ef1eb41ec83e906ee20aa179c3f70cc2186c33185ad0cae1d4430089890816103419e82ad026e0aac3d3830b0a7a2474179887891ab235446e88808dcb21b437248dd91aa086c36984ff0cae19843a8861b07ee1f0e282889b05561f0c401c8030f691af643686bc90f71b14281887b0cad235610d84f9117313141d241cd89ee073244dc6d3050e1aea02bc0570229221e09b840c9103239c369486586ce0e9242cc3f7106a1cec3de421b90b21b4413181ab09ee268c23b821a90b31b44365839b13460e8c13384f70d8e1b241fb83550a160f044208505051a0aac12e840d013e260a285c6c90d8e1aa436987d705b20d0c36682b90f0e09f435d83b30a5a125c25584db0c8614ac3c2850b0886109442c484f8572255a420c3550cf61a0438f8607127120fe09b8768907713dc3da8053029e200c08583dd07de03ac1b2882b922e0c6a414c8090f520192404c4f703620a8413047d18956131a3e3c3db07d60c6a3a3c4370e8d1f0e1d9840c8f4b098c0d582588f430b5c3cec18908a51e5e0c287968f37053c032476384c6097a3a9c3ed07090c4e189819e8e8f06bc234418783461e6a028c18700a20082318c63105a51cfe02287288e5701140324729829e0382387c22b120d1c2601e80dc85d311dc24082e8843711a4233825b0436250a383c4b307de14b2236c46d0f861192119c23309661caa381c1a700c90b4e169831a8d730b4c258845485ab0fac16a46b58b3e067a359c561013e033a347c42f030a114231fc18f0c470a3412c462187660e1216ac2d5070918761f6859903c21a622e6c54511fd170600e8112839f10bc43e885880f301e403f81ce8b7b20fc22142d988de0b622d2c2cd07090c862068321082116661ec83e90635164e2b0872104be096c04f828d019e0abc01188dc8b0f11dc27982690eb914361fb85bc899309943ce430186020aba263c5450a5113162a28762891b063c04f82588907003c396417990661042001c0030b3205e2223c543129d102615f8442875b022412c437b81fe226a19bc4df111d0cd61aa83f711f90cb626d886512610c0647284d885bf127c2f942dd813e0e3a160c95d0ad10a6e01b85650aa9093e0758639049e023a107c1450ae1083611b829a84170fbc0fec3dd063507ce10986ca835b) (ReplayFast.packedGroup 6 0x2512186c12b054d0c261d282ed06121bdc46a86f486131b4446a81c885df0afc3018329089106ce077871c82c711a423181630365095e037859084330fdc1e088410a09001e217821908d2001c0b1865084ab091412380ad0a9d079e25b818f08cd072627f86570c021d4447e87a705ca146c28e88e50bbe0efc2f6414989fe0a4c0f341078b9a1b72028c3f70d561abc35b829309fe25ec32b84e10b6e18043a8824511fa116429e40458c5a1d4422e84dd111d010602880450082265c365804504c6010427a8051127e1a92020c6cb0da201142bd804080eb06ac27b87628083010446e8041008a014403a84ed02920dfc1c083db020e00f4023812d05a6072404f80b504ae1824005817f11b107264838880820f13b41bf8263075e03744b780e1013e095412b810704f21824489800b09f61dcc35e41498082011413180510392010c0238881101e027c3d180650292036a0e4c3f70392027c4a186c883930114131805101b901d6020804504c6014403a809f016e0724021804700ca263c30441c980ea02dc05a826301c2053c03281a7131e13ec35e877304620724098c183001501d613180db10ca1c5a020c0750262010216ec47309221e52098c04500761a6a03ac051008a010427b81ab0af61d8c04f8075098a1bda03ac3f7035613dc131835507161ce433e886d0d8a178c09840418da201d402082eb008a01441fb86cf0d360b74213813d008e13ec32c86610f0a186c208840d06760ecc18482b10a8a16f203ac0750da1061e02382cd08fe0c3203ac04105d6011413180510d9a0b74023847f061a061c168800b016a121a020c45f09da01443fe80410da201d41c786ce80eb011413182ef0e0a1bbc37b83f705c60ae41aa80750bf617341b6438f89fe195c3a8860107ee011402385e1013e0cda177c4ff0cae1804330861b071e1bd437683f705dd0e3e27f86570ea2180402286e7071e21b437088610dbd0e3e02182630f5201943d1809f07ee0e3a373c4ff0cae1804022826300a20fdc375838e8bc324a402244878bc2037a1c7c7bd071e0b8c373445f808a098c22f86d10d9e13ec24386568dd7027c06e42f385e61b1a2f1c0430e51117e022805100820b7417586cd008e098c23f8187061e0c34168800b016a037c03e871685bb0fdc2f186d08083011402882dd0d9a098c02383af08fe061c00582eb00810ebe05a80dc85bb011413182dd0e021bfc37582f387ee13fc17180750cad0b762a287ad120214a41ee886e808b011436540758c020b7422f4045808a0bcc39285430d52014402282f309ea099c3ae83af08ae23143eb83f7068601d406c86810cfe186c2f3893109b604f4350c4970c5f1d0434d407588ae13d4133875d118a0d0c4a986cd00ea1a6c09e89310c32179c38784db096e125c25086bb0a5a0f641f4831b04a710d424a407589ea099c3ae847507da1d4c3d4837f0f3e14b403a835f066207d4129899b06350ebe36787d707ee0ebc362851f0eb2125c3a081f2890f12f431687510f7623843e443af84ce13d43678213090e1a6c3ae847b0d9a12f43eb828510221aec14682a105461f24395867f0b6a179c3dd84d509b2063c24b833b04be14b418880b5075e0b3c3d5800a890f1ea439f881105420192179c051008a0bcc13384f510010bce3548051008a099c179895309ea144c22b862f0d8a0a3c36488c50fae1b3406c8355057223cc1a183f70d061a0442085e50c4a231c44f87330e42186c1da82fd090e0abc4b6883e8c5f13d4133851312a6115c36488c50d9a0d5415c878706860fdc13e86bb078620ec34d42f38d9e13d4133851309ea1b24109862f08f61b32022c0450d95048e091838a808b1b4402286a885df17341aa82ef0c05011627e80450cae06d63a880d990da1b12022c04509fa04f4330861b126e0fdc490404589fa1a6c32b86610c361d4402286a080e7019c3da40458cae18041fb81b500a2131436786c90f7a027c414814f01b2011403986c7022a0ecc17941b5836a1b2a350c3f70f861b4a03ac0dd01b6093c03a8064836b1b4443d81b50da6140432b86610ea2186c1fb82890dfa226c34d83b3100506d635481b50d92140c26287db0cc2186c0da83f70df220843d687550b321a8237cc28d03cd06d63688243017e13fc32b86610ea2186c37c81b50da520661fa88a68ee705f40e881c88df30fdc40c463f89ba211a10dc6c70d921a6c1fb88fe80a3086c02886ce83e70a0434d405180a20e8c0f940d5834e0722028c0d50d95010616880510081117e3a886010c5a0e2426f84e30a7618fc22f44c7807a219406b814900c9035626380d504361c143b9898b0ddd0356263821b11721be406a809f101f0fdc36786c705c613ec407838e8df30e6437a86f912730fdc28b84ff0cae1d4444740d59172035410d83f71102178c483c26310ca1e8c48382a300c9241e13188650f521c0a19bc33707151a9610986ce8bc724e437686a5027a178a304c3f7120e13fc32b86010ea2251c29d828f0c121b7a4a3c4df071522e626388b907321b2245cc3f7098e086c45c86f50dda13fc330861b098a1a9409e8930917322e449cc6c70d360b8c09e825109f623ec32b86610982130c300861b06160fcc09d832112951d561d9875490cb010c49c44c78da2131c43288dd07ee251c04f8942928f)) (q (ReplayFast.packedGroup 6 0x3bc35d80610d9a128404086cf06ca022448b893303d320240f4406188f621c4296806107de059418d800b0926216a14cc7d70d8e1bc444187e2852306e43eb81430e6a09f62eb861b0e89095604b833484371b2c10b81430da213fc330861b1032197c2f386630e4206e410c83b30fae151415789250a5e0a5c24b884a843313fc330861b00fd085e002868a83e7055c01c851b0a92158a0abc53903e614ea013c02701a1014e07781b30226014c0ab41f9895607840fc421589021322107c5711096221416f42078e0e09e4077863a840b1afc29641fd877e0d0420941f7928a062c0b78221080e135a0fac925055e062c1fd888c83e70fec4a241f18e0e03bc18d41c98862113a0dbc91d0ed225142148572832303bc0d9811300a607c40ab812b04e9034e06985388293034448c82ae820f0fdc4b6407f82861d1203cc51d07ea10ec29d406188f6115422782d1116900c6018854e800b00143654051897a18b43a8892e80830d7c48a400580a20014020806100f20104184407980a20014020807f00c30e6c134858700f20184352407f80a2131434d8285040a1aea030c2690736011c24087f7061e0b1c03040518d92001403f80510da60f0428b80410292041c149826907ee08644b081330d8e011c070414987460ebc361407f82921b2203cc2e90f2101861a8806100fe06dc03c414f89420d0c3294149820e0a4c0a4800504d2053c0c8897d0d9e1f243b6845e83230f0c07d83a31346086c36386cf06aa117c16c8615109e1b320a7c107052600140a48269032225f4367869b05d61a941fb87c9008e12043fb8681061e181c19583510f7a053c491419185260e8c4d1835507ee1b1c352834308ee13cc16c86cd113e0ae413e88c707660ed4296849711a612dc25d84630be610941078629088505263648051820e0144368410b87f6221a069c2af0826081c4964051852613fc32b87510b6e18041fb825500a20a440a2810a80a313fc32b87510c0216dc14983f7039223f429e87b908b20912024c231133d001600286ca800f0a4c00381fc804b1a0433f86070b6a0b8c2ca4005804a237402880250082001436182930da60a1c47385170d76141433d866b0092034c1bf838107660fac1ed87c70a4a078424b83c90016015400f81fe81a701241af8361009e002c16a80550636078413d86470e2a07dc24b801f0c421492027c04906be0d84005827705aa182a012c6a9029200140288041004a1b140f986c50ffa0d7c13f85090d75009636183f70526034c14c869b0b9e17542eb813d0b6e1d4430d87b90f4e14f412282470a36147425f822b032202b40578833081e0f1c4a285ef0a9a013c01240d38d861ff43a983ed057613bc276835f0a5a21c410a833103fa12d4367899b091e09ec09782a7042e034c0fa427384e60dfc13989170b3109ce1af8361018a18740f082730a59031613b80c504f50aee3fe874106be22b214cc57b0d3509561fb829309fe25ec32b866109c2146c28e85b70c021d4430d8245052214f420882091065011625e8044833311d427980d308d212dc17088550a79062e4a2891d0a71001600286a882df14f429d851d1289042e29e853b097e137c44f891c81ef24742c64005800a041c1fb86c907860a4c09e850a818b04bc07b407d8456213201fc22b097a21dc1574007800e00fc27087d2800b1a6c36483f7000900fe25e8847000e1d343884005800a041c0a4829300a207f42a186d30d9e145c1e088050cf619ac3b781670a49001600286c880371b3c363846f05ed001e2dc867d0b7616d40cc8531108d00161fb8107000a1b14149851f0a761a0c2df82370fa60a6434086070bd21c8411582af026e051447e825505762112002c521020e0a4c0a48051008209bc3eb81fd0d9e0d5400286cd11e6169c2dc87390c4a0a4438688fd015a001c17285df0b8e0a2c0ba84a102de224c22440078526121c1a182b90e66227c0a2827d076a2512002c42f000e006c01f810b001200140c5887110b900fe27980c50015006e237842f0ede0b4401f879906221144293898500fa006a003c2e7000d07f614984bd0f8214f2085c0eb0c7209ec0f081db061a042c087805b03f90f2607589110635031606284f101a60d940b4871a80e3236c1224025804a01c20a4c6a90da20524083420b80da104a083c0410d85014610580510736041c35186e5050a1b04102c7d10b321eb2083c05107360e641b3820b0082178408386ab0d6e1ab41fb8293027a25ec27f84e10cae198c33085b70c021c8430d824505220abc09d8321040a2472083c04100a20e6c1cc820b06ce1784083813d079204f414985e387ee121e115875f12610f2624386ee820f04f436d83f70a06198430d840d0792041a2f0c69d0d4e052434b45bd885a11722bdc13d0fae0aba285c40d0c3e1c843a7420f826e083a243c2931145117e1fb875684171b2c028804104160e6c184c6c307ee1b4418486d2841701441cd84c4803b007416d40518d961aa4028804107461b0c10586c9075f0a4c36382190da5001e279846f000d082e36189a307461b24290829307ee0d5436386350d9e13cc28540518082082c1d286ab05261adc35782ed00a20722105c04104160e3e14986c28613145c4bd420b86120e941c7820b0ded0e3e36882ed08ae0722194c517116e) (ReplayFast.packedGroup 6 0xecc1da83bf10e61b3406981b50b9d034e28f8143055e249411781570d0619fc2b085e70196034400780a90ed22514396849901d101f60a182e900f9030e02986bb00fe001434580790da6006c05080fb0d36050c137870701860ecc1da83bf0a5a21cc24b84ab0d9a0c6c07780d30b9e17442e985d50ea21c7c2c085e712f203441b8800f05721f140f940d382860abc492828b03a608bc2e481570b62154c33d84bb085215cc0ae81d48187050c17480c306020a62029c6bb00fe001434580790da6006c05080fb0286024c04c80530d8a147c06983b3076a0efc1b488730d9a000c46085d10c2a19ec0fa40d382860c0406985cf0bae1d4430d82f681a7147c0a1896107ea0fec1808093124a15a42c4895d01ca08f40ae82710b8a170c30d867b01a5014e03f80050d1601e4369801b014203ec34d870700a60ecc29684ab03220c6a029c0790da601fc002868b0036028407d869b0e0e050c0b6830104fa09bc34d868b02861b4c1578299043a045c0fc831b07ba014a07dc143012e0f0c22f82e90c2a0b5403e40a180f21b4c002868b00fe006c0dc81430fae20c433b87350d9e23142e785d30baa086c27986010ea216042f383b3076a0efc15380270a5a073c24b86cd02e222143e2885303ee155c030c09301420caa00dc68b00360a4c36184f50d52099414786c5051a03ea00dc2930d8613d414786c5051a050c13c8277020a088c0ba86cd050a1a6c31c80ef10e2018429683b300350416146828f0d8a09e407181b9052e0a540a186bb040e1a6c3eb8097078614d422f86130c3e185430c83ab0ac2162c2d6871f0bce20f4082837510ea083c19385dd0589042e28d85f08187050c1054085828607b4157407d82860c0416389250ace158c157896107ea01f4309861f0c2a1d442b0871f0a720344159837480fb050c18082c7124a1f8c0fe81f50d06158424180d080f300141d180050d160f0403c82190da101e614986c300f20014345807f02da099435482a9010a1b3414986c309ea050c1e08517003611ec33983550c66125c2ff882708a9006e36387e3068601f430c84bd00350216149828f02860f0428b817702e202142a882410ce60d541fb843f081a186c27440858782024c1ac8839018617ec2ff80850cde193c21f852480f3001434581430782145c0a086d109fe1c6432b86610ea2186c085807908260d9414a835082830f0428b80050d16050c49d82930d860a3427a825b00fe001434581410d5206ac367818f07820cd43ad86cc866b13d4290844682830a4c361828d09ea097404f825b031e0a5c14a8143078214841548141066a1b320a0c171018625742b48141005a157a061c3c101850cd614986c309ea150c287876108f61b3c36384bd00f9030e3ee857f0e3e25d4220837480ff0d9c03f80c3066906fe39d87b8804f026401340c38da60f0400283af051a0a4c36184f50a86030c132895104b61b340c781ab0eb61b3a061c6d30d161aa40df82930d8613d414686d30782184c30f86150c0216b438f82a9018506fe1fb896681870fdc1aa88130716030c04f81be875f001436983a38a2e1a2c1e0814312750cd6002807f06690d964b083f50cae198c33087510e42186c0694351893620ca19ac68b0da61b4427f86570cb21984300871f0fe9034e08580d286571844157431187a21fca186c1c5117e031c306420b84160b1e2eb861b02860b1a184c2af11a21752105c5d30bae160430d820b01a10c0611783490fca0aba159c01104562514159803885ef147c4b083f503fa055a174c3fb0216258430a82d58e3e1fca163c4131032173c2e887510e3e1fcc45281568523232432a42178f7e033a0e9c51f0a36147414585cb0be501fe14881d30d52001403f828d05260a3c36186c509ea099407dc25d01b3022413c407f8d96085c0e986a90522050c03f869b012e0f0c22f86130c3e18543a887210e3e0abc3ed8375045e0ac406c86cd10c6222415f84df02ad036623e84af103501fe365821703a61aa4148814300fe0ecc1df83b501b2184c30f86150ea21c843c282af124a089c117818b0d76055c1fd887309ba14f447b86cc81b31b2c10b81d30d520a4403f83b5077e0ecc07d814305aa1b1c16f86cd05d21b1406c86830e42216405482c685d31b2c0a1852104de0ba42e786010ea20fdc1aa838b0f4e104429e80a90a3612fc41942e982860abc0fa82270cf60a2c3c285c91116154a16fc6a909021b2c0a1887305761aec11382af0b9e18043a8853d097a1b3c27982a7039d0b56365821702862632163c2af124a07d411787690cf61e1444542bb87ee1b2a03fc0fb0286148403f86130c3e18543a887210f0a0abc113822f0d760364137829907f614f44b084bd099a13743678445124e1b3214cc143055e2494113891a85231b2c10b82558da2173410c41f5855e08bc0fa41d3842e1b2c0e982550d35086e14886ca83a7086c10b81b90d961f5c14c83b3077e0ed415d828d05260a3c14b82950d861b1427a82070a5a125c4cd827904ee03bc0e988e310e20984366809f0c0a212c0db8642857706e43eb81430e6a20c42e785d30c021d442d386770d9e231415381c1031e119c25b8301080e14f2153c2e111f90a6600286cb042e050c0dc821b05321f5c148828d05260a3c36186c509ea18e413c820704ee)))) (q (q (q (ReplayFast.packedGroup 6 0x25f2064c8470e9a1fc2061c1910edd007e00f80bb801e028e29f80a300e71aec294852b120212ac03940a3850a23d434d407387aa0c6a003c0070d9d01861258239033901364578742803f1b4c35480c3017e013422b800f06ce007c039806104d603ea030c22b0a2e1b3424e806110fe0abc25f8135027e032419483bb0a49018611585d50bce136c2e88785115602ec2e985a70a2e21fc25f80c90a4a0eec45b84bb001e101403085f30bda17bc2d085f701461fb41a540c98456003c20286750cde19c439085ad0bfe18942f382af1156136c09a813f02ae070c02e859f0192067a051c5cf0ba216dc3c280bb11561534051823b048d032633486750b6e1c842d682af116204d409f82910ad101ce02680c3003e0a0c3628517051208ac05f84f3001e0d9c039846f085e03ec44d869b00ee0324234846505c203b425b85390d061a0439085ad0c0e0abc0998159092e113442e816d03121bc400582ff020a04420acc51710fd044620f8355119503260d8824d0e262674410808d86360f940da407382ce090c14186c50a2e0a241158457001e101444d869b0d9a21fc25d84bf011a22dc29283bb00e619e40bb806080e715242fa822b00e61da41a581350611023611586750cde1c8431282af115604d409f805d0d6a06f2030c517045621fc25f84bb00660ae433c884302e20cfc1a3808d0a4a0eec2f787690a9a04d4030408d8cd21d4440f8804803f030c02682930d860a3c362828d0512003c0468497093a1b34237885d0f32007c44d869b00ee20844ce800b06360414075805b022209d2046c28f0d8a0a3414480c90d9a226c34d808d1042267418d84b105920b9a064c28f0d8a0aac1438297052a0a4c1468517051208ac2798457001e101444d869b039e22dc29283b30776057401680c9012602641b581b511761c4c22188090d6618aa064c02d045613cc22b8159031e098404f80c90afe160c3c285e7115622141894159805a070c2d587d502b1073e33a866f037a1584312818f115609840cf809f0b36167c4ae805d005a03220dec6750cde19c42d685ff0c4a179c45881c31156136c01681410ad20f2c15f895d0a960d641b9411183b61c4c08840fb89e6254c07d819181da0b620abc0c7114a0502061c6a9009a003c20280c30d160a1c14182890d8a064434d81510d7606d41d98156836b01dc08a810f00aa03ac0054191892e1274366846f10ba1e6435d869b003e01dc0a8800b01d6041408741578a2e1494115887f097e19a433a86710ea21c842f382af09b6225412b40c38526013400782870d860a34115851709e61a2c133825d04b6030c05b818f0362019403388750aca1b3424e815707960eec0aec295052e15a42d7828f045625344a2888508521904321848b0f0a247a0abc49d0a4a19d433785ad0bfe189445481c3119a00da026c04d0da501f638f877c809b1aa4367807d01d2099c1158517001e101425e8995050e226c345804d108e1cf44ad86830cf619fc24d84a30a461c842d6871f0b6a179c15784d9026a04fc0838157115e070c0cb85690ed2165c4ae835702f6005c1b94157818e06f41b784e308b9041e1158991038a065c0a0404d8d8a0a2434d868b0a2e08ac25e84f5001e0a341558821020e125c24d84a30a4605740b6819109b219043258751111e055c033802d0ad6013410081ff03b608d20c8c0730676145c4a68157074e0d5c447831b0cf60f9402d85fd0671057634584bd0456057426c86410c9a1d442d6888f038a00b40ab415d852e0a541158405028207142d18751111e01cc0abc295103d050601680330cb9041e1468517045612f414384d50c821934321862d0ac216b433588b70a4a0eec08386f3005a06f42de894c820f0a5c14a84bd045626440e28193005a25342b4842d0ae616bc0ea410587ae0f941e4407d8d5201f4074c6cf01cf001c361407d8d521b3c03e89950d8a1b4c27a800f01ce21e407d82870a2e08ac35d805f102a027c363803301d204144d786830e4216b415781c3115e04d409f81970581041614682ab04b6161406740fb873a11ec28940e9806603342be85830ea2157445e89ae80fb1aa436986cf0a2e03a427a800f080a08ac25e868b0742144c23d82890d8e1a6c1aa807d05c608b40a8818f032e215c06d825b0802027c1468591071a24aa074c6a90da61b3c27a80e78456261c36640b98172039c047407d8d8e0b8c03e87e7127903964b8837281a7089c48240c38742254a050c39f0e5e036c07080b70e55022e27a83a112b102161288846810306ac27a899701da022c235407f85c612f43b384d909aa116c1918347085a1da203ec6cf097a1b1c171880d11e2118203cc17509420202029c4f70fd5003e00786ca807304fc2b4400f80f21b4c002868b001e095200dc279104203bc3da82330635003e002868b028601e4369807f0036028402980850b9e174c2eb87510b02186c40c81fd0e8a0ecc3ff807d01a2003c083815703ee146c1fd85491262158c01c407d800a1a2c0a1807900fe1b4c00d8053010a175c30d807d06920aec208407d800a1a2c04c8093028601e403f86d30036028402980850b9e175c30d8745076607f440c875102ae07dc28d83fb10a624c42ab86c702e60b7c3664053800a01e4369868b014201fc00d86bb00a6030c362851f00fa) (ReplayFast.packedGroup 6 0xa1435d88210f5e09e403280f306360f8c47c40378d5213f432f85e70cb21c7c33185ad0cae180414b8295052621d42b28579050a1aec058809b012a040c01b40b186aa1fa430783b3077a21cc3b488850d9900de058854d0c06203445782f1006d031e13187af014102f605e853b113a031a00fc01f0da5033629e805109c20e1c123405b897a0a3426e853308ba123419b401f8a2e033400f805f09fe195c33186590ea21c8433588050a7222dc25d84bf103e012609f822f055d007e14786c5003e0a1c144828d001e1a6c35d80771042267418d83e500b601240c1832f00150126410899d0636016c1f281b500921c4a066c0cd0d162204007801905121b4428b84fd0cae19643a8866b108e14e414384b70d361aec3678151036a0ecc1eb83e50a4a0c6c24b8252819b0a34144800f050e2204046c08d0d1502f628d851d0179031e29c853b097e1832061c11d02321ef205ec4df062102ee25e845d0a7a13640cb811d04ad022e27e86630e4208ac157813f026a04e432f85e70cb21e1438f85ad0cae1d44007840500fa14e429d84bf0c1a0c3401c817112b9007e00f86d280fb01f424f84a103a501f626e886b09b6110c18f81d2804f0abc07f81010fd1007e354807d0a2e007c00784050116017c27e86570cc6196432f87510e4215842d6871f0cd6179c01388a30a7214ec25f813f026a08ac01c83291132031c457895c804f0a1c21e822b05260a5414b82ab004e02ec0e181c5115e05ec40b819e8177145c45b822b005a00cc0a0821f09b613642ee8523058a0db41ab83288117145c02f84fd0cc6196432f85ad0f0a19ac2f38287116e02ec04586cc8177145c27e86590cd622dc32b8751114614e429d813f097612fc40f408b8456022a03ec6a90a2e007c00c8541001e08ac03e805f09fa195c331865f0ea21c842f38289050e02f429c853b055e12dc1f88283026602ec24b86cf0d8a1aec34d842f036a0f5c1f28495063502f61438289051a0a3c34586c5011b1aec34d882102a22674046407d8456145c00f80190a82003c02f84fd0cae198c32c865f0ea216b43c2866b0bce0a2414388b70d9a1a2c34d849d110a054403e81d701771c6426d83b310a1022e442807d852a0a4c1158517093a1c6445584db077617cc2d0819f038601b40ae405f80321b4200fc01f00be1b4c35484bd0a2e10f400c800f080a08ac14386d109fa021433186590cbe0a5414b85610b5a1c7c33585e7116e136426a8141020e22bc1558523004e20e42a3405f8da600642a0805e80c30a4c042405f8d5212f428b8019001e08ac14386d109fa195c32f87510bce217c423888f0512136414683f106761a2c36286bb0d3620840a8899d08420f9418d401f8da6006425e86d10d9a1f5c27e849d0179006600c805f001e0d9c00f853f02221b3c17680c2803f006400f805f08fa003c36786d309e610bc144869b11ce226c0d281850d1e217419884a906360f5c07785c106c6002a00cc01f00be003c00c853f12a211f4361829301da03ec3ba868a8033003c00f805f0032018422b847d05d6022c0a486d30d861b1c28b80ab073a26bc34186810e4215842df86070c4e092c3c482390336100405d86830ac202ac03e84e7019901f603e867a829301841c7408b88ae0bac23e80fb0d161b1c1d08515008e0c3c20d80e080c3018436340198032022c1c784570da61b0c28b895f0e7626ba045c01f00be003c4a8847d0992105c20c89950d8a1b4c44d8289036a1a6a00cc01f01f60bb402f847d001e0d9c04582e30d160e844ac86d30d8613ac28b8293127a0a1c0c786bb00320614324408b803e03ec02f800f01161a2a088c53f0d8e1b3c1ce879281db02ac47a80730d36089c09c8097065502ee4ae8039042e15a202fc0bb11021b3402f86d2810309940404061873a085202fc05f04de007c0dc8517093a04441328149050e226c361829301da1a0c33d867f0e4216fc33585e7116e14941dd8157045e0884030815f014e091c12584e5047206742cd85af0bda07542ba415f80ba06dc2d981d50472057c12241898bda05662cd819c80c312ec4a285ed014e166c030824682af09943618293093a0abc09a813f06521352076c6c305260524144869b050e127428b8539100a12dc25d84bf07e2055c45b852507660eec2f6803901da08bc40f40ed85261b3c00f800f055e17442ea87850bce11dc27984db01da0cec20f8713035208c40ed8465084a13bc21a81c71216016c18d4039826a00e20abc4bf0d860a4c00f81b90cd219d433787210bca17fc3128159055e08bc26781890802055a0c4c2b90fbe0bf42218973005210ac049800281db13cc1ce80ed0d8e118c15c896882b319bc31285ff0cd204d409f81570ad20ae42218973085625720abc6010d8621141824149893a145c00f800f097a109c3618293108e19ec33f87850b6a179c3c784430fde134c36382b105c20cec240839d060d044602f801f001e0444144889b0d9e1a6c484897d0832105c0da4111893a145c00f8457084e041439e89af055a1a0c33d867f0e4215843c2866b0b6a25fc2218525105e05b41b5818f0291041614982a90d8613d44c3405f803e017c07dc2690d15017e369801f001e017c34580fb0d9d017e22b828911361a2c34d83a100be054407081b5007a041400540fb8742)) (q (ReplayFast.packedGroup 6 0x9c27f865f0bce02fc06984bd0d9e13dc0d5808904c1008e02f801f001e008434d83e7051a0a4c361827904ee18e43d4802709f202fc13683ad042205a438980651332002a010c0270272025c02f84ff0cae198c32c87510e42158438f892501960084024804c80430a5c146802700be04e404b84ff0cc6158406880230e422494039801f05520a1413b82790d76076c0f081dd00fe019c01780650d8e03c4079800b0636060c1658059004101fe27f86590e3e197c2f380b080e7009c09c807300be228c3544073804e025c09c80bf051a0a4c02f84f909fe09b433185610196027c14286c30d76093c31e40718d9614fc03940698b9215b404680c3014e049a02dc02709fe198c39080490cae1d4432c871f0ac2003c202801f0a4202f2026c097015201fc409403b8b6e02ac3138037049608e446484bf02b100de2db875111b6189a013c05b006e026c00f80710032003c20280270d361b4401d80c709fe19b432b87510b6e19641f386c5046e147c10687b7053a26bc14f804d0d9a028403440c780e21aa2050c22f01420aba04dc0190da2176400f80cd001e0f9c345803b003200dc01386d1080a031c0a8809a81431ffc05040cd804e1a6a034c7850ea201742cf806906aa06740ad816105de03da063c227055e14b424b84ff0cae197c2f384d50ea212fc050c4ff0cae197c2db85e7012a095c26d4071804e003c2028037003e08ac01d805f09fe195c331865f0b6e1d4403887210bce0abc04a825709b61a6c1f387fe81371a6c35d83e70369025608c889509c2091a01dc03b0d85009e403805b004d01c63a885b7097e0654038408d8ea216dc090811f0f72091a03fc3bd079a062a013c05f04a2017c01d8037004e0a1400f800f043a0884115808d09fe195c32c85b70f0a01fc050809501361b0c06187b90a7614f412284dd099a11140ad8002818704940638247093e0afc27284428143003c00f8285043a08ac03f84ff0cae16dc04682ad044202841e680fd0d86031c057812680ff1aa403f86ba814308ac27f86590f0a1c7c32b85b70442028436180c3018f0ffc09282470496138411c8539108e12ec0c4402780be00dc01340c38fe614ea050c2bf093e0392046c01f044e088411787d70d861aec27f86570cb21e1403486cf009a1b34046853b0a7a05bc26e84cd081102361fe818b079a0afc30140698b6e12f40668846807700ec02dc5d30e96006402bc4ff0da1013623980568077016c026803b001e101401b801f00321b44362869b0a3e0f9c27e86570cb21d443c2829d0a7614e44d784b7097613dc0d58069045e1334036c7490d9a11b440f8425081101a6157851f09fa195c32f87510bce0a7444a80c680b7006436885d9001e007c01b868b0076023411382af0d16013400f800f003200ec368806d05460a84032804300ce04cc0468263080a13f432b865f0c02179c02d86cf09ee06ac12f809f016a0b7436687bd0802051c069405b8d360f9c25e80d300f9013602f85d900b600dc3eb82af0d521b14336827f003e003c01d869b07ce016c362851f0fae017c1218521080a00dc27e86570cc6196432f862d0ea216b42f380a1053a14e444a84bb04ae01a426d81c5115e01342cd85db01fe1b34252887d01860c7418d40ff82ee10fc11f854a807700ec40340fb830222ca061c3dd10e502ee219844a80f313dc3a3401d8666007202dc03b003e00dc00c800f00b61b4427e86570cc6196432f87510e421e142f38078814318fc05d407980f2023635d869b07ce05440da4079880a1a6c1f386a90d36089c157813300f201f636681b301d901e6113852100fa034c44a84bf018d016e00c800f080a1a54342868707ce08ac27e86570cc6197c30087210bce0abc296849709aa136c25f80c304ad015e21787968077007c01b8019001e1a2c02b82850da200ec27e86cf0cae198c32c84bd0ea21c8438f85390a7a137c200837b055e2494117821d09fa19842f486590f0a098c0dc86bb0ace15a43d7856300b6026c04a80a10a9600d4363807900ff1b34439818507c60f540fc831a80f310ac15c844309a20bf202dc4fd0cb21e1438f86570ea2016c1d987e880b721cc366852d092e12cc255831b074e062c1e682bf01c9015e00c86d109fa198c39087d7004d00de14986c3006e017c00f805700f20a3c346869f09fa197c2f386570ea218b4300800f02a20f9c14b82950552098c14680530dc612f426c805b00fe0cec44786df07e20e7c20f407980ae00dc02f801f051a01b6007868b04c6014c34d86cf09fa0f9c25e865f011a26742f380d301da1b3202bc28f0d8a00dc02f801f001e13f433186590cbe16b43c285e705520a3413b82970a4201b434d86a907ce05444ce86390f5203b4366807900ce01940f181e50016015c18d407985520a5c14a8293051e21d42b6859d0b9201e414540ed90e214b203cc079094222ac0ba869080db09e420286850d0e0f9c4ce852d092e266c26d81f106361a2418e84ad0d2605d40e081c5106e01b433240c784ae081201bc38f00be0a3c01b86c5052e0a54146800f0d16098c02986cf09fe195c32f862d0bce03b4117807f0d8e0a1406386ba81db13fc32f85e70cae18b414b8295001e101415485670bea12f403f84d509b20c8c1a54037851e1b1402f828d003e003c3eb803700ce) (ReplayFast.packedGroup 6 0x25e0d886ce812706bc367408d886e1b3a045c1ab0d9d021e23986ce810711e4367408189ee1b3a03fc4710d9d01f623286ce80f710bc367407388ae0baa038c399030d01a628c83b70a49017e11385030cb6136a02cc5dd0bf1001e27c8006809f0c5418c84b4809b0e2c1c480af108900fe0d18772800b0554002402980520adc17e402f867e0d1c0c5402d89520722012c26d04b9006636880078042001c477802f005a0a4c365801581560062003c02f000e005401080250d96017c369402d800e1b0a012c0250da500661fb8018800f001c00a84f504ca25240104015800e01341cb802f017e0054135802d09e62122016c02f002a013c034838f00fd0056354802f005a050c00a807d08ae001c176822b0e6a173c2eb86010ea2186c1fb807a805b013c3654015800e01f423a804d005e02fc146828f0d8a005416687cd00e21e6200ac02f000e013c026803f09ea01f405f828d051e1b1400a86cb04f20224130818f10d2090c1cb86cd051a0d9c05f8059005a09cc34c402d87ee08ac14a829700e622c40e181c1005a05c443a88d70a9a02441ae886680e70fdc2d585a70c361914039407d809e13d403e86a900ff1b2c017822b0e6a173c3a887c90d9d01f601780bf051a0a3c362827901120a6a03dc30b0a7a1e9c19082e50976147446f4073910a0ee40bc40698d621aac1fb8068809f028c01fc6d3005e001c039804d072e145c47386a90512226c365869b07ee050c01284f51002013c146824d12c20ecc1bf84ef06a6066401f86ce809f208402787c706fd01ce0178007017e01cc135889101d21aa2039c6d30042001c1ce88e70512226c34d807b05460a843b280650e260d7c1a684030c6d01c64cd827904ee02240b281ef03d1001e00386d080d30a4c05580198a1a189c0df890e800f01a400c802f000e0b9c03986c7031a11dc365814307ee24c430980370d85001e02688ef000d01a600c8007005e0134477808080cf207c0b74019805e001c14786c500320a4c146804d0d8613d413280530d4a1b2c29f851080330a4c14682a905561b1c00c80bf00b21b0c35486c909ea005401982790d360224130818f038616ac3ea861b01a2040c3f1807080b30a1436186c90d36005627a820707da09e429682770112266c4718260800f1b443698059005e001c00a807d0d96009628b86c3052602ac1fb890c802b001c02c802f00d223ac4d285170d96050c03383f70f4e1b1c36786830d0200cc17180250ac217a44b282f90ff2065c0c987d9002a235a033c295052e1b2c0a186c70d9e00cc0334069800e008402c802f11ce0b9c03f8069017e020c49a807f0106145c04383f70f4e1a0c34085bf0c0e243c36140878dd21b5c12486fa81070b9c1498297052a1aac36a86d70066050c03386d900d313cc237842f02c60de4278406787ee0b8c034806711f60cf41a284b880ff13d4173807308de10bc03c8463096e01fc040c6cb02861b1c2f186a880ff0d9c28b82890d96050c34d86c70d5200cc1fb88cf0d061a042b0861b0606033c2088083013e0d1443a8577013a00343d8800a80e71a9436540078042001c02fc8e70512017c44d406d815601b202fc0730d35001e47380210726016401780bf00be1aa4361826b12a6001a036c5b70c0201b202fc05f004101f62a1895080f7013c3b240598da60164366406d92c6189a02cc021005e0a0c362805905121aa444d869b00da1b0c14980ab00e61b2c1fb85050a1a1cec487407380ee0e4c1f0876506c2013c005818300aa06d4089807b104501b605f86a90a2e13d4132806d0d96050c10986cf035611dc1bb85930d0501b635482650d8e145c04086cf020a032202cc021005e01b40dc82890a2e0b9c36386c30d3600cc14980ab0492016436786cb09e60e4c3b287d709de127443f881d0ed501b614186c5005e008402f86cb02860fdc363849d04560d0c196406987e60edc2ad40678822163c17d405f8512226c34d83e10f5e1c4c0da405b813e0d6c1c54059852602ac4b24037815616dc01b81e70495013600c86c88077007416d833103f500be01786d080630b5c1c2402b805600c2017c68b0042001401788ef0da500e607386a8805f0a1c35d88e705121a6c0a883e10369008600786c8803f0e84002401b808e00f4096400f8042006c00f8521004e02fc1b386c50a3e017c27f800f010a195c33186590d9e16dc3a88721053a14e414084b70d36016c1f3802f0076030401c87b712ba1b0c27b81ab0e921b341aa88c080770d9c01380bf003e148400d802100be13fc3318721001e1b14140869b07ce00bc0dc805b0132147c32b87510a7212ec25b80490a760a7432c8785010a1b3c15784cd009a00ec361404d89ee06ac036402f8fae068404340219056006e00f8521004e09bc010805f09fe003c32b86630cb2197c2db87510e421e142f3801b00b6012404980990d360f9c01781b9009a1aec0da88730e2604cc36682030f5e1b0c034828a809b012411387ff055e04cc09a81b301da1b3406984bf0aaa15340b9842b088900be00f805f001e0084013801b0d360f9c27f86630e4214843eb86a9055e022c099807c804713dc0d5826080370a4c1468021003e1a6c3618639004600bc35d80770262006a017c02300be007c00780210d360f9c14682930d86267407686cd04f2))) (q (q (ReplayFast.packedGroup 6 0x1aa419d80230e4e04cc037810507e214ec26e8443088a005c02c4023851a0a4c361800501b2008a020c66700420334064804101b9013e010801909f2013c09e8070803b0e0c1bf801d01da03a204cc0b7011d02560788529120601d605b831a80e313fc330861b0e8a0ecc061404f822e030a01bc01d01d100be21587e1048d00b600c86c7005a1b3403a804f011d00b6016807b074e003c364835f07b201dc36180570cbe179c14982270cae198c2db87510e4200dc25f82af012a1ffc0174037844e1f3a016c00f097a089c36483d90f9e044400c402780e2035c016831b004e0f6404f402780e2035c016831b06be006436980df004e0264361829309fa0b9c32b8289000200dc08e868a81bf1b4c03880d7005a0c6c28b835f003212f427f86570ea214dc14483f101be047a090c6c9050e089c14286d30d42135208fc0ef0761047606780a506fd046e06f8782823302941c2400981660024077827a821f043c34d40e581ca1a6a02ac0550d35045e1f6869a822b0fac34d40ef81de1a6a075c0eb0d3500d60408034821b145c29c410792f6006207fc02b070100f601e869a81fb003c36480f701c103c61f480f081f701c4059811a81e70d7c06780f306fd000e001844911160af2074c1150d35039e1af807681bf0f6c34d409781d221e2026c2d1009900960408023004900d612d825d012e00d2065c2870da50306073869a804f0304043807b01421f2c01340a581d21a6a003c00701bd02460528091019503e616780c9019a0df207bc34f0d75013e0f5804e81e323e435d40e18f421aea06fc1210d75002600486ba813b027435d40dd8a0e1aea053c0a70d7500b601686ba81b703ec35d40d78d721aea05dc0bb0d75035647686ba81731ebc35d40b789561aea05ac4a90d75015602a86ba8167077435d40af89661aea056c4af0d7501b603682e1006d029e21c81de8147076c35d409f90e61aea030c0610031009e1b0802b05ce1244013408f819a14b202bc00700ad019600286c2808b12f41a483410c021d441fb80450a7a14dc0cb84df00ca2472039c1810d7501c60c286ba80d3140432d880a80cb0fe409140638cc2186c32c866b0cae1d441db84cb00d101761e288a080a71004461404d8f3a1aea023c5170cde191433e852509a614dc1d9811e8087140432b862d0fe100fe09b81450ad100f607e811c805f00bc26d403b8192046201ac12900c9009e2198124803f06ec26a401b87b217aa002c021000a033c13180270086006c03280b701ee036a00dc027007a011c00280cf003e00d43ed803b00160d8400d403b80c607440d3817d03b205ac01d877e806b00f402380cf04c6039c07480db070a02d400e800b05b60434039831501f1009e00280cf04c603744b780e1016a039c013800b007e1f6a013c263000a033c07080e7004e060c3ed402784c60014067896f01c203fc03280e700ba1f6a00fc01904c602fc01386c9006a0b9c36380c100a21222002c3f7000e1b44002809f09f6195c30087510716137c467853b051a12f4029400584c6007c3c58259034e001434d804d0f3601c2002c005004101c613180db01ae011c08384f504b9001600f82630f160014005825d09ea1b44047807110f5023e02180ac800b04f400f8263007a035c06e839907361b1c368877b0c2e0ee40518263000a0fdc47d8703064204ec26184c1022e1da2026c2630d36023c263806500160d8405c401f803e0a84362886d04a2006200fc01f009a002c0108771025e0194152800501650136131878d014e13d4368802110f60a8c0328043000a037c1cc82f2803f098c384803d051a007c01086d101ae04ac00280650542013436240ad800a035a047c8650d3501d6280865b029d01ce0d18263131e078c27584ed02d605fc00d40718f4601c4032808f054613b412e407181e21e8c032405d84620352026c0cf09f6209441a4035808e01c4039807480570d840054015819e033439840018526122400a83f70b6e18043a8870d0f4e14f43dc80af015a137c28e851b048a13fc1c482090cc211642f4861b1066102c093856700ba013448e85630b3e0c9417e802b006a00040ce412787ee1d443d384ff0cc2186c28e85b70c0214f428d870d015e1ee412282091066051420840bd8a5a02f4294412588fe072a090c77910e602f644b80cc80eb01d405a80bc823f0fc419d8102823b0394032406b8686017a008c4ff0ef6198c32c86450b5a1e142508175044a071422484db00d6004417a80588237068c416411986be03cc38540a9815215ba03fc07f00f61eca089c22b0b5104463bd8644812b046c04a4107880a0e92082c41f0d95040e20e86ca8203108c36540ff82aa1b2a07ec14b0d9503de0a686ca81e70f4c36540ed88321b2a074c3e10d95039e0a886ca81cb054c36540d1882a1b2a067c3950d9503361ef86ca81930e44365409b895a026a063c2cd07321dfa02cc31f058601641a540c580e601c2046c08d00ef020427840518c5a12f4171894100a1014e1318052801300240ee80770189030e20287ac80a30b8c25e88e9013e188c0284037806e1b3a011c0230d9d014e02986ce81830c5c36740bd85ba1b3a058c8090d9d029e0e686ce81471e9436740a18ab21b3a03cc0790d9d01d603a86ce813b0694367409b85921b3a04cc7cd0d9d) (ReplayFast.packedGroup 5 0xa0c04b86c500621cc4144800900150006000801880231b4c00c80bf0d86015c14180cb0d8a005435486630ac21c8432b85b70a2e0a4c114801d00221b1c01980ab0c4e1ddc029824b0476005c009854e803b0a4c3eb804a802b000c04380268023000c01d80f700fd000e00c80110006005427e865f0bce195c3a88719076e007414b82950552212a00ec5170f4e004200dc0010d8500560b380028023008400c8003002a1b3427c81b9003612740088029019e032427d848505ce195c32f862d0bce007c00e8079014a0a0c362802f004a00f2014c011014a13e400185210a821b3424e8517002a06e427f86570cc6197c31687210bce08ac00f84db067604040818133018203941f882af04da041c14680350d85007e36684bd0212007c4174015802a1aa2011c009005d005600a800311ce1b3424e85170032006c0328719051201841d980c1013a00ba00ac019002a000c27c85210a821b3424e80c909fe1c643a583b3008e12dc25e8083003a0204045879f00f9005601180150005008e1b3801b0d9a000c00c868b093a1c64144828307661b1401186c7013a00a43618037805e02e401e402f821e03a40758055001500a63668003093a006427d86590f0a19842f486630e42195c3a885b705121c6428b8293020e0124086810b075212fc1e7833f056a00a44b584e5005d009605180b10542022413a40238d8e010c36640158512030400a401d8d161b0c149805700da195a00dc2870005005e08986c6802b0294067801a80230a24001400d86be0c6a001c6d30022006401084f9017a006400686c5000609fc010811709f202dc057831b0a560d7c44b801c801b00840018117003213f432f85e70cae1d4430086c70d9a13e400a852d112e125c0068017019e030400dc0370231005e1138885035a006406984bf0d16017c19f83470036207c00b805b1299003601081170a5a0054006835f01de0dfc06887fa80370064085822701a6017c39384bf067e04d4033400d81e201d2001c01909fa19643c286630ac21c8432b87510c5a198436386cd004213e41428095112e0334403852d013203c424b831b074e0d7c1bf80cf01a21a2c1d8813901221fc4071808901ea249400b87270216012445187d7013a002c00680030856110c15a8769103e02a200bc01909f20a3414980250d85005608b852a8023013c02080190042033406486cd09fa195c32c85b70f0a0044296809901e2125c18d835f003603e4158844308921094272842702da01dc3618293048a189c0c7868b002a002c059816a8023006427e865f0bce19643c286570ea203241768367044e004425081ad09b6)) (q (ReplayFast.packedGroup 4 0x145c00c8017014a0214030882b0d86014c01b40178002000c36989390031005602284d880270ecc020400b80720002004c0090015003600280c90231002e025800a800300040104003822e0102000c017000200c40018013002a039c18d4003802e000c142862e8007000c01280930086029c006808c800700c402480470005005e00c80010036005c00e803d007600cc00a831a803b0334016801d0a59005e00c80490036023a005c00b002e0c6a001c02b0142000a003c0070005014e07d8002809b0134001404f818e000a025c0d5000501260568002808f0384001404380e6000a020c09f000500fe3918002807b01fc001403b8076000a01ac0c5000500ce04d8002806301ec001402f8b4a000a014c0db0005009e1698002804b02ec001401f90fa000a00ec8710005005e05a8002802b129c0014013895a000a005c453000500262188002800b0b3400140018da60a1c00086d30006002400286a90032020403d87d705061b1439b80f700fe03843638011019e025c398800b00e6024c05d88d90635004627e865f0bce1964335851700ba01a4387849b00c612fc2f6803f0a461e02004c28700061a2c00c808100f60a0c36280150e6e1aa407e80f700fe0a2400b816d08a618c4004802a80031b4c008868b0d86032c0018001019e) (q (ReplayFast.packedGroup 3 0x1b24001800101e6033c00280cd070a007c01340058006000436980cb05060a2436280a50182008a000c019000e0a1400380010da6002400286c6801304f40098780800b000c02480050732013c026802901fd001e00b8007022e00243ff806b0d8d00260018399005d001e369800180320a2400082870456001c00886c6800f000c0028399005e00fc08d811506c2002418d40018002000c35480350425000e0018285000600840038936800700840008019097a000c1b385030cbe179c09040038042000400c84f9000609b427f86570cbe179c00a800d0d8e01440054015800212f43eb80150d51000e00080030da6) (ReplayFast.packedGroup 0 0x1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478241 : (runProg 6 (evenMask 217) (s2478241,get4 s2478241 0) p2478241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h28 h30 h32 h43 h44 h52 h56 h58 h63 h74 h89 h90 h122 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2478241 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1128 u94 94),(R u63 (R u43 Z2401 43) 63),Z3716⟩,⟨Z386,(R u32 (R u30 Z1503 30) 32),Z2693,Z3885⟩,⟨(R u30 Z668 30),Z1850,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4155⟩,⟨Z897,(R (R Z2167 u74 74) u122 122),Z3434,Z897⟩⟩,⟨⟨(R Z87 u74 74),(R u56 (R u32 Z1191 32) 56),Z2485,Z3775⟩,⟨Z494,Z1590,(R u56 Z2766 56),Z3971⟩,⟨(R u7 Z720 7),(R u37 Z1907 37),Z3158,(R u7 Z720 7)⟩,⟨Z944,Z2268,Z3506,Z944⟩⟩,⟨⟨Z183,(R Z1256 u26 26),Z2560,Z3826⟩,⟨Z547,Z1732,(R u63 Z2817 63),Z4010⟩,⟨Z776,(R u56 Z2025 56),(R (R (R Z3312 u96 96) u120 120) u127 127),Z776⟩,⟨(R (R Z992 u28 28) u52 52),Z2341,Z3589,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1393 u89 89),(R (R Z2619 u52 52) u59 59),Z3863⟩,⟨(R Z598 u74 74),Z1765,(R u57 Z2925 57),Z4056⟩,⟨(R u1 Z827 1),(R u121 Z2100 121),Z3339,(R u1 Z827 1)⟩,⟨Z1058,Z2368,Z3645,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1148 7),Z2444,Z3724⟩,⟨(R u65 Z424 65),(R u32 (R u30 Z1516 30) 32),(R u37 Z2712 37),Z3941⟩,⟨Z687,Z1866,Z3088,Z4165⟩,⟨Z909,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3443,Z909⟩⟩,⟨⟨Z156,(R u32 Z1199 32),(R u57 Z2493 57),Z3782⟩,⟨(R u43 Z500 43),(R u32 (R u30 Z1608 30) 32),Z2786,(R (R Z3981 u26 26) u90 90)⟩,⟨(R u71 Z736 71),(R u37 Z1913 37),(R (R (R Z3206 u94 94) u122 122) u125 125),(R u71 Z736 71)⟩,⟨Z950,(R u37 Z2278 37),Z3512,Z950⟩⟩,⟨⟨(R Z189 u67 67),(R (R Z1365 u28 28) u59 59),(R (R Z2567 u52 52) u58 58),Z3830⟩,⟨(R Z567 u28 28),Z1750,(R (R (R Z2857 u103 103) u120 120) u127 127),(R (R Z4025 u26 26) u90 90)⟩,⟨Z785,(R u56 Z2031 56),Z3318,Z785⟩,⟨Z1017,Z2345,Z3602,Z1017⟩⟩,⟨⟨(R u7 Z339 7),Z1440,Z2644,Z3873⟩,⟨Z628,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4107⟩,⟨(R u65 Z849 65),Z2124,Z3384,(R u65 Z849 65)⟩,⟨(R Z1072 u69 69),Z2372,Z3658,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z441,(R u32 Z1559 32),(R u101 Z2742 101),Z3951⟩,⟨(R Z702 u94 94),Z1870,(R Z3101 u122 122),(R Z702 u94 94)⟩,⟨Z919,Z2260,Z3469,Z919⟩⟩,⟨⟨Z160,Z1209,(R u121 Z2519 121),Z3789⟩,⟨(R Z514 u3 3),Z1712,Z2798,Z3992⟩,⟨(R u71 Z748 71),(R u101 Z1937 101),(R u63 Z3225 63),(R u71 Z748 71)⟩,⟨Z961,(R Z2325 u125 125),Z3522,Z961⟩⟩,⟨⟨Z284,Z1374,(R Z2591 u122 122),Z3835⟩,⟨(R (R Z572 u28 28) u44 44),Z1754,(R u56 Z2875 56),(R (R Z4031 u26 26) u90 90)⟩,⟨Z797,(R (R Z2061 u103 103) u120 120),Z3323,Z797⟩,⟨Z1022,Z2353,Z3615,Z1022⟩⟩,⟨⟨Z360,Z1473,Z2676,Z3877⟩,⟨Z637,Z1822,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z4112⟩,⟨Z868,(R (R Z2141 u44 44) u58 58),Z3390,Z868⟩,⟨Z1112,Z2382,Z3666,Z1112⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1174 71),Z2480,Z3761⟩,⟨Z455,Z1564,(R u56 Z2754 56),Z3961⟩,⟨(R u7 Z710 7),(R u101 Z1901 101),(R u57 Z3111 57),(R u7 Z710 7)⟩,⟨Z926,Z2264,Z3495,Z926⟩⟩,⟨⟨(R Z164 u3 3),(R u57 Z1250 57),(R u121 Z2532 121),Z3803⟩,⟨Z531,Z1726,(R u56 Z2807 56),Z3997⟩,⟨(R u32 Z770 32),Z1957,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R u32 Z770 32)⟩,⟨Z970,Z2333,Z3575,Z970⟩⟩,⟨⟨Z292,(R Z1388 u89 89),Z2613,Z3859⟩,⟨(R Z594 u74 74),(R Z1760 u97 97),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4045⟩,⟨Z811,(R u57 Z2074 57),Z3328,Z811⟩,⟨Z1050,Z2361,Z3619,Z1050⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2683,Z3881⟩,⟨(R Z651 u69 69),(R (R Z1842 u44 44) u52 52),Z3052,Z4138⟩,⟨(R Z885 u26 26),Z2145,Z3425,(R Z885 u26 26)⟩,⟨(R Z1124 u94 94),(R u43 Z2389 43),Z3691,(R Z1124 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1129,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3719⟩,⟨(R u1 Z389 1),(R u32 (R u30 Z1504 30) 32),(R Z2696 u120 120),Z3886⟩,⟨(R u30 Z671 30),Z1853,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4156⟩,⟨Z902,(R (R Z2168 u74 74) u122 122),Z3436,Z902⟩⟩,⟨⟨Z141,(R u32 Z1193 32),Z2487,Z3776⟩,⟨Z496,Z1591,(R u56 Z2767 56),Z3973⟩,⟨(R u7 Z722 7),(R u37 Z1908 37),(R u30 Z3178 30),(R u7 Z722 7)⟩,⟨Z945,Z2269,Z3508,Z945⟩⟩,⟨⟨Z184,Z1341,(R (R Z2562 u52 52) u58 58),Z3827⟩,⟨Z548,(R Z1734 u33 33),(R u63 Z2824 63),(R (R Z4017 u26 26) u90 90)⟩,⟨(R u32 Z777 32),(R u56 Z2028 56),(R (R (R Z3314 u96 96) u120 120) u127 127),(R u32 Z777 32)⟩,⟨(R (R Z995 u28 28) u52 52),Z2342,Z3591,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z330 71),Z1428,Z2641,Z3864⟩,⟨Z599,(R u43 Z1773 43),(R u57 Z2926 57),Z4060⟩,⟨(R u65 Z840 65),(R u121 Z2109 121),Z3351,(R u65 Z840 65)⟩,⟨Z1060,Z2369,Z3651,Z1060⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1161 71),(R (R Z2456 u44 44) u64 64),Z3733⟩,⟨(R u65 Z428 65),(R u30 (R Z1525 u26 26) 30),Z2722,(R (R Z3942 u26 26) u90 90)⟩,⟨(R (R Z699 u74 74) u94 94),Z1867,Z3095,(R (R Z699 u74 74) u94 94)⟩,⟨(R Z911 u90 90),(R (R (R u43 Z2193 43) u44 44) u59 59),Z3458,(R Z911 u90 90)⟩⟩,⟨⟨Z157,(R u56 (R u32 Z1200 32) 56),(R u57 Z2497 57),Z3783⟩,⟨(R u43 Z503 43),(R u32 (R u30 Z1609 30) 32),Z2788,Z3982⟩,⟨(R u71 Z739 71),(R u101 Z1932 101),(R (R (R Z3207 u94 94) u122 122) u125 125),(R u71 Z739 71)⟩,⟨Z952,Z2299,Z3514,Z952⟩⟩,⟨⟨(R Z191 u67 67),(R (R Z1366 u28 28) u59 59),Z2580,Z3831⟩,⟨(R (R Z569 u28 28) u44 44),Z1751,(R u56 Z2862 56),(R (R Z4027 u26 26) u90 90)⟩,⟨Z788,(R Z2033 u39 39),Z3319,Z788⟩,⟨Z1019,Z2346,Z3604,Z1019⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1441 u90 90) u96 96),Z2645,Z3874⟩,⟨Z631,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u107 107),(R u121 Z2936 121),Z4108⟩,⟨(R Z859 u89 89),Z2135,Z3385,(R Z859 u89 89)⟩,⟨Z1076,Z2373,Z3661,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1169 71),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z444,(R u63 (R u32 Z1560 32) 63),(R u101 Z2745 101),Z3954⟩,⟨(R (R Z703 u74 74) u94 94),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z3102 u122 122),(R (R Z703 u74 74) u94 94)⟩,⟨Z921,Z2261,Z3472,Z921⟩⟩,⟨⟨Z161,Z1220,(R u121 Z2523 121),Z3791⟩,⟨Z520,Z1723,Z2799,Z3993⟩,⟨Z758,(R u101 Z1938 101),(R u63 Z3227 63),Z758⟩,⟨(R Z964 u67 67),Z2329,Z3524,(R Z964 u67 67)⟩⟩,⟨⟨Z287,Z1384,(R Z2592 u122 122),Z3840⟩,⟨Z589,Z1755,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z4032 u26 26) u90 90)⟩,⟨Z799,Z2064,Z3324,Z799⟩,⟨Z1023,Z2356,Z3616,Z1023⟩⟩,⟨⟨(R u71 Z361 71),Z1487,Z2677,Z3878⟩,⟨Z641,Z1825,(R u121 Z3027 121),Z4134⟩,⟨Z871,(R Z2142 u58 58),Z3395,Z871⟩,⟨Z1115,(R u43 Z2383 43),Z3670,Z1115⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1175 71),Z2481,Z3762⟩,⟨Z458,(R u63 Z1566 63),(R u56 Z2755 56),(R (R Z3962 u26 26) u90 90)⟩,⟨(R u7 Z713 7),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u63 (R u57 Z3116 57) 63),(R u7 Z713 7)⟩,⟨Z935,Z2265,Z3500,Z935⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R Z2537 u97 97),Z3806⟩,⟨(R (R Z541 u67 67) u107 107),Z1727,(R u63 (R u56 Z2808 56) 63),(R (R Z3999 u26 26) u90 90)⟩,⟨Z773,Z2011,(R (R u63 (R Z3234 u59 59) 63) u64 64),Z773⟩,⟨Z971,Z2335,Z3577,Z971⟩⟩,⟨⟨Z293,(R Z1389 u89 89),(R (R Z2615 u52 52) u59 59),Z3860⟩,⟨(R Z595 u74 74),(R Z1761 u97 97),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4047⟩,⟨(R u1 Z814 1),(R u57 (R u43 Z2076 43) 57),Z3333,(R u1 Z814 1)⟩,⟨Z1051,Z2362,Z3620,Z1051⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2687,Z3882⟩,⟨Z652,(R (R Z1843 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4148⟩,⟨(R Z889 u26 26),Z2148,Z3430,(R Z889 u26 26)⟩,⟨Z1125,(R u63 Z2392 63),Z3707,Z1125⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1135 7),Z2435,Z3721⟩,⟨(R u1 Z401 1),(R u32 (R u30 Z1514 30) 32),(R Z2699 u120 120),Z3939⟩,⟨Z674,Z1856,Z3084,Z4159⟩,⟨Z903,(R (R Z2169 u74 74) u122 122),Z3437,Z903⟩⟩,⟨⟨Z153,(R u56 Z1195 56),Z2488,Z3778⟩,⟨(R u43 Z497 43),(R (R Z1603 u96 96) u127 127),Z2778,Z3975⟩,⟨(R u7 Z723 7),(R u37 Z1910 37),(R (R Z3179 u58 58) u64 64),(R u7 Z723 7)⟩,⟨Z947,(R Z2270 u107 107),Z3509,Z947⟩⟩,⟨⟨Z185,(R (R Z1363 u28 28) u59 59),(R (R Z2563 u52 52) u58 58),Z3828⟩,⟨Z551,(R Z1735 u33 33),Z2845,(R (R Z4018 u26 26) u90 90)⟩,⟨(R u32 Z778 32),Z2029,(R (R (R Z3315 u96 96) u120 120) u127 127),(R u32 Z778 32)⟩,⟨(R (R Z996 u28 28) u52 52),Z2343,Z3595,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1429,Z2642,Z3866⟩,⟨(R Z621 u5 5),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u57 Z2927 57),Z4063⟩,⟨(R u65 Z843 65),(R (R Z2112 u97 97) u107 107),Z3353,(R u65 Z843 65)⟩,⟨Z1064,Z2370,Z3654,Z1064⟩⟩⟩,⟨⟨⟨Z35,(R u71 Z1163 71),(R (R Z2458 u44 44) u64 64),Z3742⟩,⟨(R u65 Z431 65),Z1553,(R u101 Z2729 101),Z3944⟩,⟨(R Z700 u74 74),Z1868,(R Z3099 u122 122),(R Z700 u74 74)⟩,⟨(R Z915 u90 90),(R (R (R u43 Z2194 43) u44 44) u59 59),Z3460,(R Z915 u90 90)⟩⟩,⟨⟨Z158,(R u56 Z1201 56),(R u57 Z2499 57),Z3784⟩,⟨(R u43 Z509 43),(R u32 (R u30 Z1620 30) 32),Z2796,Z3987⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),(R (R (R Z3209 u94 94) u122 122) u125 125),(R u71 Z742 71)⟩,⟨Z956,(R u101 Z2307 101),Z3515,Z956⟩⟩,⟨⟨Z247,Z1372,(R Z2588 u122 122),Z3832⟩,⟨(R (R Z570 u28 28) u44 44),Z1752,(R u56 Z2863 56),(R (R Z4028 u26 26) u90 90)⟩,⟨Z791,Z2055,Z3321,Z791⟩,⟨Z1020,Z2347,Z3613,Z1020⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1446 u90 90) u96 96),Z2646,Z3875⟩,⟨Z632,Z1818,(R u121 Z2937 121),Z4109⟩,⟨Z864,(R (R Z2138 u44 44) u58 58),Z3386,Z864⟩,⟨(R u30 Z1087 30),Z2374,Z3663,(R u30 Z1087 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u71 Z1171 71),Z2467,Z3759⟩,⟨Z447,(R u63 (R u32 Z1562 32) 63),(R Z2748 u125 125),Z3957⟩,⟨(R (R Z704 u74 74) u94 94),(R u101 Z1891 101),(R Z3104 u122 122),(R (R Z704 u74 74) u94 94)⟩,⟨Z922,Z2262,Z3488,Z922⟩⟩,⟨⟨(R Z162 u3 3),(R (R Z1233 u96 96) u120 120),(R u121 Z2525 121),Z3792⟩,⟨Z522,Z1724,(R Z2802 u120 120),Z3994⟩,⟨(R u32 Z764 32),(R u101 Z1939 101),(R u63 Z3231 63),(R u32 Z764 32)⟩,⟨(R Z966 u67 67),Z2330,Z3559,(R Z966 u67 67)⟩⟩,⟨⟨Z290,Z1386,(R Z2593 u122 122),Z3854⟩,⟨Z591,Z1756,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4038⟩,⟨Z802,(R u57 (R u43 Z2067 43) 57),Z3325,Z802⟩,⟨(R Z1044 u5 5),Z2358,Z3617,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1494 u89 89) u94 94),Z2681,Z3879⟩,⟨Z644,Z1831,(R u121 Z3029 121),Z4135⟩,⟨Z877,(R (R Z2143 u44 44) u58 58),Z3397,Z877⟩,⟨Z1121,(R u63 Z2385 63),Z3689,Z1121⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1182,Z2482,Z3763⟩,⟨(R Z465 u26 26),(R u63 Z1568 63),(R u56 Z2764 56),Z3963⟩,⟨(R u7 Z714 7),Z1905,(R u63 (R u57 Z3117 57) 63),(R u7 Z714 7)⟩,⟨(R Z940 u3 3),Z2266,Z3501,(R Z940 u3 3)⟩⟩,⟨⟨Z181,(R u57 Z1253 57),Z2541,Z3811⟩,⟨(R (R Z545 u67 67) u107 107),Z1728,(R u63 (R u56 Z2811 56) 63),Z4001⟩,⟨(R u32 Z774 32),Z2022,(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u32 Z774 32)⟩,⟨Z973,Z2336,Z3578,Z973⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R Z1390 u89 89),(R (R Z2616 u52 52) u59 59),Z3861⟩,⟨(R Z596 u74 74),(R Z1762 u97 97),(R u57 Z2923 57),Z4048⟩,⟨(R u1 Z817 1),(R u57 (R u43 Z2080 43) 57),Z3335,(R u1 Z817 1)⟩,⟨Z1054,Z2365,Z3635,Z1054⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1499 u89 89) u125 125),Z2688,Z3883⟩,⟨(R u30 Z662 30),(R (R Z1844 u44 44) u52 52),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4151⟩,⟨Z891,(R Z2164 u122 122),Z3432,Z891⟩,⟨(R Z1126 u94 94),(R u63 (R u43 Z2394 43) 63),Z3708,(R Z1126 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u7 Z1139 7),Z2437,Z3722⟩,⟨(R u1 Z405 1),(R u32 (R u30 Z1515 30) 32),(R u37 Z2703 37),Z3940⟩,⟨Z682,Z1865,Z3086,Z4160⟩,⟨Z906,(R u43 Z2188 43),Z3439,Z906⟩⟩,⟨⟨Z155,(R u56 (R u32 Z1197 32) 56),(R u57 Z2490 57),Z3780⟩,⟨Z499,(R (R Z1604 u96 96) u127 127),Z2784,Z3977⟩,⟨Z728,(R u37 Z1912 37),Z3198,Z728⟩,⟨Z948,Z2276,Z3510,Z948⟩⟩,⟨⟨Z187,(R (R Z1364 u28 28) u59 59),(R (R Z2565 u52 52) u58 58),Z3829⟩,⟨Z557,Z1749,(R (R (R Z2856 u103 103) u120 120) u127 127),(R (R Z4022 u26 26) u90 90)⟩,⟨Z780,(R u56 Z2030 56),Z3317,Z780⟩,⟨Z1001,Z2344,Z3599,Z1001⟩⟩,⟨⟨Z334,Z1430,Z2643,Z3868⟩,⟨Z626,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),(R u57 Z2928 57),Z4105⟩,⟨(R u65 Z847 65),Z2117,Z3382,(R u65 Z847 65)⟩,⟨Z1067,Z2371,Z3656,Z1067⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1165 71),(R Z2459 u64 64),Z3746⟩,⟨(R (R Z436 u74 74) u89 89),(R u63 (R u32 Z1557 32) 63),(R u101 Z2736 101),Z3948⟩,⟨(R (R Z701 u74 74) u94 94),Z1869,(R Z3100 u122 122),(R (R Z701 u74 74) u94 94)⟩,⟨Z917,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3465,Z917⟩⟩,⟨⟨Z159,(R u56 (R u32 Z1202 32) 56),(R u121 Z2516 121),Z3787⟩,⟨(R u43 Z512 43),(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2797,Z3990⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),(R (R Z3210 u94 94) u122 122),(R u71 Z745 71)⟩,⟨Z958,(R u101 Z2311 101),Z3519,Z958⟩⟩,⟨⟨Z258,Z1373,(R Z2589 u122 122),Z3833⟩,⟨(R (R Z571 u28 28) u44 44),Z1753,(R u56 Z2869 56),(R (R Z4029 u26 26) u90 90)⟩,⟨Z795,(R (R Z2058 u103 103) u120 120),Z3322,Z795⟩,⟨Z1021,Z2351,Z3614,Z1021⟩⟩,⟨⟨(R u7 Z343 7),Z1447,Z2675,Z3876⟩,⟨Z635,Z1819,(R u121 Z2942 121),Z4111⟩,⟨Z865,(R (R Z2140 u44 44) u58 58),Z3388,Z865⟩,⟨Z1109,Z2375,Z3665,Z1109⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u71 Z1172 71),Z2473,Z3760⟩,⟨Z453,(R u63 (R u32 Z1563 32) 63),Z2753,Z3960⟩,⟨Z705,(R u101 Z1892 101),(R u63 (R u57 Z3106 57) 63),Z705⟩,⟨Z924,Z2263,Z3489,Z924⟩⟩,⟨⟨(R Z163 u3 3),(R u57 Z1248 57),(R u121 Z2529 121),Z3801⟩,⟨Z525,Z1725,Z2806,Z3996⟩,⟨(R u32 Z768 32),(R u101 Z1940 101),(R (R u63 (R Z3232 u59 59) 63) u64 64),(R u32 Z768 32)⟩,⟨(R Z969 u67 67),Z2332,Z3572,(R Z969 u67 67)⟩⟩,⟨⟨Z291,Z1387,Z2594,Z3858⟩,⟨(R Z593 u74 74),Z1758,(R (R u56 Z2883 56) u64 64),Z4043⟩,⟨(R Z809 u96 96),(R u57 Z2070 57),Z3327,(R Z809 u96 96)⟩,⟨(R Z1046 u5 5),Z2359,Z3618,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2682,Z3880⟩,⟨(R Z647 u69 69),(R (R Z1839 u44 44) u52 52),(R u121 Z3040 121),Z4137⟩,⟨Z880,Z2144,Z3415,Z880⟩,⟨(R Z1123 u94 94),(R u63 (R u43 Z2388 43) 63),Z3690,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u32 Z1187 32),Z2483,Z3764⟩,⟨Z493,(R u63 Z1569 63),(R u56 Z2765 56),Z3964⟩,⟨(R u7 Z716 7),(R u37 Z1906 37),(R u63 (R u57 Z3118 57) 63),(R u7 Z716 7)⟩,⟨(R Z943 u3 3),Z2267,Z3505,(R Z943 u3 3)⟩⟩,⟨⟨Z182,(R u57 Z1254 57),Z2548,Z3823⟩,⟨Z546,Z1729,(R u63 (R u56 Z2815 56) 63),Z4008⟩,⟨(R u32 Z775 32),(R u56 Z2023 56),Z3302,(R u32 Z775 32)⟩,⟨(R Z991 u28 28),Z2340,Z3579,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),(R Z1391 u89 89),(R (R Z2618 u52 52) u59 59),Z3862⟩,⟨Z597,(R Z1763 u97 97),(R u57 Z2924 57),Z4053⟩,⟨(R u1 Z823 1),(R u121 Z2096 121),Z3337,(R u1 Z823 1)⟩,⟨Z1056,Z2367,Z3644,Z1056⟩⟩,⟨⟨(R u71 Z370 71),(R u32 (R u30 Z1502 30) 32),Z2689,Z3884⟩,⟨(R u30 Z664 30),Z1845,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4153⟩,⟨Z894,(R (R Z2166 u74 74) u122 122),Z3433,Z894⟩,⟨(R Z1127 u94 94),(R u63 Z2398 63),Z3710,(R Z1127 u94 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478241 ok2478241)
