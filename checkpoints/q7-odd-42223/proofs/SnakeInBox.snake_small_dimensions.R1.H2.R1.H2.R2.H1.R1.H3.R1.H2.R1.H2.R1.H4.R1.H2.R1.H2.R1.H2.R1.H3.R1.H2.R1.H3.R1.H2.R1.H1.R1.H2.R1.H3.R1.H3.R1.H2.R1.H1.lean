import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (lf 11476983971) (lf 4362584096) (lf 1876069)) (node (node (lf 1433745) (lf 12080873524) (lf 1433745) (lf 1433745)) (lf 128104447402149) (lf 7315529805) (lf 9224444023324234498218)) (node (node (lf 7822122132367603810436) (lf 13087752250) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 106114751733905) (lf 9003002018649834406036) (lf 1859763)) (node (lf 981886983952621714) (lf 101716973658265) (lf 123709890977949) (lf 17249067233))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 15369609413) (lf 9003074083391570215076)) (node (node (lf 14026940553) (lf 102265856147496) (lf 14026940553) (lf 14026940553)) (lf 129205167038635) (lf 647239) (lf 13503516619794991923246)) (node (node (lf 100615985504407) (lf 126456722931776) (lf 100615985504407) (lf 100615985504407)) (lf 12550840499) (lf 8191327264458147414166) (lf 7986667575)) (node (lf 10805829787) (lf 12953493677) (lf 69825364451415) (lf 3211529))) (node (node (node (lf 1630343) (lf 1409159) (lf 1630343) (lf 1630343)) (lf 30239321546787) (lf 15637995717) (lf 9076870068535266394310)) (node (node (lf 10403111059) (lf 1409103) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 1712273) (lf 17248919785)) (node (node (lf 396330512580509704) (lf 15302516836) (lf 396330512580509704) (lf 396330512580509704)) (lf 12416622741) (lf 123709622509781) (lf 8255135803)) (node (lf 53328528744465) (lf 69823350956087) (lf 9371950412022486253726) (lf 3277079))) (node (node (node (lf 112709673787525) (lf 11543969816) (lf 112709673787525) (lf 112709673787525)) (lf 127005875364007) (lf 745551) (lf 15638257833)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 51132995624981) (lf 811059)) (node (node (lf 7969822186296669536392) (lf 139653010145376) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 135802505322663) (lf 14832853203) (lf 572024230805094494)) (node (lf 123705863905425) (lf 140200686117047) (lf 9445746397716005126304) (lf 3309867)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (lf 29139809902627) (lf 17248559281) (lf 59930430971941)) (node (node (lf 927837191354318982) (lf 1597596) (lf 927837191354318982) (lf 927837191354318982)) (lf 101716705222821) (lf 14027432133) (lf 1639370194860933196)) (node (node (lf 47830433718291) (lf 117660227125306) (lf 47830433718291) (lf 47830433718291)) (lf 7084346957107568115856) (lf 1761367) (lf 16443547829)) (node (lf 14832378013) (lf 1531963) (lf 123709890863261) (lf 141304291655872))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (lf 125905692598437) (lf 15369543813) (lf 57731273252903)) (node (node (lf 7674638256168252833928) (lf 13892911144) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053937981860438178) (lf 1695943) (lf 17114718439)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 12282388643) (lf 9076798001593970114710) (lf 16577781975)) (node (lf 10671579287) (lf 864793395117523100) (lf 105785658223678075989245982) (lf 3211535))) (node (node (node (lf 1188963496839159812) (lf 12886007872) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 56628540137507) (lf 14564335813) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 15033794656) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 6107603027) (lf 1071986469257216176)) (node (node (lf 101715094462613) (lf 17047347326) (lf 101715094462613) (lf 101715094462613)) (lf 34638307680295) (lf 123709622509721) (lf 16846250171)) (node (lf 10625756950164884619280) (lf 34638576148511) (lf 436900847076180048) (lf 3277083))) (node (node (node (lf 112711552835717) (lf 105563317338136) (lf 112711552835717) (lf 112711552835717)) (lf 1384489) (lf 1695949) (lf 1908905)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 97318524526761) (lf 414379549934633028) (lf 2056437)) (node (lf 1270064574955216914) (lf 9076653869361651925142) (lf 14967070875) (lf 572022031244836926)) (node (lf 8265006124671624773776) (lf 105015911309471) (lf 6913040483) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 1728707) (lf 468429893160960036)) (node (node (lf 5435957257) (lf 14362574934) (lf 5435957257) (lf 5435957257)) (lf 8560118005452542083208) (lf 15906480325) (lf 15906676941)) (node (node (lf 30238650327059) (lf 139650460008506) (lf 30238650327059) (lf 30238650327059)) (lf 3557187619) (lf 52232641372183) (lf 974951)) (node (lf 2214846487) (lf 549471593488007194) (lf 995415378645057692) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3309935) (lf 13221601413) (lf 13221601413)) (lf 99517413499013) (lf 8412670172895966150788) (lf 4353927054535982596134)) (node (node (lf 3422724115) (lf 125355600674856) (lf 3422724115) (lf 3422724115)) (lf 11611234445) (lf 1513254010252525584) (lf 140203773452463)) (node (node (lf 7895918115861830975622) (lf 17047249022) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 6863008549520194945170) (lf 48934106603545) (lf 1040507)) (node (lf 14966579351) (lf 105565197271196) (lf 140202833862871) (lf 3326223))) (node (node (node (lf 92919001325701) (lf 14228185172) (lf 92919001325701) (lf 92919001325701)) (lf 96218610196643) (lf 15638143113) (lf 57731273498665)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 12819243183) (lf 12470404365078758055954) (lf 1007735)) (node (node (lf 119307817394327) (lf 126458065109076) (lf 119307817394327) (lf 119307817394327)) (lf 531458844581576742) (lf 14564368537) (lf 999532)) (node (lf 123705863954585) (lf 69823216672815) (lf 123710025212113) (lf 3178789))) (node (node (node (lf 253969) (lf 116558433779736) (lf 253969) (lf 253969)) (lf 57727649128485) (lf 1925327) (lf 7315742763)) (node (node (lf 99516071190661) (lf 13893025846) (lf 99516071190661) (lf 99516071190661)) (lf 11879702697) (lf 119311307530437) (lf 2056439)) (node (lf 102814874558611) (lf 106115288719541) (lf 6510321755) (lf 140204578693311)) (node (lf 2885984291) (lf 140200551833775) (lf 6913024035) (lf 3277119)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 55531042021381) (lf 9003074085041039229124)) (node (node (lf 10805715085) (lf 17046929534) (lf 10805715085) (lf 10805715085)) (lf 1342130966160039970) (lf 15906480269) (lf 1067481769849749676)) (node (node (lf 10256777044239291965458) (lf 116561118134336) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3691405331) (lf 4353854988144777674774) (lf 8523800663)) (node (lf 4228112411) (lf 12953542813) (lf 69825498701915) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6641602578041397330052) (lf 15503909063) (lf 131407277777063)) (node (node (lf 5570224147) (lf 12215222326) (lf 5570224147) (lf 5570224147)) (lf 3288719403) (lf 15101206733) (lf 17248936169)) (node (node (lf 18143619768329) (lf 14362992726) (lf 18143619768329) (lf 18143619768329)) (lf 3557179412) (lf 6510288981) (lf 8523833451)) (node (lf 35736342749209) (lf 35738356244511) (lf 140202699612319) (lf 3326229))) (node (node (node (lf 10268844169) (lf 15436144742) (lf 10268844169) (lf 10268844169)) (lf 127005338443943) (lf 1044953874094915720) (lf 15638257893)) (node (node (lf 10182836929063844724740) (lf 12080242740) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 12819226791) (lf 14698602707) (lf 1007715)) (node (node (lf 119309428072601) (lf 126458199326806) (lf 119309428072601) (lf 119309428072601)) (lf 105015642841255) (lf 6376104027) (lf 2089087)) (node (lf 123705863938201) (lf 106115691405495) (lf 141302345375905) (lf 3326247))) (node (node (node (lf 647215) (lf 126454038577176) (lf 647215) (lf 647215)) (lf 468400752277356552) (lf 1053962173398220994) (lf 7181459499)) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (lf 11879686313) (lf 134704738771093) (lf 2056419)) (node (lf 120407194820755) (lf 106115288719513) (lf 6510321741) (lf 9445881521099733975230)) (node (lf 3615787041520735256611) (lf 9371810785588483047582) (lf 15772475619) (lf 3342661))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (lf 15235113123) (lf 35738289045536) (lf 59930162520133)) (node (node (lf 1302663) (lf 12215091254) (lf 1302663) (lf 1302663)) (lf 97318121824393) (lf 6241755205) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 12482895930) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953460905) (lf 9002984002601856041108) (lf 1728691)) (node (lf 10805813403) (lf 106115288604825) (lf 121510733455517) (lf 17249067201))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (lf 125906229436579) (lf 13758931077) (lf 9003074085041038983332)) (node (node (lf 11879587985) (lf 105564391079976) (lf 11879587985) (lf 11879587985)) (lf 102816082649251) (lf 778319) (lf 13503584176538449985582)) (node (node (lf 118208171548823) (lf 139650862661696) (lf 118208171548823) (lf 118208171548823)) (lf 12148170915) (lf 9076798002144061571222) (lf 17114783975)) (node (lf 10805829783) (lf 12953493661) (lf 69825364418591) (lf 3227913))) (node (node (node (lf 1122313) (lf 12080701492) (lf 1122313) (lf 1122313)) (lf 30239724216359) (lf 13356277897) (lf 9076870068535266394278)) (node (node (lf 12013723795) (lf 1695916) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 15101206673) (lf 17248886961)) (node (node (lf 396334361072549896) (lf 15435874383) (lf 396334361072549896) (lf 396334361072549896)) (lf 12148056213) (lf 14564384981) (lf 17114816747)) (node (lf 53330676293657) (lf 69823350956079) (lf 1843297) (lf 3326231))) (node (node (node (lf 95118293082253) (lf 98966247473176) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 876623) (lf 1908965)) (node (node (lf 117108257235091) (lf 125356405981236) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 51133264076821) (lf 679987)) (node (node (lf 7969822190145161576584) (lf 126459138850916) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 135801968320663) (lf 16846135515) (lf 572024230805094462)) (node (lf 123708011454617) (lf 140200686117039) (lf 9445746397715736690848) (lf 3178801)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (lf 55528088969251) (lf 9445602264933327044768) (lf 59930162274341)) (node (node (lf 1187857) (lf 1278031) (lf 1187857) (lf 1187857)) (lf 6789194545579406164104) (lf 14832771277) (lf 15906726117)) (node (node (lf 30238650343447) (lf 123157785346106) (lf 30238650343447) (lf 30238650343447)) (lf 1466419) (lf 52232641470535) (lf 16443416757)) (node (lf 10537312397) (lf 549473243359494186) (lf 121510330736797) (lf 3162371))) (node (node (node (lf 11074084997) (lf 3211631) (lf 11074084997) (lf 11074084997)) (lf 99517145063557) (lf 125908377247941) (lf 61029808365639)) (node (node (lf 1204243) (lf 116559507521576) (lf 1204243) (lf 1204243)) (lf 1053944579064430763) (lf 1827023) (lf 16040911023)) (node (node (lf 118209782145171) (lf 15033983072) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 1777753) (lf 16577781943)) (node (lf 12819095707) (lf 105565599989932) (lf 123710025195735) (lf 3244303))) (node (node (node (lf 1188972292932182020) (lf 1597575) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 56628540203047) (lf 14027366537) (lf 9076870067985174806694)) (node (node (lf 29138736029715) (lf 15302230116) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 5704933395) (lf 1153052362329948336)) (node (node (lf 119307280507029) (lf 117661971955796) (lf 119307280507029) (lf 119307280507029)) (lf 34638307680279) (lf 14564384921) (lf 16846119099)) (node (lf 88521357631641) (lf 69823216705591) (lf 436900847076180000) (lf 3326235))) (node (node (node (lf 112711552966797) (lf 13087473688) (lf 112711552966797) (lf 112711552966797)) (lf 26940786663461) (lf 1679555) (lf 1925227)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 106114751783085) (lf 414379549934632980) (lf 2007267)) (node (lf 1270064576834289691) (lf 9076626847213796245654) (lf 9224371956933029675162) (lf 141304358887615)) (node (lf 8265006124671624741008) (lf 140200551866551) (lf 7181475939) (lf 3326257)))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 1859779) (lf 486445941139210276)) (node (node (lf 3288604689) (lf 15033663584) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123400) (lf 13758931085) (lf 15906676909)) (node (node (lf 47832447049751) (lf 13087801408) (lf 47832447049751) (lf 47832447049751)) (lf 3557187603) (lf 4353854988144777773126) (lf 974935)) (node (lf 4228128799) (lf 9224227823600260169882) (lf 1008927826794610844) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3342703) (lf 11074183301) (lf 11074183301)) (lf 125906229502117) (lf 1630279) (lf 4353900032388126785574)) (node (node (lf 5570207763) (lf 126455112319016) (lf 5570207763) (lf 5570207763)) (lf 11611185293) (lf 15101206733) (lf 9372022478413690945710)) (node (node (lf 1253401) (lf 14227767375) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 6510288983) (lf 1007723)) (node (lf 14966841503) (lf 1564735) (lf 123710025162911) (lf 3178773))) (node (node (node (lf 10268778629) (lf 14362402902) (lf 10268778629) (lf 10268778629)) (lf 100616656707747) (lf 1044953874766020804) (lf 7047274537)) (node (node (lf 46730922074117) (lf 102266661453876) (lf 46730922074117) (lf 46730922074117)) (lf 16040468655) (lf 14430150867) (lf 974947)) (node (node (lf 101715094462601) (lf 139652204838996) (lf 101715094462601) (lf 101715094462601)) (lf 531458844581576726) (lf 15101272217) (lf 999516)) (node (lf 123708011454623) (lf 69823216672799) (lf 123710025212065) (lf 3227941))) (node (node (node (lf 647185) (lf 117657945423896) (lf 647185) (lf 647185)) (lf 468400752277372964) (lf 1794243) (lf 7449960547)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (lf 12953460911) (lf 119311307530389) (lf 2023651)) (node (lf 120407060603027) (lf 101717107974313) (lf 6241869909) (lf 140203773386943)) (node (lf 6644080675) (lf 140200551833759) (lf 15504023779) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063587) (lf 1459212463857246212) (lf 9003074085041039229092)) (node (node (lf 11879456909) (lf 11544100904) (lf 11879456909) (lf 11879456909)) (lf 1342130966965370923) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 87421443301523) (lf 117660629778496) (lf 87421443301523) (lf 87421443301523)) (lf 3959840803) (lf 122610110881991) (lf 8523800631)) (node (lf 4228112407) (lf 12550840493) (lf 69825498701911) (lf 3326211))) (node (node (node (lf 1122439) (lf 10201653272) (lf 1122439) (lf 1122439)) (lf 8412490009117514285188) (lf 8486466157489704943750) (lf 131407143526599)) (node (node (lf 3025491222364862709779) (lf 12483657786) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3288719399) (lf 123709085556881) (lf 16040927409)) (node (node (lf 48930482233367) (lf 15033172047) (lf 48930482233367) (lf 48930482233367)) (lf 29140413874196) (lf 53332287332377) (lf 8523833435)) (node (lf 53328528793625) (lf 69823350956091) (lf 140202699579551) (lf 3162391))) (node (node (node (lf 11342585993) (lf 17046757502) (lf 11342585993) (lf 11342585993)) (lf 127005875314855) (lf 1044953874766020744) (lf 128108608659625)) (node (node (lf 10182981044251920580612) (lf 13893009460) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 16040452263) (lf 14430134419) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 139652339056726) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015642841239) (lf 6241869907) (lf 69827243663423)) (node (lf 123705863938193) (lf 140200686117051) (lf 9445746397716005191888) (lf 3162411))) (node (node (node (lf 1216014783430770704) (lf 139648178307096) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 97318121824421) (lf 1679437) (lf 16040960235)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 106114751766673) (lf 121510330671253) (lf 2056403)) (node (lf 120409073868947) (lf 101717107875993) (lf 6241820749) (lf 9445881521099197104318)) (node (lf 11208532131) (lf 1581121) (lf 15504007331) (lf 3211591))))) (node (node (node (node (node (lf 286739) (lf 3244363) (lf 286739) (lf 286739)) (lf 8338730055520019054755) (lf 4362469408) (lf 59930162520101)) (node (node (lf 1433735) (lf 12483526714) (lf 1433735) (lf 1433735)) (lf 101716168335497) (lf 7315497029) (lf 7315742821)) (node (node (lf 1237015) (lf 13893058618) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 9003002017000365523092) (lf 9224480056518695862450)) (node (lf 10537361549) (lf 864792845495992488) (lf 123709890928845) (lf 141304358772929))) (node (node (node (lf 4630683653) (lf 3342687) (lf 4630683653) (lf 4630683653)) (lf 99517413531813) (lf 15369674949) (lf 1892455)) (node (node (lf 14027071633) (lf 13087604776) (lf 14027071633) (lf 14027071633)) (lf 129205167022243) (lf 909391) (lf 16040943847)) (node (node (lf 118209782161559) (lf 1597519) (lf 118209782161559) (lf 118209782161559)) (lf 12148170899) (lf 9076770979996205891734) (lf 17114783959)) (node (lf 12819112095) (lf 12953428125) (lf 105784551419033653416149022) (lf 3326217))) (node (node (node (lf 22541666164741) (lf 12214919222) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 15638143175) (lf 8781695141208057757862)) (node (node (lf 14161207443) (lf 14228488276) (lf 14161207443) (lf 14161207443)) (lf 7449468971) (lf 1728595) (lf 1153052362330144976)) (node (node (lf 396334361072533512) (lf 15436734566) (lf 396334361072533512) (lf 396334361072533512)) (lf 9002839869819446395028) (lf 119311441764505) (lf 17114816731)) (node (lf 53330676293649) (lf 69823350956063) (lf 53332690051153) (lf 3195163))) (node (node (node (lf 112710479126669) (lf 100065759117336) (lf 112710479126669) (lf 112710479126669)) (lf 8486285992611741450374) (lf 876635) (lf 15638241449)) (node (node (lf 99516339626131) (lf 126455917625396) (lf 99516339626131) (lf 99516339626131)) (lf 1369121227842846736) (lf 48933972254741) (lf 549504032302579762)) (node (node (lf 7969822190145161560200) (lf 139653278580836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7010591510958326464662) (lf 14967070931) (lf 572024230804963390)) (node (lf 123708011454609) (lf 140200686117023) (lf 9445746396616225063072) (lf 3244337)))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 1335429) (lf 1335429)) (lf 55528894275619) (lf 1614019) (lf 486445941139456068)) (node (node (lf 2214731785) (lf 1695900) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123428) (lf 15906513101) (lf 15906726061)) (node (node (lf 47830836387863) (lf 125356808634426) (lf 47830836387863) (lf 47830836387863)) (lf 3691421747) (lf 52232641470487) (lf 2023543)) (node (lf 8117288054694580748428) (lf 549473243359494170) (lf 1008927827197329564) (lf 3187075))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (lf 125906229469349) (lf 117111747289221) (lf 61029808136231)) (node (node (lf 1543675923) (lf 117659019165736) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 1958095) (lf 17114718383)) (node (node (lf 118209782210711) (lf 15302418532) (lf 118209782210711) (lf 118209782210711)) (lf 12550824099) (lf 53332287348821) (lf 16577650871)) (node (lf 14966579355) (lf 105565599924380) (lf 140202833862875) (lf 3260687))) (node (node (node (lf 92918464454789) (lf 1105999) (lf 92918464454789) (lf 92918464454789)) (lf 10846928735012546469922) (lf 15638143173) (lf 1908841)) (node (node (lf 46730922074131) (lf 15436447846) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 6107619411) (lf 1153052362061512880)) (node (node (lf 88520954929289) (lf 123159530176596) (lf 88520954929289) (lf 88520954929289)) (lf 34638307581975) (lf 15101272277) (lf 8255283293)) (node (lf 123705863954589) (lf 69823216705583) (lf 436900846807679008) (lf 3178785))) (node (node (node (lf 918828891648401540) (lf 10201194520) (lf 918828891648401540) (lf 918828891648401540)) (lf 26940786663433) (lf 1794253) (lf 7449976939)) (node (node (lf 99516339658901) (lf 13087719478) (lf 99516339658901) (lf 99516339658901)) (lf 11879702701) (lf 396363501956268052) (lf 2007251)) (node (lf 87421711769747) (lf 9076653869361651826838) (lf 1810525) (lf 140204578824415)) (node (lf 1335331) (lf 140200551866543) (lf 6778806307) (lf 3211583)))) (node (node (node (node (lf 1335443) (lf 3342675) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 1613893) (lf 125909316706469)) (node (node (lf 5436088337) (lf 15302099044) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034107016) (lf 15906611405) (lf 15906480301)) (node (node (lf 10256632915856673923090) (lf 12885549120) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3959873587) (lf 4353854988144777773078) (lf 974903)) (node (lf 6375612447) (lf 12953542837) (lf 1826911) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 125905692565637) (lf 179226167328839) (lf 4353927054535982366758)) (node (node (lf 1812127763) (lf 139649252048936) (lf 1812127763) (lf 1812127763)) (lf 8707655931444491223180) (lf 1712333) (lf 17248936173)) (node (node (lf 18143619768341) (lf 14228774996) (lf 18143619768341) (lf 18143619768341)) (lf 29140480991253) (lf 53332287348761) (lf 1007707)) (node (lf 8191210140627843104918) (lf 35738356244535) (lf 140202833862815) (lf 3227925))) (node (node (node (lf 11342520453) (lf 15033491552) (lf 11342520453) (lf 11342520453)) (lf 127004935774371) (lf 972891882010476680) (lf 7047258153)) (node (node (lf 46732801155093) (lf 105565196386356) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 14698586323) (lf 974931)) (node (node (lf 119307280507017) (lf 123159664394326) (lf 119307280507017) (lf 119307280507017)) (lf 531454995955236886) (lf 1008925627905638552) (lf 8188166236)) (node (lf 88521223381137) (lf 96114251527134608856825886) (lf 123710025179297) (lf 3211559))) (node (node (node (lf 385055) (lf 123155503644696) (lf 385055) (lf 385055)) (lf 468396903785332744) (lf 1925315) (lf 8255299691)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 106114751766697) (lf 121510330785941) (lf 2023635)) (node (lf 120409073885339) (lf 101717107974297) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 2886000675) (lf 7084410014100092207262) (lf 15772459235) (lf 3178821)))) (node (node (node (node (lf 1089541) (lf 3211615) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 1459221259950268420) (lf 8707908163813707907236)) (node (node (lf 10805715081) (lf 98967321215016) (lf 10805715081) (lf 10805715081)) (lf 96218878664867) (lf 1695823) (lf 69826438324327)) (node (node (lf 100615582834835) (lf 123158187999296) (lf 100615582834835) (lf 100615582834835)) (lf 3959840787) (lf 122609976533143) (lf 7986798679)) (node (lf 6375596055) (lf 12550840477) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 1237127) (lf 1278087) (lf 1237127) (lf 1237127)) (lf 8412526040113556504708) (lf 14027382981) (lf 135805726941383)) (node (node (lf 10134659219) (lf 12886310976) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 1843409) (lf 17248936145)) (node (node (lf 48930482233365) (lf 15034081376) (lf 48930482233365) (lf 48930482233365)) (lf 3557064724) (lf 5973385241) (lf 8523833403)) (node (lf 53330676293663) (lf 35738356211759) (lf 8265145767599913156766) (lf 3211543))) (node (node (node (lf 11342651529) (lf 10470227992) (lf 11342651529) (lf 11342651529)) (lf 100617059360931) (lf 1044953874766004360) (lf 1908967)) (node (node (lf 10182981059645083369476) (lf 116560312827956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 16040583343) (lf 14698569875) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 125359358771296) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 100617327796375) (lf 6241869851) (lf 69827243532351)) (node (lf 123708011454621) (lf 106115691372719) (lf 8302034753247350751392) (lf 3195179))) (node (node (node (lf 1187975) (lf 11275567144) (lf 1187975) (lf 1187975)) (lf 101716168335525) (lf 5436448837) (lf 16846282987)) (node (node (lf 117110136283269) (lf 139650191573046) (lf 117110136283269) (lf 117110136283269)) (lf 12953460909) (lf 9003002018649834406084) (lf 2056371)) (node (lf 981871590655615122) (lf 106115288703145) (lf 12839366271999406669900) (lf 9445881518900173848766)) (node (lf 12013838499) (lf 35738356162593) (lf 15772442787) (lf 3227975))))) (node (node (node (node (node (lf 141839281831940) (lf 3260747) (lf 141839281831940) (lf 141839281831940)) (lf 1351717) (lf 12953575601) (lf 59930430971973)) (node (node (lf 1433759) (lf 12886179904) (lf 1433759) (lf 1433759)) (lf 128105521160359) (lf 7315628109) (lf 7315693645)) (node (node (lf 30238247673875) (lf 116560715481146) (lf 30238247673875) (lf 30238247673875)) (lf 12953460881) (lf 9003002018649834291348) (lf 16443547861)) (node (lf 10805813397) (lf 864792845361676440) (lf 123709890928797) (lf 17248821441))) (node (node (node (lf 4630814725) (lf 3178861) (lf 4630814725) (lf 4630814725)) (lf 95119098552453) (lf 14295801989) (lf 61029942616135)) (node (node (lf 14027202705) (lf 11274936360) (lf 14027202705) (lf 14027202705)) (lf 837765199746654370) (lf 1712335) (lf 17114718443)) (node (node (lf 100615985488019) (lf 14228676692) (lf 100615985488019) (lf 100615985488019)) (lf 12550856883) (lf 9076798002144061472918) (lf 17114783927)) (node (lf 14966595743) (lf 12148121757) (lf 105785658228184424664121374) (lf 3162383))) (node (node (node (lf 22541666230281) (lf 12483354682) (lf 22541666230281) (lf 22541666230281)) (lf 56628540153895) (lf 14564253833) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 14362706006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 5839167571) (lf 1153052362330144944)) (node (node (lf 88520954929301) (lf 17046683727) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 15101272279) (lf 17114816699)) (node (lf 10625612834976808763408) (lf 34638576148527) (lf 53332690051105) (lf 3244315))) (node (node (node (lf 95118293049477) (lf 102264782405656) (lf 95118293049477) (lf 95118293049477)) (lf 8486322024707295297670) (lf 1486246157188972620) (lf 15638241449)) (node (node (lf 117108525670547) (lf 139650057355316) (lf 117108525670547) (lf 117108525670547)) (lf 1369129474381430800) (lf 51132995510293) (lf 2023669)) (node (node (lf 1269787) (lf 139653412798566) (lf 1269787) (lf 1269787)) (lf 9076653869361651925158) (lf 16846151899) (lf 572024230268092478)) (node (lf 7084274890716363292816) (lf 105015911309487) (lf 1859683) (lf 3260721)))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 1630403) (lf 486445941139456036)) (node (node (lf 3288473609) (lf 14228357204) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 14832738501) (lf 130307900350637)) (node (node (lf 47832447000599) (lf 126456320278586) (lf 47832447000599) (lf 47832447000599)) (lf 3959857203) (lf 47834326425623) (lf 1040503)) (node (lf 2214846491) (lf 549473243359428634) (lf 1008927827197264028) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (lf 125905424130181) (lf 125908377182341) (lf 4353927054535982596166)) (node (node (lf 1812111379) (lf 123156577386536) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 1712209) (lf 140203773485287)) (node (node (lf 6715326495144419672198) (lf 15436636262) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550824083) (lf 5973401685) (lf 2056315)) (node (lf 12819095703) (lf 102266662387868) (lf 123710025195679) (lf 3293455))) (node (node (node (lf 9731907717) (lf 1695879) (lf 9731907717) (lf 9731907717)) (lf 10847144907794660253730) (lf 14564237449) (lf 7047274597)) (node (node (lf 46732801122323) (lf 17047060606) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 5839151123) (lf 1153051262549885104)) (node (node (lf 101715631349911) (lf 125358553464916) (lf 101715631349911) (lf 101715631349911)) (lf 279253416822489110) (lf 123709622493337) (lf 8188166236)) (node (lf 106113677910169) (lf 69823216705567) (lf 436899747296051232) (lf 3277089))) (node (node (node (lf 918828892453707908) (lf 13892780056) (lf 918828892453707908) (lf 918828892453707908)) (lf 26940786647049) (lf 1794255) (lf 7315742819)) (node (node (lf 117108525703317) (lf 12214460470) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 414379549934518292) (lf 2007219)) (node (lf 102815008792731) (lf 9076653868811560468630) (lf 53332555817045) (lf 140204578824383)) (node (lf 2617548835) (lf 140200551866527) (lf 7181492323) (lf 3244351)))) (node (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (lf 10773348921001831055364) (lf 55531042086981) (lf 130307497435301)) (node (node (lf 5436219409) (lf 15436316774) (lf 5436219409) (lf 5436219409)) (lf 1400875) (lf 14832738445) (lf 130307497500845)) (node (node (lf 10256777031044749778962) (lf 13893107776) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3691405347) (lf 4353827965996922093590) (lf 8523800679)) (node (lf 2080595991) (lf 12953542829) (lf 53332690034775) (lf 3285391))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (lf 125906229436549) (lf 179227241070663) (lf 4353927053985891008550)) (node (node (lf 3422740499) (lf 12081004596) (lf 3422740499) (lf 3422740499)) (lf 1433647) (lf 14027432081) (lf 16040960177)) (node (node (lf 48929945346069) (lf 14362001487) (lf 48929945346069) (lf 48929945346069)) (lf 3557179428) (lf 5973401625) (lf 1007675)) (node (lf 1318945) (lf 35738356244527) (lf 140202699612375) (lf 3277077))) (node (node (node (lf 92919001391241) (lf 15301927012) (lf 92919001391241) (lf 92919001391241)) (lf 100617059377319) (lf 1044949476048404616) (lf 15638257893)) (node (node (lf 46732801122309) (lf 13087703092) (lf 46732801122309) (lf 46732801122309)) (lf 16040452267) (lf 14295916691) (lf 974899)) (node (node (lf 101715094446217) (lf 125358687682646) (lf 101715094446217) (lf 101715094446217)) (lf 531458844581478422) (lf 1794139) (lf 884828)) (node (lf 106113677893785) (lf 96114251522628260181950494) (lf 123709622460577) (lf 3227943))) (node (node (node (lf 647199) (lf 125354526933016) (lf 647199) (lf 647199)) (lf 468400752277372936) (lf 1925339) (lf 7449960491)) (node (node (lf 99516339626117) (lf 123157516910646) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 117112149942421) (lf 2023603)) (node (lf 102815008776339) (lf 106115288719529) (lf 6510321749) (lf 9445881521099734106302)) (node (lf 3422904355) (lf 9371810785588751483038) (lf 15369789603) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3244383) (lf 1409359877) (lf 1409359877)) (lf 99517413499043) (lf 14295867589) (lf 9003056068993060733092)) (node (node (lf 11879456905) (lf 100066832859176) (lf 11879456905) (lf 11879456905)) (lf 102815948431523) (lf 663631) (lf 69826438291503)) (node (node (lf 118207768879251) (lf 125357211287616) (lf 118207768879251) (lf 118207768879251)) (lf 12282405043) (lf 9076798002144061571270) (lf 7986798647)) (node (lf 6375858207) (lf 12550774941) (lf 69825498701855) (lf 3178761))) (node (node (node (lf 1368199) (lf 11275395112) (lf 1368199) (lf 1368199)) (lf 1368103) (lf 14564253893) (lf 131407143297191)) (node (node (lf 10403094675) (lf 1597612) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 15101206673) (lf 17248936113)) (node (node (lf 396334361072549908) (lf 15301640271) (lf 396334361072549908) (lf 396334361072549908)) (lf 101716973740181) (lf 6510288921) (lf 8255266875)) (node (lf 35736342700049) (lf 35738356211743) (lf 9371954918371161129118) (lf 3227927))) (node (node (node (lf 6198790635083801870468) (lf 92369177608216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127005875298467) (lf 647245) (lf 15638257833)) (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 1744981) (lf 811091)) (node (node (lf 7969822190145161576596) (lf 126458870415456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 14967087323) (lf 69826438225983)) (node (lf 106113677861009) (lf 106115691372703) (lf 9445746397716005191840) (lf 3260715))) (node (node (node (lf 1302673) (lf 1409180) (lf 1302673) (lf 1302673)) (lf 92919941079177) (lf 6241787981) (lf 16040943787)) (node (node (lf 6641530511650192507012) (lf 105565599039546) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879686289) (lf 8117540287063797563540) (lf 1859795)) (node (lf 981886983952629915) (lf 106115288703129) (lf 123709890978005) (lf 9408965512754617893054)) (node (lf 15235063971) (lf 4362584112) (lf 8634112179769926238370) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25a647a853311ed 0x25324b5c42509f9 0x21ca4b6c94b0a66 0xd4a4b7c5330a7e) (w 0xefc4b8c5150dc6 0x145a089c1130b3a 0x25ce390810f0a6a 0x91c31886e106a1)) (q (w 0x11d623a801a92eb 0x25de32f825b0525 0x25e60ed81cd0111 0xb943d388370fc5) (w 0x25ee04987e380f6 0x1e6a4bec7370ea1 0x1b324bfc0070f3a 0xffa4c0c4c3060a))) (q (q (w 0x1a0c3a8498385be 0x1e4441a8804930b 0xfd24c3c00708ce 0xce24c4c07f0102) (w 0x1364294498b861a 0x263e1878336931b 0x1c3c9c7930f21 0x1e3c41c87a89323)) (q (w 0x17fa4c9c00700f6 0x1374382499583fe 0x266626185e0932f 0xce24cdc1c30801) (w 0x84419b499d861e 0xc1402b8292933f 0x268e349861a9343 0x186a4bac71f12e9)))) (q (q (q (w 0x13b24d2c6930466 0x81c19b49a7882a 0x26ae12383509353 0x2224d6c6830ea9) (w 0x99a4d7c1d303ca 0x18c05449b18402 0x1ec3ce87b09367 0x1d5a3d8c7ff0f3b)) (q (w 0xd524dac6830ada 0x26de38f86310dc2 0x12c3d388370f3d 0x81c30d49b980f6) (w 0xb7c35d86b704e6 0x26f60f080889377 0x26fe07184d70a01 0x11e24e0c4d30a3d))) (q (q (w 0x18c24e1c5890b02 0x16543b049c5848e 0x27262cd85ca938f 0x272e2f9865b0c85) (w 0xffa4e6c4d30a49 0x161c28049cf8782 0x1bfc278861e93a3 0xdac0d7813093a7)) (q (w 0x20e440149d586ce 0x275e03d84670f52 0x5f24ecc3cb0ec9 0x20dc3dd417d835a) (w 0x8b414847bb8fea 0x238a4edc6670702 0x78c0b149dd8cc6 0x20bc3ef49df8aa6))))) (q (q (q (q (w 0x211c00d47df8f92 0x135c06349e19202 0x2796071801a93c7 0x279e42889350111) (w 0x116a4f4c6ff09f9 0x249c00d49eb897a 0x27b611288ca924f 0x27be1c182f50515)) (q (w 0x5823eec8390fb9 0x22f24f8c55101c6 0x1f124f9c2f90606 0x10e432347c59072) (w 0x27de392852293eb 0x27e625e87870d9d 0x13b24fdc69305fa 0x27fe29789fd898e))) (q (q (w 0x1bfc2fb89e50a05 0x122421849e58e0e 0x1402500c45b08b2 0x7ec11e4a0389aa) (w 0x22211ec2950526 0x95c1494a0585de 0xf741b24a0785de 0x282e0d280889413)) (q (w 0xca41b24a0d85a2 0x1bdc1b64a0f84a6 0x95c50483dd1423 0x284e186833a9413) (w 0x2856206840f08b1 0x1c9c3bb4a178036 0x193c3084a1987c2 0xca41b54a1b8bd2)))) (q (q (q (w 0x9441474a1d84a6 0x1c1c212861e943f 0x17662ec81e89443 0x1d4a511c63f0efd) (w 0x135c2814a258e6e 0x10e43948524944f 0x28ae3a383929453 0xda2516c25b0521)) (q (w 0xa52517c72707e6 0x1862518c22505f2 0x8741484a338be6 0x154c0ec8162946b) (w 0xbe41148294946f 0x28ee12b80889473 0xa5251ec25306d5 0x22251fc29303f6))) (q (q (w 0x28fa520c3e307ca 0x154c2f24a438cd2 0x12cc2f24a45897a 0x292637f8500948f) (w 0x292e12b83e706c9 0x1d92526c3eb06d1 0x7640ae4a4f8b36 0x294e2bb84ee94a3)) (q (w 0x248a52ac6fb0a45 0x1c943bc4a578796 0x12f42ee4a598b62 0xfb41f7808894b7) (w 0x297e393836894bb 0xe32530c22d0689 0x119a531c315076a 0x17dc30d4a659006)))))) (q (q (q (q (q (w 0x29a60b889e294cf 0x188a535c30f0675 0x1c1c21282290d26 0x29be212861894db) (w 0x2172538c56d0a09 0x1b743a94a738746 0x29de2a98a5094eb 0x29e638d83cb06a5)) (q (w 0x24722ecc1a30bb1 0x1b3253dc1d703b2 0x1d9253ec6ad05e2 0xe2a53fc6d70dba) (w 0x1b443b34a818e7a 0x1b8c27647678ed2 0x1452541c3390ed3 0x15a42df4a85898e))) (q (q (w 0x19cc3064a87835a 0x1bfc3234a898cda 0x1d42545c4391452 0x198421d4a8d8e62) (w 0x2a4641c878e951f 0x1492549c5e90c1d 0x119a54ac1250872 0x2223c6c78d1002)) (q (w 0x222169c0a305a6 0xbcc0444a978982 0x1be43bb42f3860e 0x96c3214a998c82) (w 0x109c22c4a9b8d52 0x3cc2814a9d80a6 0x2a8612d8646953f 0x2a8e34585f50c31)))) (q (q (q (w 0x1002552c2f10111 0x136428f4aa7836e 0x1df2555c5ab1553 0x1b3417983e50b6a) (w 0x148a556c6a90e46 0x10bc30f4aaf8246 0x187a558c707045e 0x2ace2f984250cb2)) (q (w 0x1eca55ac42b09f9 0x1c06d878b106e 0x69c05180888f67 0x2ae61178290956f) (w 0x2aee3d6882f0fe1 0x102a55ec07b07ae 0x2afe0ef83010706 0x1d42560c0d50679))) (q (q (w 0x26aa561c60f0db2 0x196432349ab8e3e 0x2b162f987290872 0x26f2563c12506d5) (w 0x10a430f49bd83a2 0x2b2e0d481809593 0xf1e12183c706a1 0x201a566c23f0c65)) (q (w 0x20643cbc4670f2e 0x20662158620900f 0x1b3a567c25306cd 0x5341454ad18cd2) (w 0x2b5606a833a95a7 0x13b256bc207131d 0x196c30d4ad981aa 0x4941bd836895b7))))) (q (q (q (q (w 0x2b7e388896695bb 0xda2570c3b306cd 0x1b7c2764ae3824a 0x3045654ae58c22) (w 0x2b9e02182789597 0x1492574c5c7027d 0x20142334aeb824a 0x2bb638a88fc900b)) (q (w 0x2262577c12b06d5 0xed44d54af181da 0x195c30d4af3862a 0x2bde249862095eb) (w 0x2be621086630c31 0xd9a57dc4c709d5 0xed41a84afd84b6 0x20dc3d34aff862a))) (q (q (w 0x2c06258807b101a 0x13f20c0c1ad0301 0x263a0d6c5e50912 0x1ba40d64b038422) (w 0x2c0c48841ad8df6 0x2c1e2f4862e960b 0x2223d4c7a900f5 0xd4a175c2fb05d6)) (q (w 0x275217dc10f0e42 0x8444b24b0984a6 0x2c3637184ea9617 0x8445094b0f8676) (w 0x42c08389929623 0x2c5618683369627 0x13aa58bc6db09d5 0x17c44c34b198aee)))) (q (q (q (w 0x17422c4b1b8bde 0x13fc3768506963b 0x141e06a814489ff 0xdac1b482d91415) (w 0x161c2a684fe9417 0x2c864058466963f 0x149429384d90b7d 0x28261bb8a089647)) (q (w 0x2c9639186a90c81 0x19023d1c8350f45 0x2c9e37386eb0cb2 0x1fda594c05d0525) (w 0x1e2c00347f7906a 0x1cc43b24b2b906e 0x1b9c3758aa0965b 0x2cbe53a83389543))) (q (q (w 0x2cc6182805b0525 0x1bac12c86ab0c85 0xa7c1024b338dce 0x19fe33f82a8966b) (w 0x41459bc5950a45 0x35458683389673 0x23e259dc53d161b 0x1bcc37387270c36)) (q (w 0x2cfe4238088967b 0x2c925a0c3030815 0x1cc43a94b438be6 0x2d1e36b8338968b) (w 0x163255cc0551571 0x190a2c6c59308da 0x145a2c9c2590d62 0x1bac30e4b49898e))))))) (q (q (q (q (q (q (w 0x1b6c274461d8c46 0x1b325a5c7530c47 0x1dea5a6c4ad094e 0x2a23bdc77d0de2) (w 0xfcc044477d80ae 0xc045024b4f87e2 0x29042da877a940b 0x29043bd4b5185e6)) (q (w 0x1034207845296a7 0x2d5e37d877496ab 0x2ab426185d116a5 0x19222e8c6a90f0a) (w 0x1b125a9c03f0082 0x11a425384710d32 0x1c8c3c28b530ba2 0x12a45924b598d52))) (q (q (w 0x2d4c5ac85d10be6 0x174639186a90cba 0xf761ef83dd0111 0x114a5a9c69b138d) (w 0x14525acc48f0916 0x1c3c56f4b5b820a 0x15842af851e95bf 0xecc34d87628ac3)) (q (w 0x125433d847896bb 0xcf25afc6cd0d9e 0xe6444c4b618192 0x2d96332861c96c7) (w 0xda41b381211475 0x2d9e2b68b449477 0x22f45b4c39f110d 0x28945b6c8ff16d7)))) (q (q (q (w 0xcea5b8c56d16df 0x14bc2744b738422 0x81c58a4b75898e 0x2de61d2858c96ef) (w 0x16c42a38a550ef1 0xc344cf4a558e4a 0x2904356877a96f7 0x174e2e981e5135e)) (q (w 0x2df6353868d0d95 0x22625bfc3a51119 0x8445494b81874a 0x198c341889b1196) (w 0x2d7c365864d0cd2 0x2d425c1c8c3117e 0x270c3538b83060e 0x230c42088bf0b02))) (q (q (w 0x1744466887f097a 0x197435486cc8ba3 0x24044e1888496a3 0xbf45be83971203) (w 0x15b45128787097a 0x17463c385d116fe 0x270e2e88b67119d 0x2d7a218c40d0861)) (q (w 0x2d1444c4b5596aa 0x1b2a5afc56d074a 0x2d7c4e14b7f8d2a 0xc341a845d18ba2) (w 0x26ce26089b29387 0x24445afc59b1211 0x1c5447a4b839216 0x14bc4aa4b858e26))))) (q (q (q (q (w 0xc344d54b878a72 0x137c2e88b789713 0x28941cc88ba96f3 0x17442c6856d16f2) (w 0x844465458d89be 0x14e429e88748ba3 0x2bb63878aec96f3 0x18ca54cc6a91531)) (q (w 0x20bc3d64b8b8a22 0xf5455d807a8f5b 0x91c56288cc9577 0x4140af4b8d847e) (w 0x1ca421c8526971f 0x148437a85269723 0xf401d89de8a43 0x12ac25385e28a4f))) (q (q (w 0x2e4e357877693bf 0x18722c6c58d16e1 0x1f325cac6930452 0x71c3e6c7a7106e) (w 0x9040fc41c780f6 0x1f363e6807a972f 0x2e663c186a90d8d 0x5725cdc6930c39)) (q (w 0x19944544b9d9596 0x2e8606a898a973f 0x1b2a5d1c4c316f9 0x35409f49ad935a) (w 0x122c24a86ca974b 0x217c1088876974f 0x1e045d18b4e9753 0x2eae35387769747)))) (q (q (q (w 0x28de02e8125146d 0x28925d6c05d02c9 0x241459f4baf8ada 0x2ec60928520967f) (w 0xdba5d9c0d51339 0xf401f885b0e4e 0x158c2af8778976b 0x2ede37e87788ac7)) (q (w 0x2ee6396812d06d1 0x1f3e3f3882f0f9d 0x20aa3f3c55314b5 0x119c35088031072) (w 0x296e2ca87649007 0x5a400387930f8d 0x2d40cb80d70f27 0xe344ce833703e2))) (q (q (w 0x1cdc18683530716 0x2ef62bb8a249777 0x31a4d9c0591365 0x289226ec11b09ba) (w 0xe425dfc99d09c6 0xf2433c8bc182d2 0x15cc2bd8bbb08ce 0x1e6c3f9880b0e6e)) (q (w 0x1c3c888350f8e 0x35c186833703e6 0x2223c8c99d019e 0x1b923cdc2ff05da) (w 0xce451284e10f22 0x1e4639b830d0e2a 0x23ac1cf88ff122a 0x12f42a385da9017)))))) (q (q (q (q (q (w 0x267447f4bbb8b62 0x221a5e2c39f1787 0x2dfc23c480b9016 0x1e044cc85ad0ee6) (w 0x1fc26183f71746 0x2c6c4014b7f8102 0x1b943b18679058a 0x35c06784e11502)) (q (w 0x248c387830f0672 0x244c2c68b7f169e 0x202c4248917122a 0x23fc5de891d0e6e) (w 0x15ec2b983b316d2 0x2dfe5b488ff144a 0xcdc0f9866f130d 0x1cdc18786e50ea2))) (q (q (w 0x1bec511836e9747 0x16c44fb85210e06 0x246c49081250a92 0x1c3c38987111246) (w 0x13845d14a238e1a 0xc3c19c80d7019e 0x1a225d1c57b0ae6 0x119c4008837104e)) (q (w 0x289448a8ba29003 0x202c5bf8a239446 0x2da447f8bbd123a 0x1e2c41b87d096ff) (w 0x221a3c5c007042e 0x23fc5bf8bbd14f6 0x4ac1b44b6996d2 0x3545e2888696ff)))) (q (q (q (w 0x183a5b4cb6910d2 0x1be43214bc78dc2 0x245c1f4879a9793 0x2f2e5b4880b1092) (w 0x2f363878ba31689 0x248a5e7c3f30f35 0x2f3c47f8915179a 0x2da44058849122e)) (q (w 0x17dc1024b699796 0x2f3e3c08a449797 0x21a45e8c0d50671 0x202c5de891d1446) (w 0xe7c47f830f16d2 0x28c506480b910e 0x15dc29c8b0e941b 0x2c3e2bb874e9447))) (q (q (w 0x1a5b4c3a51015 0x1b9c310478f8f1e 0x83c4c84bd38de6 0x1dfa5eac3130622) (w 0x29125ebc7270e8e 0x2a443de4bd98f0e 0x2f6e08b8a91800e 0x224a3d6c7ad00f5)) (q (w 0x10e458e4bdd8f0e 0x2f7e1cb880a963b 0x131c5f0c10f0a29 0x1ca421c864097c7) (w 0x3541bc885c97cb 0xf844ce87850816 0x15dc44188991126 0x22145128791179a))))) (q (q (q (q (w 0x16c42ef4be79116 0x2c5c3a94be98f0a 0x2fb62f4863097d7 0x2f9a5f7c4bf0111) (w 0x202e4058b6917be 0x19fa543c4ab150d 0x12b4359467f85ae 0x10ee207843a8d67)) (q (w 0x17022dec4ab0b79 0x104c2ff45c18956 0x265620989948bff 0x25b22dfc4ab0b7d) (w 0xfc133496d970e 0x98e01f826284cf 0x26c2132c03f04c9 0xf409749b185aa))) (q (q (w 0x4c601e8130825f 0x2ada02fc03b00bd 0x1c1c5594ab78956 0xb4e25682d29567) (w 0x2cca5b4c3eb17ad 0x1c244d24b338cbe 0x169e25185a6934b 0x16a22d2c4a30b49)) (q (w 0x129435045a98946 0x12c624f84b08d43 0x276a351c4a50d45 0x198c4fd49db80ba) (w 0x281e1bb8a0693f7 0x29e251cc6651471 0x2942ec4a79862a 0x292e1938a4a8bb3)))) (q (q (q (w 0x2a4a547c40f151d 0x154454e4a938c9e 0x24064828900953b 0x164a5c3c1e317b1) (w 0x19a459845938e46 0x2a2e3948a8a9663 0x141a0d6c5850359 0x14c45f145078a7a)) (q (w 0x280650a8a0097af 0x2bea4f2c41313c9 0x12944014a158a5e 0x174e3c385d29007) (w 0x2ab2089c7210225 0x2d345aa4aad8f0a 0x28ee1bd8a3a969b 0x1a3cac795000d))) (q (q (w 0x1eac03d40078f32 0x1e9e3d3807a8f33 0x119a03dc7af00f5 0x205426844679012) (w 0x134640984d08f57 0x1e9a3d7c8370fb5 0x20e43c747a7906e 0x1f6e41c8a648f1f)) (q (w 0x1ed23fec8350ff9 0x20d43df47b5906a 0x1f4e41a87d28f7f 0x13423ebc8350fad) (w 0x20bc3ca44d1906a 0x1e41180068f2b 0x119a03dc82300f5 0x1fcc3d244679046)))))))) (q (q (q (q (q (q (q (w 0x1ee63f987b88f4b 0x1f2a3e1c7f30f85 0x1fcc3ec47cb8fe6 0x1fae3f987ea8fb3) (w 0x6a209c4130035 0x11ac00d440d881a 0x1046208801a88d7 0x6a207c40f0035)) (q (w 0x249400d447388e6 0x202645f801a8fe7 0x6a409c8a50035 0x24b400d48159262) (w 0x20be444801a9047 0x6a41ac92f0035 0x235c00d48379252 0x2226489801a9073))) (q (q (w 0x6a452c8ed0035 0x24ac00d486b90d6 0x5e00b84788037 0x11e2007c00f08f1) (w 0x212c23c40198032 0x10d6250843488f3 0x10ea21bc4a1086d 0xfc4d8443b8952)) (q (w 0x103e020840e9097 0x11e23f9c84d0fe5 0x12a45474479909e 0x20264208808909f) (w 0x2052409c83f1025 0x215c411481590b6 0x20be41e882e9047 0x20da41ac8591069)))) (q (q (q (w 0x2144493483790a6 0x20e6421883890a3 0x2292444c8491111 0x20ec43548a5908a) (w 0x6e42a801a90d7 0x85a45fc72117ad 0x26443e888050d0e 0x103428248d79656)) (q (w 0x244e00b885091db 0x19220bdc17b08e5 0xd4a322c6450de6 0x84444a4925861a) (w 0x1c0c282492790fa 0x1bec28149298dde 0x5dc063492b8dd2 0x46e19784d70236))) (q (q (w 0x1b92496c7070c41 0x134054492f8bda 0x2b7c12f88149263 0x124428249b18e1e) (w 0xc4c4c84a65892a 0x1c1c4b54a8f8622 0x16426080a892d7 0xcbc196847296ab)) (q (w 0xc9c1f58a2a97af 0x1c1c2fa87049457 0x2f7e299893897b3 0x21d25f1c74b0ad5) (w 0x25be4b789550a6e 0x2f9e00d853f10d5 0x2fc643d853f12c1 0x2fce4358537106d))))) (q (q (q (q (w 0x2225efcbdf1279 0x46c0ad8a4b00ae 0xa2a5fac0e3023a 0xf9c044805705ee) (w 0x1bcc1b583670242 0xa7c10c8253040a 0x1bac5244bf7864e 0x2fe63f989929493)) (q (w 0x2fee35785f90d01 0x24c5fec79d1049 0x1d4c0ca85590b4a 0x1cc4596840107fe) (w 0x574142815e97ff 0xa1611f8355020a 0x300626187810d9d 0x300e26187810bc9))) (q (q (w 0x301637486fb0a01 0x301e4ae8655115d 0x302639186af0c81 0x1de2605c71b06a1) (w 0x644894c0d8b2a 0x6400b882e9227 0x6400b89e0981f 0x5c00c88089823)) (q (w 0x1c3f082989827 0x104260bc677182b 0x10426c84db0032 0xa6260cc5210a46) (w 0x22223efc1690fbe 0x306e00c8017001e 0x6400b800f1071 0x307e26584ea983b)))) (q (q (q (w 0x512609c00f1825 0x3042610c0470382 0x7fc3824c11801e 0x19442f486329847) (w 0x10da612c71f048e 0x30a63cc8c278ffa 0x2c82527c719149d 0x1842615c56f0aea)) (q (w 0x293c47a4c2d882a 0x540068100985f 0x30c639e8a4e8203 0x147a619c2d904c9) (w 0x229261ac12d0b7e 0x23c400c800f002e 0x307646d8c1c986f 0x30e639e83bb149d))) (q (q (w 0x1e36258878d1019 0x20362f486510c1d 0x30ee1e183c50f31 0x30f6219869b0c81) (w 0x303a61acc350a49 0x245c60d4c0f801e 0x8fc082836e9837 0x244e0078912987f)) (q (w 0x310621086590c31 0x17321e7c3cf0ec9 0x5c4094c43895e 0x1d92622c00f0032) (w 0x22a46224c478776 0x1cf42cf83ce988b 0x12942518760879f 0x64c0ca87649893)))))) (q (q (q (q (q (w 0x13b4241841c9897 0x1fd43c784cb09d6 0x462626c7a70f52 0x15642754a919522) (w 0x20742d24c4f8992 0xb841db83fe98a3 0x11408c814098a7 0x1fd43e0841d0002)) (q (w 0x1002000c7a70f5a 0x315e0dc8c558772 0x5a2627cc4f0b49 0x2d408c87bd0f8a) (w 0x13ac24184ec98b3 0x114013827898b7 0x317e24284ee98bb 0x17324ffc41d13fd))) (q (q (w 0x1c12630c49f0946 0x512631c4110826 0x11f42774c65808a 0x8413b4c6788fe) (w 0x6fc0a2427384e6 0x66c09f4c69808e 0x31b6105860e98d7 0x1012637c3b30eed)) (q (w 0x4141b44c718386 0x178263ac51518e7 0x1c4c5424c77897a 0x31ee25c85e098f3) (w 0x244a63ec4150c41 0xf841b44913926a 0x31fe393831f06e2 0x18c2640c3c906a5)))) (q (q (q (w 0x1ac24d4c83848a 0x3216033803880d7 0x1cfc3a08c5b1641 0x2d3c3bd47418db6) (w 0x1882643c5b11332 0x6fc3cc4c898bee 0x323626c87049917 0x177a647c3bb0801)) (q (w 0x24fc4eb4c918a8e 0x269e06489a69927 0x2bd264ac8c113ad 0x17b46364af58be6) (w 0x325e19288a498db 0x326624f84a30b91 0x21fa64dc1970719 0x297a1d0c3a30742))) (q (q (w 0x201c2be4a5f87c2 0x1c3c1dd8762900f 0x25743c08964993b 0x13b41dc8000993f) (w 0x1b5438987150716 0x629e8c690dae 0x224c634c3a71191 0x233c1d388989943)) (q (w 0x327465087811947 0x251a652c7370cda 0x129449d8c9d0f02 0xb8c0df8404994f) (w 0x315c65389d71953 0x15dc2438573194a 0x1cdc62987510ea6 0x329e26484e8994b))))) (q (q (q (q (w 0x22f2655c0930289 0x32be4438cad874e 0xf2c3b14cb1994a 0x15dc1d18bdc9967) (w 0x2f7639b8cb10ea6 0x32c646283a7111d 0x1c3c65ac3bb1659 0x2f765ee8cb0996f)) (q (w 0x327465cc66d13ad 0x239c6298c571952 0x23843c3878111aa 0x23642bb84870ae6) (w 0x1cdc5d987510ea6 0x32f6104878e9977 0x315c19b8cbf8f52 0x32c06882e305c2))) (q (q (w 0xc3c0e18339080a 0x32743368a8c9983 0x33044a6878112a6 0x1eaa660c9330e6e) (w 0x1d84372897f0b36 0x19bc06580d10412 0x2a344ce83370cda 0x1e0c4a689530e1e)) (q (w 0x119466089190f0e 0x32f23d5c30f0e6e 0xcdc3d480cb01a2 0x314c62b8ca9133a) (w 0xb0c14c4cbd861e 0x20142ae8391071a 0x121c00389910fc2 0x1d4406580d10412)))) (q (q (q (w 0x1cdc4ce8337144a 0x24cc46e87ab061e 0x275a003cbdd1976 0xffc3368c4b05c6) (w 0x1c3c1dd8c9d0802 0x15cc43a878110f6 0x1d443a98577090e 0x21a4436873718a6)) (q (w 0x2f762bb8b448f57 0x1e1c3c1887510f6 0x10641098ae49977 0x21c465d87aa9983) (w 0x97c3214007800e 0x1ea23d5c72b0bf6 0xf0c1ff47dd8fba 0xe9c45d4cbb85c2))) (q (q (w 0x33160038cc3910a 0x1072663c34d04ed 0x15ec5958ad90fea 0x82410886e30626) (w 0xcf45e88b2f041e 0x202a664c0d50a7a 0x333645d8ccb85fa 0x3314664ccc911a5)) (q (w 0x1e003890710ce 0x2f02648c5b11921 0x512662c6e30996 0x11462e838f07fa) (w 0xc6c18e899102d2 0x1f2466284ed0dca 0x14f400087990f5a 0x317618d83908003))))))) (q (q (q (q (q (q (w 0x3172643c6a9190d 0x334069899102d2 0x19c434287c90002 0x63cc87ad0cde) (w 0x15cc39b88c1192a 0x44eb40cd8af6 0x3341d3888b0003 0x1cdc6548c5318ae)) (q (w 0x2642066c57b0ae6 0x32ba2f6c8050bda 0x3272066c97d019a 0x1d0c3ba47c98cda) (w 0x3343a94c5d8d4e 0x42c64040cd8e6e 0xc541e34c81862a 0x333e15f8802878f))) (q (q (w 0x18820c7c18f0719 0x132c3724cd18466 0xe8c4454cd3863a 0x3361d080cc99ab) (w 0x2142497c31b125d 0x32c266bc0f701ca 0x63c20040cd819a 0xe9c430418f8772)) (q (w 0x6742e54cd990ba 0x33466c419d8322 0x314c62b8000819b 0x23542b9857b1952) (w 0x2ecc3a9875111b2 0x32f448c40018e6e 0x6000893311ba 0x336644083a5116d)))) (q (q (q (w 0x336e06680011766 0x337646283a5111d 0x6066800119b6 0x21944398c8710f1) (w 0x1e44389871110f6 0x15dc5d18875179a 0x21b44378863144a 0x334000883b10e2)) (q (w 0x16545964001800e 0x3360008cc2800f 0x23fa3c8c3a31109 0x3346644ba3999a) (w 0x6000890710ce 0x1b12066c5f31349 0x332625e8c878d52 0x301e3268963180e))) (q (q (w 0x257c666c4391685 0x337e3c08cdb92aa 0x1d4a670c4391649 0x329448f4ce38aee) (w 0x339e21c895499cb 0x1792674cc9112b1 0x25844ad84bd0a8e 0x130c167830899d7)) (q (w 0x1aa432186c50d8e 0x2334676c7230be6 0x19543268c071192 0x233a677c6830ca6) (w 0x314c62b8c950f92 0x1d823e4c7371952 0x2d4c3624cf18d36 0x247425e8c770e1e))))) (q (q (q (q (w 0x193467787c91246 0x21d25a9c6830e6e 0x1dea677c78119c6 0x333447d4cf38766) (w 0x1f22666c715170a 0x121c2b983a7180e 0x1d443a988950d06 0x2ef439b891f19ca)) (q (w 0x103a3e4c6550ca6 0x31dc2d68017001e 0x1eac348868b0952 0x17cc3548ced164a) (w 0x1c4c6668cdb19d2 0x17cc44b4c078c9a 0x5a666c3a7134a 0x1a94016840d0842))) (q (q (w 0x190422d8aab08a6 0x151c562843904be 0x25244ad85f3097a 0x1c4c56f8aed10b6) (w 0x22f2672c70d0e1e 0x2d4a652cccd194a 0x1d443a984870ae6 0x1cdc3e48ccd194a)) (q (w 0x43268653177a 0x1d8434d86c48f93 0x165467288990d06 0x12f463b8aad0ea2) (w 0x20f444688970f0e 0x1f241d18893112a 0x194c32a864d177a 0x21823e4c7370002)))) (q (q (q (w 0x21dc43c85f3134a 0x194c32a864d0f92 0x269446247c98002 0x1f244a789510be6) (w 0x432986550c9a 0x20f637686188f93 0x33a25a9cbb311c5 0x336c60386931992)) (q (w 0x301e389864d19be 0x301c652cce512c1 0x237a603c64d0e1e 0x239c2898cdf1922) (w 0x327466284370b4e 0x19c43ff88250f8a 0x32763ce87a90cda 0x1a6c2ca876111cd))) (q (q (w 0x1e1c36285e1155a 0x23944708683097a 0x2ecc3a8884311b6 0x315c64e8800998b) (w 0x121c2b98ca918a6 0x1d4c46c88e111aa 0x1cdc6038bb30ea2 0x19345de8b530a7a)) (q (w 0x2ab2603c6550ca6 0x3244255895910a6 0x336c3c184bd18ee 0x1c3c3898ca50c9a) (w 0x2d4c6038cc50c9a 0x194c32a864d177a 0x33bc6434aad8e6e 0x2d4c5e6887a96a7)))))) (q (q (q (q (q (w 0x21b439b88610d26 0x21dc5de8875097a 0x193432988790caa 0x32f2556caad10c6) (w 0x337448c4b539266 0x2ab443888dd16a6 0x30423e4c0010f92 0x1b142d686910d16)) (q (w 0x24143c086a918ee 0x269445d4aad897a 0x2e6c45d49a58be6 0x288c5ba8207082a) (w 0x10e448589090aee 0x2ab62f98b25155a 0x9c45478c3b07fd 0x32a419e8339041e))) (q (q (w 0x35455689111746 0x243448789a511a6 0x1f24481890710ce 0x432686550ca6) (w 0x9c629d8b188003 0x1b923e4c3cb1861 0x14c457d49a58ce6 0x27f629889fc955b)) (q (w 0x2bee09584db1451 0x2c825a9c5730ea5 0xe3433881690f96 0xe3405a8ba38716) (w 0x301e1198b9a979b 0x1d82643c2db04c5 0x30f638c8513187a 0x327638c859b0ec1)))) (q (q (q (w 0x33161e0871b0ec9 0x91c13b4cc98e62 0x1bac37f8502999b 0x1c1c212861f19b7) (w 0xc5c18c878e99bf 0x434084899299cb 0xca4195840c8213 0xa96152820499d3)) (q (w 0x33b639681251399 0x33be26684cf130d 0x33d618f837506d5 0x177a67bc6dd0ec5) (w 0x2fba67cc57f0b5a 0x177c2f28bef8b6a 0x161c077850099f7 0x33fe25e845c99fb))) (q (q (w 0x10d2680c1a3025d 0x18c431782450f62 0x1ec61078cbe848b 0xd4a65fc41508a9) (w 0x2a92681c30d0782 0x8041544aa5860a 0x341e10a833a9a0b 0x10d2682c2d51a09)) (q (w 0x1002684c78f0ff6 0x34361df8d0b837a 0x1402687c73711d1 0x17cc3234d118e06) (w 0x88411a84749a27 0x345e247861c9a2b 0x2c2619183731611 0x346621780330c39))))) (q (q (q (q (w 0x1fe620e897f0ff1 0x1452406c2111019 0x43c29a82fb0dc6 0x2a7e2138a9e9a37) (w 0x148268ec6df0c5d 0x1cec4eb4d1f820a 0x348e26984fc9a43 0x144a692c0b70229)) (q (w 0x1ce46904d27898e 0x1c0c0d98bb89a43 0x34a629085251646 0x4ba695c48f0861) (w 0x149428f81b1017a 0x1cac12f836e9a5b 0x2edc1b44d2f8652 0x1bfc3798aea976f))) (q (q (w 0x34ce01287b29a63 0xfda69ac56d0ea5 0x148c1b582d90366 0x34e605681149a6f) (w 0x34ee01480330521 0xce269ec4c71631 0x141269fc33d17aa 0xf144eb4d41882a)) (q (w 0x81c5b04d438786 0x35162128ab309fe 0x2e6a309c2110c25 0x69c5db4d47840e) (w 0x2f1c19b4bb78346 0x2a3c0658338978f 0x35263d487990f1e 0xcdc6a5c0d1151d)))) (q (q (q (w 0x15b42804d4d867a 0x7142024d4f8192 0x7144eb4d5185c6 0xffc2028d0d077a) (w 0x35562e387529aa7 0x9ae1a8826b066d 0x121c6abc5711009 0x1d4a6acc7530ea2)) (q (w 0x140a6adc5710e6a 0x9ac1ff4d5d8dea 0x11f44eb426b861a 0x331e66381429abf) (w 0x145a4e8c0fb13a1 0x33943d44d618dc6 0x14ec2bb85ca9ac7 0xc8c19289e09acb))) (q (q (w 0xce46a787529acf 0x90c12089929a9f 0x35ae0dd81429ad3 0x1f8a6b6c20d066d) (w 0xcda6b7c3bd077e 0xbe43634d7183de 0x1e463c888fe9ae7 0x2fbe3658bef0ef5)) (q (w 0x26bac2470c69 0x17326bbc5530a9a 0x1dda6bcc091011a 0x1aa439187750366) (w 0x29be3838a6e9af7 0x35f62d887810ee9 0x2d0a676c43919d9 0x6dc09f4b438cae))))))))) (q (q (q (q (q (q (q (q (w 0x2d446bd8a969aff 0x2b146438be4952f 0x17e43214d818be6 0xdf41464d838d4a) (w 0x17e45f24d858606 0x195c0664d878d4a 0x36261068990819b 0x18426c5c21105c9)) (q (w 0x267a6c6c3370dc2 0xaec3184d8f8dc2 0x1c9428f4d91857e 0x67c3cc4d938b62) (w 0xaf42e785cb012e 0x5940d181609b2b 0xdec09081629b2f 0x366e1e08b2c9b33))) (q (q (w 0xa3a6cec19f0b99 0xdec5164d9f847e 0x1ac41f18776945b 0x2cac3fa841a9b43) (w 0x368e3538a188feb 0x36826d2c6dd0ea1 0x15144e64da18e46 0x27c26d3c1250e5a)) (q (w 0x4841b64da9823a 0xc0417783dd0112 0x17ac2f6436d8706 0x1ccc34287508bdb) (w 0x11e41988c629b57 0x3fa198c017001e 0xcc26d6c017001e 0x152409743318032)))) (q (q (q (w 0x16c439285290a3e 0x64208840f106e 0x26326d7c479002e 0x20dc207803d0e4a) (w 0x126457b498d88e6 0x1c945ab85288933 0x2bde25484ab095a 0x2d5e3a287251919)) (q (w 0x131436d8a5b0ad5 0x2c6436d8ce294b7 0x198421c8648991b 0x28441b246498e52) (w 0x22364468c0e86cb 0x8bc10e840f0c8d 0xcac5774a118be6 0xa3404f829095df))) (q (q (w 0x36c6194840e981f 0x58a016c02d0861 0xdaa6d9c15f0052 0x1de26dac32904be) (w 0x13fa6dbc5ad0e8a 0x192a6dcc0ef0aa2 0x4c2222c643088a 0xae44c94dbb8352)) (q (w 0x7141fe838b03e2 0x36fe02d82949b7b 0x1aca6e0c05d0529 0x12ac3ba467b8cf6) (w 0x1ab43bb46b3895a 0xfc1494dc387c6 0x3a42064dc58076 0x11626e3c50109fa))))) (q (q (q (q (w 0xcac4444dc98872 0x8bc14a4dcb8652 0x4526e7c0551b9b 0x35c067841d0f76) (w 0x67627584e9033a 0x1c5c1e1869f0ec5 0xa4c02d83dc8e2f 0x36ea3ddcdc506ce)) (q (w 0x96c1b54dbb8182 0x15421484569b8b 0x135c05e85049ba3 0x375637f85049ba7) (w 0x2b3a6ebcab101f2 0x89c14a4acf8652 0xa3401582929bb3 0x95c1f883669bb7))) (q (q (w 0x377e6dd8a2a9bbb 0x39619280e50689 0x378601e803f06d5 0x17d42c58583001d) (w 0x375e558842f1bae 0x378e10d822b0821 0x135c6f187030689 0x379e2c0856a9bcb)) (q (w 0x37a644183a51171 0x37ae3a383eb0eed 0xd9a6f6c7310ec1 0x35620d7c36b035e) (w 0x9543214def9b56 0x13414a4df18bf6 0x37ce381851e809b 0x140401a80bd0825)))) (q (q (q (w 0xf9c1b34df589fa 0x2226fbc32704ae 0x27526fcc3dd1772 0x1c046fc49d59bc2) (w 0x344e32d8d129bf3 0x37ee07c80e71071 0x1bcc12d86610f75 0x199c55c47bb8e02)) (q (w 0x19843dd89f49573 0xbbc6fc47bb84b6 0x10e43dd86470602 0x1eee330872b04b6) (w 0x27d637986e70c35 0x16fa68ecd1d0a2d 0x2cea6fcc1b30aca 0x1b9c67e4dfd8aee))) (q (q (w 0x5c40a4cfd8dea 0x626ffc9490032 0x140a700c57f0b0a 0x28402f4e03884a) (w 0x3c411583449c0b 0x18c433a86a29c0f 0x1146b14e098dca 0x8041324d63808e)) (q (w 0x382e2a98cfe8403 0x37fe4a4800f1bfd 0x10141db81c50f31 0x10421d4e0d87fe) (w 0x213e020884e8877 0x46a190c3211acd 0x2414608411b81c6 0x304e4618c129823)))))) (q (q (q (q (q (w 0x2fea604c5f91811 0x3ec66b4bfb8e86 0x33661d08cd899af 0x2bba6b3c65d1b0d) (w 0x153c67e4aef8e5a 0x26c64d88aec99fb 0x2be263cc52f18f1 0x17cc6204af98d22)) (q (w 0xa9619682a49883 0x35f2575c72d15d5 0x1c9c6ee4d7d8e4a 0x370e3c18dc29b0f) (w 0x37426e7c6671b9d 0x1cd45a94dd18cce 0x360632c8d809bbb 0x2eda54cc7231531))) (q (q (w 0x1c1c6eb4bb787e6 0x284632d8a109baf 0x282a54ac54b1529 0xdec5fb4a0b9bc2) (w 0x30d63968c3497ef 0x2c22707c88b13ad 0x14b469e4b09802a 0x371e3858dc69a7b)) (q (w 0x1eea6fac6ff1be9 0x1c7468e47bb86ee 0x2fd61bd8bf48e3b 0x33ea68ec7190ec1) (w 0x1c8468d49df93be 0x25c6390897099f7 0x2fba52dc6d514b5 0x31846ca4bef8f02)))) (q (q (q (w 0xfc02086449a37 0x1d0c3a28c109b2b 0x17f41524e118e8e 0x17f63938bb6854b) (w 0x2fda54ac72d1529 0x4c5844bb78026 0x2fde3758df49613 0x336a5fac01117e9)) (q (w 0x336e53784250aa2 0x2f8a41ec6ff1079 0x1a94340417582ea 0x1b1a5f1c2a10d1a) (w 0x1c6c6814df58d5a 0x117416f8ae69a07 0x184434184150d9e 0x19442f48211101a))) (q (q (w 0x1c7c1238354901b 0x86459a4ae7861a 0x2da259ac32d0bf6 0x1f340e44e138b2a) (w 0x38561bc83688f9b 0x17ec50c8da104c5 0x1c8c32286410df2 0x83c104899084c7)) (q (w 0xcdc6a58dee9b43 0x15c44eb4d4b867a 0x36ac54687530d0e 0x15e43ab4e178e62) (w 0x1b7419b4e198d0e 0x24cc1088d4b0422 0x51405681189c37 0x84446b4e1d8286))))) (q (q (q (q (w 0x162c2c18c369c3f 0x388e345861a9c43 0x2eaa712c68b1259 0x1ec4184bab8e86) (w 0x70402381429c4f 0x1d9416587609c53 0x325e1918c969c57 0x2a32716c6a90ef5)) (q (w 0x198c41e4e2f8d06 0x1b1a718c7070a0a 0x13fa719c6cd091a 0x13142754e358912) (w 0x38e606a84ea9c6f 0x141271dc08f0289 0x38f626b80e71c42 0x1d42605c3cb1815))) (q (q (w 0x3e42814e3f8da2 0x30bc47b4e41884e 0x390e34b8018985f 0x390a722c30d05f5) (w 0x1cc45274e438d1e 0x88434b88189c8f 0x2cd612a8b349033 0x1d92724c0cf0f1d)) (q (w 0x27c02f4b399672 0x393638c88de9c97 0x393e4558655129d 0x97c697814906cd) (w 0x163448c41498e56 0xd5c36b834e9ca3 0x258c10888e4869f 0x394e06b8a8e86af)))) (q (q (q (w 0x22272ac5770ead 0x302a72bc1af1bee 0x1bfc2944c0b862a 0xc6408383549cb3) (w 0x39761d983fe9cb7 0x1aca1fcc75907f1 0x8b46c246b38e4e 0x38443bf4d858cca)) (q (w 0xd5272fc3b3076a 0x1cb44e04e61815a 0x2522731c939126a 0x1cdc3988c1116d2) (w 0x11c42558469095a 0xe7c4464e6588de 0x1d4439b8e679822 0x1a0c237847108d2))) (q (q (w 0x2ec45ef4e699186 0x39b61238c0a9cd7 0x11c423483a71119 0x192a737c8db08de) (w 0x1acc57b86f906be 0x251447889390ef6 0x1c4438a87131292 0x12ac256870d0e1e)) (q (w 0x14ac73546b38952 0x230a57bc4a90956 0x11c4234888d074a 0x14f47314e6b88de) (w 0x12a4255852b0a6e 0x39ae73589169cc7 0x22a2287c50f0c65 0x91c1a74e718cd2))))))) (q (q (q (q (q (q (w 0x39d61d388c29ce7 0x39de282844d0a01 0x275c5a186871281 0x26ac0e282e1128a) (w 0x12a424e840107fe 0x7143ce4e799a1a 0x144441985cb1cf7 0x1b6c1aa86331c12)) (q (w 0x12743a98a750db2 0x11a473a888c9067 0x3972704c46f08e2 0x1b2c3bd8e5d85be) (w 0x129c25584ad0f02 0x198c4a04e759cd2 0x1e044a44e7d8d0a 0x275a359c70f0d66))) (q (q (w 0x121c2ac8c4b0126 0x2d14200866d057e 0x273c3b28763151a 0x39d44a487310782) (w 0x2d144a44e7f893a 0x2b446b4e819cea 0x270c4928e7903de 0x39c273cc023093a)) (q (w 0x24e45ef8833048e 0x1dfc3918725128a 0x343473c83b3077a 0x39944a4833711e2) (w 0x29d439787350e66 0x2cbc3ab8753168a 0x3a0449e84ab095a 0x1b443a948338c9a)))) (q (q (q (w 0x8446a548339066 0x39e60128a8e97bf 0x84419b833d1436 0x251433189411bde) (w 0x236c49e849d0cba 0x3042738ce711c12 0x39c439b8e81873e 0x11bc2388469111a)) (q (w 0x3a0e73e88069ce3 0x3a1626f8487093a 0x3a1e59683bb1d01 0x11a47428559111a) (w 0x2a342e1846f08e2 0x2642742ce751292 0x20144008a8f1ada 0x24d406785731cfa))) (q (q (w 0x2a34243849d1d0a 0x399a6b6ce751292 0x11c42348d6d133a 0x8419e4d6d88de) (w 0x21bc73180d1028a 0x1772731c1b703b2 0x223449a8e630a9a 0x129c25584690ae6)) (q (w 0x398e2b6846f08e2 0x8541078b9f1281 0xcf406b8e82973f 0x121c6b68e63173e) (w 0x39fc4a488f1151a 0x39c42e186b31cea 0x382446d849d1066 0x812419c8c31cd6))))) (q (q (q (q (w 0x1cb45714b9f8de6 0x35b636c863095c7 0x24e432081251cb1 0x1c343888713128a) (w 0x251625484ab095a 0x145272cc11d06d5 0x36842e38d390166 0xcdc3a989390f7e)) (q (w 0x24d40de8da71c1a 0x338c20283391152 0x236c1d5830f05f2 0x1e245b489051c12) (w 0x2bdc4a28409122e 0x12ac25683471cca 0x4cc16f84a9093a 0x12b472f44a9927a))) (q (q (w 0x27d2482c4ab08d2 0x2dec58a8941040e 0x22a473783ff120a 0xbf417c89170f12) (w 0x1b1425488f105be 0x39a425384ad0d92 0x102448b44a99066 0x12a625488c291e3)) (q (w 0x241618f83750689 0x10142b681b70bb9 0x12ae25384ab168a 0x154c4a4891705be) (w 0x1b2425487870f02 0x129c73488330d8a 0x153449a44a9895a 0x24e65ea8ac0926b)))) (q (q (q (w 0x131c372839b11b6 0x19bc33687610b4a 0x209449a85730fb6 0x30ec3ce87a91822) (w 0x32a42438c4b0776 0x101465d83ff151a 0x11c423484ab168a 0x21bc16f849d08de)) (q (w 0x245c35985c30952 0x1e044a487310f0e 0x1b2417c88a90d8a 0x39a425384ad1066) (w 0xb7c63844699186 0x11a449e886f11e2 0x39a441986c50d92 0x11a625484ad094e))) (q (q (w 0x1042237c1050a31 0x11c6111823709ae 0x140a24ecda11009 0x264a253c4d301ea) (w 0xbd440544a983de 0x32c068897e85eb 0x1cb41938adc8957 0x16961da83fe895b)) (q (w 0x30d401e855f17ed 0x10e42a18a291382 0xdaa359c5fb0dfe 0x20ce0828825864e) (w 0x11fe2e5847f0b99 0x114a437c42509fd 0x2b52454c65d097a 0x5d2461c2110dae)))))) (q (q (q (q (q (w 0x25aa46dc58109b2 0x1d245f148f18a86 0x29c14949178bf2 0xd428049358142) (w 0x10e4550493d89fa 0x83446b49418cc2 0x108c25b845c928b 0x2a1c291404f809e)) (q (w 0x1542118dc8896f 0x17cc3498a6e8847 0x25e623489789293 0x26ba044c4690111) (w 0x11a44de497f88d2 0xbce23482f2935f 0x282a4dec4691645 0x11a43cd4a0b88d2))) (q (q (w 0x28ee2348a3a8f37 0x29022e9c4690ba5 0x11a452e4a4188d2 0x2a862348b4e94bb) (w 0xf72506c4691419 0x11a400c43dd88d2 0x2b562348c188033 0xbaa56ec469176d)) (q (w 0x11a45fa42eb88d2 0x5e234801695ef 0x2a92007c469001d 0x11a45f74aa588d2) (w 0x2d3e2348d289647 0x375a54bc469152d 0x11a41984bb788d2 0x2f562348dae8663)))) (q (q (q (w 0xdb25f1c4691b59 0x11a4700436d88d2 0x2fd62348e4297df 0x1eea502c4691409) (w 0x11a472b47bb88d2 0x306626988f088d3 0x17cc4d14d298b0e 0x1a0c71f49a38452)) (q (w 0x36b637c82290c36 0x16a26d7c6830c35 0x226a6e4c5cf0ab2 0x103427e4dd78ba2) (w 0x1b4436b8d4e9c03 0x383635486429c13 0x390e4af871f11ed 0x36ba72bc1730ad5))) (q (q (w 0xaf46a44daf840e 0x398e1d984009cbf 0x253a732c19b0285 0xd9270dc8ab1c36) (w 0x3545a34e67807e 0x399e01e8e669cd3 0x386a4efc97913bd 0x1ab40444e1b9bfa)) (q (w 0x1de43bb85bb1cd7 0x1042924e6f9542 0x2f7c4b24e71807a 0x270461a855f12d6) (w 0x251c368870d09a6 0x2b7c21c896115da 0x39d6387871312b6 0x41473a8ba512a5))))) (q (q (q (q (w 0x2bb43868439169e 0x2fc4389895b15be 0x248c4b081c30266 0x1b5c5b94ba58e1e) (w 0x2fc66fe895296e7 0x1c3c389895b0a86 0x2e963878961174a 0x2c2a73acbd112a5)) (q (w 0x150470483370e0e 0x1c4c4ad86d709a6 0x22d473a870f174a 0xccc1c3870f0dae) (w 0x267c4ab4b0b8266 0x39f61ab8336974b 0x19642f9898514dd 0x3245974e7f8da2))) (q (q (w 0x3a0e47885030ada 0x39fc4ac84d30a86 0x1c1c3898711084a 0x3a2619387049d0b) (w 0x11642298e411c09 0x109432c85430872 0x3a22720c4d30e0e 0x1a0c57a4e898e8e)) (q (w 0xcdc71f8e8b840e 0x3a3621384fe9c7f 0x2f7e49b8bdf12ad 0x2f7c26985431c11) (w 0x3382747c7130da2 0x19745924ce18cba 0x1bac6708bde9d23 0x2f7e38986d11d1e)))) (q (q (q (w 0xd5c4a18d4b12c5 0x2f7c5854e8f8666 0x2f7e36887111d1e 0x2572747c1050285) (w 0x1b5c5ef8e93933e 0x1c1c71f4bdf9d0a 0x38fe38888b30dae 0x3a566a58d891bdd)) (q (w 0x3a5e19c80d10196 0x229c4578e3f1162 0x2f7e36886d717be 0x25444a584391685) (w 0x2f7c58586d717a2 0x2f7c70d87130e22 0x386c5e8894c9c37 0x1b125efc6d717be))) (q (q (w 0x392a70dc6a90cba 0x38fe5598b510056 0x27dc01480bd01fd 0x134c2d88d290a06) (w 0x11742298e3f0876 0x1c1c21284bd0cc6 0x2542014c94b0a9a 0xa45d24e3f8d52)) (q (w 0x1c4c3c083330dae 0x151c69a85da8053 0x1e0425e80290b62 0x1ba470440298da2) (w 0x267c4a74e4b9afa 0x2c2c09980289d33 0x176a014ce6917be 0x293274dc4bb0b0a)))))))) (q (q (q (q (q (q (q (w 0x3a6c6224a4d864e 0x1dec3a187451542 0x39c43c086a91afa 0x22cc38684d30a82) (w 0x16c438a889f0e22 0x2c2c3898029115a 0x1aa46be4b0b97be 0x2c2c5e888aa97bf)) (q (w 0x2d32014c6d70052 0x98a183c3070982 0x1e0c21c86a90cba 0x10ac34b861c84c7) (w 0x3a6e2fb87049617 0x2dcc4d880c91d19 0x30d44b286470b06 0x10e4720865d15f6))) (q (q (w 0x2bb438686b30a86 0x256c269813315be 0x1ace38788990e26 0x1b5c19b8e8b0ea1) (w 0x1acc4a949b18da2 0x1abc50c46b38e1e 0x64007883496e7 0x1aa450c4c35802e)) (q (w 0xc1c7374e418f06 0x150c47886631ce2 0x1e0c3bc85b709a6 0xe94466430787c2) (w 0x5c00c840c91e3 0x10bc21584791d17 0x23ec18389588857 0x1c44014870d1cfe)))) (q (q (q (w 0xc1e35987150e26 0xa274ece411709 0x39040144e9f84c6 0x1acc38a80291bd2) (w 0x1c4419986d71cfa 0x39044794307860e 0x1c44014830712a2 0x29c2183c6b30e2a)) (q (w 0x1ba44ce8a250192 0x39fc4878a718df6 0x1d0c3a387110856 0xc1e35983070e8a) (w 0x37a638986d71749 0x1b5c4cf4e9f9d3e 0xc1c74f86b29d43 0x1acc75089628d67))) (q (q (w 0xcda183c711060e 0xc1c66e46b3924e 0x9c2183ce690052 0x20da138c0d50daa) (w 0x1b5600780170032 0xf8450c8db70d5e 0x1c443868b8512b2 0xdba66ec7850e26)) (q (w 0x224519812d0c72 0x123625d848d0912 0x10e42a384151151 0x254c06a853d15ca) (w 0x22a674e89588c73 0x6b2572c5470bc5 0x34a44ad41ad8a82 0x1c3c44c870f0e26))))) (q (q (q (q (w 0xc1c38786d71cea 0x16142a68a469d3b 0x2f642c283309d3f 0x25fc0618be919f2) (w 0xf941ed83e3025e 0x1c1c3c28a5907c2 0x15042d889f71ce2 0xcc626c856a8187)) (q (w 0x22a21edc4b30bb5 0x1c4c388878514b2 0x23cc26980c29153 0xc1c4548e9c8187) (w 0x266404448a98052 0x2e1442285b112fe 0x22a41f083e507c6 0xa41838e9d0f0a))) (q (q (w 0x16144a548a98e2a 0x30a66ec71319ba 0x163466e8a5907c2 0x4cc199870d1152) (w 0xc1c74e878507f6 0x2be2061c7150052 0x1d0c36a86e90df2 0x1c4c74e80c30e8a)) (q (w 0x15042158d229153 0x12344bf85e099bb 0x23cc48986b1176a 0x1e142d8877b12a2) (w 0x2674487448d99ba 0x123406a86a919bb 0x1c54388870f0e1a 0x1d0c3a386e90dfa)))) (q (q (q (w 0x16c43bd80c30e8a 0xc1c74e87851152 0x2f8c281448d8052 0x161c2a0842b1d47) (w 0x16244474ea58b0a 0x12342c68ea51226 0xfec09983331152 0x1bec37483070052)) (q (w 0x3a7406187450e86 0x23cc2c685e0891b 0x2244bf81ad0976 0xf8c5c28845186e) (w 0x12343b883e107ca 0x1c5406187430e8a 0xa41fd8e9d0f0a 0x30b427f40c3860e))) (q (q (w 0x1b5c19d86d30192 0x256c2a086550422 0xc1a0d6c70f0e26 0x19541088adf0c72) (w 0x1c4c4ad80c312ca 0x161c44c433b8e1e 0x1c3c4b2833b035a 0x2dca0d6c0c3060e)) (q (w 0x38d42f2433b8e86 0x1e142a083da87cb 0x77474f43db8b62 0x256419d86d51122) (w 0x1e143868db7170a 0x2f8a246c7130e22 0x2fa460281dd07b6 0x123452c85410e86)))))) (q (q (q (q (q (w 0x1c346db81330666 0x230c4a543db8f0a 0x38b225dc71312ae 0xf6c25d86398b62) (w 0xa40d687850186 0x1d1c66e86d3860e 0xf6c3c284bb14b2 0xc1c06181ad0e22)) (q (w 0x1b4c4a840c38052 0x1c441ed80c301aa 0x30e0148307035a 0x16c44bf89991481) (w 0xf8c38a8b85108a 0x6b43c280c307c2 0x252a061c029060e 0x27021edc713091a))) (q (q (w 0x2fbc0078017081e 0x38fc246c5850a82 0x16c452c877b0e86 0x1e143868db707b6) (w 0xf6e1fd858d0e22 0x12343a186af0ee9 0x23ec47985b10afe 0x16341ed83e1170a)) (q (w 0x1e1406187110e2a 0xfec3868307035a 0x9c445740c38052 0x122436541ad8186) (w 0x31141798a710922 0x1d142dd8bb51142 0xcec3bd86fd0e8e 0x22ac3c186a91c82)))) (q (q (q (w 0x22b438888b3035a 0x1c5444f83e10e26 0x1c3c06188b50052 0x6b43c28638835b) (w 0x22cc456889f07c2 0x22d438887130e2a 0xa638780290186 0xaaa061c32b1b61)) (q (w 0x187c16b842b0e96 0x36b42078a11040a 0x1c14321867d0256 0x344c32d8ab10186) (w 0x1c1c576802904b6 0x134c3868adf0be6 0x6b6387871312b6 0x30c0d68e6306dd))) (q (q (w 0x344c49181c31562 0xa4576825b0cb6 0x1c3c56f85f30e1a 0x3a5a0d6c70f17e2) (w 0x25944a386d10dae 0x1c3c4b0870f035a 0x2b7c389895b0f76 0xa4387885b15da)) (q (w 0x9c6215861e835b 0x5b4183c2570111 0x4ac063808b06de 0x1bbc213840d05ca) (w 0x140427f81ed0fd6 0x15b42b889911642 0x36ac1d982bd090e 0x10043a887531bde))))) (q (q (q (q (w 0x9a4368870d18e2 0xcee2a184d30386 0xf6e3a186a70efd 0x344a25dc6710721) (w 0xdba31cc25b0186 0x1c1233ec3eb064e 0x196c2f98ab10c72 0x140421f85048da7)) (q (w 0x160c2c586d49153 0x190c37586ff1152 0x1aa40648d830c8a 0x96c4488b470cbe) (w 0x6b4014870d170a 0x108c00748c38e26 0x1db438085fb18c6 0x147c3238c090b6e))) (q (q (w 0x10e433086491ce2 0x134c2a1894115f6 0x230c386897f84b6 0xa9a5b9c1ad0052) (w 0x2f643458bfb065e 0x1d1472b42a78e86 0x38f4280842b0a36 0x95445282a71c42)) (q (w 0x268c5db85930c86 0x197c26985f31686 0x3a5447c87070d52 0x2d1c06480d10196) (w 0x2dcc47b88ef1106 0xa4368870d1186 0x3a0a153c715035a 0x1c1c2698543084a)))) (q (q (q (w 0x344065833a8a37 0x39c44b18b470192 0xa438685430a36 0x134c4a1871511f6) (w 0xcee389871112b2 0x225a2c9c74317b1 0x1c44153895f0676 0x196c2f98e0c8677)) (q (w 0x246c4bf88ea9187 0x1c4c38a833b1242 0x6b4014870d0e22 0x191c6ed80c28677) (w 0x1d424bfc70104b6 0x1b4436b83371b5e 0x1c4438989589347 0x23c647888969687))) (q (q (w 0xa9e19d82a70e22 0x23ca0cbc19718b1 0xcee38a82a71cd2 0x32c74a88c3129d) (w 0x39a44998b4701a2 0xa4368870d04b6 0xcee19d82a7035a 0xa9c19d8e6912a1)) (q (w 0x1aa432442a78e22 0x255447b825b0677 0x6b401482a712be 0x6b638a87130e22) (w 0x17ec6ff858517ed 0x2a2c3238aab0bf2 0x150442d86610872 0xa412d81ad0e1a))))))) (q (q (q (q (q (q (w 0x39d4387871312b6 0x222153c70f0dae 0x12f46bd898114fa 0x2a2e5e48d7c9187) (w 0x190c37c87811185 0x1aa4330870d1b2a 0x197c35486449187 0x12362bf848c968f)) (q (w 0xa412d88c30359 0x213c32142a7854e 0x197c545484f8c96 0x134c31f8e4a9187) (w 0x16c438685411382 0x1aa44614a8b970a 0x1c345c28a8b1187 0xa9c57681ad0052))) (q (q (w 0x1c545e888f29517 0xa9e36b82a71516 0x2d32545cbd112a1 0x12f455285db0afe) (w 0x148c09687810cd2 0x1c342a084d31ce2 0x2b7c5a185b10052 0x1c4438a88fb035a)) (q (w 0xa9c3888a8b054e 0x19b466740298dae 0x2834019828a835b 0xa9e0288db302c2) (w 0x25fc69d8a0d02b5 0xdec12d836506d6 0x7540b24a8b80a2 0x2f2602c808896e7)))) (q (q (q (w 0x2dca5f1c1bd1b79 0x2f642154b7380b2 0x2fbe04081e897d3 0x28ea51ac2531469) (w 0x2ee25f8cde11542 0x191a616c0891542 0x1d142154c5984be 0x1b1405386c699bb)) (q (w 0xbfc0ea89b29a77 0x12f40f085e29367 0x16c429186fb1cde 0x213a6d6c1250a92) (w 0x22438086b18d62 0x36be12d837b17e2 0x338a4bbcaa512ed 0x3c5ea4db18da2))) (q (q (w 0x2fee1508bfa97ab 0x3c00b80191045 0x376e05787b29b7b 0x21aa710c1d50111) (w 0x3ac6424e2d802e 0x1d142db8774990b 0x35ce32f8d729c6b 0x22204dc09b0319)) (q (w 0x24b20e7c1df039e 0x1dfa0efc42f046a 0xa4a71ec7450b6e 0x2e4a1b6c25b06da) (w 0x4845174b938e86 0x392e37d89f69c7f 0x395e1bd825b06c9 0x2d3c734c0c306d5))))) (q (q (q (q (w 0x344e7348d129cdf 0x2bbc1b583291029 0x268e38389a29cd3 0x1c3c4d18db112a5) (w 0x344a4d1c6570be6 0x344e1bd825b1516 0x1c3c32b89a31949 0x329636b83369347)) (q (w 0x39ba738cea112c9 0x39c2737c65f1516 0x39a24d1c70f1346 0xdec12d865f1516) (w 0x22d2734c12510b6 0x2bb43868e691346 0x1c4c4ad802910f6 0x195c5f249a38e1e))) (q (q (w 0x1c4c43989a30d52 0x3292576c5f30052 0xa45768ba99752 0x39fc4a54aed84d2) (w 0x134c7044e698e26 0x1bb454a4e098e0e 0x39a470488f31362 0x25524d8caed0e2a)) (q (w 0x572704c7131b62 0x13c0074e6983aa 0x97c2dd84110112 0x302426c803f04c2) (w 0x2bec32c8ac51722 0x13e0928439152a 0x26c47048aed1346 0x2bee6d888f684c3)))) (q (q (q (w 0x9864d8871504c2 0x34c474849b19bd2 0x2bc25d890c9a63 0x24fc3d9839f1002) (w 0x83c10485710af2 0x1d443a982110ba2 0x1b4436b8339066e 0x1b5c74c44bb8052)) (q (w 0x1b5c25d86b28ba3 0x12ee36b8e9304d2 0x12ea6f4c99f11f1 0x339c698426184c2) (w 0x2bb44d187131b62 0x98457d82611362 0x37c53b42618e2a 0x10a4221840f023a))) (q (q (w 0x302434787ab0c3a 0x2f3a25dc6590d5e 0x162436a46af83b2 0x1c4c25d86af0b02) (w 0x329410388c7170a 0x2e9438988911346 0x2f7a25dc7130dae 0x494357c9f70df6)) (q (w 0x1eae4d184bb0b62 0x302441e8421186d 0x10e432c8aab0a3e 0x2aac5fa49b18b62) (w 0x26c621c8d811362 0x29de3a187450031 0x9a43d589b11171 0x268c57682610976)))))) (q (q (q (q (q (w 0x37a225dc70d0e2a 0x1c5436b84bb0f56 0x252a130c26115da 0xa44398e090aa2) (w 0x21cc2a982610e26 0x12ee13087130052 0x1eae13480291751 0x26c6014854b10e9)) (q (w 0x17cc25d8ce11345 0x15146d885d095db 0x98457689b10f56 0xe7c45e45d18976) (w 0x17424d8c8ff0f57 0x98613084bb0a8e 0x12ee00780191c59 0x28b22e8c0af17c5))) (q (q (w 0x2b5e02e866115ae 0x18e2027c54b009d 0x2a2a31cc25b1572 0x2224545c0090cbe) (w 0x30dc2db8aa895db 0x2c74604845b0912 0x152c21c805d0cc2 0x36bc02b89769553)) (q (w 0x1c3472b8e670242 0x984456837b1346 0x2bee014871310e6 0x2bec1f58ad71211) (w 0x22b401488731346 0x2a5256bc71304c2 0x217c6d888ab09a6 0x98445782610052)))) (q (q (q (w 0xcec4d14afb95ae 0xcee57d825b15ae 0x2e144328aa9113d 0x1c54014870d0676) (w 0x1aba19dc2611346 0x22b409285b10a92 0x268c389802910be 0x230a357c33b04c2)) (q (w 0xcec3578ad704b6 0x222357c70d1346 0x1dec37d82d9155e 0x1e045ef88c31302) (w 0x15242d886a90cbe 0x2e14432889f108a 0x268c130833b0d5e 0x98638a80290e1a))) (q (q (w 0x1b447428ce312a1 0x22cc73e82610e22 0x1c4413083330dae 0x30c51e88348677) (w 0x1744f8816101e6 0xdec09285451b4e 0x1abc6d889508d5f 0x21e438a88fb0676)) (q (w 0x9843868b430052 0x1e046d6433b8e22 0x4942d885210082 0x2d0c2a4871511f6) (w 0x2b7c386802910f2 0x984388833b12be 0xa472688e68053 0xac01b845684c3))))) (q (q (q (q (w 0x1b462fd8c588677 0x136c09584b7018d 0x326c5e644b78656 0x5640ea8a0a8daf) (w 0xc9c08e8a6882b3 0x268e26a81749187 0x28f606f80eb10a1 0x29a606f80eb106d)) (q (w 0x2aa671588030ec1 0x25da557cbdd1155 0x36d256bc1af02aa 0x39243d44adf8e56) (w 0x2bee0e2820f0412 0x17425d2c0ef1479 0x26741c683ff041e 0x1cf41dd8c8f131e))) (q (q (w 0x2ea64998907061e 0x237a5e6cc391159 0x30e445d4bcf9872 0x2ea44554bdf918e) (w 0x323c2e38b2c9753 0x30e44424be38776 0x19b44014c599122 0x30a264dc5710af2)) (q (w 0x166c6934c298942 0x45405b8338994b 0xf1468540b79a72 0x2a3464d8dec99c3) (w 0x22ac2cd8cbb168a 0xcda64dcbdd1296 0x12760678485093a 0x29d43ab87330e6a)))) (q (q (q (w 0x15dc6718b2f1696 0x326c4a388b512a6 0x14ac2a8854b0c4a 0xf1469286e49937) (w 0x1ce464e8a4f0ce6 0x11fc2b787da8ce7 0x32ec6144d0b8b96 0x19cc68581bd038a)) (q (w 0x10dc3fd87ff0f86 0x166c2638ca518f2 0x239c44e88df11ba 0x152c2a88c9b11b2) (w 0x189429583470266 0x33c6d0882c8ce7 0x1ce419c83370d42 0x654625876714fe))) (q (q (w 0x242a64dccbb078a 0x34c64648d25873e 0x34c26c0c39f1191 0x1f3417183ff0776) (w 0x24ec31281331936 0x2dc5a44c9b9976 0xf1461d8c290f7e 0x326c202840105c6)) (q (w 0xd1c099854b12aa 0x22bc65d893b0c4a 0x2584449852b11c2 0xffc04987cc9937) (w 0x326c2a8894c9b5b 0x5ac05d46738ce6 0x5460a881588177 0x19cc48e8bdd1245)))))))))) (q (q (q (q (q (w 0x83c10487b282d7 0x1b8c2678339066e 0x1eb43988e2a9937 0x24626d7c0b70f82) (w 0x19cc0b58db58aa2 0x20946f08ad682d7 0xdec12d872b064e 0xffc1858ae08ce7)) (q (w 0xa4c10382df066e 0x1cac02e8661145a 0x376a56bc37b04b6 0x1c044274ddb8046) (w 0x1d841d9869b06ce 0x166c12d872b149e 0xedc3ee82989bd3 0x1b941c683910bd6))) (q (q (w 0x1f7656b816a8bd7 0x234c36d8b5b1049 0x237c2cd8c391bd2 0x2b7c54588389c13) (w 0x96c395812515de 0x3ac41c4a8b86f6 0x239c5458e089c5b 0x96c395852b0fba)) (q (w 0x2382545c16b06f6 0x2bb23eeca8b0fba 0x1cac0928aef15be 0x5aa545c37b04b6) (w 0x1cf46f446738ce6 0x2a2c48d867311fe 0x2474491816b06f6 0x20cc47f416b8fba)))) (q (q (q (w 0x37a436d873d0a2a 0x246c2cd825b0e56 0x1f7639887628ce7 0x254c1ce8bbd1221) (w 0x391c671894a9067 0x41463c4a8b8e62 0xda45c18909120e 0xe7454583b30776)) (q (w 0x15441ba831f0e56 0x20ca545c16b0a96 0x32840b58a8b0aa2 0x2f7448c483382d6) (w 0x248c2a8891d1517 0x20ba419c83315db 0x21fa577c0e101e2 0x2f744474e098736))) (q (q (w 0x151441988931c93 0x31e2726c8331132 0x223c4488e718b36 0x5ac7048c589ceb) (w 0x20cc44c8e4d1066 0x20cc44388331126 0x20ce16e884e82d7 0x34e40e287bf1875)) (q (w 0x166c50a8c790b96 0x2f22726cc99078a 0xb8c3c64bc98076 0x39f6201847f0b9a) (w 0x1eb462d87c11a71 0x1c5c57d47c19a42 0x263c1e78c8f133a 0x252c4ac89090e7a))))) (q (q (q (w 0x1f0257dc8df126e 0x2282690c1bd038a 0x128473e4bcd979a 0x1ce439d869f1a42) (w 0x131c2cd8a4f0ece 0x30e44694d218942 0xeec04983fe9cfb 0x323c629818f0f9a)) (q (w 0x1f3273fc73d061e 0x3a1613c8e83811a 0x24ec0998e7f1a61 0x224c4b088e1115e) (w 0x3a4e31586e49a63 0xe7c4624e95993a 0x2dd424e87569d2f 0x2cbc36e87330e6a))) (w 0x251c4ad8ce30aee 0x49d97ba 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336053757865033769),(3,122604070289470),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(20,974901),(22,1026937276964839561),(38,70124486732194071404748933),(39,9408879935014305194137),(47,756688309946753156),(53,71334740861516989100040349),(61,1824000733125787664),(68,95668115996806),(77,66497450946868960168149137),(91,10256632928501460303895),(93,5719862362221961777611530613981203),(97,109413689352324),(102,127008962420909),(114,9002839869818506813587),(128,954852741670437013),(132,215425142586392244015402713092),(137,3579064714899979952159),(141,959369535638675603),(151,819742003801809042),(152,963857191877664914),(164,69822476669749443752566933),(168,74356944617484283339317401),(172,609132090306431249115688149142),(181,628943363688174656190011351158),(186,8191345281055680061597),(189,8080516166485946712196),(190,1004422574141300882),(192,1004422576154566802),(199,549474892626935839),(203,405371249087438871),(206,136129065524023864165875982707062927982615),(214,4095668132804037279793),(215,9076626847213796245663),(227,23576414872910430543740944),(231,869290396399902854),(239,8707894651364685750405),(256,1035923583283822759),(286,4706083584322330994628697533776004),(290,19608344260406572436241153115774238736),(304,139652339499127),(305,1148544913002471592),(306,1035923583082487970),(307,1035927981531652258),(309,4353724369459785146409),(312,604185469892033728732838142116),(313,468400752277372933),(322,4381418948600595886251992049705010),(338,1058448727910678691),(339,4381473423100591276289134458617989),(361,1076457628526428294),(373,869292046472691846),(377,106114751643782),(378,58337054131051664845045813),(381,391847256133091353),(387,6752269531134546804870),(400,99517815881786),(408,9224371956933029716122),(413,1044949476048150661),(423,34088551759894),(427,8486529193584326156325),(434,855785096552431766),(438,40878466961400845889198586502919028870),(464,1581237),(483,531457195314110505),(487,572022030372134943),(493,1148553160682094782),(494,869299743725060230),(498,633893310309008310702890549396),(508,7084410011900531949695),(518,887298196832829572),(519,109412279795844),(520,950348591616016516),(521,1022406185653944452),(529,70126220906306276716519557),(533,1053968221517553861),(536,1026937276964839556),(538,21878194247),(539,21878325319),(541,15436792007),(546,9076870067985174962342),(563,1824016129241759820),(564,4989935807690343668851409366941830),(565,923326993851793540),(567,5571448186699267104838),(568,8449568168490229342342),(569,986377388634980484),(570,1058434982672908420),(572,128657491853447),(575,436900846807654432),(582,74357571995958167096451285),(588,9003042556543501631629),(590,9371909813096728141865),(595,73752444958323253211209881),(596,193132550214457578549212741636),(597,1842001386934575125),(598,7932955738440927092889),(600,184723389906960),(603,628947897159993720094172807315),(605,1053962173263577112),(616,14647120165776485146642),(622,66195256380948201331654803),(639,990910679573102740),(643,382835107532316680),(647,292185285143130405016711774231),(653,125908511531061),(656,999917878962077846),(659,1013416031379726471),(688,9076793500193768792262),(689,9445881518899032973502),(710,121501739647029),(713,77078097856988695796269234),(722,35738087776304),(723,12913288357932669026334),(724,12913288357382577635358),(734,1008928926708973726),(735,1144037465621479582),(736,1144036915530088606),(744,1360477499630024797376707739736534843281022980),(745,9408852909017017884806),(748,9482567811772752035991),(757,1360506087170721492098789209860645638264537104),(758,30529029805962833669799940),(766,9445881484811621900447),(767,1053968771944571042),(777,3984965149812410720297),(782,1062977070777794724),(785,553993337607725124),(796,74357461333487230077264041),(802,1071984270166769830),(804,1071983719336976550),(825,314456467778512647889927874333080394858560),(829,1144045712898310318),(830,9408947465916823945366),(831,131403183644834),(848,1648378493627318318),(849,1648386740300103726),(855,609136020496094255460308426854),(856,631423777496863933121885970598),(857,1026913084486623282),(872,9076843046385531412643),(873,5071211541165244436777923411108009),(874,1053962173935091798),(875,2474723869777776980333808287367191),(907,572024229798092847),(910,33249297426088779860983830),(928,123314971896097810057486356),(947,69826371108926),(948,396363501016604692),(957,1153061708313116862),(958,62870636635070971071570060),(965,3689528979070252105732),(966,3911115112128344326160),(967,216056316706820),(968,102266728611898),(969,3320567072149536391172),(970,220454363217924),(971,1806001730732277836),(972,1783468336479453200),(973,97318390186118),(974,1842015131635269648),(977,3252489),(978,3350793),(979,1751943139087859728),(980,1765453937969971216),(981,105565666910272),(982,1805986334616305680),(983,3186987),(984,193134666092914339429807702032),(985,3099206139966084235268),(986,3252501),(988,3350805),(989,8523364142088851890310),(991,3252503),(992,1416264753654451832707669573288332955171872784),(993,3350807),(994,3219739),(996,572010484828954679),(997,3350811),(998,29017097570010325697363984),(999,2498849),(1001,3252517),(1003,3252519),(1004,3350823),(1005,1769972933713313868),(1006,69826908110910),(1007,262470490856736075694012063762),(1009,2877912777171883245584),(1011,1013431976714305689),(1013,3350833),(1017,89070240825423),(1018,3099395315890317836292),(1019,3252549),(1020,3689691126249023488004),(1022,3252551),(1024,4021867644610805350476),(1025,4095654622005155168302),(1026,1783483732595425356),(1027,32040076413534074370113612),(1028,94568872820868),(1029,6494033124647932264501),(1030,633895425781582594437131182121),(1033,756693807639068712),(1034,1144003375592931454),(1036,73752924623208766164541603),(1041,1026909785281298532),(1042,9076640358562769715350),(1047,89070912028804),(1049,609136323133382036737288904870),(1050,1035916984536039526),(1051,963859390498111574),(1052,810737003167514676),(1054,1062977070777917636),(1061,126456052408487),(1063,74357719596934553090203814),(1064,954852191243370580),(1077,729666712316706840),(1079,1031445275444158612),(1092,864780198695960640),(1094,128657491853468),(1106,819744202422255670),(1108,9003002017000365547668),(1119,423386199433338905),(1121,64382199801007624665858195),(1131,2211045117290069390397512467234820),(1133,8302034752697527656605),(1142,4949452701291341407418559786696836),(1144,15436619878),(1152,1053966022695403578),(1154,9002835366218879410324),(1161,1053962173800874068),(1163,129208119943341),(1170,531458844581601302),(1171,1026913084486623269),(1172,990909029164671124),(1173,1130522268021588116),(1174,8707894651364685938852),(1175,4501537034272000925731),(1176,62870636635070970534658181),(1178,8560230603689764896913),(1180,14647097629634191499289),(1182,9003002018649834406021),(1184,1103508916728684713),(1186,18112881628078557489898242562666414084),(1188,1044962122512638125),(1204,1008923976489705526),(1205,1031445275444158674),(1206,123159665344601),(1207,123159664853081),(1208,3468384250457521315862),(1209,3579060208551909056537),(1210,4058752127206357917737),(1211,69822255308815611099938950),(1212,1013405584475791494),(1213,2877912777171883270174),(1214,884795),(1215,609136625549169268745078964393),(1216,9445804950009054306449),(1217,11878801470),(1218,1941626),(1219,32039854985043495507607556),(1220,864796144299327633),(1221,3691421716),(1222,77077212341178725563400278),(1223,3959857188),(1224,218255339962372),(1225,23575750736078931398623236),(1226,1053968771944571045),(1227,75566940623001157109170323),(1228,9445746397716004733073),(1229,53330676531225),(1230,3959857172),(1231,55528894382121),(1232,8560118005452541993105),(1233,8191345281055881388189),(1234,4501537039771236974642),(1235,887291046114533458),(1236,11073396786),(1237,463904850171019305),(1238,9445804936811626053724),(1239,1013405584475758726),(1240,105563652882490),(1241,95118293147793),(1242,1941725),(1243,4058752127205888016406),(1244,23575750763100529028571140),(1245,604186980938614244832480403494),(1246,628947897159993720095179522198),(1247,9003002018649833939091),(1248,9076798002144061595846),(1249,531458844581601318),(1250,35667370430758769427669033),(1251,1004372544080232558),(1252,4685909894469522219040),(1253,9076870067985375895718),(1254,9076770979996407218326),(1255,69823350890544),(1256,73752777004220180550033565),(1257,73753035317186206864400548),(1258,609131183648982553635815882898),(1259,32039854985043496313012240),(1260,4686022498754260066359),(1261,1031423831812915353),(1262,128105185050676),(1263,633902377437140877204492886150),(1264,837758600931737658),(1265,7859114700806403817619),(1266,567045152502920110435027959940),(1267,954858789118541908),(1268,9003033546046450606276),(1269,1044958823105216648),(1270,1026920232185536612),(1271,58337054131054968682258568),(1272,7859141721854412218504),(1273,11879653440),(1274,1112518865903722660),(1275,9408839395470833500310),(1276,1062977070509334704),(1277,125909182455981),(1278,391859901389021204),(1279,97926681129459606987374596),(1280,70126110225840184721735812),(1281,9003002020299303198868),(1282,869292046204256390),(1283,8560158545546373832840),(1284,869295345141883030),(1285,74355727132375418508853392),(1286,105015240040582),(1287,7010591510957722460310),(1288,74357461333478982599090322),(1289,30240126828564),(1290,50583374045204),(1291,70125667260751747770007684),(1292,9445881521099196866743),(1293,56631627382820),(1294,9076626847213192241302),(1295,70124191579785292424700040),(1296,1044961022799683748),(1297,436895896656183316),(1298,753723),(1299,9002984002600916123795),(1300,1040450275608510614),(1301,1148520721598988442),(1302,70126220757662197494259848),(1303,9408668240540568117398),(1304,8560118012050081652872),(1305,9003074085041173471428),(1306,70126146975197199200444552),(1307,68010010282037534277214361),(1308,1031425481348817032),(1309,609123930057148854766536884358),(1310,7822149156714415562836),(1311,8560118009301034098824),(1312,1148524020670529670),(1313,828759099802149000),(1314,1153045214430232729),(1315,9445746396616225038496),(1316,1022438076189417620),(1317,6899911046515867852950),(1318,9408947465916891193494),(1319,572024229395619902),(1320,68010047053911997807755400),(1321,436897548071370772),(1322,9445881507353757991062),(1323,9371810715761507786807),(1324,9445881521098324631742),(1325,75565981279679744934830142),(1326,1148522920890466438),(1327,9408708773487305965718),(1328,73752924434039987816964244),(1329,549474892626976794),(1330,9003078578194030895252),(1331,9003074085041038721187),(1332,7895936133009253769302),(1333,32439150084116),(1334,1044961021926940841),(1335,1062977070778040533),(1336,1130520617612173365),(1337,106115020029976),(1338,753715),(1339,140204578537635),(1340,69822948237334),(1341,725165861937872960),(1342,9445881511201578803369),(1343,69825297104947),(1344,571991241496346666),(1345,396363501016621076),(1346,4353854988144777797654),(1347,139653010940059),(1348,499958389490360388),(1349,954868682642432064),(1350,1040492),(1351,218256615301124),(1352,25993897523213369436422148),(1353,59380540940324),(1354,1040449725516931225),(1355,77380661420840771300737158),(1356,9445881511203122495678),(1357,77078097843478997297979561),(1358,1044952224827121797),(1359,9002984002601855688837),(1360,1148522920622030982),(1361,1099007517265797316),(1362,97318121750662),(1363,10805059646),(1364,314473646569893875051563532364),(1365,9076811514592278274246),(1366,414379000178352148),(1367,954855488502898728),(1368,8560320698775009304709),(1369,127008962683044),(1370,73752924596188818204934349),(1371,1004400035360940166),(1372,1031425481080356997),(1373,311984466314865314643757482000),(1374,311984466277949306299178270736),(1375,9445602264932320223377),(1376,46732801245209),(1377,59380608049188),(1378,127008962699430),(1379,74356870835014338048475289),(1380,9003056068993060470917),(1381,119859250946199),(1382,6161744002556537618502),(1383,9076653869361651851427),(1384,1153051260939010217),(1385,455615133428830169469295992983),(1386,609137229680181815514833797252),(1387,8523220013704622383157),(1388,3247009808025748152345),(1389,73753182900152593737392292),(1390,6899906537418279641241),(1391,1040432681274597526),(1392,9076626847213796245567),(1393,7932955736791659724953),(1394,9445746397715669581984),(1395,463901001746030614),(1396,29319956425911907836411924),(1397,7969961829224420925593),(1398,9371954915070880981056),(1399,815240603466145941),(1400,1144013821423296638),(1401,463906499706937385),(1402,1099008066954502308),(1403,64382199801014222205427859),(1404,134155788370125),(1405,313095338716482036961020994146292204052521),(1406,74357461157846844609806505),(1407,531460494117494822),(1408,2988723862496411369488),(1409,55529297059881),(1410,9371783728251154112553),(1411,4353927054535982620742),(1412,74356833937021490886369432),(1413,8560320691627646886052),(1414,414379549934395417),(1415,67077457846357),(1416,454893802491289620),(1417,193135270555792614949463916548),(1418,3691421732),(1419,553993337607725076),(1420,436897548071485460),(1421,31133492715770148257153028),(1422,70126220906306276112539801),(1423,1013427027301343380),(1424,1837526928123871308),(1425,631421359829687627806932320390),(1426,1148545463832297670),(1427,1103512766093500614),(1428,8560118009301034123417),(1429,213857293451268),(1430,69826907979838),(1431,6174449684),(1432,101166412513425),(1433,134705677983913),(1434,1040434329870999715),(1435,9076770979996205498463),(1436,4990007617582793217391287194861591),(1437,50583239565337),(1438,77078134754982088820949046),(1439,837765198806908986),(1440,9445602264933326987424),(1441,15436791927),(1442,1040476),(1443,1148544911861424294),(1444,4353827965997123420182),(1445,50583441154116),(1446,77379812740001847326671024),(1447,5152341173534668555019712390946966),(1448,1153061707843240112),(1449,8188026965),(1450,792721505616273548),(1451,9408938480160462266546),(1452,1044956624082018502),(1453,5571448186699267104850),(1454,1076465322825826422),(1455,7896044202903877705786),(1456,9999654948),(1457,139650930270334),(1458,1062975419295539364),(1459,1810559),(1460,1148548761762881719),(1461,12886433856),(1462,12885426234),(1463,12885655616),(1464,14832631872),(1465,7969822188495894118545),(1466,50583374045252),(1467,11073413173),(1468,123155503587413),(1469,55529028624425),(1470,9445881512850846253229),(1471,74356870862036485904154771),(1472,139650930155646),(1473,9371954913421210411066),(1474,14362787959),(1475,123709823656089),(1476,463904850171043881),(1477,292185285143130409415026720791),(1478,8449577154240550608935),(1479,7969822190145161560087),(1480,1040453574210543766),(1481,9445881518899972595902),(1482,1044961020786090153),(1483,29620711947609596695445539),(1484,9408902454662783312048),(1485,1044961020786090148),(1486,539807145985594446414204797064),(1487,9113493306615820222627),(1488,46732935602201),(1489,20272937941219549022894557490112086034),(1490,729669461565677652),(1491,1153052361323290800),(1492,524942797906291336064889528373),(1493,1153061708850094270),(1494,7969822195093433688212),(1495,1810491),(1496,8191327264457341984921),(1497,46733204037657),(1498,855784546460819582),(1499,8560320691625230835845),(1500,7932955736791659724959),(1501,1153061707440685271),(1502,6510256187),(1503,48933972172853),(1504,698235057715132394369278263314),(1505,864793387331919892),(1506,7084328933355961098260),(1507,486445941139087396),(1508,95668116070537),(1509,8449410519962276364451),(1510,64684394294852643696681000),(1511,64684172749259679637921844),(1512,46732801359897),(1513,1112518865702125732),(1514,631420150498008126055739801686),(1515,986391134744920196),(1516,75566940582470409327886514),(1517,25993159635432724009992196),(1518,8523620437),(1519,7896044227644902613057),(1520,35666780062882019517325337),(1521,4686004472810811433019),(1522,1071984270166999255),(1523,8264871011734195830873),(1524,619044377030187124733630783666),(1525,50583441154068),(1526,4353927054535982620710),(1527,8265006132368407511196),(1528,631423775762676315617599103120),(1529,7895936130260004798553),(1530,1067479020399337635),(1531,68614657803417266240544902),(1532,3286111874179291240596150509764612),(1533,9408902456312050704557),(1534,1580806353247780880),(1535,314472436832327435990535225390),(1536,9408902454662380519569),(1537,9408852908468805566609),(1538,1130524467246309524),(1539,1044961020786155693),(1540,1148547113166889158),(1541,69822948237350),(1542,9445881521099733712991),(1543,8560118005452542083217),(1544,1053962173263855674),(1545,128657491853484),(1546,3910916932851065831428),(1547,4095384373588161347588),(1548,125908847091925),(1549,1053962173263904832),(1550,1053962173263806516),(1551,414379549934125075),(1552,3579064689608527872017),(1553,75566940622992358264578211),(1554,463926291654434857),(1555,26643054663),(1556,459406197741830160),(1557,15053020599040051159118),(1558,631414406587574302241830600838),(1559,67707741924607740829220918),(1560,572010484828979259),(1561,1035932928931324066),(1562,1053968771273293926),(1563,1053962173263822902),(1564,572010484829003835),(1565,14610393306415957008400),(1566,40878466961410817424006821977403351122),(1567,9076653868811559428119),(1568,1099008066954502349),(1569,941305654743334944),(1570,1053962173263708200),(1571,4686022498754260115515),(1572,69827176611919),(1573,572024230804463647),(1574,16617135009829952187545621276001435652),(1575,866587045224714681586307809300),(1576,14462679751585358856222),(1577,35738087710761),(1578,35738087587871),(1579,35738087579673),(1580,7896044218848809590849),(1581,396363501956341780),(1582,1153061708850094302),(1583,4021804587618616844308),(1584,53332220174368),(1585,619044377583409274917980520580),(1586,3246811622151467204613),(1587,396363501889232916),(1588,123157450301536),(1589,3246910701343672049684),(1590,486445941138989091),(1591,9445881521099734106175),(1592,53330676416537),(1593,9076653869361651925015),(1594,40877614983828106290012294208568352850),(1595,1153045214564941984),(1596,51682885672982),(1597,9445746397716005101728),(1598,9003074083391569952837),(1599,1148524020133961878),(1600,531457195313979417),(1601,35667370430758769427603497),(1602,59243748473242993885773957),(1603,1076460377775333538),(1604,9003074083389556687011),(1605,119686534126683053747322905),(1606,53332220223508),(1607,69823350923296),(1608,9445881507354093740192),(1609,564532698138107373520033136656),(1610,51987721358538431929761808),(1611,819754649997312054),(1612,53332488683599),(1613,3210111816827450761240),(1614,572024230268117079),(1615,1157550457016320096),(1616,15033868384),(1617,17047134334),(1618,38387748641263419956830278),(1619,414381199403425860),(1620,35736879570961),(1621,3246847647099859902472),(1622,105565264257088),(1623,12886384704),(1624,14228562004),(1625,4686022498755333808183),(1626,572022030170857531),(1627,69825297129531),(1628,274855635270704175495799619600),(1629,69823350825001),(1630,2877984841913619259417),(1631,972891882009985093),(1632,31435797948646747076198405),(1633,12483731514),(1634,572024229194113079),(1635,2109588495269298967992738181750792),(1636,69825297129527),(1637,7121222423154057019445),(1638,3837386668332997222408),(1639,4095654622005155168305),(1640,73753182891143743202042029),(1641,4501537032622934810643),(1642,12953493583),(1643,815240603533221972),(1644,1581108),(1645,8707908163812835139732),(1646,9408970009756571443397),(1647,8560320693277451124884),(1648,69825498456095),(1649,8188076117),(1650,216057726263300),(1651,1040454672580345942),(1652,887309743919513732),(1653,77380624392205599041650774),(1654,8523368657785120546969),(1655,32039744327098153717481476),(1656,1076430138118160478),(1657,1153061708313116735),(1658,9076622342513851834518),(1659,572022031244574771),(1660,77380661308244186231382176),(1661,3579091736497542848537),(1662,1112512817314111641),(1663,1044958823105200264),(1664,819743653069250706),(1665,571992890495377430),(1666,128654404575399),(1667,454892702778163205),(1668,387348602898497540),(1669,973052910991620420792683708448),(1670,53330676473887),(1671,102266796204086),(1672,9003002018649834152084),(1673,4990047236500454856520821634154630),(1674,8671001134076987064454),(1675,8707908163813372436644),(1676,8707908163812835106949),(1677,119687235224578136406892576),(1678,572024230268092503),(1679,999917878962077719),(1680,11601817866735947878391402132773323092585940713495),(1681,9003002018649968648388),(1682,1008901434823671866),(1683,4353854988144777797702),(1684,1031448024156119197),(1685,1026942225304035460),(1686,609131789255712101706524459157),(1687,1040435979809480854),(1688,76775054497614276644831297),(1689,3099363771450801692690),(1690,1810554),(1691,2832529513955956466673449845479218570885218454),(1692,10256632915856673923093),(1693,1153052362330144913),(1694,53332153114644),(1695,218256615219220),(1696,9003002017000365129797),(1697,314468809833471633321965903888),(1698,8523427207329257005109),(1699,1044961020786090021),(1700,193134666092882810383789850628),(1701,36875964177441127523450905),(1702,218256615178265),(1703,73752444949314399721922610),(1704,53330676359185),(1705,262472608100391528860559532080),(1706,67076719632417),(1707,14610298741271021862988),(1708,1783492529762345038),(1709,794715),(1710,9113790569483148492948),(1711,262470492148165806083165896720),(1712,4353827965996116631574),(1713,193135270740314107678650736649),(1714,436900846605959193),(1715,15772475607),(1716,193135270371347694958948777988),(1717,3579064684110969749512),(1718,4538430527368699109414),(1719,23576451842971867531247632),(1720,29140413898787),(1721,9445804952208480247977),(1722,35667370430758767548620841),(1723,68010194898098708276314153),(1724,436900846807162889),(1725,1153061709118496927),(1726,1148555359906701527),(1727,725127920196173844),(1728,123157852954720),(1729,1108014716520554662),(1730,1031430429688012966),(1731,9408668240540568248489),(1732,14647169687227289714692),(1733,91882088771732427979923472),(1734,468429891147571236),(1735,55531981414441),(1736,4353900032388126613551),(1737,9408852906269715611846),(1738,130857454854279),(1739,7969822189595405746312),(1740,65288746528717261757423752),(1741,572022030170857527),(1742,3579064711051554848799),(1743,8560081976655388672039),(1744,1787958191875989522),(1745,9445881521098995540151),(1746,884787),(1747,968391031162069145),(1748,7859141738347287961736),(1749,876645),(1750,237708063994631476099659579416),(1751,21103887990175073811079007042711773200),(1752,7986749525),(1753,7969822190145161576581),(1754,977386682524008512),(1755,9445881518899301408958),(1756,990909029164490905),(1757,117658147291287),(1758,1053967671761666148),(1759,8560118009301034107025),(1760,8560118009301034107033),(1761,1148555360443310255),(1762,74357461130824696754151574),(1763,544758907139085341769740632196),(1764,7099155351487940967603626408411166),(1765,864791745782644800),(1766,70126146975193350909526149),(1767,1031425481550143621),(1768,1031438677166071941),(1769,9003002016999425630355),(1770,9003033546046249140372),(1771,1026915284315185189),(1772,70124486732196270763475077),(1773,3099219656262927187989),(1774,745557),(1775,77076917049169904617586839),(1776,1107986675685277831),(1777,7785341243557791547526),(1778,604179122256514814108337602694),(1779,75566165760667020611002522),(1780,38385799269561876336406985169624113239),(1781,9445881518900173562039),(1782,69826908110942),(1783,1783492529426800718),(1784,9076870068535265927331),(1785,9076798002144061472947),(1786,9445881513402212679855),(1787,9076640358562769789097),(1788,1144037465621422271),(1789,7859123712404174839860),(1790,53332018634777),(1791,1144042962843959422),(1792,4949452702198146668774452620214404),(1793,9003042551046480740500),(1794,941344691298836612),(1795,73751264213560905203654789),(1796,12550840476),(1797,1044958821762670728),(1798,9408947490659057287334),(1799,47152018080079915230937104),(1800,140204578537530),(1801,1148548759414038623),(1802,74356059205296692592320662),(1803,38387121451959413522022416),(1804,6778789965),(1805,1153061708178972880),(1806,688321261383786147337877004296),(1807,18112881628078557489898240913197645828),(1808,6420192104062886551686),(1809,9003069581441411858596),(1810,8671001163217266835620),(1811,1652863947285708816),(1812,3579064689608527888401),(1813,572024230804963375),(1814,54407639334887458893611060),(1815,1941631),(1816,8707894648066151055508),(1817,1153052362061488304),(1818,9445881518900173824215),(1819,950310104816328724),(1820,3394597273064513642521),(1821,3246847650948486168593),(1822,9408947493956786774206),(1823,9408668240540568117401),(1824,1148555359436677303),(1825,1035951071812313184),(1826,391847256133115929),(1827,69825498636350),(1828,116558702567521),(1829,9408970003158629277846),(1830,21103462054624660501036862920752283672),(1831,1026937274548166740),(1832,995412078766850101),(1833,1787975784867454997),(1834,7248552021),(1835,8523251546599669833878),(1836,74355727132375418844422291),(1837,531454995149824019),(1838,12819243073),(1839,1582183945549855294934464673742852),(1840,4353679326865300561939),(1841,12818325536),(1842,3246910701343672049672),(1843,104465954168967),(1844,65287787225962336526409864),(1845,1148549307223376006),(1846,572013781484757033),(1847,23204081798745632893491867720311469444484234920070),(1848,572010484829167638),(1849,463904850170945558),(1850,7896161312439121223702),(1851,9003060567644013478036),(1852,1787966988774432789),(1853,123616244075262640916799518),(1854,56221692011957276891422772),(1855,314465787076142182838189760536),(1856,8634058123376634077242),(1857,29017097570010325697363977),(1858,17281911249659011843750011313552867352),(1859,4746623650773219385934072639111233),(1860,77078097897519442973647031),(1861,8634058123378244501636),(1862,990910679572709509),(1863,680091924392255496),(1864,140203236540614),(1865,36876591429803774273183794),(1866,2576168112700459921436119235354674),(1867,116560783188052),(1869,75566940623002805772632227),(1873,332154474455812797205619935741225945235608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a663ed87bd016d 0x15e42b885150d3a 0x166c64d8ce1193a 0x252c4998731168a) (w 0x35e413c4e9d92a2 0x20044eb821105c6 0x3a7274fcded0d3a 0x14ac1a381330aa2)) (q (w 0x3a760b5854b093a 0x3a74750c55112a5 0x2da24ec54b093a 0x3a766ac80b78f7e) (w 0x22d45ee85511155 0x2f7446e449d893a 0x15dc7264ea58a8a 0x3a9c2a888dc9d4f))) (q (q (w 0x239c75288df1c8e 0x14ac1a38133093a 0x100417187cc893b 0x12746984ea587fe) (w 0x312c04a81c6893b 0x34c671585cb0b92 0x80224ec49d15d9 0x30cc1b4420185aa)) (q (w 0x100216ac327104a 0x30ce5968aed8b8e 0x4941b483b3168a 0x12741ba831f0e5a) (w 0x22441d388c69c57 0x38ae24e8e2b1d4f 0x15e42b88d5113ad 0x24cc6f68b450d3a)))) (q (q (q (w 0x32ec670855112a2 0x5ac5ee8e2b0b36 0x38ac26f8aae9c57 0x3aae1ce887c9d53) (w 0x22b461c8ead9142 0x3aa445585451d5f 0x1272715ce2b093a 0x2472715ce2b1942)) (q (w 0x221a754ce2b17ba 0x3ace47f8eb1873a 0x38ae7158ea91b69 0x1d4c39b839d1221) (w 0x1274754c5771132 0x38ac7508e2b12c2 0x32d665a890e893b 0x38ae1fb82d10525))) (q (q (w 0xc1e733830706c9 0x234a750cb310111 0xfa47504bcf979e 0x292c750c253141e) (w 0x38860e58e209d6b 0x3ade02b81d502b5 0xffa476c41111d9 0x1cf41c68c8f0ba2)) (q (w 0xcdc011830f0776 0x34122e8c30f0672 0xe4c1cf805108ea 0x72c0b786f102b6) (w 0x399c1b2830706d2 0xc9c1bd8eb7141e 0x71462186c49d73 0x1a7434189d70cd2))))) (q (q (q (q (w 0x1c5c6708a8d0d36 0x2d142bc85711bda 0x2544499859b0e62 0x14ac2a585511296) (w 0x3aee1cf88c69887 0x12740b587891885 0x1a7464e4c4397ba 0x3ae41f480889d7b)) (q (w 0x3bc75b8a4b1186 0x72c04448c386f6 0x3afe75b815b1d73 0x3afa760c05101d6) (w 0x2124760888901be 0xecc507836504ae 0x12741bd805d165a 0x3afe62188871886))) (q (q (w 0x4946da8c791235 0x36d66218ebf020a 0x36d42cd854b1235 0xecc1834c439886) (w 0x38aa6dac1cb165a 0x72c0ac830706c2 0xdec0768eb702b6 0xe744484159863e)) (q (w 0x86c115883686c3 0x3afe61c89069c57 0x1741ce866902b1 0x3b0e076888682b3) (w 0x376a762c0df0035 0xe344ce838b03e2 0x1cf41dd830f131e 0x215409988c31216)))) (q (q (q (w 0x1f5412648c389be 0x3adc75c4ddb8f1e 0x323c4858a4b1126 0xdec02e815b036e) (w 0x21547504eb990aa 0x3b12750c37b1496 0x3a844498ec581d6 0x3ae4064899d1216)) (q (w 0x25742f48d909d73 0xb7c0498dcf0f9a 0x3b1e49d840107fe 0x376a764caa51b9d) (w 0x1b9431883110626 0x1d74764895d0bd2 0x7476383c30ebe 0xa2a3aec85504d2))) (q (q (w 0x2b744644ec7954a 0xd1c099875d0036 0x6a3aec91d06f6 0x193c4ae8a351d92) (w 0xdec3ae88550c9a 0x323c38b8dac9d97 0x3b2c485873d0776 0x168c48e893b0266)) (q (w 0x15444a684c718f2 0x474090815512aa 0x238475c8105024a 0x24740b5895f093a) (w 0x8ac00d4dad9886 0x5644494eb98436 0x566621849d1b5a 0x3ae43348aa50529)))))) (q (q (q (q (q (w 0x56408e812102aa 0xdec62188551b5a 0x95c1454155893a 0x6945f783f682b3) (w 0x72c731830697df 0xdec75b815b036e 0xcec2608a3a9887 0xa4c14a835f06ba)) (q (w 0x48402e837b154a 0x290a6d6c85b0cd2 0x2b3c1d983ff05be 0x4741bd8dad102a) (w 0x290e491805d1886 0x216c3348aa50525 0xba417b80889b5b 0x28fa731c2190516))) (q (q (w 0x36b275cc669154a 0x310c0908a4306c6 0xd8e02e892306f6 0x267440a8eb51221) (w 0x3240a580eb01be 0x216c1bd889906c6 0x5ac24e854b0876 0x20ac351416b82aa)) (q (w 0x1544754895286c7 0x5540b588e712c2 0x1c0c0618aea82ab 0x127664788d282d7) (w 0xf1417180b71875 0x1fdc69c89fe816f 0x1ce461588050f86 0x844107862d0ec2)))) (q (q (q (w 0x12842cd827904ee 0x1f0e2b785750ca6 0x35e43e08ebd13ad 0x2dc2ba856f0f86) (w 0x34841e283c31c9a 0x12842cd8c79098e 0x2f2473440b7994a 0x15be1f483e70112)) (q (w 0x3a7a2bacb6b1785 0x134c2438571166e 0x23043988b450ea2 0x338465d8653118a) (w 0x15c474f47c18e5a 0x2d143a8859b090e 0x194c46088c70e62 0x1f043e1cce11976))) (q (q (w 0x15bc02089bc8f83 0x1f024ffc72d07d2 0x232a3e0c155073e 0x10cc4b586330bd2) (w 0x2734269823f0ada 0x27fc462836f168a 0x3aec193872d073e 0x194c5ee87c10a66)) (q (w 0x14cc44849ff82aa 0x1b8428d86b29487 0xecc1b7823f0c66 0x10cc2918595165a) (w 0x194c44789cd09a6 0x14cc74f451b8e5a 0x15c428d88910b36 0x1cc43a88b45090e))))) (q (q (q (q (w 0x27fc65d8ce11116 0x194c1938bdd02aa 0x1ace1cf87c28a37 0x1acc3e1c5331d75) (w 0x2cde64d851493ff 0x2cda5e1c4270071 0x27fc448859b0a66 0x4cc28d8105024a)) (q (w 0x3bc74b451b97ba 0x1e3c6a887a893ff 0x222c1888313041e 0x32ec6708339067a) (w 0x2f7428d80c913fe 0x27fe3838e028a37 0x1732615c39f1135 0x7142028c43812e))) (q (q (w 0x37b4670869d13ae 0x2d142bc85710e2e 0x3486398859b0a66 0x146c43e851b1855) (w 0x17a44ff88e28a37 0xecc1b7823f0c66 0x10cc2918595165a 0x34e639689cd09a6)) (q (w 0x34e46d6cd2111bd 0x237446c832702aa 0x146c44e865317ba 0x4946d64d3986ea) (w 0xdd428d88d91a72 0x36b607788809a73 0xdd428d88dd1a72 0x69c0ae451b97ba)))) (q (q (q (w 0x140c2af84430b7e 0x273426985230a02 0x10f44064d398e5a 0x2f8c27f890d0882) (w 0x34e43838b450ada 0x2422220c72d139a 0x2d146248be31a42 0x494220480d8e62)) (q (w 0x11060aa8ba9101a 0x49426980070a45 0xeec4568e038e5a 0x229c45088ab1a42) (w 0x2f740aa87890882 0x380c46f44418a36 0x237446983bb1872 0x2f741ba81550882))) (q (q (w 0x267444244418a36 0x380e0648ba901de 0x36b67018dad11b9 0x2f741ba851b0882) (w 0x146e24287f48883 0x34e23fac66319b5 0x11045b54d39824a 0x13fc212891e9c9b)) (q (w 0x289419b856d0422 0x55472688ff061e 0xdd446a8bdd1232 0x221a726c4411146) (w 0x24647268e6981de 0x282a220cbdd0882 0x4940b0815f013a 0x14c0614e4d8e5a))))))) (q (q (q (q (q (q (w 0x4945a78e4d02c2 0x2dc57d4e9f8e5a 0x4cc29c8e9f179a 0xccc3128155068e) (w 0x3a7c46f40b79752 0x2bee0aa88d31872 0x2f744998d211295 0x30e61938e4d179b)) (q (w 0x2de0aa8441016e 0x39345ee8ebf1295 0x2dc0aa8afb063e 0x2de22081551872) (w 0xfa45e48aa702c5 0xda416a825d0766 0x18943968125104a 0x11040aa8bcd064e))) (q (q (w 0x2bee70188dc85ab 0x2f7457d80ed1c91 0x237a05bc0b705aa 0x41459b42d58d66) (w 0x166c26f81330f82 0x5541938e4d05aa 0x1acc46c8d208d67 0x5541938e4d05aa)) (q (w 0x5541938e4d0f86 0x22444458d2085ab 0xc9c72682d50d67 0xe7435942d582aa) (w 0x5541938e4d05aa 0x22b44538d2085ab 0xc9c72680b705aa 0x114a16ac1550882)))) (q (q (q (w 0x1a3e0c4250cc6 0x134c1b485230766 0x1acc193872d024a 0xb54077844102aa) (w 0x1bbc72642d5816e 0x11040aa880d1a72 0xda2359c2d5016e 0x494269816b1a6e)) (q (w 0x3bc0798c590e5a 0x2dc22081550d66 0xb565b580b785aa 0x4540db8d0b0f79) (w 0x41434e8cd302be 0x329463c8c9d0c56 0x1cf40998539079e 0x84440041158b36))) (q (q (w 0x15e42b8869d079f 0x28946f68a8d066e 0x23fc48a88d5061e 0x109451388888d67) (w 0x1f0e38582370446 0x140c26286f518e9 0x30c450d83b3082a 0xd1410387c3123e)) (q (w 0x2464359831f0e16 0x246c2cd81150a66 0xd1c16a88ff1d3e 0x228c48a844102aa) (w 0x15d446a4115816e 0x4540648ec305ab 0x39fc69240b7816e 0x238408ac8c91126))))) (q (q (q (q (w 0x24ec0998e9f06ea 0x36044494441915e 0x1d942d18ea48d67 0x24ec1dd873d0e2e) (w 0x2554359890b0266 0x224a220c8af0882 0x1aca3e1c8e101da 0x39fc3e1480d816e)) (q (w 0x2474220880d1216 0x4cc05b893b115e 0xe7c46640b782aa 0x1f0e6c786108883) (w 0x3a5c406c4391399 0x1cb4092844117ba 0x289e05b8ebb02aa 0x223a57dc39f116d))) (q (q (w 0x1cac0928bdd101a 0x55451388971122 0x3a7428a480d816e 0x3384513cc9b0cda) (w 0x2f743988a8d1bda 0x2a345138dec966f 0x166c460873117ba 0xd1c0998ce10a66)) (q (w 0x289e4068afb073e 0x289c440888b166d 0x4cc406859b0a66 0xe74447480d868e) (w 0x2cde1ce8e08944f 0x2ea446e480d901a 0x16546768cb49753 0x1cb409284d30a46)))) (q (q (q (w 0x2dc0aa8bdd1752 0x36bc28a4ba9901a 0x24242998c9b1aa2 0x2d146248be31706) (w 0x2f3c6708bdd0e62 0x20341a381331752 0x31641d38bde9707 0x2e0c18f83751c9a)) (q (w 0x21f2406c80d02aa 0x2ea64508b839856 0x203444e88a70ba2 0xdd47268eae979b) (w 0x5544068bcd063e 0x2f365ee8950901b 0x2f3e7248bdd1d2d 0x2d140a483b31865))) (q (q (w 0x3cc0718897105e 0x5261938bcf01de 0x2dc0a48bdd1b59 0x2b7c2074149901a) (w 0x2f3e3958125169e 0x39d40828adf15dd 0x3c407a8897179e 0x5241ba80e101da)) (q (w 0x52640680b702aa 0xa5c102480d9516 0x33a4444839104be 0x247c21780ab015e) (w 0x84452484ff0f66 0x8c2b682070412 0x267451283370192 0x2dac47f873d061e)))))) (q (q (q (q (q (w 0x4cc46a880d09be 0x2dc49088a302aa 0x103a05bc1491092 0x2036070829781e2) (w 0x2bbe39885771a61 0x2de0a48caf016d 0x22bc49d81330229 0x328405b891d11c2)) (q (w 0x4945a740b7816e 0x526260845a822b 0x2d3e08e80df02c1 0x214733882507ed) (w 0x2dae01e803f0106 0x285c0758d971d91 0x1745a78667146a 0x3ac2074bcf86f6))) (q (q (w 0x49474f8115143a 0x2945054bdf86f6 0x285c674811d02c6 0x28d422d84590852) (w 0x29602e837b0cce 0x2f8e4128bef06c9 0x5225f7ca3f142d 0x61c0b141498cd2)) (q (w 0xec0b0418782c2 0x109433384589857 0x2fba61cc05d1867 0x1743348aa5153a) (w 0x3a7c06f8bde97df 0x4947374bdf86f6 0x316612d872b06f6 0x3240828be302bd)))) (q (q (q (w 0x1b7436d83390a2a 0x2dac62c825b1bd2 0x55405b837b0e56 0xc9c5704be38b36) (w 0x24dc2e889090802 0x2f8e2998be295c3 0x2202419c5fb1065 0x28b25f1c89117c6)) (q (w 0x96c395865b1422 0x145436d8de89423 0x7546da4a2d8b36 0xdec2cd805d02c6) (w 0x326e090897698eb 0x316448d85330ce5 0x27c4079840e8ce7 0x287402e8e4913e3))) (q (q (w 0x49474f811517be 0x2dc1bd81550e5a 0x32d65ee894a995f 0x28740b08bdd1479) (w 0x12846904a3d86f6 0x17451e81050a32 0x28f665a859b179a 0x1bbc3818ce90a05)) (q (w 0x57c75b80511416 0x33b6077837b02c2 0x47421d837b17dd 0x2dac51e8ced0242) (w 0x32bc05b837b02aa 0xdec0aa8186947b 0x24cc6904187816e 0x4142cd8bcd18f2))))) (q (q (q (q (w 0x1746578cb5030e 0x2d9c2804187816e 0x1bd40c380ef179b 0x61e0aa8a3d0dce) (w 0x5846cb803d17dd 0x25b4077805d169e 0x2dc1bd8155030e 0x38020c3ccaf0876)) (q (w 0x283c2b686e70dea 0xecc2e58e6706d2 0x6dc19c8b2d0616 0x58c06480f301c6) (w 0x2c0251ec37b02c2 0x7a42e6847f0116 0xce40648165036e 0x145428c86e30942))) (q (q (w 0xdec51e81050242 0x2cb41e183c51c92 0x174448859b1102 0x55465781871486) (w 0x2f744284187816e 0x2b7c1b582a70656 0x96c395837b1cae 0x28f40828a2c947b)) (q (w 0x28f61bd896d196a 0x29246f6869b109d 0x2d14570856d0b8e 0x28b412d872b11be) (w 0x37dc6478908945b 0x2dcc0b28089036e 0x484516853300ba 0xdec0778ced020a)))) (q (q (q (w 0x31645f18a3d0e56 0x5540c3872b16d6 0x2f7a0c3c0b706f6 0x166c5774a2d8e5a) (w 0x2fbc48c4a3d8a66 0x31d408e8121147a 0x4cc516843b1236 0x245405b837b02aa)) (q (w 0x212433988871092 0x2dc1bd8155030e 0x2674750890a830f 0x1740b080c91d8a) (w 0x19ce1bd8a85020a 0x283c04483e71215 0x3b140ea81cb133a 0xdec0b081630192))) (q (q (w 0x323c4854a3d90aa 0x2d3c0b2875d036e 0x17451e812106f6 0x398c464475d923a) (w 0x193c3ae8ec504a6 0x28f4090885506f6 0x2f3c4ae475d80ba 0x131c33985a30eba)) (q (w 0x5544498a2d12aa 0x19ce4af8855016e 0x10ec08e812117dd 0x21541bd8a2d1186) (w 0x554339894d1126 0x224a339c91d016e 0x2fba3aec96d145a 0x10ec02e8b4f1b2e)))))))) (q (q (q (q (q (q (q (w 0xdec51680ef1187 0x19cc3ae889310aa 0x61c47080b702aa 0xdac195801a8ce7) (w 0x2b3a3aec72b15be 0x48400d80891066 0x14402b875d023a 0x96c395885506f6)) (q (w 0xdec64d8a3c8ebb 0x31643ae889310aa 0x61c470867310aa 0x36620c3c0b702aa) (w 0x2a9418281211416 0x4740b0467386f6 0x287414b475d81c2 0xdec0928e9f022a))) (q (q (w 0x28041158294822b 0xc7c1bd86690ce6 0x2dac08a843b014a 0x2dc1bd81870eba) (w 0xfc206411582aa 0xdec4ed8a350852 0xdec3ae84591402 0x1cb421d8e070cd2)) (q (w 0x61c18f81150dce 0x4560aa80b706f6 0x86c6f1840d0a05 0x5841a28e07007a) (w 0x25da14bc0f50e16 0x1cac12d8b6b035e 0x5543ae8297022a 0x61c18f80b706f6)))) (q (q (q (w 0xa5a05bc0b700ba 0xc7c1bd805d0eba 0x61e1cf8910822b 0x3212339c0c9133a) (w 0x1ea23aec429046a 0x5743c781b718aa 0x314c10780c9019e 0x24444c7899d1aa2)) (q (w 0x22644a381ed073e 0x12de06f84b69067 0x25b61cf8b0512c9 0x49441988150eba) (w 0x22d44b08899119e 0x28f60de8c549403 0x83c067878f0f52 0x263c4ce8d5118a6))) (q (q (w 0xe7c40a891103da 0x226425b8a0100a6 0x22d44b08947119e 0xc4c06783389403) (w 0x33c2ce89929487 0x31e46a88c53041e 0x2444082898f133a 0x251c0f6839f1066)) (q (w 0x12bc65f48339132 0x6dc2bb85cf09d2 0x205408e80df02ba 0x61a4c9c8cf0eba) (w 0x25b20c3c211131e 0x233c44c88331326 0x131c21d89230a72 0x2442419c8b512b6))))) (q (q (q (q (w 0x6724b6c39f144a 0x131c54285c908fa 0x198c6a3898e833b 0x11f620a839f1222) (w 0x258429c857709d2 0x15bc1b74993919e 0x9d4488823f064e 0x264c4b28211131e)) (q (w 0x20cc021815702a6 0x554500895b098e 0x259c329889910b6 0x2dc49188b512c2) (w 0x55e3398e9e82a7 0x2f222b7c4c71325 0xc9c0d7836707ce 0x263c13a8911047e))) (q (q (w 0x10c2b789650422 0x54c0ab895b1066 0x233c329889902aa 0x2dc45a896112ce) (w 0x6742ce87a882a7 0x33c2bb878f09d2 0x314c1048211041e 0x24444c7899d1aa2)) (q (w 0x1cb44ad84c7073e 0xd1c09988cf02a6 0x226429c88b5128e 0x54e05b892312c2) (w 0x205402980eb02b9 0x26f46fc81cb1a5e 0x12dc5c88439152a 0x1ec20abc72b024a)))) (q (q (q (w 0x11f45ba419d98a6 0x233c4b089650aee 0x2dc44c88cf030e 0x22640a9815712b6) (w 0x54e05b88b502aa 0x173c21984af08a9 0x59408281b70a2e 0x239a0abc41502c2)) (q (w 0x2dc0a981879946 0x13ac064815682a7 0x55e263853916ea 0x55a23ec2df0809) (w 0x28b44ad837b0aee 0x5540a989611132 0x254c0a9805d016e 0x15b44b64153816e))) (q (q (w 0x34ca0abc4251b72 0xcdc19e83110626 0x25941088a1b096f 0x54c26f813302ae) (w 0x226405b8967119e 0x55e05b88b5016e 0x19646a289b519b5 0x9428d456f81de)) (q (w 0x184430783110626 0x8446c78337067a 0x5542b789650caa 0x226405b815309be) (w 0x239c05b88b502ae 0x55e05b8ca3016e 0xdec42d8a2d1185 0x4544738ad701de)))))) (q (q (q (q (q (w 0x248c0aa815302ae 0x2de05b8899016e 0x23a20a9c3a71171 0x5561e083bb073a) (w 0x55e1e083bb11d1 0x15be11b82231025 0x18c232ccbdd11e5 0x2312339c6e50eb6)) (q (w 0x18423adc3a717ba 0x8fc32247b18832 0x90c35048338d36 0x29fc3b3873906a2) (w 0x310a461c59b149e 0x7ec643496d8126 0x23cc13588dc9327 0x230a4dec0b717ba))) (q (q (w 0x329421b87fd105a 0x24645c4854b1236 0x2dc4de88eb11aa 0x19623adc75b0a56) (w 0x2a2c3ad80b70782 0x15642f6475b955e 0x9ac47048c3890e 0x23dc45783c11942)) (q (w 0x1d6c4dec91d016e 0x280621585048eb7 0x28b628a8ce11b5d 0x227c456859b1991) (w 0x2b5e1ce88d4955f 0x39243adc5510eb5 0x2b860de8e7a95bf 0x15443ad8adf1125)))) (q (q (q (w 0x2b7e37b8df28eb7 0x1d7232cc0b70cb1 0xb241a8475d80a6 0x10042e38d9a95df) (w 0x196632c83c1168a 0x2a2a3d8c2130f61 0x91c5f646598cb2 0x26dc2198d1e9517)) (q (w 0x2c0612386530c6a 0x307a4cbc32f132d 0x1c1c5e64b05819e 0xcf473c86109713) (w 0x1d443428d59066e 0x23e432a82111b1e 0x1cc444180ef1712 0xf041354b8991de))) (q (q (w 0x2f3e2698b8904d7 0xf045a28aed1989 0x2f3c44f8aed8e62 0x2f3e05b86590eb6) (w 0x3544262859b1459 0x23bc5c488f512d2 0x2f3c557826b0266 0x9ae32c875b016e)) (q (w 0x3d44b4c70b1799 0x2dc57684d311a2 0x28b632c826b0eb6 0x234444181551c8d) (w 0x9ac5168aed11ea 0x134c6a74155816e 0x28b65bd891e84d7 0x1cc4186826b0e0e))))) (q (q (q (q (w 0x9ac4b488d484d7 0x3bc45188eb09a6 0x2b5c2128a2c84d7 0xf2c2b688ff09fe) (w 0x166c2998e471a62 0x3bc398826b1236 0x245432c875b0266 0x2dc0aa88a311d6)) (q (w 0x24920aac155110e 0x5544de426b9672 0x47c02e816082ab 0x1d9a3adc38101c2) (w 0x173a4b4c4a50946 0x193c58349bd812e 0x2dcc6cb8088945b 0x3d45d64aaf81da))) (q (q (w 0x17414b4ad78702 0xe7c45c42978702 0x23bc44185d111d2 0x2342583c0b715da) (w 0x2c1e05b8b0715da 0xc8c56f8a9f081d 0x163c2af875b052e 0x140456b848f0312)) (q (w 0x3d42a284d30a06 0x1c2c6f242978e16 0xe740ab8c2e8b1f 0xa5c57687311106) (w 0x19640aa80b7160e 0x39a45b885008eb7 0x9aa56bc91b09a6 0x134c3988ad70dce)))) (q (q (q (w 0xf2c5b6426b9236 0x26c2135c55104d6 0x9ac4438e470796 0x1d6c475865911aa) (w 0xf2c759426b816e 0x9ac14b891b1c8e 0x2dc32c875b11d6 0x6443e6415582aa)) (q (w 0xc94070834484d7 0x86412a828e852f 0xafc62587cc864b 0x1d8c4e784010126) (w 0x1cc41e0893b0266 0x55448e80b711ee 0x24c15d84a882ab 0x12a61ff84011386))) (q (q (w 0x140a32cc0f313c9 0x11c62128ab308e2 0x8c49280ad0951 0x1d2c3a48a008953) (w 0xe7c44c475b8df6 0xe7c4674a01919e 0x12a41da8ad79222 0x251c19c8d0d162a)) (q (w 0x23f44b08899061a 0x61c0aa8923016e 0x2de443840b782aa 0x16643b241558a7e) (w 0x1e8402541878e76 0x131c37245998f1e 0x1d8c6548c3a8e77 0x20143e8866d042e))))))) (q (q (q (q (q (q (w 0x9c3058a8f1656 0x15ec19e8ad9151a 0x1b8c18883130ae6 0x2de419c87311676) (w 0x2f7443a893b01aa 0x3a5c48347d1816e 0x24cc44785d112c3 0x186a3e8c7d1129a)) (q (w 0x132c0b44aed8bea 0x35e40a14b078992 0x12c3d288109657 0x5140488c670962) (w 0x2c323d2c53b0b9e 0x2dc434891d0a76 0x1f4448e89190aee 0x1f4616386308a77))) (q (q (w 0x3b1a408c37318e5 0x90c6b14b0d835e 0x2dc6343874e9673 0x219a5bcc6850e9d) (w 0x148a5c4c8610736 0x1b3a5e6c4db0256 0x34c6324bcf8d26 0x2f8e1cf88ca97bf)) (q (w 0x299a5f7c669051d 0x6fc3d44a678446 0x30be384895c983f 0x14ec621cca111c1) (w 0x2f741fd875909be 0x8c410f88128a77 0x8ac40448139136 0x204e40982250436)))) (q (q (q (w 0x15ba57ec72b15f9 0x8ac417456f845a 0x2fc1c94c5590fa 0x27ae33489ea98b3) (w 0x3842084c658876 0x2bac5b58a1d01e2 0x152439681251c9a 0x28744064aeb863e)) (q (w 0x1cb40928e4d15d6 0x2332406c31f0a92 0x27aa575c897074e 0x203421d855300ba) (w 0xfec3ac853b101b 0x319e06f8e2c96d7 0x222639c2530519 0x31d63348aa51b7e))) (q (q (w 0x3216093816d018d 0x2a9463a82570519 0x139c19e4c878cd2 0x32be1cf88909937) (w 0x32ec20081951d49 0x33260138a8e996b 0x322a49cc93917a1 0x6543e64c8b8372)) (q (w 0x33b61cd88b899b7 0x24dc25284a31a39 0x307e0dc8c1e9a17 0x2dc2563c72d158d) (w 0x32d43b24b718af6 0x2e265c48862996b 0x2225a4c1051691 0xafc4bd4d1d85d2))))) (q (q (q (q (w 0x1d8c1ff84010b46 0x2ffa2d1c731165a 0x168c1ff897b857e 0x1cc43b1853b0b86) (w 0x19b474c8a848b47 0xd4a542c52f0ebe 0x4b40444bff99ca 0xc4c19c4d1f807a)) (q (w 0x34be02b828a9a43 0x1b4264bc31f192d 0x1c8c5c946d18e56 0x29363938a4c9727) (w 0x38d233ec7270cf9 0x1c9471e4d318e4a 0x299e3848a669a67 0x2f320aac5c302a9))) (q (q (w 0x3b46334bcd8e5a 0x270e01489c298cf 0x2fda492c0291249 0x17dc40c4bf7807a) (w 0x252632b89489033 0x18e269bc7271d11 0x1c1c4e946398dee 0x52602d814893a7)) (q (w 0x321254fc551153d 0x19842114c858656 0x1abe39686ae8847 0xf9258ec54b1639) (w 0x1bdc4bf43e58b0a 0x2fc61bd8bf092ff 0x329269cc0131cc5 0x19445454ca58e32)))) (q (q (q (w 0x2a2e0048ec08ca3 0x11a2000c2690001 0x196c68944699bc2 0x1b4e39586d29a27) (w 0x11c2153c009054d 0x4346b544718e0e 0x35161348d76821b 0x2c321b6c37706d9)) (q (w 0x14e46464b0d9bc2 0x20663838818991b 0x2fc258ec6611639 0x14b46524bf18e4e) (w 0x194638f8650994b 0x344a234c32708d1 0x1c1c3694d138e56 0x43629a810c8da7))) (q (q (w 0x230a1b6c72b06d9 0x1c7c58048c38946 0xffc0498cda8e3f 0x3ac41a4b018802) (w 0x312c36e835299b7 0x646314d478322 0x33dc17d4d4f801e 0x1cac6e24cf78e36)) (q (w 0xdcc57e4d6b86e6 0x31c37a8a0a9aef 0xeec1ce88669417 0x21b429d85c3196a) (w 0x35e6387873110ba 0x1c3c2d183bb1711 0xe7442e4d8190da 0x35e66bc8d809b37)))))) (q (q (q (q (q (w 0x330a6c0c39d10fd 0x312465a8dad8776 0x1c3c29d85c3166e 0x20347554daf8e62) (w 0xfec3ac853b0c4a 0x36d66bc8daf0e1e 0x229c45083bb0b45 0x18943ac880d0e1e)) (q (w 0x36bc1fd870f0a76 0xd12406cd791b6a 0x22ca078c0f1046e 0x2e8a5b5c70f16d6) (w 0x3a44354d79890e 0x206400c4db581fa 0x10ac27f80f30822 0x10a47054dbf89aa))) (q (q (w 0x31926e2c66300a6 0xdec02e84ad15fa 0x3a142024de58aa6 0x10326f4c3c3078a) (w 0x18643688df3806e 0x1b462f9865715ea 0x36626fcc0f31d19 0x196466f4e0183a2)) (q (w 0x109433386599442 0x381e2fa8e229c07 0x43c67b8833069d 0x12e434a806a9067) (w 0x24f4073840c80d7 0x3f44174e0989fa 0x371e49e8dc69c17 0x14026b0cd6105f5)))) (q (q (q (w 0x32c69f4e099c12 0x3582711cd4d1b42 0x26040444d61821e 0x19b42f7862e9303) (w 0x38d63a5842a9c5b 0x2f6271ec6910c31 0x121c4034bd98e92 0x395e2c585049c93)) (q (w 0x2d1424385590359 0x1a4430e41ad951a 0x2bee57d88809cc7 0xe9c44d4e69966e) (w 0x17ec6e34e6f90fa 0x166c67d4e758dfe 0x39ee2bd88009cf3 0x2b8a29ac5351391))) (q (q (w 0x24224e4c31f06ea 0x35dc450436186c2 0x21841cf885c9d0b 0x3a361dd8e8990ce) (w 0x2aa23e1c2110f85 0x314662487db18a2 0x3a6645c839f1105 0x36bc5b58b371d09)) (q (w 0xecc18f8375101a 0x28c25b5c3330776 0x33b40ab4a3180ba 0x241a5b5c3c116d6) (w 0x3a341dd8b6b144e 0x2dae1938de4944f 0x375c676c2e31bd1 0xf0c1e28c951136))))) (q (q (q (q (w 0x249c676887c9bd3 0xf146f4839f1c1e 0x326c3e14ced8786 0x15cc6764c9b8422) (w 0x1a1c3428c49168a 0x1cc42e1870f0ea2 0x33b61d983271bca 0x2bec67686551705)) (q (w 0x2e0e1d983271bca 0x2284484837b146d 0x2d142b98c9b150a 0x1c3c3a886870ec2) (w 0x28de44289030e62 0x96c1bd82f91651 0x193c32a890f1142 0x1f9c2ca8a370c9a))) (q (q (w 0x22ec469888503b2 0xf141e083bb1706 0x28dc74c8156946f 0x37947274a378782) (w 0x12dc3e14b83864e 0x37944558211096f 0x23cc46e83271706 0xeec1d98a37120e)) (q (w 0x289e5138e8d0782 0x289c4868be31129 0x14ec4384a278776 0x1c3c3ac83fb016e) (w 0x28dc5b38a26946f 0x20347428aea944f 0xccc18f83751b5e 0x21aa406c3bb0766)))) (q (q (q (w 0x168a5c1c0110012 0x168e398870f196a 0x1f3c0e44be38b86 0xafc0498c4b05ca) (w 0x7263b183ff0802 0x32d23e7c6690d99 0x5d264dc5c30e62 0x25a45f14ced8ada)) (q (w 0x2f8e2b98ca692d3 0x25a65138969146d 0x329e472843911bd 0x28c61c086691461) (w 0x28dc4998a271935 0x7224b4c9690e1e 0x28dc2e181c98e1e 0x25a63988969144e))) (q (q (w 0x168a513c4211cc5 0x21b451b85c31d1a 0x2dae1d98b6a8b47 0x28e44fa80571475) (w 0xdec73386650452 0xf045b58e9893eb 0x33a25b5ca370b46 0x28e44fa8b9b00a2)) (q (w 0xdec34982291cce 0xf045b588e91176 0x19942d183b30776 0x1cc40e449f592d2) (w 0x27d41348a370b86 0x1d842ca87e68393 0x312443e8a8503b2 0x394c69f49f58e1e))))))))) (q (q (q (q (q (q (q (q (w 0x6dc20282e31876 0x1d8437285950fce 0x28dc4008a850cde 0xf042d189690c02) (w 0x131c3878c49078a 0x7242d18a3713ea 0x231a4fac3c50782 0x108441e4a85995e)) (q (w 0x1d842ca852315aa 0x2004341866b0cda 0x18045b5c1250e5a 0x2a1474c870f1892) (w 0x2a161e085530e62 0x2a140ab8b6b1211 0x15ec6248a8d13ea 0x18045a2856d0ae6))) (q (q (w 0x371433185530e62 0x168c51b89690e1e 0x3ab444e49f58776 0x2dae6d78afa950b) (w 0xeec0ab880d11a5 0x7245b58a8482af 0x168c4fa81570776 0x16540db87e682af)) (q (w 0x2d142b68b2d0802 0x28dc2d181570e1e 0x7261b98c8682af 0x8122d1c0550071) (w 0x16c054425184a2 0x10743b481f8901b 0x36ac3378671189a 0x9b43fb8b5313ae)))) (q (q (q (w 0x1f8c61d8bdf04de 0x23c1e183c50e62 0x15ec5468405028a 0x31220fcc53d168a) (w 0x35473447698e62 0x27d6387876903f2 0x2b0251bc0d515f5 0x1b947348afb9992)) (q (w 0x1d8462784c713fa 0x1eb4337866d1042 0x6fc51b89d71916 0x1da429d85c313ea) (w 0x1cc459b83c3078a 0x2a345a2857b0ae6 0x32e229dc70f0a7a 0x1d8c2b9857b057e))) (q (q (w 0x1da43988b45151a 0x10040dc83ff0126 0x14ee387853b0f5b 0x2bec64549f59b5a) (w 0x3545e88a8303f2 0xeec1e189f511a6 0x14ec387853d0ed2 0x29620fcc70f0f5a)) (q (w 0x12143cb453b8f02 0x1d4c3ab8b4b0e66 0x38ec20247ad9bba 0x15ec343875693eb) (w 0x28de6ee8dab13ae 0x23d257dc3731161 0x1e046be87770e4e 0x19fe33f877696a7))))) (q (q (q (q (w 0x349a0bec56902f9 0x70c6304b6b8e26 0x2036552880c97bf 0x2cfa624c3b30a75) (w 0x240463b81cd03b6 0x1e043bd86ad0d4e 0x242444288bf0b2a 0x312459b83b311d2)) (q (w 0xed40a988829893 0x1ccc6af41539892 0x37743a98b4b012e 0x15dc29e85cf18e2) (w 0xef41df8c498386 0x2cdc48188e91216 0x1aa43bf4c4d82a6 0xed45de88f6989f))) (q (q (w 0x54e0a98c4d1937 0x1de43bb85b51cd5 0x2af40458c4d8f02 0xecc0fc8bb5068e) (w 0x240c0a98727063e 0x14ec4844abd966e 0xecc0cd819f18f2 0x2034450453b966e)) (q (w 0x221403281b70002 0x1a9c4808c11080a 0x1ddc6db807f0986 0x137c0998781189a) (w 0x1c9c18f81f9176a 0x2cdc29d8abd057a 0x1fc229dc1530766 0x14f40fc83d70f5a)))) (q (q (q (w 0x67c6b247f18aee 0x70c63882bd0fe2 0x14ec55ec90b0fe3 0x54c1a38b371206) (w 0x22c00087e28a77 0x126c2108894995f 0x76c04c888d146e 0x130c04584df195e)) (q (w 0x128469389368133 0x22b4032880c995f 0x311236ac07f0daa 0xdcc20a889b00d6) (w 0x41409a836913fa 0x7e45da86d518f2 0x1b560db84c3063e 0x224443e881118f1))) (q (q (w 0x10140db80010daa 0x15b43418caf0132 0x1a9c5a187530ea2 0x1ddc6db85950d52) (w 0x1e046268a590ef2 0x2ed429e84df0266 0x1cdc393831f03f2 0x1d4c2bb8ca08133)) (q (w 0xee404c86d58e6e 0xecc0a9853b076e 0x7e46514099966e 0x25e204cc09902a7) (w 0x14ee3bd85e10d5a 0x2952408c4b90b12 0x1e042d88811007a 0x165442388109687)))))) (q (q (q (q (q (w 0x22145a18909117e 0x211e3c088e91c22 0x1d1461b8b431105 0x1e6c3654cb98e86) (w 0x1a0c2da876d1172 0x12e444187511022 0x211c1da8c37108a 0x1cbc59b83b30f02)) (q (w 0x211e04c87430e8a 0x33267088b431109 0xd1449880c91afd 0x2d0c2358c5500c2) (w 0x295408286e90dfa 0x18613484c30f02 0x24c64468d350a75 0xdcc5678aa500c2))) (q (q (w 0x1d0c3a2872f0de2 0x347c261812b025a 0x16c43bd86ad14aa 0x19bc12240618f02) (w 0x194c3a88ddd1c1e 0x222c43e88970e22 0x1424397847b1686 0x16c43bd86a90d36)) (q (w 0x130c03089310f02 0x1ab452a8d1f0116 0x1d1439785b10ef6 0x7e45da853d0e86) (w 0x2c8a122c7810dfa 0x24c62da876d154a 0x79c16986691801 0x1dec29d85e10bfa)))) (q (q (q (w 0x1a0c49884bd0f02 0x361c3a987510ada 0x1cbc1fd813306e6 0x79e37e81f9176a) (w 0xb3c29dc9850d95 0xe9c44d800112f2 0x1b2a2fec5890972 0x6dc3a8868308fa)) (q (w 0x41463c88ad0002 0x16543b685fd06de 0x137c09985891022 0x7e45da872f0de2) (w 0x12e40f387810dfa 0x36ac57c889488fb 0x21f46548ddd1c1e 0x1ba437c847b08fa))) (q (q (w 0x304a23ec24503ce 0x28dc3418dbd19a2 0x10343f98ca90ea2 0x3c6228a77002e) (w 0xedc1dc81e708fa 0x1ba437c8b371986 0x2ed43a187450e5e 0x26437e83b303f2)) (q (w 0x338c485447d908e 0x26459b8c9b0e5e 0x2cdc4818abc8133 0x1b5423e8099068e) (w 0x238a04cc15308fa 0x275a23ec8d9146e 0x37f447b45fd926e 0x33b460e46d591a2))))) (q (q (q (q (w 0x204437a86a70f5a 0x22043bc877b1042 0x43c63c85950b4e 0x1d1c3c08a5911be) (w 0x377442188d911a6 0x7e41da83bf1742 0x170c29e80990766 0x1ac6db8c36908f)) (q (w 0x22e43358bd30f02 0x182c341898711f2 0x1d441038027082a 0x15ec4418ac11506) (w 0xc44189856d0ae6 0x35419c8b2f0dba 0xecc42388d111de 0x2382423c53d0132))) (q (q (w 0xefc5d088d91892 0x26442386d5077a 0x24c66ee8986908f 0x22dc34986631801) (w 0x22c16f82bd08fa 0xe1c5268d44930b 0x194523880d113a 0x10140db88810b12)) (q (w 0x3074082819b130a 0x237c2ca86a718f2 0x1de43bb807f0986 0x1e046268db714b2) (w 0x1c9c1d983fb0266 0x19604c8843108e 0xe1c1438aa51c65 0x31e4082836f06d2)))) (q (q (q (w 0x237c2ca85b50eda 0x1c9c3c08b431022 0x1d0c60e86fd1086 0x4cc03288810e8a) (w 0x26442383b307f6 0x20360c98c6a80cb 0x1fe24c2c4a3195d 0x2a0c3a880270c16)) (q (w 0xc44189857b1582 0x1fe619c8b2f0dba 0x19603280d50a7a 0x236442383470fe1) (w 0x2ef404c806511c2 0x1fc604c806511c2 0xc3c423c6b31215 0x291e6fe80d50672))) (q (q (w 0x2802032c0650fe2 0x1943f8c91103f2 0x1944738bb303f2 0x353a032c1f90132) (w 0x13242754099802e 0x26623c80988993 0x23da2ffc5ff0e09 0x2f5252ac90b076a)) (q (w 0x162463d4abd8d4e 0x1dd435380991583 0x2d0e032899a9647 0x2b0448083311821) (w 0x16c43ba88850d4e 0x262459f43318e4a 0xcc452c82dd0356 0x10040db87811afa))))))) (q (q (q (q (q (q (w 0xfec4848b431216 0x19420042dd80ca 0x262626c8de68663 0x2b0425c8a0d0d95) (w 0x12e661b87510d06 0x5a4583855d09d5 0x1e743e28741071a 0x4d415d81bf183e)) (q (w 0x320420083ff020e 0x14f4032835306a2 0x1f7a3a0c3150e2a 0x41c16081f508c6) (w 0xe341c587411bba 0x1c541a983511902 0x7d639b8065062a 0x12842d382bb17f9))) (q (q (w 0x43c6b088bf069e 0x17dc63e42c18a62 0x2c1e39787528fbf 0x26642b685811646) (w 0xfc43938aa112f2 0x37841b9883e97ab 0xc7c3938bd517fb 0x1bec5538b229803)) (q (w 0x4c020898d0a52 0x2f54008803d0012 0xc7c5fe498d8e4e 0x1cdc48189d69647) (w 0x1d4c3ab84850e66 0x137c000856d16ea 0x7d46644bd59bba 0xd825feca591972)))) (q (q (q (w 0x1d0649b88f50e82 0x6ac5608989186d 0x1ab442283f512f2 0xb746be81f50d4e) (w 0xb765fe85b107f6 0x7d47088aa71581 0x211425c498980ca 0x1d143a1876f1312)) (q (w 0x16c45fe82dd0e5e 0x7d448542dd8f02 0x1d0225ccb4311ee 0xb761ce84b905ba) (w 0x6e40df82c11171 0x1c4c20083ff1bba 0x1940fc83a705ba 0x39a444242dd9686))) (q (q (w 0xccc16e888303ea 0x3004664877885bb 0x242c1b087810b62 0x12e61ce8b430e4e) (w 0x20443a180611889 0x36dc59185b114b2 0x2652030c7810e4e 0x3140728705045a)) (q (w 0xda435385b50262 0xdcc6bb8b530ef2 0x4cc03088ad03ce 0x14f418f8727068e) (w 0x2a9429d40618f02 0x16c43b984c3115a 0x1841f98c011542 0x32843938b230f02))))) (q (q (q (q (w 0x1865a184b90e6e 0x39420c822d1195 0x74069880913fa 0xc7418d8792818b) (w 0x1f8c15c838b071e 0x39bc1b98b09018a 0x6fc45d8737130a 0x10041ff8ddd0372)) (q (w 0x4cc03085090e26 0xe7429e872700ca 0x9143bc4061874e 0x16c44c68c5318ae) (w 0x1c9c65088bb0f02 0xe9c1ce8b43063e 0x3161d388c700ca 0x6dc0dc82e117a9))) (q (q (w 0x314654840107fe 0x194099839d00c2 0x22543348c0680c3 0x13b43c984150832) (w 0x324371831d0636 0xae41a2838b071e 0x21f43f18373044a 0x1cdc3a9856d0002)) (q (w 0x6fc734887f110a 0xffc6ee81b70372 0x14f4030888b0802 0xccc03284df0266) (w 0x1f8a030c2dd063e 0x10041ff81b9037e 0xfac1b340c580ca 0x35f41f78abc81a7)))) (q (q (q (w 0x1e043a388db14b2 0x220a0f3c5b10a12 0x1b52122c8811742 0x324216ec8e11742) (w 0x234c46f81e70b12 0x1c540fa8ba10582 0xffc3c085c303f2 0x6fc0dc81b71bba)) (q (w 0x30da0f3c0650802 0x31dc0358b7d0b5a 0x2a0c2b684151172 0x79c46880d51676) (w 0x10041ff81b705be 0x19425e87810a7a 0x2d0c16e406b848a 0x39ec3a8406b80d6))) (q (q (w 0x1b642f485ef0ea6 0x388c3f141e79bba 0x110448741f58f32 0x12f42d88ae4848b) (w 0x39a446942dd8f02 0x11f21c7c737063b 0x1b3c32686631b22 0x79c1c787510d06)) (q (w 0xffc0dc81bf05be 0x236447287110802 0x3aec484438f80ca 0x22445e8830f08fb) (w 0x14ee22686ce8973 0x35425c85310ff1 0x19420081b705ba 0x14c63c08bba8973)))))) (q (q (q (q (q (w 0x12f43c084b9071d 0x12f44c18b508dab 0x24323a0c78100ca 0x1b523b7c8cb073e) (w 0x238236ac0610e82 0x1de23a0cb43148e 0x1b543a047f98b72 0x16c22b406180c2)) (q (w 0x1c863908d608dab 0x2046186830f11d1 0x148a46dce4512a9 0x2a8462649838a8e) (w 0x130456849898e4e 0x26565a1895e931b 0x236e47b88db11c1 0x312523caa705b9))) (q (q (w 0x17a432783ff1b22 0x19449d8e4312ba 0x291a4cacb43132a 0x339c5924a4780ca) (w 0x9a452389950cbe 0x2d0c38485090dd6 0xb841ff499580c2 0xcc40dc81bf146e)) (q (w 0x291c457893b12ba 0x2d0c3848065132a 0x2894480499580c2 0xcc40db89990ada) (w 0x1b9c2d88c5d1a3e 0x29641f58d7d0d5a 0x260c03086e90f02 0x18437686e70b62)))) (q (q (q (w 0x28da4c1c9951203 0x6e40df83ff1b22 0x1c442f4864f0662 0x339c748499580ca) (w 0x24ec4ae899512be 0x142437589831686 0x1d024c1c0610e12 0x24064c1806b1202)) (q (w 0x1bbc28a8c3f0c61 0x1ddc2ca869b0dce 0x260e37486e70ef2 0x256415b8781152d) (w 0x214c4ab8995146e 0xb7c48080610dd2 0x26024ccc06507fe 0x1e043548d7b0cbe))) (q (q (w 0xadc17088fb113e 0x23e44228a37132a 0xffc6ee89990582 0x6e40df8709130a) (w 0x1940fc833100d6 0x2d0c29e80610dd2 0xffa035c901170a 0x28dc1a782b78576)) (q (w 0x257419881b9037e 0x24ec47b8709021e 0x2d0c03288db12aa 0x1ae030890100d6) (w 0xfac341897d1211 0x1aa42618b531c36 0xd1c37487811312 0x2d0c4aa885300d6))))) (q (q (q (q (w 0x18449b899512b2 0x237c38489571202 0x2bea160c90100c2 0x260c329838f0e12) (w 0x31e4082836903ce 0x1de462685950986 0x1b9c37781f9176a 0x2614263806b0dd2)) (q (w 0x14f416087131202 0xe3e312878100c2 0x364432684bd0d99 0x31dc0008773018a) (w 0x4cc50a856d03ce 0x261419881b709be 0x1c4c1ff82df1202 0xfac3c080650a7a))) (q (q (w 0x15b43d640c580d6 0x16542d38c771042 0x3141c744c39bba 0x1e042618c79026a) (w 0x2d0c0db81b9130a 0xcc429e81f91202 0x2392062c2c10e26 0x26221c7c9630e12)) (q (w 0x3a441c747ad9806 0x130c5b58433018a 0x2d0c37581f90f02 0x261419881b9036e) (w 0x14f4160871300c2 0x30bc3a040c59202 0x3165a18061018a 0x316c4ca8c271009)))) (q (q (q (w 0x130c63c8b6b026a 0x6e44c28ddd1b56 0x14f40fc8331036e 0x1e043898b43098e) (w 0x4d606282c11202 0xb84457825b109d 0x257c51b86a907fe 0xcc44ca81b9037e)) (q (w 0x19406281351276 0x240403086e70dd6 0x1d02030cb4300d6 0x18603083330972) (w 0xc3c3f8406582a6 0x7e403288e717a2 0x2fd4310406180c2 0x1ae10a8d8880cb))) (q (q (w 0x3562062ca7d13bd 0x141209ac8050e6a 0x87414641538dea 0xb0612d8b4683f3) (w 0xa32198c42b1c79 0x29b21c7cc0f1a3a 0x161c06244b98cd2 0x31633484bd0a9a)) (q (w 0x2f0a261c0c91a81 0x207c2d4474180aa 0x25b42e787bf0ab2 0x1fc604b81370232) (w 0x3162427c32b16fd 0x1a3c57648db865e 0x89c03387409203 0x6340c085de8e83)))))))) (q (q (q (q (q (q (w 0x1d1c33f8a2a8303 0x184462467f8e4e 0x317424685309303 0x35ba246c5b10e4a) (w 0x50c2028401011e 0xc541da82fa9307 0x21fc1ce88bb132b 0x260424688b9118e)) (q (w 0x35240df89829333 0x2c541de83bf03de 0xce40688e4506aa 0x231c186810f0a6e) (w 0x266446088b9116e 0x12364c0848d170a 0x54101817d0725 0x266605986e48407))) (q (q (w 0x22ec4b687471819 0x31c41d983b51ade 0x1c9446488c11336 0x277c29f88c893bf) (w 0x4ec49249df891a 0x70c4c1413b8802 0x230446388c9021e 0x277c4b7c13312de)) (q (w 0x1a8a246c8b9091a 0x27424efc4a51c4e 0x150c4fb4a378e16 0x35bc082896d0b2a) (w 0x14fc202899b1306 0x23043c088c90386 0x26064c084d3091a 0x12344c0878112dd)))) (q (q (q (w 0x150451b448d9172 0x64c732496f89a6 0x7840e780b69303 0x7ec0fe83669307) (w 0xffc15c87e283fb 0x28de39b838b031e 0x1d8c1ff899b12f5 0x17fa4bdc7310052)) (q (w 0x17fe2de856708ee 0x5a2b5c7450ad5 0x17fc2b583db87b6 0x107c149835f04b6) (w 0x7ac051809d089a 0x23b44f18c850256 0x8ac10d85010a0a 0x62471089790b1e))) (q (q (w 0x361c59183450306 0xc7c385826906e6 0x27607d83a30e4e 0x2acc1118237081d) (w 0x1dfc35c87788147 0x6262af85048307 0x22ea0f5ca771845 0x1ae63a9822b8e6e)) (q (w 0x25e62b6839d074e 0x291e41a864f1045 0x15e42b88c531929 0x232445d8c571952) (w 0x36ac4654a5990c2 0x226c35c8a5914db 0xe741d38a59917a 0x2a5e1ba83730746))))) (q (q (q (q (w 0x2c7a55ecacb0319 0x1b841098611082a 0x24bc28a85eb0212 0x32a426685590aba) (w 0x1a1c4038c5318ae 0x1cdc35c87510d0a 0x22ec38985370caa 0x22f446088cb1136)) (q (w 0x3ec26f88c710c2 0x170c1ba83730746 0xe741d38a9712de 0x84e11184108213) (w 0x114404c84990071 0x10bc30f87271c4a 0x318c217823709fe 0x1bfc37d84d709aa))) (q (q (w 0x1c9c18f80fb0e16 0x1094282403992f2 0x3ec3858039085f 0x24404403992f2) (w 0x4241d380390022 0x164c66e87048073 0x1a4449644518a0a 0x135437d842b0132)) (q (w 0xc7c393897908a2 0x389224cc70b01f6 0x17dc1118499084a 0x4c201cc1090072) (w 0xdac26984f116e6 0x7ec0f583f31542 0x1c2c1a2801503fa 0xc7c01c8de101f6)))) (q (q (q (w 0x26a084c41f0e4e 0x26e1b582931b76 0x278c2b5835f07b5 0x9ec2ff80a9030a) (w 0x1534224809b04b6 0x2242a18551089e 0x163c64285011cee 0x8ec6f98d87013a)) (q (w 0x37844bc841f0212 0xd1401b83a70e4e 0x3ec18f870b0072 0x37cc26b84508137) (w 0x25e404d82230c2a 0x378407d870b068a 0x26e393831f0072 0x56a04ec2370425))) (q (q (w 0x2962084c151157a 0xac0178109163e 0xe9c1ce83a30476 0x27427f858f09aa) (w 0x25e404d850509ae 0xe41a287271bc2 0xae07d831f0e16 0xac0fd8db913a9)) (q (w 0x26c28284d309ae 0x1c9c4bc8039068a 0xae07d870b063e 0x30aa017c2590d61) (w 0x9a4246409b807a 0x120439989d6813b 0x31842e787570ea6 0x70c29f85cb033e)))))) (q (q (q (q (q (w 0x2cc05886e48213 0x4fc0a1801f01ba 0x1c9c32f8a9a8163 0x5463328bce8263) (w 0xe4a0c2c2531a71 0x11dc34c41eb8562 0x1504691421388da 0x1a5c34780168477)) (q (w 0xac63918e0c84b3 0x81c19e436b8cbe 0xe2c162876287b7 0x80433e43cd879a) (w 0x2cc4550444f9456 0x2662228c72706ce 0x8343d984998c0a 0x263c4ce8751042a))) (q (q (w 0xa41878737177a 0x1d4424c8990899b 0xdcc53044999bde 0x375449644f1863e) (w 0x17ae2bc88048b27 0x1d4c2438e2d1001 0x64c74145ff8ea2 0x34e39380d28c23)) (q (w 0xffa34cc59b0a31 0x1c3c5968763035a 0x1ac61dd81ad8e62 0x38d2497c73316f1) (w 0xb2c6b1496f8e92 0x91c739865106aa 0x27e04f845692f3 0x23fa4cccd350a09)))) (q (q (q (w 0x27cc14a49d5931e 0x1aa46f54a59840e 0x2a5e39b86e494c3 0x2a6e34b868f1835) (w 0x13f255ec73d1965 0x3c00b840d0822 0x1882560c4790032 0x3a2a1edc42507b6)) (q (w 0x3402565c427083e 0x305a0a3c147017a 0x2a043b180ad03de 0x8c1e58a791816) (w 0x2bc60a4ad1879a 0xe343b1867703e2 0x2b961e680231502 0xd541a8819b022d))) (q (q (w 0x136c08f8524822f 0x197c4bf8afc823f 0xc424984308cbf 0x2aac2db80b68927) (w 0x25fe01484d90a3e 0x369c50e89f102c1 0x15141bd872d024a 0x17cc56d49f180ba)) (q (w 0x2b6e5de88fe9557 0x1814576c55b0dc9 0x36ac3a88487100e 0x1cdc1878029144a) (w 0xa4257dc30f17a2 0x246257ec05d0cc2 0x2752584c58d0b0e 0x2c8e10887ab8f56))))) (q (q (q (w 0x10cc598c52f16d5 0x1afc5f28b271236 0x29143f385951016 0x1c1c48c86570be6) (w 0x22f448f869315ea 0x1f9e27086e48d7f 0x24644ce875303ce 0x24843318b9b084a)) (q (w 0x247c01489150d7e 0xe7c47f8737061e 0x21a42e18a7b117a 0x290c49846bf9612) (w 0x1eac10386be9263 0x32c69046bf9646 0x1d6e383875a8f57 0x1bfc26a8a9b1259))) (w 0x29ee21287070a0a 0x2c241cf89d5040e 0x2f1254dcb23123e 0x54dca9b0192))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(3,122604070289470),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(20,974901),(21,1148535015250239645),(22,1026937276964839561),(23,77078097838972648086167721),(28,9408798846029609214109),(38,70124486732194071404748933),(39,9408879935014305194137),(47,756688309946753156),(48,5704785945),(50,604183958513348725470259347619),(53,1787984580960362514),(61,1824000733125787664),(68,95668115996806),(76,75566940623005555088785586),(77,972878684850651271),(78,9408659227293394673689),(79,8560226107788530950289),(81,8523427203479825195154),(82,609135718301465285956023296134),(88,45860840600734714319908656366332616726),(91,1144037463540572278),(93,5719862362221961777611530613981203),(97,109413689352324),(98,77380661308240884541923462),(102,127008962420909),(105,9408681751889541742758),(114,9002839869818506813587),(120,73752924434039987816833157),(128,954852741670437013),(132,240188176235921611682650202128),(134,436896994691325960),(137,3579064714899979952159),(138,7969952807180618244249),(139,688330328327437770552456183826),(141,959369535638675603),(143,9076770979995400216723),(151,819742003801809042),(152,1148544913740587177),(154,1783483733065187404),(157,3283813213184631152665),(163,100066363891861),(164,118760544739473),(168,9445764404414980137129),(169,9113790571682171748500),(170,116558433886297),(171,954832945695694872),(172,55617340003333672759754888),(181,7969961814379738636420),(186,8191345281055680061597),(189,8080516166485946712196),(190,122606016749714),(192,348486532727092357294774105299609697009804),(193,9408965512754282348734),(194,55617339989819574940057736),(195,572022030372397118),(196,73752703230754684594061460),(199,549474892626935839),(203,405371249087438871),(206,1582188899123548771359143726563344),(214,69825834000446),(215,9076626847213796245663),(227,23576414872910430543740944),(228,6752323575429989646470),(231,869290396399902854),(239,8707894651364685750405),(243,56631493304398),(245,75564874330933331513000077),(250,23576009058058754641305616),(252,70126146975193350909771939),(254,9076653869361651818659),(256,126455314186407),(257,619038634411056911275171012764),(265,130307430506668),(277,12483657851),(285,9003024538847128756420),(286,4706083584322330994628697533776004),(290,126454374121530),(296,68310876637340193592213667),(300,1067479020399337619),(304,139652339499127),(305,1148544913002471592),(306,1035923583082487970),(307,1035927981531652258),(309,29017097570010325294702608),(312,604185469892033728732838142116),(313,468400752277372933),(322,4381418948600595886251992049705010),(331,9002839869818506780819),(338,1058448727910678691),(339,534847829968333896031388483717),(344,1148545463832297638),(347,35738289037351),(352,1148544911861538985),(361,1076457628526428294),(362,105565196386324),(366,140202833797280),(373,869292046472691846),(377,106114751643782),(378,58337054131051664845045813),(381,391847256133091353),(387,57430765657765662059315344),(398,12080070708),(400,99517815881786),(402,70126220726139199461548168),(408,604185469892033728732838142157),(413,1044949476048150661),(423,34088551759894),(427,8486529193584326156325),(432,117659891580986),(433,1765480330611736622),(434,855785096552431766),(437,1148544913740472486),(438,574474000815766656490729963654),(455,574459795199453369606232850566),(464,1581237),(483,531457195314110505),(486,4686022498751911182383),(487,269902968419197943424791945253),(493,73753182891143744341843988),(494,869299743725060230),(498,77379554463064067738435732),(508,7084410011900531949695),(518,887298196832829572),(519,109412279795844),(520,950348591616016516),(521,1022406185653944452),(529,8523368657784583561349),(533,1053968221517553861),(535,9003042553245503996052),(536,1026937276964839556),(538,21878194247),(539,21878325319),(541,15436792007),(544,126456387838054),(546,9076870067985174962342),(551,77077507344980263189037206),(552,77075810226508334688944262),(563,1824016129241759820),(564,74355837817346209709605008),(565,923326993851793540),(567,5571448186699267104838),(568,69823915664425223462224006),(569,986377388634980484),(570,1058434982672908420),(572,128657491853447),(574,117658280968250),(575,436900846807654432),(582,9408659227286415147033),(585,125358554259597),(588,20273120510146405223582829555342286852),(590,6862999513176230756384),(595,73752444958323253211209881),(596,2393517471524357842078643035291669),(597,1842001386934575125),(598,7932955738440927092889),(600,184723389906960),(603,31435797930614756380803096),(604,125908376985769),(605,1053962173263577112),(609,9003002017000364482581),(612,414381199403425812),(614,454916892638224408),(616,14647120165776485146642),(622,66195256380948201331654803),(632,9003042532902391062676),(639,990910679573102740),(643,382835107532316680),(647,292185285143130405016711774231),(653,4021768548372814381060),(656,999917878962077846),(659,1013416031379726471),(664,140202833838295),(666,4685909894469454659609),(669,9445795934562321735856),(688,9076793500193768792262),(689,9445881518899032973502),(693,9408839397670125191322),(695,1031423831544315944),(698,105557411667988),(710,121501739647029),(711,64383085249239957564981382),(713,604186074244222532060219474068),(716,1475892658180773191684),(721,7231884875401056583813),(722,35738087776304),(723,12913288357932669026334),(724,12913288357382577635358),(734,1008928926708973726),(735,1144037465621479582),(736,1144036915530088606),(744,4685909886771397091381),(745,9408852909017017884806),(748,9482567811772752035991),(757,14610298741271021961294),(758,30529029805962833669799940),(766,529870376669163829950157144080),(767,302093036734698111710867865670),(776,29017097646578666389569545),(777,3984965149812410720297),(782,1062977070777794724),(785,553993337607725124),(796,8523427187535832834217),(802,1071984270166769830),(804,1071983719336976550),(808,495452590638030889),(812,574473397201542199399748411526),(815,8523251547150365360297),(825,2576158204948905274243567503949862),(829,1144045712898310318),(830,1148520721598955670),(831,633902376145720155115045011610),(844,38387748641263419956707350),(848,1648378493627318318),(849,1648386740300103726),(855,69521167687160209939308646),(856,69825834000443),(857,15033917536),(860,12483657820),(863,68009161610147524971405336),(872,604186074318050032504494243974),(873,75566387153117803982545065),(874,8560226107788530884753),(875,2474723869777776980333808287367191),(907,572024229798092847),(910,33249297426088779860983830),(911,67103352950386161659338793),(912,3247018808627530489881),(925,4501537032623069241394),(928,7859092191055073935493),(941,9261296970277437530260),(942,1031419432960991365),(947,69826371108926),(948,8523792463),(951,125354862477370),(957,1153061708313116862),(958,62870636635070971071570060),(965,3689528979070252105732),(966,3911115112128344326160),(967,216056316706820),(968,102266728611898),(969,3320567072149536391172),(970,220454363217924),(971,1806001730732277836),(972,1783468336479453200),(973,97318390186118),(974,1842015131635269648),(977,3252489),(978,240188176051341563911030865924),(979,1751943139087859728),(980,1765453937969971216),(981,3556974611),(982,631424986201295598368830259334),(983,3186987),(984,3837377684775725506565),(985,3099206139966084235268),(986,3252501),(988,3350805),(989,8523364142088851890310),(991,3252503),(992,1031443076219535558),(993,468429891147571241),(994,3219739),(996,572010484828954679),(997,3350811),(998,29017097570010325697363984),(999,1153052360450637993),(1000,35667370430758769427734575),(1001,3252517),(1003,3252519),(1004,3350823),(1005,1769972933713313868),(1006,69826908110910),(1007,9003074083387409195077),(1009,2877912777171883245584),(1011,36876591371251481760382997),(1013,3350833),(1016,1405078991356090908174813227884780383088295953),(1017,89070240825423),(1018,1062975420436258964),(1019,3252549),(1020,77380661420849020523757727),(1022,3252551),(1024,4021867644610805350476),(1025,4095654622005155168302),(1026,1783483732595425356),(1027,32040076413534074370113612),(1028,94568872820868),(1029,6494033124647932264501),(1030,396351403905458196),(1032,102266795630643),(1033,99516876472360),(1034,1144003375592931454),(1036,1031441426414936227),(1041,1026909785281298532),(1042,9076640358562769715350),(1047,89070912028804),(1049,574474000999981850562608422937),(1050,1035916984536039526),(1051,963859390498111574),(1052,810737003167514676),(1054,1062977070777917636),(1059,15033172026),(1061,126456052408487),(1063,9076766462650938220691),(1064,954852191243370580),(1077,729666712316706840),(1079,1031445275444158612),(1092,864780198695960640),(1094,128657491853468),(1106,819744202422255670),(1108,9003002017000365547668),(1119,423386199433338905),(1121,32946955272710130493440004),(1131,2211045117290069390397512467234820),(1133,9224227823599723126931),(1142,604181237950387018668943917188),(1144,15436619878),(1152,9003069581441411424420),(1154,9002835366218879410324),(1161,1053962173800874068),(1163,129208119943341),(1170,34088551882774),(1171,1026913084486623269),(1172,990909029164671124),(1173,1130522268021588116),(1174,8707894651364685938852),(1175,7181475932),(1176,32039670517602759687290884),(1178,8560230603689764896913),(1180,1787975784867373081),(1182,9003002018649834406021),(1184,1103508916728684713),(1186,18112881628078557489898242562666414084),(1188,127008962683053),(1200,116558769324090),(1204,1026937271796375576),(1205,1031445275444158674),(1206,436900846807425041),(1207,1130529414847176891),(1208,3468384250457521315862),(1209,3579060208551909056537),(1210,4058752127206357917737),(1211,69822255308815611099938950),(1212,19608202276104149265840633691672592393),(1213,38386567964061663563784217),(1214,884795),(1215,609132695986992818824632541237),(1216,396351403905458184),(1217,76773209737630265895862390),(1218,963835197349601359),(1219,32039854985043495507607556),(1220,9408965501206054174854),(1221,3691421716),(1222,1153051258791469201),(1223,3959857188),(1224,218255339962372),(1225,1076460377775333541),(1226,391848905669009433),(1227,75566940623001157109244051),(1228,9002970490152766570618),(1229,53330676531225),(1230,3959857172),(1231,55528894382121),(1232,8560118005452541993105),(1233,8191345281055881388189),(1234,4501537039771236974642),(1235,887291046114533458),(1236,11073396786),(1237,463904850171019305),(1238,9445804936811626053724),(1239,1013405584475758726),(1240,105563652882490),(1241,95118293147793),(1242,1941725),(1243,4058752127205888016406),(1244,23575750763100529028571140),(1245,604186980938614244832480403494),(1246,3579082729847171317777),(1247,9003002018649833939091),(1248,9076798002144061595846),(1249,34088551882790),(1250,35667370430758769427669033),(1251,1004372544080232558),(1252,968378385771700377),(1253,9076870067985375895718),(1254,9076770979996407218326),(1255,69823350890544),(1256,73752777004220180550033565),(1257,8560320693827207323812),(1258,864793387331919908),(1259,32039854985043496313012240),(1260,4686022498754260066359),(1261,1031423831812915353),(1262,128105185050676),(1263,4649079464410648657936),(1264,837758600931737658),(1265,7859114700806403817619),(1266,567045152502920110435027959940),(1267,954858789118541908),(1268,9003033546046450606276),(1269,1013428676703101064),(1270,1026920232185536612),(1271,58337054131054968682258568),(1272,968391030155321497),(1273,11879653440),(1274,3246919708542524096529),(1275,9408839395470833500310),(1276,1062977070509334704),(1277,125909182455981),(1278,391859901389021204),(1279,1031443076219551892),(1280,17047183486),(1281,9003002020299303198868),(1282,869292046204256390),(1283,8560158545546373832840),(1284,869295345141883030),(1285,3732416506929425325266455986593936),(1286,105015240040582),(1287,7010591510957722460310),(1288,69823915515782244624121992),(1289,30240126828564),(1290,50583374045204),(1291,70125667260751747770007684),(1292,9445881521099196866743),(1293,56631627382820),(1294,9076626847213192241302),(1295,70124191579785292424700040),(1296,1044961022799683748),(1297,436895896656183316),(1298,753723),(1299,127558718431396),(1300,1040450275608510614),(1301,1148520721598988442),(1302,531485236082286662),(1303,9408668240540568117398),(1304,99517413531801),(1305,9003074085041173471428),(1306,70126146975197199200444552),(1307,23576451838470466994241552),(1308,1031425481348817032),(1309,609123930057148854766536884358),(1310,53330676506655),(1311,8560118009301034098824),(1312,1148524020670529670),(1313,5704687635),(1314,1153045214430232729),(1315,8486529183691675041897),(1316,1022438076189417620),(1317,6899911046515867852950),(1318,1148520721666203798),(1319,572024229395619902),(1320,68010047053911997807755400),(1321,436897548071370772),(1322,8264979114614571147327),(1323,9371810715761507786807),(1324,8560118005450527997989),(1325,75565981279679744934830142),(1326,1148522920890466438),(1327,9408708773487305965718),(1328,9445881518899703799991),(1329,549474892626976794),(1330,9003078578194030895252),(1331,1062977070777671843),(1332,7895936133009253769302),(1333,32439150084116),(1334,15302230123),(1335,1062977070778040533),(1336,1130520617612173365),(1337,106115020029976),(1338,753715),(1339,140204578537635),(1340,69822948237334),(1341,567043036771960732155894726720),(1342,9445881511201578803369),(1343,69825297104947),(1344,571991241496346666),(1345,396363501016621076),(1346,92362869473320),(1347,139653010940059),(1348,499958389490360388),(1349,55617007930405251917725829),(1350,1040492),(1351,218256615301124),(1352,25993897523213369436422148),(1353,59380540940324),(1354,1040449725516931225),(1355,531478637602889778),(1356,9445881511203122495678),(1357,557137400062644536064120102953),(1358,1044952224827121797),(1359,1098995421160874117),(1360,1148522920622030982),(1361,1099007517265797316),(1362,97318121750662),(1363,10805059646),(1364,314473646569893875051563532364),(1365,9003074084491282948260),(1366,414379000178352148),(1367,534845714237491619038409851014),(1368,8560320698775009304709),(1369,127008962683044),(1370,73752924596188818204934349),(1371,1004400035360940166),(1372,1031425481080356997),(1373,311984466314865314643757482000),(1374,572022031244550199),(1375,9445602264932320223377),(1376,73753109063630655013429452),(1377,59380608049188),(1378,127008962699430),(1379,7932928714643804045465),(1380,9003056068993060470917),(1381,1053962173867925638),(1382,6161744002556537618502),(1383,9076653869361651851427),(1384,314473646569682180027600642069),(1385,455615133428830169469295992983),(1386,609137229680181815514833797252),(1387,139648513851450),(1388,3247009808025748152345),(1389,864793389546774592),(1390,6899906537418279641241),(1391,999917878962077875),(1392,15089873544343584096289),(1393,7932955736791659724953),(1394,314473646569695693025506009109),(1395,463901001746030614),(1396,29319956425911907836411924),(1397,15436521574),(1398,4501537032623471943730),(1399,4353931535042644164655),(1400,1144013821423296638),(1401,463906499706937385),(1402,1099008066954502308),(1403,64382199801014222205427859),(1404,134155788370125),(1405,30528919071444748980232217),(1406,8523224517305122979993),(1407,531460494117494822),(1408,29017724903441614231683096),(1409,55529297059881),(1410,414379549934395411),(1411,2056284),(1413,8560320691627646886052),(1414,609122116668419432823647404168),(1415,67077457846357),(1416,454893802491289620),(1417,193135270555792614949463916548),(1418,3691421732),(1419,553993337607725076),(1420,436897548071485460),(1421,31133492715770148257153028),(1422,1040449724577292441),(1423,1013427027301343380),(1424,1837526928123871308),(1425,7084256844975597592617),(1426,1148545463832297670),(1428,8560118009301034123417),(1429,29319919509874975954878481),(1430,69826907979838),(1431,6174449684),(1432,51682885673030),(1433,134705677983913),(1434,1040434329870999715),(1435,1532085),(1436,193135270740291588581002256393),(1438,77078134754982088820949046),(1439,837765198806908986),(1440,9445602264933326987424),(1442,1040476),(1443,1148544911861424294),(1444,5571448183400665096262),(1445,50583441154116),(1446,77379812740001847326671024),(1447,65288783485254154289569928),(1448,1153061707843240112),(1450,792721505616273548),(1451,9408938480160462266546),(1452,1044956624082018502),(1453,5571448186699267104850),(1454,1076465322825826422),(1455,7896044202903877705786),(1456,9999654948),(1457,139650930270334),(1458,1062975419295539364),(1459,1810559),(1460,1148548761762881719),(1461,423386749323616326),(1462,12885426234),(1463,12885655616),(1464,67076987985997),(1466,50583374045252),(1467,11073413173),(1469,55529028624425),(1472,139650930155646),(1473,89070643503128),(1475,123709823656089),(1476,83566776451096),(1477,292185285143130409415026720791),(1478,8449577154240550608935),(1479,7969822190145161560087),(1480,1040453574210543766),(1481,1153061708111863998),(1482,1044961020786090153),(1483,29620711947609596695445539),(1484,9408902454662783312048),(1485,1044961020786090148),(1486,539807145985594446414204797064),(1487,9113493306615820222627),(1488,46732935602201),(1489,20272937941219549022894557490112086034),(1490,729669461565677652),(1491,1153052361323290800),(1492,11274764328),(1493,1153061708850094270),(1494,7969822195093433688212),(1495,1810491),(1496,8191327264457341984921),(1497,46733204037657),(1499,8560320691625230835845),(1500,7932955736791659724959),(1502,6510256187),(1503,48933972172853),(1504,698235057715132394369278263314),(1507,486445941139087396),(1508,95668116070537),(1509,8449410519962276364451),(1510,999917878961954963),(1512,46732801359897),(1513,1112518865702125732),(1515,986391134744920196),(1516,74357608907455764484284594),(1517,25993159635432724009992196),(1518,8523620437),(1519,436897547668693017),(1520,35666780062882019517325337),(1521,50033685340228),(1522,1071984270166999255),(1523,8264871011734195830873),(1524,619044377030187124733630783666),(1525,50583441154068),(1526,4353927054535982620710),(1527,792726454291169416),(1528,9408663734191557648528),(1529,7895936130260004798553),(1530,1067479020399337635),(1531,8375812720143709257879),(1532,3286111874179291240596150509764612),(1533,9408902456312050704557),(1535,14499672300780288917508),(1538,1130524467246309524),(1539,1044961020786155693),(1540,1148547113166889158),(1541,69822948237350),(1543,8560118005452542083217),(1544,1053962173263855674),(1545,128657491853484),(1546,3910916932851065831428),(1548,125908847091925),(1549,1053962173263904832),(1550,1053962173263806516),(1551,14462598670296438546457),(1552,3579064689608527872017),(1554,463926291654434857),(1556,459406197741830160),(1558,631414406587574302241830600838),(1560,572010484828979259),(1561,8449581680389763965064),(1562,1053968771273293926),(1564,8449581680389763965081),(1565,14610393306415957008400),(1566,40878466961410817424006821977403351122),(1568,1099008066954502349),(1569,15033172020),(1570,1053962173263708200),(1571,4686022498754260115515),(1573,572024230804463647),(1575,9408965512754148131006),(1576,21103969179243074555277377280701726750),(1577,35738087710761),(1579,35738087579673),(1582,1153061708850094302),(1583,4021804587618616844308),(1584,53332220174368),(1586,8486515702584170586248),(1587,729669461565677620),(1588,123157450301536),(1590,486445941138989091),(1591,9445881521099734106175),(1592,53330676416537),(1593,70124486763723117422739619),(1594,6789185538380017156230),(1596,51682885672982),(1599,1148524020133961878),(1600,531457195313979417),(1601,35667370430758769427603497),(1603,6789226070776663490694),(1604,9003074083389556687011),(1605,14610172622886114959385),(1606,6510256148),(1607,69823350923296),(1609,564532698138107373520033136656),(1610,51987721358538431929761808),(1611,99517815881782),(1612,53332488683599),(1614,572024230268117079),(1615,1157550457016320096),(1616,15033868384),(1617,17047134334),(1618,572010484829167686),(1619,896315288739037236),(1620,35736879570961),(1621,3246847647099859902472),(1622,105565264257088),(1623,7895737939986670592079),(1624,14228562004),(1626,2576168112700201581438598411264024),(1627,69825297129531),(1629,69823350825001),(1630,2877984841913619259417),(1631,972891882009985093),(1632,31435797948646747076198405),(1634,572024229194113079),(1635,2109588495269298967992738181750792),(1637,7121222423154057019445),(1638,3837386668332997222408),(1639,4095654622005155168305),(1641,4501537032622934810643),(1642,12953493583),(1643,815240603533221972),(1644,1581108),(1645,69519212080070323577438310),(1647,8560320693277451124884),(1648,69825498456095),(1649,8188076117),(1650,216057726263300),(1652,887309743919513732),(1653,77380624392205599041650774),(1655,32039744327098153717481476),(1656,1076430138118160478),(1657,1153061708313116735),(1658,9076622342513851834518),(1659,4685968438514153873433),(1660,77380661308244186231382176),(1661,3579091736497542848537),(1662,1112512817314111641),(1663,1044958823105200264),(1665,571992890495377430),(1666,128654404575399),(1667,454892702778163205),(1668,387348602898497540),(1669,117656267997263),(1670,53330676473887),(1671,102266796204086),(1672,9003002018649834152084),(1673,69823915515782244624154758),(1674,8671001134076987064454),(1675,8707908163813372436644),(1676,8707908163812835106949),(1677,119687235224578136406892576),(1681,9003002018649968648388),(1682,1008901434823671866),(1683,4353854988144777797702),(1684,1031448024156119197),(1685,1026942225304035460),(1686,609131789255712101706524459157),(1687,55617081717386495296479377),(1688,1153061708313092311),(1689,1148548761561784510),(1690,1810554),(1691,9408938480159858057399),(1693,1153052362330144913),(1694,53332153114644),(1695,218256615219220),(1696,9003002017000365129797),(1697,314468809833471633321965903888),(1699,4686004453566807547935),(1701,36875964177441127523450905),(1702,218256615178265),(1703,5071211541165355067697819817230470),(1704,53330676359185),(1705,262472608100391528860559532080),(1706,67076719632417),(1707,14610298741271021862988),(1708,1783492529762345038),(1709,794715),(1710,9113790569483148492948),(1713,193135270740314107678650736649),(1715,15772475607),(1716,193135270371347694958948777988),(1717,8523220020303370723478),(1718,4538430527368699109414),(1719,23576451842971867531247632),(1720,29140413898787),(1721,9445804952208480247977),(1722,35667370430758767548620841),(1724,20272937948650816109852659321869156370),(1725,1153061709118496927),(1728,12550840492),(1729,1108014716520554662),(1730,1031430429688012966),(1731,9408668240540568248489),(1733,91882088771732427979923472),(1734,468429891147571236),(1735,55531981414441),(1736,4353900032388126613551),(1737,9408852906269715611846),(1738,130857454854279),(1739,7969822189595405746312),(1740,65288746528717261757423752),(1741,102816485146648),(1742,3579064711051554848799),(1743,8560081976655388672039),(1744,1787958191875989522),(1745,9445881521098995540151),(1746,884787),(1747,968391031162069145),(1748,7859141738347287961736),(1749,876645),(1752,7986749525),(1753,7969822190145161576581),(1754,7859128216003466666008),(1756,990909029164490905),(1758,1053967671761666148),(1759,38884564093266932654053281404462186630),(1760,8560118009301034107033),(1761,1148555360443310255),(1763,604181238061297200779406622854),(1764,7099155351487940967603626408411166),(1765,864791745782644800),(1766,70126146975193350909526149),(1767,1031425481550143621),(1768,1031438677166071941),(1769,9003002016999425630355),(1771,1026915284315185189),(1772,70124486732196270763475077),(1773,16322195845417702990692356),(1774,745557),(1775,77076917049169904617586839),(1776,1107986675685277831),(1777,7785341243557791547526),(1781,9445881518900173562039),(1782,69826908110942),(1783,1783492529426800718),(1784,9076870068535265927331),(1785,887299847174111366),(1786,9445881513402212679855),(1787,9076640358562769789097),(1788,990910679572750469),(1789,7859123712404174839860),(1791,1144042962843959422),(1792,68010047171014384816431240),(1793,69218973125737003147796614),(1794,941344691298836612),(1795,1099007517265797284),(1796,604181238061297200778131513478),(1797,7859128216003735101586),(1799,47152018080079915230937104),(1800,140204578537530),(1801,1148548759414038623),(1802,74356059205296692592320662),(1803,38387121451959413522022416),(1804,6778789965),(1805,1153061708178972880),(1806,688321261383786147337877004296),(1807,18112881628078557489898240913197645828),(1808,783714856385847430),(1809,218256615219225),(1812,3579064689608527888401),(1813,7896021708000048857174),(1815,1941631),(1816,8707894648066151055508),(1817,1153052362061488304),(1819,950310104816328724),(1820,3394597273064513642521),(1823,9408668240540568117401),(1824,1148555359436677303),(1826,391847256133115929),(1827,69825498636350),(1828,32947139726638968994431054),(1829,9408970003158629277846),(1830,65289927187904619238072468),(1832,995412078766850101),(1834,7248552021),(1835,73752334255336414770339988),(1836,74355727132375418844422291),(1837,531454995149824019),(1838,12819243073),(1839,1582183945549855294934464673742852),(1840,4353679326865300561939),(1843,104465954168967),(1844,1531956),(1846,572013781484757033),(1847,12148080680),(1848,572010484829167638),(1849,463904850170945558),(1850,604184563013161039129321316486),(1852,4685909891718998056985),(1854,56221692011957276891422772),(1855,314465787076142182838189760536),(1856,8634058123376634077242),(1859,4746623650773219385934072639111233),(1860,10201022488),(1863,680091924392255496),(1864,140203236540614),(1865,36876591429803774273183794),(1866,2576168112700459921436119235354674),(1867,116560783188052),(1868,12550848566),(1869,75566940623002805772632227),(1873,332154474455812797205619935741225945235608),(1874,237708063994631476100196450328),(1875,14362779734),(1880,105565667106880),(1883,55616823408919120069165201),(1884,6789163017082942587014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22f2584c425163d 0xcda54dc9191536 0x2f4258fc2090622 0x26c256ccad90dc6) (w 0x1afc54d80d5133a 0x26c633786e48d7f 0x81c064856d14f5 0x23fc4ea899d144a)) (q (w 0x2b6a4eac39f123e 0x2c8c4ea8919073e 0x1afe45e86bf123a 0x27562c5841f1b71) (w 0x14ea53dc66314dd 0x14ee28085050892 0x1afe35f8cad11a9 0x1cc46f7806b1a95))) (q (q (w 0x2b6e0358d4c9537 0x225a591c57f1d45 0x2c0c593c90f073e 0x2cee4b188e5119a) (w 0x2d0e29c87f512a1 0x1bfc26b80650821 0x2fd464440658e0e 0x1a2c348800e96a7)) (q (w 0x15b4282895096e7 0x1d4c20a80c909ce 0x1bec37487c3067a 0x195419983570e5e) (w 0x13844d8435792c6 0x1d4c24380291262 0x25425bcc99d061e 0x83c4a18b79084a)))) (q (q (q (w 0x1a0c10386210412 0x1ba41ab872f0ea2 0xd5e4668b270df2 0x243c593c441112d) (w 0xd5c19b830f16fb 0x2dfe030815686af 0x1d0c61a4b8589be 0x12a419c4bb58e8a)) (q (w 0x2eee18a818f162a 0x1d4c05a855d1af1 0xd4c1c6818f0ea2 0x1cdc1da83150e2a) (w 0x1de25e1c943016b 0x30d42db8d330d6a 0x16de392868d0d2a 0xed435acd0d0951))) (q (q (w 0x3adc5f84bc58052 0x2f3e1bd811d0656 0xca41298d2f17e1 0x13dc0324bd586f6) (w 0x10644c8406589aa 0x2fd61cc890e89ef 0x14c616e85d30a61 0x4fc406819512e1)) (q (w 0x15343e045d38216 0x1cf44ec4bfd897a 0x1cd42b8874e93b3 0x225c5e182449803) (w 0x13345a189629807 0x2ed455082450b6e 0x239442c89d51366 0x14fc43c88cd15d6))))) (q (q (q (q (w 0x300c47d853912a2 0x16de44b853312b2 0x26740be844f121d 0x16dc06480ef01c6) (w 0x49435784d313ee 0x14e443c895912a2 0x2394295853f0a66 0x16de60188fb15d6)) (q (w 0x66c04780211cbd 0x4fc0a28401080a 0xce4188833d0386 0x36c3da87c68d5f) (w 0x1b941c880b302d2 0x15c4400866f0ce2 0x1d4c3a884cd0af2 0xa44a184df0e6e))) (q (q (w 0x263c011830f0266 0x1f1e57588e5133a 0x1f1e3e38bbd12a1 0x1f1a4acc4010772) (w 0x11044878959037a 0x230c40047c7912e 0x1fc428686e50cde 0x7d44b6808f0286)) (q (w 0x28943a885790ae2 0x243c1878c570e6e 0x34415e88970882 0x1eac3578401080a) (w 0x16dc3e388790386 0x2394014894312ce 0x912220cc0315d6 0x23944a188970ba2)))) (q (q (q (w 0x672122c44115d6 0x154432c419d9aa2 0xc3c1c84441884a 0x91447889208b6f) (w 0x134c2a28500848b 0x7e612981f88cb3 0x26323e3c0511b99 0x20433486cd0cf6)) (q (w 0x1ac402467b8982 0x1741c182948fe3 0x2a0c013833c9187 0x2a84567495981ae) (w 0x21640288057106a 0x30e241ac72706f6 0xcac5f849d58aa2 0x2b4241ac057106a))) (q (q (w 0x76c3d649f78e7a 0x2fd444b47ad9312 0x35419c830f1313 0x1844908aeb11ca) (w 0x225a541c95110f2 0x259c42c8781018a 0x2a0c122895f0d62 0x3165be88f11242)) (q (w 0x243c6298c570f31 0x24847118ca9164e 0x22cc43c894311e2 0x31657588e5018a) (w 0x2cea176c2ed1be9 0x61466d487995d6 0x20d45a78e0102ca 0x257c06281d906f6)))))) (q (q (q (q (q (w 0x21e445948f1848a 0x23ec2a988f110f3 0x55c4b388971786 0x4cc122895f12a2) (w 0x2334593890f018a 0x180443c48f18c02 0x23ec4f88c6490f3 0x243c43c805d1786)) (q (w 0x257c478854f164e 0x233243cc0c5048a 0x2f0c47d837b1472 0x2c9c487887912c6) (w 0x1ac44b34879818a 0x2f0c47d8879106a 0x20d6593890f018a 0x225c73f87ad12cd))) (q (q (w 0x9144af894310b2 0x22cc1ab80c50266 0x23ec57588e5106a 0x15b4593890f1786) (w 0xd5e593890f144a 0x35c43cc20916f1 0xce44a88751066e 0x20d445983570a9e)) (q (w 0x2c9c487830f0e6e 0x257c57588e51286 0x1d421abc0c5048a 0x20d639b898f10f2) (w 0x24842b68a251311 0x78c3c38a4506ae 0x257c06283571242 0x161c4f340c5848a)))) (q (q (q (w 0x41c05d42458b1a 0x1fb44c887c50196 0x19f442283d50fde 0x4c0048011102a) (w 0x21459f803d007e 0x202205dc08300fa 0xe644174107874a 0x2cfc00980090022)) (q (w 0xd5e041807d010a 0x15c43c6896d18e1 0x14d42e6847f0d3a 0x166c299884d1bda) (w 0x4400488890386 0x31438683570026 0x2cfc33e885b0e56 0xfc041807d010a))) (q (q (w 0x24008801b007a 0x211439688530026 0x1fb606486ae86af 0x2da43cc39f1011) (w 0x19f41ab883b06f2 0x20c03e8085167e 0x399c386803d007e 0x55c4284357908a)) (q (w 0xde4444882f19fa 0x4c00480111076 0xf401f867d10b6 0x15344f541579cce) (w 0x1844f380410076 0x222403e80850106 0xe1c00980110012 0x4441748978266))))) (q (q (q (q (w 0x2742459c0130012 0x279c44b88b30a9a 0x24008888900c2 0x214041807d0026) (w 0x55c73386f50dce 0x2cfc1ab88450732 0x20bc041807d010a 0x55e00980090022)) (q (w 0x39221abcb7f10a1 0x1d8c54685a10d3a 0x21345c28b450eca 0x170c39888530e1a) (w 0x23361ce8842912f 0x6a44bc8970189 0xf6444488971c8e 0x1cb442981570766))) (q (q (w 0x4c00480110e56 0x21459f867d10b6 0xf401f808300fa 0x39245464157908a) (w 0x293c030884d168a 0x1d8c34e87650b42 0x241ec88890e1e 0xecc39880130022)) (q (w 0x19f442d832706de 0x2e0c0d6803d007e 0xf6444488530766 0x44004832706de) (w 0xfc33e885b0026 0x32d441f4897807a 0x4cc05b837b0b86 0x20944268731112e)))) (q (q (q (w 0xf64444870f0766 0x44004832706de 0xfc33e885b0026 0x25ec5c14825807a) (w 0x10442680131b4e 0x222442183570a12 0xd5e00980110012 0x279c26980070a51)) (q (w 0xd5c67a8b8300c2 0xf64444870f104a 0x216c0ab836f0766 0x4459f83270cfa) (w 0xfc0098009007a 0x214041807d0082 0xdec41f4007908a 0x35c0ec883502b6))) (q (q (w 0x4419c882f0192 0x21340098009007a 0x1c18788450076 0x5740ec882e82af) (w 0x14a619c80c906af 0x4c004803d0022 0x279c2a7830f0076 0xf467a884302ae)) (q (w 0x20c003803f108a 0x26c20abc07d010a 0x67462989d70166 0xce4014884d1aa2) (w 0xd92412c30f031e 0x20fc1bd828b1cba 0x81c2438571104a 0x6c4c787510ea6))))))) (q (q (q (q (q (q (w 0x4c004801102ae 0x210c00387370076 0xfc422803d19ea 0x20964268cbc82af) (w 0x170c57d8b0910ad 0x21404189e7109a 0x4c003882f00fa 0x2fba44bc0090022)) (q (w 0x225c00d8c7105be 0x263c41f80c9040e 0xec18788250672 0x440048061007e) (w 0x209600380131706 0x37841fb8039105d 0x20944218c9706de 0x55c5c1806113ce))) (q (q (w 0x2401e801107f6 0x20c03e803f0026 0x1c1c48845010a 0x44083882e8073) (w 0x20ba083c0130012 0x2e94417415783ae 0xe40838848904b 0x225e26a84788073)) (q (w 0x1cf419c8ae5131d 0xc3c38783bb11cb 0x24083888911e3 0x216c00380130022) (w 0x1e42280390e4e 0x210c41783a71011 0x4c0088009000e 0xe64c58842800f)))) (q (q (q (w 0x210c0818245170d 0x149c0f1837f02ba 0x216c59683c11092 0x20ec29085950b62) (w 0x14e429e885310aa 0xf400888510a5e 0x10401d80130012 0x1c54042808300fa)) (q (w 0x14a2081c52b000e 0xf40088843061a 0x1c01d80130012 0x3d41ab41078a56) (w 0xf42958103020e 0x2400880130076 0x2c4409b8354820f 0x20fc42b830d048e))) (q (q (w 0xe544f58bfd1086 0x27641e08b3f1092 0x1654062885b165a 0x27342908a290e4a) (w 0x41c5c18bf309a6 0x4c004803d0022 0x20c03e80410076 0x14ac0038715010a)) (q (w 0x209432c41078206 0x1b9c39285bf0abe 0x214c09bc9cd0a42 0x41c00d8be70a66) (w 0x44295810309be 0x1040098009007a 0xf409b41038106 0x2400880830082))))) (q (q (q (q (w 0x1452083c4df0026 0x1ecc6778137815a 0x11fc42b820d1b56 0x57428081b70e0e) (w 0xce419b80c90046 0x16542de84d50abe 0x20c01d884d007a 0x4c00480110036)) (q (w 0x41c42984df0266 0x1c540818843061a 0x1b9c0c14107800e 0x1bd40c142458a02) (w 0x26f46b741838e8e 0x1d1c0c182450ada 0xb7c59f83b3051e 0x10145e2840104d2))) (q (q (w 0x21340eb8889070a 0x214041807d007e 0x24008801b068e 0x6dc04d81070026) (w 0xec01e80c902ba 0x210c1868337040e 0x4441780070206 0xc3419c80130012)) (q (w 0x572083c0071086 0x2dc41780ef03ae 0x1c5401d803d020e 0x4c0048011000e) (w 0x41e1d38840816f 0x5741bf818383d2 0xf405b80f50136 0x26e041807d0076)))) (q (q (q (w 0x2de041807d0305 0x2dc0ae8c67105d 0x44004803b007a 0x58a05bc3330026) (w 0xf405b837f02ae 0x4c00880090076 0x55e064898a816f 0x15dc00d41839086)) (q (w 0x2404d885103d3 0x2dd2122c0130022 0x12bc2908853197e 0x9142e585cf0b2a) (w 0x10401d803d036e 0x2404d88510036 0x26e08180130022 0x210c04d815702b9))) (q (q (w 0x1c01d803d016e 0x22fc0878ae88137 0x27343738500816f 0x916020803d09a6) (w 0x210c42b806b1425 0xd5e003870b0e0e 0x284c01081ef17f1 0xd5c2808cd71086)) (q (w 0x133c1aa82c70f32 0x14544b884c50dc6 0x20bc4f3808d0b8e 0x174c05b8141027e) (w 0x4c0048011021e 0x214041807d109a 0x2362b680070e2a 0x21241c983970551)))))) (q (q (q (q (q (w 0x296c66283b306af 0x1bc437b80130db6 0x1c544ec8b3f08ee 0x20c03e8085000e) (w 0xecc1e0835688ff 0x1bdc00380850026 0x11dc59f8b2d0de2 0x216c2df8a8713b2)) (q (w 0x20c03e89cd0e4a 0x14842ca8007010a 0x21421abc041007a 0x6c1ab84778aee) (w 0xd5e00980090022 0x263c39b81ef0931 0x1266003830d109a 0x2cfa293c7830ef1))) (q (q (w 0x20bc4048499073e 0x215c18680d106aa 0x279c38587071086 0x4c00480110aee) (w 0x43c042808300fa 0x40c0038715011a 0x212429388148933 0x444f083b514f2)) (q (w 0xecc00380130012 0x14a443c882e8a53 0x214c08780830b7a 0x26c5c1871506ae) (w 0x4c0048011000e 0x14a450184768a53 0x126404680c90ada 0x1c54081835710a6)))) (q (q (q (w 0x6c04d8b83000e 0x14a600980090022 0x240088c0508ed 0x7a22e9c56d0026) (w 0x37400980090022 0x50c00f87950f6e 0x391418b83190b8e 0x1c08782fb19f6)) (q (w 0x24008801b10a6 0x140423b41e98026 0x174c0f485290dea 0x214c04680c90932) (w 0x4400d856d06ae 0x4c04d8b830012 0x23600387150206 0x20bc42483a31085))) (q (q (w 0x440308aad01aa 0x26c5c1808d0012 0xe8c41741e98026 0xd5e00980090022) (w 0x1b6c64e862d1851 0xf4c29a85150382 0xd54163859b0d32 0x40c722810f061a)) (q (w 0x292223bc0070e2a 0x1dfc32585bd0abe 0x1c8c0418041007e 0x7a44f385090d52) (w 0xecc03e80850106 0x11dc40a80071c8a 0x23442483571086 0x4400d809b1706))))) (q (q (q (q (w 0x341a24cc0130012 0x30cc42b852981a2 0x14542ce85970176 0x391416380410076) (w 0xd54123883f0492 0x2ee003810f061a 0x4fc0a1801f1321 0x2aec1ea81c10fde)) (q (w 0x6ec2e543d5909a 0x2ec26783d5033e 0x12640628249144a 0x39141aa82c708ee) (w 0x21241ab8843061a 0x40c00480110036 0x1c087808d0e2a 0x279c009809b1706))) (q (q (w 0x1f4042808303d2 0x1c1de81088177 0x100c15d87a8833f 0x2440cf834f17fe) (w 0x172c2e7801f0b2e 0x70c089813f0286 0x6c426810f0176 0x26c5c180090022)) (q (w 0x1c38a81030026 0xd5c42440bb811a 0x16542e581c30227 0x234020803d0a42) (w 0x6c04d8b830206 0x67e00480110026 0x149442884c51c71 0x2401e8011139a)))) (q (q (q (w 0x2cfa0ddc0410026 0x1c9442d89d90732 0x20bc0cf88430376 0x16542e581c31092) (w 0xf405d88530a42 0x214041807d0082 0x2e0c00480110036 0x1c5408180130136)) (q (w 0x1a05dc08d000e 0x20ba0cfc0c90072 0x4455681bb99ae 0x7a606480130012) (w 0x27346968e3710a1 0x4c004803d0022 0x32400383470082 0x13ac2af847e8807))) (q (q (w 0x335c42d8a870b7e 0x1654201882f0e4a 0x67c0f488530a42 0x20c020803d0192) (w 0x26c5c180090022 0x26e04681030026 0x1d2442d87c913c1 0x4c00480110e86)) (q (w 0x2c1c05d419f800e 0x20ba046c08d0136 0x1d1423c841f1cae 0x1ba400980090022) (w 0x18b41aa409b8df6 0x145422286e3018a 0x32742cd86990d36 0x1cbc0cf809b10b6)))))))) (q (q (q (q (q (q (q (w 0x43c01f86f90de2 0x198441f409b800e 0x21646148d951c52 0xd5464e862d0d36) (w 0xf441e986e30db6 0x166c73c86990a2a 0x62205dc007021e 0x11142de844d0dd6)) (q (w 0x20c01f877f1b2a 0x21640c4c6a90e46 0x18320cfc3b3011a 0x2caa0f4ca93004e) (w 0x7c2cc44038382 0x210a222c80d1302 0x284c089c1c30226 0x40c00f8021027e))) (q (q (w 0x344089444d800e 0x2fe422681410286 0x91c1248403088a 0x2ec40a8509033e) (w 0x4400d808d0136 0x133c26280130012 0xbec0878355058e 0x1c38a81030dc6)) (q (w 0x7c6b4804a8227 0x1e7c6aa813f0286 0x1c081884d0f4e 0x624046404b858e) (w 0x18342438cee8283 0x105421288571512 0x1a6c3bf86e70a0a 0x1b7c262884d0e3a)))) (q (q (q (w 0x1c1c21741898ada 0x3141248189148e 0x2442e7856d0282 0x70409f8143003e) (w 0x16542ce850b0096 0xbec1aa83b30226 0x131437186db099e 0x2ec40a810f0a12)) (q (w 0x4400d808d0136 0x1c5408180130012 0x1234444404b800e 0x2e5418688431b0a) (w 0x18a441f842506aa 0x443268653148e 0xd1c01f80130012 0x44e31280070e2a))) (q (q (w 0x1bcc5e986c11441 0x1dfc3bd8d630ade 0xc3434d82cb1086 0x1c544268355136e) (w 0x240088815000e 0x4fe21283b30026 0x141434584b5112d 0x2442e7856d1c62)) (q (w 0x199c4dc84570382 0xb1c123883f089a 0x21343838425027e 0x165404d80410076) (w 0x25cc08985150b3a 0x6c05d88150096 0x14242aa80090022 0x1c54081810f011a))))) (q (q (q (q (w 0x4fe0098b83000e 0x5063bc86bd0efd 0x115c0a086e702a5 0x18320a0c0410076) (w 0x19a40a084150e9a 0x70404885cf0ada 0xb1c1a489b90dca 0x17a41d98007109a)) (q (w 0x1edc0584091907e 0x1e541ea8c1f0283 0xc6418a8ce50596 0x26dc36e830d062e) (w 0x17a4226809106aa 0x44c09f885712f2 0x2ec40a84df109a 0x16742ca89730136))) (q (q (w 0x14242aa804b0a2a 0x40c5c1810f011a 0x4400d80070e2a 0x313a048c0130012) (w 0xecc04888590e46 0x165404d80bb102a 0x14242aa804b0a2a 0x40c5c1810f011a)) (q (w 0x4400d80070e2a 0x2ce2048c0130012 0x216204dc007109a 0x10401f824b168e) (w 0x7040a04041800e 0x1042268bf90f2a 0xc5c18c809b107e 0x39141a786dd0dc2)))) (q (q (q (w 0x205426f809105f6 0x12c28a859d0176 0x43c04685090aaa 0x1c38a81031706) (w 0x4c00480110036 0x1c53a82fa8083 0x355439b8aba8123 0x24453a8355058e)) (q (w 0x1c0878715109a 0x70c2e381c10b3a 0x12c28a80410286 0x142405d8555021e) (w 0x40c00d8b83011a 0x2400880070e2a 0x335c01c40418026 0x137c02080c9105e))) (q (q (w 0x2400885090aaa 0xe60038013011a 0xe442985430119 0xd5c5d088428073) (w 0x21440308849000e 0x240088b830072 0x2342a880398026 0xfc01d89ee8083)) (q (w 0x319c1bf815a807f 0xec009803d1086 0x1ad419b404b83ae 0x2224426830d0672) (w 0x1c5400980110012 0x2ef459f88cd000e 0x21402088510036 0x4c417808300fa)))))) (q (q (q (q (q (w 0x2d2a041c0090022 0x10442881030aee 0x4c00480110036 0x275c1fe89bc810b) (w 0x1d5c39984851aa6 0xefc0428ce31bba 0x21344448083077a 0x21442bb8103000e)) (q (w 0x24008801b0082 0x368441f40838026 0x81c4048805007e 0x1d5c19b8733090a) (w 0x21346718b4b1bba 0x15dc0038b05061a 0x20bc041804b0036 0x2402088510072))) (q (q (w 0xe608180130022 0x240088107105d 0xf4528403f8026 0xe9403640418076) (w 0x1e141f28cf90302 0x29e4424881503ba 0x1045c1810f132a 0x1c03e824510a6)) (q (w 0x4c4f0882f0b0e 0x10601c80090022 0x102025c54d0071 0xfc421804b02ae) (w 0xfc0c14041800e 0x20d441f404b800e 0x256441d815b0706 0xec426803d1742)))) (q (q (q (w 0x1c081803f1086 0x24020885113c2 0xe40ee80130022 0x64420040398096) (w 0x267425489250077 0x210c42683b5131e 0x27840038715007e 0x1e00980090022)) (q (w 0x1c4248039105d 0x1e00980090022 0x2102004c5730991 0x1e00388b3073e) (w 0x312008c68b0d89 0x189421d40138cae 0xf62f980c48073 0x31201fc5f90189))) (q (q (w 0x1aa406240418c7a 0x1b632080c48097 0x31203ec6470189 0x191406240838c86) (w 0x2363128266810b 0x212a048c62504c9 0x1974062409b8c4a 0x40e39580c48177)) (q (w 0x312083c6610189 0x1ca406241138cb6 0x50639180c4827f 0x3120a9c25b0189) (w 0x18ec06241818bf6 0x62635280c48307 0x3120cfc6ab0189 0x97c06242458872))))) (q (q (q (q (w 0x95612a80c484b7 0x31212fc63f0189 0x2b1406242659452 0xbee55980c484cf) (w 0x3121a4cb250189 0x2ccc062435796a2 0xf9660480c487ab 0x31221ccb990189)) (q (w 0x3104062443b95ea 0x113661e80c4888b 0x31222bcd7b0189 0x359c06244779b06) (w 0x11fe54c80c488f3 0x31224ccbe50189 0x192406240cd819a 0x133e54a80c48993))) (q (q (w 0x312275cb350189 0x1eec062450b922e 0x15564a480c48a4b 0x8022b7cb910189) (w 0x250406242018c4a 0x108e21180c48b33 0x3122dfcd130189 0x2c74062436d86da)) (q (w 0x17ce72080c48ba7 0x312131c2630189 0x1b4c06245f99d22 0x18a670d80c48bf7) (w 0x31231dca330189 0x25dc062463d9726 0x19066b980c48c7f 0x312321cbfb0189)))) (q (q (q (w 0x272c06246398c72 0x13e02780c48c8b 0x312323ca110189 0x11c40624325864a) (w 0x19266b580c488e3 0x312325cdf10189 0x20cc06246578da2 0x196e73a80c48cb3)) (q (w 0x312160c2c10189 0xdac06242b18562 0x4c609880c486d7 0x312051c0a30189) (w 0x2bf4062465d8cbe 0x113e312844e8cbf 0x312330caab0189 0x2984062402f805e))) (q (q (w 0x1896312867a818b 0xf8e35683e30ef5 0x19ee33484c10da9 0x229469b84f90f59) (w 0x10442098339061a 0x30442c38e110192 0x20e423a846b08e6 0x2fca27cc00701f6)) (q (w 0x13e442846a59b26 0x2054417886b00c2 0x1aa62a6801a89f3 0x2b0447680c90d5e) (w 0x11cc23a8b450ada 0x184428846b0fe6 0x70c29a46ab800e 0x23b42b685870036))))))) (q (q (q (q (q (q (w 0x1aac41c882f01f6 0x14d6003806110a2 0x20bc07d8b6711d9 0x1aae003806110a2) (w 0x8ec47687ed0035 0x1aac41c8b450ada 0x1fcc2068535106e 0x8ee003806110a2)) (q (w 0x2a6c40385591d0d 0x2d143d58809105e 0x208c5468dab0d0e 0x8ec38587071072) (w 0x11ac3f9847308ea 0x1c387806110a2 0x91c1cd848c8477 0x20dc0878a7506aa))) (q (q (w 0xc846a787250282 0x2144476856d1c22 0x104469b88a500c2 0x11d423584731822) (w 0x2512190c0070826 0x1a0c496882316f6 0x34410387330e6a 0x2c543d587530eae)) (q (w 0x1c541908839165e 0x23b469b856d114a 0x104420987f3081a 0x304440a806110a2) (w 0x1c23a846b08e6 0x14ac3528be68643 0xe6e0038411081e 0x14a439a820d1c3d)))) (q (q (q (w 0x29d43a98757066e 0x6a246cdab0f56 0x3244ce86af09f2 0x13fa00dc1330fe6) (w 0x8ec00d840d0d52 0x1c03088510ada 0x2b6c6d587f30bd6 0x6c47687071046)) (q (w 0x184428856d0476 0x1aa227cc0070f56 0x6c27f84f90ae2 0x184428840d0476) (w 0x3a0200dc0070ada 0x11ac2398475133a 0x13fc0648809000e 0x15b400d852b105e))) (q (q (w 0x1c0308851081a 0xe6c5a288148037 0xc821cdc01b0266 0x123451288230e0e) (w 0x1fcc11d8b2f0192 0xe6c00d806110a2 0x2f9c4e8882e8037 0x1c2c09984110a56)) (q (w 0x184428801b1072 0x2ebc190439b800e 0x6c41c870b11da 0xe6c11d806110a2) (w 0x20e403081bb000e 0x150c28f401b8036 0x167c62585ca8377 0xc8674c88e88477))))) (q (q (q (q (w 0x5ac09283791b65 0x22600380888737 0x26ba235c00713c9 0x1c55b4473800e) (w 0xbce00382f288eb 0x1e6a169c00705a5 0x1c51d44f9800e 0x167e0038a408a6b)) (q (w 0x2a822f5c00714b9 0x1c50646a5800e 0xf7600383dc8d53 0x285a208c0070821) (w 0x1c20946ab800e 0x1036003840c8827 0x2f5a175c00705d5 0x1c0bd46b5800e))) (q (q (w 0x1af60038aa482f7 0x33a2360c0071a29 0x1c6f146d1800e 0x1b560038a048da7) (w 0x16fa292c0070a49 0x1c1b645bf800e 0x18fe003863e86db 0x30b20e7c007039d)) (q (w 0x1c05246f1800e 0x163e003858e814b 0x11c237bc007155d 0x1c6434471800e) (w 0x1c8e0038dc68e3b 0x31d232bc0070cad 0x1c75c4729800e 0x1e6e0038dbe8e57)))) (q (q (q (w 0x196a3d6c0071c05 0x1c0e4465b800e 0x1eee0038e088393 0xe3a3f6c0071a9d) (w 0x1c6f9438f800e 0x11460038450901b 0x2b2a411c0071c41 0x1c4c14825800e)) (q (w 0x19600380649067 0x1102298c0070a61 0x13142824007800e 0x284c08780c90a2a) (w 0xcb415182508883 0xa8e5ae836684a3 0x12a241dc10f14f1 0x484044403b8076))) (q (q (w 0x197a41fca8b0953 0xd9232fc37b02a6 0xf7420548418242 0x193432784389087) (w 0xb4435283f4908b 0x1b1c69d81b30bd6 0x37aa168c7770eea 0x1fe404443f58e4e)) (q (w 0x41c04247f98b3e 0x1dd602587749093 0x3c2425c5451c99 0x47a078c375063e) (w 0x3a4238411f848a 0x12c3bb40a38146 0x274c282484d8282 0x214e383842519be)))))) (q (q (q (q (q (w 0x2156009803d0561 0x1d5242bc3831651 0x38c281475589c2 0x8bc01c86ab09a6) (w 0x1743d689d5043a 0x1a8a3d6c4250e0e 0x87440648598596 0x2f64703861909ae)) (q (w 0x1c1c332868b0bea 0x216e19380d28d17 0x21e61bd805d0c7d 0xdb6083805d06d9) (w 0x2b2244bc82302b5 0x198c42948a58cce 0x60412a836a9167 0x22fe3318a2086d7))) (q (q (w 0xd12466c3c10359 0x1872476c31f06e6 0x12e446448fb884a 0x263a487c061129a) (w 0xe7c485891795f6 0x2384487895d1276 0x243e44988c918d2 0x894103898f11c1)) (q (w 0x3962490c90b1192 0x19a46e049418656 0x23244a2c2f91287 0x248648788751242) (w 0x23dc18f81250c91 0x1c4c38a88e112aa 0x2eea324c0290e22 0xdec47088f714aa)))) (q (q (q (w 0x24ec32489210702 0x242c39b890f10ea 0x21d608e8a4c8c93 0xd4a324c6b30c91) (w 0xa458a83390076 0xe9448e403b861a 0x1fe2324c8c90c92 0x192444946b38e8a)) (q (w 0x95c5698a088c93 0x35c19c47f9839e 0x22bc49d8835906a 0x2324692830f0c92) (w 0x9aa47bc893129a 0x9ae1ff840105c2 0x20d247bc8f71885 0x1b9c6ae4835861e))) (q (q (w 0x10942a8846a921f 0x81c4c78846923b 0x10946038b9b11c2 0x211e47b88c90cc6) (w 0x1c44c0840105cd 0x1d60a18a9100ea 0x24c3f28c8b05cd 0x2384581890a91ef)) (q (w 0x23244498ca1073e 0x211c4ae8649115e 0x1fc63f888008c93 0x2b6a423c39f10cd) (w 0x1fc44be48938f56 0x199448048af931e 0x353448682070e0e 0x241c45d81351126))))) (q (q (q (q (w 0x1eac030866b115e 0x15e429f81c318c2 0x14442d448938ae2 0x23c4b686370286) (w 0x7bc17286a300e2 0x353441087e91062 0x1e5c23389871636 0xaf42bc8571026a)) (q (w 0x3443d584051336 0x14fc0148c610d5e 0x120440045118386 0x1d4c2e7848d0e6a) (w 0x70c63085110eae 0x25c08444818a7e 0xaf429f81c30b9e 0x346c2bc8d56891b))) (q (q (w 0x1294317451198c2 0x15dc64c45a98942 0x23264998539115f 0x13e423985b50bc5) (w 0x154c33186cf05da 0xbb63c08693097a 0x2386331891d14dd 0x240601486530b51)) (q (w 0x134c60c8d291645 0x2ff42a68aa30072 0xe2485c707084a 0x2ff42a685851a46) (w 0x242e383890b084a 0x1e0453e847305b9 0x2dfc49942dd897a 0x27e430b88c288e7)))) (q (q (q (w 0x251c23989150606 0x33fc22d803905ba 0x154c3d6805d097a 0xc0c42b42dd8cca) (w 0xdec58a88ee8f5b 0x1741478293040e 0x16ec09181b490af 0x14e44c2816f82de)) (q (w 0x1c2d289331206 0xb7c1bd828911de 0x23bc0648bce8513 0x8bc58a833d0fe6) (w 0xa241488207043a 0x222c41183ff0766 0x215c16f82f10d7a 0xa402e87ad122a))) (q (q (w 0x14fc5ef42898cca 0x3243418e308b77 0x24cc4ce897d084a 0x222c1cc85771206) (w 0x24543248c990ada 0xa24436853f0b76 0x2452144c9470c92 0x18429e89850a62)) (q (w 0xb74436890b1266 0xa419989470512 0x18dc11f87690cca 0x229c25284a10052) (w 0x193c2d442899202 0xa260148289127e 0x144a16ec0290ed1 0x14c625184a10a66))))))))) (q (q (q (q (q (q (q (q (w 0x21b448a80611265 0x1a4c17689fb14f6 0x24fc16e89471182 0xb7614485e70bd2) (w 0x240a176c9a9117d 0x179c17646379a6e 0xa242f4893f0dc2 0x14e42bb85c88513)) (q (w 0x127c144893305db 0xa2616e86490946 0x19f216ec769128d 0x54c1608b690a3a) (w 0x144c48188ef126e 0xa4371830f061a 0xa2402584a30942 0x1c1c114866090af))) (q (q (w 0x4fc122807c917f 0x5c00787f280fb 0x125468b49018032 0x15362a686489217) (w 0x19220eec1dd0c91 0x153c32447858f0a 0x1e1e3c386488a9f 0x19220edc1db0c91)) (q (w 0x161c32441d983b2 0x1e063c086488b0f 0x1922259c4b30c91 0x161432445898b12) (w 0x16c62d886488b0b 0x19222d6c5ad0c91 0x16d432445af8b5e 0x16ce2d986488b6b)))) (q (q (q (w 0x192225ec4bd0c91 0x175c32444bf897e 0x154e2a986488baf 0x19222a3c5470c91) (w 0x150432445498a92 0x17562ea86488a83 0x19220f1c1e30c91 0x1604324457f8afe)) (q (w 0x16ae2d586488b03 0x19220e9c1d30c91 0x73432441d183a2 0x7960f28648839b) (w 0x19220f0c1e10c91 0x176c32445e58bca 0x177e2ef86488bb7 0x19222f0c5e10c91))) (q (q (w 0x178c32445dd8bba 0x16f62e185bc8bc7 0x37e22e1c5c30f11 0x19945ca46498aa2) (w 0x20ce04088328f13 0xf8a490c5831345 0x1c6c4ec43e38f06 0x252638d8abc9277)) (q (w 0x1eb208fc54b023d 0xfac33f47ad8cd2 0x1a6638c86988cff 0xcc238cc3830ff1) (w 0x64c6a3433188da 0xbd61fd82f48327 0x332a1e6c73d0799 0x1c6c4fb47f987f6))))) (q (q (q (q (w 0x154c0f185e4929b 0x25565b5893692a3 0x67c366495d8a8e 0x17224afc08905e6) (w 0x258e251849f0ada 0x259e25184a11661 0x116c22c8489001d 0x25ce0158e0e92e3)) (q (w 0x1b3a4bbc5b10bf9 0x259c4994979897a 0x131c297851292cf 0x1c942d88c5c92f7) (w 0x261612281ba9307 0x26262698289027e 0x8b411b80f51c09 0xbec238845908a6))) (q (q (w 0x4c2a680a3084a 0x12cc2c285da8147 0x1dec38982dc88e3 0x11e40c486a9126e) (w 0x178c2bf8901169a 0x11c405d84bd0bb6 0x1c442d446a98a9a 0x1aa44cac64f0bd2)) (q (w 0x1c3c3b446a9927e 0x2a8c2bf89009347 0x12f421286630bb6 0x1aa4383854d08e2) (w 0x26a611187f28d53 0x251a4d7c9a3128d 0x1cc387871312ee 0x118422f807900ee)))) (q (q (q (w 0x159427e497788c6 0x27a457c49b18abe 0x2a8c4d889010b0a 0x1c1c2a684250cc6) (w 0x31fc47749b98d52 0x1da4082810f128e 0x14dc25184a10a32 0x16a62f485a89397)) (q (w 0x16a41ab84f91181 0x12f43b489470b6a 0x1aa44bb89b9127e 0x27462d882dc939b) (w 0x91423c882508a5 0x274e25e854d0b56 0xa0e36682830109 0x62404485af1201))) (q (q (w 0x116c20f8283033e 0x1534354814908a6 0x16142f24149897a 0x2244d881a71202) (w 0x1534354805b0886 0x1c8c19f872a80b7 0x15942d78a030e0a 0x117441285670abe)) (q (w 0x1040cf818300b6 0x12f42a6870b0d52 0x209422e40418292 0x1af417885af00b6) (w 0x1c2c35480410d9a 0x1060a484bd0a9a 0x1b3435e85b505b9 0x229c25e80410312)))))) (q (q (q (q (q (w 0x273432686550c9e 0x1aa44bb89b9127e 0x18a43418ac28083 0x19541088769128e) (w 0x16e25e828912ee 0xb720a4c2f91181 0x16c453814906ae 0x10446c8289097a)) (q (w 0x26e449f86a912ee 0x268c3c089468083 0x144c49b40418082 0x3ec28284c509a6) (w 0x127c2e4856d1116 0x16e02084a30942 0x14fc2fe84a710d9 0x1dc039852b0a66))) (q (q (w 0x118c230845f00f2 0x60e02d81498082 0x1020d3c707084a 0x131431b42839932) (w 0x1104289898f11de 0x222c49b8db910da 0x1284141856d1832 0x109401e87070946)) (q (w 0x236414482fb040e 0x13c4c9433f834e 0x21b403e84990ba6 0xcfc299853f0bfa) (w 0x117c03c807700e6 0xf4020846308c2 0x109414482fb0026 0x222a027c1a711b2)))) (q (q (q (w 0x37b44a341a79b72 0x13e25184a5009e 0x2f220d3c56d034d 0x99416d84590246) (w 0x2ec03e8499048a 0x110632785a8867f 0xac2f98a7111b1 0xe64481810f11de)) (q (w 0x1042dd89151116 0x126449b85190887 0x128c25080bb0096 0x10429f8769128e) (w 0x16e385805a894f 0x14fc253828911b2 0x69c14144a78082 0x5220d3c4a710da))) (q (q (w 0xcfc14488d90e16 0x69c29985fd09a6 0x117c03c807700e6 0x1544020846308c2) (w 0x14c20a4c4a710da 0x3ec49b8501098a 0x17e44458499087e 0x251c2b6804b0176)) (q (w 0x127c2208ded0b92 0x24fc02084a3094a 0x69e3858149009e 0x39c087828510d9) (w 0x1fcc4778355126e 0x222c24c843f047e 0xac41b5813110ae 0x251c0db804b0692))))) (q (q (q (q (w 0x128c2528ded18c2 0xa2405d84270082 0xa1632a87c28507 0x69c46c8283114e) (w 0x52420a804f127e 0x1da40258946834f 0xa0e14480bb0932 0x11e4158c5611049)) (q (w 0x110419fc13f048a 0x236438580f50a02 0x14ac027893f0506 0x134c0a4853f10da) (w 0x1040d385330bfa 0x1e403b845f08c2 0x196a0a4c46300e6 0x11042a186eb067e))) (q (q (w 0x69e0a4804f127e 0x91413282b117ed 0x23641448181007e 0x52437f86f3034e) (w 0x2f43f641a78a86 0x99405d89b116b2 0xa244c4803f048a 0x13f438086f90de6)) (q (w 0x1bac2a186ff0a06 0x9940c188d884cb 0x60e0a486eb034e 0x60c49b853300b5) (w 0x110c4a3405b8082 0x129425085191bda 0xa2402085330946 0x140c07187f2834f)))) (q (q (q (w 0x69c4368551153e 0x16c46c82890302 0x24dc0a486ff0dd6 0x258c4df405b8306) (w 0x278a0d3c0410aa2 0x222c073817308de 0x60401f87f3104a 0x1c0425184a10512)) (q (w 0x60c49b85330292 0x5ce02d84270082 0x21b42dd89cb1229 0x11040c087f3034e) (w 0x16c213817311b2 0x1040c189370a66 0x524375804f127e 0x251c4b988ee8083))) (q (q (w 0xa4387871511b2 0x1e403b80730082 0x106231846108be 0x13e02088af1265) (w 0x133a02dc78105b9 0x1842fc886d0dfe 0x251c0208933122a 0x91438a88ef0e1e)) (q (w 0x117c23087130bfa 0x118c039807900ee 0x1c3c4a387830e22 0x5ce02088c88293) (w 0x12fa02dc14900b6 0x2245e4845b05da 0x128c24f856f0246 0x152c12280411266))))))) (q (q (q (q (q (q (w 0x2f2425f845a8293 0x5cc2a585b30112 0xf424c82db0292 0x526009824504ce) (w 0xbca0c1c22d052d 0x9962f181a78b6a 0x12840a48b31126d 0x52602089330946)) (q (w 0x2452141c04112cd 0x104499806104c6 0x21b414185fd04d2 0x1dc22f84610292) (w 0x26bc231807300f2 0xac638a876884c7 0x136c20884231201 0xf942d8851f09b2))) (q (q (w 0x5cc2a382b1128e 0x99c292825511de 0xa0c2fe813f048a 0x117c03c807700e6) (w 0x2454009846308c2 0x24cc0a4886d00c2 0x52613188a70082 0x114a11bc2371351)) (q (w 0x98e1228547097a 0x99e122854708a5 0x32ba141c5b50ef5 0x10449984a304ce) (w 0xb6e02784bd0176 0x14bc29c82630bf9 0x117c03c807700e6 0x104499846308c2)))) (q (q (q (w 0x27c71942638176 0x11fc48086a5096a 0x12c12284791a62 0x1c544a385fd11de) (w 0x1dc039870f0e26 0x118c230845f00f2 0x176a04fc0bb00b6 0x342c2a385e508ea)) (q (w 0x12c0cf89470e62 0x123c24886c50d9e 0x9144aa419f80b6 0x24cc25184a108b6) (w 0x67c016895d0082 0x10449984a30942 0x13e02780bb0292 0x13e02782db013e))) (q (q (w 0x10449988af0979 0x16cc169404f809e 0x176c2f286c50d9e 0x116c016848f0922) (w 0x91405d84bd04c6 0x14ac29785390bfa 0x1e403b8073009e 0x24cc231846108be)) (q (w 0xb60a4805b0082 0x13e0a781470689 0x18448a83a31c1d 0x1dc0398bb110da) (w 0x118c230845f00f2 0xa2446c80411266 0x4ba04fc547005a 0x178a027c1a3009e))))) (q (q (q (q (w 0x136c0278147897a 0xa2446c805b0dda 0x151c56f8521005a 0x1c9416e404f813e) (w 0xb4388804f0a3e 0x19542d4404f8a8e 0x1b4c11b88a7127e 0x251c392851f09b6)) (q (w 0xa2446c87110ed2 0x110449f409f805a 0x27c0274149846e 0x1c440a4404f8a8e) (w 0x27e016828911b2 0x23620a4c9950059 0x53e016828919aa 0x198c2ed890b15a9))) (q (q (w 0x3c409284bd18ba 0x184239886d128e 0x324c384814f122a 0x1dc039809f0292) (w 0x118c230845f00f2 0x236402d80411266 0x2f34396802d0512 0x7942f1409f8a8e)) (q (w 0x74c2f1414f897e 0x148c480812f0966 0x1de437d87430e8a 0x151c02d82b1128e) (w 0x1b52097c09f11de 0x78c0b1840b0246 0x222091c54700ba 0x148c094819f8d5a)))) (q (q (q (w 0x1de43bd812f0df6 0x48c15889470e4a 0xb414488d906fa 0x151c0a7809f11de) (w 0x194c6ba412380b6 0x1c4425284a10253 0x167c16e412f805a 0x53c09788a70246)) (q (w 0x151c016871100b6 0x11ca091c09f11de 0x16442ed412f8082 0x2d5c30f8421087a) (w 0x23437b83230bee 0x199c4ed8295059e 0x151c02d8709045a 0xe0402e809f009e))) (q (q (w 0x24cc030886d114e 0xb414488d90082 0x48c48a812f128e 0x23bc0a48c930252) (w 0x1cc25284a1013e 0x118422f807900ee 0x2744016871108c6 0x222027c02d0e22)) (q (w 0x25ec49b405b83a6 0x24cc25184a1009e 0x5cc01687110082 0x10611689ec805b) (w 0x22f2027cd0f19c5 0x2a5a039c86100c2 0x131c29e84ed0c06 0xa0a03bc3150e26)))))) (q (q (q (q (q (w 0x12fc22a40798d6e 0x48e6fd8880813f 0x4a64478bd110b9 0x1792097c1530c89) (w 0x7ec04841498966 0x1f241208bda82e7 0x2c4a0d1cc0b14f2 0xb458d4237805a)) (q (w 0xa2601688d684c7 0x2012158c02d0f31 0xb43d342d3805a 0x1ee016807a85b7) (w 0x1e7216ec02d0f51 0xb459042ed805a 0xd2601687da867f 0x119a1bec02d0f2d))) (q (q (w 0xb44eb43e5805a 0x10f601688068847 0x30ea21fc02d1001 0xb45d14441805a) (w 0x117e01686d68887 0x354a230c02d1add 0xb46ac4463805a 0x11be0168dee88cf)) (q (w 0x358a239c02d1c2d 0xb43e64475805a 0x126601685d088ff 0x3a920e3c02d038d) (w 0xb4570449f805a 0x128e01685ec8943 0x1f8a1e7c02d079d 0xb458044a5805a)))) (q (q (q (w 0x136e0168c8a894f 0x350a290c02d183d 0xb44c34525805a 0x79e01681e68a63) (w 0x1e322b0c02d146d 0xb43084565805a 0x15be0168afa8acf 0x24c22d4c02d0bfd)) (q (w 0xb435745af805a 0x676016819c8b77 0x2de22e8c02d1535 0xb405a45d3805a) (w 0x7d601681f4816b 0xea2f6c02d122d 0xb4135403b805a 0x17e6016883484d7))) (q (q (w 0x1fc22fec02d11ed 0xb409a45ff805a 0x4d65bf88dc805b 0x33ca308cb7f111d) (w 0xb7c27c83ff0b6a 0xb8c21146378f02 0xffc2008559032a 0x1fdc1694195965a)) (q (w 0x15e420dc41b0c8b 0x4fc26989848cb7 0x1abe0a087748d53 0x18ea008c1890021) (w 0x2ec4e946b78026 0x134c09f82450376 0x16142bf8dfe8377 0x1b4e2128c191546))))) (q (q (q (q (w 0x1b5e26a857f12d5 0x9c63838e0704e1 0x1e1c0f281d312bd 0x3d41bf815e8e47) (w 0x1641ee8ae28e57 0xde40f181630736 0x161c6dc439b824a 0x3a5c4474769884a)) (q (w 0xe7c4474775920e 0x10fa3cbc9070f1b 0x1a823ccc4870cda 0x40c097479d905a) (w 0x1b940598338825f 0xa403586050626 0x1b3c3b586c88f4f 0x66405787928ed7))) (q (q (w 0xf3c33885b70716 0x1e5a057c0230412 0x253c3428481099a 0x6664558665020e) (w 0x2144352832b0a69 0xdec14a805100ae 0x65a3c9c72717aa 0x16dc37281978a1a)) (q (w 0x23c0a186710cde 0x32c25285ff12da 0xedc1dc85710af2 0x266c3a98339080a) (w 0x1e4c43881550386 0x1e34483830f0e6e 0xbe410380290332 0x66647987591156)))) (q (q (q (w 0x143639285b10ef1 0x15823c6c66912f1 0x16962d284010126 0x1e5e34a868d1225) (w 0x175e25f85d71085 0x178a3d4c399120d 0x12f422d47c9897e 0x19b415f84228f9b)) (q (w 0xffc04987631896 0x121c398870f0802 0x1cc448c8a8d0ea6 0x1f8e1e0813a8fb7) (w 0x376c0a18b8b00e9 0x1f941da808f12da 0x1ac62b8401094a 0x344108820d1b22))) (q (q (w 0xce419b84050196 0x17a42f681550386 0xc3c01481330c9e 0x16b41d9899a80eb) (w 0x1fc63a286af109a 0x25f40ce83b50331 0x32c62b8401131e 0x231418781c30672)) (q (w 0x199459e87788333 0x110c45583b3076a 0x1d4c4be8487015e 0x26744c782070e6e) (w 0x1a4c1878c570f56 0x6642d688c5129e 0x254c3a287f100ea 0xeec3ed40758aae)))))))) (q (q (q (q (q (q (w 0x1d62ab83fb00ea 0x6760e981e50111 0x2cb20e9c4f90d95 0x12c36541e58e1e) (w 0xecc2cf89ab097e 0x1fc602586408fb7 0xa3228fc5b10a3d 0xdcc0a9810705f2)) (q (w 0x123c2c847f3844a 0x19a41818b4c8b23 0x20063348a7c8fef 0x178a402c31f1c7d) (w 0x16c40a783e300b6 0x101c141405b897a 0x7640b2414f85e6 0x16e2a3805a8507))) (q (q (w 0x1d0c3a28af91225 0x201e0ed80888a8f 0x231241ac59f0ef5 0xed401d484385f2) (w 0x81c3c988f310af 0x270c479486d931e 0x81c1478793047e 0x1743328cb111ba)) (q (w 0x32c446e898f10e2 0x21445d28bce9117 0x1e4c1bd8a35045e 0x223c44583b511e6) (w 0x1e4e438805d0cca 0x2e9412b811d112d 0x28d43e3829310a2 0xec479488b86f6)))) (q (q (q (w 0x1e4c4a983bb1116 0x32c446e887100ba 0x1e4e44788430cca 0x1e340cc849912a5) (w 0x210c3c988c50d26 0x244a0ccccb111ba 0x5540e185cf1126 0x1b3c3c684af096a)) (q (w 0xbe409980750f2e 0x32c446e8907118a 0x21b44a940758cd2 0x19a403a887112d2) (w 0x237448388c505f2 0x241c45581991962 0x209c3d7829880eb 0x11942ae86890b6e))) (q (q (w 0x28944be8487015e 0x263c58182090e6e 0xc3c03a833918a6 0x1d665888dd120e) (w 0x1a9c62e85b503a5 0x1ddc25f86a48333 0x16fc08e86468533 0x136c0118990896b)) (q (w 0x26743d582b903e2 0xe2c1ff8401131e 0xefc23a438b861e 0xcda23ac34f06aa) (w 0x29d439984850bfe 0x37743a98b4b0eae 0x37c40a45bf9486 0xe040c1464781d6))))) (q (q (q (q (w 0x9419e41838e12 0xbc40464027804e 0x1443e380f10522 0x8b43848381001a) (w 0x8b61a48362811b 0xd8e083815308ed 0x11de33484bd08b9 0x175a141c0ed0505)) (q (w 0x97c36445d78f0e 0x7642a985e484bf 0x105c2984793897a 0x1d3c36c860d0f62) (w 0x2e5a3cbc92f18da 0x2644251820b062e 0xa6c16183508417 0x1f8410581f70482))) (q (q (w 0x1a1c1f282d30a62 0x33320fbc92f0f2e 0xf0401d429b85c6 0x1e5e2cd896c8947) (w 0x1ebe3c381e30815 0x1e723d8c39710fd 0x1ce428984370ffa 0x14cc52787670db6)) (q (w 0x2542e447398b36 0x144c31687388f3b 0x29fc1a882c90db6 0x1c542998a4f0ece) (w 0x15440b247398b36 0x18ac64e476780ba 0x143c339462b8db2 0x1b7c31585128a1f)))) (q (q (q (w 0x143c1aa45138b36 0x1b8c1a585148a1f 0x145633686a08697 0x247c44a83a51195) (w 0x172404a81c68c57 0x1e742e540958b96 0x172e11788a4838f 0x14cc5b581c71851)) (q (w 0x15dc1a58ca51d2a 0x166c2998715098e 0x1cc439c83d107a6 0xbbe17781ce838f) (w 0xf2c46983991101 0x19ce39c83c111aa 0x1b7e3c883951d61 0x1e4639c83cb0782))) (q (q (w 0x144c313862d0a1d 0xd2c1e883d31852 0x43c20185190b36 0x19b43a8434b8b36) (w 0x143e3c886728807 0x1ce2289c6bf110d 0x14cc2cd8ded0696 0xe6442e434b8e2a)) (q (w 0xf041a5886910ce 0x223a1a5c7390796 0xf040e389190f52 0x4da0e3c7390796) (w 0xcfc3dc80db0166 0xce454680230cda 0x2542bc8571066e 0x4cc0e384df1bda)))))) (q (q (q (q (q (w 0xf44287830d0696 0x166c39c83c107a6 0x1b1204ac7150a66 0xf2c4724137897a) (w 0x1c543d8830d110a 0xd2c25188868697 0x64c049847e8697 0x273c20087630d3e)) (q (w 0x1cc438a83c1035a 0x24ec2d0845e8327 0x1b7c1e5831514f2 0x2d1454684870326) (w 0xd2c4408133012a 0x154c5d641938e62 0x43c53c86de8697 0x6b21e8c19310ba))) (q (q (w 0x1c8467b834f0c5a 0x43c29b83d10782 0x22121a7c19310ba 0x221c53c83d18f62) (w 0x43c1a788811a06 0x17021a7c19310ba 0x11b425985e10366 0x117e25e85e487a7)) (q (w 0x644252446d8a9a 0x60412a807c8323 0x11fe0f087c884ab 0x16c423f86a50a19) (w 0x146625f80888a1f 0x16fa2e0c1e70dc9 0x1042313c5390aee 0xe425a462d89ae)))) (q (q (q (w 0x19ce02e89f113aa 0x1afe0f081d10111 0x150426987250a3d 0x20bc079888e8a3f) (w 0x3234194832b174a 0x56c1bd87af0192 0xa2c38c835d06b2 0xd661bd805d0606)) (q (w 0x250a2dec55f0b79 0x58a204c37b0812 0x177236fc37b00ba 0xf8455f4739897e) (w 0xd66204835917e2 0x2102177c2ef0e31 0x189238cc6d5080e 0xdec5a083dd080e))) (q (q (w 0xdb420482ef06b2 0xd6633288e285df 0x1be037849707a5 0x9fc02b83dd06c9) (w 0x1ba13fc2ef06f6 0x175c3be82b30316 0x9fc0ad80330f0e 0xbbc50481cf06f6)) (q (w 0x56a037c3dd0602 0x62e1bd8a09039e 0x62a13fcc310a9d 0x28fa159c11d01c6) (w 0x2a746cc86ab0daa 0x281c0e7837b0aa2 0xdb44f880390566 0xc061ef88408567))))) (q (q (w 0xdec0fd8719147d 0xe433d41fb85de 0x48409283d38112 0xdb401b80330316) (w 0xf763348a0705de 0x223a037c54900dd 0x214408e818b01be 0x19a40fd82b307ba)) (q (w 0x9ec1bd87ae83f7 0x2f7444c42b385de 0x32469e8a6887bb 0x2b8c12982b307ba) (w 0xace0c581fb06f6 0xc9c41c8a6b13c1 0x32412982070656 0xce17783430066)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257818525302825),(3,1044961021926867097),(4,50033685340180),(7,128657491853445),(8,9445791439210440949862),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,729663412841750553),(19,4630945797),(20,974901),(21,1148535015250239645),(22,217710416633932),(23,77078097816448050262253670),(25,58337423110974088615764117),(28,14362927207),(29,35738289102901),(30,15369789542),(31,15772442726),(32,99517145063524),(37,17114718310),(38,70124486732194071404748933),(39,837769592759296054),(45,1153061706769375328),(47,756688309946753156),(48,5704785945),(50,69218862436267560658968708),(53,1787984580960362514),(54,9076870068534930620518),(55,5152269363642292419615573585084512),(57,105564660236373),(58,1153038065322328129),(59,269901457151274476547743096852),(60,77380661362271436223537248),(61,222654191878160),(62,1044959372793659494),(65,9076870068534930358374),(66,1071984267951915110),(68,11678236816),(70,70126146961678702662951015),(72,783718705347706983),(74,69825498636343),(76,75566940623005555088785586),(77,100067035111527),(78,9408659227293394673689),(79,7969885260330617077856),(81,1031441424803741792),(82,74357387487971836664553625),(87,20272937941218943932754914324347396117),(88,45860840600734714319908656366332616726),(90,4362559543),(91,240188478393688630332139708436),(93,1908838),(97,109413689352324),(98,9445881518896750977126),(102,125906229502054),(105,9408681751889541742758),(114,9002839869818506813587),(120,9003042532902390931589),(128,954852741670437013),(129,16577388646),(131,15637749862),(132,240188176235921611682650202128),(134,436896994691325960),(137,128108473950310),(138,7969952807180618244249),(139,688330328327437770552456183826),(141,959369535638675603),(143,1108003716101988454),(145,959365687549272116),(148,954848893110493234),(151,1071982617677865062),(152,1148542162075721830),(154,954862085572403252),(155,1153052362330144864),(157,3283813213184631152665),(159,16577650790),(160,17114783846),(163,1153043564894355552),(164,9445723876418326364256),(167,9445881514499107070048),(168,9445764404414980137129),(169,100616656707686),(170,116558433886297),(171,9999671349),(172,55617340003333672759754888),(181,7969961814379738636420),(183,631414406808953235628243525785),(185,783718705347731559),(186,8191345281055680061597),(189,986391133604241540),(190,122606016749714),(192,15235047526),(193,1031423831812808851),(194,55617339989819574940057736),(195,572022030372397118),(196,16040943718),(197,58337423065929295108145288),(199,549474892626935839),(200,1807988106798842437648),(201,702645663032860727),(202,2576158205552999150080870182141993),(203,3505286743604634804247),(204,633902378211976196341974278240),(206,106114550341728),(207,140203772854416),(209,2576106197865068673442598728384516),(211,1148540513479434336),(214,69825834000446),(215,9076626847213796245663),(221,118211795009632),(227,954832946501181495),(228,824258248953856158),(230,88521357631584),(231,106114550341785),(232,88521357598816),(233,9445804952206936744094),(236,88521223381088),(237,88521223315552),(238,106113677893728),(239,8707894651364685750405),(240,88520954880096),(241,106113677860960),(242,8523595838),(243,6913024085),(244,3984965150914137309189),(245,75564874330933331513000077),(250,1955575573485734535184),(251,160630559199379336801074936049536822558724),(252,70126146975197199670255779),(253,7121267464102697042004),(254,9076653869361651818659),(256,94019519832167),(257,619038634411056911275171012764),(261,8052366703741283899272020667547652),(265,130307430506668),(277,12483657851),(278,4649079464413601824814),(283,16624427273292065200537604),(285,38387896309796549945917471),(286,4706083584322330994628697533776004),(290,14430036070),(296,8338770590665645785251),(298,1044953322392674406),(300,1067479020399337619),(301,100616522457190),(303,71335183583371458252169318),(304,139652339499127),(305,3800475185030400983044),(306,633902377105045428038010142816),(307,8560257638483480068192),(309,29016618026726400930799632),(312,8560320698775345209508),(313,468400752277372933),(319,65592084716189600811827259),(321,65288783476246955034738784),(322,55529901039657),(324,269902968419026785197199867908),(331,9002839869818506780819),(332,633902378359595186577259028576),(333,31435871632023757810442248),(337,4990064553454429348398346990993526),(338,1058448727910678691),(339,534847829968333896031388483717),(344,217706389553168),(345,42206903841697113589581660126924947592),(347,35738289037351),(352,1148526768912932966),(360,633902378359595186579071369408),(361,217710416576588),(362,105565196386324),(365,213858098855952),(366,215507366297616),(373,106114751766686),(374,224853215133712),(375,869295344739188889),(377,12953460894),(378,7121222428106892681269),(381,125908376911974),(384,7121271975399778410649),(387,57430765657765662059315344),(398,12080070708),(400,12214288438),(402,70124191570778093102628966),(408,73753109117679898526916813),(413,1044949476048150661),(415,224307486343244),(420,216061149134924),(421,6789163015433339699296),(423,85770430505015),(427,1153061706299474022),(428,1049437680566042676),(432,117659891580986),(433,1108014713231712358),(434,855785096552431766),(437,140199075274854),(438,869295344739098726),(446,220459195646028),(453,4501298322049729994777),(455,70124486718683272657010846),(461,7969961819877565210720),(464,1581237),(483,531457195314110505),(486,572022027821924399),(487,32947139699608022897991717),(488,12953288762),(489,7896089264743507017831),(490,134701919838310),(493,73753182891143744341843988),(497,140202632290479),(498,222658218901580),(506,1153061708312830135),(508,7084410011900531949695),(513,8188190827),(518,108312768168068),(519,109412279795844),(520,116009349562500),(521,124805442584708),(525,3911115113777477492740),(529,3911115109377417396240),(533,1053968221517553861),(535,9003042553245503996052),(536,1026937276964839556),(538,21878194247),(539,21878325319),(540,9408902454660233035878),(541,1099008066819752038),(542,3911142140323983687756),(543,490950640211279948),(544,1783495275789672464),(545,2474723869777703130305468794388498),(546,1099008066820087910),(550,40878466949001495932560044426695204946),(551,77075920906967278381351015),(552,9408668240540568199334),(555,1153061709117907046),(559,1153042465382727776),(560,2398360486598624477200),(561,32040113293503725050454064),(563,217711490449505),(564,74355837817346209709605008),(565,69219378967641615043338372),(566,1153042465181401184),(567,217711490408545),(568,9445732883618118344800),(569,4685927911613991731216),(570,2393485282060431514285922089877513),(571,972885282994061408),(572,15772344422),(574,117658280968250),(575,9445732883614091321440),(576,311992930234601781033416589337),(582,29319845731924024863629337),(585,125358554259597),(588,572010483352559669),(590,6862999513176230756384),(591,29016618026729150850777112),(592,1842025578270933025),(593,69823350890549),(594,220701673193193488),(595,3542202739855123136536),(596,824254399589310608),(597,1842001386934575125),(598,7932955738440927092889),(600,184723389906960),(601,14027432032),(602,8449433037409784758374),(603,31435797930614756380803096),(604,125908376985769),(605,1053962173263577112),(606,1712224),(607,14026940512),(609,9003002017000364482581),(612,1071974920156921958),(614,454916892638224408),(615,968389380887748710),(616,14647120165776485146642),(621,1783461189653897241),(622,66195256380948201331654803),(629,842268249416818790),(632,9003042532902391062676),(635,14647169704821623373842),(636,11879686302),(639,990910679573102740),(643,382835107532316680),(645,129205167038566),(646,9445881521097653338208),(647,633902378359460065942309118048),(648,119687567288489461315674144),(649,12885426217),(650,1648378493828644910),(652,114910643339360),(653,4021768548372814381060),(655,1148536116775272544),(656,1765446791144415257),(658,38387305887873854989656080),(659,9408965512753543913662),(660,454892702778204165),(664,3911115109376611991556),(666,74355948493304303560368272),(669,633899053296965304949021212820),(672,119311441764448),(675,77078282364961830410551380),(676,119311441272928),(678,14564368480),(679,119311307055200),(681,14563876960),(682,125908376985702),(688,2398355985198087471120),(689,9445881518899032973502),(690,477431043960963088),(691,3542058614219740479497),(693,9408839397670125191322),(695,3726674680892707086361),(698,105557411667988),(703,121510733455456),(704,121510732996704),(706,121510330736736),(707,121510330343520),(708,121509793472608),(710,121501739647029),(711,7859263336088862007444),(712,995415378645000348),(713,604186074244222532060219474068),(716,1103500118488064102),(719,140200686117008),(721,7231884875401056583813),(722,2398355985198423097384),(723,12913288357932669026334),(724,36876591398278578089705542),(725,122610245099616),(726,140202699612256),(727,3911092591379750338564),(728,140202699579488),(729,122609976205408),(730,140202699120736),(731,549471593689333786),(733,3579064702804546494484),(734,1004424227301081185),(735,50583441154101),(736,4501537035371714068530),(737,141304291393633),(741,1099004218327769221),(744,4685927911614461452306),(745,36876259271292665987350532),(746,122610110439520),(748,9482567811772752035991),(749,9445732885817342951520),(750,8191345279406278180960),(751,9445732885817342558304),(752,9445732885816805687392),(753,9445732883617782431840),(754,9445723876418527690848),(757,140200551866512),(758,454916342882410521),(761,1148555356886458470),(764,46733204037673),(765,75566313294082264026914918),(766,1783452393560875033),(767,32947139699608022897958930),(776,116558702567489),(777,3984965149812410720297),(782,1062977070777794724),(785,553993337607725124),(787,6510256181),(788,1153061708178784358),(789,15301640256),(790,117112149655684),(795,9408911431621575180353),(796,8449437548707738624102),(797,9003074085041038983270),(798,1153061708111528038),(799,6789226070776260657254),(800,9445804952204587901030),(801,9408902456309097799782),(802,178677753790540),(803,9371675658906017898622),(804,120960574496901),(805,9076870068531105128550),(808,495452590638030889),(811,73753182891128349166551142),(812,574464024742419781414476505113),(813,32040113307022221789143044),(814,7010591510958192271462),(815,824251651548455014),(816,9003074083387744747622),(825,1031441424938508441),(829,108864805871761),(830,1148520721598955670),(831,77380661137087606228795546),(837,74357608907455762940706985),(844,4685909892270431715350),(848,1648378493627318318),(849,1648386740300103726),(850,140200551833744),(852,122060220833894),(853,8560262116790984835204),(855,1153061709118423142),(856,69825834000443),(857,77380661402819776862339216),(858,120409074065540),(859,1099008066820014182),(860,12483657820),(862,11879653534),(863,95668317397088),(864,1058471818124632210),(872,108314177724548),(873,628947292992290364756107182176),(874,106114751733918),(875,1031444725688344672),(879,7969817691493806317718),(888,77076953929147253691629712),(891,65288783476256301152149640),(907,572024229798092847),(910,828762948092854430),(911,67103352950386161659338793),(912,3247018808627530489881),(913,8560226105037402456160),(916,828758000290529438),(917,65289853441459620326613142),(924,8191345279403056832608),(925,4501537032623069241394),(928,7859092191055073935493),(938,549498533872033813),(941,9261296970277437530260),(942,1031419432960991365),(947,7859141730651176378516),(948,1031441423193546848),(949,9408902454661239791792),(951,125354862477370),(954,14227767354),(957,1153061708313116862),(958,62870636635070971071570060),(960,17249067104),(962,141304358510688),(963,17248559200),(964,125907236135081),(965,3689528979070252105732),(966,1153051258791469152),(967,216056316706820),(969,1153042461423247456),(970,220454363217924),(971,4685909892270431543313),(972,499959488733487194),(973,4746650890291373614996738452693138),(977,3252489),(978,240188176051341563911030865924),(979,14647264293610085326885),(981,3556974611),(982,106114214838425),(984,12953542812),(985,3099206139966084235268),(986,3252501),(988,3350805),(989,73752592536779443454361757),(991,3252503),(992,1031443076219535558),(993,468429891147571241),(994,3219739),(995,70126146975193350909665413),(996,9445732883614561083488),(997,3350811),(998,1044953874094424160),(999,1153052360450637993),(1000,35667370430758769427734575),(1001,3252517),(1003,3252519),(1004,3350823),(1005,42540468463932275369824750559830622249),(1006,69826908110910),(1007,9003074083387409195077),(1009,4685873850826881409049),(1011,36876591371251481760382997),(1013,3350833),(1014,619044377583661507287331520658),(1016,9445881513398253199462),(1017,824258249222332518),(1018,1062975420436258964),(1019,77379406898120326785802409),(1020,869289846576422965),(1022,3252551),(1024,1153061706299465897),(1025,4095654622005155168302),(1026,9408668240540769443993),(1027,783714856452989024),(1028,94568872820868),(1029,6494033124647932264501),(1030,108312969625746),(1032,102266795630643),(1033,99516876472360),(1034,1144003375592931454),(1036,1031441426414936227),(1041,95668317429913),(1042,128657491927237),(1047,89070912028804),(1049,1144002826306986102),(1050,9445881514501053358224),(1051,963859390498111574),(1052,810737003167514676),(1053,572004985391734809),(1054,1062977070777917636),(1055,455617249233495442757501714565),(1058,9408902433218614861925),(1059,779209057398898712),(1060,1071965574308085862),(1061,64987621946024667106189460),(1062,1153061709118160998),(1063,9076766462650938220691),(1064,954852191243370580),(1065,8560320695476474380436),(1066,140203101831270),(1067,35738087776309),(1068,1648386740300103743),(1069,1148520721666203814),(1077,729666712316706840),(1079,1031445275444158612),(1082,9408681751889541537939),(1084,824251651145801830),(1092,864780198695960640),(1094,128657491853468),(1108,9003002017000365547668),(1113,1031445275242430612),(1119,8707894644215175782502),(1121,8560158541697680441497),(1126,69825834000439),(1133,9224227823599723126931),(1136,1062975420436258948),(1138,4686004453567076147250),(1142,9002835366219215044756),(1144,69823350923317),(1149,1062977070777933988),(1154,9002835366218879410324),(1159,1112507869512106132),(1161,1053962173800874068),(1166,1031449123533037700),(1168,999919528095211677),(1170,34088551882774),(1171,1026913084486623269),(1172,990909029164671124),(1173,1130522268021588116),(1174,8707894651364685938852),(1175,7181475932),(1178,8560230603689764896913),(1180,1787975784867373081),(1182,9003002018649834406021),(1184,9076626847212990832787),(1185,828759099802157209),(1186,828757450534715545),(1188,69826370822199),(1190,4685738737340166479893),(1192,9445723872019474489440),(1196,48384216309765),(1200,116558769324090),(1204,1026937271796375576),(1205,1031445275444158674),(1206,436900846807425041),(1207,1130529414847176891),(1208,70730720718609487263498373),(1210,4058752127206357917737),(1214,884795),(1215,609132695986992818824632541237),(1216,396351403905458184),(1217,1153061708111732832),(1221,3691421716),(1222,1153051258791469201),(1223,3959857188),(1224,218255339962372),(1227,75566940623001157109244051),(1228,9002970490152766570618),(1229,53330676531225),(1230,3959857172),(1231,55528894382121),(1232,8560118005452541993105),(1234,4501537039771236974642),(1235,887291046114533458),(1237,463904850171019305),(1238,9445804936811626053724),(1241,95118293147793),(1242,1941725),(1243,4058752127205888016406),(1245,604186980938614244832480403494),(1246,3579082729847171317777),(1248,9076798002144061595846),(1249,34088551882790),(1250,35667370430758769427669033),(1251,1004372544080232558),(1252,968378385771700377),(1262,128105185050676),(1263,4649079464410648657936),(1264,837758600931737658),(1265,7859114700806403817619),(1272,968391030155321497),(1273,11879653440),(1274,3246919708542524096529),(1278,391859901389021204),(1279,1031443076219551892),(1280,17047183486),(1281,9003002020299303198868),(1285,3732416506929425325266455986593936),(1287,7010591510957722460310),(1289,30240126828564),(1290,50583374045204),(1292,9445881521099196866743),(1293,56631627382820),(1294,9076626847213192241302),(1295,70124191579785292424700040),(1297,436895896656183316),(1298,753723),(1299,127558718431396),(1301,1148520721598988442),(1302,531485236082286662),(1303,9408668240540568117398),(1304,99517413531801),(1306,70126146975197199200444552),(1310,53330676506655),(1311,8560118009301034098824),(1313,5704687635),(1317,6899911046515867852950),(1318,1148520721666203798),(1319,572024229395619902),(1321,436897548071370772),(1323,9371810715761507786807),(1324,8560118005450527997989),(1327,9408708773487305965718),(1329,549474892626976794),(1330,9003078578194030895252),(1331,1062977070777671843),(1334,15302230123),(1337,106115020029976),(1338,753715),(1339,140204578537635),(1341,129757741859029),(1342,9445881511201578803369),(1344,571991241496346666),(1346,92362869473320),(1349,55617007930405251917725829),(1350,1040492),(1351,218256615301124),(1353,59380540940324),(1355,531478637602889778),(1358,1044952224827121797),(1359,1098995421160874117),(1361,1099007517265797316),(1363,10805059646),(1364,314473646569893875051563532364),(1368,8560320698775009304709),(1370,73752924596188818204934349),(1372,1031425481080356997),(1377,59380608049188),(1379,7932928714643804045465),(1382,6161744002556537618502),(1383,9076653869361651851427),(1387,139648513851450),(1388,396363501016621081),(1389,1787984580960264210),(1390,6899906537418279641241),(1393,7932955736791659724953),(1395,463901001746030614),(1398,4501537032623471943730),(1399,4353931535042644164655),(1400,1144013821423296638),(1401,463906499706937385),(1403,64382199801014222205427859),(1407,531460494117494822),(1409,55529297059881),(1413,8560320691627646886052),(1414,609122116668419432823647404168),(1415,67077457846357),(1416,454893802491289620),(1418,3691421732),(1419,553993337607725076),(1420,436897548071485460),(1423,3557105699),(1431,6174449684),(1435,1532085),(1442,1040476),(1444,5571448183400665096262),(1445,50583441154116),(1446,77379812740001847326671024),(1449,73752924587170621149184163),(1450,792721505616273548),(1453,5571448186699267104850),(1455,7896044202903877705786),(1456,9999654948),(1457,139650930270334),(1458,1062975419295539364),(1459,1810559),(1460,1148548761762881719),(1462,12885426234),(1463,12885655616),(1464,67076987985997),(1465,130307497607301),(1466,50583374045252),(1467,11073413173),(1469,55529028624425),(1471,116556756066369),(1472,139650930155646),(1474,8523522113),(1476,83566776451096),(1478,8449577154240550608935),(1479,7969822190145161560087),(1486,539807145985594446414204797064),(1487,9113493306615820222627),(1490,729669461565677652),(1491,1153052361323290800),(1492,11274764328),(1493,1153061708850094270),(1497,46733204037657),(1499,8560320691625230835845),(1500,7932955736791659724959),(1502,6510256187),(1503,48933972172853),(1504,698235057715132394369278263314),(1507,486445941139087396),(1508,95668116070537),(1509,8449410519962276364451),(1512,46732801359897),(1514,77075773301490041740353689),(1516,74357608907455764484284594),(1518,8523620437),(1520,35666780062882019517325337),(1521,50033685340228),(1524,619044377030187124733630783666),(1525,50583441154068),(1526,4353927054535982620710),(1528,9408663734191557648528),(1536,7248552027),(1538,1130524467246309524),(1541,69822948237350),(1543,8560118005452542083217),(1545,128657491853484),(1546,3910916932851065831428),(1548,125908847091925),(1549,1053962173263904832),(1550,1053962173263806516),(1552,3579064689608527872017),(1554,463926291654434857),(1570,1053962173263708200),(1571,4686022498754260115515),(1573,572024230804463647),(1576,21103969179243074555277377280701726750),(1577,35738087710761),(1579,35738087579673),(1583,4021804587618616844308),(1587,729669461565677620),(1591,9445881521099734106175),(1592,53330676416537),(1593,70124486763723117422739619),(1596,51682885672982),(1600,531457195313979417),(1601,35667370430758769427603497),(1604,9003074083389556687011),(1606,6510256148),(1607,69823350923296),(1610,51987721358538431929761808),(1614,572024230268117079),(1615,1157550457016320096),(1617,17047134334),(1619,896315288739037236),(1620,35736879570961),(1621,3246847647099859902472),(1624,14228562004),(1627,69825297129531),(1629,69823350825001),(1632,31435797948646747076198405),(1634,572024229194113079),(1635,2109588495269298967992738181750792),(1639,4095654622005155168305),(1641,4501537032622934810643),(1644,1581108),(1648,69825498456095),(1649,8188076117),(1653,77380624392205599041650774),(1656,1076430138118160478),(1666,128654404575399),(1668,387348602898497540),(1670,53330676473887),(1672,9003002018649834152084),(1676,8707908163812835106949),(1677,119687235224578136406892576),(1683,4353854988144777797702),(1685,1026942225304035460),(1688,1153061708313092311),(1690,1810554),(1691,9408938480159858057399),(1693,1153052362330144913),(1695,218256615219220),(1696,9003002017000365129797),(1702,218256615178265),(1704,53330676359185),(1709,794715),(1718,4538430527368699109414),(1720,29140413898787),(1728,12550840492),(1731,9408668240540568248489),(1733,91882088771732427979923472),(1734,468429891147571236),(1735,55531981414441),(1736,4353900032388126613551),(1739,7969822189595405746312),(1740,65288746528717261757423752),(1741,102816485146648),(1742,3579064711051554848799),(1743,8560081976655388672039),(1744,1787958191875989522),(1745,9445881521098995540151),(1746,884787),(1748,7859141738347287961736),(1749,876645),(1752,7986749525),(1753,7969822190145161576581),(1754,7859128216003466666008),(1758,1053967671761666148),(1761,1148555360443310255),(1764,7099155351487940967603626408411166),(1765,864791745782644800),(1767,1031425481550143621),(1768,1031438677166071941),(1769,9003002016999425630355),(1771,1026915284315185189),(1772,70124486732196270763475077),(1773,16322195845417702990692356),(1774,745557),(1775,77076917049169904617586839),(1782,69826908110942),(1787,9076640358562769789097),(1791,1144042962843959422),(1795,1099007517265797284),(1797,7859128216003735101586),(1799,47152018080079915230937104),(1800,140204578537530),(1801,1148548759414038623),(1802,74356059205296692592320662),(1804,6778789965),(1806,688321261383786147337877004296),(1809,218256615219225),(1813,7896021708000048857174),(1815,1941631),(1827,69825498636350),(1829,9408970003158629277846),(1830,65289927187904619238072468),(1832,995412078766850101),(1834,7248552021),(1837,531454995149824019),(1840,4353679326865300561939),(1844,1531956),(1846,572013781484757033),(1847,12148080680),(1848,572010484829167638),(1849,463904850170945558),(1854,56221692011957276891422772),(1860,10201022488),(1863,680091924392255496),(1865,36876591429803774273183794),(1869,75566940623002805772632227),(1875,14362779734),(1883,55616823408919120069165201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdec0198a5f0565 0x15dc03740338316 0xbd41d78647168a 0xf8412b81cf04a6) (w 0x7ec177834307b2 0x95c0e781630316 0x2202019c03306f6 0x94c1a1803318ce)) (q (w 0xf4a019c2ef0316 0x4740908125101a 0xdb412b82530066 0x19a4149403385de) (w 0xcc1bd83010daa 0x1be0648c8c8067 0xaaa019c05d0065 0xd9437383e91c0e))) (q (q (w 0x1af417c8121035e 0x8745e581f9059a 0x62e1bd832904a6 0x37620e7c2570111) (w 0xca45f841f980a2 0x566174815883f7 0x5de0bb8a4b0111 0x31c1f486f506d1)) (q (w 0xcac52581770112 0x5de1f48088818f 0x14402b81fb106d 0x1d941e684a683f7) (w 0xeec39e870f0932 0x3a9c46f847d061e 0xcc48d895b0266 0xc143e342ab9122)))) (q (q (q (w 0x373c0538dd08567 0xb361bd883e814f 0x1daa174c98f11bd 0xc141b487290c2e) (w 0x2fc46c3811d00fe 0x10a43688449106e 0x2941bd8667146a 0x1c9c02e84b50072)) (q (w 0x172c41b42ef8556 0x2fc438086ef0656 0x28d401c82ef0cf6 0xdec02e8667096a) (w 0xb3c16642ef8556 0x81c44882950522 0x20dc01c867b066e 0xcac194813111be))) (q (q (w 0xdec380830b063e 0x54a14ac05d0556 0x2fc4228867b0072 0xa56155837b052a) (w 0xa52166c70b11d9 0x36a421842958cd2 0x9ec3b543018016 0x1c9c08e83690502)) (q (w 0x15c18084890922 0xbbc155832b17e2 0x28bc38e829506f6 0xaac1bd832b023a) (w 0x20341bd871c84f7 0x2fc403f829504f6 0x2a2c44842818556 0x9ec206828106ba))))) (q (q (q (q (w 0x9ee14a837b04ae 0x1b0c35286fd0eed 0x1c9c1828b0d0d76 0x7ec40682910516) (w 0x1c9c1bd827b1282 0xba213dc2950556 0x242458682071c56 0xca412981fb01a6)) (q (w 0x1c9c1bd827b002a 0x319c75b40158556 0x152c72641fb9102 0x1442a5816084f7) (w 0x9ea140c12506f6 0xcc14088890656 0xdec3968125143a 0xcc06f888684f7))) (q (q (w 0x221a06fc01504f6 0x9ec06f888901d6 0x1cb40928a1d0066 0x221206fc01506f6) (w 0x2ef44f0427b977a 0x223a13dc27b1516 0x287413d88511516 0x95c256872d109e)) (q (w 0x4944f8837b06ca 0x784183427b802a 0x5ac2918db30b66 0x2b8c381827b0a92) (w 0x54396812506f6 0x9ee0f0816282d7 0x49436f428180ae 0x100406f4295802a)))) (q (q (q (w 0x5ac14a81b70766 0x23745bf88e681bf 0x542a580de82d7 0xf9c13f88d2802b) (w 0x56c0d288330112 0x9840b588e701e6 0x1441d980150a12 0x1a9206fc37b054e)) (q (w 0xdec00680df03f6 0x37e73e88e6801b 0x15440b14261802a 0xfa404480571066) (w 0x1c34393816b04c2 0x2bda130c37b143a 0x6ac04483f71066 0x1c9c0b580e313c6))) (q (q (w 0x20e419589410e1a 0x34019837b04c2 0xf9c1f880de801b 0x56a006c015001a) (w 0x22044118c6700ba 0x94c06fc25706f6 0x37c1b2400d801a 0x361bd800d141e)) (q (w 0x234c01785e9152d 0x361c6fb87010616 0x25a447188e70e4e 0x131c284837b0266) (w 0x37e00a871311ba 0x23743938e7111cd 0x29c0e782908357 0x28d401c8839045e)))))) (q (q (q (q (q (w 0xdec02e8667096a 0x48408e80150a12 0x48406f8088839f 0x114206fc00d039e) (w 0x239c006837b06b6 0x19ec01b872884c3 0x14241bd88790072 0x20400680150242)) (q (w 0xdec567883901be 0x5408281ab023a 0xd7c1304037801a 0x4cc0e78969006e) (w 0x94c49a4037801a 0x154454e845b1072 0x142401c805706f6 0x5401b800d023a))) (q (q (w 0xdec35e8292806f 0x484334805d04ae 0xdc31f40df801a 0x37c04480570cd2) (w 0x36006812106f6 0xde0c587c71071 0xda06fc37b0d7a 0x303c5f8403786f6)) (q (w 0xd641bd8329043a 0x1c9c30089411072 0x2fc20d5c37b11ce 0x20e4195811d03f6) (w 0xdec47381ab04a6 0xd640c581fa8357 0x1f320e7c60106f6 0x5fa0fdc05d0aa6)))) (q (q (q (w 0x31c0ec81d10afe 0x135c4f1815f0a02 0x4d42a7870701c6 0xd640c588390656) (w 0x73c300800d06f6 0xd6406f40c78356 0x1804063811d0242 0x1e041f98078818f)) (q (w 0x153c01a816b0c3a 0x4840e88db302b6 0xdec1ac803701be 0x1440058601001a) (w 0xa2a005c0c7045e 0x78404482570d7a 0x342a78d9702ca 0x89c45b403786f6))) (q (q (w 0x61445b4037806e 0x47401b883900f3 0x153c1bd81611b2e 0xcfa01bc05d001a) (w 0x292c1d440c78fb2 0x58c0e88089030a 0x153c019837b0502 0x38c41c80ef001a)) (q (w 0x37e02e803701e6 0x17406f812100f1 0xdc07980e31072 0x343c0403786f6) (w 0x4cc01b896911ce 0x16d40cf40798016 0x1a9437e87770ef2 0x239c393800d17e2))))) (q (q (q (q (w 0x2c099803712d2 0x124c33d407980f2 0x1af425f80390152 0xdc00a850910f2) (w 0x78402b807f0016 0x12a2005c00d00f2 0x1a943808365005e 0x54284837b17e2)) (q (w 0x282a006c1530206 0x32c2017c07f0342 0x57c2a88ca316fe 0x48418f80e1005e) (w 0x57a017c375100a 0x5cc081403795e2 0x328a03cc36506d2 0x214206fc375100a))) (q (q (w 0x15445bf89690446 0xd140ad815f00a6 0x4841ba831f0266 0xbe0d280df005e) (w 0x38607680f50c21 0x25a2017c0df005e 0xd1209ac70b0e12 0x4d4017807901c2)) (q (w 0xdd418f813301be 0x108a017c121010e 0x19b464140799aa2 0x1e843cf834905b6) (w 0x2f2413d40df8092 0x3861af82d90112 0x27c0b184331691 0x27e0448bc903c2)))) (q (q (q (w 0x3c411982231011 0x586260833a826b 0x8f20b1c66903f5 0x1af4394808902c2) (w 0xfc34041618cd2 0x5ae0ce840a807f 0x1e140b541738f0e 0x5fe6ef8a4c82d7)) (q (w 0x2e605c810f09a1 0x5cc2cf87730f91 0x5ce3c386ad033a 0x67e1fd802b0759) (w 0x293c6258cbb093d 0x233c39e83bb0802 0x212c4638713033e 0xdd41c4813301ea))) (q (q (w 0x166c226419f863e 0x231a0d0c4c70a5a 0x69629788610736 0x2b8c563802f01c1) (w 0x14ac29788c7002a 0xc7c0398375117a 0x73e3c0884c8357 0x4d20d5c5390355)) (q (w 0xa0c43f41358e12 0x74603983750aa6 0xc7c384806f0689 0x176422a406f86ea) (w 0x1cbc1ce81650ef2 0x1ae406485950866 0x105463c85170ea6 0x4140d58b4b17d6))))))) (q (q (q (q (q (q (w 0x233c393837506d2 0x1c4c18f84df16fe 0x1cc4e488c7098e 0x7860e88577117a) (w 0x9d43bf80df0095 0x16542ce85970e5e 0x1d4c32a84170c06 0x2d2c00e8e5518f2)) (q (w 0x4d44048d511196 0x18410381fd1026 0x4740828367047e 0x233c393837506d2) (w 0x1c4c18f84df16fe 0x37e2bb89c9118e 0x1ff434d8631086d 0xb4c30386030efe))) (q (q (w 0x37746d587570b2a 0x2d2c20b8c790a2e 0x1bc1a288cb0dd2 0x15dc0f0814b01be) (w 0xd9c11f81ab03a2 0x1c9c1ba8369020a 0x22f426f8b7f119e 0x231c2638713063e)) (q (w 0x2022037c0731392 0x1bc0298bc904ba 0xc7c1b38369023a 0x1c9c0398375100a) (w 0x22f426f8b7f119e 0x1bdc5de855280a7 0x2f241f588bb075a 0x233c402805307e2)))) (q (q (q (w 0xdd445e84df16fe 0x154c070405380e6 0x14e02988b680df 0x226c0cf8e691175) (w 0x37e45b8551022a 0x153405180390f81 0x1e0428640a3897a 0x2f642c28c1281c3)) (q (w 0x65208ac6d71832 0x1c5c5a2869d090e 0x1c3c35887510ec6 0x22ec467873d0776) (w 0x22dc43f8e690056 0x226c45e8053118a 0x52e2a687ba826b 0xeec10d899b0b0e))) (q (q (w 0x3ec46788ed0b1e 0x218445d83ad0056 0x22f4385837301be 0x22dc02988c5026a) (w 0x41c12a402b9cd2 0x60405d807c80a7 0x168421e407d84b6 0x4d66c088b681bf)) (q (w 0x67e01583330755 0x2fc46c3807f02c1 0x67c193802b0666 0xe402e860106f6) (w 0x58644d80150a12 0x94c40486691539 0x36a400a85090072 0x36320d5c05d06f6))))) (q (q (q (q (w 0xa4422c8207082a 0xc4c013851a83a3 0xcdc6c68bc70622 0x6ac33481d083c3) (w 0x58446789690aa2 0x22f4015864f0072 0x54284837b0266 0x58644d805d0c02)) (q (w 0x54c08389a108d1 0xdec0cf81610206 0x8bc40441619136 0x11a402b8c0f146a) (w 0x26820d5c37b1282 0xd920e8c89b06f6 0x9420bbca4b02ee 0x4740448809043a))) (q (q (w 0x2ae40e881770242 0xdec0cf81ab0de6 0x19940b088cb1136 0x5de44d81611196) (w 0x226c0b086651195 0x19cc5bf88c48357 0x584465889b117a 0x2fc4159880883a3)) (q (w 0x6ac0e888cf10ea 0x584465817704a6 0x67c193889b06f6 0x2024117804c82c3) (w 0x6a406086f10d7a 0x2934682839302fe 0xfac19380d31b0e 0x21fa026c6650e8e)))) (q (q (q (w 0x214a0bbc665176e 0x21fc24680e70ada 0x70c240840508ca 0x17ec33288611336) (w 0x58403988c509ae 0x226c0cf88cf0e8e 0xec20d4c8bd0056 0x6a43c0867f02e2)) (q (w 0x233c0bb801b0666 0x226c0cf8073118a 0x58443088bd0056 0xb5c2de8b6882e3) (w 0x19fc51587810552 0x49c6e9812b0182 0x5c413e86150cfa 0x13400d84d71a6e))) (q (q (w 0x21840bb8707117a 0x233c393889b0d16 0x1cc462819f064e 0x1354138404d82c2) (w 0x1342fb821d1a6e 0x1c1c0cf889b0cca 0x233c0b08073118a 0x376c1888d70809b)) (q (w 0x2fa428240c18f56 0x1654269872d02ea 0x32464e8761118e 0xa42b885bb0f32) (w 0x23143838601064e 0x2d142b6887f0e62 0x5844308073151a 0x22f4015804d033e)))))) (q (q (q (q (q (w 0x1c142fb814a824f 0x1bcc53d412b8e0e 0x49c54686830256 0x13443f8b450ada) (w 0xc9c0b08073118a 0x1a2c2154127833e 0x199437a84d5107a 0x1be44b786188257)) (q (w 0x2a34341812b024e 0x19944628707064e 0x584039804d1136 0x1cb408a404d833e) (w 0x14fc29b88c709a6 0x67c193804d0a56 0x58403988c510c2 0x456164824c809b))) (q (q (w 0x1e3c31786330faa 0x7841888433042a 0x19a419c84530f56 0x3242cc864f0bd2) (w 0x161425984ff09fa 0xa41a38c13104a 0x134465889b0056 0x231c269853f0a56)) (q (w 0x1cc46288610a6e 0x81c152412782c2 0x18cc0f0801b047e 0x154219887f01ce) (w 0xa427f847708a6 0x12f4334852b117a 0x14fc0dd85e90c9e 0x4ae29b88c7118a)))) (q (q (q (w 0x45631781150c65 0x1e3c3fd87d5086a 0x286c10a820d0f56 0x17a432785370052) (w 0x6ec09584150297 0x231c29f88c51136 0x67c01583470a6e 0x2184039804d1196)) (q (w 0x21fa093c12702c2 0x21fa095c53f0b0e 0x4ac09385ab02ea 0x14fc29b88c709a6) (w 0x1cc4628861033e 0xb1c15b412782c2 0xafc1ff412b849a 0x12f436441718596))) (q (q (w 0x2a342e882df0d06 0x5c426d86a3080a 0x1f5409586310d36 0x78410a820d0f1e) (w 0x20b46d5864f0bd2 0x4ae01487ab15b6 0xecc0478e8f06dd 0x136c202840105ca)) (q (w 0x21840cf8327117a 0x49e3f2812702c2 0x233c0bbc78106ad 0xaf44cd81ad097a) (w 0x1d1c0e741a985be 0xecc1e188cf0357 0x49c0d483ff18e2 0x2b6c095810302a6))))) (q (q (q (q (w 0xac1a386690f56 0x21840cf889b117a 0x134465816100e6 0x8fc5f68152809b) (w 0x139427385be824f 0x195410887c3067a 0x784015804d0257 0xac02686550422)) (q (w 0x388c17085fc82c3 0x34da0cfc40107fe 0x18c40bf85e709a6 0xfd410086530d36) (w 0x8fc3938269018a 0x36720d4c32701a6 0x7d40e8c5790962 0x70c6388d1b05c2))) (q (q (w 0x233c0d487810a7e 0x32a4711880f0882 0x4cc1c38029033e 0x1c1c02682690666) (w 0x18446281611196 0xac20d4c8bd0056 0xee41db8ca91c46 0x6a445d819f833e)) (q (w 0x136026802b117a 0x11ac26a83311825 0x15444b586491546 0x6a63838663084a) (w 0x140c34884d51825 0x2a8c1038b610fea 0x198c2128551000e 0x232c383804d10c2)))) (q (q (q (w 0x143a003c02b02c2 0x231c09285b11c96 0x14ac29c852f0f02 0x21845bf85bf119e) (w 0xac00388c5009a 0x1e4c43f402b917a 0x231402688610aee 0x136015856d000e)) (q (w 0x15dc5bf8781119d 0x1340b0c8c5117a 0x19fa003c0070056 0x1c1c45d8d370bee) (w 0x1354341821312fa 0x1e0c3a287790ad2 0xae393800707c2 0xe6469b82030cfd))) (q (q (w 0xf843c18779064e 0x32429d404d8e4e 0x135402688bb133a 0x16e417985690ac6) (w 0xf843c187450ef2 0x1360158727000e 0x193c4c68dd703c1 0xac02687071196)) (q (w 0x370c2dc86b305e6 0xf843a28779109a 0x231400387830e4e 0x28942ad85fe8057) (w 0x1a1437280b3131e 0xc3c01483390ea2 0x2ce45d804d8e6e 0x1e0c42685e90732)))))))) (q (q (q (q (q (q (q (w 0x304c0fec87f08f6 0x1c1c50c88cb0d4e 0x1c3c183e10dd2 0x1c1f081fc8407) (w 0x7f43a380b283fb 0x368a059c5e908f6 0x1320fec7830e86 0x22ec098889b1b1e)) (q (w 0x2cc2f980c50df2 0x11ec00387830e4e 0x3242b68592809b 0x263c4ce8a25040e) (w 0x84e1cc887e8167 0x2cc45d4223800e 0x232c21586910446 0x7f46098203009a))) (q (q (w 0xbcc365404d800e 0x80e3c1876d0b6a 0x1e0c1f1819d0bc1 0x2314015804c8447) (w 0x1361948e9a8057 0x8f60158a8d119d 0x2662128c97d1175 0x18740ff82391a32)) (q (w 0x198c2128a7b107a 0x1a0c39883330e0e 0x7742c3846c83ff 0xe6400342398f0e) (w 0x375c4c7887f1176 0xac46788c503fe 0x312c64a41ff847a 0x173424385710382)))) (q (q (q (w 0x1a7c36484af0b92 0x32742cd869b0cda 0x95629b86830e62 0x2962130c7870f19) (w 0x22ec404898f00aa 0x1cb44278399159e 0x98443f8255118e 0x218434180290cd2)) (q (w 0x27cc1bb865d0066 0x8f40ff800707f6 0x239202ac02b119e 0x233c0ffc30f0052) (w 0x1c1ec88bb0766 0x21fa015c02b00aa 0x1c01588b70746 0x1561d080068057))) (q (q (w 0x1d444c782090ba5 0xcc45d889b0e6e 0x35443f88610732 0x22ea11ec0070056) (w 0xce418782558426 0x1c0158959047a 0x69202ac055116e 0x1c295853d0a72)) (q (w 0x592003c0550056 0x20402c809f134e 0x317a015c4c70aa6 0x271444d40558af6) (w 0x187432686650026 0x22e438a8a13040e 0x19b43378683000e 0x304a02cc6851196))))) (q (q (q (q (w 0x12fc25980818d66 0x1c942d8822307c6 0x104329889a813f 0x1c24326861d0c76) (w 0x1045b241659196 0x226c4e286b6834b 0x22dc3848165034a 0x22e4341871500b2)) (q (w 0x232c336866f000e 0x2dc50a41658d0a 0x1c45c8435097a 0x1b1c367869b0c5e) (w 0x1cc44d83030ffa 0x1c45c87150266 0x21143c186690bd2 0x4cc039889b0606))) (q (q (w 0x2dc0838438816f 0x1cc3418303087e 0x226c02a82d30266 0x1c240208660816f) (w 0x6964c588b68083 0x22e446586830082 0x2dc4674041800e 0x4cc1098072816f)) (q (w 0x16c402588348427 0x231c328808b1842 0xf1c03b86a30846 0x20c410988bb1902) (w 0x1cc467878307ca 0x2dc02a843f0266 0x1de00388b90e2a 0x24e40998cd900e5)))) (q (q (q (w 0x1da05bc05505a6 0x226c4f9826117ba 0x1cc0308683016e 0x12cc60940778266) (w 0x21fc0ee81750bc2 0x1654262856d0f0e 0x13b42778a531176 0x22e438a89490ec2)) (q (w 0x2de0998073000e 0x13bc463856d013d 0x4cc039878313fa 0x105405b88cf14a6) (w 0x19ac399866d02ca 0x27c0048076813f 0x1b9426388c680ef 0x17a405a88bd00b6))) (q (q (w 0x1e0438a84bd0c52 0x1a0c00388b9062a 0x1c4c588b880b7 0xc6427b84ec813f) (w 0x231a05bc6e3062e 0xefc28685a718f2 0x22e438a83530766 0x2fb20b2c8cf000e)) (q (w 0xd3442686a30c9e 0x5d638a83b3077a 0x213446385e90e75 0x1c45c87150a1a) (w 0xe0475b42138f02 0x44417640ed81da 0x330412182410a62 0x22c076889b0caa)))))) (q (q (q (q (q (w 0x5d41a882130bd6 0x22f443f8165020a 0x1d1c04f88b7072a 0x218438a805b1176) (w 0x20c419f878100ee 0x2dc1be882107ca 0x2402a82d3087e 0x16e00388b9119e)) (q (w 0x16e02d874d162d 0x92444d804b0991 0x1c45c823f0482 0x231c3df8991022e) (w 0x10fc20c86e30996 0x294c58c8a1505a6 0x22e438a800900aa 0x15dc4678077000e))) (q (q (w 0x132c08b405b80b6 0x1eb40e38b19047e 0x218434189f304c2 0x22f416980b70f7e) (w 0x15421f860112d2 0x1c45c87150012 0x27e02d84df00ee 0x8ec26581a303ed)) (q (w 0x2439885771632 0x22e438a86551982 0x10d461240b7800e 0x16542b68aa9142a) (w 0x12f42a985e30bca 0x78c16987fd0e2a 0x27c44d80b70f0e 0x10fc3008969117a)))) (q (q (q (w 0x16c398800900aa 0x218426f80071172 0x1c2445b400980ee 0x154c2f140558c32) (w 0x22f43c381e3097a 0x1d843b185950782 0x218400388b90e2a 0x24336873300ee)) (q (w 0x1c5432989c480b7 0x12cc0408308813f 0x1b1c69d86c5059e 0x12c42a80130282) (w 0x16c46740818f02 0x232c33586830102 0x19b444d809f0d0a 0x1c45c80090cde))) (q (q (w 0x105402c805480b7 0xf4009805b14a6 0x1c45c889b013e 0x232c336866f0d06) (w 0x10402ac0090d0a 0x2022020c0090d0a 0x1994533808d0306 0x22e402a8041034a)) (q (w 0x1dc4308683000e 0x2600486851196 0x942020c5950bb9 0x22e4004898b1cd2) (w 0x13842e04009800e 0x39a405a88ba80ab 0x22f419980071172 0xc6473040598742))))) (q (q (q (q (w 0x7c011827480b7 0x1ccc39a82d2803f 0xe640b0879280ef 0x2062bb856d09be) (w 0x25f4372866f0bfd 0x1c5404088bb0e6e 0xc3419b85730af6 0x218406780071172)) (q (w 0x16445b887f01aa 0x22dc2df800909c2 0x191420e400980b2 0xc344a6898e8103) (w 0x23600388b9116e 0x1e4c45e809d10c1 0x1e042c380070472 0x2dc4378dd6816f))) (q (q (w 0x304a05bc5870a9a 0x3bc43f40ed8afe 0x5863778d108223 0x596372855b0ea5) (w 0x1e4a0baccd91179 0xe7445b41838b1a 0x1c5bb88b88347 0x71e0308968834b)) (q (w 0x7de00380b51171 0x84e58884c30c25 0x269211cc3bd15dd 0x11fc2f5423b8cea) (w 0x1e042d6850d047b 0x2dfc29788cf118e 0x1d2c1fd84df00e6 0x90629581f71176)))) (q (q (q (w 0x14ac12086d71189 0x9262a686d68483 0x9061208009118a 0x18741038b150269) (w 0x1c45c8663084a 0x2209ac1f71176 0x44428142518a72 0x14fc43084250223)) (q (w 0x231426a87070a56 0x231a138c24104a2 0x30642ca886117c2 0x15b443f89210352) (w 0x9c43a887570db6 0x94446281350d06 0x1c45c87150482 0x11d209ac1f71176))) (q (q (w 0x39cc0a18247077a 0x43c34884451136 0x2184609809d0386 0x4d433181a91546) (w 0x233c21287150e0e 0x231460c88c7012a 0x25600388b904a2 0x2a8c609858b10fd)) (q (w 0x4d421280950cc6 0x25612888c50e0e 0x231c21284d30221 0x14ac29f853310c2) (w 0x9444628707012a 0x2543b4887e812b 0x6a63c089828223 0x2540d48b7f119d))))))) (q (q (q (q (q (q (w 0x2314004852f118e 0x2e3413a42418222 0x174103889b0ca6 0x117430e82670086) (w 0x90460984210d22 0x1c45c8663097a 0x231c2958095026a 0x44446280090a5e)) (q (w 0x68c0ab84fe8087 0x1534212887f0b0e 0x7dc45d80071172 0x10c03988c5012a) (w 0x1afc236404387f6 0x1ce25e878114fa 0x6a423880ed0bb5 0x150c25e87810b62))) (q (q (w 0xaec0498190812b 0x270c49283ff0802 0x22ec1ce88b716f6 0x21fc02188cb03ee) (w 0x44600388b901db 0x232c2528b7b1cd1 0x22ec08883bd077e 0x1c45c804303ee)) (q (w 0x6946cf805a826b 0x68c4c58b1500d6 0x19a4039805d0a22 0x29b446581f71176) (w 0xff416f87150086 0xb8c44d809d10c2 0x4441e088cf026a 0x231443f80071172)))) (q (q (q (w 0x173c2c340738012 0x4d404b80730ada 0x24462887f07fa 0x1e4c43040738222) (w 0x118c29087810b0e 0x1d5c39a86870692 0x231443f88cb0ea6 0xf0446783bd0012)) (q (w 0x10140218a6d0222 0x27600388b900e6 0x24462878108d9 0x6dc08883c1119e) (w 0x1c45c8073080a 0x118a09ac09d0ada 0x27409a85790ae2 0x22e40218a6d00e6))) (q (q (w 0xecc0884073800e 0x14bc07088c6813b 0x7dc45d874700e6 0x2544624111813a) (w 0x1e043c940958222 0x254463853710c2 0x21fc08888c50b0e 0x208c0b7409580e6)) (q (w 0x8fc14782f10d7a 0x19a402e87b300b6 0x8c1038dd7041a 0x22e438a898b162a) (w 0x27402188cb000e 0x14fc4308533118e 0x1cc04a82510346 0x10e0fb88bb10fe))))) (q (q (q (q (w 0x10c46783c101d9 0xb4a021c0071172 0x2d143d3860515da 0x2a343428687066e) (w 0x23412a40738e62 0xccc02188bd1316 0x119a046c0071172 0x1ac1cc80b70456)) (q (w 0x230c43080cb10fe 0x29b46eb89f30cd2 0x233c02188bd1196 0x81c19c80c9011a) (w 0x1c45c830d066e 0x22cc4da861c811b 0x32404684250cc6 0xc3419b82070672))) (q (q (w 0x1462003c0071172 0x6742ef85e50b6a 0x1c0218174811b 0x21840c1887e800f) (w 0x231412880090a7a 0x16445b8043000e 0x1c46282510f0e 0x201a003c043117a)) (q (w 0xbcc1684009839a 0x115c0a0804b0d8e 0x166163824c8087 0xb7204ac2cb0fa1) (w 0x173204ec1bd038a 0x218a05bc5cf0ab2 0x8ec1a440ed8016 0x4d611e87788223)))) (q (q (q (w 0x1a0b7c68d0331 0xa640b74175872e 0xbf4003416f8d4e 0x64603088628307) (w 0x1dfa0ccc1db0e71 0x1dea0d1c7470bd6 0x2d446886a50f02 0x1a6c0cc81a311a6)) (q (w 0x238c32785e90c5e 0x270421985871832 0x220438887250b62 0x1c942d889c1194e) (w 0x14dc46f853f0a56 0xc720ccc53d11ba 0x32ec3a981950776 0x227454686850d0e))) (q (q (w 0x66447387310e1e 0x22042c38c1911c6 0x237429b88df0a7e 0x156467841958a7a) (w 0xbe4334843d0d92 0x1a143438753097a 0x6540038a8d0d06 0x161c60c88e30e62)) (q (w 0x237c29e88dd1102 0x239c387853f0a6e 0x1afc2f141958332 0x12f43c085da8333) (w 0x6dc02041a38b62 0x78c3c2840a8083 0x54c31c82a2834b 0x35b20dec12f0206)))))) (q (q (q (q (q (w 0x12f413241f78e22 0x8a4003422b8f0a 0x21cc030894a8453 0x3c00b840e8477) (w 0x12543f6423d8032 0x21bc38184d709aa 0x884003424193fe 0x94625e89508443)) (q (w 0x1c8c128855f0bc5 0x1a12ac4bd0aa6 0x2c46842658aaa 0x10043568c6e84cf) (w 0x662138c1b70d7e 0x1c445164199897a 0x1214012808084eb 0x1d5c5a58beb0e66))) (q (q (w 0x1c12040cddd0ea6 0x1a4c003427b8d6a 0x9fe2ac843c84fb 0x6b2140c54d12d5) (w 0xa0e39887170786 0xa2e38784a70ec9 0xa2c148c3bb108d 0x1c398828310ba)) (q (w 0x14943368dec8517 0xffc20281c50b8e 0x1d920e2c5790e1e 0xa4e38783fd0b8e) (w 0x71414982910801 0x1d4c546885d000e 0x716398828b1ab6 0xa2e20b862316e1)))) (q (q (q (w 0x1aba119c233000d 0x1dea148c7810b62 0x2ba149c7810b62 0xae425242958af2) (w 0xc541da85a48533 0xa960e288688547 0x21a419980b51711 0x16c3d942a794e6)) (q (w 0x1eca155c01f0553 0x27c00f85f103ce 0x194c5738339015a 0x218c159c30d048e) (w 0x9cc68442a7854e 0x147c3b08964856f 0x10fc4a785710ab2 0x121c2f786d903ce))) (q (q (w 0x10cc3a9875112ae 0x26dc31a86d9021e 0x194c38a809f0ca2 0x32aa15cc2a7048e) (w 0x1e3c1768045003e 0x42c21a87fb0ffe 0x194c12382b7057a 0x12f4331845a808b)) (q (w 0x74045805f0a56 0x1fec3ff878f05da 0xadc15e8045086a 0x25d408585f10866) (w 0x396c4db809f0c6a 0x91c32982690e2a 0x26da02fc2a70572 0x42e1238653021e))))) (q (q (q (q (w 0x27c2f8804512e9 0x17c29f86351cb6 0x26dc15387150216 0x108a022c2470ca6) (w 0x356c3a98d51090e 0x66c1de805f8ea2 0x17bc36c8247136e 0x194c4ba810b813e)) (q (w 0x22541d188e2854f 0x4cc153891f0566 0x223a153c651008a 0x29ec46e42b794f6) (w 0x144c34182b70746 0x1b642f38ce30ea2 0x119a153c2a7013e 0x262c19b805b1b42))) (q (q (w 0x1b841238715054e 0xa9e04f85ef0db2 0xa9a15bcdc90b99 0x42e32989750216) (w 0x1a153c65312e9 0x32c446e42b996a6 0x1bfc54f891c857f 0x4cc15942c78e0e)) (q (w 0x198c36742b3808a 0x26ec0a742c9897a 0xe544848e6d12b6 0x1c240f1837f0816) (w 0x25d41d9809f0bce 0x194c12380450216 0x246c05a8360829f 0xf044ad414f829e)))) (q (q (q (w 0x53c3c387811236 0x53e085865312ea 0x237c0a7865112ad 0x5cc4d6414f8566) (w 0x5ce25e87870456 0x15b40b98b4512c9 0x194436c855304a2 0x1140f1837f013e)) (q (w 0x238a0b9c10b0f0e 0x5ce15981730ca2 0x114c2af83a30b21 0x198c12880a30bc6) (w 0xe40f18787097a 0x154c0b980450216 0x2372115c10b008a 0x1f042b6841516ea))) (q (q (w 0x154c25e825108a6 0x18043c3822b13ba 0xe4085804502e6 0x27a0b9c14f0566) (w 0x12f43e088dd03ce 0xe408580450aa6 0x15ec131422b8566 0x7c02d84e917c6)) (q (w 0x14bc263809f09da 0x32c412386530e2a 0x198c0518453082a 0x53c01c810b097a) (w 0x42c02285530456 0x2d459b890c803f 0x7c32888e3123e 0x38200fc2b302e6))))))))) (q (q (q (q (q (q (q (q (w 0xf0446988e70e8e 0x7c1538af30766 0x1e1a051c2b30216 0x1b644e340e18216) (w 0x152438a809f0e3e 0x53e022810b003e 0x1d0c3a2848b1839 0x16c428685df0bc6)) (q (w 0xa9c1d9814f11ce 0x78c159801f0a92 0x235407080450216 0x295a051c2b30146) (w 0x152438f40e1876a 0x15242d8871e829f 0x5ce022810b003e 0x114085814f003d))) (q (q (w 0x8ae1cf8006829f 0x1b643b081731401 0x244438a8595013e 0x1c5404f86d90ec2) (w 0x53e0a7859502e6 0xda04fc6e1013d 0x302c07081e306fe 0x27c1aa814f020a)) (q (w 0x152405182a702e6 0x1c54022810b003e 0x1544ce4037848e 0xe8c4738045944a) (w 0x91c60580e11132 0x1c5439b83151356 0xe94405888080ab 0x1dec2da800705d6)))) (q (q (q (w 0x235204fc1e30f0a 0x11639b809f008a 0x131c2978e931a4d 0xa4c3bd891b0b2a) (w 0x15404fc69b0f02 0x2bcc4d583b30e6e 0x28e38a8037062a 0xdfc3bd81a70349)) (q (w 0x15402280a30f0a 0xecc57980370d36 0x11638a83151356 0x15642e810f1121) (w 0x1e143bd85b1074a 0x1a6c38a809f0147 0x27c5c080e0813f 0x1cdc1d98315000e))) (q (q (w 0x302c5798037008a 0xc544d5824706aa 0x16c429140458e2a 0x246c26985410e4a) (w 0x28c003409f9232 0x27a085c8690147 0x1a6c085810f0146 0x4144d583b315e6)) (q (w 0x27e123831506aa 0x774087878719d5 0x3844a988990b0e 0x302c01b809f10f6) (w 0xc544d5824706aa 0xaa204fc0450e2a 0x26744c7820f0412 0x22641d188e70217))))) (q (q (q (q (w 0x3860998c0b01c2 0x179427f844b02b9 0x53e2a7858701de 0x153c0a7872b1101) (w 0x5ce3c282bf03c6 0x221c0ec8781029d 0x41408581731232 0x53e099831506aa)) (q (w 0x2bcc022809f01c2 0xc5438a82471356 0x11c4b68cc6808b 0x2bcc3c18512813f) (w 0x1cfc33b8bc081c3 0xb744ef87c508ca 0x27e1e48315013e 0x1ec13b87e905cd))) (q (q (w 0x27c09cc1c10272 0x14fc070877b0b2a 0x2bcc01b869b1cb6 0xecc1aa8c0b078e) (w 0x11418a89ab0792 0x38638a8653048e 0x21a40b9c3a5000d 0x38657980e110ba)) (q (w 0x4e612386530271 0x15e42bb80b90221 0x173c05b881f103a 0x331a05bc10f056e) (w 0x19b44ef8047012e 0x27c05b85c50e9e 0x396c29f87370272 0x2bcc01b80e110f6)))) (q (q (q (w 0xf241aa8c0b078e 0x91c02283151356 0x144a023c7150ca6 0x4cc085409f95e6) (w 0x27c38a824719b2 0x1160228bbd008e 0x782023c7b901b5 0x8b413a409f8c9e)) (q (w 0x1e9c12584350e6a 0x1cc016805b0ffa 0xc3429986870f66 0x27c6d58215041a) (w 0x2de01485390a7e 0x1d5c3068c010cb5 0x193c2f48dab016e 0x2de29c809f042a))) (q (q (w 0x1e9205cc2f5000d 0x288c2bb85070042 0x10cc32c402181aa 0xb8413c40db8e42) (w 0x1e8c2e7809d0092 0x159430584190692 0x2d2c6a88ddd005a 0x15dc497828b0eae)) (q (w 0x1261d38006805b 0x1a070c225000d 0xbdc003410b85f2 0x4461578006821f) (w 0x1a09cc235000d 0x87c00341a58462 0x70610c8006834f 0x1a10cc227000d)))))) (q (q (q (q (q (w 0x1a34003421f8d2a 0x89e34b8006844b 0x1a034c069000d 0xa7c003422d856a) (w 0x19e03380068463 0x1a11ac68f000d 0xbfc003424b8542 0x9e6156800684ef)) (q (w 0x1a145c29d000d 0x13e4003406380c6 0xa7e4058006853b 0x1a150cadd000d) (w 0x206400342a78d82 0xab64d980068553 0x1a157cb0b000d 0x1e6c00342b38eba))) (q (q (w 0xade5188006856b 0x1a165c4b9000d 0xe3c00342cf8f12 0x5460a8800685a3) (w 0x1a12cc259000d 0x61400341eb83d6 0xb5e3208006830b 0x1a066c0cd000d)) (q (w 0x142c00342d98ff2 0xb76321800685b7 0x1a173c4eb000d 0x19400342e9864a) (w 0xbae45f800680cb 0x1a177c7f1000d 0x1fcc00342f18c6e 0xbd63a0800685e7)))) (q (q (q (w 0x1a0efc1df000d 0x251400341d383a6 0x5660ac800685ef 0x1a0fcc1f9000d) (w 0x125427e400782de 0x6c435416f8922 0x18b217cc017001e 0x21920d2c1a5034e)) (q (w 0x69e47588f300c2 0x34aa17ec64f05e5 0x23a201ac4fb006a 0x204404985610076) (w 0xecc2f583ff0802 0x12fc3a18777000e 0x1a9c17882250d96 0xbe600c82f885ff))) (q (q (w 0x9c18885af03c1 0x2a4c50d83370d0e 0x18c2180c64f1b56 0x362a182c85900b2) (w 0xffc2008d910126 0x20b43ea83050613 0xc4c547878f0fca 0x8542f4864f0052)) (q (w 0xc2218bc211041a 0xc26014864f0bd2 0x1d5c3a8848300ed 0xc9632785e90c1a) (w 0xa437286790b6d 0x1754205433b861e 0x1da1a1c2230ee2 0x2b6c1a6c46f1c32))))) (q (q (q (q (w 0xa544be43578f56 0x1cdc4c7899d144a 0xd6e6ad8359861e 0x1d421aec7070da5) (w 0xce40a586dd0c16 0xd744b283011316 0x256c0dd88b50cd2 0x14fc29e89530a6e)) (q (w 0x844140896486bf 0xd7c597833d0ada 0x14dc4ad84d30a7e 0x2b5a140c53d12a6) (w 0x22644b283010ade 0x14ac14080c913fe 0x256c269853f0376 0xa0629e89530a6e))) (q (q (w 0x37fc01c86910889 0x1f04124835d1546 0x12f43838663084a 0x17b456b435d8a9a) (w 0xd744b2835f9132 0xd965b1892286c3 0xda61b08bb312a5 0xd844a9806106c9)) (q (w 0x24421b0c3691222 0xda64ce836582ea 0x1cdc5128295131d 0xd9414ac30f12fa) (w 0x203c0e8436586d2 0xb8c71181090562 0x248c202899b05c2 0xd841408d5b06ca)))) (q (q (q (w 0xd5c16589648213 0x4240108953116a 0x124473402186c2 0xda2010c8990042) (w 0x22641d188e701aa 0xae2084c0611246 0xd744a941d18442 0xd7c47341098212)) (q (w 0x42608489651946 0x22640e181731245 0x10e2010c0210212 0x154c0a441098026) (w 0x1ccc1e783368293 0xa063a98a750eae 0x4a467181e305b1 0xf4426f8737061e))) (q (q (w 0xd762d6888c8573 0x220215cc2b919b1 0x1e1c128435f8742 0x98e13187e684a3) (w 0x25641868a431316 0x15cc2bd8e690e22 0x5241ae43618e9a 0x1e045d582710ef2)) (q (w 0x15dc2b6806110ba 0x22641f587270e8e 0xae444384df16fe 0x98a0a4c3611106) (w 0xc3c19c80cf01ae 0x98e2b9857b0e22 0xed444889c91105 0x1b9422184c70766))))))) (q (q (q (q (q (q (w 0x18442e8711031e 0x20ba138c2b9110e 0x3c427682970fbe 0x225406c87090466) (w 0x14c43ca86850f6e 0xdd42b9857b0d06 0x104a06cc88110ba 0x8cc31082971912)) (q (w 0x105420c88950e12 0x8cc1a240f1803a 0x8c50d88950e12 0x36407884ed0192) (w 0xc6c18a888306ea 0x334c138830b0dc6 0x15ec341806110ba 0x221413188810ae6))) (q (q (w 0x221c388874d0292 0x2212011c1e70572 0x3c639b80d9966e 0x98e01181498ea6) (w 0x8c13185bf1101 0x1d1c3c081348047 0x1c9429585390b62 0x224426f8b7f1132)) (q (w 0x18442e80230a5e 0x2b1a09ac2b9110e 0x5401789c900de 0xa8a017c31f06ea) (w 0x22040178883008a 0x224409a8885177e 0x217401185390a5e 0x8e15c888700c2)))) (q (q (q (w 0x1d5c44c856d0345 0x21742a484df16fe 0xae4443802300c2 0x31e434d8e12805f) (w 0x293411f810503ee 0x25f43a8888501a6 0x137c5bf88990046 0x21f2037c2b9110e)) (q (w 0x193c3298895014a 0x2264393855300de 0x18442e84df16fe 0xc7c1ba82b9110e) (w 0xae4443806110ba 0xbc01c88911102 0xdc42c89aa80df 0x58c43e40a59056))) (q (q (w 0x1b743998349014a 0x1d5c3a88ddd0af6 0xe403788830326 0x18442e802f1122) (w 0xbe01182b9110e 0xbe01780231ca9 0x45c284803902c5 0x1c4472a806110ba)) (q (w 0x85c0f7887d0f7e 0x1f4c6d0833901ae 0x1d5c2bd807700d6 0x1d4436e83371486) (w 0xbc15c88870046 0x1afc03f802a80df 0xdec6fb801517e2 0x1bc44183270e4e))))) (q (q (q (q (w 0xcdc2718da110fa 0x15ec36e80770672 0x25f43ab8751110a 0x2dfc72a88991486) (w 0x1c4426f8023005e 0xae4443806110ba 0xae085878c8047 0x4fc44c834f1121)) (q (w 0x139c53a402f8282 0x249c19b833d1b1a 0x312037c269112a 0x221c5bf88990f02) (w 0x1b7426f8ce302ea 0x8c18688830206 0x1fe19b898f110a 0x22645ee81e3053d))) (q (q (w 0x8c1fd81830212 0x1e0402140a584fa 0x221c5bf86271132 0x8c00984df014a) (w 0x26741e840c584fa 0x34e03080d5110e 0x186c37480c510ba 0x4c03f820704fa)) (q (w 0x1be011806f007a 0x226425e87810c51 0x221c3978b7f19c6 0x217413e80a5018a) (w 0x1bc32a889501a6 0x332037c02309be 0x14e4016407f8046 0x177a016c65500c2)))) (q (q (q (w 0x15242d883b3154e 0x74a052c7810526 0x22342da821f0966 0x213431e877b0e8a) (w 0x2232062c7810096 0x34c40d480a5174e 0x129c1358c791122 0xecc1ff82e105c6)) (q (w 0xb43c082f1018a 0x2264025806110ba 0x225401184df038e 0x221c037888100fe) (w 0x1fc037835e80ff 0x54c4d0800c80df 0x2d406c400d820e 0xe04011800d1106))) (q (q (w 0xae4443806110ba 0x2e1444c806f10fa 0x2212006c2b9110e 0x1a0c25f897d0bd6) (w 0x314177804b0d9a 0x189c44c87810216 0x221c006888116fe 0x1bc43e81070572)) (q (w 0x1aaa006c02309be 0x41c02e8053023e 0x220c15188848047 0x221c13482f3166e) (w 0x3f400d8db480a7 0x1aba037c0f501d2 0x356c03c407f86ba 0xecc1dc80c500f3)))))) (q (q (q (q (q (w 0x1d4c4be848718a6 0x29635888990e6e 0x121c51e8d5b1c1d 0x34e39b875312fa) (w 0xfcc35284bf03a5 0xb8c06980c50f02 0x22546d580a507fe 0x1a0c62980cd0096)) (q (w 0x226405a888312fa 0x21f459b88850d62 0x220a029c88700a6 0x1a843b0402f805e) (w 0x149403d85591062 0x1c3c1418b45078a 0x128c44c407b8e62 0xeec1c540a586d6))) (q (q (w 0x15643b040d38e7a 0x2214069885c81b3 0x220c0e082e70cbe 0x22041b58899014a) (w 0x10ea052c88700a6 0x81c17d40d384fa 0x223c581898f112a 0xbec4934109801a)) (q (w 0x96c4418b15022f 0x344478231040a 0x424442832d0302 0x14c44080a510fa) (w 0x225432a81e08213 0x3408482070442 0x14c44080a510fa 0x223c1348116814b)))) (q (q (q (w 0x81c0298881001a 0x22140a0827a8213 0x1d444be88990e5e 0x1a0c446862d151a) (w 0xbac7038ab1055e 0x223c383803d0226 0x16a089c0a5001a 0x45e3eb806b049e)) (q (w 0xa22017c103005d 0x2a345a286a101b2 0x36601487310506 0x36444c83eb0355) (w 0x8541068dab06ae 0x21743d5806b105a 0x41c085828d06f6 0x36643e8153040e))) (q (q (w 0x36444283570bd9 0xa3444a837b10ba 0x54c083810b01a6 0x81c44380531102) (w 0xd3209ac10910fa 0xef410680c5022e 0xec44c88950766 0x81c01488cd0226)) (q (w 0x221c4c5810910fa 0x220c062c0531102 0x1ac444c4113826a 0x220c06c8131110a) (w 0x1bac3838895018a 0x223c084887d0226 0x221c0298881001a 0x1c140ef862c818b))))) (q (q (q (q (w 0x1d442b6875b0d06 0xc2c36e8a750192 0x1c1c01e8337067a 0xbc052800d111e) (w 0x2204062898f110a 0xd3425940d980a6 0x10b40348a8f0936 0x1354316888d003a)) (q (w 0x29d42b6800d111e 0x1a636e87510d06 0x14ec2a682c10b85 0x195443e810b1152) (w 0x140428284151b1a 0x15b416d868300d2 0x29d444180c90ea2 0xcdc58a833d0dba))) (q (q (w 0x2214052800d111e 0x14c44080c5131e 0x782034c0d9112a 0x327406f40a5801a) (w 0x20c448869b0ec2 0x4c40a985991132 0x294326865510fa 0x29d44418751090e)) (q (w 0x36ac19b8b150dba 0x36444a80690dd6 0x2204014800d018a 0x223a017c02f00a6) (w 0x8da029c00d0596 0x82410782ab1952 0x91c01d8ae7077a 0x194c388898b162a)))) (q (q (q (w 0x2960dc81f480d3 0x294062c7f510b9 0xffc17082e304fa 0x14c43e888f0802) (w 0x2da2052c00d110e 0x1340be80910d5a 0x5fc1c984d3109e 0x1d1c393885b0402)) (q (w 0xe1c71184411132 0x223c383802f10ba 0xccc443887d001a 0x223c3fa83b3064e) (w 0x221c01780691106 0x14c43e80a5001a 0x32a4062404d84fa 0x21f4447827d009a))) (q (q (w 0x136006888700a6 0x24ac49682350481 0x217421282c70aa2 0x81c44c8727033e) (w 0x134442898f11e2 0x1c1c01780691106 0x14c43e800d111e 0x1bfc217404d910e)) (q (w 0x221439b87530ada 0x344478707166e 0x24b2029c04d1102 0x1a0c0298069884a) (w 0x8cc59b888512fa 0x34447804d1102 0xaa453b8704809b 0x8cc037831f00ca)))))))) (q (q (q (q (q (w 0x3fa029c7270e0e 0x135c27a84f3056a 0x34dc26b8065054e 0x14c440899d110a) (w 0x34447870703be 0xa1c47d40538192 0x444526867d089e 0x223c46d80bf017a)) (q (w 0x2cba048c3eb001a 0x16ec2a640a58ada 0x2174052893d0a56 0x2214048882f01e6) (w 0x17dc0378881133a 0xbc02986f90dfe 0x221c006888f0e0e 0x1102029c04d0192))) (q (q (w 0x19b42be87631aa2 0x205c414868908ca 0x21f2048c4871a7e 0x1cc45a280910596) (w 0x17dc0378881151a 0x223c300802f0e22 0x1340648887001a 0x199443e40a59132)) (q (w 0xcf410380910c36 0x1c445468731168a 0x223c3838601005e 0x1340648887001a) (w 0x1e62048c0a51132 0x1cc43b181e50ab2 0x8cc03440bd951a 0x1a605280911102)))) (q (q (q (w 0x14e006888f00a6 0x1a60068069111d 0xaa453b87250e09 0x15403283230bee) (w 0x1c1c07a80fd00de 0x220202ac00d111e 0xd4c1148055133a 0x11418a83b510fa)) (q (w 0x134064802f0e22 0x1a444380531106 0x220c0ab804c80ab 0x2cdc440404d80a6) (w 0x9f402a8885009a 0x14e26d89f4809b 0x1d4430582110296 0x1f9418484410506))) (q (q (w 0x1b7418b831300d6 0x262c19e83391b56 0xbc0268895110e 0x1540b1885c80ab) (w 0x119c3ea81150866 0x84410a806b0f1e 0x1b741888313124e 0x262c19c833d1b56)) (q (w 0xbc2f4864f0e22 0x78202ac04d112a 0x1d4c2ad86e5066a 0x193c388800d0e6a) (w 0x13444a802f0bd2 0x1e04015406580aa 0x2d14140889910fa 0x343418687087a))))) (q (q (q (w 0x19402688951b56 0x120c21e40699102 0x194034860d0eae 0xbc2f4864f001a) (w 0x13444a88811b56 0x1a620d860c80cb 0x17a4327800d03d2 0x13444a8dab005e)) (q (w 0x2463d381e080d7 0x193c006806b0e9a 0x38646ad834d005e 0x1182035c04d112a) (w 0x118c05b85cf012e 0xc2404a83050942 0x29d419b8211041a 0x1fac415806b168a))) (q (w 0x38643eb833f0692 0x36ac032834d1ab6 0x1c44443888100aa 0x225401785e90c9e) (w 0x1960a48055809a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8117522257818525302825),(3,77380661420849021597442144),(4,95668317429856),(5,6752319071829623316532),(6,1278037),(7,128657491853445),(8,9445791439210440949862),(9,15638241382),(10,100616656592982),(11,128657491853459),(12,128657491853475),(13,729663412841750553),(15,963830800309477417),(16,17046683673),(17,74356907868106375656669286),(19,4630945797),(20,974901),(21,140753327431776),(22,454916894383153193),(23,12886179942),(25,106115154387097),(26,125359158239381),(27,60480052191273),(28,14362927207),(29,35738289102901),(30,15369789542),(31,9224444023324234039398),(32,8117540284307367256097),(33,9445881521099062968422),(34,56628808704041),(35,15089814967858661310468),(36,1482909),(37,17114718310),(38,15369502876),(39,837769592759296054),(41,119686903061564527401402385),(42,12886376604),(44,10846969271807239315490),(45,531454995149791251),(47,36876148644874717323665438),(48,5704785945),(49,10537279629),(50,12886179932),(51,10537246853),(52,2190762711918506900090076768337924),(54,9076870068534930620518),(55,959366237305086017),(57,572022030640521266),(58,1153038065322328129),(59,26576117836),(60,32040113230447281678131230),(61,38387305941917050518102032),(62,118209782243430),(63,633902378359541124686475477088),(64,54981756125269),(65,9076870068534930358374),(66,1071984267951915110),(68,11678236816),(70,77380661285724537283264608),(72,119990389093255471486894133),(74,4353900032388126728239),(76,75566940623005555088785586),(77,100067035111527),(78,1765464384605634593),(79,463926292593942564),(81,631421358243109990584862302231),(83,8449500599651606339717),(87,20272937941218943932754914324347396117),(88,45860840600734714319908656366332616726),(89,73753182891136596375461941),(90,4362559543),(91,31133566534277686391906325),(92,869287647553167413),(93,1908838),(94,572022030573740094),(96,16322454126856882780053508),(97,109413689352324),(99,162185079373900),(102,15369412710),(105,134155787862118),(109,574442565386721367666364702745),(112,12148088997),(114,9002839869818506813587),(118,6752319071823717629976),(120,12147982459),(128,954852741670437013),(129,16577388646),(131,15637749862),(133,1450153),(134,436896994691325960),(135,11879653521),(141,959369535638675603),(143,1108003716101988454),(145,959365687549272116),(147,55314591999032214910992485),(148,954848893110493234),(149,55531041890345),(151,1071982617677865062),(152,1148542162075721830),(155,1153052362330144864),(156,15369281669),(157,3283813213184631152665),(159,16577650790),(160,17114783846),(163,1153043564894355552),(165,255046176753560325601213349913),(167,42372245866496418744745477150909734950),(168,1153047412648313001),(169,100616656707686),(170,116558433886297),(172,6789226074075533967496),(176,990910679572963476),(177,108862993801312),(178,549504032302653490),(181,77076142299430157857177696),(183,9003078579843499704525),(184,7449616431),(185,1581213),(186,1581243),(187,1148532266000760928),(189,986391133604241540),(193,1581233),(194,6789226070776596381832),(195,572022030372397118),(196,16040943718),(197,8560320675132556468377),(199,549474892626935839),(200,810731501515186228),(202,810696865556627481),(203,3505286743604634804247),(204,9445732883615500673120),(206,106114550341728),(207,292766414929207321),(208,4990047234985534171455083749498965),(210,117112149811365),(211,954868686333870134),(213,1148522371134308448),(214,69825834000446),(215,9076626847213796245663),(221,118211795009632),(222,567032155332675947987733495910),(224,11342749859),(226,83571407069208),(227,1026937271796539457),(228,824258248953856158),(230,88521357631584),(231,1148555356684468320),(232,1099004217791119523),(233,1153052362329948318),(236,88521223381088),(237,88521223315552),(238,106113677893728),(239,1062975421309165701),(240,468429892221313060),(242,8523595838),(243,6913024085),(244,3984965150914137309189),(245,9224227823600260038797),(250,1955575573485734535184),(252,8560118009301034016901),(253,1044943976543756384),(254,140203504705719),(255,69823149596725),(257,77078282328929733648588896),(261,8052366703741283899272020667547652),(265,40545916528978666817126298684070731817),(268,11342749829),(271,1941709),(272,15369281699),(273,9408839397669386854496),(274,1941739),(275,15906676941),(276,15369314469),(277,1532061),(278,1062946280492531852),(281,15369412773),(282,15906726117),(284,4353931536691911606319),(285,963886878691082305),(286,128657491853511),(288,5071211541165465820233602558501012),(290,14430036070),(292,125908779966560),(293,15772115115),(296,120959232319584),(298,77379812730980899947855968),(300,130307497607315),(303,71335183583371458252169318),(304,1062955626744062048),(306,15369674854),(307,6641589058989466239028),(313,468400752277372933),(314,60480052568134),(315,1450129),(316,1450155),(318,1941733),(319,3911142141423696642124),(321,8523358255),(322,55529901039657),(324,269902968419026785197199867908),(325,11745452195),(328,1148555358362189920),(330,3579073706705266483221),(332,220700023925751824),(333,31435871632023757810442248),(334,1450142),(335,792721501052207157),(336,842273746974957721),(337,35738087776296),(338,105563317854232),(342,10537345169),(344,217706389553168),(345,125904618725509),(347,12148088985),(351,14227767348),(356,1153051262348296288),(357,15369674921),(358,7859137233649222844564),(359,15369535657),(360,8560118005452542083230),(361,217710416576588),(362,105565196386324),(363,1153052362329628774),(364,106113610194997),(365,15772115046),(366,1148547663123669094),(372,8560081976655321563238),(374,224853215133712),(375,1153061708178464870),(376,1148548758742237249),(377,100617462030438),(378,959359639899766917),(379,101166412497049),(380,1053962173263577153),(382,824258248953372773),(383,633902378211971616316691226664),(384,56631627259940),(386,4081436564332337578954449468059242113125384226),(387,57430765657765662059315344),(395,2555846084482005364178889004703781),(398,12080070708),(400,12214288438),(402,217710550900837),(408,73753109117679898526916813),(413,4501487484229195833370),(415,224307486343244),(417,42540468501078637757043417909678178400),(420,216061149134924),(421,6789163015433339699296),(422,26575937633),(427,55531847196697),(428,436898645838045225),(429,53330273804329),(433,1108014713231712358),(488,12953288762),(490,134701919838310),(493,73753182891143744341843988),(497,140202632290479),(508,7084410011900531949695),(513,8188190827),(518,108312768168068),(519,109412279795844),(520,116009349562500),(525,3911115113777477492740),(529,3911115109377417396240),(538,21878194247),(541,1099008066819752038),(542,3911142140323983687756),(543,490950640211279948),(544,1783495275789672464),(546,1099008066820087910),(559,1153042465382727776),(560,2398360486598624477200),(561,32040113293503725050454064),(563,217711490449505),(566,1153042465181401184),(569,4685927911613991731216),(571,972885282994061408),(572,15772344422),(576,311992930234601781033416589337),(590,6862999513176230756384),(592,1842025578270933025),(593,69823350890549),(594,220701673193193488),(597,1842001386934575125),(601,14027432032),(602,8449433037409784758374),(603,31435797930614756380803096),(605,1053962173263577112),(606,1712224),(607,14026940512),(614,454916892638224408),(615,968389380887748710),(621,1783461189653897241),(622,66195256380948201331654803),(632,9003042532902391062676),(639,990910679573102740),(646,9445881521097653338208),(649,12885426217),(650,1648378493828644910),(655,1148536116775272544),(659,9408965512753543913662),(660,454892702778204165),(664,3911115109376611991556),(666,74355948493304303560368272),(675,77078282364961830410551380),(678,14564368480),(679,119311307055200),(681,14563876960),(691,3542058614219740479497),(693,9408839397670125191322),(698,105557411667988),(703,121510733455456),(704,121510732996704),(706,121510330736736),(707,121510330343520),(708,121509793472608),(710,121501739647029),(721,7231884875401056583813),(724,36876591398278578089705542),(726,140202699612256),(727,3911092591379750338564),(728,140202699579488),(729,122609976205408),(730,140202699120736),(731,549471593689333786),(733,3579064702804546494484),(735,50583441154101),(737,141304291393633),(741,1099004218327769221),(749,9445732885817342951520),(750,8191345279406278180960),(751,9445732885817342558304),(752,9445732885816805687392),(753,9445732883617782431840),(754,9445723876418527690848),(757,140200551866512),(764,46733204037673),(767,32947139699608022897958930),(785,553993337607725124),(787,6510256181),(789,15301640256),(790,117112149655684),(797,9003074085041038983270),(803,9371675658906017898622),(805,9076870068531105128550),(811,73753182891128349166551142),(825,1031441424938508441),(844,4685909892270431715350),(848,1648378493627318318),(852,122060220833894),(856,69825834000443),(862,11879653534),(863,95668317397088),(907,572024229798092847),(916,828758000290529438),(938,549498533872033813),(947,7859141730651176378516),(951,125354862477370),(954,14227767354),(958,62870636635070971071570060),(960,17249067104),(963,17248559200),(965,3689528979070252105732),(966,1153051258791469152),(967,216056316706820),(971,4685909892270431543313),(972,499959488733487194),(979,14647264293610085326885),(981,3556974611),(984,12953542812),(985,3099206139966084235268),(986,3252501),(991,3252503),(992,1031443076219535558),(997,3350811),(999,1153052360450637993),(1003,3252519),(1005,42540468463932275369824750559830622249),(1006,69826908110910),(1009,4685873850826881409049),(1011,36876591371251481760382997),(1018,1062975420436258964),(1019,77379406898120326785802409),(1024,1153061706299465897),(1025,4095654622005155168302),(1030,108312969625746),(1032,102266795630643),(1034,1144003375592931454),(1047,89070912028804),(1052,810737003167514676),(1053,572004985391734809),(1054,1062977070777917636),(1060,1071965574308085862),(1064,954852191243370580),(1067,35738087776309),(1079,1031445275444158612),(1092,864780198695960640),(1094,128657491853468),(1108,9003002017000365547668),(1136,1062975420436258948),(1142,9002835366219215044756),(1144,69823350923317),(1149,1062977070777933988),(1154,9002835366218879410324),(1159,1112507869512106132),(1161,1053962173800874068),(1171,1026913084486623269),(1172,990909029164671124),(1173,1130522268021588116),(1185,828759099802157209),(1196,48384216309765),(1200,116558769324090),(1204,1026937271796375576),(1205,1031445275444158674),(1206,436900846807425041),(1208,70730720718609487263498373),(1214,884795),(1215,609132695986992818824632541237),(1216,396351403905458184),(1221,3691421716),(1223,3959857188),(1224,218255339962372),(1227,75566940623001157109244051),(1229,53330676531225),(1230,3959857172),(1231,55528894382121),(1237,463904850171019305),(1242,1941725),(1246,3579082729847171317777),(1273,11879653440),(1281,9003002020299303198868),(1293,56631627382820),(1295,70124191579785292424700040),(1298,753723),(1299,127558718431396),(1310,53330676506655),(1311,8560118009301034098824),(1313,5704687635),(1329,549474892626976794),(1330,9003078578194030895252),(1338,753715),(1341,129757741859029),(1344,571991241496346666),(1346,92362869473320),(1350,1040492),(1361,1099007517265797316),(1363,10805059646),(1364,314473646569893875051563532364),(1370,73752924596188818204934349),(1377,59380608049188),(1382,6161744002556537618502),(1387,139648513851450),(1388,396363501016621081),(1389,1787984580960264210),(1395,463901001746030614),(1398,4501537032623471943730),(1407,531460494117494822),(1409,55529297059881),(1414,609122116668419432823647404168),(1415,67077457846357),(1418,3691421732),(1423,3557105699),(1431,6174449684),(1435,1532085),(1442,1040476),(1445,50583441154116),(1446,77379812740001847326671024),(1450,792721505616273548),(1453,5571448186699267104850),(1455,7896044202903877705786),(1459,1810559),(1462,12885426234),(1463,12885655616),(1465,130307497607301),(1469,55529028624425),(1471,116556756066369),(1479,7969822190145161560087),(1486,539807145985594446414204797064),(1487,9113493306615820222627),(1490,729669461565677652),(1492,11274764328),(1493,1153061708850094270),(1497,46733204037657),(1500,7932955736791659724959),(1508,95668116070537),(1509,8449410519962276364451),(1512,46732801359897),(1514,77075773301490041740353689),(1518,8523620437),(1528,9408663734191557648528),(1538,1130524467246309524),(1546,3910916932851065831428),(1549,1053962173263904832),(1550,1053962173263806516),(1570,1053962173263708200),(1571,4686022498754260115515),(1576,21103969179243074555277377280701726750),(1577,35738087710761),(1579,35738087579673),(1592,53330676416537),(1593,70124486763723117422739619),(1604,9003074083389556687011),(1607,69823350923296),(1614,572024230268117079),(1615,1157550457016320096),(1617,17047134334),(1620,35736879570961),(1627,69825297129531),(1629,69823350825001),(1634,572024229194113079),(1639,4095654622005155168305),(1644,1581108),(1648,69825498456095),(1670,53330676473887),(1677,119687235224578136406892576),(1690,1810554),(1696,9003002017000365129797),(1702,218256615178265),(1704,53330676359185),(1709,794715),(1734,468429891147571236),(1735,55531981414441),(1736,4353900032388126613551),(1740,65288746528717261757423752),(1741,102816485146648),(1744,1787958191875989522),(1746,884787),(1748,7859141738347287961736),(1749,876645),(1752,7986749525),(1758,1053967671761666148),(1761,1148555360443310255),(1765,864791745782644800),(1773,16322195845417702990692356),(1774,745557),(1782,69826908110942),(1791,1144042962843959422),(1795,1099007517265797284),(1797,7859128216003735101586),(1800,140204578537530),(1802,74356059205296692592320662),(1804,6778789965),(1806,688321261383786147337877004296),(1809,218256615219225),(1815,1941631),(1827,69825498636350),(1832,995412078766850101),(1834,7248552021),(1844,1531956),(1847,12148080680),(1860,10201022488),(1883,55616823408919120069165201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2479550 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae07a80e10599 0x29602a80f10ea1 0x5a44428a631105 0x3240568b37059a) (w 0x21f404780e1028a 0x2540cd805f094a 0x70c4cd8c710162 0x17a432787110a7e)) (q (w 0x344478333005e 0x2943a6834d0f6a 0x1546d5833f0f96 0x15e40268895110e) (w 0x2d4441405f80ca 0x221c59b8905110a 0x3444780f50e16 0x350450d409580aa))) (q (q (w 0x3d404a8207034a 0x1942b6805f10ba 0x1c2c0268895005e 0x356c02a800d111e) (w 0xdbc29b8b5a80bf 0x11b444740659122 0x19204ac781001a 0x10cc11f885d0a3e)) (q (w 0x1ab413a86310d7e 0x223425986cb0d36 0x10141d982df1756 0x1c9c04a81b70802) (w 0x155c62388990f02 0x15b421e85590ab6 0x1a1c4418753063e 0x25f405a87370d06)))) (q (q (q (w 0x17c59b8dab110a 0x221c006888f00aa 0xbc2f4864f0e22 0x382a017c04d112a) (w 0x136006888f01d2 0x15b40178a2507a1 0x89c11a888c80ab 0x135c0e8882f03be)) (q (w 0x223c38386ff09aa 0x3224026405f801a 0x3444787070466 0x220405983d0809b) (w 0x9f402a8505009a 0x1c1c017842500be 0x10ea026c00d111e 0x263c4be82070d06))) (q (q (w 0x17e0c1802e80ab 0x22144408927131d 0x5ac3a3837706e2 0xf8402683e30a4e) (w 0x17e02f8727005e 0x16143c1819d08d9 0xbc0fe85ad111a 0x19602f800d111e)) (q (w 0x1946e1821f0405 0x16b444684b30e4e 0x17e01781fd00be 0x26ac10f822500fd) (w 0xbc3c183b30fb6 0xd52032c05f1106 0x91c34d814f0146 0x19428681cf003e))))) (q (q (q (q (w 0x1e0c1fd800d062a 0x17c4418715005e 0x1963d8802e803f 0x84c1a183411101) (w 0x80c3418a6502de 0x223425985850446 0x1ba437d87450e86 0x223c0328885003e)) (q (w 0x220c0178783001a 0x13444a865500be 0x51a00fc02f0306 0x223c1f1819d0a9a) (w 0x17e0178783001a 0x12f440087f70119 0x17c2d687830a9a 0x7c43e800d111e))) (q (q (w 0x3364017400d805e 0x1d443d3834c803f 0x2214017c98f0e6e 0x34026889500ca) (w 0xc3c039400d803e 0x226400f805f8e1e 0x360268895001a 0x3600680651109)) (q (w 0x21ea00fc64f0095 0x774006404d8042 0x1fe07d800c80cb 0x2b5a046c0490019) (w 0xacc47089530bf2 0x3413e8ca311ce 0x1a1c2d787b2812b 0x183c01383110626)))) (q (q (q (w 0x36346d5833d066e 0x25941088d8f0caa 0x4cc65188e7012a 0x9741458bca804f) (w 0x9e013804c8147 0x132052c1730019 0x9c45a88fd0066 0x2b60ec800c8067)) (q (w 0x32058c5870019 0x61432340b38456 0x340ec834b1b32 0x23f41bd855300ba) (w 0x2fe0268027116a 0x244417a82a11029 0x259400684cd01de 0x2fc02e86731b52))) (q (q (w 0x21ec1bd8ca311ce 0x9c45a88fd0042 0x5429685be8043 0x254c2bb806110f6) (w 0x2fc01989230042 0x239c47e8027116a 0x2d456b40219946 0x1d9a013c021001a)) (q (w 0x9c491838303ae 0x34313895301de 0x8a019cca311ce 0x3bc0064023827e) (w 0x5740088034817f 0x1af42d981b10072 0x123c2af8b4d1bfe 0x12f423b85e30bca)))))) (q (q (q (q (q (w 0x174334855303f6 0x87450f40358066 0xcc0568034818b 0x1e1c0138922806b) (w 0x2592013c0350066 0x22d40108b7b012a 0x13465188e7004e 0x15b405f84fe8043)) (q (w 0xce028840e804f 0x914011897f12e1 0x1743348479027e 0x12f40bb40238a96) (w 0x57c223815a806b 0x25628988a2809b 0x234206cc2271225 0x235206fc0290e36))) (q (q (w 0x1d448c40e99ca2 0x26004800c80eb 0xbe4622840f02c5 0x3e00c800f002e) (w 0x6645180611155 0x3be48f81c7129d 0x32078c1cd0019 0x161455a40f383b6)) (q (w 0x3e400640f58e0e 0x3ee0eb800c81f3 0x1bb426c8b730cad 0x1f408f84cf0822) (w 0x3203ec103048a 0x1cc464e40fd8b06 0x356c3cc8a8c81ff 0x2084c0ff168a)))) (q (q (q (w 0x1604006411196ce 0x241a08ac5e10227 0x15ec057411786b2 0x263c512897d1bba) (w 0x29404a40af933a 0x4d611a81de823f 0x247a09fc1751219 0x17aa0a3c0a510ae)) (q (w 0x194c0e7803504ee 0x159c14d41498e8e 0xac417181ab080a 0xefc1de80cf1b42) (w 0xec19c8b150766 0x18431380210292 0x137c186891f01de 0x4fa067c147121a))) (q (q (w 0x82067c0cf028e 0x2bb421e413f8b62 0x1d4c3a886870c0a 0x84414441479b56) (w 0xbc401a4149841a 0x120c306864f003e 0x840a48757087a 0x51c36c87310e6a)) (q (w 0x1eac03083370a52 0x311200fc0291b56 0xbfc17886cb0966 0xc5c0a0804b05de) (w 0xc346d587590f02 0x1b743a882110d06 0x79402984408293 0x15640a480210506))))) (q (q (q (q (w 0xcd456d82890aae 0x36ac3d58211042a 0x1b743a88a750622 0x20b404f851480a7) (w 0xa0c3d5806115b6 0x27e01487510ec2 0xbe400382db1021 0xbc436584b31c22)) (q (w 0xc043c081410096 0x155c2ac809f0042 0x1a0c3438053087a 0x1b741878a750ea2) (w 0x7c6d580610266 0x15643188c50800f 0x2d143b083c51bb6 0x1cc414187e30ec6))) (q (q (w 0x1b243c0869b0042 0x14dc08586690056 0x12f410682150422 0x1a143438683000e) (w 0xa430487ab0c0a 0x1dc1868164803f 0x6ec56d85ff0296 0x1eac00f88ad0032)) (q (w 0x1a1c34286050c16 0x1c29b802907f6 0x2b6c19240198422 0x1d4436e83390196) (w 0x14e0b886a0803f 0xecc1f5813b11e9 0x8414881cf1212 0x1d4439787310e6e)))) (q (q (q (w 0xd5c00f80070a6e 0xb7c01a8020803f 0x14c2ac84050ec2 0x1dc169813d0c9e) (w 0xcdc0f08a75105a 0x1a1c3d58adb067a 0x1c00f80190d0a 0x1e030802906ae)) (q (w 0x8f419886ff01e9 0x12f433187c11546 0x1c1c124854d084a 0x7e3c080208033) (w 0x1c3c4b486010179 0x241c39e87530776 0x6e425283fe806b 0xeec2008283037e))) (q (q (w 0x2029c035120e 0xd40998053154e 0xeec39e87530ada 0x92c01f4035920e) (w 0x14e2e3827e807f 0x388c26d84410801 0xd203bc2831952 0x2f43a940358166)) (q (w 0xafa04fc7310e1e 0x1dd205ec94f000e 0x3207ac2bf10ae 0x23cc1958bf1055a) (w 0x4ee01a802101ea 0x94c5ea81af0d79 0x1c9c1bd81c10652 0x214410c82f6827b))))))) (q (q (q (q (q (q (w 0x23ca09ec37b027a 0x4ec09e80f581ea 0x2f443880350042 0x4ee5818960817b) (w 0x1e209ec04911b9 0x1a1c3428c53147a 0x4ec09e407992fa 0x3405e88ab129e)) (q (w 0x1d63c08074817b 0xd401086e90a8d 0x8209dc0bd007a 0x381c06c404b8096) (w 0x244a06cc0130876 0x214412c844505ba 0x36606c81390442 0x18ec11089971019))) (q (q (w 0x50413e80d301b2 0x4ec01e80350042 0x241a06cc0bd0026 0xafc05e80d900aa) (w 0x23cc09888aa80ab 0xf442b899d052a 0x15438488dd1ab6 0x4c13e80430f02)) (q (w 0xd4010813b017a 0x1d2021c00d12c2 0x8ac01a802107f6 0xe40534055801a) (w 0x2fc41bd80150a12 0x2f402180350042 0x94c10e8b0c802b 0x2fc402b837b0e4e)))) (q (q (q (w 0x345d28eb680af 0x5402b8851023a 0xd401080bd17e2 0x172c428401586f6) (w 0x1c04377832b0652 0x168a00ac0bd002a 0x32409480670852 0x241c46e830f0672)) (q (w 0x3202bc0bd045e 0x15c38484f101ee 0x15e00a80b3017a 0x344065878b131d) (w 0x180446e830f0672 0x40203ac907017a 0x1d438484f10092 0x2cc13480bd03da))) (q (q (w 0x15aa024c01510e2 0x13140b3896d0b2a 0x19ac2b684a51226 0x289451386e50b6e) (w 0x7c433387370902 0x28f4200898f076e 0x1d418784050be2 0x1c4401a802111ba)) (q (w 0x70c48382690086 0xd605e822900aa 0xd4384837301c9 0x2cc05e8229001a) (w 0x15400a815510e2 0x5602b804910a2 0x241c006835b0279 0x2cc00a88ab00aa))))) (q (q (q (q (w 0xd604d822c802b 0x27200ac01501e9 0x2342021c3510576 0xb84313889d01da) (w 0xd240218061013a 0x1ccc242840107fe 0x356c72a8b4b0dba 0x1262bb85390ea6)) (q (w 0x14e42bb802d0101 0x2c44e8015005b 0x2e00a806110c6 0x118c25089bd05d9) (w 0x2c4688d0d077a 0x2d2c242833f0092 0x1d4c3998d5b1caa 0x189c00a85390aee))) (q (q (w 0x2e00a8db1002a 0xa0c04f83c50949 0x65c0a1404980ee 0x23c4b683910dca) (w 0x1e2c0fa81f103e6 0xc3c0cf898f076a 0xaf46ad8737147a 0x1eac0e184051336)) (q (w 0x1c29f85bb01a2 0x1c006876f0052 0x5a43e5881a80ab 0x7c41c8855d0afa) (w 0x25f4068878b090e 0x26740cf898f144a 0x243439b830f18ae 0x1c02a87ab0456)))) (q (q (q (w 0x148a003c00d00c2 0x156396812d0b66 0x18400a853f0031 0x1a0c6d24057800e) (w 0x1bfc06483db0672 0x1c1c2a6896b10de 0x18400a80b1000e 0x2062d6802080eb)) (q (w 0x100a04dc0e70019 0x30424086310e66 0x1241df898104de 0x266c15e860103ea) (w 0x1c1c10380d318e2 0x3440308015000e 0x1d401480570b76 0x1d4439984808093))) (q (q (w 0x7bc31887990ebe 0x25c4b6878b0b9e 0x266c300804905c6 0x1c1c10380d318e2) (w 0x3440308015000e 0x1eac0e18d5b0b76 0x12603a802900ae 0x17c42f7899108cd)) (q (w 0x81c06980490db2 0x18400a80070e0e 0x15c3d585bb01a2 0x43421a404980ea) (w 0x93403b826d07ae 0x263c15e85a90c62 0x1e6437087ef162a 0x353468d86dd0ea2)))))) (q (q (q (q (q (w 0x18046ad899b18e2 0x1f5425587ff000e 0x12419b83110f1e 0x1d40e185bb01a2) (w 0x99401480570f56 0x1260038061002a 0x1c03082650029 0x50c07f811880ef)) (q (w 0x23c3cc87bd07ae 0xb943a8878f00e2 0x1fbc68d86dd0622 0x263c58a83370fca) (w 0xaf400386011a9a 0x16ec0688c711336 0x15c3d581c31ab6 0x12403b865300ea))) (q (q (w 0x15c10388fa80af 0x1c13e80490c9a 0x2462003c061002a 0x2dfc00a4049802a) (w 0x1c60e3801480af 0x4d203ac10306c5 0x42c0a840778bea 0x460098010813f)) (q (w 0x62a009c30304c1 0x88405140a78cca 0xfe3a4803e8147 0x66205ec5330f2d) (w 0x1e1c12a40c18aa6 0x34639f833a8197 0x7a2069c7070481 0x1c3c03940d98bd2)))) (q (q (q (w 0x396393802080e7 0x82073c7430041 0x50401040ed8e8a 0x3de3c1802081eb) (w 0x82080c3eb0041 0x1a9c010410d8eda 0x4a635680208233 0x82096c3f30041)) (q (w 0xfbc010413187e2 0x4e61f68020826b 0x8209dc5b50041 0x1de4010413d8eee) (w 0x5063ac85c28043 0x320a1c16d0019 0x75400641498b16 0x3ae075800c8297))) (q (q (w 0x32033c0670019 0x72c006406380c6 0x5462c4800c829f 0x222006c18d0019) (w 0x1af43e741558252 0x456079811482af 0x2a20adc0f10111 0xc44298415f80c6)) (q (w 0x35e19e833701ae 0x59605f80b109fd 0xa7209bc0bb026d 0x5a636785e101e2) (w 0x1d8a0b5c04b1091 0x5e426e40df81be 0x39c6de4017802e 0xbe460d40e781da))))) (q (q (q (q (w 0x5b6030801481db 0x86c639416f838a 0x2a04049829882e3 0xeec64783ff031e) (w 0x237a049c30f0e7a 0x20e20b9c91b000e 0x23e20bbc32f065a 0x39409e4179816a)) (q (w 0x87c60e417d8232 0xb6c47f417f844a 0x23a20c0c91f00be 0x24c45084a300ea) (w 0x2fc27f8415050a 0x2a343418189007e 0x2d7a01fcb450ada 0x153c6ad8aa90d62))) (q (q (w 0xa4335803f05b6 0x2d1454684870e62 0x23c416d890c807f 0x1c23c82a5007e) (w 0x6ba01fc18100e2 0x5c41688279173e 0xdcc476806f04a6 0x1be070870b063e)) (q (w 0x722049c13106cd 0x1e1c48f405580aa 0xc00280dc82e3 0x1a6c01b804a8007) (w 0x43c25f877c800b 0x23e403180cf1162 0x4d409c81010112 0x238c0038877015a)))) (q (q (q (w 0xfec0778015011a 0x33e1a38178806f 0xa743be80af1161 0x4c40448063097e) (w 0x1cdc06788f9025a 0x2b401b890d061e 0x234471800710ee 0x561fd80ef002a)) (q (w 0x22414e806316a9 0x4f401081290276 0x33c47c80e5015a 0x3bc00a80b3121a) (w 0x18ac003887707f6 0x74a00ac08d11c6 0x12cc2f0813b021a 0x34d400a80e7043e))) (q (q (w 0x3bc059890d0e6e 0x1c43b80ad07f6 0x5604688e30c56 0x18ac05980cf1219) (w 0x2845ce800c8043 0x204098808900c6 0x23e447881b3015a 0x24342ef85e50042)) (q (w 0x2c405f854f0166 0x1c43b80ad002a 0xde04688e30c56 0x23c4040817d1b79) (w 0x243401b802111f2 0x179460284890166 0x153c05f81650bbe 0x21dc05680150162)))))))) (q (q (q (q (q (q (q (w 0x234471862b000e 0x52010c171002b 0x2cc48688f1193e 0x5604688e30042) (w 0x5e41bd835b1161 0x18ac0038877002a 0x2cc486808d11c6 0xd6c3b388b08043)) (q (w 0x238c0038877017e 0x2c059890d0042 0xde315808d002a 0x22c4183814d02b1) (w 0x4c44c7835b040e 0x54059890d02f2 0xdc0a5814f0112 0x238c315800710ee))) (q (q (w 0x1e62010c021011a 0x2a346f68b451ab6 0x151409285230b2a 0x4244ab872d09a6) (w 0x8402b84a311f2 0x1c43b80150052 0x5604688e30c56 0x176a010c13b0181)) (q (w 0x23446a4037936a 0x28605a831c80c7 0x2be5e4815f0111 0x4ec14e81d30252) (w 0x12f42f285e3136a 0x306056801f0aa6 0x26d4007811903a5 0x179409d808102a2)))) (q (q (q (w 0x3e00f84bd0bc6 0x39bc44e40cf8aa6 0x8444c78b6c81bb 0x218a073c063002a) (w 0x3be030812b011a 0x19541088007096d 0x3cc0aa81d28203 0x1a0c23684bd01e2)) (q (w 0x40405988d312fa 0x5407780490162 0x304073808d003e 0x3be00380dc81cf) (w 0x30407388a310be 0x3c62a9845e81cf 0x108a010c0870041 0x2ec041408798a6))) (q (q (w 0x219405a886681e7 0x4540ad85e08213 0x87c0948c1b0102 0x12f401586cd044a) (w 0x2344f980e90cd2 0x263a015c01f01ce 0x23fc1878737028e 0x5405980818052)) (q (w 0xae01588d509be 0xaa049c2570125 0x840ab402b811a 0x24a010c4bd0096) (w 0x4b45dc409381ca 0x43e05088d0821b 0x33e13480ad019d 0x219413482a31d11))))) (q (q (q (q (w 0x14c208ac04900c2 0x25646d580d7041a 0x16fc2b9857b1486 0x49a06bc06110c6) (w 0x12f40d786cd0d36 0xdcc17e81c90cd2 0x42c06b80e1063e 0x45407287130a5e)) (q (w 0x7c02480cf0476 0x12f401b878c824b 0x39c067802a806f 0xde2958036819f) (w 0xdcc08680930e51 0xdc06b80e1063e 0x33c08a810b003e 0x39c00a8125027e))) (q (q (w 0x8201bc02b0092 0xa8c4334021803e 0x2409486cc8127 0x19a425e810b003e) (w 0xdc134854d001e 0x2605280e70056 0x2a007c00b0129 0x254004802b811a)) (q (w 0x2245e480a8806f 0x94023833e8113 0xcf46c68d5b0626 0x2b0c3428687133e) (w 0x234a012c6550422 0x137c0128e6900f2 0x25401b8009002a 0xa8c5d44037811a)))) (q (q (q (w 0x22740178ba8808f 0x39bc0048037002a 0x3e400d4037806e 0x1c734401b8136) (w 0x386462b808680f3 0x234c6548d5b1b56 0x54046800700f2 0x1e601b80950012)) (q (w 0xdc03c80ef1145 0x1e631388d4806f 0x2032017c02f11fd 0x36a40138087947e) (w 0x154402e86691286 0xbe059802e804f 0x3b204dc08d11aa 0x52054c14901fa))) (q (q (w 0x99a04dc0090136 0x33e04680a18142 0x1fc6cd82cd0211 0x10e1fe804281af) (w 0x35a073c97d1d11 0x1a206bc86301c2 0x15e42b886d90e66 0x2b0c3ab8751042a)) (q (w 0x35c26f80cf00d3 0x173a034c4df00d2 0x10c1278097016e 0x1f5c02d83bd08c2) (w 0xd243d9803b08c6 0x8545978d5b069a 0xa453a8337041a 0x1a1c34284df04d2)))))) (q (q (q (q (q (w 0xee034808d0142 0x2cc474837b05ed 0xcdc103803b0087 0x2340508a2514ea) (w 0x1d34048834c8077 0x137c04680a10076 0x1cdc744403b80d2 0x35c0f0834d0f4e)) (q (w 0xac034803b09be 0x5ac019828e8077 0x192c055805b047e 0x262c3d980f50096) (w 0x2c541038215041a 0xa601484df0216 0x1b7419b82070085 0xa6014897d0ea2))) (q (q (w 0x29d4190837b004d 0x182458a8337131e 0x193c326810b0052 0xa6151831c804f) (w 0x9a4046802704ce 0x18244c78e88804f 0x2192019c02701ce 0x9a40378b370126)) (q (w 0x10c01988628087 0xac01d864d004e 0x26c01b8009002a 0x52407e82f8804f) (w 0x23413480288057 0xac4544029800e 0x21437586ff0036 0x1d40a980830c96)))) (q (q (q (w 0x12409981070096 0x512015c0e500c2 0x20ac04783050006 0x1f5c70c83490846) (w 0xd3462b8d910f6a 0x31c42008dab1ab6 0x193c38880b311a6 0xa4468802b0bd2)) (q (w 0x9a400a853f011a 0x240e18007006e 0xe04d802700c2 0x26432800711a1) (w 0x2a34001c0a50005 0xa65ee8002804f 0x54015c30d00e5 0x127446a40338006))) (q (q (w 0x540038080806f 0xee0598003054a 0x2354021c05f16d9 0x17e00a800300b7) (w 0x234c01b8041196d 0x17c00380b10166 0x153425e8003054a 0xdc0708054806f)) (q (w 0x16201bc54d09a6 0x1d840f785a1018e 0x1b2434d87dd0c62 0x183434186850d0e) (w 0xe422984151436 0x1cc400a85e90c9e 0x2352020c0030e1e 0x246c02082f30076))))) (q (q (q (q (w 0x153425e810b09be 0x29401b83470cd2 0x104358831c8077 0xec003806f11be) (w 0xa940858347006e 0x153425e8003014a 0xcc47540378cd2 0x106a01dc0630067)) (q (w 0x183406c85590906 0x1a7436486830e9e 0x33141e087dd0d36 0x17a438787310012) (w 0x23400180150c9e 0x137c0dd803b0083 0xee33484bd0216 0xc475883b16d9))) (q (q (w 0x137c02040559236 0x6541e080da8083 0xa9400381730012 0xec02a8041011a) (w 0xa9425e8669006e 0x2600180a50216 0xbdc6d4808708ed 0x42c1bd866900ba)) (q (w 0x235201bc0090a9e 0x5447580030056 0x2b34147402b856e 0x17a43278a1b040e) (w 0xfe40f580888077 0x1d2c0bd83d50d7e 0x46c60e857f1406 0xa8c46982db02ee)))) (q (q (q (w 0x38c20f84bd04ce 0xadc01d82e9081a 0x10cc20a80370056 0xc052870f02c6) (w 0x109c0858669002a 0x242a7805d08ee 0x5c35f80ae8057 0x15fc501816107aa)) (q (w 0x38c015803f047a 0x109c01d82e9081a 0x11dc2198415083e 0x12f4334805d02c6) (w 0x29438780090a9e 0x2600180150216 0x2d1434380530801 0x544be83bb196e))) (q (q (w 0x29445140178006 0x23c45d4402b8012 0x37400480030056 0x23402d40098012) (w 0xae0528003002a 0x2cc6d5801711a5 0xac26f8101011a 0x52004c0150012)) (q (w 0x1c405288d50086 0x26001808d0012 0x1aa445640178052 0x2400185950b36) (w 0x1c3c00a86851552 0x15e42b880030e62 0x24416940298012 0x1cc400b80150d0a))))))) (q (q (q (q (q (q (w 0x242bc85710006 0xde35488de8057 0xda01dc07f0245 0x3fc6f68595011a) (w 0x12400482d70d36 0xc3878017014a 0x227c05a8a84806f 0x29434180371146)) (q (w 0xfc0038032807f 0xf043ee4033814a 0x23434d88d511a2 0x50438780dd05ae) (w 0xfe05280030012 0x3fc58a802311e9 0x240a082d70d36 0x2c5444f40238006))) (q (q (w 0x5434186090046 0xae0158b448047 0xcc152803f0046 0xc00481410d06) (w 0x333a011c027014a 0xf041ff80df030e 0x1cc4003808d11a2 0xc38780090a26)) (q (w 0x5434386850046 0x9cc1054033814a 0x8e412182c50632 0x61c667880305a6) (w 0x2432a83c10fba 0x1a1c34280030e1e 0x234468403f802a 0x5c0198025007e)))) (q (q (q (w 0x2940118513002a 0x8e0018a8d0012 0x1002019c0a500c5 0x61c38b8349013a) (w 0xcc04688d10782 0x8c39880090e1e 0xc00a86870d0a 0x8c32780030056)) (q (w 0x2272011c027002a 0x2943418141006e 0xde04680090006 0xfe06e806b04cd) (w 0x32ec6a88ce108e5 0x1060048003002a 0x387201bc033006e 0x11cc3df808f017a))) (q (q (w 0x15c41698c7119c2 0x14fc0e186870d0a 0x2d1400a80090006 0x8c1a381c50e2e) (w 0xdc01980030e62 0xd1c00b8049007e 0x10401980a50046 0xbc00a40338066)) (q (w 0xbe01980a50012 0x22c18585350051 0xecc03d8337168a 0x1a1c3428003035a) (w 0x2400b8007004a 0x543048103002a 0x9601580028013 0xa94012864f0011))))) (q (q (q (q (w 0x54019802f000e 0x8c00b80490006 0x1804001c027014a 0x5600c80028013) (w 0xa00bc0cd0005 0x99400140198596 0x9638380028047 0xa013c6670005)) (q (w 0x1c240014029884a 0xbe13e80028057 0xa019c5f50005 0x186c00140378bee) (w 0x1063318002807f 0x10fa021c61f0005 0x20f400140538012 0x1663fa800280ab))) (q (q (w 0xa02dc2cf0005 0xf4001405f813e 0x18e53d8002807b 0xa034caa30005) (w 0x44001406b896a 0x2600487988023 0xa037c12f0005 0x6f40014071814e)) (q (w 0x1d6069800280e7 0xa03dc2210005 0xb24001407f83be 0x20e11480028103) (w 0xa042c0a30005 0x1f40014087818a 0xe03b800280fb 0x1be04a804b00dd)))) (q (q (q (w 0x1de0118bdd0091 0x60c3634089814a 0x12c05d80f7005e 0x2c3a047c0890117) (w 0x1a0c29c85770c46 0x10e021803f082a 0x2c024857716dd 0x10a048c08f0046)) (q (w 0x3840118049007a 0x244015808f020e 0x2cdc01688a08057 0xb638a823f15fe) (w 0x3d401e804b01e5 0x8c0248089005a 0xac04780950122 0xac59b804e8057))) (q (q (w 0x244011808f0092 0xb60a181b48057 0x4e0158e2f0025 0x58c085825f051d) (w 0x20c017805d097a 0x41c46a8061038a 0x7fa021c0230092 0x23ac05988ff0796)) (q (w 0xac009804300ae 0x10e04580138046 0x21a2027c10f11a9 0x1241348bd10126) (w 0x204401181a70046 0x10c02780b30042 0x2352009c02b0026 0x54460e40218322)))))) (q (q (q (q (q (w 0x94425e80cb0022 0x252021c0bb0f0e 0x8c052804f80ae 0xbc09b40138026) (w 0x244a025c04b003e 0x18608981510b1a 0x5c01580130095 0x237408b88aa8027)) (q (w 0x2260ba80768057 0x1ca015cd5b0055 0xac398807386ee 0x1c3c01180770026) (w 0x2272015cbdd0112 0x2ecc45040778222 0x5bc2c6800110be 0x1cc403980768113))) (q (q (w 0x5d4032870f0046 0x403988aa80ef 0x1c3c0118b450ada 0x2e404440018e62) (w 0x5d403b80230002 0x6015801300ca 0xa94015c0d50ae9 0x5bc000804911aa)) (q (w 0x19604580018046 0x4009800b00dd 0x4025802300ca 0x1f40d088de8003) (w 0x1cc405d8103007a 0x4009802311ba 0x30a021c0010086 0x41470a804d01d6)))) (q (q (q (w 0x391c21983b30d32 0x14cc07f869b00da 0x40c011803d1296 0x1f407d801306f2) (w 0x3ec16c80bb0026 0x18201ec0430002 0x1e1c07884bd0022 0xf407d83fb0046)) (q (w 0x4604580010086 0x13a01ec05d00d5 0x401e80110046 0x3c02540438026) (w 0x401e80230022 0x600b80430026 0x1fc001821f0131 0x1bfc37d84d50c5a))) (q (q (w 0x1bd401285051252 0x18a001c0250a0a 0x3f40bf8c1d0066 0xa401d80030292) (w 0x24ac48780748007 0x154405f805900d2 0x4602080250052 0x4e01b807b007d)) (q (w 0xbc01280410006 0xa9400c811f000e 0xac0104003814a 0xa94001804902de) (w 0x252001c08d014a 0x2352003c0a50032 0x16c046841515b2 0x21a400380490a7a))))) (q (q (q (q (w 0x4ec14e4007814a 0x10425e808102d2 0x25200bc01f005e 0x1412003c0a5000e) (w 0x154034801b0152 0x1c02080290026 0x4e052802f004a 0x356c059835910cd)) (q (w 0x4c431801910be 0x46425d4013802a 0x104362811302a2 0x7c01784bd002e) (w 0x4c005816d0006 0x44001c08d000e 0x1c0528048800f 0x1c00580788023))) (q (q (w 0xa3a009c011014a 0x20c0288031006a 0x177200ac0030002 0x57428e805701d2) (w 0x58c04380390d7e 0x17c00f805d0aa6 0x4c00a840d097a 0xbc013810b00b6)) (q (w 0x400180a5000e 0x1c052800e8027 0x562a98002801f 0x228c475804516d9) (w 0x227a00bc001014a 0x2b45c74019808e 0x228c475801515ce 0x4001838511aa)))) (q (q (q (w 0x1c0078057014a 0x12f402086c4802b 0x228c4758005800a 0x64052801f005e) (w 0xbc0024019801e 0x1f9c4ce4005803e 0xc841878737144a 0x6400288d103ce)) (q (w 0x1c44009800f002a 0x1032002c0010022 0x16c1bd807103f2 0x4e00180270216) (w 0x3054338875501a1 0x26741c683910586 0x59c47f830f0e6e 0x3458f8a430166))) (q (q (w 0x4400e80ad00ce 0x23fa006c003014a 0x6d405981670b6e 0x19c409083b30b2a) (w 0x14c14e87dd0ec2 0x15cc2bd829f0012 0x1c445a28731151a 0x440008003014a)) (q (w 0x5400f80f0802b 0x22246e580850d7e 0x3a446a88a3001a 0x2940028013001e) (w 0x15a006c0070006 0x3040014015800e 0x3c00680150033 0xb52002c0050026))))))))) (q (q (w 0x1605280050192 0x2e00580570031 0x1e2002c007000a 0xa7a006c011014a) (w 0x44001810b015a 0x3600680a511aa 0x16540164013802e 0x1f743b0829d0766)) (q (w 0x37740568009053e 0x1c443988a8d168a 0x6400080030022 0x3c0098003023a) (w 0x29400288d5001a 0x4680070016 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h28 h33 h56 h58 h60 h62 h64 h94 h100 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z849 65),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2541⟩,⟨⟨(R u71 Z321 71),(R Z3962 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1000,(R u37 Z1908 37),Z2748⟩,⟨⟨Z488,Z4052,Z488,Z488⟩,Z1225,Z2166,(R u121 Z2943 121)⟩,⟨(R Z651 u69 69),Z1434,Z2359,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u100 Z1750 100),Z2592⟩,⟨⟨(R u71 Z367 71),Z3983,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1058,(R u37 (R u7 Z1971 7) 37),(R Z2829 u56 56)⟩,⟨⟨Z525,Z4074,Z525,Z525⟩,(R u121 Z1268 121),Z2218,(R u57 Z3015 57)⟩,⟨(R u71 Z733 71),(R u94 Z1537 94),Z2394,Z3352⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3902 u22 22),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z919,(R u100 Z1847 100),Z2641⟩,⟨⟨(R u65 Z424 65),(R Z4006 u22 22),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1141 7),(R u120 (R u100 Z2056 100) 120),(R u120 Z2896 120)⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4121,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,(R u94 Z1326 94),Z2250,(R u57 Z3124 57)⟩,⟨Z776,Z1560,Z2434,Z3427⟩⟩,⟨⟨⟨Z286,(R Z3941 u22 22),Z286,Z286⟩,Z961,(R u37 Z1879 37),(R u100 Z2683 100)⟩,⟨⟨Z469,Z4027,Z469,Z469⟩,Z1187,Z2124,(R u57 Z2927 57)⟩,⟨⟨Z596,Z4152,Z596,Z596⟩,Z1385,(R u101 Z2307 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z802,Z1586,Z2485,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,Z866,(R u94 Z1647 94),Z2554⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3967 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1007,(R u101 Z1932 101),(R (R Z2776 u22 22) u56 56)⟩,⟨⟨Z497,Z4057,Z497,Z497⟩,Z1229,Z2170,(R u121 Z2981 121)⟩,⟨(R u94 Z694 94),Z1447,Z2370,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,Z903,(R u100 Z1754 100),Z2604⟩,⟨⟨Z386,Z3989,Z386,Z386⟩,(R Z1072 u69 69),(R u101 (R u71 Z1997 71) 101),(R u120 Z2837 120)⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,(R u121 Z1276 121),Z2222,(R u121 Z3039 121)⟩,⟨(R u71 Z742 71),(R u94 Z1547 94),Z2408,Z3384⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3910,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,Z932,(R u100 Z1855 100),Z2645⟩,⟨⟨Z440,(R Z4010 u22 22),Z440,Z440⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u120 Z2908 120)⟩,⟨⟨Z575,Z4131,Z575,Z575⟩,Z1352,Z2256,(R u121 Z3149 121)⟩,⟨(R Z780 u14 14),Z1565,(R (R Z2456 u64 64) u176 176),Z3446⟩⟩,⟨⟨⟨Z292,Z3945,Z292,Z292⟩,Z970,(R u101 Z1889 101),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,Z1209,(R (R Z2138 u58 58) u170 170),(R u121 Z2931 121)⟩,⟨(R (R Z621 u5 5) u14 14),Z1390,(R u101 Z2317 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z808,Z1591,(R u57 Z2490 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R u101 (R u65 Z1703 65) 101),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z341 7),(R Z3972 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1020,(R u101 Z1937 101),(R u120 Z2791 120)⟩,⟨⟨Z505,Z4064,Z505,Z505⟩,(R u57 Z1244 57),Z2188,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u7 Z710 7),(R (R Z1472 u30 30) u157 157),(R Z2380 u126 126),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3824,(R u65 Z68 65),(R u65 Z68 65)⟩,Z907,Z1763,(R Z2616 u179 179)⟩,⟨⟨(R u1 Z395 1),Z3993,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u94 Z1110 94),(R (R Z2034 u36 36) u56 56),Z2850⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,Z1282,Z2227,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u71 Z749 71),(R (R u94 Z1552 94) u126 126),Z2414,Z3390⟩⟩,⟨⟨⟨Z181,Z3922,Z181,Z181⟩,Z944,(R u100 Z1864 100),Z2651⟩,⟨⟨Z454,Z4017,Z454,Z454⟩,(R u71 Z1163 71),(R Z2086 u33 33),(R u57 Z2919 57)⟩,⟨⟨Z579,Z4135,Z579,Z579⟩,(R (R Z1363 u28 28) u155 155),(R u100 Z2264 100),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z791,Z1571,Z2463,Z3488⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3951,(R u7 Z304 7),(R u7 Z304 7)⟩,Z983,(R u101 Z1896 101),(R u37 Z2710 37)⟩,⟨⟨Z480,Z4040,Z480,Z480⟩,(R u120 Z1215 120),Z2145,(R u121 Z2935 121)⟩,⟨Z631,Z1421,(R u62 Z2332 62),Z3253⟩,⟨(R u1 Z817 1),Z1597,(R u57 Z2503 57),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1732,Z2588⟩,⟨⟨(R u71 Z362 71),(R Z3979 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1046 u5 5) u22 22),(R u101 Z1941 101),(R Z2804 u126 126)⟩,⟨⟨(R Z519 u3 3),Z4070,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u57 Z1251 57),(R Z2195 u171 171),(R u57 Z3011 57)⟩,⟨(R u7 Z719 7),(R u94 Z1529 94),Z2385,Z3325⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,Z911,(R u100 Z1799 100),Z2627⟩,⟨⟨(R u1 Z402 1),(R Z4000 u22 22),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1132 7),(R u120 Z2051 120),(R u120 Z2890 120)⟩,⟨⟨Z551,Z4117,Z551,Z551⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u60 Z2235 60),(R u57 Z3116 57)⟩,⟨Z764,Z1556,Z2424,Z3420⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3930,(R u100 Z185 100),(R u100 Z185 100)⟩,Z950,(R u100 Z1868 100),(R u100 Z2676 100)⟩,⟨⟨(R Z461 u14 14),Z4023,(R Z461 u14 14),(R Z461 u14 14)⟩,(R u71 Z1172 71),(R u121 Z2102 121),(R u57 Z2923 57)⟩,⟨⟨Z591,Z4142,Z591,Z591⟩,Z1378,(R u37 Z2278 37),Z3211⟩,⟨Z797,Z1580,Z2481,Z3506⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3955,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z996 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u37 Z2719 37)⟩,⟨⟨Z484,Z4044,Z484,Z484⟩,(R u120 Z1221 120),Z2159,(R u121 Z2939 121)⟩,⟨Z638,Z1426,(R u62 Z2343 62),Z3260⟩,⟨(R Z833 u145 145),Z1604,(R u121 Z2525 121),Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z856 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547⟩,⟨⟨(R u71 Z327 71),(R Z3963 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1002,(R u37 Z1910 37),Z2753⟩,⟨⟨Z491,Z4054,Z491,Z491⟩,(R u120 Z1226 120),Z2167,(R u121 Z2944 121)⟩,⟨(R u94 Z681 94),Z1437,Z2362,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,Z899,(R u100 Z1751 100),Z2593⟩,⟨⟨(R u71 Z368 71),Z3984,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1060,(R u37 (R u7 Z1973 7) 37),(R Z2830 u56 56)⟩,⟨⟨Z526,Z4078,Z526,Z526⟩,(R u121 Z1270 121),Z2219,(R u121 Z3036 121)⟩,⟨(R u71 Z736 71),(R u94 Z1538 94),Z2401,Z3353⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,Z922,(R u100 Z1848 100),Z2642⟩,⟨⟨(R u65 Z427 65),(R Z4007 u22 22),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1143 7),(R u120 Z2057 120),(R u120 Z2903 120)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4122,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,(R u94 Z1331 94),(R u100 Z2251 100),(R u121 Z3142 121)⟩,⟨Z777,Z1562,Z2435,Z3430⟩⟩,⟨⟨⟨Z287,Z3942,Z287,Z287⟩,Z964,(R u37 Z1880 37),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z470,Z4028,Z470,Z470⟩,Z1199,Z2130,(R u57 Z2928 57)⟩,⟨⟨Z597,Z4153,Z597,Z597⟩,Z1387,(R u101 Z2310 101),(R (R Z3233 u64 64) u191 191)⟩,⟨Z803,Z1588,Z2486,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,Z868,Z1657,Z2560⟩,⟨⟨Z334,(R Z3969 u14 14),Z334,Z334⟩,Z1017,(R u101 Z1933 101),(R u120 Z2780 120)⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,Z1235,Z2181,(R u121 Z2982 121)⟩,⟨(R u94 Z695 94),(R (R Z1469 u30 30) u157 157),Z2373,Z3317⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R u65 Z64 65),(R u65 Z64 65)⟩,Z904,Z1755,Z2606⟩,⟨⟨Z387,Z3990,Z387,Z387⟩,(R Z1073 u69 69),(R u101 (R u71 Z1999 71) 101),(R u120 Z2839 120)⟩,⟨⟨Z535,Z4090,Z535,Z535⟩,(R u121 Z1277 121),Z2223,(R u121 Z3040 121)⟩,⟨(R u71 Z745 71),(R (R u94 Z1548 94) u126 126),Z2409,Z3385⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3914,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z935,(R u100 Z1857 100),Z2646⟩,⟨⟨Z443,(R Z4011 u22 22),Z443,Z443⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R u120 Z2909 120)⟩,⟨⟨Z576,Z4132,Z576,Z576⟩,Z1353,(R u100 Z2258 100),(R u121 Z3150 121)⟩,⟨Z785,Z1566,(R (R Z2458 u64 64) u176 176),Z3449⟩⟩,⟨⟨⟨Z293,Z3947,Z293,Z293⟩,Z971,(R u101 Z1890 101),Z2700⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1210,(R (R Z2140 u58 58) u170 170),(R u121 Z2932 121)⟩,⟨(R (R Z623 u5 5) u14 14),Z1391,Z2325,Z3246⟩,⟨Z809,Z1592,(R u57 Z2493 57),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,(R u101 (R u65 Z1704 65) 101),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z342 7),(R Z3973 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1021,(R u101 Z1938 101),(R u120 Z2792 120)⟩,⟨⟨Z512,Z4066,Z512,Z512⟩,(R u57 Z1245 57),(R Z2191 u171 171),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u7 Z713 7),Z1499,(R Z2381 u126 126),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R u65 Z69 65),(R u65 Z69 65)⟩,Z908,Z1765,(R Z2618 u179 179)⟩,⟨⟨(R u1 Z396 1),Z3994,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u94 Z1119 94),(R u100 Z2048 100),Z2858⟩,⟨⟨Z546,Z4114,Z546,Z546⟩,Z1288,(R u60 Z2229 60),(R u62 (R u57 Z3110 57) 62)⟩,⟨(R u71 Z751 71),Z1553,Z2415,Z3412⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3924,(R u100 Z182 100),(R u100 Z182 100)⟩,Z945,(R u100 Z1865 100),(R u60 Z2656 60)⟩,⟨⟨Z455,Z4018,Z455,Z455⟩,(R u71 Z1165 71),(R u121 Z2093 121),(R u57 Z2920 57)⟩,⟨⟨Z580,Z4139,Z580,Z580⟩,(R (R Z1364 u28 28) u155 155),(R u100 Z2267 100),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z794,Z1572,Z2465,Z3491⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3952,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z992 u28 28) u148 148),(R u101 Z1898 101),(R u37 Z2712 37)⟩,⟨⟨Z481,Z4041,Z481,Z481⟩,(R u120 Z1217 120),Z2147,(R u121 Z2936 121)⟩,⟨Z632,Z1422,(R u62 Z2335 62),Z3257⟩,⟨(R u1 Z821 1),Z1598,(R u121 Z2516 121),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z892,(R (R Z1734 u33 33) u36 36),Z2589⟩,⟨⟨(R u71 Z363 71),(R Z3980 u22 22),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R Z1047 u5 5) u22 22),Z1957,Z2806⟩,⟨⟨Z520,Z4071,Z520,Z520⟩,(R u57 Z1253 57),Z2201,(R u57 Z3012 57)⟩,⟨(R u7 Z722 7),(R u94 Z1531 94),Z2388,Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z913,Z1817,Z2632⟩,⟨⟨(R Z410 u137 137),(R Z4001 u22 22),(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1135 7),Z2052,(R u120 Z2892 120)⟩,⟨⟨Z553,Z4118,Z553,Z553⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2236,(R u57 Z3117 57)⟩,⟨Z765,Z1557,Z2427,Z3422⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3938,(R u100 Z186 100),(R u100 Z186 100)⟩,Z952,(R u100 Z1869 100),Z2677⟩,⟨⟨(R Z462 u14 14),Z4024,(R Z462 u14 14),(R Z462 u14 14)⟩,(R u71 Z1174 71),(R u121 Z2106 121),(R u57 Z2924 57)⟩,⟨⟨Z593,Z4146,Z593,Z593⟩,Z1379,(R u37 Z2281 37),Z3226⟩,⟨Z799,Z1583,Z2482,Z3517⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z3959,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z997,Z1905,(R u101 Z2729 101)⟩,⟨⟨Z485,Z4045,Z485,Z485⟩,Z1222,Z2161,(R u121 Z2940 121)⟩,⟨Z644,Z1428,(R u62 Z2346 62),Z3261⟩,⟨(R u65 Z840 65),Z1606,(R u121 Z2529 121),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R u1 Z15 1),(R u1 Z15 1)⟩,Z859,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2548⟩,⟨⟨(R u71 Z328 71),(R Z3964 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1004,(R u37 Z1911 37),(R u62 Z2758 62)⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,(R u120 Z1227 120),Z2168,(R u121 Z2945 121)⟩,⟨(R u94 Z686 94),(R Z1442 u124 124),Z2366,Z3300⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,(R u1 Z44 1),(R u1 Z44 1)⟩,Z901,(R u100 Z1752 100),Z2594⟩,⟨⟨(R u71 Z369 71),Z3986,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1067,(R u37 (R u7 Z1974 7) 37),(R u120 Z2833 120)⟩,⟨⟨Z529,Z4083,Z529,Z529⟩,(R u121 Z1271 121),Z2220,(R u121 Z3037 121)⟩,⟨(R u71 Z739 71),(R u94 Z1540 94),Z2404,Z3359⟩⟩,⟨⟨⟨Z155,Z3906,Z155,Z155⟩,Z924,(R u100 Z1852 100),Z2643⟩,⟨⟨(R u65 Z428 65),(R Z4008 u22 22),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1145 7),Z2064,(R u120 Z2906 120)⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z4123,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,Z1338,Z2253,(R u121 Z3143 121)⟩,⟨Z778,Z1563,Z2437,Z3443⟩⟩,⟨⟨⟨Z288,Z3943,Z288,Z288⟩,Z966,(R u37 Z1885 37),(R u120 Z2686 120)⟩,⟨⟨Z472,Z4029,Z472,Z472⟩,(R (R Z1205 u22 22) u56 56),Z2132,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z598,Z4157,Z598,Z598⟩,Z1388,(R u101 Z2313 101),(R (R Z3234 u64 64) u191 191)⟩,⟨Z804,Z1589,Z2487,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,(R u65 Z22 65),(R u65 Z22 65)⟩,Z873,(R u101 (R u65 Z1692 65) 101),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z339 7),(R Z3970 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1018,(R u101 Z1934 101),(R u120 Z2783 120)⟩,⟨⟨Z500,Z4059,Z500,Z500⟩,(R u57 Z1239 57),Z2183,Z2999⟩,⟨Z700,(R (R Z1470 u30 30) u157 157),(R Z2378 u126 126),Z3318⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,Z905,Z1756,Z2613⟩,⟨⟨(R u1 Z389 1),Z3991,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u94 Z1104 94),(R u101 (R u71 Z2000 71) 101),(R u120 Z2841 120)⟩,⟨⟨Z538,Z4092,Z538,Z538⟩,(R u121 Z1279 121),Z2224,(R u121 Z3041 121)⟩,⟨(R u71 Z746 71),(R (R u94 Z1550 94) u126 126),Z2411,Z3386⟩⟩,⟨⟨⟨Z179,Z3919,Z179,Z179⟩,(R Z938 u3 3),(R u100 Z1858 100),Z2647⟩,⟨⟨Z444,(R Z4012 u22 22),Z444,Z444⟩,(R u71 Z1158 71),(R u57 Z2076 57),(R u120 Z2910 120)⟩,⟨⟨Z577,Z4133,Z577,Z577⟩,Z1358,(R u100 Z2260 100),(R u62 Z3166 62)⟩,⟨Z788,Z1568,(R (R Z2460 u64 64) u176 176),Z3469⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3949,(R Z296 u69 69),(R Z296 u69 69)⟩,Z976,(R u101 Z1891 101),(R u37 Z2703 37)⟩,⟨⟨Z478,Z4037,Z478,Z478⟩,(R u120 Z1212 120),(R (R Z2141 u58 58) u170 170),(R u121 Z2933 121)⟩,⟨Z626,Z1392,Z2329,Z3251⟩,⟨Z811,Z1594,(R u57 Z2497 57),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3706,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1712,Z2577⟩,⟨⟨(R u7 Z343 7),(R Z3974 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1022,(R u101 Z1939 101),(R u120 Z2795 120)⟩,⟨⟨(R Z514 u3 3),Z4068,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u57 Z1248 57),(R Z2193 u171 171),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u7 Z714 7),(R u94 Z1527 94),Z2382,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z909,(R (R (R Z1787 u3 3) u33 33) u36 36),(R Z2619 u179 179)⟩,⟨⟨(R u1 Z398 1),Z3998,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1125,(R u120 (R u100 Z2049 100) 120),(R u120 Z2887 120)⟩,⟨⟨Z547,Z4115,Z547,Z547⟩,Z1296,Z2230,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z754,Z1554,Z2418,Z3415⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3926,(R u100 Z183 100),(R u100 Z183 100)⟩,Z947,(R u100 Z1866 100),(R u60 Z2662 60)⟩,⟨⟨Z456,Z4019,Z456,Z456⟩,(R u71 Z1167 71),(R u121 Z2096 121),(R u57 Z2921 57)⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,(R (R Z1365 u28 28) u155 155),(R Z2272 u124 124),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z795,Z1577,Z2468,Z3500⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3953,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z994 u28 28) u148 148),(R u101 Z1899 101),(R u37 Z2714 37)⟩,⟨⟨Z482,Z4042,Z482,Z482⟩,Z1219,Z2150,(R u121 Z2937 121)⟩,⟨Z635,Z1423,Z2340,Z3258⟩,⟨(R u1 Z823 1),Z1600,(R u121 Z2519 121),Z3632⟩⟩⟩,⟨⟨⟨⟨Z35,Z3752,Z35,Z35⟩,Z894,(R (R Z1735 u33 33) u36 36),Z2590⟩,⟨⟨(R u71 Z365 71),Z3981,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1050,Z1958,Z2817⟩,⟨⟨Z522,Z4072,Z522,Z522⟩,(R u57 Z1254 57),Z2214,(R u57 Z3013 57)⟩,⟨(R u7 Z723 7),(R u94 Z1532 94),Z2389,Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3898 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z915,(R u100 Z1845 100),Z2637⟩,⟨⟨(R u65 Z415 65),(R Z4002 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1137 7),(R u120 (R u100 Z2054 100) 120),(R u120 Z2893 120)⟩,⟨⟨Z559,Z4119,Z559,Z559⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u60 Z2239 60),(R u57 Z3118 57)⟩,⟨Z768,Z1558,Z2430,Z3424⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z3939 u14 14),(R u100 Z187 100),(R u100 Z187 100)⟩,Z954,(R u100 Z1870 100),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z465 u14 14),Z4025,(R Z465 u14 14),(R Z465 u14 14)⟩,(R u71 Z1175 71),(R u121 Z2109 121),(R u57 Z2925 57)⟩,⟨⟨Z594,Z4147,Z594,Z594⟩,Z1381,(R u37 Z2285 37),Z3227⟩,⟨Z800,Z1584,Z2483,Z3519⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z3960 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,Z998,(R u37 Z1906 37),(R u101 Z2740 101)⟩,⟨⟨Z486,Z4049,Z486,Z486⟩,(R u120 Z1223 120),Z2164,(R u121 Z2941 121)⟩,⟨(R Z647 u69 69),Z1431,(R Z2351 u14 14),Z3262⟩,⟨(R u65 Z845 65),Z1614,(R u121 Z2532 121),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3666,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z864,(R u94 Z1634 94),Z2553⟩,⟨⟨(R u71 Z330 71),(R Z3965 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1005,(R u37 Z1913 37),(R u62 Z2770 62)⟩,⟨⟨Z496,Z4056,Z496,Z496⟩,(R u120 Z1228 120),Z2169,(R u121 Z2980 121)⟩,⟨(R u94 Z690 94),(R Z1446 u124 124),Z2368,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R u1 Z45 1),(R u1 Z45 1)⟩,Z902,(R u100 Z1753 100),Z2600⟩,⟨⟨(R u71 Z370 71),Z3988,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1070 u69 69),(R u101 (R u71 Z1988 71) 101),(R u120 Z2834 120)⟩,⟨⟨Z531,Z4086,Z531,Z531⟩,(R u121 Z1274 121),Z2221,(R u121 Z3038 121)⟩,⟨(R u71 Z740 71),(R u94 Z1543 94),Z2406,Z3382⟩⟩,⟨⟨⟨Z158,Z3908,Z158,Z158⟩,Z926,(R u100 Z1853 100),Z2644⟩,⟨⟨Z436,(R Z4009 u22 22),Z436,Z436⟩,(R u7 Z1146 7),(R u57 Z2067 57),(R u120 Z2907 120)⟩,⟨⟨Z573,Z4130,Z573,Z573⟩,Z1341,(R u100 Z2254 100),(R u121 Z3144 121)⟩,⟨(R Z779 u14 14),Z1564,Z2439,Z3445⟩⟩,⟨⟨⟨Z290,Z3944,Z290,Z290⟩,Z969,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u100 Z2689 100)⟩,⟨⟨Z473,Z4033,Z473,Z473⟩,(R (R Z1206 u22 22) u56 56),Z2135,(R u121 Z2930 121)⟩,⟨⟨Z599,Z4161,Z599,Z599⟩,Z1389,(R u101 Z2316 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z805,Z1590,Z2488,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R u101 (R u65 Z1698 65) 101),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z340 7),(R Z3971 u14 14),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,(R u101 Z1936 101),Z2786⟩,⟨⟨Z503,Z4060,Z503,Z503⟩,(R u57 Z1242 57),Z2185,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u7 Z707 7),(R (R Z1471 u30 30) u157 157),(R Z2379 u126 126),Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,Z906,Z1758,(R Z2615 u179 179)⟩,⟨⟨(R u1 Z392 1),Z3992,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u94 Z1107 94),Z2011,Z2843⟩,⟨⟨Z540,Z4094,Z540,Z540⟩,(R u121 Z1280 121),(R u60 Z2226 60),Z3105⟩,⟨(R u71 Z748 71),(R (R u94 Z1551 94) u126 126),Z2412,Z3388⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3920,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z940 u3 3),(R u100 Z1859 100),(R u60 Z2649 60)⟩,⟨⟨Z450,(R Z4016 u22 22),Z450,Z450⟩,(R u71 Z1161 71),(R u57 Z2080 57),(R u120 Z2911 120)⟩,⟨⟨Z578,Z4134,Z578,Z578⟩,(R (R Z1362 u28 28) u155 155),Z2262,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z790,Z1569,(R (R Z2461 u64 64) u176 176),Z3472⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3950,(R Z298 u69 69),(R Z298 u69 69)⟩,Z982,(R u101 Z1895 101),(R u37 Z2706 37)⟩,⟨⟨Z479,Z4039,Z479,Z479⟩,Z1213,(R (R Z2143 u58 58) u170 170),(R u121 Z2934 121)⟩,⟨Z628,Z1393,Z2330,Z3252⟩,⟨(R u1 Z814 1),Z1595,(R u57 Z2499 57),Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z887 u22 22),Z1729,Z2586⟩,⟨⟨(R u7 Z344 7),(R Z3975 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1023,(R u101 Z1940 101),Z2798⟩,⟨⟨(R Z515 u3 3),Z4069,(R Z515 u3 3),(R Z515 u3 3)⟩,(R u57 Z1250 57),(R Z2194 u171 171),(R u57 Z3010 57)⟩,⟨(R u7 Z716 7),(R u94 Z1528 94),Z2383,Z3324⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,Z910,(R (R (R Z1788 u3 3) u33 33) u36 36),(R Z2620 u179 179)⟩,⟨⟨(R u1 Z401 1),(R Z3999 u22 22),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1129,(R u100 Z2050 100),(R u120 Z2889 120)⟩,⟨⟨Z550,Z4116,Z550,Z550⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u60 Z2233 60),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z758,Z1555,Z2420,Z3417⟩⟩,⟨⟨⟨Z184,Z3928,Z184,Z184⟩,Z948,(R u100 Z1867 100),(R u120 Z2674 120)⟩,⟨⟨Z460,Z4021,Z460,Z460⟩,(R u71 Z1171 71),(R u121 Z2100 121),(R u57 Z2922 57)⟩,⟨⟨Z586,Z4141,Z586,Z586⟩,(R (R Z1366 u28 28) u155 155),Z2276,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z796,Z1579,Z2479,Z3501⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3954,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z995 u28 28) u148 148),(R u101 Z1901 101),(R u37 Z2716 37)⟩,⟨⟨Z483,Z4043,Z483,Z483⟩,Z1220,Z2152,(R u121 Z2938 121)⟩,⟨Z637,Z1425,(R u62 Z2341 62),Z3259⟩,⟨(R u1 Z828 1),Z1603,(R u121 Z2523 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3753,(R u1 Z37 1),(R u1 Z37 1)⟩,Z895,(R u100 Z1749 100),Z2591⟩,⟨⟨(R u71 Z366 71),Z3982,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),Z2824⟩,⟨⟨Z523,Z4073,Z523,Z523⟩,(R u121 Z1265 121),Z2217,(R u57 Z3014 57)⟩,⟨(R u7 Z725 7),(R u94 Z1534 94),Z2392,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3900,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z917,(R u100 Z1846 100),Z2639⟩,⟨⟨(R u65 Z418 65),(R Z4004 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1139 7),(R u100 Z2055 100),(R u120 Z2894 120)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z4120,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1317,(R u60 Z2242 60),(R u57 Z3123 57)⟩,⟨Z775,Z1559,Z2432,Z3425⟩⟩,⟨⟨⟨Z188,Z3940,Z188,Z188⟩,Z958,(R u37 Z1873 37),(R u120 Z2680 120)⟩,⟨⟨Z467,Z4026,Z467,Z467⟩,Z1182,Z2117,(R u57 Z2926 57)⟩,⟨⟨Z595,Z4148,Z595,Z595⟩,Z1384,(R u101 Z2304 101),Z3231⟩,⟨Z801,Z1585,Z2484,Z3522⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z3961 u14 14) u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,Z999,(R u37 Z1907 37),(R u101 Z2742 101)⟩,⟨⟨Z487,Z4050,Z487,Z487⟩,(R u120 Z1224 120),Z2165,(R u121 Z2942 121)⟩,⟨(R Z649 u69 69),Z1432,Z2356,Z3263⟩,⟨(R u65 Z847 65),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2537,Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
