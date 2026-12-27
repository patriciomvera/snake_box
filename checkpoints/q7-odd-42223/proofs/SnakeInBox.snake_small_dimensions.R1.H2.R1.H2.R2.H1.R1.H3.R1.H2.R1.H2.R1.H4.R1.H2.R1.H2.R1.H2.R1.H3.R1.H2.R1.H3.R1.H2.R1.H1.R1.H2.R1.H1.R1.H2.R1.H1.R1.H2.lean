import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125357211287616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 15101206733) (lf 7986667575)) (node (node (lf 1187975) (lf 139654889193596) (lf 1187975) (lf 1187975)) (lf 1466419) (lf 123709890977949) (lf 3252619)) (node (lf 101165338640520) (lf 104465551409306) (lf 130307497435301) (lf 1409031)) (node (lf 15235080355) (lf 97926090784102505085681668) (lf 16980484269) (lf 98967321215016))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 97318390292621) (lf 46734814781461) (lf 16980599003)) (node (lf 14026940557) (lf 33538661834773) (lf 69825364451359) (lf 3326231)) (node (lf 990879889489084556) (lf 12953575607) (lf 9076843046387410583718) (lf 1106004)) (node (lf 125905692565667) (lf 1646665) (lf 16040911023) (lf 12215222326))) (node (node (node (lf 1122313) (lf 1695828) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 794711) (lf 139105000063196)) (node (lf 46732801122323) (lf 531454995955236886) (lf 123710025212113) (lf 3178821)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 128108608659625) (lf 100065759117336)) (node (lf 8412526040113757855876) (lf 1794253) (lf 1153052362329948336) (lf 12080144436))) (node (node (node (lf 95117487743109) (lf 16912449620) (lf 95117487743109) (lf 95117487743109)) (lf 97318524526761) (lf 14832853203) (lf 9408965512754617893054)) (node (lf 118208171548823) (lf 106115288719529) (lf 7181492323) (lf 3342687)) (node (lf 88521223381137) (lf 9445602264933327044768) (lf 16040943787) (lf 12080873524)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 2056403) (lf 13893025846)))) (node (node (node (node (lf 1597573) (lf 13423370312) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 123709085524113) (lf 16577781975)) (node (lf 1302663) (lf 3691405347) (lf 139103322218653) (lf 3326211)) (node (lf 10537361555) (lf 137450900242586) (lf 1062975421309026468) (lf 12214255623)) (node (lf 55528088969251) (lf 125907840311429) (lf 139104127393965) (lf 13087604776))) (node (node (node (lf 13221601413) (lf 17046683715) (lf 13221601413) (lf 13221601413)) (lf 130303739125901) (lf 1761367) (lf 2089211)) (node (lf 14027071633) (lf 29140413874196) (lf 140202833862875) (lf 3178789)) (node (lf 4228128799) (lf 106115691372719) (lf 7047274597) (lf 15033491552)) (node (lf 125905692598437) (lf 1044949476249747652) (lf 140203773452463) (lf 13423181896))) (node (node (node (lf 79791760533807327459983364) (lf 15034081376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 6510256201) (lf 572024230805094494)) (node (lf 10182981044251920580612) (lf 135802505339063) (lf 141302345474257) (lf 3195211)) (node (lf 53330676293663) (lf 35738289143840) (lf 15638241481) (lf 109961363914776)) (node (lf 56628540153895) (lf 1794243) (lf 974947) (lf 13893009460))) (node (node (node (lf 95118293049477) (lf 126458199326806) (lf 95118293049477) (lf 95118293049477)) (lf 11879702697) (lf 14967070875) (lf 17249067233)) (node (lf 118209782210711) (lf 106115288703129) (lf 15369789603) (lf 3244399)) (node (lf 123705863938193) (lf 680003) (lf 68726792429645) (lf 1597596)) (node (lf 1384489) (lf 8707854109071898083468) (lf 1728691) (lf 125356540198966)))) (node (node (node (node (lf 1597587) (lf 688195) (lf 1597587) (lf 1597587)) (lf 11611234467) (lf 5839167571) (lf 2056315)) (node (lf 1695919) (lf 12148170915) (lf 1135030266232520860) (lf 3211535)) (node (lf 981871590655615122) (lf 1564735) (lf 4353927054535982596134) (lf 548871)) (node (lf 55528088969221) (lf 1026932878448541828) (lf 69826438324271) (lf 11274977320))) (node (node (node (lf 73735) (lf 13422461000) (lf 73735) (lf 73735)) (lf 8707655931444491223180) (lf 999917328870719638) (lf 68726792364093)) (node (lf 1543675923) (lf 101167217918116) (lf 140202833862815) (lf 3260721)) (node (lf 10805829787) (lf 140200686117023) (lf 7047274537) (lf 16912449543)) (node (lf 99517413499013) (lf 1044949476249731208) (lf 16040960177) (lf 14362706006))) (node (node (node (lf 110511187370117) (lf 16912449615) (lf 110511187370117) (lf 110511187370117)) (lf 12819226791) (lf 5704851481) (lf 572022031244836926)) (node (lf 47832447000599) (lf 9076653869361651925158) (lf 1153045214564941984) (lf 3277139)) (node (lf 10625612834976808763408) (lf 106115691389089) (lf 1049465172316979368) (lf 117657945423896)) (node (lf 100616656707747) (lf 1679437) (lf 811091) (lf 125356405981236))) (node (node (node (lf 918828891648401540) (lf 126458870415456) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 1810525) (lf 17249050817)) (node (lf 2214797335) (lf 864792845495992472) (lf 1876069) (lf 3252619)) (node (lf 123708011454617) (lf 1728707) (lf 15906726061) (lf 1278036)) (node (lf 468400752277372936) (lf 909391) (lf 974951) (lf 12885450816)))) (node (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 15772016811) (lf 14430134419) (lf 8523833451)) (node (lf 3288473609) (lf 12282388627) (lf 69825498701915) (lf 3326223)) (node (lf 121506840682637) (lf 69823350956079) (lf 131407143297191) (lf 1695751)) (node (lf 95119098552483) (lf 127008023060679) (lf 16040943847) (lf 126455112319016))) (node (node (node (lf 1122439) (lf 126457259802696) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 9076798001593970114710) (lf 68726725247036)) (node (lf 14161207443) (lf 30239992635415) (lf 9371950412022486253726) (lf 3244349)) (node (lf 10671579287) (lf 17114325167) (lf 57731139051561) (lf 10470227992)) (node (lf 6641602578041397330052) (lf 876635) (lf 17248886961) (lf 16912842876))) (node (node (node (lf 110512261177481) (lf 14362001492) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 598041) (lf 9445881521099734106302)) (node (lf 87421443301523) (lf 9076653868811560468630) (lf 1859683) (lf 3211615)) (node (lf 123705863954589) (lf 869299194036617376) (lf 7449960547) (lf 138548666662936)) (node (lf 127005875314855) (lf 14027432133) (lf 2023651) (lf 105565330604086))) (node (node (node (lf 385055) (lf 138553766936676) (lf 385055) (lf 385055)) (lf 106114751733905) (lf 68725987057741) (lf 3162371)) (node (lf 101715094462601) (lf 12819194011) (lf 486445941139456036) (lf 10201653272)) (node (lf 11476967587) (lf 55531042054213) (lf 16980484325) (lf 15436316774)) (node (lf 101716705222823) (lf 1958095) (lf 8523800663) (lf 13893107776))))) (node (node (node (node (node (lf 1106053) (lf 126456722931776) (lf 1106053) (lf 1106053)) (lf 8560118009301034123428) (lf 123709085556881) (lf 17114783975)) (node (lf 1302673) (lf 3691421747) (lf 139103053766813) (lf 3260675)) (node (lf 828750302635278472) (lf 137451705614506) (lf 1062977070778040516) (lf 1409159)) (node (lf 8338730055520019054755) (lf 125907840344261) (lf 15906480301) (lf 100066832859176))) (node (node (node (lf 11074084997) (lf 15436636262) (lf 11074084997) (lf 11074084997)) (lf 130304007577771) (lf 6241820741) (lf 2072827)) (node (lf 10805715081) (lf 33538661720085) (lf 69825364418591) (lf 3178785)) (node (lf 120956816408716) (lf 12953575599) (lf 9076870068535266164902) (lf 14362001415)) (node (lf 125906229436579) (lf 40136939708425) (lf 17114718383) (lf 12886310976))) (node (node (node (lf 22541666164741) (lf 14362001487) (lf 22541666164741) (lf 22541666164741)) (lf 11879702699) (lf 6510272537) (lf 140754468831452)) (node (lf 29138736029701) (lf 531458844581478422) (lf 141302345490653) (lf 3211591)) (node (lf 14966841503) (lf 1581121) (lf 15638257865) (lf 105563317338136)) (node (lf 1368103) (lf 1925325) (lf 1153052362061512880) (lf 13087703092))) (node (node (node (lf 95118293082253) (lf 17046683732) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783085) (lf 16846135515) (lf 17249067261)) (node (lf 118209782161559) (lf 106115288719513) (lf 6913024035) (lf 3178861)) (node (lf 106113677893785) (lf 1153027619828400288) (lf 9224444023324234498218) (lf 12215091254)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 2056371) (lf 12214501430)))) (node (node (node (node (lf 1204359) (lf 1695811) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 14027399313) (lf 16577781943)) (node (lf 1433735) (lf 3691405331) (lf 139103053652125) (lf 3350935)) (node (lf 14698127515) (lf 1126004372394033306) (lf 1062977070777794724) (lf 12214919222)) (node (lf 55528894275619) (lf 1026932878649893058) (lf 9298226494919463764140) (lf 109962437656616))) (node (node (node (lf 13221798021) (lf 17047249022) (lf 13221798021) (lf 13221798021)) (lf 130303739076749) (lf 52232641372183) (lf 2056427)) (node (lf 14027202705) (lf 32988905898004) (lf 123710025195679) (lf 3211559)) (node (lf 6375612447) (lf 106115691372703) (lf 57731273498697) (lf 15301640199)) (node (lf 99517145063557) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 1409103))) (node (node (node (lf 84122371432581) (lf 15301640271) (lf 84122371432581) (lf 84122371432581)) (lf 11745452199) (lf 794709) (lf 572024230805094462)) (node (lf 1237015) (lf 100617327796375) (lf 141302345474209) (lf 3244363)) (node (lf 35736342700049) (lf 35738289045536) (lf 15638241449) (lf 10201194520)) (node (lf 56628540137507) (lf 1925315) (lf 974899) (lf 12080283700))) (node (node (node (lf 112710479093893) (lf 138552827412566) (lf 112710479093893) (lf 112710479093893)) (lf 12953460911) (lf 14698569883) (lf 17249067201)) (node (lf 6715326495144419672198) (lf 101716973658265) (lf 15772475619) (lf 3260783)) (node (lf 123708011454621) (lf 811075) (lf 1639370194860933196) (lf 13423050824)) (node (lf 26940786663461) (lf 1695823) (lf 1126035161941164210) (lf 126456051843126)))) (node (node (node (node (lf 1597603) (lf 1597524) (lf 1597603) (lf 1597603)) (lf 129204227498147) (lf 5704933395) (lf 8523849851)) (node (lf 927837191354318982) (lf 12148170899) (lf 1135028616763637916) (lf 3244303)) (node (lf 88521223397517) (lf 35738356211759) (lf 4353900032388126785574) (lf 1105987)) (node (lf 55528894275589) (lf 1630279) (lf 69826438291503) (lf 117659019165736))) (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 1062946280693907596) (lf 1108007568553951382) (lf 68727664902236)) (node (lf 3422724115) (lf 12148162724) (lf 140202699612375) (lf 3326257)) (node (lf 10805829783) (lf 12819292335) (lf 57731273269289) (lf 16912539772)) (node (lf 125906229502117) (lf 647245) (lf 17248936169) (lf 15033794656))) (node (node (node (lf 110512261111941) (lf 16913129596) (lf 110512261111941) (lf 110512261111941)) (lf 16040452263) (lf 696345) (lf 141304358756543)) (node (lf 47832446984211) (lf 9076653869361651925142) (lf 9445746397716005126304) (lf 3342675)) (node (lf 10625756950164884619280) (lf 141300197744825) (lf 1925227) (lf 123155503644696)) (node (lf 127004935774371) (lf 6241755205) (lf 811059) (lf 126455917625396))) (node (node (node (lf 253969) (lf 138553498501216) (lf 253969) (lf 253969)) (lf 106114751766673) (lf 68725987057755) (lf 141304224555201)) (node (lf 2214797333) (lf 833265998702641304) (lf 59930162520101) (lf 3187075)) (node (lf 123708011454609) (lf 1859779) (lf 139104127639781) (lf 14362574934)) (node (lf 468400752277356552) (lf 1712335) (lf 974935) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 15771984035) (lf 14698569875) (lf 8523833435)) (node (lf 5435957257) (lf 1466531) (lf 69825498701911) (lf 3178773)) (node (lf 87971467575436) (lf 69823350956063) (lf 9076870068535266394310) (lf 1105999)) (node (lf 99517145063587) (lf 7896134315035445444742) (lf 17114718443) (lf 138549740404776))) (node (node (node (lf 1237127) (lf 138551887888456) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 6510272597) (lf 1153060609606910172)) (node (lf 14161240211) (lf 279253416822489110) (lf 1843297) (lf 3277117)) (node (lf 12819095707) (lf 17114325151) (lf 7047028777) (lf 92369177608216)) (node (lf 8412526040113757855906) (lf 12175328519692063703106) (lf 1153052362330144976) (lf 17047060606))) (node (node (node (lf 110512261243017) (lf 15033172052) (lf 110512261243017) (lf 110512261243017)) (lf 35737416622121) (lf 1794139) (lf 9445881521099733975230)) (node (lf 100615582834835) (lf 106115288719541) (lf 6913040483) (lf 3244383)) (node (lf 106113677910169) (lf 1153027620231119024) (lf 16040960235) (lf 139648178307096)) (node (lf 127005338427555) (lf 14832771277) (lf 2023635) (lf 13087719478))) (node (node (node (lf 647199) (lf 139653278580836) (lf 647199) (lf 647199)) (lf 12953460905) (lf 68725718556749) (lf 3187075)) (node (lf 828750302635278472) (lf 16845889691) (lf 468429893160960036) (lf 1277959)) (node (lf 15235063971) (lf 55530236715013) (lf 15906676941) (lf 16912711804)) (node (lf 101716168335497) (lf 1712209) (lf 8523800631) (lf 12885590080))))) (node (node (node (node (node (lf 1204357) (lf 138551351017536) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 14027432081) (lf 17114783959)) (node (lf 1433745) (lf 3557187619) (lf 139103322218701) (lf 3285391)) (node (lf 101165808427144) (lf 137451705614490) (lf 1062977070778040484) (lf 12080021511)) (node (lf 1351717) (lf 112713432342661) (lf 139104127590573) (lf 105564391079976))) (node (node (node (lf 13221568645) (lf 16912449603) (lf 13221568645) (lf 13221568645)) (lf 95119232770189) (lf 5704818709) (lf 17114816747)) (node (lf 11879456905) (lf 32988906012708) (lf 105784551419033653416149022) (lf 3211553)) (node (lf 120957017759884) (lf 12953575583) (lf 9076870067985174806694) (lf 14362402902)) (node (lf 99517413531813) (lf 114912455614661) (lf 140203773485287) (lf 1409091))) (node (node (node (lf 22541666230281) (lf 14362992726) (lf 22541666230281) (lf 22541666230281)) (lf 11879702695) (lf 712777) (lf 2089087)) (node (lf 46732801155093) (lf 105015777091751) (lf 123710025212065) (lf 3342663)) (node (lf 1318945) (lf 35738356260913) (lf 15638257833) (lf 10201096216)) (node (lf 30239321546787) (lf 1794255) (lf 1153051262549885104) (lf 109963242962996))) (node (node (node (lf 112710479126669) (lf 123159664394326) (lf 112710479126669) (lf 112710479126669)) (lf 11879702701) (lf 14832853147) (lf 141304359002337)) (node (lf 118208171532435) (lf 101717107875993) (lf 15504023779) (lf 3244397)) (node (lf 123705863938201) (lf 565315) (lf 1941613) (lf 12886179904)) (node (lf 8486322024707362447494) (lf 15906611405) (lf 1859795) (lf 117659958689846)))) (node (node (node (node (lf 1335431) (lf 1597519) (lf 1335431) (lf 1335431)) (lf 11745468587) (lf 15101206673) (lf 16577650871)) (node (lf 1433759) (lf 12282405043) (lf 1135030266232520908) (lf 3227913)) (node (lf 10671579283) (lf 68723839311925) (lf 1892455) (lf 12885426183)) (node (lf 29139809902597) (lf 918844288368394372) (lf 1957999) (lf 11274936360))) (node (node (node (lf 882795696314450053) (lf 13422420040) (lf 882795696314450053) (lf 882795696314450053)) (lf 792728653582860428) (lf 122609976533143) (lf 2056411)) (node (lf 7674638256168252833928) (lf 101167217918116) (lf 140202833862871) (lf 3309863)) (node (lf 4228112407) (lf 140200686117047) (lf 57731273498665) (lf 15301927012)) (node (lf 125906229469349) (lf 1044945627757707400) (lf 16040960233) (lf 1695916))) (node (node (node (lf 92918464454789) (lf 15302516836) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 6510256153) (lf 572024230804963390)) (node (lf 30238247673875) (lf 105015642742935) (lf 1153045214564942032) (lf 3260747)) (node (lf 53330676293657) (lf 35738154827808) (lf 128108474212521) (lf 13892780056)) (node (lf 88858040197222780681601030) (lf 1925339) (lf 1007715) (lf 117659824472116))) (node (node (node (lf 112711552966797) (lf 139652339056726) (lf 112711552966797) (lf 112711552966797)) (lf 106114751766697) (lf 16846119067) (lf 141304358772929)) (node (lf 7895918115861830975622) (lf 106115288604825) (lf 15504007331) (lf 3285391)) (node (lf 106113677861009) (lf 1614019) (lf 15906726117) (lf 1278031)) (node (lf 468400752277372964) (lf 647239) (lf 2023543) (lf 138550679928886)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 15772000427) (lf 102157552558725185994768402) (lf 8389615723)) (node (lf 1187857) (lf 1499315) (lf 1135030266232406172) (lf 3260687)) (node (lf 121506840682651) (lf 35738356211743) (lf 4353927054535982366758) (lf 1597575)) (node (lf 10773132748219717271556) (lf 56630687899719) (lf 13503516619794991923246) (lf 123156577386536))) (node (node (node (lf 319495) (lf 123158724870216) (lf 319495) (lf 319495)) (lf 1062944631225090188) (lf 1108003719927611542) (lf 68727664902204)) (node (lf 5570224147) (lf 12349513892) (lf 8265145767599913156766) (lf 3178813)) (node (lf 12819112095) (lf 12819292319) (lf 7047258185) (lf 17046683655)) (node (lf 125905692565637) (lf 745551) (lf 17248919785) (lf 15302230116))) (node (node (node (lf 92919001391241) (lf 17046683727) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 794697) (lf 140203773386943)) (node (lf 47832447049751) (lf 9076626847213796245654) (lf 1153045214564843680) (lf 3277149)) (node (lf 88521357631641) (lf 141300197744817) (lf 7449976939) (lf 125354526933016)) (node (lf 100617059377319) (lf 7315497029) (lf 549504032302579762) (lf 138550545711156))) (node (node (node (lf 385041) (lf 139653010145376) (lf 385041) (lf 385041)) (lf 12953460909) (lf 68725718605909) (lf 17248821441)) (node (lf 88520954929289) (lf 864792845495894168) (lf 59930430971941) (lf 3219847)) (node (lf 2617548835) (lf 1613893) (lf 130307900350637) (lf 15033663584)) (node (lf 92919941079177) (lf 1695943) (lf 974903) (lf 109964048269376)))) (node (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 1053937981860438178) (lf 981902380672499858) (lf 17114833147)) (node (lf 3288604689) (lf 1466515) (lf 69825498701855) (lf 3211543)) (node (lf 990879889489084556) (lf 69823216672815) (lf 9076870068535266394278) (lf 1695879)) (node (lf 125905424130211) (lf 8486430125394151096454) (lf 16040943791) (lf 139649252048936))) (node (node (node (lf 1368199) (lf 139651399532616) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 5839167561) (lf 140754468946156)) (node (lf 945853788618670227) (lf 531458844581576742) (lf 53332690051105) (lf 3309885)) (node (lf 14966579355) (lf 140200551833775) (lf 15638257893) (lf 11543969816)) (node (lf 8412526037914533249156) (lf 1695949) (lf 1153052362330144944) (lf 100067638165556))) (node (node (node (lf 6198790635083801870468) (lf 15301640276) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416572945) (lf 6376104027) (lf 9445881521099197104318)) (node (lf 118207768879251) (lf 101717107974313) (lf 7181475939) (lf 3277151)) (node (lf 123705863954585) (lf 1153027620231119008) (lf 15906726059) (lf 11275567144)) (node (lf 127005875298467) (lf 15906513101) (lf 2023603) (lf 109963377180726))) (node (node (node (lf 647215) (lf 138553901154406) (lf 647215) (lf 647215)) (lf 11879653521) (lf 12839366271999406669900) (lf 3195139)) (node (lf 87971199107208) (lf 12013887643) (lf 486444291670442020) (lf 1278087)) (node (lf 11476983971) (lf 55531042086981) (lf 15906676909) (lf 17046929534)) (node (lf 128105521160359) (lf 123709085556937) (lf 7986798679) (lf 117660629778496))))) (node (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 15101206729) (lf 17114783927)) (node (lf 1695889) (lf 3557187603) (lf 123709890863261) (lf 3293443)) (node (lf 10671595675) (lf 137451705548954) (lf 1044961022799544484) (lf 12080701492)) (node (lf 29139809902627) (lf 125907571875973) (lf 130307497500845) (lf 11274838056))) (node (node (node (lf 11074117765) (lf 16913031292) (lf 11074117765) (lf 11074117765)) (lf 130303739125925) (lf 51132995510293) (lf 17114816731)) (node (lf 11879587985) (lf 32988906012692) (lf 123710025195735) (lf 3277089)) (node (lf 2214846487) (lf 17114341567) (lf 1908841) (lf 15033171975)) (node (lf 95119098552453) (lf 110514274869385) (lf 131407411994799) (lf 1597612))) (node (node (node (lf 40134926082057) (lf 15033172047) (lf 40134926082057) (lf 40134926082057)) (lf 12819243183) (lf 712729) (lf 69826438225983)) (node (lf 46732801122309) (lf 105015777091735) (lf 141302345490593) (lf 3162443)) (node (lf 35736342749209) (lf 35738289143856) (lf 128108608430249) (lf 13087473688)) (node (lf 30239724216359) (lf 1925327) (lf 1007735) (lf 12080242740))) (node (node (node (lf 112711552868493) (lf 125358687682646) (lf 112711552868493) (lf 112711552868493)) (lf 106114751783081) (lf 14967070931) (lf 141304359002305)) (node (lf 118209782145171) (lf 106115288703145) (lf 15772459235) (lf 3211631)) (node (lf 106113677893777) (lf 581699) (lf 68726792478821) (lf 1278019)) (node (lf 8486322024707295297670) (lf 14832738445) (lf 1859763) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 129204361732267) (lf 8265082710607389065360) (lf 1144050110474928310)) (node (lf 1695903) (lf 1482931) (lf 1008927827197264028) (lf 3162383)) (node (lf 14698111123) (lf 173731159187508) (lf 4353927054535982596166) (lf 12886007872)) (node (lf 55528894308389) (lf 1026930679425286276) (lf 69826438324327) (lf 13892911144))) (node (node (node (lf 1105927) (lf 13893173320) (lf 1105927) (lf 1105927)) (lf 1062946280693907620) (lf 1108007568553951430) (lf 2072701)) (node (lf 1204243) (lf 12349513906) (lf 123710025162911) (lf 3178801)) (node (lf 6375596055) (lf 140200686117039) (lf 7047274569) (lf 15436144742)) (node (lf 125905424130181) (lf 1044949476249747592) (lf 16040960209) (lf 1409108))) (node (node (node (lf 92919001325701) (lf 15436734566) (lf 92919001325701) (lf 92919001325701)) (lf 16040452267) (lf 696393) (lf 572024230268092478)) (node (lf 30238650343447) (lf 7010591510958326464662) (lf 1013431976714698912) (lf 3342667)) (node (lf 53330676293649) (lf 106115691389105) (lf 15638012073) (lf 10201235480)) (node (lf 96218610196643) (lf 1053962173398220994) (lf 1007667) (lf 123157382692916))) (node (node (node (lf 918820095555379332) (lf 125359358771296) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390276241) (lf 9224371956933029675162) (lf 17249050849)) (node (lf 1253401) (lf 864792845495992488) (lf 15772442787) (lf 3309935)) (node (lf 123705863905425) (lf 1630403) (lf 16980484331) (lf 1695900)) (node (lf 468396903785332744) (lf 778319) (lf 1040503) (lf 139650191573046)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 11745452195) (lf 14698602707) (lf 8389615707)) (node (lf 2214731785) (lf 12282388643) (lf 1826911) (lf 3293455)) (node (lf 121506572230797) (lf 69823350956087) (lf 4353927053985891008550) (lf 13422878792)) (node (lf 10773348921001831055364) (lf 98530627489893313900199942) (lf 13503584176538449985582) (lf 125355600674856))) (node (node (node (lf 581639) (lf 125357748158536) (lf 581639) (lf 581639)) (lf 1062946280693858444) (lf 1108007568553853078) (lf 68727664771132)) (node (lf 10403111059) (lf 1499191) (lf 9371954918371161129118) (lf 3195197)) (node (lf 14966595743) (lf 17114325175) (lf 7047258153) (lf 17046757502)) (node (lf 125906229436549) (lf 876623) (lf 15906709713) (lf 15436447846))) (node (node (node (lf 110511187435657) (lf 17047347326) (lf 110511187435657) (lf 110511187435657)) (lf 8781505959783715651750) (lf 794649) (lf 9445881521099734106334)) (node (lf 84023517438318590189256710) (lf 9076653869361651826838) (lf 1153045214430625952) (lf 3162463)) (node (lf 106113677910173) (lf 141300197695665) (lf 7315742819) (lf 126454038577176)) (node (lf 127005338443943) (lf 7315628109) (lf 2056439) (lf 139650057355316))) (node (node (node (lf 647185) (lf 126459138850916) (lf 647185) (lf 647185)) (lf 11879686289) (lf 68725987057749) (lf 1157564759124213952)) (node (lf 101715631349911) (lf 864792845361676440) (lf 486445941139456068) (lf 10200743943)) (node (lf 11208532131) (lf 55530505183301) (lf 139104127639725) (lf 15302099044)) (node (lf 128104447402149) (lf 1827023) (lf 8523800679) (lf 12885549120)))) (node (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 97318390292645) (lf 5704933397) (lf 16980599019)) (node (lf 10805715085) (lf 1482805) (lf 69825364451415) (lf 3277079)) (node (lf 120957017759898) (lf 69823216672799) (lf 8781695141208057757862) (lf 688135)) (node (lf 99517413499043) (lf 8486466157489704943750) (lf 17114718439) (lf 12081004596))) (node (node (node (lf 1630343) (lf 688207) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 712789) (lf 140754468946140)) (node (lf 29138736029715) (lf 531458844581576726) (lf 436900847076114464) (lf 3350935)) (node (lf 12819095703) (lf 140200551833759) (lf 128108608659657) (lf 98966247473176)) (node (lf 8412526040113556504708) (lf 1679555) (lf 1071986469257216176) (lf 105565196386356))) (node (node (node (lf 7379454313395251101828) (lf 15435874388) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1369121227842846736) (lf 14967087323) (lf 9445881518900173848766)) (node (lf 100615985504407) (lf 101717107974297) (lf 6778806307) (lf 3318163)) (node (lf 123708011454623) (lf 1153027620231053472) (lf 16040943843) (lf 1409180)) (node (lf 127005875364007) (lf 14832738501) (lf 2056419) (lf 12214460470))) (node (node (node (lf 9961593105864873607174) (lf 139653412798566) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953460881) (lf 139103322218715) (lf 3227907)) (node (lf 101165808427158) (lf 16845725851) (lf 486445941139210276) (lf 11275395112)) (node (lf 12013854883) (lf 55531042021381) (lf 16980484301) (lf 11544100904)) (node (lf 97318121808009) (lf 14027432137) (lf 7986798647) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220e42c844110b5 0x221643284451069 0x221422084551065 0x120c24583ce910b) (w 0x14442e982bc910f 0xf2c00a48898392 0x15140ec82088797 0x22360b5835e9117)) (q (w 0x223e0b481590125 0x22463128627079d 0x1aba449c2f90465 0x1fc12f868f0de6) (w 0x24a44bc09d112b 0xbb41b148998676 0x434586889137 0x103413e85c28d13))) (q (q (w 0x227e12c8346913b 0x1b2a450c3cd0925 0x41dd867f0de2 0xa9a452c37d1147) (w 0x1a0433f48a78506 0x1bd4348467f8002 0x1a06000807f0cfa 0x8da454c41b0bd5)) (q (w 0x5341a448ab80c6 0x22be0c782a4915b 0x22c613e80550411 0x1412444c5ff1111) (w 0xa92459c57d0366 0x72415e48b5830a 0x57c0b98092916f 0x22ee13a835e9173)))) (q (q (q (w 0x2b245ec17d03cd 0x1a2c34c48bf80c6 0xbe408d468b80fe 0x14442e982c08d33) (w 0x111c41948c18bfe 0x5bc04948c38e92 0x231e0d682b0918b 0xf3a464c28f0559)) (q (w 0x233624388cb8902 0x9dc11b80a10b89 0x42418440a18afa 0x23460e48510919f) (w 0x17aa469c4970c91 0xa4c15748d58c46 0x236618b834691af 0x1b2246dc61d0c79))) (q (q (w 0x1fc1dd86910dea 0xbac0d6820691bb 0xbac3c248df8a9a 0x210404948e185d2) (w 0x101c1d748e38e42 0x204e409801491cb 0x81417582710f3d 0x153410248e7840e)) (q (w 0x9ec3d148e98352 0x181421948eb84e2 0x101c33a85c491db 0x23c62be827511df) (w 0x18f2479c17101f9 0xa4415648f58b02 0x23e6193830491ef 0x6fa47dc19b0559))))) (q (q (q (q (w 0x6fe105820902ee 0xeba47ec2670125 0xb3a47fc3f307ea 0x4d404949018652) (w 0xb5a482c2471207 0x240419482d78bba 0x24a483c1d51203 0xa0c1544909864a)) (q (w 0xdb41b783ac9217 0x181c32c490d802a 0x14a427d490f865a 0x73c102491189b6) (w 0x24562eb83049227 0x182421a491785a6 0x167c32c49198732 0x247630e863a9237))) (q (q (w 0x18ea48fc1d9040d 0x82a490c3e107be 0x1412491c1a504e2 0x67c15949258b0a) (w 0x24a62728502924f 0x24a495c19d040d 0xa6c00a492d849a 0xc44182492f853a)) (q (w 0x9c40d4820a9263 0x24d618687b89267 0x24a49bc30d0eb1 0xc84169493983aa) (w 0xcbc19880929277 0x24fe20384d6927b 0xf3a4a0c48902ca 0x251630f89438c42)))) (q (q (q (w 0x251e0ea8333059d 0x24a4a4c33705a5 0x4d4496494b84c2 0x1932496c3050612) (w 0xc8c484494d8936 0x41c19a89169213 0x18a44404917852a 0x59407e494f8c46)) (q (w 0x254e108830892a3 0x196a4aac1070125 0x133a4abc4ad0c0a 0xce444c4959880e) (w 0x256e11481209133 0xeea4aec3330605 0x13a4282495f8d92 0x258e0d282b292c3))) (q (q (w 0x259631f84890e71 0x142a333c66711b5 0x259e0d488db8afa 0x25524b4c67506c1) (w 0x8344ae4955841a 0x41c19a830492bb 0x25b64ae809312d7 0x23d24b7c5cf0c6d)) (q (w 0x5943ff49718cde 0x9a42e1497382c6 0x19bc42d49758b46 0x172c2e7864c92ef) (w 0x19442e3864e92f3 0x4f423484b68c9f 0x15542ac84f68ca3 0x26404b834a8ab3)))))) (q (q (q (q (q (w 0x24642f2852092f7 0x15fc4a1497d8732 0x190c31f89438ade 0x2606309863492ff) (w 0x260e1cf85470735 0x10d24c2c4db09f1 0xeea4c3c0e30732 0x24a33dc67b0d8e)) (q (w 0x24a124c0a70492 0x246a4c4c27f04d6 0x139c281491b8c3a 0x9a4049498b8ada) (w 0x263606f809284d3 0x129c4c7c417085d 0x1664275851a9323 0x26562b785ba9327))) (q (q (w 0x18ea4cbc3270cb1 0x12c432f463b8af2 0x180c2e189890662 0x38421949998b3e) (w 0x6d40d080149337 0x19e4379869a933b 0x24a064c0010192 0x6bc103469b814e)) (q (w 0x6ec00381c0933f 0xa5419083048377 0x18f41ef89448383 0x14cc0f7494592fe) (w 0x7240f6497f8392 0xd416049a18a5a 0x17fc45b49a38066 0xe6429f8520916f)))) (q (q (q (w 0xb524d2c4e50c12 0x38c07f49a781c6 0x23160ae88c49353 0x141c1f080250719) (w 0x26ae0d782070a0a 0x21d24d6c2150469 0x1b411b49af8cde 0xeec34286cc9363)) (q (w 0xb42366c6d50d0b 0x3d410046d583a2 0x20ac42b89429367 0x1df444386430c3a) (w 0x187441588570c3e 0x250e06282a8910f 0x14124dac06d0249 0xb9416949b78a82))) (q (q (w 0x153428249b981c6 0x21fa4dec5df1377 0x38c16949bf8be2 0x270e07184349383) (w 0x13da4e2c5e10bae 0x1b2c1dd49c789b6 0x27262fa87ee8d97 0x14124e5c0e705a9)) (q (w 0x6cc15949cd8a7a 0xe0c2a48502939f 0x274e0ec82d093a3 0x8d24eac5891361) (w 0x1a4403f49d780da 0x9cc13180928d23 0x276e1ca851293b3 0x27760688601057d))))) (q (q (q (q (w 0x242a4e3c379138d 0x33434049df831e 0x13ac1e749e1819e 0x278e1cc89910a36) (w 0x7024f2c05b0759 0x94448149e78c56 0xb02481c2d505a6 0x159431c49e98506)) (q (w 0x27b614782b293d7 0x201a367c6cf0775 0x105c25b49ef861a 0x241a4f8c435086e) (w 0xf9c246490785c2 0x27ce08f811b08c2 0x27d6301859f0a35 0x822346c6f10d19))) (q (q (w 0xc4415e46f180b6 0x1bcc33c800093ef 0x18c0b081248cf3 0x27ee309864c93f3) (w 0x47a4fec96f054d 0x8440c149ff8212 0x664108822c9403 0x28162b0821c9407)) (q (w 0x27d2503c4970865 0x167c32b4a0989ca 0x283630986369417 0x267a507c5cb054d) (w 0xf04248499f80a6 0x9e41b14491892a 0xefc1e4848c892b 0x284e193835e9423)))) (q (q (q (w 0x28561fc83f30b85 0x285e2b684e70a09 0x1972450c3c31141 0x2b232ec65f0bae) (w 0x1c94049465f80aa 0x13541fb84ad0962 0x24f432d4a19887e 0x287607080929437)) (q (w 0xcfe19e833f0125 0xa9247ec27911f9 0x12c432e4a1f8506 0x1972510c989127a) (w 0xdbc1d44a23927a 0x23343ae4a2586da 0x17d43f54a278f12 0x28ae2f086569453))) (q (q (w 0x288e20684c11445 0x2662516c3270cb9 0x26662cf866d1446 0x288e01e803f0a45) (w 0xfcc1e3858b0b75 0x19b45118999077a 0x27d2517c59f0c06 0x28bc4cc84e507ea)) (q (w 0x180c2cf85431446 0x288e18888b69333 0x1f843c7884f0cba 0x286a517c3f907ee) (w 0x13541ed84091122 0x22463368605095a 0x286e19583290125 0x146c21b858d11a5))))))) (q (q (q (q (q (q (w 0x28c6304839909ca 0x28ce1ef83db0751 0x10242d38a1d086d 0xebc4f183cf0982) (w 0x18241cc89911466 0x169e2f789be8983 0x26fe230845f085d 0x278e0b181710921)) (q (w 0x17141f2855b079d 0xb8c4d44a1d8b86 0x21b43f789e31353 0x17bc2f985f50eb6) (w 0xb8c190835c9467 0xb4406f8938946b 0x16342e1493985a6 0x16ac2af89ba946f))) (q (q (w 0x17142df866904a6 0x101c0d4857d11d2 0x200c29488eb1002 0x1ff43a1805b0982) (w 0x112c21f84530ffe 0x1e8c38787f90fe6 0x132432b44c18a4e 0x16c1e783b10ab6)) (q (w 0x1d0c2408605095a 0x10fc22987ff0ffa 0x13dc40383750896 0x18442e686130eca) (w 0x1fe43f984710c66 0x13262a783e50aca 0x1e8c264857d1001 0x156e06e84328993)))) (q (q (q (w 0x10862e8842109f5 0xc0a2afc44b0ffd 0x32c10a82bf0622 0x1d942408951079e) (w 0x174614187f90fe6 0x1a408b892f0611 0xf3c10a82351377 0x6143b284870902)) (q (w 0x1c3c3fc87f31216 0x1a40d382349473 0x85431585d1125e 0x1fcc2438481079e) (w 0x1d0c02d870f0ff2 0x13243d1855f018a 0x1f642fa84c10eca 0x28ee31583ce8ba3))) (q (q (w 0x1ffc51c84870902 0x1fcc3b285d10896 0x130426487a30ff2 0xf7c51d44c18fb2) (w 0x177c23188010a12 0x242c51c8185031e 0xaa2264c7f90fe6 0x13243d145d1831e)) (q (w 0x1d942b888ca8993 0x1fe43f984c907ca 0xc0a264c55f0f46 0xc4410a862b125e) (w 0x17d438787f3057e 0x3fc02880cb0506 0x12040b283cf020a 0x1fe43f9855f090e))))) (q (q (q (q (w 0x3143a187650f46 0x1f6414f82ef0992 0x22ba260c4c10f0a 0x168c32e44c98506) (w 0x13140b988b9127a 0x166c2b885c09197 0x1dbc0b584d49473 0x1dca51ec40707ee)) (q (w 0x28e446688cb1122 0x2862448c275080e 0x20404586f913c6 0x12b440b4a1988a6) (w 0x101c465889109aa 0x2612448c43f1432 0x15943bf87b5031e 0x1704293854f0a92))) (q (q (w 0x232e3d687a7143a 0x166c465827f1441 0x1c0c3d38481119a 0x1edc3af84070f5a) (w 0x167c2e148cb9332 0x254437c49998a86 0x286601d80390dfa 0x19d43178a3d1121)) (q (w 0x19d431788cb080e 0x242c20f85d49123 0x1edc3da818f09b6 0x153c2a185490efe) (w 0x117c2578989143a 0x1ec439e89e309aa 0x17bc141843f08a6 0x1c0c3d687a10c26)))) (q (q (q (w 0x19d431787bb0f4e 0xec220fc891080e 0xe42465ca250722 0xf94465439186da) (w 0x232e203854f0b8a 0x117c12988b909a9 0x240d38a1d040a 0x170c47888cb0006)) (q (w 0x101c13a8a3d0a9e 0x93c18348cb8cea 0x117c26a88b904aa 0x289450e846308ca) (w 0xe420386750b86 0x28f413a854f1196 0x18c24948cb8cea 0x2872478c0ad07ce))) (q (q (w 0x1cdc4844a1d944a 0x28861af831113f6 0x135424b845f11e2 0x18bc07789e31466) (w 0x289613a84070cea 0x170251cc17306c5 0x19d41b14a3f8b06 0x1bf44844a4184ea)) (q (w 0x28e4520816b06b6 0x9d433a829f05e6 0x15c24b8a209473 0x278c5128a3309aa) (w 0x28f44658a3901de 0x101c448841f04ea 0x46a20fc62f0cea 0xa0c15e489180c6)))))) (q (q (q (q (q (w 0x22fe20588be9197 0x28862f985f50fc9 0x28961de83c50919 0x118e23184650609) (w 0x118c08d8069125d 0x25541194a3388ca 0x12341f3811b12ab 0x289450884911466)) (q (w 0x28f621f88649473 0xa0c45b4a418896 0x18bc51289089487 0x28e41f2848c948b) (w 0x28e650884911466 0x9d424888bf148a 0x3f2523c62f13c6 0x18bc4f18a470076))) (q (q (w 0x126c4fd4a47883e 0x292e22587b29493 0x28e2523c41f148e 0x291431789e304ea) (w 0x107c523803900ae 0x291e0c787b4948b 0x292a526c1070235 0x1d4a522c41f148a)) (q (w 0x2722525c44b08a6 0x159431949c98bde 0xc1c2f18300949f 0x55c049820d0603) (w 0x12445128a39022a 0x107c5228a4a860f 0x28e62158512883f 0x46a34ac6ed0d29)))) (q (q (q (w 0x291608383010442 0x70c0e489a50f6d 0x294e06580fe94a3 0x29561de83c50925) (w 0x295e3048399086d 0x29563178a551211 0x10da52cc1c9109d 0x1352218c4310bb6)) (q (w 0x196221bc3f707e6 0x293c1194a5b8b4a 0x24c4848a4494bb 0x2986229873894bf) (w 0x46a20fc41f0981 0x4244ce44c19126 0x1a8a4cec11b046e 0x544347c68f0de6))) (q (q (w 0x113c3fa415180fe 0x20d2532c41f14c7 0x107c533c44f0896 0x1a3e347807e94d3) (w 0x29ae335859f0b79 0x140a536c167060d 0x1962537c4e50a7a 0xc142ee829b140a)) (q (w 0x19ac4c481070602 0x29c6314832704d6 0x2332539c5710469 0x8b42b881bd0026) (w 0x46c02582f91126 0x24242068063015a 0x19d41b182ed06be 0xfcc2e04a7584ea))))) (q (q (q (q (w 0x1304031890907f2 0x215a260c27506be 0x15f43198a750c26 0x11c414f84c10aca) (w 0x9d433a835f064e 0x1702260c62f13c6 0x192c319858d0aca 0x29543be840d0c26)) (q (w 0xc442fa84710982 0x9d433a835f064e 0x3f2260c62f13c6 0xafc06584c10072) (w 0x9d433a835f0622 0x17d4141862f13c6 0x18ac4dd82328983 0x23724ddc8cd042a))) (q (q (w 0x29a252ac4a3093e 0x26ea260ca650982 0x9cc52f4a758ae2 0x1c2c53a4a5f84c6) (w 0x297c3f087db119a 0x278c3b187e10e16 0x29a453284c10c5e 0x297e2a5878e8983)) (q (w 0x299622784530e91 0x2992534c2f306c5 0x284a260c4c1083e 0x113c3d44a7194e2) (w 0x107e260841f14eb 0x130613f840d0b81 0x6f411b802311e1 0xf6c5088307133a)))) (q (q (q (w 0xf9411989b102f2 0xb84536848d07ce 0x118c14f8a6d06b2 0x9d43178321052a) (w 0xc1c2258728860f 0x23c606289fc860f 0x26761ed83e50b81 0x28464f182e306b1)) (q (w 0xc1e2af8307083d 0x29b639d818f0ea9 0x1c3c3fc87f31375 0x1fe43f988cd0ae2) (w 0x85418149bb860e 0x29e614a8a778c56 0x24a53dc05b0209 0x1c3c3fc841f066a))) (q (q (w 0x29e44dd824704ee 0xc1c3fc87f3119a 0x19d44464247883e 0xf416748cd8642) (w 0x10c24ddc2950076 0x9d44664a7d81c6 0x91e20f8307048e 0xc844b443078eca)) (q (w 0x18bc24889e305c6 0x25a62f182d0919b 0xf439b860705b1 0x23345304a7f8076) (w 0xf941f38232919b 0x183407482d29503 0x10fc229875081d3 0xc1c13a88cc9507)))))))) (q (q (q (q (q (q (q (w 0xd72123c41f048e 0xc8431789e305c6 0x2336229873c860f 0x18bc5084307860e) (w 0x245a4f1c8cd0642 0xd5c4c4891781be 0x278c18387030f5a 0x91c3d1875f119a)) (q (w 0x27e40494247883e 0x135c20387f4860f 0x1bb43534357889e 0xd5c2af441f8d62) (w 0x5942af4357848e 0x1bd4373435786ae 0x157e1dd85950d92 0x18bc33b89f91131))) (q (q (w 0x1ac638787f9048e 0x1fd44ac84970c99 0x91c4038613089e 0x19a418887d90bea) (w 0x19da358c3570d62 0x1ac40b281611132 0xd5c38787f90c5e 0x1ac602b88be86af)) (q (w 0x41c06c841b0179 0x24bc0498015079e 0x1a41068211042a 0x36611b822f1362) (w 0x362364c62b0605 0xc0206cc23700c6 0x15c41e7810b12b6 0x42c51d48bf8b06)))) (q (q (q (w 0x24be49783010606 0x24ba4aac9550241 0x25540368069044a 0xc0a06cc0d913f2) (w 0x22fc06c49558422 0x1fe43f9824701b3 0x112c4b948bf8e1e 0x99404948bf917e)) (q (w 0x22fc522895b84ee 0x24ba4f1c7f90e1e 0x24be036822100d2 0x22fc4f1815512b5) (w 0xd5e1ab87f90e1e 0x256a45fc4530e85 0x284609089e3820e 0xd5e3b28357117d))) (q (q (w 0x3641998335060d 0x1fe43f982470eca 0xaa2183c3570e1e 0x297251dc4f90ba6) (w 0x18ac10683cf00da 0x25b404986110c5a 0x25cc0b0815508ee 0xa5438787f90fe6)) (q (w 0xc1e18383570eca 0x1b1c37986e30ad5 0x18c09243bb8776 0xc1e18388be8d8f) (w 0x13e2371c6130c65 0x160c11949738ba6 0x29762ef851c948b 0x1c3c3fc833512b5))))) (q (q (q (q (w 0xb42542c30706ae 0x98412285d705ee 0x2a1e14a809312da 0x1c3c183892f1421) (w 0x1fcc54287f9048e 0x2846334893e925f 0x1d92542c0c5054d 0x3dc16c492f925e)) (q (w 0x9142eb8a8985a2 0x24c14a896d0666 0xd5c38787f902aa 0x2a2e183892f014e) (w 0xbda482c0a71209 0x4cc48182d903f2 0xa544b68a870bae 0xa7c5458905014e))) (q (q (w 0xc1c1ab870f0ff2 0x2422053c765125e 0xde427f430793f2 0x29c123830686af) (w 0x364225881a860f 0x18ca06cc307048e 0x84c117492f88ee 0xd7c33a80d88427)) (q (w 0x212206cc0a7060e 0x19d426943078896 0x3641f983f7060e 0x242206cc0a7048e) (w 0x13410043078d8e 0x2a1e06c8a4a8d8f 0x91c183867506bd 0x2183ca87014e)))) (q (q (q (w 0x75c12b467d8cfa 0xc1c229874c84af 0x63433f40d981b2 0x1982183c287050a) (w 0x284a543c6070c52 0x19d449f4a8b8cd6 0x1a5634a807e951b 0x113c3b58a8d0ee9)) (q (w 0xe644f24a8d8896 0x29c1238a8c93cb 0xe6428d40a781b2 0x136c28840d98c12) (w 0xcb43358360951b 0x19461fb8650951f 0xe72502c24f1409 0xfe42d5439d86de))) (q (q (w 0xe6e1b7839a8b57 0x12d21cfc36f073d 0xfdc25c44b587ee 0xe3e1b6838e8973) (w 0x10721c5c36d0715 0xfdc25b441d86e2 0x220e5208882896f 0x7820f3c03d03cd)) (q (w 0xf40f141e1807a 0x79601e81e483c7 0x3aa45ec24b1179 0xec07640eb8076) (w 0x103e1f9840e81db 0x17a02ec03900b9 0xdb41c6405f8072 0x9261fc8248871b)))))) (q (q (q (q (q (w 0x35a520c337150d 0xdc1cb40d78066 0x1260188048872f 0x12921c0c3650701) (w 0xfc42ca44a587de 0x165e1f885968b2b 0x73220ac3690829 0x16c46f41cd806a)) (q (w 0x24ce2a5893291bf 0x251a543c291124d 0xa544ae4947852a 0x260e1b7898292bb) (w 0x26b24c2c5291309 0x1e3c51349ad8aee 0x2a4613a8a8a944f 0x25124bec60912f9))) (q (q (w 0xfc42af494586da 0x25b614a896c8abf 0x27824d5c0091355 0x285450e49e18066) (w 0x24e61728938943b 0x28ca538ca9114e1 0x14fc5184a338792 0x1a0e34180009463)) (q (w 0x1fa000c6870001 0x1a5c03f46878d26 0x1a4e368841480ff 0x1b5a20ac6d30829) (w 0x1bd435b46978de6 0x19f637a867c8d6f 0x1baa368c6f512bd 0x1bb434146d38dda)))) (q (q (q (w 0x636f80008d07 0x1a8203fc6df00fd 0x1afc35946a18d7e 0xdce1b980148d67) (w 0x521b6c36d0029 0xdc400a43bf877e 0xdbe1b7801486e3 0x521e4c3c90029)) (q (w 0x203c00a46bf901a 0x1b7e40480148daf 0x52375c7a70029 0x20ac00a46ed8f12) (w 0x1bd640f80148de7 0x523b4c7690029 0x205c00a47899046 0x1f0e3e180148f4f))) (q (q (w 0x523f9c7f30029 0x1d1c00a47db8fb6 0x202641380148e8f 0xf3a00ac81b0029) (w 0x241e740118022 0x4e00983ce8013 0xe5a1e7c715079d 0x1b5a1cbc3ed06ce)) (q (w 0xfd41ce46d78e3a 0xe6e1fa839a873b 0x22f21cfc3f5073d 0xfc1b74715807a) (w 0x1afe38d86be86df 0x260a1e7c71d079d 0x1c5c36f480d87ea 0x1bae38186ea8dbf))))) (q (q (q (q (w 0x1bca376c6ff0dd9 0x1cb437a46f38e6e 0x1bf637e87688deb 0x1e9a381c72f0f11) (w 0x1c8440947178e4a 0x1cb638387c28e43 0x1f6a3b4c70f0fe5 0x1be43a347898e16)) (q (w 0x1e9e39988088e8f 0x29c200ac7290029 0x443b447c38cd6 0x4c00481bc8fb7) (w 0x8cc11685710afa 0x1b2c2b48196837b 0x65e33c867f0d52 0x24a037c02900dd))) (q (q (w 0x1fce10682110dae 0xc441938a4910ad 0x203e00887209013 0x210410882150012) (w 0x205e08783c89027 0x147e28f85d90a45 0xf2440b829d0611 0xa0c15f481b8c5a)) (q (w 0x1d740c78776903f 0x209e14d83089047 0x206e232862d1036 0x242404981070601) (w 0x1a2426f85d49057 0x126c36786850d26 0x177448a449b8932 0x98c139882a8d27)))) (q (q (q (w 0x23e631488f8917b 0xc0a48ac04d0159 0xa5419b895f8c52 0x41c19a83009307) (w 0x18b440b83049493 0x169c0ee86f2902f 0xa1c33f4a718bde 0x18b40e04a91850a)) (q (w 0x102c0564a938216 0xa6c1e44a9580ae 0x11643a84a97853a 0x2112461c8c3088a) (w 0x18b42374a998882 0x2a6e22b887488df 0x2a7641784551091 0x1d3254cca991091))) (q (q (w 0x4254fc84908ae 0x4a550c29d14ee 0x78a551c2110d92 0x175c30583030422) (w 0x2a9614a82cf05a6 0x2a9e13682ed06b1 0x98c4ec80df1549 0xc841718aa706b2)) (q (w 0x1541378200954b 0xb4406f83330126 0x7440c185d905aa 0x2aa614a82110332) (w 0x2aae2d284eb0ac5 0x129404e868b0dc1 0xd1c31b812b08ba 0x1b8630989fb0692))))))) (q (q (q (q (q (q (w 0x32c07e81fb01fd 0x8b2556c1c30582 0x14dc3ca4aaf80c6 0x169428d4ab190de) (w 0xf841c64ab38c06 0x203a55ac5070a0a 0x18842c4880f8026 0x2ade31f86430c3e)) (q (w 0x2ae600980110df9 0x2aee00980110e8d 0x1baa55ec5e5085d 0x2255fc0110026) (w 0x190c30f86210b12 0x4c1b84ac18c7e 0x10cc01f84170832 0x4c3ed4ac38862))) (q (q (w 0x16242bb87f91582 0x1f6e31f86210c86 0x4c00880090ed1 0x44004872c958b) (w 0x4437a4ac78026 0x2afe0048abe9593 0x2ada565c7ad0afe 0x237255bc8411582)) (q (w 0x190a24cc499093a 0x16043214ac18aca 0x14b426d8512959b 0x2532567c5ff0392) (w 0xde427d494d8bf2 0x2b4e14682ac95a3 0x4c00480110f11 0x1f245634ad58fc2)))) (q (q (q (w 0x136c29684f8958f 0xc6418d868695af 0x2ae60048ab895b3 0x203a562c7f91589) (w 0x15cc320480f8012 0x14fc2814adb8c3e 0xcac4c44add8706 0x4c00886ec95bf)) (q (w 0x6c415a4ae18012 0x2b863c78ae095c7 0xda61b4836b0ba9 0x2b961f883ef0c91) (w 0x2b9e094812b0c99 0x2ba612e814b0695 0x190236cc6d90949 0x198c4034aeb8b0a))) (q (q (w 0x19bc4234aed8ce2 0x1af600086bc95df 0x2bc61b883730bd5 0xbd24d7c663135d) (w 0x2bce15982b5051a 0x2bd614682db055d 0x6e0f6801b03e1 0x2aea57bc18503d9)) (q (w 0x2aee3a6861f0c42 0x2be614682db0559 0x1a4257dc18909f1 0x1e8a18fc31f063a) (w 0x188c31f47db8fb6 0x2bfe2bc87b495fb 0x15fc00980091591 0x15fc5624ac9909a))))) (q (q (q (q (w 0x2b262bc8ac89603 0x2c0e30f86211589 0x2aea582c57f0c85 0x188430f874d0012) (w 0x190c31f857f1577 0x203e420880e960f 0x188431f4b098c42 0x2400887a69617)) (q (w 0x1e9a586c8530026 0x1b41f44b0f80d2 0x2c4e034802c9623 0xd7258ac14b0d0d) (w 0x2b7e16d836315be 0x237258bc4170bd5 0x2c66425881d0e56 0x1eac38087a511b9))) (q (q (w 0x139429f85049637 0x137e26f8afa963b 0x11f257dc9a30e11 0x1164418447d8d9a) (w 0x9740a5834c8d9b 0x2c860d982ac963f 0x182c27681dd0a39 0x492592c5431647)) (q (w 0xc641a34b2780d2 0x11dc5064b2984b6 0x2cb613a80a69657 0x195a505c4ad1415) (w 0x157a597c59b0c4a 0x8f40f64b31847a 0x104c2ea4b33847e 0x2cd613988aa8827)))) (q (q (q (w 0x18da459c4e51165 0xe644324b3788ee 0x24fc41e4b39906a 0x49249fc5ef10ea) (w 0x106448c4b3b87c6 0x6dc3754b3d81ce 0x2d0623a8636967f 0xd8a5a1c25303c1)) (q (w 0x17ec3264b4584ea 0x7240f84b47862e 0x9dc2028a3e9693 0x2d2e06882c2947f) (w 0x2d36144828b0cf9 0x2d3e14b829906d9 0xb525a8c21b0305 0x26325a9c28d05be))) (q (q (w 0x286c16882d303be 0x101c1d8498d85c6 0x2d5e0c784fa96ab 0x232249dc2951275) (w 0xc5c15f48c9834a 0x9f41344b598506 0x2d6e0be821c84d3 0x2d7614e81090609)) (q (w 0x1e9c4aac29b12a9 0x64c1544b5f96ba 0x2d6e1258b5a96c3 0x2d8e33e86c3072d) (w 0x1a0c096869f01ad 0xd22341c2c1057a 0x14825b2c3150292 0x6d41e54b6789ca)))))) (q (q (q (q (q (w 0x177c2814b698342 0x2dae2bc863d128a 0x12525b6c61f0c79 0xe54287449582ce) (w 0x2dc6015838c96df 0x17aa56bc18f15ad 0x32c2184b7389d6 0x2dc65b8850296eb)) (q (w 0x27c42f4814301d1 0xaca5bbc431086a 0x77416c4b79830a 0x13da5bdc2970c16) (w 0x17644e14b7d86ea 0x7c0644b7f8bca 0x2e0e2e686329703 0xa9a5c2c4710c6d))) (q (q (w 0x2372183c2ab060e 0x13da5c3c3190636 0x25cc1524b839706 0x2e260618a9092e7) (w 0xd325c5c2ab054a 0xa925c6c25d029e 0x1b2a0f5c2bd03d6 0x18dc31a83d708e6)) (q (w 0xa0c0f58346971f 0xc5c2fd88ca83d7 0x2e4e5a686909723 0x2e560e381c50d01) (w 0x16f2357c6af04bd 0x72428a4b9784e2 0x195c0a186589733 0x195a5cdc59f0c06)))) (q (q (q (w 0x28225cec4ad0cd2 0x58c44d4a098a7a 0x15f40d48504973f 0x2d0c06c4ba189ca) (w 0x1c25d1c4e5134a 0x2e9608f811b07ce 0x19ac314893d0cb1 0x55c0494ba78c06)) (q (w 0x2eae13889b09753 0x2eb62cc84eb01b1 0x19025d4c1671751 0x22ca5d7c48b0afe) (w 0x62c33f48b38a7a 0xa942e984fa9763 0x2ed62e988ae9767 0x246e33186031235))) (q (q (w 0x76430582e505a1 0x4140998100976f 0xb9406f81029773 0x247e172891e9777) (w 0xe0633c86c10701 0x2e9a33cc60b1319 0x19ac4cc859f0816 0x18542b386348d83)) (q (w 0xa4c17482ae931b 0x23de0d188f6974f 0xfe43028a2b0871 0x2c5a515c3f507ee) (w 0x199a58bc6270c0a 0x9440c146678b0a 0x18b45864bbd849a 0xe642914bbf8c46))))) (q (q (q (q (w 0x1a6a291c6090a8e 0xb5c167469b8262 0xb5e3b78ab8859f 0x14823b7c28f0609) (w 0x13940d7819d06de 0x272e14c89ca9573 0x81e10180a5040d 0xe425e0c29706dd)) (q (w 0x1c0f14025804a 0x2f1609c80ec9787 0x251431e85df0a11 0x16410549458af2) (w 0x2f1e02d820a80b3 0xfcc1fa80250751 0xfdc32b4bc9877a 0x12743264bcb87f2))) (q (q (w 0xc7e2fd831f0d22 0xcbc5e6c5a30cb1 0x2f46190835a979f 0x1da2126c24d0439) (w 0xd625e9c2970532 0x188c3b74bd59752 0x23ee14888fa97af 0x192a5ecc1af0415)) (q (w 0x17de2fb83190b26 0x20ac09c89e70439 0x2f5413682790126 0xb4c16881d503a2) (w 0x2f1209cc2950642 0xa5c36a40b7816e 0x20ae0d3820a8dab 0x8224f3c26f009a)))) (q (q (q (w 0xb425e2c2030046 0xb5219ec1d5067a 0xdc25eac03b007a 0x3b25edc19b0356) (w 0xcdc32c40ed8532 0xc343a14bdd8c52 0xb425efc7590e7e 0x2e3a09fc2d5027e)) (q (w 0x136c4ed4b8f931a 0x42409149db8a56 0x1064073843897c3 0xd741338ba897c7) (w 0x17a42174be586b6 0x2fa6245864297cf 0xa540ea833305a1 0x286c074809297d7))) (q (q (w 0xe6e01f839a81d3 0x2fb630f85730c79 0x286a5b3c54116cd 0x267a24acbe5092a) (w 0x15945be499f8a9a 0x1b1e0d386c696fb 0x2f96190829505a1 0x2d9a5f7c27900b1)) (q (w 0x14125f8c1d90c16 0x9341844bf38bb2 0x3c00283cd102e 0x12da126c10f053a) (w 0x442233c14308ce 0xc1405683e9022a 0xac011821f044e 0x23c240bc061000a))))))))) (q (q (q (q (q (q (q (q (w 0x1bca478c477061a 0x2fd642b80130022 0xdee1bd819309f5 0xc225fbc5770c79) (w 0x14ac5684bf9842a 0x5943be4ad189b6 0x1140218b9297f7 0x1160be81e28087)) (q (w 0x2e4e42b800917e9 0x47c03481090de5 0x6841094bf5824a 0xe7601f839c8427) (w 0x20321cfc03f073d 0xf8c037480d807e 0x2efe3158bbe80df 0x2aca55fc7ad157d))) (q (q (w 0x19c45664ab389d6 0x2aae3128aaa97fb 0x29ba57fc58115fd 0x150c5d64a6f8af2) (w 0x2f8e3068be2975b 0x27224e5c60d1395 0x16045654a7194e2 0x27462bd89d09597)) (q (w 0xaca56ec4e515b9 0xa6c5a84bff8526 0x273627289cc96a3 0x2e724e1c60d1385) (w 0x181c19e4b9d8c0a 0x2f3e3358bce867b 0x271a47fcbc911fd 0x9bc363452b8a56)))) (q (q (q (w 0x936316824c8d8f 0x2d02109c5750425 0x14fc5d149c78c2e 0x2e8e2c18baa9683) (w 0x26aa55cc5411571 0x2f54481499f933e 0x26ae14d8aa29207 0xe02551c2e51551)) (q (w 0x14f45d0438186ca 0x125617084949553 0x126209cc2e10271 0xfbc52a449987de) (w 0x18063008b4a94ab 0x10a5a5c0351729 0xfbc24d40438062 0xfd41fc851e8937))) (q (q (w 0x2d462778b50972b 0x261a126c00b0499 0x3455149878c1a 0xda61b4849a9547) (w 0x11ba24dc5e50a05 0x16642b1446f8216 0x2c325d0c2150ae2 0x16f25d5c5830ae2)) (q (w 0x17ec5ac4bc98b46 0x17fc0e482c096b3 0x6645004c018506 0x22da601c29b09da) (w 0x6c43d34c0592f2 0x1a3c0a94c07833e 0x302625684d08d1f 0x19fa605c2e305a5))))) (q (q (q (q (w 0x2e3a606c18d030e 0xc3415582a51712 0x15a423c86389713 0x2e2e1868b8a981f) (w 0x304643d83170fd1 0x156a4ffc16513fd 0x15bc31e455b8832 0x30562b78ad49827)) (q (w 0xe2c0164c178906 0x15762ae86c89833 0x18b4364c10b0609 0x3076106822c9837) (w 0x2b5260bc3e5182d 0x120c2458c1716da 0x18ac4134c178ce2 0xc0c10d8788904f))) (q (q (w 0x305c3f64c1f96ba 0xd0c12387e2982f 0x9fc49e4c21982e 0x1e82611c36306ba) (w 0x30843de89ed0362 0x193412086489843 0x309e22587e2984b 0x1a411b4c298fce)) (q (w 0x1c2c3f087c29857 0x2422616cc2902d6 0x1594325858d0982 0x1fbc4e486130dc6) (w 0x1f841af8311185a 0x19d460b84710e16 0x2932260cc2902d6 0x9d413f8c2100e2)))) (q (q (q (w 0x13043f0870b1312 0x1c6614816b090e 0x47a260c56f0c85 0x42c0904a4d820e) (w 0x2b543158c1e982f 0x15c456a4c1f8216 0x224c0858c218b06 0x1f8448480630242)) (q (w 0x1e8413a80710e16 0x1c2c05387e29853 0x1b40348c1e985b 0x1ef4147811f024a) (w 0x2ff43f68c29185a 0x1c41a187a104ea 0x44c610823280e3 0x2ff610683010216))) (q (q (w 0x16f260fc28f055d 0x1e821eec5c307ba 0x55c4c48ba917fa 0x242403887e10e16) (w 0x1c2c3f0807102ce 0x2ff62448afc80e3 0x257a610c3230601 0x2a5c4a9495f864e)) (q (w 0x18d24a9c10b0c5a 0xf9431f4c298b8e 0x161c0094c2d8c7a 0x8cc2c181bc985f) (w 0x16242bb8012837b 0x2ef409d80929863 0x1b400984ef104e 0xa6c0cc8a03155e)))))) (q (q (q (q (q (w 0x844006800712a6 0x95411585629867 0x4ec4b68341177a 0x226427788270c56) (w 0x1b403180131212 0x3400389530536 0xc341a3422b8422 0x2ef63e787ff09df)) (q (w 0x2532617c575185d 0x30cc0de494d8c26 0x34003895312b6 0xc0c184813b0456) (w 0x1f4a619c29b0422 0x1f443de87811342 0x30bc11a4c3589de 0x61427c4c378342))) (q (q (w 0x30e6119822d0aca 0x34501826f1295 0xa6c49381bc9297 0x280e0e98c02924f) (w 0x254c036822b1355 0x1f62115c00d000e 0x278c18049ab861a 0xc04482811a93c7)) (q (w 0x8cc601c95b020e 0x30ee00682110456 0x254c61d8c311755 0xaf2618c00d000e) (w 0x48261dc5d30b92 0x8ac4934c3d87ca 0x254c10888bd1406 0x2172493c00d000e)))) (q (q (q (w 0x6f261fc7910a6e 0x3400389530456 0x7740c1819f1406 0x77614d821109da) (w 0x772620c30d1655 0x341088a4912b6 0x310e12387fa83bb 0x1c4a98c030379)) (q (w 0xa7c1158211001a 0x172c15d4c039406 0x63c3e942bb8586 0x15c400942c390ee) (w 0x3116006800712a6 0x41c622895b0465 0x8441158013104e 0x209e006800712a6))) (q (q (w 0x30d20f2c24503c9 0x26843ec4c3583d2 0x67c61a88011006 0x8441158c37030a) (w 0xc44618800712a6 0x8d261ac00d04b2 0x8ac61a8c458b06 0x291261ac8270422)) (q (w 0x311e41382110456 0x346238c3513c5 0x256c52249e38422 0x8ac1808107186b) (w 0x311e413800d0422 0x1e02624c2111489 0x160c11a819f09de 0x312412c83110f0a))))) (q (q (q (q (w 0x844618882713c6 0x30f2277cc470456 0x6644a58235020e 0x311c624890509de) (w 0x209c00682110456 0x13bc45e8a4489df 0x209c00682110456 0x1a6c1228a8889df)) (q (w 0x13bc5248c348d37 0x34108822b104e 0x252e0cf8c4489df 0x18cc5de85670931) (w 0x2ccc4bd8471090e 0x27ec32581f30242 0x9640c28301120a 0x184c2fd8235020e))) (q (q (w 0x160c61a81bd062e 0x1f443c087bf0fae 0x252c3de87050f82 0x30dc618882707a2) (w 0x1c4a982110456 0x7744938a03001a 0x1e021e8c4ef1806 0xf444a587d10a6e)) (q (w 0x254c108822b186e 0x280c413800d000e 0x30d21e8c4ef1806 0xf4431483030676) (w 0x84411588270536 0x41c5d2422b801a 0x8ac00680070126 0x4fc5f5809287a3)))) (q (q (q (w 0x122c24180128933 0xef40b182d6904f 0xb5a493c3c5078e 0xef41af82f90242) (w 0x252e23883c5078e 0x252c49384590e99 0x278e4f687c892a7 0x254c3fc8a45861a)) (q (w 0x20bc30986350c66 0x29264278b950a86 0x18a4544c6031795 0x16d45248857174b) (w 0x2440f481e1172a 0x84442788530aca 0x162c1148223044e 0x29261e383bd09e2))) (q (q (w 0xc345dec2b30f91 0xaf261ec635186f 0x179c1888c3d0b9e 0x180c4fa86610ff2) (w 0xfdc1fc86290cd6 0x2e540e185f507ea 0x1f2414082b2988b 0x311e2fa88cb057a)) (q (w 0x19d4424892f1081 0x70c62383170ff2 0x311442b8613172a 0x15141fc83f30b86) (w 0x89c1118a490f1e 0xf1c1de84f10b16 0x1f84429884f0aca 0x14f45ad8b949493))))))) (q (q (q (q (q (q (w 0x2ef25adc3c70afa 0x1e3c29b84f9031e 0x2e5428d81d909b2 0xfe4305829507ea) (w 0xa541138c36977b 0x290442b85651302 0x1fe2622c3f907ee 0x20bc3198c4512a6)) (q (w 0x184c5de85430b6a 0xfe45248a4110ae 0x2134429856507ee 0x162c1148223044e) (w 0xf1c1de884f16b6 0x292661b898092a7 0xb843e48ad70f1d 0x29243fc8bd105b6))) (q (q (w 0xfe414a8a4110ae 0xb025adc84d07ee 0xe045dec28b019a 0x252c493874d0846) (w 0x1c64309863307a6 0x28b2211c1c90bfe 0x108a493c3f707f2 0x261427b84df0322)) (q (w 0x136c28685510742 0x249c42b8527109a 0x5ac54e44238f1e 0x153c319894b05ae) (w 0x249c42b86130846 0x8a41e283c7077a 0x15f42da8b5b0fc2 0x8a62b282270446)))) (q (q (q (w 0xd1c11c809d04bd 0x1acc18882bd0692 0x185c42b86cf0cba 0x18d44c0898d0b9e) (w 0x20bc27b8377148a 0xfdc1fc81e90a9e 0x149c26d880b07d6 0x2b5c4f143778bfe)) (q (w 0x8a43fc83770f1e 0x15942da8b5b0fc2 0x2134111822712a6 0x20ba111c8530afa) (w 0x21342b2852b11fe 0x254c111857d1082 0xb5c0b584d28447 0x8a61888346844f))) (q (q (w 0x2e52111c2230f59 0x2b2c11143778a8a 0xaba111c3c5078e 0x181c5e5442385ce) (w 0x23fe14682ae8d67 0x252e30e86631795 0x7e60fe81f91429 0x7f642781d90fc1)) (q (w 0x1f844a9c0b10581 0x62c0c98a410d12 0x11e415282a70d9e 0x18e44c685cf0c2e) (w 0x1fe4424830d0c6a 0xfdc1fc866b0cd2 0x2856405871907d6 0x334516caa70e99))))) (q (q (q (q (w 0x64c11686890226 0x202c38c81850316 0x1b5c00b8368819b 0x157c0588a030c92) (w 0x3344c282a9109e 0x202c38c83eb0d9e 0xc343fc878f04e2 0x18cc23c847708e6)) (q (w 0xc0408482830c26 0x15944c082d70446 0x16045d5857d109a 0xef41e283c70f5a) (w 0xeac02986d68553 0x14d41ba8a03105e 0x261427c84fd109e 0x28b2029c3f507e6))) (q (q (w 0x8b420a811301a2 0x2d40298185019a 0x42415484dd0baa 0xb04188831d0602) (w 0x9c411182831196 0xf1c16b85b50f1e 0x212423b8473077a 0x260418687f90cea)) (q (w 0x285442b86130c66 0x16045d5857d109a 0x14e2b283c50f5a 0x136c29481131871) (w 0xc8442783590602 0x1f8205ac1d905c2 0x1fe416b80b500a6 0x285442b8981061a)))) (q (q (q (w 0x88c2b283c7077a 0x16045d5878f04e2 0x1eb42be884d078a 0xb7446440538386) (w 0x3361478962816b 0x7f62f885f503f9 0x1f22029c78f00a6 0x1e3c3d68053019a)) (q (w 0x2b4c47d81e680a7 0x15140fb81f90122 0x9c41fc83f30b86 0x29241ad87f88553) (w 0x232c188865d10ae 0xfdc3f081e702fe 0x7e40fe81c30122 0xfcc2e1854503ee))) (q (q (w 0x215a0fcc27107f2 0x7f630886130d66 0xaa43e48b5b03f1 0x170c2a281f7109e) (w 0x15941f983f900a6 0x16045d5878f04e2 0x14e3d6857d078a 0xc343fc82e117a1)) (q (w 0x7e405a87c883f3 0x7e613881fd0c6a 0xfe43098a4110ad 0xc343e441fd87ee) (w 0x80c17082dd0ff2 0x7f431a8985030a 0x9c42b281f90b6a 0xddc427857d109a)))))) (q (q (q (q (q (w 0x19d41768a9e83f3 0x16045d5830d0ff2 0x14c2da8203078a 0x1e3c0c287ad04e2) (w 0x2102154c18513c6 0x170c2a7882f0a56 0xfcc1fc89850552 0xddc42782710aca)) (q (w 0x1eb4029857d109a 0x109c42042a98f1e 0x27dc181431d914e 0x1f240ca828f0396) (w 0xf4c33d86a9063a 0x185427b86390042 0x18d42e786110c2e 0x159440583eb130a))) (q (q (w 0x213c29485f109b6 0x1f842be884d06ee 0x14c154878f03f2 0xf142c08bab0446) (w 0xc344c040538f5a 0x72e0c781ee832b 0x1eb20fcca7d1531 0x2de40f642a98afa)) (q (w 0x2cc218ecb950386 0x13e427f84dd07a6 0x1934325845d16f2 0xa3c405831d068a) (w 0x18cc31a830d0f92 0x213429b87f90bde 0x1eb42c08bab0c26 0x15941e280530552)))) (q (q (q (w 0x2de44c2431d909e 0xc343e4828f063a 0x21342b286130c6a 0x1eb42c08bab0ff2) (w 0x278a18ec3c50552 0x26141a2c185031e 0x13b452081e086d3 0xda442789f5172a)) (q (w 0xfdc1fc831d10ae 0x7a42b283f50122 0xc7602982a9109a 0x170c1bbc2750f59) (w 0x13f64c2884c882b 0x10561f983f90829 0xd16426834509f9 0x1f2457c8a8703c1))) (q (q (w 0x7a40488185031e 0xc0c404884489fb 0x5fc28d85d70c12 0x2441fc81e10302) (w 0x2e542f781e907ea 0x146c26c84f882ff 0x2e5427e817f0c16 0x214c2c58345109e)) (q (w 0x19d433888571092 0x14dc18e84150cd6 0xef41fc82a9109a 0x88c2b283f5078e) (w 0x6144f6417f80a6 0x88e1b4884e8303 0xef449782271091 0xf141e383f307ee))))) (q (q (q (q (w 0x184c319884108e2 0x89e0bf85650b6a 0x214c113892710ad 0xf1c565817f0b6a) (w 0x252c42b4227878a 0x210218ec5ed0bde 0x213c2a1882f06ae 0x14921a2c527130a)) (q (w 0x1acc51585df059a 0x213c3f088450cba 0x17c42fa85f310ae 0xfdc1fc85ed0bde) (w 0xa3c61e42cd87ea 0x6145d288570c26 0x63c3e48223068a 0xf142c08bab068a))) (q (q (w 0x21340bf85b50aca 0x1eb402982270ff2 0xfdc0fc40538552 0x188c31e417f87ea) (w 0x88e1bb85c083f3 0x114c42042278cea 0x88e33882228553 0xd5e0cf81b10dad)) (q (w 0x29a1b4c2a90e99 0x21043d682d702c6 0x1c741e283c7077a 0xba460f44158ff2) (w 0xddc20a87c909fb 0xdde25d8a9f0ff2 0xfe41bb822310a5 0x88e3fc805307e6)))) (q (q (q (w 0xfe411182271091 0x88e3fc805307e6 0xaba113c1a71855 0xaea1bbc28f05be) (w 0x1f8418b84158392 0x5fc065884f0f1e 0x2a7c21885430a9e 0xfd41fb8a9d1532)) (q (w 0x2bda2c5c4bb0446 0x213c15985b58392 0x29041478a890fc2 0x1a261fb83f90c52) (w 0x1a243c782710f59 0x1a2629382590b72 0x1fca354c1a51489 0x8dc117806917fe))) (q (q (w 0x1ace38e808f010e 0x4245f082250611 0x1acc0cf81b10dae 0x18a416b8a25051e) (w 0xf141e383bd0f5a 0x15a442646b38c5e 0x96c42788dd1412 0xd241a388b7029e)) (q (w 0x202c38c83f507d6 0x53c34546cf96ca 0x215c34486b2829f 0x162e02984bb0b16) (w 0x170432e82590451 0xfcc1fb83f90cd2 0x514269422980a6 0xfdc12c85b9069a)))))))) (q (q (q (q (q (q (q (w 0x2dbc427468987e6 0x21342a4853d105e 0x149c2ab85550ace 0xb3433488568aaf) (w 0x132c09142cd8bde 0x87c11285c10236 0x132e02983f307f2 0xc042f082c70179)) (q (w 0x1b5c08484cb0612 0xa3415781b1033e 0xb7c16e834315e6 0x1eb416b828d055e) (w 0x88c1e283c7077a 0x237216ec58b1092 0xf5c22e8ae7013a 0x28341a48555047a))) (q (q (w 0x2364326864b1302 0x8a442b8613062e 0x132e405871907d6 0x153c17584291185) (w 0x97436e878f094a 0x155411e88dd0d0a 0x19a442b864d0c96 0xfcc1fc82590b82)) (q (w 0x14c405871907d6 0x1e3a359c849059a 0x52c3a682eb1692 0xfac2af88dd12f6) (w 0x52e1a5880b0e32 0x1d411f860102a5 0x1a8c36e84a50296 0x192c2aa867b0d0a)))) (q (q (q (w 0xd2c40583eb0c9a 0x1e3c2da89ec8297 0x17045448271109e 0x52c42b86690c52) (w 0x14c1f983f90d66 0xa3c15782cd0a4e 0x29643c7414b9092 0x19a431482eb1512)) (q (w 0x51c42b82bb0e9a 0x1aba11fcae7024e 0x2cc415d867b0392 0x1934325812f0aaa) (w 0x9642e0866910ae 0x1e4039823f0696 0xfac1f983f90296 0xabc16680531016))) (q (q (w 0x1932039c849051e 0x170433488570942 0xfe411f834b04b2 0x165203cc05307e6) (w 0x10c437780cb082a 0x1aa43c7825d00fe 0x192c24f823d108a 0x170433488570c9a)) (q (w 0xfcc1fb83f904b2 0x14c38c83f507d6 0xa3c15780790772 0xb3416e87e10996) (w 0x1e6111858b1092 0x182403fcabd0a49 0xaec0e181c9109e 0xfdc1fc84310196))))) (q (q (q (q (w 0x19a421b414b87ea 0x211424f823f90ae 0x1f84354878f0296 0x10dc4fd823e886f) (w 0x132c03c834b028a 0x88c16682dd0fc2 0x27b203cc58b1092 0x15a4039423f8366)) (q (w 0x8fc426863300f2 0x88c2c582dd0fc2 0x18c40c0834480e7 0x1f84265823f109a) (w 0x162c42482cd05ba 0x2a2451740798446 0x184c35488570cd2 0x19720c0c5cf0c22))) (q (q (w 0xc4418b88570cd2 0x1ca1a2c3f707f2 0xd143d680790302 0xb3416e87e10996) (w 0x1ce111858b1092 0x1e61148a0d10ad 0x1b3c0ba80b1032d 0x1c641f588cb103e)) (q (w 0x60600e830d1016 0xc4433086051531 0x215c15287e10302 0x184430b861503fa) (w 0x18e431b8a0d12de 0x21241fb83f913fa 0x18da03cc30d00f2 0x1e618680790b8e)))) (q (q (q (w 0x212403c84771081 0x60611180730f92 0x192c324831b0949 0x7f636585550aae) (w 0xb5c3a68165099d 0xfdc1de8841018a 0x11c41e283c707e6 0x202c1f581fc85bb)) (q (w 0x21120fec6db0c26 0x20bc1ca87f317c6 0x8dc2a7851300d2 0x16543c781cd045e) (w 0xb5c6128649031e 0x7f41dc845d0ad6 0x437286e90d5a 0xa141438a91030a))) (q (q (w 0xb7415382ab0ba6 0x21c1e383f7077a 0x1c641fa83c5011e 0x149c029880b0e3a) (w 0x1f8423886890976 0x6541eb86130996 0x21e186822910ae 0x64c0c68a5f1099)) (q (w 0xaac063884083fb 0x604166808703fa 0x1cc3e4830d00f2 0x1a1a039c7ad0446) (w 0x27b2024c0490d1a 0x5fc3a6407986ae 0xbbc08040878552 0x1a411b81a70046)))))) (q (q (q (q (q (w 0x32c5ae89550dae 0x198c42b834116b2 0x14c048808f0b72 0x21c3f0829f0686) (w 0x1cc42982d70f5a 0xef41e283c70446 0x1cc42980530c7a 0x5fe03988530c46)) (q (w 0x277406584311089 0xc741fa83f7103e 0x19720c0c74d0506 0xc4418b88570cc6) (w 0x6020fec3f707f2 0x21c3f081fd02fe 0x5fe111807310a6 0x188c16b8b5d00f1))) (q (q (w 0xf1c1de86450682 0xd0c1e28091011e 0x23e331863c80f3 0x1f2403c88570c3a) (w 0x14c3d6808702fe 0x1e603988530446 0xb5c043c4890c85 0x19bc1e283c7077a)) (q (w 0x1cc429807900a6 0x1e630689c080e7 0x246424844b1081 0x52a0bfc0db05a9) (w 0x10c407187e1068a 0x21020a5c3f507ee 0x9c43c74181887e 0x60442287ad0296)))) (q (q (q (w 0x16fc04886750ff2 0xfcc02980730b76 0x782029c36907f2 0x188c320407382fa) (w 0xb8c0b183588123 0x60603481228297 0x29a0bac1750d01 0xa544dc41fd84da)) (q (w 0xa5416a42238c1a 0xaa657f86408453 0xb363d78aeb10b9 0x21f43dc84eb1741) (w 0x15f43dc42dd8c56 0x28c02e431d95fe 0xd5e20b846e868b 0xda6275862b1741))) (q (q (w 0x4400483cf15e1 0x22021dcc05308c6 0xc343b243bd93de 0xe2428543c58ef6) (w 0x1e8a1e3c587036a 0x2a0409243cf926a 0x194421943eb80da 0x120c2bb8b9287e7)) (q (w 0xfde4d587ec87eb 0xfe643e830d1005 0x24a21bc053111d 0x14c484409380a6) (w 0x132e029896c8943 0x22e2275c0531259 0x14c462455780a6 0x162e02989888ad7))))) (q (q (q (q (w 0x240a2dac05313e1 0x14c4ad45b980a6 0x18c602989388c03 0x24f233dc0530f85) (w 0x14c44c468180a6 0xcfe029833e8d13 0x286a346c0531209 0x14c55246a380a6)) (q (w 0x4e02980128d53 0x2b0a356c0531179 0x14c55146af80a6 0x1b3e02989d88d67) (w 0x4236bc0531541 0x14c004401180a6 0x1b6e0298ade8013 0x19e2134c05304d1))) (q (q (w 0x14c5b5467980a6 0x1b960298ba88dbb 0x125238cc05316ed 0x14c074449580a6) (w 0x4e6029813881d3 0x2512360c0530d81 0x14c618471d80a6 0x1e3e0298c228e9b)) (q (w 0x6f23d6c0531865 0x14c61741bd80a6 0x1f2602988fc8f87 0x300a0eec05303b9) (w 0x14c61a47e180a6 0x1a6e029869a8fe7 0x8aa277c05309dd 0x14c1e8422b80a6)))) (q (q (q (w 0x1266029849887a3 0x1412029c053104d 0x291c3bf47f98aca 0x202e2cf851c9013) (w 0x132a3fcc1850ff1 0x23d43d4482784de 0x120c407482f9076 0x1df2420c63f0aee)) (q (w 0x216a422c8750912 0x314507484988a2 0x2a6a427c7fb109b 0x114c43148538bde) (w 0x1742447c5ef10af 0x14f436e45d18b96 0x22e62b78b009133 0x273245ec0130dbd))) (q (q (w 0xa9461481850aca 0x23162a189f49187 0x2e3a461c5cb1185 0xaa246ccb891762) (w 0x204c4c142a989e2 0x1dc43d7848b0906 0xcdc48d48fb8fc6 0x122c53c83b891fb)) (q (w 0x2bac1158295066e 0x17b430e87750f66 0x21ba1dcc5f50fce 0x3143ca83b90ba2) (w 0xc3415343b990b6 0x1ffc06283b910e6 0x223c2e5845710b6 0x167c2a185ba818b))))))) (q (q (q (q (q (q (w 0xe6c50488688773 0x195c2cf885e8ba3 0x24162f988589207 0x187448284ad1205) (w 0x19a443085f10bda 0x242645788669207 0x2172493cb850999 0x2438b492d915e)) (q (w 0xee4254857f0022 0x101c59189950cae 0x21a430e85430b3e 0x17c42f6886b1442) (w 0x18f249cc6690be6 0xa544a4493d8af2 0x240e2298902928b 0x12b43348407124d))) (q (q (w 0xc3422985c7120a 0x20c444780c51206 0x114c3fd845908a6 0x223e2cf8b9c818b) (w 0x1c0a481c5ef10c5 0x4400989278012 0x19ac2cf890e9293 0x3124a5ca21121f)) (q (w 0x314038895b921e 0x1b924b1c9030bea 0x2f3c14a88bb14fe 0x1fac19687b70cd6) (w 0x3142f785ed12c6 0x31648185f50be2 0x240c2fa895b0ec5 0x17c40628779018a)))) (q (q (q (w 0x14ec29b8836818b 0x240c31480c492b7 0x4c00a40c588a6 0x1c5a481c0110012) (w 0x258e00480110026 0x17aa4b6c2991781 0x2dc16c49898832 0x26ae1868a0e816f)) (q (w 0xcdc14a80b70609 0xa5416c40b78c3a 0x42c48149b9866e 0x21ac0ec80b69383) (w 0x17c42f68a2110d2 0x198c31f40b78be6 0x10b62168a4093b3 0x15142cf851f1372))) (q (q (w 0x236618688d893bb 0x278e2a084e51015 0x7642908bc512d9 0x178c48749ef8bce) (w 0xcb417082d113e3 0x1fe431a49f583b2 0x1fe62e385cb054a 0x21a2038c0710ec5)) (q (w 0x2f924fbc5f10be6 0x4e61708139007a 0x27f6241848b15a9 0x214a507c91b10a5) (w 0x1e2250aca0f066e 0x2acc4f389fd17c2 0x18c50185470732 0x1f7250dc70b0d12))))) (q (q (q (q (w 0x1d8c3d08a1b08a2 0x283c50a82f10fc6 0x3bc14f862f016e 0xbc62fa8853018a) (w 0x1fec50ac30d10c1 0xbc6178844d1437 0x69c13789d50011 0xc1438184cb0216)) (q (w 0xa5453c8b5d14fe 0x1de43db874d066e 0x200c3f583f911e2 0x17bc31482f110be) (w 0x17d42f88853018a 0x17d442687e285e3 0x22b43fd48f185e2 0x2a14507831105e2))) (q (q (w 0x21724eac2f10b96 0x30c05f88d913c6 0x20fc408871f1356 0x2754427884d10c2) (w 0x3142e385ed03b2 0x30e47882f110a6 0xbc4061884d10bd 0x212441a40c38be2)) (q (w 0x1f9c0ec859f0a46 0x314061887110ca 0x17d42f985f110a6 0x30c4fa80708187) (w 0x17d42f680c510a6 0x2c001870285e3 0x1fac09c87788a47 0x17c42fa80c305e2)))) (q (q (q (w 0x2e4a061c0c50bda 0x69c48a89ad0806 0x48408581090de6 0x132c0b4826f00c6) (w 0x21143dd894f1406 0x18bc25d87370efa 0x199450580b68273 0x17b431781390c52)) (q (w 0x30c06285ef01de 0x1ff418680b68273 0x100c58640b78be6 0x134137810b015a) (w 0x2d7c265830500d2 0xbc61e783c5052a 0xbc41868827014d 0x19842d285a9086e))) (q (q (w 0xf141e78a1b095a 0x2dc19b829514fe 0x17b409c83bd0c52 0x30c06285ef01de) (w 0x4e65fe8762816f 0x272406186650bea 0x17d41fb42f1816e 0x255a05bc0b705e2)) (q (w 0x17c41fc8665066e 0x169c4fb80c30c52 0x17c451442f1816e 0x218a05bc0b705e2) (w 0x17bc05b85cb150a 0x100e52e8b9c85e3 0x147e2a2859f0a3d 0x1476292880d0a39)))))) (q (q (q (q (q (w 0x17cc2e58a8510b1 0x100e2a28402901b 0x2032366c4530d99 0x17b406280c30806) (w 0xbc406281d90b3e 0x167c20142f1816e 0x17d454287e28807 0xbc605b85cb05e2)) (q (w 0xbc42f88a8510bd 0x196a05bc5cb016e 0x76419682e112d2 0xb4425880ec85e3) (w 0xcb417082f1059e 0x9e454740ed83b2 0x3a619e80e90aae 0x19d439b84950ef9))) (q (q (w 0x31405b89c90186 0x3b451042798bde 0x2232076c66d0bda 0x1e843b1832704da) (w 0x3b433684ad05e2 0x17d406280ef0bda 0x3b605b80c304f2 0x1b542f1852301d1)) (q (w 0x12b419682e10cb6 0x19b407689f70fd6 0x2dc2f885f504f2 0x2de2f680c50186) (w 0x1d0a061c9f90995 0x14e427d40c5926e 0x20ec0c780e986f2 0x3b62e4886110f2)))) (q (q (q (w 0x3a213cc3f50f75 0x155459840e98b92 0xfd6027810085e3 0xb544f7868d01f5) (w 0x13c17281d9059e 0x14e60b08104892b 0x14e22abc0570125 0x172427d405780ae)) (q (w 0x20360e8892a8dab 0x18c65ea833f0c61 0xee2061c6290185 0x15e4537839b074a) (w 0x2ac2de48279412 0x58435848498b76 0x16a428e46b184ee 0x18c404985e70a3b))) (q (q (w 0x222a426c1d905ca 0x171c59b484f84d2 0x223600086ee90a7 0x2aaa46cca3308dd) (w 0x4c37a48f1842a 0x24a495c0090022 0x443a3493782c2 0x24960d4892492af)) (q (w 0x103a1abc4b306ad 0x16ec2de89210156 0x139429e8a6f01b2 0x189c25986568157) (w 0x24862a28b96881f 0x25a60b6815b0125 0x2d724d5c3df0919 0x189452d49d58c52))))) (q (q (q (q (w 0x27be2f088ec93c7 0x27d617281d9059d 0x1c64501c96d05a9 0x280e5018b669417) (w 0x272c16a82970de5 0x1bcc5a7898885ab 0x29bc31189cd0056 0x272e27287370af2)) (q (w 0x17bc1de87f91101 0x27340d087ba941f 0x17b450785791396 0x13942f9886d1392) (w 0x280a4e5c5ef0a7a 0x280e17281d9092a 0x1eec507c6b10995 0x188c3be80e9107a))) (q (q (w 0x2dc3ad89c910c6 0x17bc43d818f0e6e 0x28a61de82a4944b 0x21ec2e5818f144a) (w 0x12545054a258bde 0xb940ec8a0b8a8a 0x1cdc2f68a250f3a 0x17cc43689c901c6)) (q (w 0x28962f780b70eb6 0x121423f800914e1 0x150c59e8bad12fa 0x21b44e4883d127e) (w 0x19bc25d85ef0be6 0x2724071886301d2 0x2dc3ad85f310da 0x272c43d818f144a)))) (q (q (q (w 0x172c0c78a290bde 0x3a62f789cb10f6 0x7642a2849505a9 0xb56071873705ca) (w 0x17b416a80e90f39 0x21b405b875b1392 0x24ea074c5ef0be6 0x38c2f680e905c6)) (q (w 0x1d6c2f9886d1392 0x2892074c5ef016e 0x1d6c0748bfb1396 0x240216ac5ef016e) (w 0xb54171896903be 0x17cc43680e301d2 0x272405b875b0e6e 0x10b44a240e98bde))) (q (w 0x3a42f6859f1412 0x17d43a085f30ea2 0x7a414f82f7016e 0xa9447e80c485ab) (w 0x17d43a080e90b96 0x2dc16a8a6d016e 0x15e405542d583d2 0x55c59f0cc6)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(13,468400752277372933),(18,125358017388681),(33,1582191373794627758048966672064521),(34,1035923583283822759),(36,1582206226354241226135316910358532),(41,1139539363417579677),(43,905324690708570257),(44,70125113957525223174865041),(46,756688309946753156),(47,900812294115631236),(55,108312365498509),(56,12953501750),(57,819750801170038951),(60,7932955736791659724953),(63,74357719596932354134294694),(67,1153060608667295901),(71,140204713132268),(72,16980476124),(73,95668115996806),(80,9445777926758532939921),(83,435807185773713844138603446325),(85,77078356178960822726033623),(90,100617462063273),(91,7986389017),(97,77077138392078892192178310),(98,9298023787845046935576),(100,207993875130454222513822023684),(102,12148121769),(107,10256777031044749778962),(108,8781695141208057897161),(116,139653479850037),(117,819742003801809042),(118,76170739251807352743436329),(156,1153060607928746038),(159,9076626847213796245663),(165,7121298996998213705881),(167,1012664271464551554390421651462),(168,193137990638882247014325813254),(186,12961311711839042777250506621497425924),(191,74355727132375418844422291),(192,990887036314665093),(202,572025879401078837),(203,1393944955634238029669111270132103687922827268),(221,1026919682631073957),(222,65893098789592479042961548),(223,4706083584322330994628697533776004),(224,137451906982042),(229,3837377660033761067016),(230,10846928735012546469922),(238,1040432130847695005),(240,819750800968704162),(241,1035923583082487970),(242,1035927981732987047),(243,1035927981531652258),(245,35665710034617308832768041),(252,17181941996),(254,3914933431841384573769679532195893),(259,8560118005452542083217),(265,1058471818326024355),(273,968378385771602073),(275,8707655931444424056965),(276,1107986675685179542),(277,11611168925),(287,15369412781),(291,995364242830393397),(292,1076457628526428294),(294,14698250387),(299,71939609518613187676946601),(308,97318121750662),(316,76776124665504871040131198),(340,139105000005852),(349,34088551759894),(353,8486529193584326156325),(358,1139548159442976852),(359,855785096552431766),(362,8523260536753138081833),(363,128657491853468),(366,138554236698726),(376,33551713343930673396203569),(384,12752076954),(387,119988322837214792702394374),(398,130307496837220),(399,7951019038277249810684646955024390),(414,9408668240540568248489),(415,1148522920622030982),(418,756693258285949060),(427,1148538865957134493),(436,15772475565),(438,887298196832829572),(439,109412279795844),(440,950348591616016516),(441,1022406185653944452),(443,12282405017),(445,3837377684774920298501),(448,207996898847158477818741964804),(453,125358017413317),(454,112163609419908),(455,125357748953220),(456,125358017388676),(459,179226167279687),(461,14362935495),(462,15436677319),(463,15436792007),(476,9445881513402145833161),(477,32947139744651717431099458),(478,9372081002112122069045),(479,923326993851793540),(482,1135012669683114037),(483,1044961021390069893),(484,986377388634980484),(485,1058434982672908420),(487,1135012670756855861),(488,783715956098834576),(494,1153052362061488304),(501,7563957798874498990237),(505,76775866352537745818345622),(506,828755250437603461),(507,9298023804337721360437),(508,9298194946623871098933),(513,77078097838972098397413542),(519,9445881518900173824215),(521,4501537032622934736915),(522,463904850170945558),(526,119861130453138),(527,2498849),(528,3837377677628765667349),(529,106115020243113),(536,122060220711062),(539,1013405584475791494),(561,121510733267122),(563,1144037465621422271),(567,999920078253867165),(574,262472305979671137239970709570),(584,138553499295900),(588,609122116668419432823647240326),(589,1062977070777917636),(592,106115691053190),(594,12913153249393756520478),(602,1008928926708973726),(603,1144037465621479582),(604,1144036915530088606),(608,140754468823260),(612,454896551404675113),(613,9224196290704877682822),(623,486445941138989091),(629,9224173766109469737094),(631,126455448363165),(638,12953493657),(654,631423777496863933121885970598),(655,1148544911861424294),(657,126454709936230),(661,486445391383535689),(668,828748653367795848),(683,7416374830838089588870),(684,499958389490360388),(685,1108007568553484435),(686,130307900031154),(687,33551602663466231138893870),(693,1013405584475758726),(709,106114751643782),(714,1648378493627318318),(715,1648386740300103726),(723,17047535735),(725,1144045712696983726),(730,76775866352537745013063830),(732,74355727132375418508853392),(744,9408870919567705948246),(763,572024229798092847),(768,97318390186118),(792,631423775762676315617599103120),(797,1153060609606852828),(807,69826371108926),(808,139653010940059),(814,1153061708313116862),(815,62870636635070971071570060),(819,1148557008569901229),(828,69822587350213885338714246),(829,1148524018590261382),(830,14499438098204019703812),(831,14647012050793696116740),(832,1148524020670529670),(833,160627567726412864958653021312499385942020),(834,14794766178158820032578),(835,14610172612439680614406),(836,140200551514246),(837,15089787958356128956422),(838,105015240040582),(839,237708063293524588112805756934),(840,14462598659850004201478),(841,16577446042),(842,14794640053176776130566),(843,3187039),(844,860281547810644108),(845,4989943235028163454280665960489094),(848,3350807),(849,869299743725060230),(852,7121267466302190198918),(854,7121240444705097097350),(855,74357571982443518782259332),(856,905318643394617489),(857,824253850907336857),(859,3219773),(862,11695532999000167858180),(863,89070240825423),(864,9408879919619665952902),(867,6789181034780523896965),(868,1126020316118007965),(869,14610298737421724516418),(870,1638425),(871,869292046472691846),(872,14499618272979467206722),(873,3285359),(874,535985537040285732),(875,981896881704902803),(876,14462679751585358856222),(877,9445602261084834889862),(878,140754468798693),(879,900808995714924616),(880,172884213976832922463131432157302028091398),(881,69827377856604),(882,869290396399935622),(885,94568872820868),(886,756693807639068712),(888,70125113957525223174881433),(889,1144003375592931454),(890,1026909785281298532),(894,89070912028804),(897,1035916984536039526),(906,126456052408487),(907,963859390498111574),(908,628947897159989207148763996310),(910,140754468774052),(912,89070240825428),(918,810737003167514676),(931,729666712316706840),(934,95118695833724),(948,864780198695960640),(951,137451705639066),(964,819744202422255670),(967,9445881489759491326086),(979,1134996176338190460),(982,1125998874500292765),(993,1067479020399337635),(996,869292046204256390),(1005,1153060607593283648),(1008,1040426632618418229),(1017,7563944286425543966854),(1020,70126147164316494356512821),(1028,1026915284315185189),(1029,9408947490659057287334),(1030,70126146975197199200444552),(1031,128657491853396),(1033,981896880564035668),(1035,2787889910604369205879684645435629663971057797),(1037,995415925581725828),(1039,531458844581601302),(1041,1026913084486623269),(1043,9445881522747994841302),(1045,70124486732196270763475077),(1047,1153058956983107656),(1056,633901773896644828171911536724),(1058,1144053408405110880),(1060,1153052362330144913),(1062,42374132410399674193197736920903450758),(1063,69822255308815611099938950),(1065,563015380873420860),(1067,17046683673),(1089,1835222),(1090,15034138824),(1091,140754468954238),(1092,4058752127206357917737),(1093,8523224525002375504008),(1094,13540207406371123019780),(1095,1148555359436939479),(1096,779210707002671249),(1097,8707723487088370475148),(1098,23575861470592067547824134),(1099,23575861470592067749265414),(1100,140754468790501),(1101,9445602257235738886297),(1102,9445804950009054306449),(1103,97311141642300),(1104,138554237493404),(1105,2150158270771006118228631549427716),(1106,144296506903552030783294527340900364894212),(1107,32989040254996),(1108,9224480046622621188243),(1109,8707655931444088512657),(1110,436884902144081945),(1111,454896551270432809),(1112,8560118005452541993105),(1113,127008962420909),(1114,90713736257586),(1115,463904850171019305),(1116,1139541012483932224),(1117,1153027620231028896),(1118,70730204146716229030150216),(1119,105563317510208),(1120,4058752127205888016406),(1121,8523427155095943872565),(1122,1148544913740734662),(1123,1031425481885761705),(1124,101167217877161),(1125,531458844581601318),(1126,11543969877),(1127,1125997774787289235),(1128,35667370430758769427669033),(1129,1004372544080232558),(1130,1139545960823275698),(1131,12349513875),(1132,549711573879821033008232898694),(1133,1044961020786090148),(1134,2150158270771006118235229424582662),(1135,8449514108801221181593),(1136,833265447134036008),(1137,95668115996756),(1138,1044958822098583688),(1139,70123933284833114327154740),(1140,69218419556783805007446152),(1141,11879653440),(1142,1148539965200285846),(1143,8707908161613006905520),(1144,1148547663124029613),(1145,1013416029299327112),(1146,140754468946093),(1147,125906430894243),(1148,140200686010522),(1149,1148557008032137270),(1150,140204712976567),(1151,12349530293),(1153,1053965472738410592),(1154,14362271828),(1155,869295345141883030),(1156,68916667311839967506219049),(1157,30240126828564),(1158,70125113858429536483459204),(1159,1148555359436677303),(1160,56631627382820),(1161,70124191579785292424700040),(1162,62870636635070970534658181),(1163,828762947421708441),(1164,1040449725517078678),(1165,140204712976574),(1166,1153061709319864540),(1167,70126220757662197494259848),(1168,9445804952208480247977),(1169,8560118012050081652872),(1170,9335097462319832473769),(1171,70730646931626592939688038),(1172,1062977070912282820),(1173,1053967671761666148),(1174,8412093632969160671273),(1175,563017030879158357),(1176,137450900111423),(1177,1031425481348817032),(1178,1135001668459929653),(1179,6420192104062886551686),(1180,9408852905169263755383),(1182,140754468946149),(1184,9445872500153563455641),(1185,382835108740366361),(1186,1148553157259223190),(1187,828762948495548566),(1188,1053968771273293926),(1189,9408965504506669834359),(1190,572025878663061566),(1191,16845357180),(1192,1013396238090027144),(1193,4353679326865300561939),(1194,137451705573539),(1195,70730204146695338711875608),(1196,1013431976714641568),(1197,125357748199465),(1198,137451235827885),(1199,140200686010538),(1200,1062977070777532579),(1201,1053962173935091798),(1202,9445872513899069374488),(1203,1044961020786090153),(1204,869290396399902854),(1205,1126000524103245981),(1206,109413689352324),(1207,68725651243059),(1208,139104999973037),(1209,3984965149811873849380),(1210,9445881511201578803369),(1211,141304223498324),(1212,69825297104947),(1213,35738288791561),(1215,3800358072196287201288),(1216,69827377856572),(1217,17114259626),(1218,59380540940324),(1219,8523364151435908800665),(1220,9224480046622352752787),(1221,129208187396292),(1222,68726658211900),(1223,1108007568822427846),(1224,1108009218089869510),(1225,1108014716520554694),(1226,9445872507302671352016),(1227,9445881521099734106305),(1228,9445881510651823202480),(1229,9076798001593969795225),(1230,1153052361323290800),(1231,70126147164348933305843845),(1232,3800484172986323378212),(1233,64874877435911),(1234,1040457422434017446),(1235,74356870835014338048475289),(1236,968380035038970009),(1237,1135030266232520901),(1238,1139539909952176268),(1239,141304223744096),(1240,8707786537483153735837),(1241,455615133428830169469295992983),(1242,990904629574500509),(1243,8707903660214080315556),(1244,1148553157191975062),(1245,104465954168967),(1246,9261328500421825994916),(1247,1108007019066613958),(1248,8634085144973324542048),(1249,968389381894627481),(1250,1130521717259034777),(1251,68725584339004),(1254,129757876101284),(1255,125906229543085),(1256,125909249663177),(1257,74357461157846844609806505),(1258,140200484511891),(1259,8707786535833684967581),(1260,140204713132252),(1261,4353895527688249614374),(1262,77078097838966598691791014),(1263,454893802491289620),(1264,1582191373794443236556237485244420),(1265,9445881518899972595902),(1266,70126220901794979903774873),(1267,8560118007651766509701),(1268,531454996156563478),(1269,130300517253180),(1270,1482916),(1271,1148555908588691606),(1272,1148544911525994675),(1273,9298167935475360440474),(1274,8523251546599669833878),(1275,15436791927),(1276,990887036314656913),(1277,572025880072405054),(1278,9335106465118087782454),(1279,1013430872974762131),(1280,8338730057169286496419),(1281,4990047236500454856520821634154630),(1282,131403183644834),(1283,1108003719927218271),(1284,140203236565190),(1285,2832529516448441512833582218197769554177998982),(1286,69827377725500),(1287,75565280141285804760834182),(1288,1148541614803198112),(1289,1153061705292841120),(1290,1134953289948307509),(1291,129208187396260),(1292,15100600344),(1293,1135012664851275829),(1294,77379812740001846789742768),(1295,32989040255012),(1296,14362787959),(1297,860244157367992361),(1299,1053966022695256104),(1304,571997517086023882215751893110),(1306,1153027619761160345),(1307,1153049061915754607),(1308,292185285143130409415026720791),(1309,3984965149811403948052),(1310,123159664394325),(1311,1153052360249286801),(1313,463904850171043881),(1317,15033630805),(1318,120957017776285),(1319,130300517498972),(1320,69218936178207302151905319),(1321,101165808427031),(1322,2576128491667288936085706539925510),(1323,1040453574143320214),(1328,10470228053),(1329,109964048375872),(1330,13423018069),(1331,15034024021),(1332,633883637500336694137533497496),(1333,9408902454662783312048),(1335,139103724937412),(1337,1058441031597719692),(1338,13423181909),(1339,129205368406189),(1340,129205368447149),(1341,905324691513933977),(1342,999917328065290393),(1343,855784546460819582),(1344,995408229403304106),(1345,14362542165),(1347,12148121763),(1349,140200685994144),(1350,4353927054535982620710),(1353,120409476751517),(1354,7416383839136856023180),(1355,120408536825988),(1364,127008962355369),(1366,51083277811898762559676466),(1367,6494033130150792765585),(1368,1026943871617933408),(1369,1148547113166889158),(1370,8560320698774136848516),(1371,1153060607593128020),(1372,74357461333478982599090322),(1373,1139548708125474840),(1375,128657491853484),(1376,140754468700269),(1378,1053962173263904832),(1379,1053962173263806516),(1380,1139541013557887076),(1381,139104127631578),(1382,140754468700333),(1383,463926291654434857),(1384,463926292661215268),(1385,101167352160420),(1386,1053962173263822902),(1387,486445391383273513),(1388,119688341966159519812812806),(1389,139103993372892),(1390,1062976521022054601),(1392,1053962173263708200),(1393,101167217877125),(1394,69827176611919),(1395,572024230804463647),(1396,292768063391211537),(1397,1139548160047939757),(1398,141304223744064),(1399,141304223498319),(1400,75566940325728392431321220),(1402,12953510069),(1405,100063477383175),(1406,17181941980),(1409,1139548708125802560),(1410,140754468700365),(1411,1153060607592955928),(1412,1139548710139166804),(1413,140754468700379),(1414,1135035763589218428),(1415,76168709938840602607198332),(1416,71334740861516989100040349),(1417,7231902889800170012805),(1418,980472087565787576298069237766),(1419,1148542164492017842),(1420,564532698138107373520033136656),(1421,51987721358538431929761808),(1422,1062976521022021796),(1423,292766963879583761),(1424,1031425481885761709),(1425,1071984270166646947),(1426,1071983718397567139),(1427,990887036516016261),(1428,571992890830872617),(1429,572025878663045180),(1430,477897147109416773485173669941),(1431,1153061708850094302),(1432,33551602663466231138893873),(1433,499956736397221924),(1434,8707732492637753811089),(1435,563017030140862524),(1436,8523404677778193956936),(1437,990904631185113245),(1439,8449424031860602978450),(1440,69823915659915026832359586),(1441,1076460377775333538),(1442,1153027619828375712),(1443,572024229194113079),(1444,3837386668332997222408),(1445,1582191373794258791636246970105860),(1446,14499438109751106387972),(1447,887309743919513732),(1448,129203757678755),(1449,9076622342513851834518),(1450,1044958822098567304),(1451,3837377684774584754217),(1452,571992890495377430),(1454,137451705442451),(1455,76171550863537540275667068),(1456,454892702778163205),(1457,212947450041573385342862540804),(1460,8671001134076987064454),(1462,140754468831467),(1464,71335183677961895713243301),(1465,9224480051571229081778),(1466,122060220710935),(1469,1040435979809480854),(1470,1067461420562292834),(1471,1022435326202142873),(1472,207994783005455591848856928262),(1473,4612172464368527310916),(1475,21103644591356310488466182758950109190),(1477,982962172559717876276528357382),(1478,436884902009708561),(1479,980486294547344605760859947068),(1480,571992890495377446),(1481,1144042962843959422),(1484,35667370430758767548620841),(1485,1153061709118496927),(1487,9445602257235738861721),(1489,923333042709495965),(1491,106115020038291),(1493,1135037412856406140),(1494,129208120172745),(1495,139104999809181),(1496,982954919004746136508650536964),(1497,3837377668281373466660),(1498,454917992216961065),(1499,8523251546600273944729),(1500,101165741318280),(1501,6752269527286323290248),(1502,531454995149824019),(1503,16845996156),(1505,1035923583082487941),(1507,70125113957525223174865049),(1508,9445881513402212679855),(1510,9445881521099733713071),(1511,1148555360443310255),(1513,864791745782644800),(1514,1107986675685277831),(1515,139100973080730),(1516,70126146975193350909526149),(1517,7785341243557791547526),(1518,1153061708850118839),(1519,9298023803244316696600),(1520,120956816351372),(1523,1108007568553853107),(1524,1153060608667132061),(1525,1107986675685253289),(1526,140754468823269),(1527,70125113998062017867710609),(1528,1040457421293019305),(1529,1112518865903722660),(1530,76774906892133191512203390),(1531,1153060609606901933),(1532,1126029111405682842),(1534,140754468741277),(1536,463901001746030614),(1538,4685936917165052977193),(1539,9297974259800998035580),(1540,9445881507354093740192),(1541,74356059205296692592320662),(1542,119988322805682997972582406),(1543,563005485268705340),(1544,9371972910221762240575),(1545,140754468946155),(1546,9335119974269179052086),(1547,990912325283455116),(1548,68916298890426031279243397),(1549,120409275383965),(1550,792729753295814796),(1551,1507509),(1552,106114617524378),(1554,572024230804963375),(1555,12214607926),(1558,140754468946125),(1565,54429986775078),(1567,125355600715860),(1568,4686035998007666155573),(1569,995401079154278453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a450d88fb0599 0x2ae30e80aa859b 0x218217bc53d0ff1 0x241416680ab1186) (w 0xb3627880e90bea 0x29e4231848b12c5 0x1ec45758337052a 0x18a4186886b0ee6)) (q (w 0x198c413442d8ffa 0x214c435449581d2 0x2884432842d092a 0x23a216c0e90be6) (w 0xc3427880e9063a 0x12560b080fc811f 0x230e26587f98096 0xf3c399833716be))) (q (q (w 0xc3404788fb878a 0x10b407180e90c52 0x2732047c2d5059a 0x3a2480c185063a) (w 0x214c48040ab8156 0x240627885cb054a 0x2ac48082f710e5 0xb3421684e5011e)) (q (w 0x2ae42987ec811f 0x17d4047844b0fcd 0x2bb444c408f859a 0x29fc06142f78bde) (w 0xf3c1238337052a 0x17bc17b8805078a 0x3a416a85f50fb2 0xbde04782f6885b)))) (q (q (q (w 0x10b417b8b371009 0x171c166808f0ffe 0xb3618682a4811f 0x42c17bc48b0011) (w 0xc144ea87170186 0xa543a68a7914fe 0xc3443587b1066e 0x63c3b982a50c52)) (q (w 0x17bc2e58a2110ce 0x23c16a80e90be6 0x171e47e80e8885b 0x231244cc5f50fc6) (w 0x3a41cc88c596fe 0x24062e5892c91fb 0x2402482c8af0fd1 0x22660478899142a))) (q (q (w 0xde441a8b391189 0x2ac4437818f0daa 0x23c44fe8640918b 0x1d8c27c85650f42) (w 0x171c3f48537031e 0x3a42fa85c90c3a 0xc3447d45c9811e 0x214c07648fb8c52)) (q (w 0x38c47d88c511fa 0xb540f480e90be6 0x172444c842d011e 0x1f9c1fb80aa81db) (w 0x17d444c85c901da 0x275446187688157 0xcdc14a87e114fe 0x1f6431483c5079e))))) (q (q (q (q (w 0x38c0c785c9054a 0x2ac3fe87d91002 0x17cc2f785cb011e 0x23e16a80e90bea) (w 0x2ae0748665104d 0x1b541bc89391065 0x2ac4338537031e 0x18bc07485f310b2)) (q (w 0x2435740ab811e 0xfc2b58c09090a 0x19944768431082e 0x121456a40ed895a) (w 0x38c2b58c0908fe 0x16942d480ed0076 0x199405584ad0cae 0x3a42fa85ed0c3a))) (q (q (w 0xb32055c08f05aa 0x36c4a840ed8b96 0x142c1c383a706de 0x169455985751646) (w 0x59450842cd8a7e 0x12042438962885b 0x17cc166842d0b4b 0x6143d885d11442)) (q (w 0x1dcc07485f101da 0x21ac18689090be6 0x23ea076c5f30b96 0x223a166c3f701c6) (w 0x12b407188ed0bc2 0x16a607480ed085b 0x2acc24d838315a9 0xe6429f8991085e)))) (q (q (q (w 0x26443e145c9895a 0x17261cc8b410b92 0x17463ee844f0fc5 0x7a42d487a10b92) (w 0xb54055808f01da 0x17262f685f501d2 0xb342e485a91209 0x17d42e580ab01da)) (q (w 0x2ae04782d501d2 0x2ac3fe842d0fb1 0x17d42f982d5011e 0x4c4ab408f81d2) (w 0x19409240ab8012 0x17d4487874081db 0xb3605b80e9011e 0xb36166862901d1))) (q (q (w 0x18a4047894b01d1 0x27c460542d581d2 0xcb416a80e30b53 0xb3404780e90bda) (w 0x23c2fa8070859b 0x12cc4c7408f859a 0x2acc1d783d915aa 0xe6402d854713ca)) (q (w 0x103c60a85bc859b 0x198c5cd826907ba 0x1c2c30e859f0a8a 0x17b42e38a210f06) (w 0xb5604780e90bea 0x21341eec055109d 0x17b44fa89bb01be 0x23c3c982e501d2)))))) (q (q (q (q (q (w 0xcdc05b85f30ea2 0x214c3c8440f81d2 0x16a2259c08f061a 0x38c2598785065a) (w 0x17b439d879b0f2a 0xb5404780e9016e 0x17b44ee42d5881e 0xb540ec840f01d2)) (q (w 0x1f7422487e285ab 0x1d040478783059a 0x17b40748a21016e 0xb362fa82d50fce) (w 0x1e4a16ac1090179 0x17cc05b873b085a 0x10b6166808f01d2 0x10b420781d90805))) (q (q (w 0x103e2f680e9059a 0x1784128899b0125 0x223c201889d0cba 0x12b42cf85450cd2) (w 0x28843a087830e16 0x3a404782cd081e 0x23e2fa80b70bda 0x1eb44dc820d03c5)) (q (w 0x1de431489830f6e 0x38c2d3829f0bda 0x17d43f580b70eae 0x3a62f8808f13ee) (w 0x169c07182e51289 0x1d5c2fa87eb01d2 0x17c42f689f7016e 0xac1d5408f811e)))) (q (q (q (w 0x187c5b940b78046 0x39c1f980bc81d3 0x47a128c2990832 0xccc16c42cd80a6) (w 0x24a1d5c60b03be 0xb21f9c3ab12d6 0x3a400444038712 0x122c084841d15e2)) (q (w 0x188c4fc811b0906 0x132c03181610456 0x3a631182950c16 0x103e612855f0c91) (w 0x15e41c6802b1399 0xc343cd441d94de 0x24d43cf442d8f02 0x169e2b78aca8967))) (q (q (w 0x10722d4c0690e41 0x2bac2e3ca6f07be 0x172e0d880148b93 0x18f428185b30ac5) (w 0x92c0f145738ae6 0x8da2d9c2d90606 0xe342b945f38c02 0x188c003848b00a6)) (q (w 0x19603280128ae7 0x105c2b9812515b6 0x6ec0bd81790bd6 0x194092417b8c46) (w 0x2d4416680530216 0xb14199809302f6 0x188c4b5800d0c1a 0xb640be830280cb))))) (q (q (q (q (w 0x15e42a4850482f7 0x424448809282fb 0xe42ab41bb8016 0xb3c1258302858b) (w 0x2ebc00942cd8666 0xc14181810b0436 0x5ec2d9421b8c46 0x86e10d85b282f7)) (q (w 0xbda2abc0970d1d 0x55408d42f78906 0xd2412e868e8ae7 0xa5410d45b3868e) (w 0x92c022421b8c46 0x11614a830305a2 0x240a36ac57d0be5 0x18fc616856f0906))) (q (q (w 0x12f625e83488f5b 0x3ea154c6230551 0x55449b47c382c2 0x1f34620886a8fc3) (w 0x1f0e02a87c2904f 0x1f0c07d81550125 0xb9447f484d809e 0x66c0d5872090a7)) (q (w 0x1aac0e6488f856a 0x9a410041cd8cfa 0x66c0d580148d57 0x22760ea82009133) (w 0x804130826f0125 0x2f0c02f48c38332 0x55423380fd05b2 0x10c42f4808d0106)))) (q (q (q (w 0x18341ce89c30b6a 0x2efc275405f81c6 0x17a44b689c2918b 0x24c162849491db) (w 0x10ca47dc3350666 0x1784316808d096e 0xa540bd408d83c6 0x78e21f87fc82f7)) (q (w 0x16d410d803f11f5 0x188c4b5860d00be 0xfc2da421b852a 0x23ee306833511f6) (w 0x23ec16c808d02f5 0x13bc14a860d00be 0x220c28687af00bf 0x112c3b8408d8896))) (q (q (w 0x220a046c08d11f7 0xe02046c08d01c6 0x112c3fd438187aa 0x3fc05185b887ab) (w 0x183407188fd8202 0x1d3402587169203 0x28c04949058996 0xa5408080ff059a)) (q (w 0xe74028896c8147 0x38c38c89010202 0xb1c53c42cd8c1a 0x54481804b092a) (w 0x27e40dd84830916 0x132c4ae896b02c2 0xb1e14a87290c46 0xbfc17d869b0465))))))) (q (q (q (q (q (q (w 0x240c0368123024a 0x132c2eb862b0c5a 0x28342b2847113f2 0xa54394830d032a) (w 0x41402580148d37 0x25ac38cc1610376 0x188c16384cb12ba 0x1ecc277869b10e6)) (q (w 0xa54394850d0eea 0x243e1bb87ce9213 0x23604687ff1212 0xdbc5bd874d00c9) (w 0x24c0b080fd0096 0x16d41d5803f0732 0x183407182510436 0xa54311896b0c5e))) (q (q (w 0xfcc482849480cb 0x86e14a80050006 0x2c0dd816107e5 0xa544b5821b0e2e) (w 0x3a210dc95d03ba 0x188c317821b0076 0x3a603288690f62 0x17e071805f0f6d)) (q (w 0x24c10dc1070ae5 0x1e9c1f9c0690ff2 0xc340ee8733092b 0x15ce14a83ab0966) (w 0x1ccc3dc81dd0929 0x49224ac2950756 0x1c84471806902aa 0x16d63d781dd13f2)))) (q (q (q (w 0x16d2484cbb509f5 0x12546208a0d08e2 0x94402f83ab0ae6 0x17e14a860d01c6) (w 0x17e02f882710b1 0x240426589050a71 0x28c06d87b1052a 0x2404434860b17aa)) (q (w 0x18bc31180e912d6 0x17e14a808d00be 0x774396800307e5 0x28e14a83ab0966) (w 0x184c0518b370f95 0x94448080650faa 0x1f4c3e6860b01c6 0x17e14a808d00be))) (q (q (w 0x23ea032c4670609 0xf541bb844100be 0x132c163871880bf 0x25ac3d9895d0456) (w 0x1ca43ba82950c46 0x1a6c3d9408d80be 0x1f3c04688730eea 0x17e1bb805f0ffe)) (q (w 0x2e8c46d804f0719 0x2360d4854b1266 0x8a2051c0db0201 0xb32074c03b007a) (w 0x2a42dc41dd85ca 0x24345a780db0206 0x20341d783ad070e 0x2a602d82e50a9a))))) (q (q (q (q (w 0x182c17280e31415 0x4fc1ee425183b2 0x247a163c2950932 0x76430585411572) (w 0x220c0ee805e859b 0x3a4128888283bb 0x17c17281dd0c16 0xe1c0da8b1280bf)) (q (w 0x17c225887481d3 0x2e0202fc05f10c6 0xa941558285050e 0xa1414380c883bb) (w 0xa94155837b04a3 0xb521d5c18f176a 0x97400d42d58832 0x1a7c5a683ad8d2a))) (q (q (w 0xd9c24e80d70d3a 0x25e401983f10b26 0x222461d85130516 0xc5c0e488b7082a) (w 0xde43d443dd8a62 0x1b4c2ca43f38f6a 0x125618784678d76 0x46c01684651355)) (q (w 0x13ea24ec069024a 0x34c5a5437f86fe 0xaca29cc2bd057e 0x16140fc45738362) (w 0x1a7c1d6867c8b6b 0x4bc2c980d70d3a 0x105444482890516 0xc5c0e488b7180a)))) (q (q (q (w 0xeb614788d48513 0x28e22c9c5730029 0x14c460284151876 0x5dc5a146958392) (w 0xd0234dc5210a36 0xa7416a4135826a 0xa7406e82d48683 0x1a7618681ea85ab)) (q (w 0xa4400a81b10f65 0x1a7e46b82b5055e 0x1aee01980350575 0x2f9a0a4c149029d) (w 0x1a6c0be414f8bba 0xe64304853f09ca 0x1c6602f8c268da7 0x192074c05101d1))) (q (q (w 0x295c48c86510bd2 0x125c2c6807e80cb 0x70c2e789790c96 0x1fe30482bb057e) (w 0xd2a15dc44b0f21 0x14e4328c14504ba 0x2d6406580d501fe 0x1fa06ac283062e)) (q (w 0x1fe1cc8a570196 0xacc29cc1a3167d 0xf761ee885e904f 0x194434c4551061) (w 0x188c4bc82bf0196 0x125c03f886891ab 0xf7418b88d511f7 0x1eba46ac0ef0852)))))) (q (q (q (q (q (w 0x23ec4fd4905939e 0x112c1ee88d510c2 0x10a438c831701de 0x6460c8837e87bb) (w 0xaee44183dd0575 0x2a321bfc44110b1 0xaec1ea43dd8392 0x23041c98b748577)) (q (w 0x1c660e485310a2a 0x1a40da89ad0011 0x188c57584830916 0x4245fc801091ab) (w 0x120c00848fb853a 0x4d408d811f00da 0x2d741848215041a 0x4d6311829d0212))) (q (q (w 0x18f4241856f101d 0x1a7248fc63f185a 0xa74454492d862e 0x4ee09d81109153) (w 0xc5c50684bd168d 0x8fc3bf44bd8c26 0xc0c09d8308926b 0x17262f085c88277)) (q (w 0xe9c1b780b90201 0x24a434d802b0342 0x16142e4853f163a 0xa7c17785db0bca) (w 0xc5c52188710f66 0x17c3f387950ffe 0x19453340b98576 0x2d6406a80cb10ca)))) (q (q (q (w 0x21bc0c7890b018e 0x178440c88470172 0x290c438829f05de 0x1e543ff831710b6) (w 0x19615d805f0fce 0xc5c29886950511 0x1ecc54385928173 0x216c51e85e90832)) (q (w 0x19615d80650f9e 0x2e443886d314cd 0x1f9c3ca87ff10b6 0x211c40c872700be) (w 0x216c51e82bb01de 0x246453342898576 0x2d6406a80cb10ca 0x21bc0c7890b018e))) (q (q (w 0x21c414f82ef0512 0x1e543ff885b0172 0x2064393805f0fce 0x19415d80ef108e) (w 0x27b409a85ca80cb 0x1ecc02f8775150e 0xaec03287cf0576 0x27cc0b084ea80cb)) (q (w 0x6c40cf80150176 0x1ca42f485e10566 0x24b43e787750f66 0x206c24640bb90e6) (w 0x46c08f806d044a 0x5408480bd01ee 0xa3c11589ed0362 0x1dd43d987290d3e))))) (q (q (q (q (w 0x2ec439892d0f9e 0x1e5402f87e700ca 0x240a032c2bb0ffe 0xbac60f40bb8ade) (w 0x3072144c7bd01ab 0x55404982bb84c2 0x26b44fe812513f2 0x4d43c481a700d2)) (q (w 0x1943b187a10e9a 0x161602f870b0c5e 0x164e02781a70409 0x17261f883ef0c9d) (w 0x23222e5c2eb118d 0x235c447469f85d6 0x223e3e5881b85d6 0xe2a463c0c716c1))) (q (q (w 0x242e034802d1746 0xd2c04982591839 0x1fe407e814502aa 0xc02781a700d2) (w 0x1ebc317874d0e42 0x1d3616a87fb062e 0x1943a680cb103d 0x220c3fd8585062e)) (q (w 0x112c3b8844b0f96 0x1616032844b1036 0x15e02b8bb90125 0x218425e830d111d) (w 0x161422587e30ff6 0x8ca25ec06500be 0x49c3474585842a 0xd1c1a48239013a)))) (q (q (q (w 0x1d3614982b08d1f 0x13c0d388d51215 0x1ecc09a822b002a 0x17c25e80650eea) (w 0x42c24181228ff3 0x26b401683851206 0x8ac00a81a700d2 0x1943d9805b026a)) (q (w 0x1fe43ba84bd00be 0x226415a4135897a 0x1f3c17587f991ae 0x207c3478b909037) (w 0x206c347c317061a 0x21cc393884701de 0x1ffc02f87e700ca 0x218a02fc4bd026a))) (q (q (w 0x17c43a80658896 0x27411c817480bf 0x2c41a383491196 0x1d3a09ac01d103e) (w 0x1d1a0bac4571496 0x8e60dd812500d2 0x292a25ec05f02e9 0x12f625e885b00be)) (q (w 0x206e24585890c81 0x305a44cc56f0155 0x85411748d58906 0x171c31d490b8aee) (w 0x2466311891e8b8f 0x247e26582771155 0x18b40858a970609 0x24e62458b04926f)))))))) (q (q (q (q (q (q (q (w 0x18ca09fc13f0d55 0x39c21946ab8ad2 0x15f42e2493b8832 0x252e0da86d4927f) (w 0x25824abc0290719 0x191425e49618346 0x67c376496d8686 0x1baa4bec77f0362)) (q (w 0x25f40d2819b0356 0x6ae30589d28337 0x25f602d854f16a9 0x263e1b3836b0a1d) (w 0x23924c8c8c90f69 0x266e1cf88e58a9e 0xb124d5c8c90f51 0x15ac07f810501be))) (q (q (w 0x1d603a81529387 0x272608181d50ad5 0x4124e5c0550209 0x38c1cf49d382ca) (w 0x40602d88e50202 0x153c13480590125 0x277621382aa80b3 0x10f6071843d10d5)) (q (w 0x2ca41a4812b0b65 0x27c609381348257 0x23ee47d862b0021 0x23ea4f9c481090e) (w 0x1b403184eb0c5a 0x4244f98be1023e 0x148c4f681b10e06 0x1b2458644ef89de)))) (q (q (q (w 0x11c0f84523977e 0x27d63168b5c808f 0x27de08489f3023d 0x47c03481090e59) (w 0x4824fec22b024a 0x282e180820d086e 0x28461b2836b09ed 0x18020a3c1471629)) (q (w 0x1a40de811b020e 0x27cc563872d042a 0x5944fe8481090e 0x285638387610456) (w 0xa3c3bc84ef0f6d 0x2f8403688fa89df 0x27b2512c9f31443 0x28940cd4a298362))) (q (q (w 0x28963ae877f13da 0x66c240841b08dd 0x11be3ae89ed144a 0x26c2512c04b0159) (w 0x564001802b0c02 0x11fc16b4a2b871e 0x28be2428aba945b 0x190a4b2c62312c9)) (q (w 0x22f2519c4850b12 0x28cc45ec0110012 0x20bc3d4861f0c42 0x16040fc482f8c5e) (w 0x269e30689a69473 0x2b1a355c47b0d55 0xc42ab4a3d890e 0x155e51e89fc8063))))) (q (q (q (q (w 0x28f609280690dd9 0x26d2520c12b0c99 0x1ee453c8523090e 0xc443bd875902ca) (w 0x291618b87ed052a 0x2d439e4a4788a6 0x235c0cd40b58e7e 0x29e42ab419b95a6)) (q (w 0x1d843cf81651836 0xa5405a82e50336 0x16c4e940b583d2 0x8e652682388337) (w 0x155e3a28bb71041 0xd24251823d112d 0x184c4fd864b068e 0xd1c11e86e0912f))) (q (q (w 0x192c4b684bb112e 0x27c450f46e18c26 0x225e5ac8349114e 0x3044e9c287054d) (w 0x1d7c53c82d693e3 0x2926244848508fe 0x2554525cb270f11 0x1541004a4d96ba)) (q (w 0x2496272892494b3 0x2eaa039c24b00e5 0x13c418e424b8b02 0x278e30189e2863b) (w 0x26e24a2c6071289 0x12ec0ba49b98c0e 0x24ee306893a82eb 0x207a465c08f1195)))) (q (q (q (w 0x188c182481f811e 0x276630e89d894b7 0x276a051c2df0145 0xa544b545fd8bfa) (w 0x1e3e335878e92d7 0x18c24edc08f13d1 0x34461463185ca 0xf7629683dc9187)) (q (w 0x252a296c0031099 0xbac4c8484d8006 0x26461158bf49297 0x280a24ccbd50931) (w 0x19bc4b249e98a82 0x20be337882e92cb 0x1a720f5c08f03d5 0x2f5409f469d811e))) (q (q (w 0x17e62fc8694827f 0x205a03fc5fb00fd 0xa3c59046958106 0x27962a389e4902f) (w 0xf72318c6070c61 0xa5424c43dd8bfe 0x27a630589e88933 0x1c6211cc22b0471)) (q (w 0xf0434a45ff8bfe 0x4d615181348d2b 0xafa151c5411249 0x1c660938ae70b9e) (w 0x1c0a073c0e70681 0xd4289434196ba 0xc40f94925806e 0x182c0ec82c683e7)))))) (q (q (q (q (q (w 0x280e11f873c858f 0xa5453c8c1b0155 0x297e2c0808694bb 0x1204536c4870011) (w 0x1441c38b5494df 0x6ac4cd40518a92 0x266e172805b0446 0xc6418d81f30699)) (q (w 0x29c6015836c83e7 0x2eea53fc56b01f9 0x160c5884a8582ba 0x301c3dc4a898802) (w 0x303405f8306951b 0x23c25e43079716 0xc1e1868306951f 0x1a660318699155d))) (q (q (w 0x48a23ec3d708f9 0x11741784a9185fe 0xbc64c08a0d07ae 0x1c0a54cc61f1611) (w 0x2a6e3db822b11f6 0xbd254ec47b0775 0x15541dd4a9f834a 0x2a8e25386ae9543)) (q (w 0x5944ff822b1495 0x1d044ffc7a10ec6 0x160c51581249497 0x1ce452e806d1512) (w 0xc441bb8a2b8e7a 0x1e2a525c3171496 0x14dc29a8839176e 0x275a552c2950a52)))) (q (q (q (w 0xc01584cb1522 0x1b45448095071e 0x15a42b38a5d170e 0x18d44e387390aca) (w 0x1d2c3ac873d0c26 0xae18886f70e8a 0xe3e3b0816513f9 0x88c40a49d78f3e)) (q (w 0x63c0c581970f0e 0x65e26d8ad106f6 0x88c07189c502f5 0xe740cb88330c1a) (w 0x2a9428684db124a 0xdee0c78908832f 0x2b9436886d9081d 0x1e1c1b28b56881f))) (q (q (w 0x65c207836b0aae 0x2b9414a8aa50976 0x27c421f85ef0c26 0x2834355847513ae) (w 0xc6c309898d1302 0x113c41d41978622 0xae525802b032e 0x1e44111844510b1)) (q (w 0x20c43e58aa50756 0xac3a7871f1022 0xc5c2e88a4b0622 0x65e1c784b28057) (w 0x8ac09289f7161d 0x65c18683c502ca 0x292c01584b317be 0x26d4495402b8686))))) (q (q (q (q (w 0x59414a8a791836 0x1d543f487770f6a 0xc5c188802b071f 0x2f841c287468057) (w 0x2974115806d1512 0x282a1d5c73d0e72 0xc441d545578212 0x248a1d5c3170e82)) (q (w 0xddc4ff45d180b6 0x1b6601583ab062e 0x7ca484c2951335 0x2c6c3bf880904ba) (w 0xdea0f9c3190636 0x2b82404c18f13ba 0x1d740b28c1b136a 0x11d40f98a791012))) (q (q (w 0x15a42b38ae5141a 0x184c25d85ef0c6a 0x7ce18882951336 0x261c09081070971) (w 0x256457085e100da 0xda40b28c1b141e 0x1e6437f877f0eba 0x275c0f985290a6e)) (q (w 0xc4432282951336 0x26d456a41f3948e 0x594526862b0c5a 0xc440f987a10ec6) (w 0x266c61f41f3862e 0x7741bd44b9852a 0x266c3c8818f130f 0x1f8c3e582950972)))) (q (q (q (w 0xc440f9871f1022 0x1b6401583ab062e 0x5944da852283e7 0xfdc1e28a79052a) (w 0x7cc0cb84b3061a 0xc441a183ab0db2 0xc441c7802b062e 0x17bc4b6402b862e)) (q (w 0x121c52e873c83e7 0xc4418b87410e72 0xddc1c7c1f30056 0xc3405a8a148757) (w 0x21aa25cca0d0966 0x148e3cd843f0446 0xc441d584b9148d 0xe3c0f9802b08e2))) (q (q (w 0x12e61868636871f 0x121c3d08a7715a9 0xc5c18887630902 0x12e43de46d9851e) (w 0xe3c3f686130db2 0x7cc0158471062e 0xe3c1d587e2871f 0x286c31b43ab862e)) (q (w 0x218430983ab0f96 0xd0c0158471071e 0x306c3af402b83e6 0x130432185811596) (w 0xa540f9866f1492 0x19bc4a0438f8622 0xe3e1c7802a8757 0x306c04384c11591))))))) (q (q (q (q (q (q (w 0x2eca25cc66f0912 0x19bc09c46d986f2 0xc5c0f9838f0273 0x27e4471402b8056) (w 0xefa1c7c96b12ba 0x2f8451583851432 0x297403684871512 0xe1639c873d0456)) (q (w 0x250600580030e8d 0x11c408d8a4f1125 0x10dc049823900c6 0xccc19a89410c02) (w 0x7cc39e822b070a 0x8e639c87590c26 0x17bc1c2ca410dc1 0x266e186896b8c26))) (q (q (w 0x30624dac3770471 0x270c02781a700d2 0x27cc172872d0666 0x285411580b5090e) (w 0x1d844b584b3032e 0x1f543e387050e0e 0xac0f984bb136a 0x202450640b58472)) (q (w 0x2c32382c537061a 0x121c12586010b0a 0x46c092810b020e 0x8ac4fb87a700d2) (w 0x1ccc3bd87b902ca 0x107c0a945858e0a 0x8f404e8ae704be 0x97e32583470692)))) (q (q (q (w 0x107e2f78613061a 0x1ee24dac43f10d5 0x24c206865f00c6 0x1ccc2918333066a) (w 0xd1c12c879b02ca 0x13c21e80fa8a47 0xb1c08087a71076 0x148c259822b13ee)) (q (w 0x1dec3cd816505ca 0xa7c2c2841f0e66 0xac0f984bb016a 0x266c05a41018472) (w 0x404395884b10f2 0x2d601581f30976 0x2d4080c96503e5 0xb1e2d385c08473))) (q (q (w 0x29fa20fc56f1459 0xb1409d800b01b6 0x292416b8335042a 0x1604519864308fe) (w 0x1d7c311829512ba 0x19bc227882f0756 0x190c0438a2c887b 0x7ca043ca331216)) (q (w 0x2d611c80b5087a 0x8e62448acd0f69 0x24b421ecc1f0e7d 0xbd44b285ef0eb2) (w 0x1d040f9834303d2 0x1cfc066873c8a47 0x12ec3ac868f0e76 0x25943a586f70bde))))) (q (q (q (q (w 0x148e0f987410a46 0x8ac4fb8a290f11 0x1c140b287a10f7a 0x16ca347c7ed0ec6) (w 0x17bc59483490e32 0x2b3a2d9c6bb0b92 0x1c162f780b906ce 0x157c35380750695)) (q (w 0x127c25186851662 0x29bc09240758b92 0x27dc1b486df00d2 0x1ea441c81650456) (w 0x154c55f46858ed6 0x1ec4240848700ea 0x1edc0b2807f12b2 0x1a9e24b84bb0ebe))) (q (q (w 0x2d344ac86510d21 0x18cc0c885d508e2 0x1d42b384dd0b22 0x192c35584110946) (w 0x1a144fd84970c26 0x172435d8705089e 0x104625d85ef0a6e 0x5941b485a512b1)) (q (w 0x13bc03f84110ee6 0x1aac0f486a7142a 0x184c32589fb092e 0x1c1434e844f0d0a) (w 0x10462f785c90d76 0x208403f843f1029 0x125c22786850822 0x172435d870513f6)))) (q (q (q (w 0x1fc4da44118bde 0x119a251c87d092e 0x186415e830f038e 0x16cc251864d12f2) (w 0x172435d87050976 0x1044227883b0b0a 0xb7458644678bde 0x125c4ac8481090e)) (q (w 0x113c41d84670c9e 0x1c14208877b02ca 0x10462e4868f0d76 0x11fc1a58259058d) (w 0x101c26a84cd028a 0x1af2163c66f105e 0x6c18781890516 0x71c12d8b33057a))) (q (q (w 0x156424a41898d76 0x172435d870506f2 0x17bc29b85b30312 0x104409c862f058e) (w 0x16340f984bb0a46 0x6262f7864d092e 0x175437784dd0b29 0x71406084210002)) (q (w 0x2e444ef88c71666 0x1c140c48283031e 0x148c20881390d76 0x17bc29b85c903e6) (w 0x1e943378a5e8003 0x63c18741898ece 0xdf437384fb0d6e 0xaf40e3855f0b2a)))))) (q (q (q (q (q (w 0x173c2e686190c36 0x1c142d9862f0002 0x4e40c485c90d76 0x14dc29184110976) (w 0x1292000c5ef03e6 0x1ad433f869701a6 0x2292069c12f0d72 0x63c4ef84fb0182)) (q (w 0x6440e280d3061e 0x186430d82bf057a 0x192c32785cf0b9a 0x1aec2d981890002) (w 0x1724208862f0272 0x17bc0f984bb0a6e 0xfdc14440018a46 0x1f7c2f783430dc2))) (q (q (w 0x34e3f687830e12 0xeac09cc44f0fb9 0x148c0f9876301a6 0x34e01580b50002) (w 0x17bc35d85c90709 0x1ee20c4c4bb0c26 0x225c3ea82eb1192 0x17bc398882510a2)) (q (w 0x1e020e2c1890f36 0xbac4d541c788de 0x61447342898f8a 0xdd428989110386) (w 0x16c4728b550726 0x113c0e382890a9e 0xa262f7830d09b6 0xbac0cd89230ebd)))) (q (q (q (w 0x258a0cdc05b0a9e 0x1204243807f06d2 0x1e7c0cb87d300ea 0x15640cd87c10ec2) (w 0x153c02d8b5506ea 0xa242278685038e 0x27ec32586ab092e 0xc3430985ef0976)) (q (w 0xda45634075838a 0x65c3e98481090e 0xc340cd87610f3e 0x289c4fb8a3c80ff) (w 0x1d741b481650456 0x1a1403f877f0f32 0x71403a85290a6a 0x8ac4fb87a680eb))) (q (q (w 0x15940c2823700d2 0x1fe0b2852b15a2 0x1f5440f80cb12a1 0x65e3bd819b00b6) (w 0x70c4fb85930f4d 0x1a7c3ea8b910456 0x20ec03f887d0a8a 0x5943dc8271032e)) (q (w 0x7cc03a879b0ef6 0xac05a80010a46 0x297c3ae407581a6 0x25f203fc66f0efe) (w 0x113c0d3882f0722 0x16041388a33010e 0x403f866f0ebe 0x1d405a802b0a46))))) (q (q (q (q (w 0x1d43378bfd03e6 0x121c495400183e6 0x1bd403481250902 0x1ed4115836913ee) (w 0x7cc3aa877702ca 0x1fa440e80b910ee 0x17bc395884b016a 0x252c3e840758002)) (q (w 0x1fe3aa8189061a 0x1fc43c866f0471 0x1fa43bb80750f2e 0xac0f980b50002) (w 0x25c45198a988003 0x174203ac4bb12ee 0x1c8203fc2eb0a9e 0x1f2c11589f71452))) (q (q (w 0x184c52087af1436 0xac25d834310c2 0x1dc40b2871f107e 0x42f781f30e9e) (w 0x43d781f300ea 0x21e2f7825e80eb 0x1d401581f30976 0xae00088610c26)) (q (w 0xd0c0158a1b111d 0x403a87910e9e 0x1ebc4bb8acc8057 0x7cc01584890976) (w 0xefa000c0010ee2 0x2a2403683890aae 0x1be41158a5d090e 0xc4418b87410e7a)))) (q (q (q (w 0x25ac0f980010e72 0x1bdc0f984bb0eb2 0x2f7a015c1010e96 0x18f203ac3431406) (w 0x15e43378643145e 0x40f9802b00ea 0x10fc22788328057 0x1d618882231212)) (q (w 0xc2c4ac84af0221 0xa6c11583cd1142 0x16ac1cf8715001e 0x94c28c856b03ce) (w 0x26f42df88e511d2 0x15f42a5840700b6 0xe3205ac2710352 0x1d8c5d1823700d2))) (q (q (w 0x6a413888db016a 0x1d438587a10afa 0xc44000854b0c8a 0x1d60f9802b062e) (w 0x243410480db1391 0x2a14406803f04d2 0x152c028805b11ca 0x184c04340b585ca)) (q (w 0x2e61758816810f 0x7a40f984bb010d 0x70c5c840d380ea 0x1fc47487ed0faa) (w 0x1fe138805b016a 0x1fb4172808d0ef5 0x1cc44128851112e 0x2e43ea408d8bde))))))))) (q (q (q (q (q (q (q (q (w 0x34c3dc807f011a 0xac00081f300ea 0x15b45518ae080eb 0x13a40bb85050af6) (w 0x183416a82d90dda 0x15243ae879301c6 0x2b9203fc29500a2 0x1fc3c1408d8bde)) (q (w 0x8ac4fb871680ff 0x2d63d8877302ca 0x10cc35783830935 0x154c2aa8649092e) (w 0x14c428940b98aca 0xeec1b3836b1042 0x28c416c81c30172 0x13c414a80e30c1a))) (q (q (w 0x1e2205cc5ef15ca 0x1e843b1822b05aa 0xc4430980b50172 0x283423a847b062e) (w 0x1fc02885491302 0x7cc0008075087e 0x14618b83110056 0xd2424b814512b1)) (q (w 0x17bc506847113f6 0x192c550898080ff 0x7cc25d8a410e22 0x184c2f7800109e2) (w 0x234506847b08ea 0x14403f408d8c26 0x2cec544405183e6 0xa5453c8c1b15c2)))) (q (q (q (w 0x11c418883170f06 0x1dfc0b28a0d010e 0xac0f984bb0eba 0x2c9c36f407f80ea) (w 0x20cc115816505aa 0x1b7a043c7a90ed6 0xa54043846314da 0x1f7453c822b05aa)) (q (w 0x113c3d4876b1066 0x7cc1888317087e 0x1fc04680510056 0x1fe52281f280a3) (w 0xddc3ea88b5123d 0x29043f689790c22 0x1dec03f85b30256 0x17bc01581f30976))) (q (q (w 0x1d43cd873110a2 0x1ee4000831d0e66 0x152436e405180a2 0x15e433781f880eb) (w 0x402881f300ff 0x21e5b8850480a3 0x236c046c3e312ad 0x15f40d48271046e)) (q (w 0x2d621684b30a96 0x2e614785cb1269 0xc03481b10be5 0x1b403188c481a7) (w 0x2fe2080c123023e 0x15bc16b412b8c56 0x6260e7818282ef 0x18fc6168bfd083d))))) (q (q (q (q (w 0x65e33786230c7a 0x66e572861310a1 0x71640a872311b9 0xaca0e3c1b70565) (w 0x34a0e7cc1f153e 0x210c0e242098b06 0x8e64e388a2838b 0x12d212fc43f0f99)) (q (w 0xad2144c13d08d2 0x121c43942c7951a 0x122c48e43858ef6 0x9e431e43898afe) (w 0x9e6311863f185a 0x18d2168c33705a1 0x136c2708637153a 0x22521c8c9c70b9a))) (q (q (w 0x13521f1c687060e 0xfde3348407095a 0x2f32208c56f1591 0xb220fc0930d12) (w 0x23d2026c04d034e 0x3437544218cc6 0x9a4138800b0006 0xc0c127866084d3)) (q (w 0x27c08f442d8672 0x9bc34c409f8246 0x108221bc093086e 0x64c5d844218c46) (w 0x11be0ce820288cf 0x10da24ac1d90a3d 0x15c40044437834e 0x17a42f28a008937)))) (q (q (q (w 0x206c420863c8947 0xd24078881e894b 0x5bc4b4805e81e3 0x14662a5820a896b) (w 0x147e0db81a306e1 0x24fa28ec1d70a39 0x74446145238a96 0x161c2ba80108aa7)) (q (w 0x1566301880a8aaf 0x187425e455f8a8a 0x4c409244bd811e 0x161606980690302) (w 0x1646372820d1841 0x164e10a86ad0465 0xc22d2c6710e39 0x181c16840318252))) (q (q (w 0x192c17883468253 0xb4630985ef13f6 0xc12178c28d1201 0x1a2420f865b027a) (w 0x11e2998046883f 0x48c17f81070fe5 0x167c5ee412380da 0x1c1c18687328a67)) (q (w 0x4b406b45b38e1e 0x128206bc2c1057a 0xaf61b1835b02da 0x172620c80dd0869) (w 0x1da22e5c4e5136d 0x49408f80690212 0x114c3fd45d18456 0x17441e745d58e86)))))) (q (q (q (q (q (w 0x8e64f882388ba3 0xbc22f2c0bf13a5 0x119c5c542f185be 0x275460d89268bd3) (w 0x8ac19b829514f2 0x15b42bd80088be7 0x18b431589488c33 0x193e22980508c37)) (q (w 0x18c2090c5910241 0xb9414b81d114b2 0x1d5c229885e8ca3 0x1a16028885e8cff) (w 0x1f22277c4ef10e1 0x1a3e1b1835d0656 0x87610f82430439 0x2522121c6050cb1))) (q (q (w 0x252230fc6210c3e 0x11fc4a446918ade 0x11c42b286e28d2f 0x15fc5f487788d33) (w 0x120c348469d8c3e 0x18fc31e8c2d0ef2 0x8c05646918d3a 0x1a76225885e8047)) (q (w 0x188c60944ef89de 0x2a6c34489368d4f 0x1cbc034806300da 0xa0c45a46af8f6e) (w 0x83408982328d6b 0x2d7235cc6e50b22 0x1b425087030c36 0x11ba30dc06300d2)))) (q (q (q (w 0x13c5ec446f83a2 0x52e190814a8d77 0x128215ec2ed0579 0x41c52d427f84fe) (w 0xd7413f83628d7b 0x1b8623386ca84ff 0x1b9e02d82ed0415 0x186e115872f0c35)) (q (w 0x18fa1a0c22b0681 0x21c45fb8a330d2e 0x19bc34846978d3a 0x187a348c69d10e2) (w 0x21c433986971466 0x186c092461f8d3a 0x1a5e1328bc88c37 0xce40f584370f31))) (q (q (w 0x1fac10d872f0622 0x3bc028887f0be6 0x1f4c34883f910be 0x494243834309de) (w 0x8ac4fb870300d2 0x1a74438867f02ca 0x21341a041eb8ef2 0x1edc35781eb0436)) (q (w 0x10de31487790cfe 0xa942e788090c6d 0xfe429b885f0be7 0x1f4c348887d0686) (w 0x10dc27782c310ee 0x27ac11342c38f32 0x9c4092834108e2 0xfe43db86af03d6))))) (q (q (q (q (w 0x18a43bc81650686 0x21c416184ef0fa6 0x1a4443e867f0d3a 0x7ac342887e83d7) (w 0xd0c1fc867f01de 0x7ae27787d30d22 0x7ac40181710c35 0x1edc34e88710cfe)) (q (w 0x217c0f582470ef2 0x200a161c4ef0fa6 0xb0c43e81eb0c3e 0x10ec47141eb8f6e) (w 0x34001800b002a 0x1c9404480810116 0x16ca161c70b0c1a 0x402884f10972))) (q (q (w 0xb7c3b486fd0e42 0xc00586f905c6 0x26e439b8295001a 0x1464dd803b007a) (w 0x2041a0c45311c5 0x1c2c028808b0112 0x25b43b440518586 0x1cdc006800b0006)) (q (w 0x11f2161c5ed032e 0x192c0ca849f0b1e 0xc343278a0d0c9a 0x1c942f687130e36) (w 0x1c1a0cac4bb0c26 0x1ccc0f58195055e 0x6544a68014832b 0xb243b482c30e66)))) (q (q (q (w 0x1c9402883110642 0xc005860b0c1a 0x26e439b8295001a 0x146385803b007a) (w 0x2040cac3411281 0xb0e006808b0112 0x12ec2d98a410dfd 0x3bc02f8b5305ca)) (q (w 0xbc31786130586 0x17bc18882290e36 0xa5416c83210ed2 0x1cdc006800b0006) (w 0xbe01d803d1372 0xc842f7819700bd 0x26e439b829505b2 0x340ca803b007a))) (q (q (w 0x1ccc040808b0112 0xbe3858051005e 0x1ca201ec5e30c7d 0x2c390844b032e) (w 0x1c3a028c00d0006 0x1cdc4fd831711e6 0x1be42188497095a 0x112c22987250e52)) (q (w 0xec0058721087e 0xfc01c800d0006 0x144399802f0bea 0x2e338863e8007) (w 0xbca006c4530e41 0xbe1af835d04f6 0xe62fa842100bd 0x16ea01dc1270691))))))) (q (q (q (q (q (q (w 0xa3c47c403f8ada 0xc9c314824280a3 0x226286860e8103 0x7aa045c53d03d5) (w 0x14341ce41959116 0x8a628685aa832f 0x7aa121c50d073d 0x167c0f542c389ca)) (q (w 0xd0628d81ea85b3 0x7aa1cec52103d5 0x14340f3439f8a4a 0xfe6286871483cf) (w 0x7aa21bc54303d5 0x182c0f5447d8a7e 0x12e62868550893f 0x7aa272c54703d5))) (q (q (w 0x15140f544ef8a82 0x148630481ea8a37 0x7aa292c60303d5 0x13b40f541d983b2) (w 0x14f62cc81ea89db 0x7aa29fc5a103d5 0x74c0f543998732 0x75e0eb81ea83a7)) (q (w 0x7aa0efc1df03d5 0x26940f541db83b6 0x150e4cc81ea8a83 0x7aa12bc25703d5) (w 0x29ac0f54545964a 0x154658e81ea8a8f 0x7aa2cccadd03d5 0x19e40f5459f9672)))) (q (q (q (w 0x16ae50481ea8b43 0x7aa2d9c91b03d5 0x2eb40f545ed939a 0x18265a081ea8c07) (w 0x7aa305c92903d5 0x2aa40f540d981b2 0x186e45981ea8c1f 0x7aa30fc6c103d5)) (q (w 0x295c0f5436986d2 0x79628681e48cf3 0x7aa33fc9e903d5 0xee40f5468593ca) (w 0x1a464f181ea8773 0x7aa34ec84f03d5 0x23c40f546af9242 0x107620e81ea8d83))) (q (q (w 0x7aa369c6d303d5 0x14340bd469b8d36 0xb3616681ea82f7 0x7aa022c50d0089) (w 0xa8c0f5450d8b8e 0x171e5f881ea8547 0x7aa0d5c1ab03d5 0x12540f546ed9326)) (q (w 0x15662ac81ea892b 0x7aa2afc55f03d5 0x14740f545cb8b96 0x7ae29981ea8a3b) (w 0x14ce2d1832f0cb9 0x191402f807f0001 0xd0c00687470bde 0x1c603887d880ff))))) (q (q (q (q (w 0xbfc17e86950125 0xfac11b8893041a 0x1a408381150d9e 0x45600183db07ca) (w 0x1282049c0030125 0xc26542ff8006 0x132e00184ea8943 0x162a275c0030ad5)) (q (w 0xc124456b8006 0x162e00186008493 0x1a02300c0030cf5 0xc344467b8006) (w 0xcfe001833e8d03 0x1a8a344c0030d19 0xc053468d8006 0x1a5600186a8814f))) (q (q (w 0x1ab21dfc003077d 0xc1b846a38006 0xf2e00183ca86e3 0xdca1e4c0030791) (w 0xc1b643738006 0x1aa600186ce86db 0x1b6a356c003152d 0xc2d046cf8006)) (q (w 0x1b6e0018b688b43 0x187a372c0030dc9 0xc5ed461f8006 0x1be6001878e8ddf) (w 0x1fca37fc0030f91 0xc33f47038006 0x1a76001869c8cff 0x2362382c00312d1)))) (q (q (q (w 0xc06147078006 0x1c2e0018a0e8187 0x2a236ac0030da9 0xc02b40a98006) (w 0x166001805880af 0x7f2080c0030201 0xc53841fd8006 0x1c4600187e08e1f)) (q (w 0x147a2c8c0030b21 0xc20f451f8006 0x164e0018592883f 0x12d2091c0030245) (w 0xc09044b58006 0x1ae600186b88243 0x9fa15ec0030579 0xc347427f8006))) (q (q (w 0xe0018b2c8d1f 0x3c108822b0275 0xa6c10b81888277 0x8ec04c80488313) (w 0x290c09689a10396 0x724141808f0582 0xee01d81348093 0x14b404cc0df0125)) (q (w 0x6ae17281aa826b 0x23c439896d135d 0xe1c0e980148397 0x148434285410b92) (w 0x216c21f88830b3e 0x37c1674217906a 0xd5617683550dfe 0x21cc0e586710ffd)))))) (q (q (q (q (q (w 0x63c2d2886e8397 0x15e40fc459f830a 0x120c5b689028b4b 0x228a342cbe90c86) (w 0xdf426e80c108b6 0x13e451d8903003e 0x15bc2bf84df09fe 0x211c3ba86850aca)) (q (w 0x216c2cf87271032 0x7a42d28ab110de 0x1dd21bec1cb10e6 0x1c1226ec27b173e) (w 0xca651a835b0652 0x1d4c1be84dd0f29 0xbfc182437d8396 0x137e229885a89bb))) (q (q (w 0x2124340437d86fa 0x15be16c84ff8cb2 0x21cc0e584bd0f59 0x18f22bfc77506fa) (w 0x146c27f44bd897a 0x15fc25e459f85b2 0x72e1be88730396 0x2f721bec5250b3d)) (q (w 0x1c1408144bd8c0e 0x13be277860a8aff 0x195a2cfc2e70ff1 0x15e42f6468585b2) (w 0x72e0e5890e8af3 0x1f9a389c3990b91 0x1ecc1a181cb0072 0x137c3a9403990e6)))) (q (q (q (w 0x2c1201cc0390397 0x188405d47158ce2 0x19c438a863f0c86 0x188601c87ff10e6) (w 0xca6194815b0ad5 0x120c48180bb16d9 0x19c431087750916 0xe643980390ffe)) (q (w 0x1aa411081070241 0x59c09240bb8d46 0x4863ba82ff00c6 0x2abc0d381b10379) (w 0x6ec17c8465002a 0x8ac03181210236 0xbfc0b383250646 0xb6432c41218eea))) (q (q (w 0xb0c2ac46218a4a 0xbb437845598116 0x1bc627483728c7f 0x216c22782170395) (w 0x1a7402d839a842f 0x168224ac2e5092a 0x5b433d45a182da 0x272a34ec6f906b6)) (q (w 0x74c2af416d82da 0x15d411a455f89da 0xa640bf4235842a 0x15d62a78bc682ff) (w 0x1f9a37cc0db1289 0x69c00a86f9143e 0xc343d981850332 0xd0c26f875300be))))) (q (q (q (q (w 0xaea38ac039011e 0x275400a852d00d2 0x1ecc11587c30d02 0x80402780148e33) (w 0xb0418881c313aa 0x8ac38c80cb103e 0x17c3d982830eea 0x1c541a184df0ea6)) (q (w 0x17f44324719811e 0x4a403c81ab0386 0x1c643f38295066e 0x9c438a8575106a) (w 0x137c3a9805f0f66 0x165a03cc08f0686 0x263418980b1111a 0x62c46582c10a22))) (q (q (w 0x136c50f82a7003a 0xa0c186808f0a52 0x275424e80148357 0x17c3d987750e22) (w 0x18bc04783430ea6 0x6ac2af81d70072 0x206439381c303f6 0x23c1a1805f0c8a)) (q (w 0x1e417287e70072 0x6ae26f875310de 0x16dc04987111229 0x89c102821b0576) (w 0x275400a804f00d2 0x9c40d587750456 0x23c1a1805f0f66 0xafa0d5c4df0ea6)))) (q (q (q (w 0x23c50f82a70076 0x6ac188803b8506 0xc3442388190e4e 0x1e417287e70072) (w 0x1ad426f875310de 0x21bc03c82e50fce 0x137c3a98039061a 0x1724251837080f3)) (q (w 0x3e40cb8885086a 0x1564102804f00b6 0x1d4c02f82710406 0x2fcc047834309be) (w 0x1e40d4854b0afa 0x1bc11841ab8f66 0x15400a822b0422 0x1eca037c7b3009e))) (q (q (w 0xfe410b41d7845e 0x1bc49982e503ae 0x15f426f875304e2 0x6a40d5854b11b6) (w 0x1be2037c7b300f2 0xfe411741d785ca 0x9c4037860f03ae 0xd0c26f875300be)) (q (w 0x1e42be81a9011e 0x52037c1ab0f66 0x1a044ea407993aa 0x1a7c3e741ab9156) (w 0x137c3a987b300de 0x27c265811e80df 0x160c2b889c0813f 0x7ee3d986b90b22)))))))) (q (q (q (q (q (q (q (w 0xe40fd80a710b5 0x1f3c3d987ff04da 0x1dd403787ff0b3e 0x7544d9890680df) (w 0x19ac34e41fb8e0a 0x240c1ed80ac8407 0x58413b806301f2 0x5ec53c80451836)) (q (w 0x18a419b80c30942 0x1ecc14a806f0c0e 0x17c0b18694808b 0xa022c7b3008a) (w 0x21d402f81f302c6 0x1dd442d87b30072 0x17c402240c38396 0x9d40b18a8a808b))) (q (q (w 0x1b5207cc7750f66 0x275400a80690436 0x21bc18881850456 0xc342648a43143e) (w 0x1143f380f90ffe 0x1dd401c87b30186 0x1bc3ca85f10396 0x41c1048902808b)) (q (w 0x1dbc60d8a77002a 0x18a43d9822b13aa 0x1ac453340f9851e 0x17c3d980f90d02) (w 0x4841ac405f8be2 0x17c13a816305d2 0x216c3d980450f9e 0x30a022c1cb0eea)))) (q (q (q (w 0x13f43e7808f0c02 0x17e0e5877502c6 0x1ac4074868100f1 0x2ac429d883500f3) (w 0x1ecc115806f0f2a 0x1ecc11580788187 0x1a410d884c80f3 0x1e41cd82d5002a)) (q (w 0x1e63d9822b0b56 0x1e4437818f0be5 0x1bc3ca830d0186 0x12c24e406f8072) (w 0x1c440dd80150362 0x3e419d83390d02 0x1ecc01c862f0456 0x7cc43a806f0f9e))) (q (q (w 0x216c022805f0ffe 0xd6a00ac1cb0eea 0x55c37286a90646 0x87c3514039968a) (w 0x17e1748ae2808b 0x24444bf83a3159d 0x1e6340866080df 0x2182061c6e10775)) (q (w 0xfc428740f988a6 0x12c426a412187da 0x171434b858b09d6 0x19a42be84070a92) (w 0x23c29881208397 0x85e229883e83e7 0x19a44ba84eb07ed 0xeac3b642bf880e))))) (q (q (q (q (w 0x20fc327830d10a2 0x23bc28086e68583 0x215416087f704f6 0x2d541d78243057e) (w 0xafe2a5805b080e 0x1eaa160c27b0c7d 0x1eaa1b8c05b11d2 0x1d2a1b8c37104e2)) (q (w 0xdc600a837108ae 0xafc10bc2170e95 0x14bc0e1882d06e2 0xfb404781210a2e) (w 0x7ce0f9878d07e2 0x7cc42585290241 0x23c32441f3811e 0x7cc2e683ef07e2))) (q (q (w 0x20b4227883e857f 0x1eac0e5821686e3 0x212c15f885506e2 0x20fa0e5c1f309b6) (w 0x72c00a81f38896 0x14841cc839c8397 0xe7619b85b2857f 0xaf6338827b0579)) (q (w 0x4c00880090d7d 0x198c3378a8e8747 0xfbe29e89948757 0x13742d180810511) (w 0x18a45e785dd02ce 0x5ac33586e50a66 0x19cc00a40818c02 0x5ae0b580148513)))) (q (q (q (w 0x521fbc66d0029 0x19bc00a44358cca 0x128e33a8014893b 0x52244c4890029) (w 0x59400a416982d2 0x132e334801482cb 0x521fec3fd0029 0x121c00a4485890a)) (q (w 0x10062008014890f 0x52261c4c30029 0x12a400a44ad895a 0x12ae25580148953) (w 0x52258c4b10029 0x12bc00a44c7898e 0x13162628014895f 0x52203c4070029))) (q (q (w 0x103400a44098812 0x5c60b88014881b 0x5223fc47f0029 0x129c00a44818902) (w 0x57e0af8014894f 0x520aec15d0029 0x5cc00a415982b2 0x5be0b7801482e7)) (q (w 0x5226bc4d70029 0x134400a44cd899a 0x134e269801489a3 0x52267c4cf0029) (w 0x12ec248401589aa 0x12de25d84b68923 0x123a246c4bb0919 0x12ec33b448f8976)))))) (q (q (q (q (q (w 0xeae33883aa8977 0x12d226ac54b12cd 0x19ac2994085810a 0xe263318388896b) (w 0x5b226fc2e10d1d 0x153c160416d85da 0xca617183288583 0x7320fdc2ed03f5)) (q (w 0xd0c0fe41cd806a 0xe1a1800283fb 0x24c2b5853f0b85 0x140623f83a289d7) (w 0xab416f84530e95 0x101c2e242ad851a 0x7cc24285008a1f 0x7cc5778afc8a03))) (q (q (w 0x18142568b2e8a2f 0x145c35385008a67 0x2152280c1f315de 0x103433d45178336) (w 0x136c2f881208b2f 0x17bc0cd459f8a52 0x68c35f45b38a02 0x16de280819a8347)) (q (w 0x2152090c4db0241 0x4822d9c5b30996 0x112c2d945c98a52 0x112c20445b3907e) (w 0x38404982c5075e 0x17ce1cc883f0cf2 0x24c1628409075d 0x17cc0f98601895e)))) (q (q (q (w 0x150416180d904a6 0x1d32129c47d0732 0x10fc42145f3835a 0x85c41f82530c7f) (w 0x94e2fa85b6842f 0xdc20d1c1b70345 0x101c1d441b7842e 0xea21b8c399042f)) (q (w 0xdc40e245b78732 0x1ec03b843f0896 0xedc1da83b300fa 0x9221b8c437107e) (w 0x135c2dd85c5095e 0x941ef83e1099a 0x10dc2038371075e 0x113c0e2882d0732))) (q (q (w 0x1ec03b843f0896 0xedc1da83b300fa 0x960db85b3107e 0x20fa07bc0f70561) (w 0x940e587c7055a 0x4cc07b80ea836f 0x3dc203801481ef 0x72c3e385b30832)) (q (w 0x6dc0a78431004a 0x10bc302851681ef 0x942f8850101ee 0x212c29b812081ef) (w 0x106437781a30f1a 0x66c42a8605085e 0x72c3e385f10a02 0x17244254121804a))))) (q (q (q (q (w 0x48407b41338346 0x1f1c2f8813281ef 0x92090c0250396 0x48415641338b3e) (w 0x940e587c7107e 0x5cc00a41219276 0x57c00a419b8812 0x10cc1d180eb07fa)) (q (w 0x196c2f086250c4e 0x1f7c2d9825310aa 0x38437f40eb8242 0x16c0b8810306c2) (w 0x3942d1809281c3 0x197407585e10866 0x94c42a86050cb6 0x72c3e382e701c2))) (q (q (w 0x66c09087df004a 0x14c45cc40e18b66 0x17c41f883ed01cb 0x19ec28b40eb804a) (w 0x66c075878d01c2 0x942f885b30a02 0x2070c1210fbe 0x940e587c70172)) (q (w 0x2e641f84530e96 0xe0c1d284930999 0xa442748b170a0e 0x82c12281e700ae) (w 0x14040d6854d11be 0x16c09080f70b66 0x114c3a5878d05d6 0x940e587c7107e)))) (q (q (q (w 0x3843fb80b910aa 0x1f7c0998b1901ca 0x1dc1f883ed0242 0xed41d9807d00f6) (w 0x15e01285f1076e 0x20fc02b844f1059 0x15c256851680af 0x9601285f10a02)) (q (w 0x18fa02bc15f0125 0x960f9883f004a 0x17aa03bc58b046d 0x133a03dc46b08da) (w 0x18c17f407d8956 0x174c15c85128173 0x3961948a3481c3 0x44009800900fd))) (q (q (w 0x3c0dc407f958a 0x944f040eb800a 0x486012868681ef 0x1a2a099c0250d95) (w 0x9436841a3804a 0x6de01283ba835b 0xc7a0dcc02515b1 0x945c741c5804a)) (q (w 0x10e01280428397 0x5220a8c02502a1 0x940a34149804a 0x79e0128390828f) (w 0x8e2018c0250061 0x941f141f3804a 0x12601280488473 0x30a01dc0250075))))))) (q (q (q (q (q (w 0x15cc3904025804a 0x45c0d88a728187 0x23ec409812b001a 0x926147880f0456) (w 0x94e3e5828f1209 0xfa148c5250d09 0x57c275403f8a7a 0x12da156c4a302e6)) (q (w 0x57403e42b188d2 0x76c00982c5137e 0x150430483af0706 0x180c29083990b6e) (w 0x26a20edc437080e 0x77c30042b982e2 0x38c2a083990862 0x193a0edc1db03bf))) (q (q (w 0x5e4387431f861a 0x158c1b480eb0653 0x285c4c5856d0c56 0x6e2075c2c30a7a) (w 0x8e21b8cb1f060e 0xd345c683190636 0x53601588ad029a 0x1dc43f1870b0f5d)) (q (w 0x8e640882d1062e 0xe46315862d101d 0x20c44e887fb0472 0x7a461f82c30a76) (w 0x186c3d742398a62 0xe9618683a38f96 0xe9411c814d0745 0x14c43fd871f1022)))) (q (q (q (w 0x1dc20a6c1e9187e 0x94c1d582399232 0x30fc0a683b390c2 0x11fc407414d83d2) (w 0x188c24e863b07de 0x1c3c1d380a2876b 0x127c2a280eb0dda 0x285c29e83170fc6)) (q (w 0x111c3a783471316 0x15b442c85bf04b2 0x21841d286030a7a 0x27440a68407076a) (w 0x149c161853b1062 0x1fec29881e9187e 0x24c35887708147 0xd240a287af00fa))) (q (q (w 0x203c44f85bf0a7e 0x11c44c085650146 0x21843fd83a5141a 0x27440a68407076a) (w 0x30fc161853b1062 0x1f6293853103d2 0x17ac185841b0651 0x127c14a862d00f6)) (q (w 0x1f418883170fc6 0x26042b285050a06 0x101c1da8861074a 0x203c3fd8527029a) (w 0x14ec41889d10146 0x14c40f48c3f0586 0x6e418383a280f7 0x1ec01582d1163e))))) (q (q (w 0x101c1da8861074a 0x20c416189d1029a 0x149c298853b187e 0x1fec38f881103d2) (w 0x11fc242807e80f7 0x121c240824880fb 0x18b4085809e8147 0xfa45f0836c813f)) (w 0x10042c1806d0b0a 0x3ae1158c1b101e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,125352848924696),(1,7121222423156741546037),(4,128657491853445),(5,139104999932097),(6,89070240825369),(8,128657491853459),(9,128657491853475),(10,1153043564357484640),(13,468400752277372933),(17,62870636617056572025176197),(18,2211045117289995720523604235010054),(21,83571407069208),(23,77378373754332715907547288),(24,3542058614219740479497),(28,1153027619828375709),(29,19949674379627129561587718),(30,140754468700339),(31,9445791439210440949862),(33,163424709797464981081071755273),(34,869292046472749213),(35,3800358068347996520473),(36,141574580498257781551788840026116446011396),(38,7231902892548143808645),(40,140200686035098),(41,1139539363417579677),(43,869290396399829088),(44,7416419875631530279070),(46,756688309946753156),(47,869294245495906437),(50,17046683745),(55,3800484182882397790244),(56,12214337590),(57,100067035119783),(58,140754468774089),(59,1062944630822387852),(60,9408965512754617893008),(61,864760954490617897),(62,9335106465118758625376),(63,9335106463470297022591),(64,17114341533),(66,1144002826306986102),(67,8707908163813707972808),(68,1144050109400924263),(69,15638241382),(70,13423386765),(71,974901),(72,16980476124),(73,11678236816),(76,824254399589310608),(79,120960977354909),(80,9445777926758532939921),(81,66799830034271998401216537),(83,53199119357137852752724021),(84,74357387420417842253996185),(85,1053962173263577112),(90,76170776145326282864304168),(91,8560226109437932511365),(92,869299743054078093),(93,990898032773275805),(97,6678523090535158267988),(98,9298023787845046935576),(100,207993875130454222513822023684),(102,12148121769),(105,8707678449441822711941),(106,12148088985),(107,688330328327437770552456183826),(108,8781695138458540515430),(112,35667149065308140458106903),(114,140750441865369),(115,118209782194323),(116,8449514104402369257605),(117,4746628598302431401310033036443732),(118,990904628702060689),(120,2398355985748178935833),(123,163424709612943488351884935172),(124,16912449561),(128,8117369128284167815292),(138,66800715568068329194348677),(144,1783450743219552262),(145,1130524466507784349),(148,1148519072331612326),(149,129204563058842),(153,1783483732595408962),(154,455617249233495442757501714565),(156,109963377287222),(157,1126019765556846755),(159,609122116668419432823647404168),(163,14610114065644726198278),(164,15089873537195483340806),(165,869295345208893593),(167,122060220711091),(168,19344510362924130062434310),(172,88521357631584),(174,88521357598816),(175,106113677910112),(178,88521223381088),(180,88521223315552),(181,106113677893728),(182,106114214731921),(183,88520954880096),(184,106113677860960),(185,106113677795424),(186,1245281),(187,1139541012484030620),(189,75566940379783134308384871),(190,1139536614974365860),(191,9076626847212990832787),(192,990887036314665093),(196,1017909734395904163),(200,3837377684775725506565),(202,6789226074625289551974),(203,13423403111),(205,9445732875370438467680),(209,1841997538375368710),(213,77077728656364053976031379),(214,1769972933713297474),(219,4021867644610805334082),(220,14610393299268996825094),(221,6420246148357993767059),(222,65893098789592479042961548),(223,4706083584322330994628697533776004),(224,137451906982042),(226,970583378695953333385852747782),(227,125906229543045),(229,119688268377361402070319164),(230,163424407381515613989675089924),(231,7084369478954398359704),(233,92919941062758),(235,1148518521636069523),(236,100616656707686),(237,574473397164594652662899458144),(238,207994783005572701383093846022),(239,574473397164594660909236666464),(240,819750800968704162),(241,117660629770304),(242,819752450236145767),(243,4612149943620537434172),(245,1153061708849668198),(249,20771337580030076295514711259330166788),(252,17181941996),(253,58337423097463289532391577),(254,58337054131051667529572405),(257,1148524020201029785),(259,8560118005452542083217),(260,7563980316871830511749),(265,1058471818326024355),(267,1044945627757707360),(269,87421711753356),(270,1053939631060721826),(273,968378385771602073),(275,8707655931444424056965),(276,1144045712696524903),(277,11611168925),(282,1058471818124624012),(284,17181941844),(287,15369412781),(289,14362927207),(291,995364242830393397),(293,130306759041148),(294,14698250387),(296,207993875831552096154192756740),(297,15368618036),(299,71938096822548198619160678),(303,117659824463924),(308,11879653534),(316,1153061159563403390),(319,140750441873568),(324,141304224292960),(328,1153061709118423142),(337,1139536611417333862),(340,16980418780),(342,8560226105037402456160),(344,1144036911503073377),(348,968380035038912608),(349,788225053888381068),(350,139101174309017),(351,8560307181928007909478),(352,905329639316308121),(353,15369789542),(354,905319193217540233),(355,1135008273315020924),(358,69217755442460957411967078),(359,855785096552431766),(360,38388006918186353922916412),(362,118208037331091),(363,128657491853468),(364,17114718310),(366,138554236698726),(376,118209782390937),(379,1139539363417530501),(383,12953575568),(384,12752076954),(387,982962172559717876276863901702),(398,15906676860),(399,572025877857574965),(414,9408668240540568248489),(415,140200551833744),(416,9076870068534930620518),(418,756693258285949060),(426,77680605177708426292412569),(427,1148538865957134493),(436,15772000358),(438,108312768168068),(439,109412279795844),(440,21104029897713728495949862903990132742),(441,124805442584708),(443,12282405017),(445,3837377668281373466665),(446,9445881521099062452326),(447,14362091604),(448,269896318663066720822047588356),(450,1135028615890567264),(452,140204712763549),(453,125358017413317),(454,112163609419908),(455,75565981117560605723795540),(456,16845996116),(459,179226167279687),(460,118210990497894),(461,14362935495),(462,140204712583270),(463,9076870065234516426854),(469,17249050677),(470,1139545960823275701),(473,15368945748),(476,9445881513400602271846),(478,9372081002112122069045),(479,112710814679172),(482,1135012669683114037),(483,1044961021390069893),(484,120407396073604),(485,129203489095812),(487,1135012670756855861),(488,783715956098834576),(490,12885696576),(494,495452590638030889),(501,7563957798874498990237),(505,1026930677746671685),(506,828755250437603461),(507,141304358510688),(508,100067035111527),(512,14027432032),(513,8449532113851935424645),(515,14027399264),(516,114912455172192),(518,14026940512),(519,172883715516359266756832274683508545830942),(520,139104127500388),(521,4501537032622934736915),(522,463904850170945558),(526,1139536613497962598),(527,9445881521099733614736),(528,17114833069),(529,106115020243113),(534,9408965512753543790767),(538,141304359002208),(539,15638012006),(542,101165270728728),(561,121510733267122),(563,119989614136321549866778630),(567,70126146975197199670255779),(574,128108474212454),(575,139103053766752),(576,121510732996704),(578,139103053652064),(579,121509793472608),(580,139103053258848),(582,1135028616763637857),(583,995415378107793505),(584,138553297436769),(586,77076917031147808721412198),(588,9076626847213192265872),(589,1067472972145860741),(590,17249050720),(591,16577388646),(592,1126000523767685264),(593,17248559200),(594,9445872513895579754580),(595,122610245099616),(596,140202699612256),(598,140202699579488),(599,122609976205408),(600,140202699120736),(601,1135006073687121981),(602,140202632290479),(603,1144036915529629793),(604,1049464070926041191),(605,1157564759123951713),(606,140754603065527),(608,140754468823260),(609,141302211256416),(610,122610378874976),(611,141302210764896),(612,454896551404675113),(613,17249067104),(615,999920077515260000),(616,1153043565162791008),(617,9445732885816805687392),(618,125907236135081),(619,1153042464845856864),(622,1126006021661343888),(623,1153027619761234080),(626,128106594902118),(630,15235047526),(631,1062975419295539302),(638,12953493657),(639,77380661420849021799203048),(646,9445872513899338203238),(647,9445795942808189010016),(652,8449437544858776797320),(653,15637749862),(654,77078097816448050262253670),(655,1031440325292630162),(656,16577650790),(657,9445764404414980137129),(658,17114783846),(661,486445391383535689),(662,55617007930405251917725829),(665,1153061708111732832),(668,1031423832014233746),(671,16040452198),(672,1031442525658071142),(673,9445881498006969516134),(675,9408902454660233035878),(680,1062975419631042662),(681,55617339989819574940057736),(683,1067479020399337619),(684,140203101831270),(685,1108007568553484435),(686,130307900031154),(687,140199075274854),(693,12953460894),(695,77380661420849021664952422),(697,99517749108869),(698,7416419876731041906841),(700,139103590187110),(703,7121271970451103596680),(709,11879686302),(712,869289846644121754),(713,8707921654817823629452),(714,1648378493627318318),(715,1148532816898154592),(716,1062975419899781222),(720,7121267469051036377190),(722,17181941989),(723,16980484314),(724,6383303118964600709204),(725,140203102093414),(730,140754468774061),(731,8560257638483816382566),(732,74355727132375418508853392),(739,1031433178601300070),(741,1062975417483559014),(744,623988277804180849714572795957),(746,12886147136),(754,32988905807891),(756,8052426128187346711626014378835974),(758,129757741351014),(761,1031425481885687955),(763,572024229798092847),(764,4685936913316762279977),(766,463926292795432998),(767,8191322703126977765417),(772,69218936178212807294337126),(773,1062977070777794662),(775,125905692598374),(780,130307497607301),(781,125906229502054),(783,1148528418851520614),(784,1153061709118160998),(792,9408663734191557648528),(797,1153060609606852828),(807,69824693149756),(808,77075773301490041740353689),(814,1153061708313116862),(815,62870636635070971071570060),(819,1148557008569901229),(830,14499438098204019703812),(831,8449433037409784873062),(832,17114325136),(833,160627567726412864958653021312499385942020),(836,12819243169),(838,106115691372688),(840,1153061708111528038),(841,16577446042),(842,869295345007591577),(844,130306959990909),(845,609136625364764877852272533606),(847,99517413531801),(848,3350807),(852,106114751766686),(853,563017030409297997),(854,14698307716),(855,9445804952204587901030),(856,905318643394617489),(857,824253850907336857),(858,90713736273973),(859,3219773),(860,8707732494287625265309),(861,70126146975193350909665413),(862,1139515171276054685),(864,1148547663123554406),(867,6789181034780523896965),(868,1126020316118007965),(870,1638425),(871,1153027619761332384),(873,76473007667795487293243494),(875,981896881704902803),(876,31435797935129352399659044),(877,1058471818124632210),(878,140754468798693),(879,900808995714924616),(881,69827377856604),(882,106114550341789),(883,70125113998057619821199513),(885,94568872820868),(888,125909316288644),(889,1144003375592931454),(890,1026909785281298532),(892,1148519072331407507),(894,89070912028804),(897,923333042776555660),(898,106114550341785),(899,67103463608376590943387805),(903,108312969625746),(904,95668317429913),(905,9076766468696171503718),(907,963859390498111574),(910,140754468774052),(912,89070240825428),(918,810737003167514676),(931,729666712316706840),(948,864780198695960640),(951,137451705639066),(964,819744202422255670),(979,1134996176338190460),(993,6789163013784072274065),(1005,1153060607593283648),(1030,70126146975197199200444552),(1031,128657491853396),(1041,1026913084486623269),(1043,1031423832416944274),(1045,70124486732196270763475077),(1058,1144053408405110880),(1062,1031419433027993733),(1065,100617462030489),(1067,17046683673),(1076,13422567508),(1091,140754468954238),(1092,4058752127206357917737),(1095,92919000891444),(1096,779210707002671249),(1097,8707723487088370475148),(1100,9335119974269178806296),(1101,9445602257235738886297),(1102,55617340003333672759754888),(1107,32989040254996),(1108,1126035161941237907),(1109,8707655931444088512657),(1110,436884902144081945),(1111,454896551270432809),(1112,8560118005452541993105),(1115,463904850171019305),(1116,1139541012483932224),(1117,1153027620231028896),(1118,1053962173263970376),(1119,105563317510208),(1120,4058752127205888016406),(1126,11543969877),(1127,1125997774787289235),(1128,35667370430758769427669033),(1129,1004372544080232558),(1130,1139531112986681484),(1131,12349513875),(1133,1044961020786090148),(1136,833265447134036008),(1141,11879653440),(1142,968374537212338308),(1147,125906430894243),(1149,981896880563921043),(1150,9076626847213796139158),(1151,12349530293),(1155,869295345141883030),(1160,56631627382820),(1161,70124191579785292424700040),(1163,828762947421708441),(1164,140754468184148),(1169,8560118012050081652872),(1170,531481937547378695),(1173,1053967671761666148),(1175,563017030879158357),(1176,137450900111423),(1177,1031425481348817032),(1180,140754468577437),(1181,122060220588179),(1182,140754468946149),(1185,382835108740366361),(1186,140200082071702),(1187,828762948495548566),(1191,16845357180),(1193,4353679326865300561939),(1194,137451705573539),(1197,125357748199465),(1198,137451235827885),(1199,140200686010538),(1200,1062977070777671843),(1201,1053962173935091798),(1207,68725651243059),(1209,3984965149811873849380),(1211,141304223498324),(1213,35738288791561),(1216,69827377856572),(1217,17114259626),(1218,59380540940324),(1219,17282012676567751256277840188261203974),(1220,9224480046622352752787),(1222,68726658211900),(1223,531485236149411907),(1224,9371936876480968237182),(1227,9445881521099734106305),(1230,1153052361323290800),(1231,70126147164348933305843845),(1233,64874877435911),(1235,7932928714643804045465),(1238,1139539909952176268),(1239,141304223744096),(1240,8707786537483153735837),(1242,138552827412565),(1251,68725584339004),(1255,125906229543085),(1256,125909249663177),(1258,140200484511891),(1260,17114833116),(1261,30240126844950),(1263,454893802491289620),(1267,8560118007651766509701),(1270,1482916),(1271,1148555908588691606),(1272,46733271146515),(1274,120409275211923),(1276,990887036314656913),(1277,572025880072405054),(1282,131403183644834),(1283,1108003719927218271),(1286,69827377725500),(1288,59380608049219),(1289,1153061705292841120),(1291,129208187396260),(1293,1135012664851275829),(1294,77379812740001846789742768),(1295,32989040255012),(1296,990911776400056467),(1297,860244157367992361),(1298,62870636594534725597626501),(1300,12148121733),(1307,1153049061915754607),(1308,17181941933),(1311,1153052360249286801),(1313,463904850171043881),(1320,69218936178207302151905319),(1321,101165808427031),(1322,2576128491667288936085706539925510),(1325,139100973056154),(1328,10470228053),(1329,109964048375872),(1330,13423018069),(1332,633883637500336694137533497496),(1338,13423181909),(1339,129205368406189),(1340,129205368447149),(1341,905324691513933977),(1342,999917328065290393),(1344,995408229403304106),(1345,14362542165),(1347,12148121763),(1353,120409476751517),(1354,7416383839136856023180),(1366,51083277811898762559676466),(1367,6494033130150792765585),(1370,8560320698774136848516),(1371,1153060607593128020),(1373,1139548708125474840),(1375,128657491853484),(1376,140754468700269),(1378,1053962173263904832),(1379,1053962173263806516),(1383,463926291654434857),(1384,463926292661215268),(1387,486445391383273513),(1392,1053962173263708200),(1393,101167217877125),(1396,292768063391211537),(1402,12953510069),(1405,100063477383175),(1406,17181941980),(1409,1139548708125802560),(1411,1153060607592955928),(1413,140754468700379),(1414,1135035763589218428),(1423,292766963879583761),(1429,572025878663045180),(1434,8707732492637753811089),(1435,563017030140862524),(1442,1153027619828375712),(1443,572024229194113079),(1444,3837386668332997222408),(1446,14499438109751106387972),(1454,137451705442451),(1457,212947450041573385342862540804),(1470,1067461420562292834),(1473,4612172464368527310916),(1481,1144042962843959422),(1491,106115020038291),(1495,139104999809181),(1497,3837377668281373466660),(1498,454917992216961065),(1502,531454995149824019),(1503,16845996156),(1513,864791745782644800),(1515,139100973080730),(1518,1153061708850118839),(1525,1107986675685253289),(1526,140754468823269),(1527,70125113998062017867710609),(1536,463901001746030614),(1538,4685936917165052977193),(1542,119988322805682997972582406),(1543,563005485268705340),(1544,9371972910221762240575),(1548,68916298890426031279243397),(1549,120409275383965),(1551,1507509),(1558,140754468946125),(1567,125355600715860),(1569,995401079154278453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7c4088a1b06e1 0x1f2a0a2c62f0ff6 0x203c0a2848701d6 0xa5418887711836) (w 0x3ae3fd83170fc6 0x5161eb8555036d 0x47c09281090b51 0x126c069414d8456)) (q (w 0x1c840c081310412 0xa3c04f814d1442 0x5cc17f414d8456 0x203a0dbcb4506b6) (w 0x18a425042498af6 0x1814256865a8617 0xdc62a7850e8653 0xe8e2c18571101d))) (q (q (w 0x1c821d2c0810ee1 0xba446b81c711ee 0x103400a43a7851e 0xede20383ae876b) (w 0x12921ddc8ad0901 0xf5e50d86230756 0x5d40b443df8686 0x8fc000811b01de)) (q (w 0x24c03183df0f96 0xcd419b833310c6 0x73e1a181ce8667 0x1a0403181610235) (w 0x73c077800110c6 0x73e199828f047e 0xd0c0e783d70f95 0x8ac06141cf8f5e)))) (q (q (q (w 0xa3c0e781090f5e 0x87c46787208667 0x8ac14782b30ae6 0xc4419983ba8567) (w 0xf5e18b80f08777 0x1c821efc6230c75 0x203a1f0c57313aa 0x218431e8c2d0aee)) (q (w 0x1c840d8823687c7 0xfa60a689d507ca 0x19c03bc3a300ed 0x854407820d0126) (w 0xc14234813d0606 0x1dc21f6c629051e 0x25541f6821f07d2 0x4f4106809300ce))) (q (q (w 0x11a41818215101e 0x87e314828f060a 0xfa639081090ee1 0x87a1f6c19f0362) (w 0xfb44f6421f8caa 0x218431183e287db 0x1dc4051814c87c7 0x27ec43143ef8002)) (q (w 0x1f8c2fd8311092e 0xfb402888630642 0xf8c22f8ab687e3 0x55c08d43e390c2) (w 0x22ea1fec4b70922 0x1441f383fd098a 0xc141c8862d0c5e 0xf8c1f883ed051e))))) (q (q (q (q (w 0x57c0b9809280a3 0xff60a6877087e3 0xb7c0ba405180a2 0x17bc4fd83170fc6) (w 0x2d1c3f1441b8ff6 0x2184431841b05a6 0x2f5c34986110c52 0xa3c0a08143060a)) (q (w 0xff20a0c7fb092e 0x170220dc4b708be 0x22443b844318b16 0x106c314876f0d02) (w 0x10ce1f680510282 0x18bc22f899d0919 0x10cc314876f0d12 0x5041f1841b043e))) (q (q (w 0x5061fe805107da 0xfba20dc5ef13f5 0xc143148863047e 0xfbe3fd828f0622) (w 0x5041f7841b10c5 0x125c1f6805107c6 0x203c51f868080a3 0x18a410f84a90ede)) (q (w 0xfb4095814100a2 0xeec3a74051851e 0xcec0d2869f00ee 0x18c0a683270ff6) (w 0x1c4444840778d02 0xad455782f505f2 0x584456874e8283 0x6c439081bb02d2)))) (q (q (q (w 0x8ac19980770282 0xcdc34083390622 0xc9c3fd833b0b16 0xf843b840778ee2) (w 0xa3c314807712aa 0xacc4ce880e80ef 0x175c14786c9029a 0x257453c82290ee2)) (q (w 0x1dc21480890bae 0xa3c16482ae8283 0x1dc21480890282 0x4bc02181ee8113) (w 0x301420a88b70bee 0x461f87910392 0x27b40c281b3034a 0xc5c51c88610c26))) (q (q (w 0x22442c860d0fc6 0x10e03b88631022 0x105c20c813b0185 0x32c1c984390bc2) (w 0x22dc20a885901c2 0x17bc14787e30bf2 0x1ee3c8834300f6 0x15a452a893b10b1)) (q (w 0x2174000898515d2 0x6c40d9819f0e42 0x163c03d89ed030a 0x1c7c408841b0c96) (w 0x184c3c885f70bde 0x39c221885880f7 0x1c8400080eb0ee2 0xd0c0d881b3033e)))))) (q (q (q (q (q (w 0xc4418b87e314f2 0x3343c8807b13da 0x1dc431804300a2 0x14651c88608087) (w 0x5d405140438086 0x43b880ef029a 0x10c03b88630c36 0x34c0dd87208087)) (q (w 0x1ae41af83250646 0x53423886330aca 0x218c13a86130456 0x10c3fd805100ee) (w 0x2e9c39040438ee2 0x12d402b801480a3 0x15e20384ad0336 0xa42021c0430f5d))) (q (q (w 0xf642dd40778952 0x36c166407b8a06 0x13243f140898cfe 0x286a051c0430f96) (w 0x18bc05180c3874a 0x28e02187cb10c6 0x28c43088870c79 0x26443dd40a38aca)) (q (w 0x38616a86f281a7 0xaaa073c2eb0be5 0x2e4a00fc021003e 0x46c17c810b07d6) (w 0xc8c37283250d52 0x8640382ff00c6 0x290a075c5710b25 0x59426b412f8622)))) (q (q (q (w 0x112c24e4141880e 0x2e4a0cdc86304f2 0x1a410a86f313ea 0x8ac4d88237045e) (w 0x42408a86f28367 0x1ae408d41158456 0x4545c94045808a 0x89402241158216)) (q (w 0xd0c01081150602 0xbfc13a81b28043 0x46a010c021166a 0x118422f87070172) (w 0x164401083e51726 0x1c0c5c94021822a 0x1b94089810b041a 0x844c885910262))) (q (q (w 0x1bcc03480ea8043 0x841e183cd11f6 0x43404940218456 0x2622022c29d09ba) (w 0x843be40b98526 0x10041c640218f76 0x44e12e8b4881d7 0x16d208ac3ab0db9)) (q (w 0xeac51c41318756 0x87e18b803a8367 0x1d92112c2670e09 0x101c2dd42678ba2) (w 0xa4e21f877084f3 0x1d92157c28915f9 0x101c26b42b384fe 0xb3620682fe8593))))) (q (q (q (q (w 0xafa17ccaad0409 0x6ea0e9c4ed03a6 0x1a0419c833b02c2 0x520ddc62916ba) (w 0xca215fc16f0812 0xcce25682bf067e 0xe96229893d0001 0x24a1ddc3371835)) (q (w 0xd620aec16f02ba 0x8041f0c0550d1a 0x806172835503f6 0xb940b6809901fd) (w 0x80407fc1d50e0a 0x137c11281fa82db 0x16c081416d82da 0x15434682ce83f7))) (q (q (w 0x7d60b682e503ea 0x80617289070afd 0xb043b984450ed5 0xb94082816301fe) (w 0x3fc071820081ff 0x7d407a83e081ff 0x5b407f81ff05ca 0x37c19a82ce81eb)) (q (w 0xb940e8846f04d2 0x416327883081ff 0x41405a83ab0e39 0x1f1407a87f503d2) (w 0xa64318883d01ce 0x15402780ff0dbe 0x2d40d487a8816b 0x2d449987a8816b)))) (q (q (q (w 0x14a441b82e50a4e 0x13c41540b58a5e 0x194413e863081cf 0xa5c31840ff852e) (w 0x5b6130889c820b 0x7d608689470125 0x75c042c08501f5 0x17c402a80db05ca)) (q (w 0xcd42ed82d281f7 0x251c0fa8093017a 0xa6407d80db05ca 0x3ee19a8092817b) (w 0x13c02a81050e2d 0x75e3278858820b 0x21b407784f10001 0x21aa0fac0f50ffa))) (q (q (w 0x1ff418687b10262 0x7d443381d703ff 0x1ff443688530f9a 0x9f435d40f581ea) (w 0xb9413e851883af 0x14b20fac1af009e 0x1aec4cf82450596 0x4d2100c5e705ca)) (q (w 0x152c100413585ca 0x7d407a86310ee6 0x80605e871683eb 0x7d61cd85c703ea) (w 0x7440ce8105027d 0xb940fa800f052e 0x2a209fc0f50c0e 0x181c02d80890486))))))) (q (q (q (q (q (q (w 0x39a054c13f01ea 0x1c5c17287b104e2 0x125209fc299052e 0x7d607a86310106) (w 0x1ec42a989e70401 0x18c4041805503ea 0x4fe07a82e5027e 0x4d207fc19901fd)) (q (w 0x1dcc0b68069009a 0xb9405e81050e2e 0x13607a80ff01ea 0x7dc0d3817f0e2d) (w 0x146c3d880ff009a 0x3d430382e5027e 0x5b44558134809b 0x15943b9827105ca))) (q (q (w 0x15d405a84db09ee 0x219c1728271032a 0x41402683750152 0x1c3c1b687b101ea) (w 0x3d417286f9009a 0xa5c0e88128809b 0x13607a82e5009a 0xe92054c7c30ec1)) (q (w 0x21205ac6230756 0x1544a280a9011e 0x88c19a8beb0126 0x23fc30682e501c6) (w 0x132042c04d05ca 0xb941fa40a98446 0x40a05ec04d01c6 0x29f207ac05502de)))) (q (q (q (w 0x24c0fd8143032e 0x7540ec80f50b72 0xb9405e88ed134e 0x2a4026860d01c6) (w 0x2a624e86dc809b 0x26205ec05b076d 0xcfc2f382cf0a3a 0x21421482e50c62)) (q (w 0x23f204cc1d9093e 0xe7a07ac2df051a 0x102c05b40ff8736 0x2f62a780bc816f) (w 0x16404980b7037d 0xd8202cc54f04d2 0x1ec205bc4a307e2 0x41621f873d0572))) (q (q (w 0x188209ac3ab0c79 0xddc466413f8996 0x132c19441438f3e 0x65627281d282db) (w 0x1eea0a1c1430f5d 0x4a609481978002 0xb94077829503b2 0x17f40e181288333)) (q (w 0x3bc14a87a30332 0x13c43bf808505ca 0xcf404180588253 0xa540a1829f0c62) (w 0x1ea402d84f105ca 0x21421482430252 0x7c1c040598efe 0x2ecc4b98285050e))))) (q (q (q (q (w 0x1640cb4199854a 0x16627880ef0f46 0x76427288b10931 0x4a43d48059093e) (w 0x1baa02cc77f05ca 0x154103880d035e 0x4a6172817f0932 0x65e3bf82e51161)) (q (w 0x3ee4a380fb059d 0x24c375819d0311 0x65c07d80df01b6 0xb9409485d9133e) (w 0x152c02c87b50efe 0x37e3bf80590f6a 0x1dfc02c854b0f69 0x1dfc222808481f7))) (q (q (w 0x1d61d580748253 0x1ea43d7864f079e 0x1ed40a187a30252 0x75c375412980b2) (w 0x4a43dd86f90c62 0x1ed406f81d101f6 0xa543bf82e500b2 0x37e46687ae80b3)) (q (w 0x24643af405980b2 0x8f41a340fb8756 0x132c2a141298482 0x65e314813e8313) (w 0xf3a0d7c3ab1231 0x11640cc40fb81f6 0x1c0422980fb037f 0x50c02c8537031e)))) (q (q (q (w 0x1c0407d898683a3 0x74e29b818f0f4a 0x1eec1e7843503d5 0x11240008bb3093e) (w 0xe840e983f315a2 0x1e8c29b818f09e2 0x74e0e8814300b2 0x190c2cd80531409)) (q (w 0xeec1d585a717ba 0xa540a183cf1306 0x109415540538c0e 0x1d7c3dd805306f6) (w 0x14dc0c784f10002 0x7440a180590f46 0x14c07d819880a7 0x14dc0c7870103a6))) (q (q (w 0x1eba029c14300b2 0x166c25e405988a6 0x12b44f7833281f7 0x10fc26587b101c6) (w 0xc3432787bb0896 0x113c3d480590e7a 0x1663d181430f5e 0x1d7c1c48483157d)) (q (w 0x1eec30384ff0b36 0x188c1d583df074a 0x152402c87b9063a 0x1e8c0a1844f0f52) (w 0x14e3d780530f6a 0x15aa02cc56b06bd 0x112c08240e382be 0x14e3d7805308a6)))))) (q (q (q (q (q (w 0x128c1ae80e306b5 0x416145841281c7 0x50e2fa853111a1 0x209a0afc25903e1) (w 0xa2c4a941d1851e 0x6400e81ee83a7 0x185430b81328033 0x75622787ae803b)) (q (w 0xac20ebc4a30f45 0x91c0a0413d827a 0x7de27e879e83eb 0x1cf20fdc2890c85) (w 0x7de3d7845303ee 0x1eba100c4530001 0xb54247420794ea 0xf0c3cf85390152))) (q (q (w 0x10fc3d88115079a 0x1ebc466854902fa 0x139c317831d0122 0x120c3af4115840e) (w 0x1d603a820682fb 0x37460285d9140d 0x1ec42cc89d10832 0x93418b8441157e)) (q (w 0x198c3bf86eb0f76 0x3544b081c70152 0x1d43cf85a5051e 0xc7408a82070a92) (w 0x233431780530f42 0x5f42d340758f5e 0x2a63118afd0c7a 0x1d400087bb0cc6)))) (q (q (q (w 0x1a0203ac7af08a6 0x45619480dd857e 0x1eec3d884cb0952 0x2334327843f0f52) (w 0x5f63d7862d089e 0x1d4259824d03a1 0x112c3d7417d82fa 0x14ca0bec17d03a3)) (q (w 0x71c37542238996 0x1d7c147896105aa 0x88c3dd864f0966 0x10fc3d881d10ada) (w 0x1ebc22787a90a92 0x29440f741c780ea 0x16c0c2877f0a62 0xec428585b70082))) (q (q (w 0x71c55f83830af6 0x14c3d08549080e 0x113c3d481d102fa 0x37c3d7843f0f62) (w 0x132c256811480a7 0x121c07640df8c52 0x15845028abf07a2 0x59460d86610606)) (q (w 0x12b421688cd0ebe 0x1814259828f0896 0x1eec314843f0f62 0x14c3d784530002) (w 0x132c15f407580ea 0x1eec25680750d02 0x112c3d480010f62 0x113c22988cd087e))))) (q (q (q (q (w 0x133a029c0530f5e 0x1ec203ac4d70ca6 0x1ebc55f843f0446 0x102403a8481090e) (w 0x1d7c34081d102d2 0x1ec203ac1d50f52 0x1d4314843f02da 0x1eba03ac1d10f5e)) (q (w 0x1d43dd80530c9e 0x1d61e685a680a7 0x14c3d186710151 0x74402981d68153) (w 0x1cf40fa81f681db 0x14c3d1844b08a6 0x1ebc05487b90ebe 0xbfc071405381da))) (q (q (w 0x14e02982068153 0x1f32076c1c313b5 0x125c26941158882 0x3ae20380ea82fb) (w 0x1df20e3c5250add 0x10dc2db41d18336 0x37432d41d5880e 0x75e19c830281bb)) (q (w 0x3a411581bb0e59 0x7be31784b30ec2 0x14a0dec58b0379 0x114c39f41f584ea) (w 0x81e314899683ef 0x14a111c6230a19 0x18a403c422591b6 0x8f60ae801480f3)))) (q (q (q (w 0x916586848905ad 0x91612284850709 0x9361df83c90919 0x2162130c1a900a5) (w 0x1d5213ac75108a6 0x441b7427d88a6 0x14a145c0130012 0x23ec3b441a18342)) (q (w 0x17441158481090e 0x1204122428d82ca 0x87e186821e852f 0x2ec2b286b9014d) (w 0x1b9a14cc247125e 0x8f20d4c54d0352 0x284029423d880e 0xac62be80528143))) (q (q (w 0x18d2066c0cd00a5 0xc6416842b9861a 0xa4215fc6130bee 0x14a160c4cb095a) (w 0x15ec03d42cb947e 0x1ce2167c08b00f7 0xb4624e8b070912 0xab620384370559)) (q (w 0x24e2169c02b0e85 0xc6639c8abb0ce2 0xc6461688990c79 0x120c39c43338ce2) (w 0x2e19983190016 0xc663a4844f0e9d 0x1d3a02bc4a300ae 0x234c2ff43339506)))))))) (q (q (q (q (q (q (q (w 0x15c3ad83358c26 0x2c3ac85f50666 0x273c029400b82ea 0xcce0e9868280af) (w 0x2c17a829f0879 0x14a005c1e9056e 0x2c39f81b38366 0xa6614c805285eb)) (q (w 0x2cdc39c80c5061a 0x74c064433d8eb2 0xcf43a741d38032 0x2c0a185cd0e7e) (w 0x128c01c433d85ea 0xbcc06280530e72 0xe639f82b703d2 0x6427181e70191))) (q (q (w 0x300415380b10286 0x1d1414181c90a62 0xe43ac873f0dee 0x2e19e800b05ea) (w 0xe6023801b16c5 0x2c1ee845310b9 0x101c2a483ae808f 0x5c04a805d0d9a)) (q (w 0x1b0c362867d0346 0xe411d8459072e 0xcc06784e30726 0x263c0a185151112) (w 0x7a42fa8bbd1182 0x2c02381c90a62 0x14c406888c08073 0x115c01c40478392)))) (q (q (q (w 0x1f42005c00b008e 0x2043bb40398366 0x57a023c87b1002 0x1044320405d8082) (w 0x116c23988610c46 0xaa4430408188e2 0x2040d6847910ba 0xe5c361836708e2)) (q (w 0x125c2ff88588103 0xf742708081097e 0x1154220844b0286 0x14c4089809b0292) (w 0xc5401b83130346 0x115422083970d8a 0x72429885f50a2a 0x222201bc5311112))) (q (q (w 0x112c42c40818a62 0x199c06140958882 0x1f2c43182a700a6 0x1a8406b80b10896) (w 0x115428a83970d8a 0x11042e9800b01de 0x19240e485311182 0x17d404a85ff092e)) (q (w 0x2c1d381430b9a 0x217422580370ff6 0x21ea01bc44b07ba 0x64024409587ba) (w 0x10c3e54019831e 0x26e2c080528093 0x1f14061c3950a29 0x26c0fc40c58f9a))))) (q (q (q (q (w 0xdc068c49d019f 0x21ac21f88608293 0x5043fa41498292 0x79a0afc2470eca) (w 0x22ea0d1c36b061a 0x2c0d1815f02e2 0x50c0e480c3006e 0x17d42988a430622)) (q (w 0x1742e241ad80a6 0x20c42038549075e 0xdc029857d035a 0x17d429881c90186) (w 0x201c0d1886280bb 0x14542e6842b0c92 0x128c2658c010286 0xdc0e485310bea))) (q (q (w 0x1740d6885c8347 0x1760a184db0346 0x68e20385490b89 0xa94453818d0665) (w 0x128c45d41ad8506 0x6b418687fd02e2 0x290c0a1831109c6 0x2c07781c90bea)) (q (w 0x1c8c0298815006e 0x1760a4824300ba 0x222418882e901c5 0x7e6298800b006e) (w 0x219a11dc23f00a5 0x1743e6823b07ba 0x7e421f87ca847f 0x79a0fcc23f00ba)))) (q (q (q (w 0x1f2c3eb814303de 0x1f040628081062e 0x72429885f50f7e 0x7e402e81490016) (w 0xb1407e40c58476 0x8340ae823d0962 0x18a402980cb0606 0x304426588c1051e)) (q (w 0xc443e888371002 0x7e4062808107ba 0xadc02e823f0186 0x2c0e485310bea) (w 0x2114048405d806e 0xd0c18683bd063a 0x5c425180588123 0x192443d8091100e))) (q (q (w 0x125c25684af035a 0x50c2ff85cd09c6 0xf7457d8311131e 0x14c42fa82b70102) (w 0x17421480ef0392 0x246141800b006e 0xa0c0d681870549 0x1f5c314816c8187)) (q (w 0x1740408311062e 0x128a062c091006e 0x173446940fd806e 0x1742fa81430bfe) (w 0x189c1ed8ac68293 0xca426880150c4a 0xc440a487d7095a 0x5c4048805d0102)))))) (q (q (q (q (q (w 0x1efc07e800b006e 0x2302048c091018a 0x7c402081030196 0x204188836104b2) (w 0xdc0b881c90a62 0x2e005809105d2 0x10604a823b0121 0x1f657e8bed00f9)) (q (w 0x200403e83351009 0x10404083dd062e 0xdc02e85f50016 0x10625685fe8017) (w 0x2e01b805d0016 0x10601b804100b9 0x1df202ec5ff00b9 0x131c261804101a6))) (q (q (w 0x50c2e68649006e 0x17400585f5092e 0xde0e888808017 0x54404b809d03e1) (w 0x1761fe80528083 0x8631780210779 0x277a03ec22d00a5 0x23c4d181c90032)) (q (w 0x83402940198506 0x2460fe80528103 0x14a04ac3d90c15 0x694029409784e6) (w 0x3161388052813b 0x14a065c26f00a5 0x6c402940fd836a 0x50e0cf80528207)))) (q (q (q (w 0x14a0a4c1a700a5 0x15c402941518b06 0x5b6449805282bb 0x14a0cfc23700a5) (w 0x162402941a5845e 0x6b62c38052834f 0x14a033c06700a5 0x8cc029406d80da)) (q (w 0x6d611880528363 0x14a0f7c26d00a5 0x1a402941f98422 0x7f610a805280d3) (w 0x14a106c26300a5 0x9dc029421184ca 0x8861108052842b 0x14a107c20f00a5))) (q (q (w 0x18c029406180c2 0x8b6491805280c7 0x14a117ca8700a5 0x26c40294231935a) (w 0x8de4fc80528467 0x14a11fca7900a5 0x29c02942438b16 0x98e34a8052814f)) (q (w 0x14a132ca8100a5 0x1b5c029426d8d66 0x9c645d805284df 0x14a139c6db00a5) (w 0x255402942778d8e 0x84e10980528553 0x14a125c24b00a5 0x8ac02942f5878e))))) (q (q (q (q (w 0xc7630780528457 0x14a194c6b100a5 0x604029433391f6 0x3a607480528303) (w 0x14a19ac84d00a5 0x82402942a38546 0xcf62b980528413 0x14a113c22700a5)) (q (w 0x4ac029433f871e 0x40608080528257 0x14a1a3c4d500a5 0x148c02942bb8576) (w 0xd862ab805286ab 0x14a1b3c55300a5 0x1abc02941238246 0xe0630d805286eb))) (q (q (w 0x14a001c00300a5 0x1b04029436986d2 0xe2653b8052870b 0x14a0d5c1ab00a5) (w 0x28a4029413b8276 0x17e02f8052871f 0x14a1c9cae300a5 0x8d402940bb8176)) (q (w 0xc2e1858052846b 0x14a098c13100a5 0x6ec02941b7836e 0xe561d180528377) (w 0x14a1d1c43100a5 0x39c029414d829a 0x6f60de805281cf 0x14a146c28d00a5)))) (q (q (q (w 0x108402941a98352 0x24006874680a7 0x9f442e400d8022 0xe96225872084fb) (w 0x8bc27e838f0ed1 0x41c121816c871f 0xa3c0958389022e 0xe9e2068680822f)) (q (w 0x322006c0130019 0xa1405981f3037e 0xa942b48365003e 0x24944c289110556) (w 0x14a4186898d09b6 0xf4c00e40b3811e 0x136c27b86390c6a 0x102c51b41bf8a52))) (q (q (w 0x3e607c875886cb 0xf221d8c0fd0e41 0x42c0dd822b0302 0xede202848c8303) (w 0x72e0e58c0f0039 0x5ce17f817304fd 0xeee1a1828300e1 0xf1e11f8c1b0019)) (q (w 0x16821e7c08b0a8d 0x6921e8c263052a 0x24bc2b281b1004e 0xf2401086130ee2) (w 0x18b408784b50552 0xc040b881f508d2 0x9e38280810646 0x175c220855b0ee5))))))) (q (q (q (q (q (q (w 0xa744af8303027a 0xc8c18080270222 0x5c4382815b0102 0x9c0018770804f) (w 0x44633880ce804f 0xc441908a430ec5 0x3bc01380c2827b 0x38a061c7670df6)) (q (w 0x30c39c82f3089a 0x17c43b182930392 0x1dec3ae813d053e 0x112c0b840c38222) (w 0x30c229873904c6 0x1dec0138b2a8187 0x4f4101877c827b 0x7bc088817105da))) (q (q (w 0x1dec0488a610186 0x1bf2061c0c30222 0x17c15a8143174e 0x4f653080c30ec2) (w 0x29820adc23b0eed 0x30c3b0813d05d2 0x80406f877c8187 0x56c229873909e2)) (q (w 0x30c3b2830d0ec2 0x1dac21f87730896 0x132c06e40df889e 0x12b4227876b0c52) (w 0x193c3be86050896 0x1ce421f877301be 0x376061876508a6 0x37e22983770e71)))) (q (q (q (w 0x21209ec3770ec1 0x3141b8415b887e 0x374029877a8363 0x30c3b2864f0efa) (w 0xc5c029877c8407 0x30c3b280dd0ef6 0x49c22581528647 0x1054229834b12f6)) (q (w 0x7c445b8b4d0d4a 0x6e0e485310036 0x1df435b81c50939 0x974029830f019e) (w 0x22dc2e7801b04b6 0x1d9c37d83231486 0x1d7410180dd0ef6 0x4f200dc0c30eca))) (q (q (w 0x6c3b187390366 0x6e06e877b08a6 0x1ce406a81b30ec1 0x6c06e877b08a6) (w 0x30b422f81768037 0x198c14889d90c7a 0x2982061c01b0c3a 0x33e3ae8765057a)) (q (w 0x3761d5809b06f9 0x6c27882010efa 0x1ce406a87610c46 0x33e06784530eba) (w 0x1d7406782a30eed 0xeac11140cf8036 0x6c14987730da6 0x1ddc06781e9056e))))) (q (q (q (q (w 0x2e428f8578819f 0x14840678761075a 0x1ddc16182930ee6 0x1d9205cc6230036) (w 0x30c3be82010222 0x1d8a05cc0b909e2 0x1d82061c0b901be 0x1df205ac0c3016a)) (q (w 0x1d8c00d80b5073a 0x39453040b58172 0x1d8c05a87650ce2 0xa8431b40b58172) (w 0x2e605a877b0b9e 0x2e2013c0270789 0xa941558bb3084e 0x208c2298739004e))) (q (q (w 0x7a405a877b0eee 0x30e0b882628173 0x193c3be84cb03d5 0x9c59b80c30eca) (w 0x127c2e780b50ef6 0x298400d82830ec6 0xa9401387388187 0x2d43bd80c31286)) (q (w 0x2cac0b880a68187 0xd0c0fa83cf0efa 0x1dec01382b10036 0x132c0e340cf816a) (w 0x1d94327844b0efa 0x2d43bd8027019e 0x37e158801b0116 0x30c0c282b10a09)))) (q (q (q (w 0x6c05c82c30116 0x101c26583b88173 0x18443278b370efa 0xac406780df0eca) (w 0x1dac2298739004e 0x2e429b853b0eee 0x2e605a877b0036 0xe8a061c01b0701)) (q (w 0xb5c25881510802 0x1884348865d0c4e 0xb5a067c4cb05b2 0xa4420f84a90596) (w 0xda416c85250996 0x1df4147844b0c52 0x1d94061801b0402 0x49e05c876101bf))) (q (q (w 0x4f639c84510ed5 0xde43be861f0ed5 0x6c3198b830c26 0x33a0a9c0b50ef6) (w 0x6c309877d064e 0x17020bbc0b50ef6 0x128c16c80cf0b2e 0xb342e041c583ea)) (q (w 0x128c188864b0b1a 0x7143be85ef02ee 0x14dc0fa81530aca 0x54e00d81270896) (w 0xd7c17482ad0279 0x6c0fa815301c6 0x112c25180b90ec2 0xab41af413d824e)))))) (q (q (q (q (q (w 0x128c00d844f0ed6 0x1a24159415383ea 0x27ea0bbc343069e 0xbfc3be840d02fa) (w 0x1b3c3b185f51426 0x1dec25181770622 0x5c45304177816a 0x4f4238815302ee)) (q (w 0x49c05c87610896 0x49c0618776824f 0x2a205cc0b90ec2 0x2a625185c3081a) (w 0x14fc3258311016d 0x2a42f786130b1a 0x1d7413d801b0a36 0x2a605a877b0172))) (q (q (w 0xfc429f808104ad 0xb9c3b0809106a2 0x1d7413d801b0152 0x112c05a877b0172) (w 0xb6433582068123 0x6c048877d0a4a 0x170a054c0df0123 0x31406782d9074e)) (q (w 0x193c225877d0996 0x1ce40548761004e 0x146c048876508a6 0x1dec00d80b90eba) (w 0x7bc0d4401b816a 0x24615885ec804f 0x1dc2054c61d01b9 0x19c0cf401b8036)))) (q (q (q (w 0x434049826f04d2 0xc0c1828081021e 0x2c7c07b4067853a 0xc4c0c3818d03a6) (w 0x287c0e4803b1802 0x2d629885f1114e 0x192c20d845d0289 0x38a05bc9810c26)) (q (w 0x1d6a05cc4a302e6 0x110443640c390ae 0xa3c19e83a505aa 0x114c3ad801b0456) (w 0x57408b40cf90c6 0x34c24384811726 0x6c229875b02ca 0x6a067c863019e))) (q (q (w 0x14dc1bd40d382d6 0x52c48b856a81bb 0x1d6c06fc2e30036 0x38e3f7880710ae) (w 0x10fc11580e110d9 0xcd2070c0e910c6 0x218a074c0690436 0x38407bc83d089e)) (q (w 0x7cc06440e18036 0x7c14282870ad2 0x263415582a509f2 0x63c5da85371766) (w 0x22041de80e110f6 0x6c41487350336 0x3bc06787d70686 0x6a00fc0c301c6))))) (q (q (q (q (w 0xb9453d80c982ca 0x38e3f7801f0f3a 0x13407184451079 0x30c3f7801f0f3a) (w 0x1d6c21d8084809b 0x1e74026886308a6 0x244a00fc7ef003e 0x31417c404d833a)) (q (w 0xa0c04782a5030a 0x594010805b0a9e 0x1f5c0e888810036 0x3dc032801f019e) (w 0x1324070887a80cb 0x1943ce8021003e 0x30c01b80cf0fae 0x2c0c45c863c803f))) (q (q (w 0x863ed848508fe 0x7a01bc4890281 0x101c0c4406580ee 0x30e229879080ef) (w 0x167438840cf8e76 0x3840ae856281c3 0x1c4410c85e30bce 0x38e0a482ba81c3)) (q (w 0x3de400830d10f1 0x7a071c06901c5 0x6f2086c0ef0002 0x24035810f8102) (w 0x1c440aa80e1051e 0x43a070c10d0302 0x1e4070811908be 0x1c4414785dd0b46)))) (q (q (q (w 0x1e6086815502c2 0x55403c80690669 0x1e60b1816507aa 0x1e2035c06b0805) (w 0x1f203cc71101c6 0x6f403ec2690292 0xbf4147821b01c3 0x1e4092811b08ca)) (q (w 0x310c402407980d2 0xa7439040e38f7e 0x29a086c29b00f2 0x2ee1a182470176) (w 0x43405d81b30f4d 0xa74147872d02c6 0xe9205dc29b00f2 0x43614e80790536))) (q (q (w 0x10fc38b84ad029d 0x1e4086872106de 0x1fa08cc29b053a 0xf243d38245055e) (w 0x1da2093c3bf0796 0x7c09380bb063e 0x1cb408687210232 0xa3c14d829d00f2)) (q (w 0x2ee17f827080f3 0xdc14b80fb0fd9 0x132c50f801b0282 0x6a01bc64f003e) (w 0x127426040fb8912 0xdbc05e410d81f6 0x24008800d15c2 0x91432140bd8026))))))))) (q (q (q (q (q (q (q (q (w 0x46604d849d0c5e 0x462093c1711135 0x80442e410d821a 0x56400d41199002) (w 0x43423f8b0a827b 0x5060b4801a821b 0x16f20a5c44f0f89 0x83c2b1414f8a7e)) (q (w 0x55618683d682a7 0x6a0acc1630035 0x120c00d4163852e 0x5a6240801a82cb) (w 0x6a0b5ca930035 0x110443541738532 0x5f60f187fa82ef 0xd1456284a7099d))) (q (q (w 0x7541d78383070e 0xda40be839903b6 0x7a4068840701c6 0xd3c1b2864a82fb) (w 0x6a0c0c31105fe 0x8543404187824a 0x14c44ad813f00ee 0xc408941898c52)) (q (w 0x48412e8197069a 0xc5418980c1181a 0xec1538a1f0622 0x114c225801f0312) (w 0x2074400811901ee 0xc631782830e56 0xc601880d30005 0x3061a1861302e5)))) (q (q (q (w 0x7a018c44b0061 0x144420740f7895a 0x192418d81cd08ba 0xafc0aa864b141a) (w 0x132c2c6801f0c26 0x3142a781b10b7e 0x63c22984471022 0x1b34203818b0326)) (q (w 0x13cc2b385690aca 0xc3404784f50bca 0x6fa061c18f0186 0xa9c05f89250bd2) (w 0x14a426d86350b9e 0x165205fc30d011e 0x3c43f241138252 0xb0409f8311066e))) (q (q (w 0xae43088613003e 0x115c05f830d088e 0x96403b801e817f 0x44c22e834d0c92) (w 0x7409980f30a52 0xa940cc896f0dd2 0xc342f285e90556 0x1c7c06185670ad2)) (q (w 0x115c22c86cd017e 0x114c4088453011e 0x23e265801e80ef 0x120424381170019) (w 0x1f2c077801b029a 0x2fc02b8000817f 0xa3c02484cb003e 0x11c402e40578f96))))) (q (q (q (q (w 0x1f2c02b85650c66 0x7c06888610c26 0x218202bc0490996 0x1763e5801b035e) (w 0xecc000845712ed 0x17602e88610086 0x306c19f8123101d 0xc4400d8295047e)) (q (w 0x204431b8471016e 0x13c402e86130bde 0x12ec02b40bf8056 0xc5c01d80578092) (w 0x1c7c1a180bf0fc6 0x17431786451022 0x30e1868252817f 0x174317864500ad))) (q (q (w 0x6e41a440578686 0xafc58f8307028e 0x17bc05b863681e3 0x8cc1e340b78c26) (w 0xac413080c5052a 0x1f8c07783110036 0x15c0788791043e 0x204402e80c3017e)) (q (w 0x30c27880b70e3e 0x15a05bc81100ba 0x2dc42e800100ee 0x41c104405780ba) (w 0x118c1828721091a 0x534314828f13aa 0xe540b6405d8456 0x85403181cf08ca)))) (q (q (q (w 0x1741888681115a 0x7c265801b029a 0x1243e5862f00ae 0x218203bc85d00ee) (w 0x15c00f807700a6 0x9dc1b3872080a7 0x2640bf808300aa 0x1de29282e503b2)) (q (w 0x1f2c0548a1b143d 0x146c105822d030a 0x1dc3f18343018a 0x65a041c057003e) (w 0x287c18884670396 0x2a44308a1b0076 0x7c408871f0686 0x2bc447809980ae))) (q (q (w 0x15c00f80770fc6 0x2dc2af8720816f 0x15c00f8083009e 0x81405880ec8107) (w 0x286c0278149114e 0x157c04c80a90e42 0x1f8c1a180c50a36 0x1f2c02b801f00ee)) (q (w 0x1d3c42e808305d6 0x2bc04c40a980a6 0x20c17587cb0152 0x15c00f80770fc6) (w 0x1de029874f10ba 0x15c00f81bb0035 0x266115801a8107 0x1a41138b7d0059)))))) (q (q (q (q (q (w 0x8ac390804f0292 0x136c04180c50036 0x14c3a780770a52 0xcdc11f407790ba) (w 0x276439080a305ee 0x21840dd822b0cc6 0x7c0c78ad70166 0x82460c408380ae)) (q (w 0x12c03481030652 0x17439086810676 0x198c3e581bb0456 0x20c024c0490996) (w 0x14c3a78057003e 0x17603b879110ba 0x20e15582510549 0x20c50d82f713b1))) (q (q (w 0x124390818f002e 0x1741b481bb0456 0x7c408871f0686 0x2174029874f00ae) (w 0x12600d80770f22 0x7a029c08103ad 0x1de02b805d8c52 0x7b40c2857b0bd9)) (q (w 0x2542df40838092 0x12412c82b10116 0x7c0e18558812b 0x254041804900ae) (w 0xb6400f40838a76 0x6a051c057012b 0x18e4407847106ae 0x21842b2856d0186)))) (q (q (q (w 0x22c20e839b010e 0x7c05180830b56 0x20c402482c300ae 0x20c18e87908107) (w 0x285c12440838092 0x203a051c47d0aa2 0x1c841b08599070a 0x28e05180fd0342)) (q (w 0x182c0d088a90e1d 0x149415880910146 0x1dc1618057003e 0x1de024808308fa) (w 0x6b403580a50465 0xc2c4ea880f0e42 0xcdc11586c90712 0x1ac4ea83b080d7))) (q (q (w 0x2d2035c3370456 0x124408871f0186 0x18a4035407780ee 0x15c00f801b052a) (w 0xfe40da406b8092 0xd0c50d86b48107 0x28e3e5806b0fc6 0x8ac0d582270e41)) (q (w 0x1e4405182b1018a 0x7c0d7886100ee 0x1ac3f1804900ae 0x12202bc01b0f96) (w 0x2892024c0570476 0x24c121810b076e 0x1c44034821b0236 0x1ae225804880af))))) (q (q (q (q (w 0x8dc04986810d79 0x15c092407780a6 0x14c3d3871100d2 0x1e400f894f0376) (w 0x11040ff40578456 0x193c07487a705aa 0xd0c11580570402 0x12422987590036)) (q (w 0x1de03c807680af 0xcc01a89db0e11 0xd61448b0a8067 0x382051c30d01f1) (w 0xccc08387a700d2 0xf0c1e681fd0256 0x1e4186822b053e 0x24a052c01b0146))) (q (q (w 0x2c34083806d021e 0x1e404f82370202 0x27c02b8296813f 0x28c00d830d053e) (w 0xf6c5864057814a 0x32c08d80ad0216 0x18c02a823702c2 0x1a4040807c80ab)) (q (w 0x42408387a70126 0x1ac14b409f8456 0x15c02a809f0202 0xc340518079014a) (w 0x4c400040558036 0x296c02bc681003e 0x6c03c805501de 0x7c5d7807e813f)))) (q (q (q (w 0x41c049805300ff 0x188c1a1809f0216 0x14e00d807900aa 0x1e402980570711) (w 0x14e07780550036 0x15202bc06b01a1 0x1ac244407993b2 0x6c02a8079013f)) (q (w 0x2354311834300fe 0x14c0b0806300aa 0x27c03b40798036 0xccc1398001003e) (w 0x235403c83c30462 0x14c03181610c46 0x602a801b01de 0x124229806b05a1))) (q (q (w 0x122000c0550002 0x12a400f405388a6 0x171c214839a80ab 0x3444024077810a) (w 0x1fe02487fa80f3 0x872042c64f0091 0x804024409f82f2 0x29629087128147)) (q (w 0x287a01ac47f0069 0x3141aa40a98002 0xfe045803e815f 0x192a058c29b0275) (w 0x11f40ef40b38c26 0x2de16182ce816b 0xf1205fc36b03cd 0x181c00f40c3851a))))))) (q (q (q (q (q (q (w 0x3a6302801e81c3 0x7a076c625003d 0x149400f40f18c4e 0x406335801e81e7) (w 0x7a087c337003d 0x168c00f41138b36 0x486196801e822f 0x7a091c327003d)) (q (w 0xcc400f4125865e 0x4c619d801e8253 0x7a099c339003d 0x12c400f413b87ee) (w 0x51e32e801e827f 0x7a0a4c659003d 0x195c00f414d8cb6 0x5563228228803f))) (q (q (w 0x6a084c1090035 0x42c00d4107820e 0x5b6245801a8217 0x6a036c06d0035) (w 0x59c00d416182c2 0x1a6034801a82cf 0x6a031c0630035 0x121c00d415782ae)) (q (w 0x47e08f801a82e7 0x6a08ec11d0035 0x45c0a4401b8236 0x5e60ae83a28237) (w 0x2b20bfc5df0305 0x30c15540ad80c6 0x4aa00bc017018e 0x4243b440c78212)))) (q (q (q (w 0x2c408583088257 0x43c0a4418383f2 0x134407b87fc8313 0x2b044b9418b887e) (w 0xf7c4008537031e 0xda4562418d8756 0x5960c6816502da 0xf5403f844f02bd)) (q (w 0x298a0b6c165100a 0xa7c045807f02fa 0x18dc21381dc82fb 0x14dc0c782ab1766) (w 0x1fc4386817d1002 0x5b4047861301de 0x17541ea8165100a 0x5b621b827882cb))) (q (q (w 0x1714269813d0485 0x636031818682fb 0x5fc0c141938126 0x1c14179417f83f2) (w 0x24a0cbc35b06be 0x53a09bc13702ce 0x48c0a4414f84d6 0x17404a810101e6)) (q (w 0x3b414583408333 0x66e07985df01e2 0x49609481250125 0x128c173827b036d) (w 0x441b9839e833b 0x6a6004828b0026 0x7a0c4c0e10311 0x51a00fc0f701d2))))) (q (q (q (q (w 0x542d7840d024a 0x216403f817101ee 0x1b34222844f0e9e 0x3b445e41ab811e) (w 0x5a445e41ad81e2 0x6ae0ae81ab07ca 0xa2c07b80e9085d 0x441b683a8835f)) (q (w 0x152430c828b0026 0x6ac20383e50ada 0xdb414582168363 0x2600980110012) (w 0x63c563843f0085 0x2b841f28565130a 0x24ac00484370a9e 0x6c40d5808f07ca))) (q (q (w 0x5744b1400982ba 0x260b483e50012 0x178407880ed035d 0x23c1f28009003e) (w 0x101c0478a1c8013 0x242d885ad0356 0x14c015400982d2 0x2634c80088023)) (q (w 0x92a015c1650f09 0x47a021c1690012 0xa543f440f18212 0xa7408484dc8357) (w 0x1a417f82a90f4e 0x20418141af80c6 0x6ce03481868363 0x6de04a81010291)))) (q (q (q (w 0xf941ed8023033d 0x7c1cd402380c2 0xa6c39640618682 0x1a8406b41b9853a) (w 0x35e36186c5169a 0xc120ddc151158d 0x35c1cb41bd820e 0x17409981b081af)) (q (w 0x17409881bc8363 0xb4011838a837b 0x42437a81030096 0x58400d8187152a) (w 0x6f4121809300c6 0x17414781b10306 0xb61a1811904fa 0x2002025c11302f1))) (q (q (w 0x41c04941038946 0x42400d417989ba 0x71603486f4837f 0xd7a0e3c06d030d) (w 0x6f42b5809302ce 0x6c20e5c28f0362 0x34c02c41cd851e 0x2c04a41cf820e)) (q (w 0x34c1af41d18b1a 0x20040fa84a303a7 0x17020eac457005a 0x7520ebc4d30012) (w 0x76601688010246 0xd3c1a982cd03ad 0x2cc2c6845706a2 0x754188864d092e)))))) (q (q (q (q (q (w 0x1fa42fa81d90c26 0xb44008c1f05b6 0xd8c094856a83ab 0x1d52094c15906ba) (w 0xb440081d509fa 0xb4088880083ab 0x532016c1d510f2 0xa6c0c141d58246)) (q (w 0xe601680388307 0x47417d810700b1 0x18ac495806d02e6 0x29a02cc0d30c5a) (w 0xc40d5411d869e 0x25c106879702f2 0x1f4408e835f03de 0x9fc01c8879005a))) (q (q (w 0x34c02c885d1002 0x103432f40599002 0xc43cb80cb023b 0x43c04987e900c6) (w 0xe443c81310266 0x1f4402987550192 0xd0c08c8049005a 0x1a4083807c8197)) (q (w 0x9bc0fe86f50602 0x1f60b481731256 0x47c0c381090389 0x8fc01887e882f3) (w 0x5cc03e892b0f2e 0x174154817902d2 0xe443c802d0fa2 0x12408c80cb0192)))) (q (q (q (w 0xc602987550686 0xc6018810300b2 0x6a024c1f90499 0x15ac08383010442) (w 0x12202cc15906b2 0x42424682650046 0x18c0c3801b0216 0xb406087d08093)) (q (w 0x2174023803910f2 0x992016c8010062 0x41c24680930102 0x1ab424640398216) (w 0x6c18283e700d2 0xb40358030808f 0x90c09f823c805b 0x4cc08d40318422))) (q (q (w 0x4c4049407d80ba 0x99c0b2408184aa 0x63c317824715a2 0x3243c287f500fe) (w 0x57c03f40cb805a 0x32e04780cb0742 0xad406d81430ed1 0xb7c07080f50726)) (q (w 0x4fc0e883a281eb 0x135c00a87d90086 0x23c531840701ea 0x32406587bf00fe) (w 0x6c40c940cb8f0a 0x6f404940f5837a 0x1740c14103839a 0x46e0c7814a8233))))) (q (q (q (q (w 0x254098c05d0311 0x7c0f080fe8267 0x1740c1807d09b2 0xde403784fb01e6) (w 0xadc04780a90f8a 0x3fe08d853703a2 0xaac06e842712dd 0x4ca06ec001054a)) (q (w 0x3743e287bd15a2 0xb407f811b011e 0x19416581a881ff 0x4c41b4810303c2) (w 0xa3c0e6805d0306 0x46e04a80f3011e 0x8542e24133930a 0x46c08184b9081a))) (q (q (w 0x50e2b2808f051e 0x4ce07f802d0266 0x12e420682150b85 0x23c147811b0206) (w 0x14ac08d415f83a2 0x50c016815f0fba 0x4cc0c282b505be 0x2b404940ff81fe)) (q (w 0x90c1d18117058a 0x135c00a8043027e 0x32404780ff080e 0x113c3c540ad8196) (w 0xe8a07fc0ad0197 0x5cc02180bd0226 0x5426b813f00aa 0x3fc021c08f080e)))) (q (q (q (w 0x2b603f80c9015a 0x8640289af0041 0x2f60c785370db1 0x218405e80371075) (w 0x84000818f01a2 0x46a010c02d015a 0xde068883b15a2 0xad416f815f0fd9)) (q (w 0x3440168037030a 0x58c09f804a806f 0xdc20384d7002a 0x1fc068808f0faa) (w 0x5605680c90042 0x2b400a80d10f35 0xa3c0c68102802b 0xde00a85d48043))) (q (q (w 0x4f40a081cd0125 0x7c54140218042 0x5cc00680ed0226 0x372006c08f02d2) (w 0x8439f404b831e 0xb4407c800d0096 0xb443ac400d88a6 0x12e0d880928043)) (q (w 0xb401b800d00fd 0x54067400d802a 0x1d4570400d801a 0x22fc064818a802b) (w 0xde03f862f01c6 0x27445f88e10569 0x3401b807f03d2 0x1d604a8374806f)))))))) (q (q (q (q (q (q (q (w 0xde03c808f006d 0x17400f80810299 0x72040c0f701d2 0x18e431a846708f6) (w 0x764f88a1112e6 0x1f9440a80250151 0x271c00e8569087e 0x401989f1131a)) (q (w 0x324031811c803b 0x6f40254025818a 0x24c083801a8097 0x17740dc807d00d2) (w 0x94064801d0096 0x19445e401d81aa 0x5740a882c9035a 0x14a429a80750012))) (q (q (w 0x56c4da80c9003a 0x10fc03f400980fe 0x26047800904ea 0x3dc040816f0769) (w 0x3401b8009011e 0x401d401d805a 0x5040218a64804b 0x1fc047808103d2)) (q (w 0x340168009003a 0x29a2004c0d1006e 0x48c0e5400d83ea 0xde02e81d4803b) (w 0x4ec01dc12304e1 0xf52004c00901a6 0x26004804380d6 0x724567810501ad)))) (q (q (q (w 0x584025406589b6 0x69c00a407581ea 0x12c14a8788802b 0x4640cf806300d2) (w 0x27614e80c68103 0x1f41af81370299 0x1f6080805d0246 0xd6c1b181670249)) (q (w 0xd7c0918008815b 0x404004815903ea 0x40400e40bd8012 0x2b40f7873a803b) (w 0x7d405340c78252 0x31e08080c6819f 0x12a01dc1010075 0x1f401785dd02ce))) (q (q (w 0x2aa017c1230202 0xc14181810b03fa 0x7bc170802e80fb 0x31c00480bd0e76) (w 0x1bc00c40c78012 0x6c200cc18f0a6e 0x7440cb81490bba 0x1740f4810103ea)) (q (w 0x8c0c3406f8246 0x25c0318167077e 0x704025807d0212 0x48402e8119052a) (w 0x7a400480bd05e6 0x7d40564023818e 0x8e00480230202 0x4c40fa80ef005d))))) (q (q (q (q (w 0x55c0b38093022e 0x8c00481010076 0x8c00e80088047 0xc14083856a8013) (w 0xbc43fe401d86be 0x12417f40238fb2 0xee1278154805f 0x218403f86710471)) (q (w 0xbc02c40638896 0xbb40fa862f02b2 0x112c3c8806300fe 0x47c034812a805f) (w 0x2efc0d74059830e 0x4c31580b080c7 0x24051807880fb 0x2b606887d4812f))) (q (q (w 0x52058c58d0745 0xd40fd803d0846 0x1e6a00ac0fb0512 0x2ea00ac015033a) (w 0x163424b81d7081a 0xd7c18880b313f6 0x5401ac1f50946 0x5600485ef01a6)) (q (w 0x2405180cd0f09 0x114c0104015802a 0x128c3cd81270043 0xd201ec0d103ea) (w 0xf401ac0d30bde 0x28c03c803d8012 0x114c16940b38012 0x29c063c0c9017b)))) (q (q (q (w 0xf43df878511d6 0x2405980150146 0xf60368062802b 0xb1a031c2890219) (w 0xf4174801b0212 0xb740b140a78faa 0x2a5441d8ad109ae 0xf405d818f081a)) (q (w 0x3440fa84a3014e 0x34c00a802d0042 0xd601a80088043 0xf604b80218042) (w 0x25e00480210179 0x192052c0a5071d 0x8c05284db0322 0x113c21f87f50ffa))) (q (q (w 0x1c343f885370f7e 0x184c04b80ef0146 0xb400485ef002a 0x7ca011c021007a) (w 0x99c00b88af050a 0x159c011818f048e 0x28c010870d0fe2 0x1aac31780970192)) (q (w 0x24309802d002a 0x42c03e4015807a 0x61c08f806d00b2 0x28c00a86e308e2) (w 0xf404b80c90042 0x1a41f440098012 0x218200ac187023e 0x2403f8063006a)))))) (q (q (q (q (q (w 0xe4200bc44b0013 0xe4023801b00da 0x6e0048049002e 0x54036810b0025) (w 0xbfc00d8187023e 0x240fa83690092 0x5c3a78159002e 0x17c11780508037)) (q (w 0x6a010c0170e9e 0x64017401b8222 0x5c3f180210f96 0x1d3c00d802d0012) (w 0x5c3a780df002e 0x6422b80088033 0x13c4004c01700fe 0x661c08008802f))) (q (q (w 0x2200dc23b0011 0x15340044021863a 0xb61c180088047 0x22017c0a10011) (w 0xac400440358a96 0xf627380088073 0x22023c50b0011 0xe1c00440498a12)) (q (w 0x17e2a4800880a3 0x22032c2250011 0x1b74004407d93a2 0x2861098008812f) (w 0x22051c2f50011 0x21c00440a5956a 0x29e1a38008810f 0x22057c0af0011)))) (q (q (q (w 0x22c00440b38b32 0x2ee2a080088117 0x22066c6090011 0xb0c00440d58aa2) (w 0x3762e5800881af 0x2206fc2350011 0xfc00440898112 0x5e00b8144807f)) (q (w 0x2205ac0b50011 0x684004407b80f6 0x2de05b800881d3 0x2207ac1a30011) (w 0x9c00440f989de 0x3ee1308008804f 0x2207ec0fd0011 0x244004404d809a))) (q (q (w 0x1de03b80088123 0x66a004c6f10011 0x25404581b7016e 0x2de24f81210202) (w 0x3fe0a8815d1619 0x35206ec0fb01b9 0x35c21b83990d36 0x22c04341018a42)) (q (w 0xd4c5f7408781ae 0x3ec0338045005e 0x3640ca824f0792 0x67c0d2808d0052) (w 0x146c07d81ef01f2 0x7d40d2402f81ae 0xe6405d869b00e6 0x67a022c0d7086e))))) (q (q (q (q (w 0x21a032c065011a 0x18b401780450782 0x3040bb402f8a42 0xbc022c11506fe) (w 0x374080402f8072 0x1b8c23b880e80cf 0x15940a8815d01fe 0x3a40df83be80e7)) (q (w 0x21c051806500da 0x19c0ac808b03ea 0xbc039804502ea 0x1161b68048805f) (w 0xbe021801b005d 0xeac04b40678222 0x1ac3df806d8116 0x66400c8067005e))) (q (q (w 0xb60168046805f 0x242017c02f0085 0x292033c0cd01d2 0x4042407381d2) (w 0x2540478060810b 0x66a030c0f301ae 0x35c04a808f00f6 0xe42e2406180c2)) (q (w 0x1ee251840703ea 0x2b1a043c437005e 0x133c048c16902e6 0x101c1b48b47092e) (w 0x1f540fb86130192 0x25e03f87bf0f7a 0x25c042806703c5 0x84017808700fe)))) (q (q (q (w 0x36251800c80cf 0x65a039c0d700e5 0xe40a785c5059a 0xbc04584a303ea) (w 0x52c03f40878042 0x38c0638266812f 0x1fc04b80850056 0x840178067010e)) (q (w 0x23c01c816c8043 0x22c0304067812a 0x58c123880e80c3 0xaa043c16902e6) (w 0x19c030402b84ce 0x86017802100c3 0xc02032c03900c9 0xfc0e781d3013e))) (q (q (w 0x2e425184070302 0x34400c8020807f 0x2cc5864021805e 0x11a017c0ff047e) (w 0xe42023c05101fa 0x35c251801d00fa 0x146190829501a6 0x184c21b803f01a9)) (q (w 0x15740dd403f8bde 0x5ac1908295007e 0xfe0698011019e 0xfc0b58321005d) (w 0xbe0ba802100a2 0x8fc4078087038d 0x1f2c0b5832101a6 0x840178a650022))))))) (q (q (q (q (w 0x2f403f401182ea 0x2dc008c011005f 0x4403080430042 0x441e880208023) (w 0x14605a825e807f 0x14403980f10e59 0x22c1b480910366 0x14603f80430192)) (q (w 0xae01583d50191 0x19e03b805b0111 0x14404280e30055 0x840088067007e) (w 0xfc02180608023 0x444008c0190022 0x1b402b87be8033 0x10a00cc0110032))) (q (q (w 0x344010801915ea 0x54401640118022 0x5200cc0fb0046 0xe4425f818308e2) (w 0xfec1ff80410c8e 0x4b42c685bf00de 0x30040e4800b0482 0x1f2c3c885311486)) (q (w 0x7d402f80710e3e 0x56407783430072 0x5641318011004e 0x5d427e81750896) (w 0x5402f807a802b 0x38402e817a802b 0xd403240218022 0x8e00a81ef01f6)))) (q (q (q (w 0x4a00ac01510d1 0x112c00a40138142 0x9e0118780802b 0x8c0e983210019) (w 0x7d400a84a301a6 0xae3668318801b 0x8c0b880030f21 0x18c01380230f36)) (q (w 0x2c2001c015001a 0x1a343258023881a 0xe425183110656 0x9e25181f503a6) (w 0xbfc19280230015 0x7d407281d30f7a 0x8e00884a30072 0x74c1dd8a2300e1))) (w 0xd0c25181f5004e 0x184c2f880230022 0x3400180150022 0x47))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362575925),(1,12953485352),(4,15234908292),(5,60480052191273),(6,12953485464),(8,102),(9,119860459077795),(10,1581153),(11,499959488263700546),(12,13758963881),(13,181),(14,9445858971761757274272),(15,9445858996502446194784),(16,855784545789853822),(17,106114952716413),(18,2435262985793991778310),(21,1638552),(23,12886147199),(24,9445638286581439643744),(25,12214247431),(26,1908905),(27,1153056759436812414),(28,237),(29,1076488965278654567),(30,1925347),(34,8707881106477520404612),(35,129757942980741),(36,129757540286628),(37,11946557566),(38,8560081979954259320968),(41,532505),(42,122610244370528),(44,990897482010722368),(46,2056318),(47,1908937),(49,16980123744),(52,1155205),(53,794689),(58,120958225686654),(60,105561438552128),(63,1572948),(64,8707655926495077974070),(65,71333338764831306229579879),(66,8523358261),(70,13423386765),(71,17248010336),(72,1053963820919947316),(73,11678236816),(76,163),(77,2072813),(78,1925267),(83,1605801),(84,35737819324452),(85,1053962173263577112),(86,98964368785460),(87,17181573289),(95,563006584914616380),(97,623979813884471375236333805621),(98,1450153),(100,10805780576),(101,109962437763112),(104,2072672),(111,15771926668),(113,1135028615018610752),(114,140750441865369),(115,8560118009301034016901),(116,1351843),(117,114912186630240),(118,16846250110),(122,1153051260469248096),(123,122609975935072),(125,1384613),(126,1351813),(132,1269907),(135,12819292286),(137,16040943742),(140,1335422),(143,14765260954),(145,12953575550),(151,860244157368016937),(154,139105000063029),(156,109963377287222),(157,141300197212256),(159,122606217838688),(163,1153052361390276734),(169,9224444023324234498223),(170,1076488965479981159),(180,14832853088),(184,106113677860960),(185,14832738400),(190,77379960363496232195850336),(191,97867676287139),(210,129754184630436),(214,1130515670078832712),(217,14765260933),(218,1062946280492531852),(220,98968060067892),(232,131400095686697),(233,1153027620231053408),(242,819752450236145767),(250,1581233),(252,1400995),(266,1450129),(289,1450142),(310,100616656674969),(438,108312768168068),(454,112163609419908),(465,1153052362329948318),(512,14027432032),(515,14027399264),(518,14026940512),(593,17248559200),(693,12953460894),(746,12886147136),(918,810737003167514676),(948,864780198695960640),(964,819744202422255670),(979,1134996176338190460),(1118,1053962173263970376),(1176,137450900111423),(1201,1053962173935091798),(1207,68725651243059),(1216,69827377856572),(1286,69827377725500),(1313,463904850171043881),(1321,101165808427031),(1513,864791745782644800),(1536,463901001746030614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x3940e9812f0fd9 0x128c0fa801100c6 0xc0068023015a 0xf40a94003802a) (w 0x54a011c1ad117a 0x11144b1803d01da 0x103420080930046 0x3dc09f80390746)) (q (w 0x2c2c6814700aa 0x177401b400b8022 0x74c2b5801d027e 0x48c0b8813b00ba) (w 0x6c00a800d0006 0x3604d81348007 0x175200ac003005d 0x4fc121401d8006))) (q (q (w 0x17c20380f502fa 0x2aa011c08f0072 0x16ec0b481730226 0xe4203802300be) (w 0x14c0158015011e 0x1fa00ac01d00d6 0x8e225801d8006 0x13c01480830409)) (q (w 0x9e00a801101f6 0xe340aa805b0099 0x4400a83c1079a 0x6d41e1803a8053) (w 0xae008808d071a 0xa401580190025 0x3ac05785bf011e 0x29c011802706da)))) (q (q (q (w 0xe401a80fb018a 0x38c06480588027 0x6600a80030046 0x1a40d980df0121) (w 0x21439680278192 0xa600a80230032 0x11a015c0090089 0x32c016c03900be)) (q (w 0x17400f402f803a 0x23c3e284450f9a 0xc44521801f83a2 0x4e4008808f0016) (w 0xac016802f0017 0x4c01180390052 0x2a43964029803a 0x61407e87690f12))) (q (q (w 0x294a014c0030052 0x1e143ec8c010192 0x4400a82ef0f7e 0x7940d2402b8006) (w 0x2140dc81f902fe 0x1c01180390056 0xa408c801101d2 0x343df40078026)) (q (w 0x3631180d100d6 0xdb2003c003000e 0x29c172826d01ce 0x4e00a8035018a) (w 0xa600a80c90365 0x5c28881c302fd 0x28344c08475017e 0xc07487f10be2))))) (q (q (q (w 0x2f4c03a801d0022 0x14c401487690186 0x38c3df80790f0a 0x4400380130046) (w 0x122008c0150006 0x261b680090072 0xa044b7847100e9 0x40048185054a)) (q (w 0x443d3872d010a 0x2140134001802a 0x12a004c01501fa 0xe414a8081042a) (w 0x407e8009056e 0x600880070046 0x23c01c803101e9 0x2640004007802a))) (q (q (w 0x62000c003001a 0x47a004c001001e 0x42404e80c90122 0x2ba007c015010a) (w 0x1e02008c0a701d6 0x4e03587bd003e 0xa7402e81091261 0x2c3c18787004a)) (q (w 0x23c00880130066 0x1ac0078007000a 0x1e00e80010012 0x4406d810f0041) (w 0x3c00a8005011e 0x1c004806b0002 0xd8003001a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h22 h28 h44 h56 h58 h60 h64 h74 h93 h94 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4073,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1017,(R u120 Z2051 120),(R u57 Z3015 57)⟩,⟨⟨(R u71 Z319 71),Z4167,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1235,Z2359,Z3322⟩,⟨(R (R Z596 u74 74) u108 108),(R (R u93 Z1494 93) u94 94),Z2586,(R Z3901 u22 22)⟩,⟨(R u65 Z853 65),Z1734,(R u120 Z2794 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4093,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1105,Z2126,(R u121 Z3137 121)⟩,⟨(R u71 Z364 71),Z1294,Z2398,Z3430⟩,⟨(R Z702 u94 94),(R u93 Z1580 93),Z2644,(R Z3922 u106 106)⟩,⟨Z897,Z1818,(R u120 Z2839 120),(R Z4000 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z4115 u106 106),Z141,Z141⟩,(R u7 Z1149 7),(R u60 (R u44 Z2229 44) 60),(R (R Z3209 u94 94) u122 122)⟩,⟨Z450,(R (R Z1365 u28 28) u155 155),Z2463,Z3632⟩,⟨(R u71 Z749 71),Z1604,Z2677,Z3943⟩,⟨Z916,(R u101 Z1891 101),(R u120 Z2909 120),Z4020⟩⟩,⟨⟨⟨Z285,(R Z4138 u106 106),Z285,Z285⟩,Z1209,(R u101 Z2307 101),Z3263⟩,⟨Z526,Z1425,(R u57 Z2499 57),Z3757⟩,⟨Z795,Z1657,(R u101 Z2742 101),(R Z3962 u14 14)⟩,⟨Z964,(R u101 Z1937 101),(R u121 Z2940 121),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4080,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1021,Z2055,(R u121 Z3039 121)⟩,⟨(R u71 Z327 71),(R u57 Z1250 57),Z2371,Z3327⟩,⟨(R u93 Z631 93),(R (R u93 Z1498 93) u94 94),(R Z2592 u122 122),Z3905⟩,⟨Z868,Z1757,Z2799,Z3986⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4101,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1112,Z2170,(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z369 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2411,Z3488⟩,⟨(R u7 Z713 7),Z1584,(R u60 Z2649 60),Z3926⟩,⟨Z903,(R Z1865 u108 108),Z2850,(R Z4005 u22 22)⟩⟩,⟨⟨⟨Z163,Z4119,Z163,Z163⟩,(R u71 Z1165 71),(R u44 Z2234 44),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z462 u14 14),Z1374,Z2475,Z3663⟩,⟨Z768,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2685 120),Z3948⟩,⟨Z926,(R u101 Z1898 101),(R u57 Z2920 57),Z4024⟩⟩,⟨⟨⟨Z290,Z4142,Z290,Z290⟩,(R u120 Z1215 120),(R u101 Z2317 101),(R u120 Z3298 120)⟩,⟨Z538,Z1432,(R u121 Z2523 121),Z3821⟩,⟨Z799,(R u37 (R u1 Z1677 1) 37),Z2770,(R Z3967 u14 14)⟩,⟨Z970,Z1957,(R u121 Z2944 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4085 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1054 93),(R u57 Z2067 57),Z3105⟩,⟨(R u71 Z332 71),(R u121 Z1270 121),(R Z2378 u106 106),Z3384⟩,⟨(R Z647 u69 69),Z1553,(R Z2616 u179 179),Z3911⟩,⟨Z880,(R Z1763 u106 106),Z2821,(R Z3990 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4105 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1125,(R Z2218 u108 108),Z3178⟩,⟨(R u1 Z389 1),(R (R Z1338 u74 74) u122 122),Z2418,Z3548⟩,⟨(R u71 Z733 71),Z1589,(R u60 Z2656 60),Z3935⟩,⟨Z907,(R Z1870 u108 108),(R u120 Z2889 120),(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z182,Z4128,Z182,Z182⟩,(R u71 Z1172 71),(R u44 Z2238 44),(R (R Z3236 u64 64) u191 191)⟩,⟨Z503,Z1389,(R Z2484 u108 108),Z3703⟩,⟨(R Z779 u14 14),Z1638,(R Z2697 u124 124),Z3952⟩,⟨Z945,Z1905,(R u57 Z2926 57),Z4028⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4148,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1221 120),Z2329,(R u120 Z3305 120)⟩,⟨(R u44 Z553 44),(R Z1443 u124 124),Z2541,Z3854⟩,⟨Z803,(R u101 (R u65 Z1703 65) 101),(R u120 Z2783 120),(R (R Z3971 u14 14) u106 106)⟩,⟨(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3001 57) 60),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1064 93),(R u121 Z2106 121),(R u57 Z3116 57)⟩,⟨(R u7 Z340 7),(R u121 Z1277 121),Z2385,Z3390⟩,⟨Z693,Z1562,Z2639,Z3918⟩,⟨Z891,Z1799,(R u120 Z2833 120),Z3994⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4109,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),Z2222,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z428 65),Z1355,Z2434,Z3601⟩,⟨(R u71 Z742 71),(R u93 Z1594 93),Z2663,(R Z3939 u14 14)⟩,⟨Z911,(R u37 Z1885 37),(R u120 Z2903 120),(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z186,(R Z4132 u106 106),Z186,Z186⟩,Z1182,(R u60 (R u44 Z2243 44) 60),Z3259⟩,⟨Z520,Z1393,Z2488,Z3752⟩,⟨Z788,(R Z1653 u94 94),(R u37 Z2712 37),Z3958⟩,⟨Z952,(R u101 Z1932 101),(R u121 Z2936 121),Z4035⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4156,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1225,Z2343,Z3317⟩,⟨Z580,(R u93 Z1487 93),(R (R Z2563 u58 58) u178 178),Z3896⟩,⟨(R u65 Z843 65),Z1726,(R u120 Z2790 120),(R Z3975 u14 14)⟩,⟨Z1001,(R u101 (R u71 Z2000 71) 101),(R u57 Z3011 57),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4074,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,Z2052,(R u121 Z3036 121)⟩,⟨(R u71 Z320 71),(R u57 Z1239 57),Z2365,Z3323⟩,⟨(R Z597 u108 108),(R (R u93 Z1495 93) u94 94),(R Z2588 u122 122),(R Z3902 u22 22)⟩,⟨Z859,Z1750,(R u120 Z2795 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4094,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1106,(R u44 Z2128 44),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u71 Z365 71),Z1305,Z2401,Z3469⟩,⟨(R (R Z703 u74 74) u94 94),(R u93 Z1581 93),Z2645,Z3923⟩,⟨Z899,Z1822,(R u120 Z2841 120),(R Z4002 u22 22)⟩⟩,⟨⟨⟨Z155,Z4116,Z155,Z155⟩,(R u71 Z1158 71),(R u44 Z2230 44),(R (R Z3210 u94 94) u122 122)⟩,⟨Z454,(R (R Z1366 u28 28) u155 155),Z2464,Z3644⟩,⟨(R u71 Z751 71),Z1606,(R u120 Z2679 120),Z3945⟩,⟨Z917,(R u101 Z1892 101),(R u120 Z2910 120),Z4021⟩⟩,⟨⟨⟨Z287,(R Z4139 u106 106),Z287,Z287⟩,Z1210,(R u101 Z2310 101),(R u120 Z3292 120)⟩,⟨Z529,Z1426,(R u57 Z2503 57),Z3810⟩,⟨Z796,(R Z1658 u94 94),Z2748,(R Z3963 u14 14)⟩,⟨Z966,(R u101 Z1938 101),(R u121 Z2941 121),(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4082,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1022,(R u120 Z2056 120),(R u121 Z3040 121)⟩,⟨(R u71 Z328 71),(R u57 Z1251 57),Z2375,Z3328⟩,⟨(R u93 Z635 93),(R u93 Z1499 93),(R Z2593 u122 122),Z3906⟩,⟨Z873,(R Z1759 u106 106),Z2804,Z3987⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4102,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1121,Z2188,(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z370 71),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2412,Z3500⟩,⟨(R u7 Z714 7),Z1585,Z2650,Z3927⟩,⟨Z904,Z1867,Z2858,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z178,Z4120,Z178,Z178⟩,(R u71 Z1167 71),(R u60 (R u44 Z2235 44) 60),(R (R Z3233 u64 64) u191 191)⟩,⟨Z493,Z1381,Z2477,Z3665⟩,⟨Z775,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2686 120),Z3949⟩,⟨Z932,(R u101 Z1899 101),(R u57 Z2922 57),(R Z4025 u106 106)⟩⟩,⟨⟨⟨Z291,Z4145,Z291,Z291⟩,(R u120 Z1217 120),(R u101 Z2320 101),(R u120 Z3299 120)⟩,⟨Z540,Z1434,(R u121 Z2525 121),Z3822⟩,⟨Z800,(R u37 (R u1 Z1678 1) 37),(R (R Z2776 u22 22) u56 56),(R Z3968 u14 14)⟩,⟨Z971,Z1958,(R (R u121 Z2945 121) u122 122),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4086 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1056,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1271 121),(R Z2380 u106 106),Z3385⟩,⟨Z680,Z1558,(R Z2618 u179 179),Z3913⟩,⟨Z884,Z1765,Z2824,Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4106,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1126 u94 94),(R Z2219 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z395 1),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2420,Z3551⟩,⟨(R u71 Z736 71),(R u93 Z1590 93),Z2657,Z3936⟩,⟨Z908,(R u37 Z1873 37),(R u120 Z2890 120),(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z183,Z4129,Z183,Z183⟩,(R u71 Z1174 71),(R u60 (R u44 Z2239 44) 60),Z3247⟩,⟨Z509,Z1390,Z2485,Z3706⟩,⟨(R Z780 u14 14),Z1639,Z2700,Z3953⟩,⟨Z947,(R u37 Z1910 37),(R u57 Z2927 57),Z4029⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4151,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1222,Z2332,Z3306⟩,⟨(R u44 Z559 44),(R Z1444 u124 124),Z2548,Z3866⟩,⟨Z804,(R u101 (R u65 Z1704 65) 101),Z2784,(R Z3972 u14 14)⟩,⟨(R (R Z996 u28 28) u148 148),(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3002 57) 60),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1067 93),(R u121 Z2109 121),(R u57 Z3117 57)⟩,⟨(R u7 Z341 7),(R u121 (R u93 Z1279 93) 121),Z2388,Z3412⟩,⟨(R (R Z699 u74 74) u94 94),Z1563,Z2641,Z3919⟩,⟨Z892,Z1813,(R u120 Z2834 120),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R u44 Z2224 44),(R Z3205 u122 122)⟩,⟨(R u65 Z431 65),(R (R Z1362 u28 28) u155 155),Z2435,Z3602⟩,⟨(R u71 Z745 71),(R u93 Z1595 93),(R u60 Z2667 60),Z3940⟩,⟨Z912,(R u37 (R Z1888 u5 5) 37),(R u120 Z2906 120),(R Z4016 u22 22)⟩⟩,⟨⟨⟨Z187,(R Z4133 u106 106),Z187,Z187⟩,Z1187,Z2276,Z3260⟩,⟨Z522,Z1421,(R u57 Z2490 57),Z3753⟩,⟨Z790,(R Z1654 u94 94),(R u101 Z2729 101),Z3959⟩,⟨Z956,(R u101 Z1933 101),(R u121 Z2937 121),Z4037⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4157,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u120 Z1226 120),Z2346,Z3318⟩,⟨(R Z593 u74 74),(R u93 Z1489 93),(R (R Z2565 u58 58) u178 178),(R Z3897 u14 14)⟩,⟨(R u65 Z847 65),Z1728,(R u120 Z2791 120),(R Z3978 u14 14)⟩,⟨Z1004,Z2011,(R u57 Z3012 57),(R Z4070 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4077,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1019,(R u120 Z2053 120),(R u121 Z3037 121)⟩,⟨(R u71 Z321 71),(R u57 Z1244 57),Z2369,Z3324⟩,⟨(R (R Z598 u74 74) u108 108),(R (R u93 Z1496 93) u94 94),(R Z2589 u122 122),Z3903⟩,⟨Z864,Z1751,Z2797,Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4099,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1108,(R u44 Z2132 44),(R u121 Z3142 121)⟩,⟨(R u71 Z366 71),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2404,Z3470⟩,⟨(R (R Z704 u74 74) u94 94),(R u93 Z1582 93),Z2646,Z3924⟩,⟨Z901,Z1845,Z2843,(R Z4003 u22 22)⟩⟩,⟨⟨⟨Z158,Z4117,Z158,Z158⟩,(R u71 Z1161 71),(R u60 (R u44 Z2231 44) 60),Z3211⟩,⟨Z456,Z1372,Z2465,Z3651⟩,⟨Z758,Z1608,(R u120 Z2680 120),Z3946⟩,⟨Z919,(R u101 Z1895 101),(R u120 Z2911 120),Z4022⟩⟩,⟨⟨⟨Z288,Z4140,Z288,Z288⟩,(R u120 Z1212 120),(R u101 Z2311 101),Z3293⟩,⟨Z532,Z1428,(R u121 Z2516 121),Z3813⟩,⟨Z797,(R u37 (R u1 Z1666 1) 37),Z2753,(R Z3965 u14 14)⟩,⟨Z968,(R u101 Z1939 101),(R u121 Z2942 121),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4083,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u93 Z1051 93),(R u120 Z2057 120),(R u121 Z3041 121)⟩,⟨(R u71 Z330 71),(R u121 Z1265 121),(R Z2376 u106 106),Z3353⟩,⟨(R u93 Z637 93),Z1513,Z2594,Z3909⟩,⟨Z878,(R Z1760 u106 106),Z2806,Z3988⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4103,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1123 u94 94),Z2214,(R u121 (R u93 Z3150 93) 121)⟩,⟨Z386,(R (R Z1336 u94 94) u122 122),Z2414,Z3505⟩,⟨(R u7 Z722 7),Z1586,Z2651,Z3928⟩,⟨Z905,(R Z1868 u108 108),(R u120 Z2886 120),(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z179,Z4121,Z179,Z179⟩,(R u71 Z1169 71),(R u44 Z2236 44),(R (R Z3234 u64 64) u191 191)⟩,⟨Z496,Z1384,(R Z2482 u108 108),Z3666⟩,⟨Z777,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2689,Z3950⟩,⟨Z938,(R u101 Z1901 101),(R u57 Z2923 57),Z4026⟩⟩,⟨⟨⟨Z293,Z4146,Z293,Z293⟩,Z1219,(R u101 Z2322 101),Z3300⟩,⟨Z541,Z1437,(R u121 Z2529 121),Z3823⟩,⟨Z801,(R u101 (R u65 Z1692 65) 101),(R u120 Z2780 120),(R Z3969 u14 14)⟩,⟨(R (R Z992 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),Z2999,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u93 Z1058 93),Z2086,(R u57 Z3110 57)⟩,⟨Z334,(R u121 (R u93 Z1274 93) 121),(R Z2381 u106 106),Z3386⟩,⟨Z682,Z1559,(R Z2619 u179 179),Z3914⟩,⟨(R Z885 u22 22),Z1773,(R Z2829 u56 56),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4107,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1127 u94 94),(R Z2220 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z402 1),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2430,Z3598⟩,⟨(R u71 Z739 71),(R u93 Z1591 93),(R u60 Z2661 60),Z3937⟩,⟨Z909,(R u37 Z1879 37),(R u120 Z2896 120),(R Z4011 u22 22)⟩⟩,⟨⟨⟨Z184,Z4130,Z184,Z184⟩,(R u71 Z1175 71),(R u60 (R u44 Z2240 44) 60),Z3257⟩,⟨Z512,Z1391,(R Z2486 u108 108),Z3746⟩,⟨Z785,Z1641,(R u37 Z2703 37),Z3954⟩,⟨Z948,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4032⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4152,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u120 Z1223 120),Z2335,(R u120 Z3310 120)⟩,⟨Z577,(R Z1445 u124 124),Z2554,Z3868⟩,⟨(R u1 Z814 1),Z1712,Z2786,(R Z3973 u14 14)⟩,⟨Z999,(R u101 (R u71 Z1997 71) 101),(R u60 (R u57 Z3003 57) 60),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4091,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1072 u69 69),(R Z2112 u106 106),(R u121 Z3132 121)⟩,⟨(R u7 Z342 7),(R u121 (R u93 Z1280 93) 121),Z2392,Z3424⟩,⟨(R Z700 u74 74),Z1571,Z2642,Z3920⟩,⟨Z894,Z1814,(R u120 Z2836 120),Z3998⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4113,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),(R u44 Z2225 44),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z436 u74 74),(R (R Z1363 u28 28) u155 155),Z2439,Z3603⟩,⟨(R u71 Z746 71),Z1597,(R u120 Z2674 120),(R Z3941 u22 22)⟩,⟨Z914,(R u101 Z1889 101),(R u120 Z2907 120),Z4017⟩⟩,⟨⟨⟨Z188,(R Z4134 u106 106),Z188,Z188⟩,Z1199,(R u37 Z2278 37),Z3261⟩,⟨Z523,Z1422,(R u57 Z2493 57),Z3754⟩,⟨Z791,(R Z1655 u94 94),(R u101 Z2736 101),(R Z3960 u14 14)⟩,⟨Z958,(R u101 Z1934 101),(R u121 Z2938 121),Z4038⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4160,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u120 Z1227 120),(R Z2351 u14 14),Z3319⟩,⟨(R (R Z594 u74 74) u108 108),(R u93 Z1490 93),(R (R Z2566 u58 58) u178 178),(R Z3898 u14 14)⟩,⟨(R u65 Z849 65),Z1729,(R u120 Z2792 120),(R Z3979 u14 14)⟩,⟨Z1005,Z2048,(R u57 Z3013 57),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1020,(R u120 Z2054 120),(R u121 Z3038 121)⟩,⟨(R u71 Z322 71),(R u57 Z1245 57),Z2370,Z3325⟩,⟨(R u93 Z628 93),(R (R u93 Z1497 93) u94 94),(R Z2591 u122 122),Z3904⟩,⟨Z866,Z1754,Z2798,Z3985⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1109,Z2135,(R u121 Z3143 121)⟩,⟨(R u71 Z368 71),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2409,Z3472⟩,⟨(R u7 Z710 7),(R u93 Z1583 93),Z2647,Z3925⟩,⟨Z902,Z1848,Z2845,(R Z4004 u22 22)⟩⟩,⟨⟨⟨Z161,Z4118,Z161,Z161⟩,(R u71 Z1163 71),(R u60 (R u44 Z2233 44) 60),Z3231⟩,⟨Z460,Z1373,Z2471,Z3661⟩,⟨Z764,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2683,Z3947⟩,⟨Z922,(R u101 Z1896 101),(R u57 Z2919 57),Z4023⟩⟩,⟨⟨⟨Z289,Z4141,Z289,Z289⟩,Z1213,(R u101 Z2313 101),Z3294⟩,⟨Z535,Z1431,(R u121 Z2519 121),Z3820⟩,⟨Z798,(R u37 (R u1 Z1672 1) 37),Z2758,(R Z3966 u14 14)⟩,⟨Z969,(R u101 Z1940 101),(R u121 Z2943 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1053,Z2059,(R Z3050 u124 124)⟩,⟨(R u71 Z331 71),(R u121 (R u93 Z1268 93) 121),(R Z2377 u106 106),Z3382⟩,⟨(R u93 Z644 93),(R (R (R Z1525 u14 14) u22 22) u29 29),(R Z2615 u179 179),Z3910⟩,⟨Z879,(R Z1762 u106 106),Z2817,Z3989⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,(R Z1124 u94 94),(R Z2217 u108 108),Z3158⟩,⟨Z387,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2415,Z3545⟩,⟨(R u7 Z723 7),Z1588,(R u60 Z2655 60),Z3930⟩,⟨Z906,(R Z1869 u108 108),(R u120 Z2888 120),(R (R Z4008 u22 22) u106 106)⟩⟩,⟨⟨⟨Z181,Z4123,Z181,Z181⟩,(R u71 Z1171 71),(R u60 (R u44 Z2237 44) 60),(R (R Z3235 u64 64) u191 191)⟩,⟨Z499,Z1388,(R Z2483 u108 108),Z3670⟩,⟨Z778,Z1637,(R u120 Z2692 120),(R Z3951 u106 106)⟩,⟨Z944,(R u101 (R Z1904 u69 69) 101),(R u57 Z2925 57),Z4027⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4147,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1220,Z2325,(R u120 Z3304 120)⟩,⟨Z546,(R Z1442 u124 124),(R u121 Z2532 121),Z3824⟩,⟨Z802,(R u101 (R u65 Z1698 65) 101),(R u120 Z2781 120),(R Z3970 u14 14)⟩,⟨(R (R Z994 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3000 57) 60),Z4049⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,(R u93 Z1060 93),(R u121 Z2102 121),(R u57 Z3111 57)⟩,⟨(R u7 Z339 7),(R u121 Z1276 121),Z2382,Z3388⟩,⟨Z687,Z1560,(R Z2620 u179 179),Z3916⟩,⟨(R Z887 u22 22),Z1787,(R Z2830 u56 56),Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4108,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1128 u94 94),(R Z2221 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),Z1341,Z2432,Z3599⟩,⟨(R u71 Z740 71),(R u93 Z1592 93),(R u60 Z2662 60),Z3938⟩,⟨Z910,(R u37 Z1880 37),(R u120 Z2897 120),(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z185,Z4131,Z185,Z185⟩,Z1177,(R u60 (R u44 Z2242 44) 60),Z3258⟩,⟨Z515,Z1392,(R Z2487 u108 108),Z3750⟩,⟨Z787,Z1650,(R u37 Z2706 37),Z3955⟩,⟨Z950,(R u37 Z1913 37),(R u121 Z2935 121),Z4033⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4153,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u120 Z1224 120),Z2341,(R Z3313 u124 124)⟩,⟨Z578,(R Z1446 u124 124),(R (R Z2562 u58 58) u178 178),Z3895⟩,⟨(R u65 Z840 65),Z1724,Z2788,(R Z3974 u14 14)⟩,⟨Z1000,(R u101 (R u71 Z1999 71) 101),(R u57 Z3010 57),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4092,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1103,(R u44 Z2121 44),(R u121 Z3136 121)⟩,⟨(R u71 Z362 71),Z1288,Z2394,Z3427⟩,⟨(R (R Z701 u74 74) u94 94),Z1572,Z2643,(R Z3921 u106 106)⟩,⟨Z895,Z1817,(R u120 Z2837 120),(R Z3999 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4114 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),(R u60 (R u44 Z2226 44) 60),(R (R Z3207 u94 94) u122 122)⟩,⟨Z443,(R (R Z1364 u28 28) u155 155),(R (R Z2459 u64 64) u176 176),Z3613⟩,⟨(R u71 Z748 71),Z1598,Z2676,Z3942⟩,⟨Z915,(R u101 Z1890 101),(R u120 Z2908 120),Z4019⟩⟩,⟨⟨⟨Z190,(R Z4135 u106 106),Z190,Z190⟩,(R (R Z1205 u22 22) u56 56),(R u101 Z2304 101),Z3262⟩,⟨Z525,Z1423,(R u57 Z2497 57),Z3756⟩,⟨Z794,(R Z1656 u94 94),(R u101 Z2738 101),(R (R Z3961 u14 14) u22 22)⟩,⟨Z961,(R u101 Z1936 101),(R u121 Z2939 121),Z4039⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4161,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u120 Z1228 120),Z2358,Z3321⟩,⟨(R (R Z595 u74 74) u108 108),(R u93 Z1493 93),(R (R Z2567 u58 58) u178 178),Z3900⟩,⟨(R u65 Z851 65),Z1732,(R u120 Z2793 120),(R Z3980 u22 22)⟩,⟨Z1008,(R u120 Z2049 120),(R u57 Z3014 57),Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
