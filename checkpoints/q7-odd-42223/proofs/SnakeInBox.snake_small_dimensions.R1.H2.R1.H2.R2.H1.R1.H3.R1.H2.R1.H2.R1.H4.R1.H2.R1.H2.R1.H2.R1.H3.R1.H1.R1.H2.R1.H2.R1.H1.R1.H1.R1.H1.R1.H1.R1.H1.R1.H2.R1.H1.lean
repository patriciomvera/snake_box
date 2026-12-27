import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 131956428636256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1507476) (lf 69825498701855) (lf 3350935)) (node (lf 15944596496403) (lf 9371810785588483047582) (lf 1941613) (lf 3375473)) (node (lf 1318945) (lf 7315496973) (lf 1007667) (lf 13892780056)) (node (lf 59926672416805) (lf 1761367) (lf 1148555360443547838) (lf 15436529766))) (node (node (lf 581639) (lf 1581241) (lf 1585320401457348640) (lf 3490121)) (node (lf 47830433718291) (lf 680003) (lf 132507057873069) (lf 3441021)) (node (lf 123708011454623) (lf 1958095) (lf 17114783959) (lf 116558702215196)) (node (lf 7449468967) (lf 15101272279) (lf 3547567) (lf 139650862661696))) (node (node (lf 95118293082253) (lf 9224227823600260169882) (lf 13134568224772871192612) (lf 3539285)) (node (lf 32437673631771) (lf 116561924366530) (lf 1957999) (lf 11543830572)) (node (lf 56627600613411) (lf 6107603027) (lf 8523833435) (lf 117659019165736)) (node (lf 62125695672361) (lf 53332555816989) (lf 3211543) (lf 17047249022))) (node (node (lf 2214731785) (lf 69823216705583) (lf 1108016365720617126) (lf 3539297)) (node (lf 990879889489084564) (lf 12101532530700077006856) (lf 8855513644349823500462) (lf 15301927012)) (node (lf 10920940888539839889416) (lf 1531274456545771540) (lf 1711436586065559612) (lf 123156845821996)) (node (lf 8855301943827497287824) (lf 139103322218709) (lf 3227943) (lf 17046683727)))) (node (node (node (node (lf 1597603) (lf 131956697071716) (lf 1597603) (lf 1597603)) (lf 9076653869361651925158) (lf 105785658228184424664121374) (lf 3473729)) (node (lf 46731190542357) (lf 1441187619047702576) (lf 68726792478765) (lf 3482023)) (node (lf 53330676293663) (lf 14832738501) (lf 2056439) (lf 131951596797976)) (node (lf 90673421238059478307651620) (lf 1540278906820018198) (lf 3187075) (lf 13087752250))) (node (node (lf 1122313) (lf 12953526441) (lf 1013431976714764448) (lf 3244363)) (node (lf 6715326495144419672198) (lf 1728707) (lf 139104396091621) (lf 3359103)) (node (lf 2617548835) (lf 62128917192781) (lf 16577650871) (lf 126454307012636)) (node (lf 11745452199) (lf 14564368537) (lf 3178765) (lf 14228676692))) (node (node (lf 647185) (lf 68723570860077) (lf 15839568068) (lf 3473751)) (node (lf 102814874558611) (lf 98531217785703672605851654) (lf 62129856897071) (lf 1597447)) (node (lf 127004935774371) (lf 14430150867) (lf 16980599019) (lf 131952670539816)) (node (lf 62126769446953) (lf 68725987057749) (lf 3408153) (lf 15033172040))) (node (node (lf 5436219409) (lf 106115691405471) (lf 62129454243913) (lf 3457381)) (node (lf 2214846487) (lf 12175328519692063703106) (lf 13577312605488510992464) (lf 16912539772)) (node (lf 32438613270563) (lf 119311307530437) (lf 16980590828) (lf 139649520484396)) (node (lf 1532083) (lf 139103322218653) (lf 3408169) (lf 125358553464916)))) (node (node (node (node (lf 2483134469) (lf 139654083887216) (lf 2483134469) (lf 2483134469)) (lf 9076653868811560468630) (lf 140202833862815) (lf 3178821)) (node (lf 10537312403) (lf 1441187618913386528) (lf 68727060930605) (lf 3391859)) (node (lf 53328528777233) (lf 8707854109071898083468) (lf 2056371) (lf 94568469331996)) (node (lf 90673421238059478307602444) (lf 9076798002144061571270) (lf 3285391) (lf 12885491776))) (node (node (lf 40134926016521) (lf 94905178124558541550665770) (lf 7181475939) (lf 3178833)) (node (lf 18143619751945) (lf 55531042054213) (lf 139104396091565) (lf 3539327)) (node (lf 11476983971) (lf 62128917192721) (lf 16510550200) (lf 94569274638376)) (node (lf 16040452263) (lf 14967087323) (lf 3211535) (lf 15033983072))) (node (node (lf 9961593105864873607174) (lf 68723839311901) (lf 13208364209916567371846) (lf 3277151)) (node (lf 1286173) (lf 8486466157489704943750) (lf 69826438291503) (lf 1105999)) (node (lf 8486285992611741450374) (lf 14430134419) (lf 17114816731) (lf 102266124582956)) (node (lf 132503030849709) (lf 68725718556749) (lf 3522841) (lf 16912449608))) (node (node (lf 7674638256168252833928) (lf 140200686117023) (lf 62129454227497) (lf 3424615)) (node (lf 6375596055) (lf 1053962173398220994) (lf 13577312604388730732592) (lf 92369177608216)) (node (lf 102815948431523) (lf 121510599237781) (lf 2089087) (lf 1597622)) (node (lf 12282388643) (lf 139103053652125) (lf 3522857) (lf 139652204838996)))) (node (node (node (lf 1105927) (lf 106115288719529) (lf 9371950412022486253726) (lf 3375433)) (node (lf 14295474325) (lf 106115221553312) (lf 68726792233005) (lf 3219847)) (node (lf 53330676293657) (lf 909391) (lf 2023655) (lf 13087506460)) (node (lf 4228259887) (lf 9076798002144061472918) (lf 3416479) (lf 125357211287616))) (node (node (lf 24740957921293) (lf 1126004372998078634) (lf 59930162274341) (lf 3391829)) (node (lf 1261025489527685128) (lf 97926090784102505085681668) (lf 130307497500845) (lf 10470088732)) (node (lf 24741763391493) (lf 132506252353741) (lf 8389615723) (lf 13087604776)) (node (lf 35737416622121) (lf 14698569883) (lf 3326223) (lf 16107724912))) (node (node (lf 1433759) (lf 35738356244511) (lf 13208364209366475784230) (lf 3440993)) (node (lf 85837127663781805736230924) (lf 57729259970569) (lf 140203907735787) (lf 14362001415)) (node (lf 22542605918217) (lf 51132995624981) (lf 2072701) (lf 11543371820)) (node (lf 132503030833297) (lf 123709890977949) (lf 3440925) (lf 15033172047))) (node (node (lf 10403094675) (lf 140200551866543) (lf 7449960491) (lf 3162479)) (node (lf 12819095707) (lf 7315529805) (lf 132507124760752) (lf 105563317338136)) (node (lf 1053937981860438178) (lf 990910679573217428) (lf 1720444884026638398) (lf 14228570196)) (node (lf 1507506) (lf 53332690034775) (lf 3522861) (lf 131955757547606))))) (node (node (node (node (node (lf 1335431) (lf 138553498501216) (lf 1335431) (lf 1335431)) (lf 105015777091751) (lf 69825364451415) (lf 3375425)) (node (lf 46730922074131) (lf 1581121) (lf 68727060930667) (lf 3408241)) (node (lf 18144022470681) (lf 14027432133) (lf 811091) (lf 116558433779736)) (node (lf 59926672416781) (lf 52232641372183) (lf 1148555359906676926) (lf 16107618416))) (node (node (lf 1237127) (lf 12416524441) (lf 1585320401457250336) (lf 3539273)) (node (lf 47830836387863) (lf 811075) (lf 139104127639781) (lf 3473789)) (node (lf 123705863938193) (lf 1712209) (lf 17114783927) (lf 117658213859356)) (node (lf 7449600047) (lf 123709622509721) (lf 3178761) (lf 1597512))) (node (node (lf 112711552966797) (lf 35738222026797) (lf 13134568226422339960868) (lf 3359063)) (node (lf 10404224882845128286226) (lf 125358017388738) (lf 62129856929895) (lf 1490951)) (node (lf 56628003282983) (lf 5704933395) (lf 8523833403) (lf 123156577386536)) (node (lf 35737416605713) (lf 68725718605909) (lf 3227927) (lf 647240))) (node (node (lf 3288473609) (lf 69823216705567) (lf 62129454243941) (lf 3375461)) (node (lf 990879889489084556) (lf 647245) (lf 9372026984762365821102) (lf 15436144742)) (node (lf 10920940892388331929608) (lf 1531270608053633044) (lf 14020088513050138345532) (lf 125355869110316)) (node (lf 3959840803) (lf 123709890928797) (lf 3309863) (lf 17047347326)))) (node (node (node (node (lf 106663500726406) (lf 138553766936676) (lf 106663500726406) (lf 106663500726406)) (lf 9076653869361651925142) (lf 105785658223678075989245982) (lf 3506497)) (node (lf 46730922074117) (lf 1441187619047702560) (lf 68727060930661) (lf 3506545)) (node (lf 35736342732825) (lf 15906480325) (lf 2023635) (lf 138548666662936)) (node (lf 90673421184014633310388236) (lf 122610110882003) (lf 3195139) (lf 13893058618))) (node (node (lf 22541666164741) (lf 12953526425) (lf 1013431976714698912) (lf 3260747)) (node (lf 7895918115861830975622) (lf 1613893) (lf 132507057823949) (lf 3383707)) (node (lf 2886000675) (lf 62128917192777) (lf 2015448) (lf 131951865233436)) (node (lf 12819226795) (lf 15101272217) (lf 3195149) (lf 14362001475))) (node (node (lf 253959) (lf 68723570860061) (lf 1876164) (lf 3490135)) (node (lf 120409073885339) (lf 98531217821735768159698950) (lf 69826572574767) (lf 1105987)) (node (lf 127005875314855) (lf 14698586323) (lf 16980599003) (lf 138549740404776)) (node (lf 62126769446929) (lf 53332555767837) (lf 3424537) (lf 15301640264))) (node (node (lf 82209907429036952849055752) (lf 106115691372719) (lf 62129454243881) (lf 3506533)) (node (lf 4228128799) (lf 1679555) (lf 13577312605488510992432) (lf 17046683655)) (node (lf 58827831877675) (lf 119311307530389) (lf 16980590812) (lf 12483739706)) (node (lf 1466531) (lf 139103053717709) (lf 3424553) (lf 126458065109076)))) (node (node (node (node (lf 4630618117) (lf 139654889193596) (lf 4630618117) (lf 4630618117)) (lf 12416639145) (lf 140202699612375) (lf 3227973)) (node (lf 14295408787) (lf 106115624272048) (lf 68726792429645) (lf 3252619)) (node (lf 53330676293661) (lf 663631) (lf 1728691) (lf 12215091228)) (node (lf 96768634470540) (lf 8191327264458147414166) (lf 3326211) (lf 116561118134336))) (node (node (lf 40134926082057) (lf 94905178124558541550665754) (lf 6778806307) (lf 3211601)) (node (lf 10330320810210796666888) (lf 46734143692805) (lf 132507057627309) (lf 10200743943)) (node (lf 97867944738979) (lf 101553310987325458780586000) (lf 1769656) (lf 12215189544)) (node (lf 16040583343) (lf 16846135515) (lf 3244303) (lf 15302418532))) (node (node (lf 1187975) (lf 68723570745373) (lf 13208364209916567371814) (lf 3318163)) (node (lf 33537319477269) (lf 44535120453701) (lf 110620845065368920025317422) (lf 1695879)) (node (lf 8486322024707362447494) (lf 14698569875) (lf 17114816699) (lf 11543273516)) (node (lf 106114751783081) (lf 68725718556701) (lf 3195163) (lf 17046683720))) (node (node (lf 1543675923) (lf 105015911309487) (lf 57731139051561) (lf 3457383)) (node (lf 6375858207) (lf 1679437) (lf 132507192107217) (lf 94568200896536)) (node (lf 129205167038635) (lf 119311307415701) (lf 1720444884832075870) (lf 1491016)) (node (lf 12282388627) (lf 8265136760400524181660) (lf 3162411) (lf 123159664394326)))) (node (node (node (lf 73735) (lf 12953526455) (lf 1843297) (lf 3408201)) (node (lf 954848893111279762) (lf 1597507) (lf 110016382146554406048989228) (lf 3375485)) (node (lf 53330676293649) (lf 1712335) (lf 2023639) (lf 10469572636)) (node (lf 7449485359) (lf 9076798001593970114710) (lf 3449251) (lf 126456722931776))) (node (node (lf 24740957888517) (lf 1126004372998078618) (lf 13134568226422340206660) (lf 3424597)) (node (lf 1261025489527668744) (lf 97926681079912863791333380) (lf 139104127393965) (lf 11274616839)) (node (lf 55528357437477) (lf 123709085556881) (lf 8389615707) (lf 11274879016)) (node (lf 62126769446959) (lf 1810525) (lf 3490065) (lf 16912449603))) (node (node (lf 927837191354318982) (lf 69823350956091) (lf 135255904018630) (lf 3473761)) (node (lf 88521223397525) (lf 12101532530700077023300) (lf 140203907735783) (lf 14362402902)) (node (lf 26940786647049) (lf 46734814781461) (lf 68726792364093) (lf 13892943916)) (node (lf 106114751733905) (lf 139103053766869) (lf 3522845) (lf 15302516836))) (node (node (lf 10403111059) (lf 140200551866527) (lf 16040960235) (lf 3211631)) (node (lf 12819095703) (lf 6241755205) (lf 132506990543024) (lf 10201096216)) (node (lf 1417261) (lf 972894631594852500) (lf 140204578824383) (lf 14362787926)) (node (lf 12349489300) (lf 69825498701915) (lf 3359035) (lf 139652339056726))))) (node (node (node (node (node (lf 1335443) (lf 139653010145376) (lf 1335443) (lf 1335443)) (lf 135802505322663) (lf 52232909938719) (lf 3408193)) (node (lf 46731190509587) (lf 35738356162593) (lf 68726792478821) (lf 3441009)) (node (lf 35736342749213) (lf 14832771277) (lf 679987) (lf 117657945423896)) (node (lf 59927477723173) (lf 1540282755446358086) (lf 1148553160883421374) (lf 16912924796))) (node (node (lf 1368199) (lf 1515689) (lf 1585320401323032608) (lf 3162443)) (node (lf 10256777031044682629126) (lf 1614019) (lf 130307900350637) (lf 3506557)) (node (lf 123708011454609) (lf 53331750395977) (lf 16577781975) (lf 123155772080156)) (node (lf 11879702695) (lf 14564384921) (lf 3211529) (lf 1597519))) (node (node (lf 253969) (lf 35738222026781) (lf 15839568068) (lf 3408215)) (node (lf 10404368998033204142098) (lf 1630279) (lf 69826572574827) (lf 1491079)) (node (lf 10847144907794660253702) (lf 6107619411) (lf 8255135803) (lf 125355600674856)) (node (lf 62126769446957) (lf 68725718605853) (lf 3277079) (lf 14227767368))) (node (node (lf 5435957257) (lf 11732696719070832476190) (lf 57731273498697) (lf 3391845)) (node (lf 990879889489035404) (lf 745551) (lf 1974385) (lf 16107233392)) (node (lf 10920940892388331913224) (lf 12544200348022960848916) (lf 1711436585126035516) (lf 126455380754476)) (node (lf 3959840787) (lf 139103322218701) (lf 3326247) (lf 117661971955796)))) (node (node (node (node (lf 872488965) (lf 139653278580836) (lf 872488965) (lf 872488965)) (lf 9076626847213796245654) (lf 140202833862875) (lf 3522881)) (node (lf 10182981046450943836164) (lf 11806208975238779502624) (lf 62129722662957) (lf 3539313)) (node (lf 53328528777241) (lf 15906611405) (lf 2023603) (lf 139648178307096)) (node (lf 90673421238059478307651596) (lf 122610110881991) (lf 3227907) (lf 138550948364346))) (node (node (lf 40134925950981) (lf 12416524441) (lf 1013430876934635680) (lf 3293515)) (node (lf 1253401) (lf 46734412161093) (lf 132507057823917) (lf 3441023)) (node (lf 6644129827) (lf 53331750363153) (lf 2015416) (lf 138548935098396)) (node (lf 16040452267) (lf 1008925627905638552) (lf 3326221) (lf 14362894422))) (node (node (lf 647199) (lf 35738221912093) (lf 15839568068) (lf 3539287)) (node (lf 981871590655615122) (lf 963883583311200390) (lf 69826438324327) (lf 1597575)) (node (lf 127005875298467) (lf 14295916691) (lf 16980598971) (lf 139649252048936)) (node (lf 97318524526761) (lf 68725987057741) (lf 3473689) (lf 15435874376))) (node (node (lf 11879587985) (lf 106115691372703) (lf 57731273269289) (lf 3539301)) (node (lf 4228112411) (lf 1794243) (lf 13577312605488510795824) (lf 17046757502)) (node (lf 10994736881380318601250) (lf 117112149942421) (lf 139105000063196) (lf 12886392896)) (node (lf 1466515) (lf 121510330736797) (lf 3457321) (lf 131955623329876)))) (node (node (node (lf 4630814725) (lf 12416639129) (lf 8265145767599913156766) (lf 3227975)) (node (lf 10537345173) (lf 106115624272032) (lf 68726792429613) (lf 3449251)) (node (lf 35736342700049) (lf 647239) (lf 137455463973042) (lf 102265050841116)) (node (lf 129753983303820) (lf 9076798002144061571222) (lf 3350935) (lf 117660629778496))) (node (node (lf 79791760533807327459983364) (lf 94905178124557991190806554) (lf 7181492323) (lf 3342673)) (node (lf 1261025489527685140) (lf 55530236715013) (lf 139104127590605) (lf 10201653272)) (node (lf 24741763391523) (lf 101553901283135817486237712) (lf 2056315) (lf 105564391079976)) (node (lf 1450033) (lf 14832853147) (lf 3260687) (lf 15436636262))) (node (node (lf 1302673) (lf 1564735) (lf 13208337187768711561254) (lf 3375457)) (node (lf 51131384569877) (lf 40136939708425) (lf 110621361578709332567638062) (lf 14227767303)) (node (lf 1384489) (lf 8043744303020015894674) (lf 16846250171) (lf 13087637548)) (node (lf 97318390276241) (lf 68725718491165) (lf 3326235) (lf 14228774996))) (node (node (lf 82814444134824463330082835) (lf 105015911309471) (lf 62129453998121) (lf 3506535)) (node (lf 12819112095) (lf 5436448837) (lf 132507124990128) (lf 12215058456)) (node (lf 102816082649251) (lf 121510330671253) (lf 1720444884832075838) (lf 1491023)) (node (lf 12550824099) (lf 9298167940976811278492) (lf 3195179) (lf 125358687682646)))) (node (node (node (lf 188423) (lf 12416639145) (lf 53332690051153) (lf 3424585)) (node (lf 1237015) (lf 565315) (lf 132507057873125) (lf 3391869)) (node (lf 87046200935750735069642768) (lf 1695943) (lf 2023607) (lf 10469629980)) (node (lf 7449468971) (lf 123709622509781) (lf 3482023) (lf 131954281152576))) (node (node (lf 9887797112474236461060) (lf 1126004372998013082) (lf 13134568226422340206628) (lf 3473749)) (node (lf 119309428007061) (lf 97926681115943859833552900) (lf 8855504637150434525356) (lf 11275395112)) (node (lf 55528088969221) (lf 1080978823360118928) (lf 8389615675) (lf 13892911144)) (node (lf 35737416605737) (lf 53332555817045) (lf 3358995) (lf 16913031292))) (node (node (lf 1187857) (lf 69823350956079) (lf 135255904018598) (lf 3490145)) (node (lf 86322065875085) (lf 12101532526851584983048) (lf 140203907735727) (lf 15033171975)) (node (lf 10920940892388331929636) (lf 51132995510293) (lf 1711436586065690716) (lf 116559775957036)) (node (lf 7084346957107568115856) (lf 121510733455517) (lf 3178785) (lf 16107823216))) (node (node (lf 14161240211) (lf 140200551833759) (lf 15906726059) (lf 3285391)) (node (lf 14966579351) (lf 7315497029) (lf 1007715) (lf 13087473688)) (node (lf 59926672416811) (lf 990909030104334484) (lf 1148555360443678942) (lf 15033876576)) (node (lf 12349489300) (lf 69825498701911) (lf 3277119) (lf 125359358771296))))) (node (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 7010591510958326464662) (lf 69825364418591) (lf 3440961)) (node (lf 15944596496389) (lf 11806208975238779502624) (lf 59930565189677) (lf 3457393)) (node (lf 35736342749209) (lf 15906513101) (lf 1666398938913718322) (lf 125354526933016)) (node (lf 90671650296583557193433100) (lf 1540282755446358038) (lf 3162371) (lf 17047142526))) (node (node (lf 1630343) (lf 1515673) (lf 1013431976714764496) (lf 3195211)) (node (lf 118209782210711) (lf 1630403) (lf 139104127639725) (lf 3539325)) (node (lf 1335331) (lf 62127843418185) (lf 16577781943) (lf 125354795368476)) (node (lf 12819243183) (lf 15101272277) (lf 3326217) (lf 14227767363))) (node (node (lf 385041) (lf 68723839311931) (lf 1933541) (lf 3424599)) (node (lf 102815008792731) (lf 56630687899719) (lf 69826572574823) (lf 12483354682)) (node (lf 10847144907794593103878) (lf 5839151123) (lf 17114833147) (lf 126455112319016)) (node (lf 35737416572945) (lf 53332555767885) (lf 3375385) (lf 14362001480))) (node (node (lf 5436088337) (lf 106115691405487) (lf 57731273498665) (lf 3424613)) (node (lf 1302559) (lf 876623) (lf 62129856946257) (lf 16912449543)) (node (lf 1400875) (lf 1531274456545656852) (lf 139105000063196) (lf 131952938975276)) (node (lf 1499315) (lf 123709890863261) (lf 3375401) (lf 123159530176596)))) (node (node (node (node (lf 4630585349) (lf 138554572243056) (lf 4630585349) (lf 4630585349)) (lf 9076653869361651826838) (lf 140202833862871) (lf 3547567)) (node (lf 10268876947) (lf 1441187619047604256) (lf 68727060930637) (lf 3359091)) (node (lf 35736342732817) (lf 15906480269) (lf 2056403) (lf 92369446043676)) (node (lf 90673421238057828838834188) (lf 122610110881943) (lf 3252619) (lf 139650460008506))) (node (node (lf 22541666230281) (lf 1531963) (lf 6913040483) (lf 3342667)) (node (lf 13745439023113) (lf 55530505183301) (lf 139104396091597) (lf 3506559)) (node (lf 87650737709102135901454371) (lf 62127843385361) (lf 16510550200) (lf 139648446742556)) (node (lf 12819226791) (lf 104576584825608357357961242) (lf 3162383) (lf 15033172035))) (node (node (lf 647215) (lf 68723839311917) (lf 1892455) (lf 3359067)) (node (lf 981886983952621714) (lf 1035941177349128326) (lf 69826438324271) (lf 1105992)) (node (lf 6715398561535624495238) (lf 14698602707) (lf 17114816747) (lf 12215222316)) (node (lf 106114751783085) (lf 68725987057693) (lf 3490073) (lf 16107044936))) (node (node (lf 14027071633) (lf 140200686117039) (lf 62129454227529) (lf 3359079)) (node (lf 4228112407) (lf 1925339) (lf 13577312605488242360368) (lf 85772107743256)) (node (lf 102816082665643) (lf 121510599237829) (lf 16980476124) (lf 1491011)) (node (lf 12550856883) (lf 139103053717661) (lf 3506473) (lf 138552693194836)))) (node (node (node (lf 78582687194285503361908741) (lf 1515703) (lf 9371954918371161129118) (lf 3342663)) (node (lf 14295441557) (lf 106115624206496) (lf 59930162339885) (lf 3187075)) (node (lf 53328528744465) (lf 778319) (lf 2089207) (lf 10469531676)) (node (lf 129754184654988) (lf 9076770979996205891734) (lf 3391749) (lf 123158187999296))) (node (node (lf 79791760605864921497911300) (lf 855786745484361882) (lf 1876069) (lf 3375445)) (node (lf 1261021641035644936) (lf 55531042021381) (lf 139104127590573) (lf 10469212167)) (node (lf 55528088969251) (lf 101553901350691461298487312) (lf 8523849851) (lf 11274838056)) (node (lf 35737416622125) (lf 16846151899) (lf 3293455) (lf 16107044931))) (node (node (lf 1433745) (lf 35738356244527) (lf 13208364209916567142438) (lf 3408225)) (node (lf 85837127663781805736280084) (lf 44535120437257) (lf 110621361574202983892762670) (lf 14228185172)) (node (lf 26940786663461) (lf 1744981) (lf 16846119099) (lf 11543314476)) (node (lf 106114751766673) (lf 139103322218715) (lf 3391773) (lf 14362001487))) (node (node (lf 10134659219) (lf 140200551866551) (lf 7449976939) (lf 3309933)) (node (lf 10671579287) (lf 6241787981) (lf 1085498367919390896) (lf 102264782405656)) (node (lf 129205167022243) (lf 990910679573217476) (lf 1720444884831944766) (lf 1695926)) (node (lf 12550824083) (lf 1826911) (lf 3391789) (lf 126458199326806)))) (node (node (node (lf 319495) (lf 12953526441) (lf 1585320401457348688) (lf 3457353)) (node (lf 17044108140563) (lf 581699) (lf 139104396091627) (lf 3416479)) (node (lf 123705863954589) (lf 1827023) (lf 17114783975) (lf 13892812828)) (node (lf 4228243495) (lf 14564384981) (lf 3514795) (lf 138551351017536))) (node (node (lf 9887797121270329483268) (lf 1126002723126591642) (lf 13134550210374361710628) (lf 3490133)) (node (lf 1269787) (lf 125908377247941) (lf 9298240007368015970476) (lf 11543085063)) (node (lf 1368103) (lf 5839167571) (lf 8523833451) (lf 116559507521576)) (node (lf 26941055115281) (lf 68725987057755) (lf 3195157) (lf 17046683715))) (node (node (lf 1140957193) (lf 69823350956063) (lf 135255433986214) (lf 3514795)) (node (lf 121506572230805) (lf 12101532530700077023240) (lf 140203773485287) (lf 15033491552)) (node (lf 89464347790445215167578120) (lf 1531274456545771588) (lf 1711436586065690684) (lf 117659287601196)) (node (lf 8855234388183685070992) (lf 139103053766813) (lf 3359011) (lf 16913129596))) (node (node (lf 1220629) (lf 7084410014100092207262) (lf 16040943787) (lf 3309935)) (node (lf 14966841503) (lf 5167947789) (lf 1007699) (lf 10201137176)) (node (lf 33538393350181) (lf 990910679573102740) (lf 1148555360443678910) (lf 15302312036)) (node (lf 1458324) (lf 53332690001951) (lf 3326271) (lf 126458870415456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbc240ac50d03f1 0x16a40bc3df07e2 0x164a08fc123023e 0x111a091c0010b2a) (w 0x1a4c31445938902 0x206600082e90b1a 0x7fa40dc3d70ad5 0x15c13f481d80fe)) (q (w 0x12a4223481f80aa 0xf5c1f282f09043 0x209634f86389047 0x209e1ed83eb05e1) (w 0x19a2306c5a10c19 0x163c2c648298d12 0x1a642d8458d8002 0x163e00080510b16))) (q (q (w 0x19ba415c6950c0d 0x894296466f8d56 0x20be04b81fc905b 0x14ba418c1e7042a) (w 0x1a7c34e48338752 0x158441bc605106b 0x1a7c30248398516 0x20f641b828a9077)) (q (w 0x13ea41cc1191071 0x167c31f483f836a 0x210608c828a8b3f 0x111a421c5170a59) (w 0x8842964845895a 0x21261e78420908f 0x165602885950b71 0x2640ff45b98c2e)))) (q (q (q (w 0x1a3e34785068c2f 0x1582425c2270a59 0x145c416484d87a6 0x214634f85c8909f) (w 0x180a429c3490721 0xd2c28a48558d56 0x216615f844490af 0x216e35686950c8d)) (q (w 0x7fa42ec10b0521 0x153428a485f812e 0x218e0f3820a90c3 0x1aa2432c1e703f1) (w 0x44c21048678d56 0x146c29848698796 0x19c2436c3a510d7 0x215435446718d2a))) (q (q (w 0x7ea42ac5750d53 0x1a02437c1ed0126 0x20d4341487190ce 0x21d623d845a90e7) (w 0x195a43bc349072d 0x108443cc69d0d3e 0x20ce113883290f7 0x182c32ec65f0cb9)) (q (w 0xa4243fc42110fb 0x14642964881906e 0x22162a385689107 0xde2443c3ef0ad5) (w 0x129422343e387c6 0xda61b4844a9113 0x14aa445c2ab06f5 0x145c295488d8a32))))) (q (q (q (q (w 0x83407d80aa911f 0x85c0fe48918412 0x1a64313489383ce 0x225602882e90b62) (w 0x14ba44bc1eb03f1 0x195244cc51b073e 0x894299489b90ce 0x227e28e852e913b)) (q (w 0x14440fc48a1842e 0x1e24363800a9147 0x199e34a86668d8f 0x7e23c4c7a90015) (w 0x20ec2eb47a983d2 0x17d634c85f49077 0x7ea452c4b70ad1 0x17da047c1ed011e))) (q (q (w 0x1a642e945f78d3e 0x229e19f83628ba7 0x15a42b78549104d 0x166e2cd86589153) (w 0x1992455c4b10ad1 0x22be34188ad8d3e 0x16a458c4f10886 0x16842ed41d383a6)) (q (w 0x69c07a805a8bb7 0x69e32f86a481eb 0x13c2107c50d041d 0x1a2431e48b38d06) (w 0x9a402d48b58cd2 0x22de34486a284d3 0xb4628c851b05a1 0x157a45cc4ff0ac1)))) (q (q (q (w 0x90245dc537092a 0xb4429842418aa6 0xc2c1848566917b 0x175e34f85d6917f) (w 0x22f2460c4b7088d 0x9c402d48bd804e 0x152c178426f84de 0x7f2461c54904e3)) (q (w 0x8940fc48c58132 0x232613b820a918f 0x15da0e6c1cd00b5 0x99c13448cb87fa) (w 0x15342a9881284cf 0xfbc1a4837884d3 0x233e0b8823e919b 0x234620785210b01))) (q (q (w 0x9e613c827b00b5 0xba2139c2730471 0x5bc13948d38c4e 0x31c13a823a84e7) (w 0x1582139c27300b6 0x1a5431d42758a02 0x8c246ac6a10c77 0xcfc1c342318a86)) (q (w 0x18c030828e870f 0x127c257827091af 0x157a138c56f0ad6 0xcc427848d98a6e) (w 0x1a642c548db8396 0x162431282e891bb 0x111624e84448c4b 0x9942da867d0bf9)))))) (q (q (q (q (q (w 0xcc19945fd80a2 0x16242ee8631023a 0x5940cf80510b5e 0x3322c4c06702ba) (w 0x190a46fc079076a 0xe9c1bf46438d56 0x22042af437f87c2 0x13f42af48e18232)) (q (w 0x199434e88e3887a 0x15a42a488228d3b 0xcac16f48238ade 0x13f421e48e588ea) (w 0x20ac2e545638ac6 0x23a632f85ce91cf 0x18aa475c043032d 0xa222c8c2e90b22))) (q (q (w 0x4e40b2462b8486 0x23be25a844691db 0x434478c0330175 0x205e40b856e91e7) (w 0x229a47ac2b106cd 0x1f4c3fd88f78562 0x140c1b148f98742 0x123421e48fb887e)) (q (w 0xf2c47a48fd885e 0xac4237844291ff 0x231c019874c9203 0xcac1d282e10e1a) (w 0x23e419f88050ff6 0x167430d863d06c6 0x204433286690b32 0xac424084af0886)))) (q (q (q (w 0x1676217843a8b33 0x18e2332c8ad0bd1 0x23d405d863990a2 0x15bc40283bb0232) (w 0xcc3f187c11046 0x17b434485cc9047 0xcc0b280bb0b9b 0x42c14545ed8392)) (q (w 0x18a631482e890a3 0xd9a428c24510a1 0x144440e48f98776 0x241619584249207) (w 0x1e82483c511118d 0x1664411c70d1046 0x14b429582270442 0x144428489070e9a))) (q (q (w 0x151c3e087e31186 0x2426415861c8b33 0xcac08c82e1051e 0x89c11088229217) (w 0x4ec3b484bb03f2 0x1f043f188c30a22 0x1d322ccc5990a8e 0x151c2888599118e)) (q (w 0x208e41585ea8b33 0x24360b2882b851e 0x1d322ccc9030b31 0x14242cc8473105a) (w 0x21f421245998a8e 0x1f8c47788c29207 0x151c2cc880d0f82 0x243e04488f28b33))))) (q (q (q (q (w 0x5922f5c6950bd5 0xc142b749119046 0x16643e94305860e 0x1a5c2d745998a8e) (w 0xa5a489c0510c62 0x15402c80ff03be 0x20141ce842b0832 0x1f8c085810d0f42)) (q (w 0x26439740598202 0xc2c1bb837d00b2 0x22a418282710976 0x209c461854b0a1e) (w 0x15243e085990fe2 0xdda02cc5470fc6 0xdf20efc42d0606 0x2f62878377017a))) (q (q (w 0x2f4138c30b1151 0x209c46180590e1a 0x15243e085990fe2 0x1660aa85470fc6) (w 0xdf20efc50f03bd 0x42c3d0429784e2 0x1c3404c821f0e5e 0x209c287837d017a)) (q (w 0x15243e085990fe2 0x151c02c874d0fc6 0x1f043f188c304e2 0x1662a385990fe2) (w 0x3e40728079019d 0x205c14a830f01c6 0x43408c872f0f42 0x2f608087e30f82)))) (q (q (q (w 0xa5421580ff0831 0xe7402c854b060e 0x1524413810103be 0x1f8c46185990fe2) (w 0x201445485470f82 0x1fc44138059017a 0x1f043f188c30b32 0x151c2a4854b0a9a)) (q (w 0x42c462872e817b 0x1fc428880bd0f42 0x2f602c85470b32 0x16405e882f0e19) (w 0x151c2cc87f10a22 0x143c04b829680b3 0x16643f888271186 0x151c3f185490f82))) (q (q (w 0x203425a8858817b 0x1f4c483874d08e6 0x1fc43e087e31186 0x22a2067c5470b32) (w 0x16643f887c10fc6 0x8840fc410d8a8e 0x17b43d0851103bf 0xdf409d807f0fa6)) (q (w 0xc2c408880d0ed2 0x43425784b50976 0x1fc441388c30a1e 0x1f8c2a487c10b32) (w 0x151c05e870d00b2 0x16c40284059819e 0x164483874c817b 0x16842e840598a8e))))))) (q (q (q (q (q (q (w 0x43634a85ca819f 0x173a138c48b0abd 0x22dc3344297834e 0xc3e1b9844a860b) (w 0xdce0eb81cf00b5 0x13c21cec2c708a9 0x58a20cc55f10e6 0xe84297442d827e)) (q (w 0x16c646a83608b43 0xd822cec2b10b39 0xf241b045cb89fe 0xd8c45a843a8b9f) (w 0x7fa2e8c33f0562 0xcb416f45ed8a26 0x203611085328cd3 0xa4234ec69f0d39))) (q (q (w 0x218a40bc0b911ce 0x7a40ff4827842e 0x18be31782e8905f 0x14f442cc3cf0ac1) (w 0x22a628c853090c7 0x80245ac66f0bcd 0x166c32348b7844a 0x190c30c459b8842)) (q (w 0x230e28f85148c8f 0x235628f84db08b5 0x2309c6930c25 0x15da2c3c6970b0e) (w 0x1a842ae49158a6e 0xd141fc8384922f 0x246e0b881329233 0x5e248ec1710325)))) (q (q (q (w 0x136c22e491f88fe 0x248e19584f09243 0xd7a492c33f0711 0x1592493c56109fe) (w 0x160a0d3c63f034e 0x74a2c1c5850a12 0x9ac02d41d383b6 0xcfc1b041db84da)) (q (w 0x140c1ad843e84d7 0x1616155844886b7 0x8de11e8511046d 0x158211ec67d0b69) (w 0x142c1cc45b58a6e 0x130427743938726 0x18fe26f857e8733 0x177233ec4ad0891))) (q (q (w 0xe122eec5af0d2e 0x142169c41f05a6 0xd6c1af45dd8bba 0x101c201889486b7) (w 0x101e2d885608807 0x24a61d983b10b01 0x134c31386990cf5 0x155411c44d385d2)) (q (w 0x24ae0b882388c4f 0x7460ec81d100b5 0x3d20ecc6ab0d1d 0x1aac2fd40f580da) (w 0x162e2c580008bf7 0x600088dd0b81 0x10a211ec23d00a1 0x37c46f468f881e))))) (q (q (q (q (w 0x237e0d6891e91bb 0xb32167c2a7059d 0xc7c20a42cd854e 0x138e19084e2882b) (w 0xd52161c2a50585 0xc7c20b43558552 0x53e012814e863f 0x542190c32109c1)) (q (w 0x940a94151804a 0x2a601180a882a7 0xcf2055c0230155 0xa94160431b8636) (w 0xb4615382d08583 0x29219ec51d104d 0xc4c19b40a5803a 0xcce1898332866f))) (q (q (w 0xb2a164c0210591 0x6c01a42cb8042 0xde00d8036806b 0xaf215cc29d0571) (w 0xc5c20442bd853a 0x102e18b840a8813 0xaea20bc31909ad 0xc4c19a42bb853a)) (q (w 0x135618c84d4866b 0x51a0a2c01f0289 0xa9c45e4147803e 0x134e18c84d289af) (w 0x1622139c1ef04e5 0x165c00b44e18626 0x16262d98050802f 0x1422cbc5af00a1)))) (q (q (q (w 0x16ec03540518b6e 0x1d62de807480d7 0xba2097c5df025d 0x193c1d742e98c5a) (w 0x141e3488506875f 0x4ba03ac6ab00e9 0x1aac1d7412f8d56 0x16be344861e875f)) (q (w 0x1a1a2d9c6890ce5 0x197c31045b78d12 0x16f632f864a8b77 0x5a035c65f00d5) (w 0x1a7c28340178d3e 0x177e34a861c8a0f 0x17c22fcc60f0bf1 0x1a5c2f945f18c1e))) (q (q (w 0x183e34b86788be7 0x16aa2cbc6970b2d 0x1a642df45ab8d32 0x162e34c858a8b7f) (w 0x185230ec69911a5 0x1a4c2e146158d26 0x178634985e08b87 0xba2028c65300a1)) (q (w 0x18042d342e98ca6 0x16b630085ac8b4f 0x17922eac6010ba9 0x18042ff45e58c02) (w 0xa96152800a8bff 0x2a175c2eb0015 0xa6c00542a98552 0xa9e153800a8537)))))) (q (q (q (q (q (w 0x2a176c2ed0015 0x1e9400546018d92 0x18863d1800a8c3f 0x2a316c7550015) (w 0x1f04005464b8e72 0x194e3d9800a8c9f 0x2a32fc7190015 0x1eb400546738f6a)) (q (w 0x1a1e3b8800a8cf3 0x2a344c6fd0015 0x1ec400546918f7a 0x2e3dc800a8d27) (w 0xbc2003c00705e1 0x1b3417840098012 0xb2614f82c885e3 0xb2214fc29f0595))) (q (q (w 0xc5414f42c9862a 0xb2e18e82ce853f 0xb42166c31d0599 0x1b2c14d42cf863a) (w 0xa9e01382a68537 0x187a00cc0190c01 0x1b4c17842d18da2 0x1806367862085e3)) (q (w 0x192a30fc6c10c59 0x1bb432746218d7a 0x192e37086528c5b 0x19ca327c6b90cbd) (w 0x1b6c33c46538dc6 0x19ce36b87888cbf 0x1a2233cc6c50d0d 0x1ba434846878d6a)))) (q (q (q (w 0x1a4636f86928d13 0x135a005c6e50015 0x3ac270431d863a 0xdf6152837c89af) (w 0x8fa270c0070ce5 0x31c11b469383ea 0x73c0eb826700b6 0x9dc2a98238839f)) (q (w 0x7d4176469583de 0x9dc120469783ee 0x1494165424183de 0x221cac393072a) (w 0x2252292c1710c4e 0x4ec0b246278906 0xe4196806a8d33 0x884451856a80d7))) (q (q (w 0x91412687508d3f 0x111c18582c08d57 0x146c3fb430b8896 0x90c38a46b58a32) (w 0x13c2355c6ab0e22 0x4ec47e46b9838a 0x1b0601987728d7b 0xa7e18a85b9053d)) (q (w 0x15aa2dcc1c109e1 0xfdc21046c98b32 0x1b3634f876c8d97 0x2392270c00909c1) (w 0x1c32746cf8066 0x1c36346d38012 0x152c25d86d78012 0x1b6e2b5856f0a92))))) (q (q (q (q (w 0x1b8600480070d0d 0x225c36381ed03f1 0x18ae0de862a8d8f 0x1092371c1eb0a29) (w 0xcac47882e106ba 0x187a372c03308ea 0x1f4a30fc0070012 0x46437246e98dca)) (q (w 0x177c32e86e88dcb 0xa3c303860b021a 0x2044374c1190392 0x7b404881fa8dfb) (w 0x1b6a39cc6910e33 0x225c34446db8f16 0x72423a890a8eab 0x123448047718066))) (q (q (w 0x15ac28881fe8f13 0x1e961a183608f47 0x187a3d6c0070c95 0x1ec63ad8767095e) (w 0xe60df80390321 0x5923d9c34f0a29 0x2ea3dac03308ea 0x225208bc02f022e)) (q (w 0x15ba3dcc3fb0802 0x177c34247bd8962 0x1f4e26385748f83 0x7e23fbc21710c9) (w 0x1fdc37a4827842e 0xa2435487d29147 0x234e2a1825b117b 0x23961de83c70c5d)))) (q (q (q (w 0x704246832b1161 0x15cc42d83849163 0x117c0d884e290b7 0x232c3bd44e388b6) (w 0x177c08686e491fb 0x1b96305865d0c0e 0x242e3fa813b0ebd 0x29e053831f0721)) (q (w 0x1db248fc8af09d5 0x20941b3492d8fee 0x24c632e8420925f 0x72408c86e5051d) (w 0x2400386789267 0x24043b949358eee 0x18ac09d8605115a 0x12ec25a874f0efe))) (q (q (w 0x152c02c825b126a 0x15bc2b584810a92 0x46408587248c57 0x24e609d843c926f) (w 0x24ee2a1825b1195 0x1daa315c7f70c55 0x18ae315893d8fee 0x18ae31587f70d99)) (q (w 0x127c257854b1269 0x1b363c1856f0ad6 0x24fe2e4882511e9 0x186a366c7f70d99) (w 0x24fc4874941915a 0xa42487c0890796 0x18ac366415782ae 0x97412f85888c57)))))))) (q (q (q (q (q (q (q (w 0x250e260845a8d9b 0x1632053c0a7072d 0x6c05b49458142 0x14743c34947803a) (w 0x2400549498a2e 0x86c296494b800e 0x1e443b9821b8a3a 0x253e12d8850929b)) (q (w 0x18ac4a8c7f70ef1 0x1524251856c8c57 0x255643884ea92a7 0x15da4abc2ab0621) (w 0x17840a3426384c6 0x27412a833c92b3 0x464372829092b7 0x1fdc3c246e58392))) (q (q (w 0x1882315c62b12bb 0x7fa4afc009000e 0x146c2d0496183da 0x1cf639e895e8b43) (w 0x18ac4afc7f70e65 0x98426585748c57 0x100413142618a86 0xc5c2b942638a86)) (q (w 0x405249638632 0xef41fd83ae8003 0x95c14443af8682 0x96414549658372) (w 0xa741b14967820e 0xbec1b149698542 0xc5c21142fb86c2 0xaa428a496b8626)))) (q (q (q (w 0xbdc17a836692db 0xc4c18c84ee92df 0x7400d80b88627 0x25ce1de842092e3) (w 0xa2a4bac0910d0d 0x1b824bbc2450226 0x1b8638085490a96 0x2ea380c129028d)) (q (w 0x10f24bcc02f022a 0x243d6497b826e 0x1eb640487db095e 0x12d43edc7dd1295) (w 0x12ec3ed47dd8952 0xce4215494b8962 0x1eb63ee87ac92fb 0x13824bfc4a90acd))) (q (q (w 0x1fc08b44e18faa 0x1c34447d583fe 0xcca3efc7df0012 0x20c1b149139226) (w 0x51c0b149818686 0x4a40b14983805e 0x4f40b2412982ca 0xb0422649858056)) (q (w 0x1622475c8eb130f 0xac4764989822a 0x1afc3a9889491db 0x25a444a47538eb2) (w 0x10cc4bd4759928e 0xa8414e835e928f 0x25ee0f6867892d3 0x262e1e8848f0ab9))))) (q (q (q (q (w 0x4b60ec812d0469 0x7660e381150521 0x8d637587bf1129 0x19da267c4cf0ae9) (w 0x1a1a24dc49b05d2 0x7ac343467783da 0x23ea4c6c1ff03da 0x22b441282b7027a)) (q (w 0x6e412e8288931f 0x264e08c82909323 0x1c5c44a4995837a 0x153c2be49978d6e) (w 0x140c22a499989b2 0x2676218843a9337 0x21320cdc19b09a5 0x141a4cfc53d0496))) (q (q (w 0x1082219c1e30866 0x9ba074c0e901e2 0x75e14a829903ae 0x112a218c4311271) (w 0x24432945078556 0x122444a49398e52 0x1a8431d835e9343 0xd4c0f685149347)) (q (w 0x91c0e488e086a7 0x22042b048e18a7a 0x14f412381190392 0x20e61e48838934b) (w 0xb844d3c5df0d41 0xac41e4832b0aba 0x26a624584710066 0x35a4d2c3c91349)))) (q (q (q (w 0x2172081c0c10206 0x2440ff485d8392 0x12440e084189357 0x1a3e1d0868e935b) (w 0xd041e189a30ac1 0x22408588f0935f 0x146c1d0852a9363 0x116c0d8814e9367)) (q (w 0x224a22fc51908be 0x26de05d89b580fe 0x15ca470c48b11c1 0x1304228457387fa) (w 0xb1c2c282dc9373 0x43432c458588da 0x191e32382de9377 0x23644dec87309d5))) (q (q (w 0x75e11081d6937f 0x13f421d894105c1 0xcc24589a90562 0x22042b249418656) (w 0x28c050858e9353 0x18a420285888b1f 0x7c40f982a4880b 0xd141a3881883e7)) (q (w 0xd1e2438430868b 0x21e01580870175 0x2f2218c90f1015 0x364076803f0b56) (w 0x139c16d403f81ae 0x18f433785af08a2 0xb1c2e888a70c6e 0x5e2076c2b1085e)))))) (q (q (q (q (q (w 0x32411d41798262 0x7d4495448783ee 0x5e60d481788ba3 0x214a0d4c2250f51) (w 0x267a31bc51b073e 0x16c604483d30b62 0x13c4405c5b70c11 0x91c363428d851a)) (q (w 0x214e084828a8d8f 0x229e3b5853d0f09 0xa42495c05912fd 0xfdc1ca49119222) (w 0x21d42234395813a 0x267e4dc857c90eb 0xb0a45fc8bf0585 0x1ed2184c3790612))) (q (q (w 0x16bc32d47b58392 0x5942e680b88cb7 0x15aa2e6c4730066 0x181c14349b987c2) (w 0x145c2a385149383 0x271640584ea9387 0x2d24e3c3a70a5d 0x272608583610c72)) (q (w 0xd841c288250c89 0x13fc2b949cb867e 0x19c42de86ad070a 0x1152338c4510cea) (w 0x16cc21f82dd02b2 0x191432488ad0b5e 0x115608c828e82b3 0x1d422d9c82506c1)))) (q (q (q (w 0x123427546758db6 0x1b6e43e828e8d5b 0x15fc1fb82550846 0x12042b447518afa) (w 0x11942178158939b 0x273e113853282b3 0x1aa422a49d18752 0x10bc337845093a7)) (q (w 0x1106281844093ab 0x1f4c2bc853f0f71 0xd241bb49d7898e 0x276e19f838493b3) (w 0x13b6147880b09d9 0x27762cb85a90079 0x138c4efc4a3088d 0x3f403b80a893c3))) (q (q (w 0x108a4f1c3970722 0x93c14449e58656 0x11a416382de93cf 0x21e643c856493d3) (w 0x2e22d9c5b30cad 0x24524f5c28b11ce 0x21ec2b049ed90ce 0x132c262889490f7)) (q (w 0x120c29c855e93df 0x97412f889493e3 0x27d61d388a093e7 0x14b24fbc21d1105) (w 0x267a4fcc51d043a 0xfe444a499f87ee 0x20d432243f987fe 0x191628b852e87ff))))) (q (q (q (q (w 0x27ee0e3811b0521 0x15824fec53b0ac1 0xffe29d891907fe 0x27fe3e984c712a9) (w 0x17b604c85ed07c5 0x1f0627887c105c1 0x2806041808b0b15 0x25542ba40b7816e)) (q (w 0x280e1cf852a92ab 0xc7a1f1c09907c5 0x278c07e83790762 0xe7c28d863710ee) (w 0x226c21040fd8692 0x6bc0a7431f8aee 0x28161e48420829f 0x3ec2c04a078232))) (q (q (w 0xe4c28783510152 0x210a504c40f0722 0x133444a4a0b8442 0xf2445c85ce941b) (w 0x1b1a45cc835104a 0x118c4ff4a0f844a 0x102e328840a93ff 0x284629c84890abd)) (q (w 0x284e1a4839f06f1 0x21ae1cf822510d5 0x108a50ac5191059 0x15f250bc06500c2) (w 0x12bc2b64a19881e 0x184415c4a1b87e2 0x35421245878b0e 0xf144fe40d381a6)))) (q (q (q (w 0xd8c281843a81ab 0x14e4242855e93fb 0x287e2e5855c943b 0xe6c1c883a30151) (w 0xa9c32f840f0a42 0xbc400380090552 0x154429087b28747 0x6ac0d781328f67)) (q (w 0x13f4281885a8357 0x140e16383fd0ce2 0x138a103c20f040d 0x1b4a107c51910ea) (w 0x7a411d44e38e3e 0x1b4e29b88588ce3 0x160238fc3cf10f5 0x2aa42dc40d0aa2))) (q (q (w 0x46447840ab81ee 0x10bc231845290eb 0x16ce2d9842088a7 0x288621784630879) (w 0x24c1524a238916 0x22ea1bcc37906ee 0x7ac33c4a25849e 0x1c64514c1f9144f)) (q (w 0x15343384a2b8e26 0x192c0488726945b 0x2241e98406945f 0xf4c0d383609463) (w 0x1ea449e41a78112 0x28d63d486c69467 0x27fe29b848b13fd 0x19de0fc88970ced))))))) (q (q (q (q (q (q (w 0x16ce08983cb0b65 0x134612e84d10ae9 0x824337813f08a5 0x27fc27582550d02) (w 0x114e263848b08c6 0xe2203dc07b0155 0x1dc10540ab9336 0x90603d824080ef)) (q (w 0x289a43cc8790849 0x94106499b83da 0xc241bd40258046 0x209441a89268613) (w 0xf3c089887886f7 0x249e1c6857c90f3 0xa3608c832b0519 0x14522dec5bd0cd5))) (q (q (w 0x11ec2b44a2786aa 0x16042be81b30642 0x9dc2bf4a378a8e 0x26445b4a398aa6) (w 0x1194217839c9477 0xcb408d8424873b 0x1c7e128871e947b 0x25ee44b897b03f1)) (q (w 0x28fe23484c70a05 0x2242166c0270599 0x14a403d4891804a 0x290e253856e9483) (w 0x10f621784650879 0x89438c88970c59 0x291e303828e948b 0x1f8c00480070c59)))) (q (q (q (w 0x292647380b48fc7 0xb6e195846905b5 0x8fa525c4a70ad1 0x1fc4454a4d82e6) (w 0x27261e989c89117 0x18b2527c50d118d 0xb2a070c0e10192 0x9c16742cb804e)) (q (w 0x1b5e3c586d6859f 0x1f7230fc75b0c3d 0x129c4a5475b8946 0x1f7604a89748f17) (w 0xa7a3d8c78b0f61 0x15041d740218042 0xebe0f689aa853f 0x16724a5c5211431))) (q (q (w 0x14ec4d7459d88ca 0x92e125886292eb 0x1aa292c1f50a49 0x14a4053406b8222) (w 0x44638e8996814f 0x3b211ac7e10469 0xa841a240ed88d2 0xd1614e85868543)) (q (w 0x1ee2294c25110f1 0xc5c2014587862e 0x101618b84048807 0xfe22c7c01d0b1d) (w 0xc644f743f9862e 0x218e23a88b08f73 0x165c31884c70669 0x162430a82c905ea))))) (q (q (q (q (w 0x74210841f00ce 0x68c1c380ef0632 0x1a9432e82d31196 0xe14350863b06be) (w 0x15cc321833f07fa 0x14dc2b0869b10ce 0x154436b40678792 0x14aa0d1c5530a9e)) (q (w 0x11bc4a042c9859e 0xb4e09d8862859f 0x266a2b9c0891391 0x2524295461583ce) (w 0xd244f183088daf 0x20ae415816290c7 0x246a34cc4730d31 0x1994480487983ea))) (q (q (w 0x22c603f882e8ccb 0x27023aac7190ea9 0x177408e48cb8bd6 0x12ac24e87de823b) (w 0x44c1fe831e8bbb 0xf342b24901879e 0x21044f686029237 0x8f42e280a49283)) (q (w 0x265e0f48616847b 0x24d24cdc49f0ad1 0x15a450d83df093e 0x32c11d49ab8ad6) (w 0x24433c49af8aae 0x1a4e2aa86929383 0x27264128835143d 0x24d24f1c4470efd)))) (q (q (q (w 0x3740cb49ed895e 0x13e418384f493df 0xb4e15882d2860f 0x247a27cc3e90d91) (w 0x12d449a46c9898e 0x247e2a689530ada 0x263a3d2c0830f49 0x1a5c467498f8116)) (q (w 0x7ea34bc0cb0aae 0x28fc3a648cf83d2 0xc43344a198e92 0x15a4186856a8cd3) (w 0x110a528c547143f 0x11cc3e74a538916 0x11d43e54a559012 0xa0252aca5508e2))) (q (q (w 0xc0d58193039e 0x1df252bc17103ea 0x28643a348fd91fa 0x28663a1873b0e82) (w 0x2252cc4b90011 0xa0252dc4bb094e 0x155407c82730356 0x2413382790d26)) (q (w 0x1a5c0fa80430082 0x2962133c1710006 0x11bc3a24273894a 0x2002252c4e514aa) (w 0x65252cc7430392 0x27fc3a3427384e6 0x1d163a287490e9a 0x7324ffc54d110d)))))) (q (q (q (q (q (w 0x736001891d03aa 0x14920a4c14910f1 0xc34b804304ce 0x99e0fa861683ab) (w 0x75443cc1cf0325 0x1b3252ec00302e2 0x7540ca495992b2 0xc340714a5f82e2)) (q (w 0x297c52d895c94c3 0x4ca531c0030d2e 0x29960fa8171029a 0x5c40ea82730efd) (w 0x299e53280030d2e 0x17a441288ad13f9 0x1dcc01982b102c6 0x1de404a86f513fb))) (q (q (w 0x4cc072813f00fe 0x122c0e4847100da 0xa04292830d0326 0x29740fa805700aa) (w 0x99c5318a6714ca 0xc34b817103aa 0x4cc0d281e080ab 0x5c40fa80550326)) (q (w 0x15652e814903aa 0x1bd43b982cf0ef9 0xd5411388dd0d1e 0x144618a29105e) (w 0x154c11c827b047e 0x1b43bc81f502e2 0x298c5338a650326 0x9e434b81d504ce)))) (q (q (q (w 0x7d40b885530472 0xadc52940578006 0x152036c471027a 0x1a5c00484a100ae) (w 0x1fdc0a940558006 0x7d402a81330356 0x1a4c06381cd0a4a 0x1a5c00481d502e2)) (q (w 0x1a543a240558006 0x4cc0d581b502a6 0x9540b881f50326 0x39604a820080af) (w 0x129419589c91165 0x1a3c3a1873b0792 0x1fc46e851506aa 0x7fc28f873f000a))) (q (q (w 0x64c52b81b501ea 0x7d402a805714ca 0x1554139826714c6 0x1a4c06381cd0a4a) (w 0x128424081d502e2 0x15600186970012 0x1f3c08c80331055 0x14541aa868f1002)) (q (w 0x2543848a550a3e 0x295c0a981ff11ba 0x9542aa8267000a 0x6ac13980550e92) (w 0x14940c980f5036a 0x7342508133027e 0x1a5c0048693018e 0x7d40b881d50006))))) (q (q (q (q (w 0x21e43ce40558fee 0x2425081d502e2 0x15e02a80030d2e 0x8143d084530f35) (w 0x7d434a814d0406 0x1e5c1678790812b 0x1be446e83550d1e 0x14113882f1186)) (q (w 0x54c0fc879303ea 0x298c3cc809514ae 0x15c2aa827304ce 0x1a4c06381cd00aa) (w 0x64c07a81b50356 0x24099852503aa 0x7d40b880030d2e 0x5c40018193039e))) (q (q (w 0x21e439a405783aa 0x31c0e6805500ae 0xc34b80090d26 0x7540ca81d502e2) (w 0x6940a9405582e2 0x7540fa81930266 0x2560aa805782e2 0x8dc06381cd0e65)) (q (w 0x25604a817103aa 0x7340ca80c714c1 0x25448e80f500ae 0x154001817103aa) (w 0x2563648a2080af 0x299c02bc7f700ad 0x1bd423889fc818f 0x120453287790f06)))) (q (q (q (w 0x4cc09f81b504ce 0x1540638a5f0966 0x5c40ea819300ae 0x1fc0fa81f9044e) (w 0x5245328733105e 0x89444b405580ae 0x279c41b88ba818f 0xf244d44133849e)) (q (w 0xe841664149849e 0x64e1f4856a82a7 0x26a20cac21f112d 0x20b20d2c113079e) (w 0x205429641ab949e 0x73e0e18894839b 0x1dda0eac2130f51 0x8840e642038fee))) (q (q (w 0x77e28681de840b 0x148450442138a5a 0x79c10a81f884cf 0x9ce40584ee842b) (w 0x2312140c491137d 0x290410342b783d2 0x94442e42078412 0x114e03c882e859f)) (q (w 0x2252250c4910abd 0x72414442f785ee 0x1436247856489df 0xa02292c2c70709) (w 0xb1c16d4281838a 0x9ce139828e85b7 0x13a62ce88af09d1 0x832347c21d113d))))))))) (q (q (q (q (q (q (q (q (w 0xfac271469383de 0x18c234ac3ef07b6 0x170c052460f8c1e 0x1a5e26089c48b87) (w 0xdda364c2c510ed 0x129c3f14745917e 0x80c08f477787be 0x16e101805a823f)) (q (w 0x9ba0e8c20303a1 0x80c13c426f8406 0x3d610180f484f3 0x220edc20303b5) (w 0x80c1b940098406 0x1e101800686e7 0xe8a0ebc20303ad 0x80c52d43a38406))) (q (q (w 0x74e10181d28f27 0x15a3cbc20314cd 0x80c02a40578406 0x80e2a3888680ab) (w 0x1f323ccc36f0891 0x1d1a3cdc47308ce 0x11963cd873b08ca 0xa1a3cdc1c51325)) (q (w 0x3bc05c47a1836a 0xf7c253873c9017 0x20ae02c8886902b 0x8e0118027072d) (w 0x2322013c14d1121 0x136c4a5439783de 0xafc25c844890ef 0x1c00482a48893)))) (q (q (q (w 0x1a4243cc2bf05e2 0x2762443c0070012 0x197a0f9c51503e6 0x1452448c0070012) (w 0x21e4225489f86a2 0x842459c551115f 0x24d2108c27703de 0x17f245dc3df07e2)) (q (w 0x137c23048bf81e6 0x137e2a3857c88c3 0x15a439787770ed1 0x1f8a3bbc56b143e) (w 0x26f42af48c387be 0x247643e82909193 0x15fa4dec2cd11a9 0x129c44349c58a8e))) (q (q (w 0x205439849d98ec2 0x2432548158e1e 0x1c34349fd800e 0x1544209857c9413) (w 0x18fe2a7863e9443 0x28a62a785510011 0xfac504c0091411 0x293e049896c9483)) (q (w 0x2332013c005004d 0x1aa449d48cd8132 0x110a354c25b12ee 0x14dc4804a53860a) (w 0x44c29b871e9203 0x15342b44a5787fa 0x2976084842094b7 0x22b4412835b11e9))))) (q (q (q (q (w 0xff44ed435b8562 0x414087858891eb 0x1b360e386cc820b 0x47238fc1130e3d) (w 0x1524448406180c2 0x224624f88c2823b 0x197444a8325083d 0xffc35281090236)) (q (w 0x14dc1fe85b510f6 0x230e1588158883f 0x15d426884cd0b0d 0x297e12880668b0f) (w 0x25ca1bec2a906f9 0x1a54390497387f6 0x298616383348d2b 0x41414586cd0521))) (q (q (w 0x13042bc41059322 0xee61dc83548d9b 0x23da531c1c911a5 0x96c3b54a6580fe) (w 0x299e02a86788ed7 0x1802534c4a70e9d 0x2182535c4a7000e 0x250c2ba486183d2)) (q (w 0x29b60de89e69287 0x29be29b898b0f71 0x15a2072c22701c9 0x1e0451f87830952) (w 0x1b1a538c7731106 0x156c1af4a73919e 0x20f641e85b48ab7 0xb1c0e482ad0335)))) (q (q (q (w 0x23d42bc828f06be 0x190c433860d104a 0x198432b853f0a82 0xcfc210831f0caa) (w 0x1dec3b983cb07fa 0x66e089876f0ef2 0x29c40fd8a650efd 0x195c412822703d2)) (q (w 0x1dcc2a683fd10d2 0x66c3b587790ef6 0x20f20cdc3a50e26 0x297c3bd442184a2) (w 0x66c38987790f0a 0x1ccc0728215074a 0x1df410a876d042a 0x1b6c4f240e5842a))) (q (q (w 0xea4072419b8392 0xe96032842481cb 0x14c22a0c8370da5 0x293400346d3844e) (w 0x1382064c1f70192 0x287c2b483df093e 0x146436941f78ad6 0x39607289ce8db7)) (q (w 0xa2a066c0f90199 0x278207cc2510a82 0x7ac31045418a32 0x3e608980f8907b) (w 0x8fa434c8ab0f05 0xa2a066c239019a 0x25ea47ac113049a 0x39610a80e50446)))))) (q (q (q (q (q (w 0x85618c83170af1 0x46c14780690849 0x46e2008a5c80d3 0x11bc246832b0d71) (w 0x18ec220835e8447 0x110635083198cce 0x1dca35cc30b0efd 0x1e043c1877b147e)) (q (w 0x225c047862c92f7 0x1ee2072c0e5044e 0x107427649e18802 0x131c4eb85790376) (w 0xf1c19484248377 0x7de2a681f6883b 0x1082015c02b0175 0x28440e7457987a6))) (q (q (w 0x15d44f08576839f 0x27862a6856a93af 0xcd401b85a70c69 0x2ec032896f05ae) (w 0x228a526c367084a 0x6f401f4a5d81ca 0x26440ec801305fe 0x3641b382910516)) (q (w 0x4342eb88250c0e 0x293252fc0890b92 0x21f41454a4d801e 0x29960de869890fb) (w 0x18742cb853f099d 0x133e19a86330c62 0xc6617a82f90631 0x133a1adc47306b5)))) (q (q (q (w 0x19d229fc2d713ae 0x35a33ac56b0a9a 0x20ee12682911076 0x1d3a538c00d13b9) (w 0xa7429f486990d2 0x2ec1b385cb12de 0x207429fc971042a 0x29d6212897303d2)) (q (w 0x2ec03f889310d1 0x109453a833100ca 0x2094086865d0236 0x1814303860b10ce) (w 0x153408c828f0c06 0x1ccc0e4886894eb 0x2094086853e94ef 0x180c302860710ce))) (q (q (w 0x29da53cc42512e6 0x7a42a687f7118e 0x20942e548c794ea 0x46c18f865714eb) (w 0x26ec05d411b8802 0x10744b489d69377 0x29ee2a1831f07f6 0x29f638988bb0add)) (q (w 0x29fe2a585490f62 0x29ec540c89310d2 0x25c453c807f0112 0x219c412810d0cba) (w 0x180c30286070c16 0x29ee2a1831f0802 0x2a0e08c8a77051d 0x46414781c90e65))))) (q (q (q (q (w 0x253c53f8a82950b 0x1fdc542811914f6 0x464463893d14f6 0x8943fb8a2a94ff) (w 0x46453d894f14fe 0xa3a463c8c7127a 0x72e0e583311206 0x72c03f80891501)) (q (w 0xe9405d49038232 0x181c305810d0cba 0x235c4dd8068874b 0x4644638903074a) (w 0x1540488620918f 0x19d2310c70f0e62 0x8bc31546758776 0x1c5c048829a91af))) (q (q (w 0x1c5e1128a2a8537 0x235e2ac87f711ae 0x19d2481c4c50eb1 0x231c1e583bb11ae) (w 0x314096467594ba 0x18a42c685d503c6 0xd64449876f11ca 0xf2c03f808b0106)) (q (w 0x3162fd83bd078e 0x45c0e3810d148d 0x3dc19e41178232 0x3de06f88dd0e26) (w 0x1fdc3a785d10cf1 0x1534516882f00f2 0x95412d893d025b 0x26ac38941e38cea)))) (q (q (q (w 0x46c53c43598f06 0x46e305865d0232 0x1ccc1dec9330ee5 0x52c49c43c78fee) (w 0x28ac0dd851d041a 0xf1c06382250536 0x46c1dd856d0902 0x219c10a81e90a9a)) (q (w 0x197420e89710c06 0x43405a809d0c16 0x6ee08c807f0c0e 0x24e433c814b0d25) (w 0x1e44af80c7044a 0x131c0b386b5047e 0x15b424084ed0316 0x285c02f83bb07fa))) (q (q (w 0x6ec0e58331022e 0x197405d80b5013a 0x181c30585f7021a 0x4640e2828f0c0a) (w 0x20bc03f81e90a9a 0x62e3fb83588297 0x6420a5c54d0296 0x72c21289dd09ce)) (q (w 0x17dc301808b018a 0x181c08689710c0a 0x182c32e841d038a 0x31608c82430516) (w 0x240c08b87170e65 0x98420e84c5018a 0x98c10a8605104a 0x150c30188670aea))))))) (q (q (q (q (q (q (w 0x19744b98607021a 0x464121828b0c16 0x15244f68a7c818b 0x72e1ac87830a96) (w 0x52c49e87f7018a 0x52e1d2811a818b 0x31404483cb11ea 0x3dc2b540c58232)) (q (w 0x3de2a68a2d105e 0x195c05d8a4d06cd 0x17642eb810d0c76 0x20ec06b81c5037a) (w 0x3dc04483cb049a 0x96c49e8a2d017e 0x4640f180c504aa 0x52c42840c594ba))) (q (q (w 0xf2c044825b0232 0x52e524828e81ef 0x1ce20f1c7f70ef9 0x78a106c0c7044a) (w 0x93c41c40c5818a 0xc6448b42158a6e 0x11042ae42618926 0x225419a84850562)) (q (w 0x14dc4b9842504c2 0x98e2ca86350792 0x124c242829f1129 0x20d43d2855d0186) (w 0x98c32a8657104a 0xf2429b80bd0ba6 0x18a42e180b88633 0x98c249848500ca)))) (q (q (q (w 0x1f72032c973084a 0xf24032433180aa 0x29cc19886f280cb 0x1bd2198c24f0d8e) (w 0xcc43774335842e 0x45c29f433184a2 0x209430188670232 0xd66303810d0c0a)) (q (w 0x1e12015c08b0055 0xf1e06283a5842e 0x1574267804700c9 0x20d41ad810d0106) (w 0x1814303835910ce 0x10041fd83170c06 0x1094130831f07fa 0x1961e485370232))) (q (q (w 0x115403481b90631 0x20e4123842100ca 0xf2418f8401062e 0x1dfa032c1190a6e) (w 0x13940328069908a 0x8543a7876f0d86 0x1941de878280cb 0x120427a878280cb)) (q (w 0x157426081b50392 0x183441a857508aa 0x1954330865710ce 0xf2410b873300ca) (w 0x28ba032c2250a6e 0x986393876300aa 0x24f40f4806503f1 0x297429b8839048e))))) (q (q (q (q (w 0x1e0a032c5710506 0x1d3c131c26300d2 0x9740e381bd0392 0x1b0c112873304be) (w 0x46410b87750ede 0x52417c89a086b3 0x97c12e82628293 0x1dd43b786c30232)) (q (w 0xbe6195877284c7 0x9740a482630e9d 0x1dd43b786c304be 0xf2408c842512e6) (w 0x52451e87728293 0xf24212835905f2 0x1a20a4c2170232 0x97c12e87830632))) (q (q (w 0x1dbc361811904b6 0x262c31340698eea 0x174c061829f00d2 0x97c12e825b017a) (w 0x15743ba876f0d86 0x93c3a782510a6e 0x1e943ea83c90b6a 0x195c0678825106a)) (q (w 0x1ccc0a486550cc2 0x7a41e48225042e 0x1da034c25b127a 0x9543bf864b0a3a) (w 0x30e12d8a3280ef 0xa0c52e806500d2 0x7411e40658ae2 0x3dc3aa872c80d3)))) (q (q (q (w 0x39438587a9127a 0xa0c1ab80c500ca 0xd5c03283c70ae2 0x134a032c5710506) (w 0x275c2c3819d08f2 0xd9c28282ad0462 0x1a8431d85fb0b9e 0xfec352865d147a)) (q (w 0x219c29b825b0aea 0x24541e485b50d36 0x1fc3d4893d04b6 0x219c37f86f51126) (w 0x1bec19885b50d36 0x15c414180e50d66 0x28d441c40c58792 0x30e29b80c50186))) (q (q (w 0x45c0ad811b08a9 0x15c40728334818b 0x2e20a4c0c30506 0x264c3d2815b00d2) (w 0x1834067863b03b2 0x19c2da86a70d42 0x299a033c1190792 0x7fc3a787130122)) (q (w 0x7a4033824f04a2 0x97c3b587750e66 0xbd424d406784ba 0xd9c21284770872) (w 0x19640e4857512d2 0x115443388251392 0x46c2e385c9021a 0x188406281170176)))))) (q (q (q (q (q (w 0x24f40f481ff00fe 0xc7c123831707f6 0x19c07c8839042a 0xf2429b8225042e) (w 0xebc33c40678232 0x316389805500d3 0x19c0a440f98e9e 0x23aa033c0650186)) (q (w 0x4ec3bf40c3895a 0x1e41ab809a8293 0x4b448f814882b7 0x95451680cb01be) (w 0x7fc0ad81e903fe 0x85c3c28733145a 0x24f40f487a9044a 0x25aa096c25b04aa))) (q (q (w 0x19c09641498cba 0xa0c2b880e500ca 0x56e28d882c825b 0x297210ac89b13c9) (w 0x1e12118c2830ae2 0x19e0e6821700ce 0x210422a817f14ed 0xf2c0dd81ca847b)) (q (w 0x85c112823d0236 0x1fc08b80670a9a 0x4b403281e903fe 0x1722032c231039a) (w 0xef40e54117925e 0x19c032893d01ee 0x8c40e68217025a 0x73410b82250e66)))) (q (q (q (w 0x19e10b873280cb 0x27c0a540f7844a 0x1940f1409f8106 0x46e08a80bc80cb) (w 0x252096c1d50ef9 0x158204ac13b091a 0x156c2ce414b8786 0x73619f85248377)) (q (w 0x268c118c2511099 0x4ec529423d87a6 0x1ab2131ca25092a 0x199c2ce429f838a) (w 0xab651284950d42 0x159a11ec33f0479 0x54c45442f587ca 0x72445e42f9841e))) (q (q (w 0xcc641b82308633 0xa0219ac25110ba 0x11ac04a4281849e 0x26c4473885c812b) (w 0xd6e085857886b3 0x28ca14bc2970169 0x1e0c3c08a3514c6 0x20f40fc43bd90ca)) (q (w 0xef439943c78e32 0xef6432878510ca 0x24f402b89c1105d 0x1c4a20ec71314c6) (w 0x24f402b806980d2 0x1d3c389841d048e 0x131c37a8281066a 0x20ba20ec53708d6))))) (q (q (q (q (w 0x1a02bc0571272 0x1e02064c0c90aaa 0x10761138217083a 0xc4e4b188710625) (w 0x108601780331225 0x1e0a20ec41d0779 0x10761de841d042e 0x19a220c621105d)) (q (w 0x58a20ec3bd083a 0x10741d244778066 0xeac36d43a5877a 0xe9403287f70dea) (w 0x10760f78826877b 0xc4e18984750f85 0x6c058896f0841 0x58c00f89588843))) (q (q (w 0x11c44a384190842 0x18ec2f8825f04ba 0xa440ec86a10cce 0x14dc2af86a70c1a) (w 0x53403b449b8392 0x146410b820903f6 0x126a03bc1ef04aa 0x10b422e414d8916)) (q (w 0x26fc20c84c10842 0x1a8431d86a70be2 0x83a0fdc5370abe 0x85c17c442d82a6) (w 0x96c49e857100ee 0x19420d844f029a 0xbe623a877280ef 0x1a9c306829103f6)))) (q (q (q (w 0x9740e485370abe 0x164c032841b04be 0x106c0a680770efe 0x1de28c844f00ca) (w 0x1d3c034c05500d1 0x93c3fb80f8829b 0xe9412d893d00ee 0x1de1de8537066a)) (q (w 0x7ee02a8a2f105d 0x111c24dc7f70efd 0x20d446c84810916 0x12b60e482890c0a) (w 0x82267c6650f69 0xa3c16e8403020e 0x219c30685df122a 0x8634d86a70d42))) (q (q (w 0x22542c68107013d 0x842ae83c30c52 0x1f0409b8327065e 0x131401982b1099e) (w 0x72423889550996 0xa8c21d40218a6e 0x178c0a3409f853a 0x10840b1801f00a2)) (q (w 0x251c2788107022a 0x18ec33385b7051e 0x1a84351860d0be2 0x724032841b0d4e) (w 0x260c199401f88e2 0x18bc30e85e50c66 0x1314032841b0042 0x7c2ae83c31316)))))))) (q (q (q (q (q (q (q (w 0x17ac29b89550996 0x22b44a3806d0c0e 0x18242db84f10c0a 0x27c36181c908e2) (w 0x862388605115a 0x14602a829b105d 0x44402886c314dd 0x841478107022a)) (q (w 0x7c4c5855d0786 0x255426284cb0e9e 0x14dc19a81c908e2 0x1c9c0fd8762803f) (w 0x84245801e8043 0x187200fc537066a 0xcc19986330ede 0x58c27883c3005e))) (q (q (w 0x17ac2db898b0aba 0x18143038609106a 0x8629b8955098a 0x16dc0b1842109e1) (w 0x1a8435185f10c76 0xebc15340518d4e 0xf0c3a981110f2e 0x454028898b0aba)) (q (w 0x4fc010828f020e 0x1314265845b08ba 0x19420d89550982 0x10dc29b83350392) (w 0x112c25c82c08043 0x11d43ab406d888e 0xd5c28c802100da 0x24f43fb801f0b26)))) (q (q (q (w 0x1dc256824f048e 0xc4c1de83a5089e 0x1cca00fc5370392 0x8612d893d083a) (w 0xd6c3878067078d 0x7e1de801f0042 0x42c1e98a5f1361 0x7c3fb87828043)) (q (w 0x19e28382dc803f 0x262200fc01f12b9 0xac411e406d820e 0x27e1d589ce80ef) (w 0x44603287f70dea 0x1dcc3bd80770e25 0x89c37a40778efe 0x22414b8230828f))) (q (q (w 0x94401041fb8216 0xa8e0ec858e8537 0xb842da8a1d05ed 0x1a6c0ec89671322) (w 0xa9e01986030c32 0x186c41288ad0375 0xac419f82c705ba 0x1dc11e80688377)) (q (w 0x8f63b982b10ef6 0xab43a7829b0189 0x1e043ba86c30ee6 0xa8a14dc76b0efe) (w 0x18344c7843309a2 0x188c30d893d10ce 0xb7411e89250c32 0x1dd43b7874f1186))))) (q (q (q (q (w 0xcc19f8537058e 0x1dec3c082b104c6 0x15c3b2423d8ee6 0x6ec3bd40578e52) (w 0x24f402b87730066 0x119411e824f048e 0xa6c4d9877f06b6 0x15e08887f700ca)) (q (w 0x4a405e858f016d 0x183406785f103b2 0x161424088d8816f 0x2da05ec6230d4e) (w 0x6ee2f881bd11da 0xcc42280bd0e9e 0x1b0c3b7877308da 0x97412f87810eea))) (q (q (w 0x1d3c0da80c2847b 0x2f43068a6d0512 0xd5c38987730066 0x1e0429b833f1462) (w 0x1944d9877b047a 0x30e422874e817b 0x30a11ec3af0cbd 0x15c3fb80bd049e)) (q (w 0x3e200fc111003e 0x11cc158802104c6 0x1dfc3ba86c30ee6 0x4cc3bf40218ed6) (w 0x14dc03b4057837a 0xa9c4338942817b 0x1b0c3b78069127a 0xd6c28c85370eea)))) (q (q (q (w 0x1dcc3a782b112ea 0x8405e8057059a 0x1dca010c3570616 0xc2c3bf802108e6) (w 0x53403b402186ae 0x93c1238251127a 0x1fdc4d9830b0042 0x8629b806506ae)) (q (w 0x1ac416e83831229 0x8400f40578c46 0x7e4ae895f0222 0x187a010c3e913c1) (w 0x128c1eb84e3049a 0x1a62b4856b143e 0x1de25383d709c5 0x18aa05ec42d1119))) (q (q (w 0xd6438983e913c2 0x24d2099c55906ae 0x15a450f83b508fa 0x7a451682390ad6) (w 0x53612a876b0a9a 0xf5c49a824d14d1 0x15ac2b48a1f0e26 0x24d2131c54d0042)) (q (w 0x290c2b7854b0976 0x1c4c3a783e90326 0x98c49e82450486 0x4ce3fb87830266) (w 0xa6e4d888e7129d 0xa8e1f284bb0add 0xa9e2a4854b09c5 0x1de2b580770ad1)))))) (q (q (q (q (q (w 0xa9e35582a3054e 0x44400f813300c9 0xab63fb87728267 0xb063ab879314d5) (w 0x1d3a099c1330559 0x242c09d85a1042e 0x209445688f711f6 0x11cc04489b10b92)) (q (w 0x23e42b742e18562 0xb842e484b1104a 0xb8615880891362 0x139417087f70395) (w 0xab4032801f0936 0x1ca2099c1110266 0x138a170c72b14c6 0x128c1eb875b06b2))) (q (q (w 0x842b4856b143e 0xa8c4c342f78a9a 0x234c3294313896e 0x1d6c00380090392) (w 0x254c2b7854b096a 0xa6c17083e90326 0x15c405e82f7127a 0x15340108068817b)) (q (w 0x152c25a861e8043 0xfa40c989530ade 0x8449e86ab0486 0x2f415640218626) (w 0x1a61ab80211042 0x444032801f0266 0x41c08d401f92be 0x7e0d5801e80cb)))) (q (q (q (w 0x18205ec24714c5 0x43c14840618036 0x43e0a982c8820f 0x1772088c1eb0c2d) (w 0x147c230411b8952 0x54e28f863e8267 0x84214dc523072d 0x145c4e242118a46)) (q (w 0xbde2908a2085c3 0x2052189c5470ad5 0x7c4013430d861a 0x7c64ff81f6804f) (w 0x29c2070c05501c1 0x11a4274405f80be 0xcd61df83fe83ef 0x9a0e7c24f039d))) (q (q (w 0x6c02f40278a4e 0x2560e0809480bf 0x3320dbc1b7039d 0x244b641cf82e2) (w 0x1f603e83b886b7 0x10fa1cbc13b099d 0xa021d2c59d0302 0x1582140c46b098e)) (q (w 0x119c217843f060a 0xee60498686876b 0x15c4141809f01c9 0xb5c278409f8cee) (w 0x17ac2db844302ca 0x18143038609115a 0x322072c48d0276 0x51a064c3ed07ba))))) (q (q (q (q (w 0x12bc3704147842e 0x27a1dec56f0ad6 0x24244fd409f828e 0xcd426689f30cd2) (w 0x107a1e3c2c70a06 0x140c1e384cd079a 0xf1e12e846d058e 0x15542ab887906ed)) (q (w 0x71c08343778a1e 0xf3600f8950820f 0x41405c81411289 0x19bc30680cf073a) (w 0x16d415a869b0d4e 0x42c0198537076a 0x100c4f98914820b 0x19bc4338451099a))) (q (q (w 0x5840a0858e876b 0x171c2f380870172 0x4141e283d5076a 0x42c48881b9038e) (w 0xb1c0198467085e 0x35424989f2820b 0x85c4624161943a 0xff44a043b583ce)) (q (w 0x1c921e3c3c7078b 0x231438d43d5876a 0x18340ab839c87ff 0x55e34d86a70cde) (w 0x5642c680a10711 0x10e424986290542 0x55c2af8a1d01aa 0xb1c09b813d0216)))) (q (q (q (w 0x20d40b0855e81ab 0x205c05c81c70b92 0x55e085853713d6 0x1dbc36181050ef5) (w 0x1b0c06a41058eea 0x35608285370ef6 0xf1c3be83a70bd9 0x8f2082c6c30e26)) (q (w 0x35408287230222 0x35604f87750ede 0x4161cf851b10c5 0x1fdc08280d50ee5) (w 0xf34056844f0596 0xe9c44640d5813e 0x5861cf88a082b3 0x1df20abc39502ad))) (q (q (w 0x5640e3c77b14ae 0x44422f423d8f02 0x8f43c081550e26 0x55c38f423d859a) (w 0x1dd43b786c30efa 0xc220abc0330a6e 0x43c0ab87130132 0xd2428d81050046)) (q (w 0x2b43fb823d073e 0x55e06a809f079a 0xffa11ec3b50e35 0x1f1c0ac87c914ae) (w 0xf340b0821703ce 0x3540ab87cd0ee6 0x55e1da870e81ab 0xa861d3889d0e65))))))) (q (q (q (q (q (q (w 0x1c92184ca3b0e45 0xadc389420d841a 0xf1410642b78ed6 0x71c11282b70612) (w 0x71e1508733013e 0xf32106c3a71139 0x71e3fb80d5038e 0xb2c45482250e65)) (q (w 0x1fdc0e3839f020a 0xf3404f80ad01aa 0x108c32d82de81ab 0x24641df859a820b) (w 0x94412780f8838f 0x9444cb87128543 0x1b3c4848454856f 0x1fdc15b43098392))) (q (q (w 0x354123893d079a 0x7e4112844081ab 0x35424d439583d2 0xf16437868881ab) (w 0x25721e3c1bd1221 0x222c16e40d581aa 0xcc08685df10ea 0x65e259819687ff)) (q (w 0x1f6435781190291 0x13ea0a4c53712c6 0xc2c06a44038966 0x1e0220fc9f5083b) (w 0x155c49a42818502 0x19e42e884490aaa 0x1d3c12a882f0126 0x14dc14087810632)))) (q (q (q (w 0x1452140c7330f06 0x112c1b6837506ee 0xe9c28c81e9105e 0x177c03342818502) (w 0xb1c08582910c0e 0x1dec389803308da 0x1d3c0de87730f02 0x21141f1873300cf)) (q (w 0x5644d9852b0a16 0x107c15083a70502 0xa0620e80d5013e 0x142c42283e300cd) (w 0x19e1d389b30a56 0x19c3c080bd0f05 0x107c3998159048e 0x35404f8281127a))) (q (q (w 0x19e20e820d083a 0x2f6234846b0e75 0xa2a0acc033136d 0x14dc085825110aa) (w 0xa0621a8450841b 0x140c192832d1419 0xb1c23681c7020a 0x155c43c410587fa)) (q (w 0xda4225847b0a2a 0x1e0428c845b088e 0x7a40198119020a 0x1dbc361877b0efa) (w 0x97c12e87330ee6 0x71e1cf8149059a 0xe7c150c7f70ef5 0xff415b89408633))))) (q (q (q (q (w 0x1fdc0e3877d0632 0x18342838056838f 0x96c085885113d6 0x11b41ea8033048e) (w 0x15e3e487f30ffe 0x4343e389b510e9 0x21044a0860707fa 0x15e123825b00ae)) (q (w 0x43449d81590f8d 0x2104301860710ce 0x83412d83d50232 0xb3402b845b0982) (w 0x15e28e824704b6 0x1d0c3a0890102ad 0x1dea02bc25b00ae 0x96c3be894107fa))) (q (q (w 0x15c0acc24702af 0x27c1cf81c7127a 0x15e033841d01aa 0x1e0401981190209) (w 0x1dbc361877b0efa 0x97c12e87330ee6 0x30c4bd41058292 0x1dec1fe8941049e)) (q (w 0x228444681050efa 0x15542ab88ae820b 0xd2428d81e90a2a 0xedc0f94105820a) (w 0x8c31b80a70762 0x3f2011c51d0692 0x24f445081590592 0x2b42b88057020a)))) (q (q (q (w 0x19c20e80d5013e 0x1a3c187889280af 0x41618781fc814f 0x283c053886b02ad) (w 0x19c02b81a9127a 0x257406a809f083a 0x165c318833680af 0xb744d3855e80cf)) (q (w 0xf1a053c2af0926 0xd0420340d58276 0x122431741498786 0x20c09141578932) (w 0x532091c8f10056 0x3f20a6c0570fee 0xeb444641598596 0x21a412680d4838f))) (q (q (w 0x4641fe819b0396 0x1dec3be84730066 0x1fdc3bf87330ee6 0x7ce1e6854d1372) (w 0x8361fe81190335 0x1a6212dc01f0fd9 0x1f1212ec1bd1196 0x8343f3425f803e)) (q (w 0x96c00f873f0fca 0xc0c037831a841b 0x1fc214842706fe 0x4342bb80bb07ee) (w 0xa3c301860710ce 0x1c4a037c3e1074e 0xcc0e4806f0216 0x27d4037c5430f06)))))) (q (q (q (q (q (w 0x64c28783e2856f 0xce416142c9874e 0xfdc03f842706fe 0x219c08685770176) (w 0xf841d386030c0e 0xa2c42882a68587 0x1c4c08585430586 0x7cc3998033056e)) (q (w 0xa9e1e682c913ea 0xade3fa825d0ebd 0xb0e3bf825d0e9d 0x29643fc86a90e55) (w 0x26dc47e43038392 0x180c3038867021a 0x150c49b8303051e 0xfbc3d143038066))) (q (q (w 0xa9c1e683030132 0x24ec08c8214861f 0x1d043a4874307fa 0x47210ac2a7061e) (w 0x1ef445583eb07b6 0x4763918245056e 0x47438986a90ef9 0x47601989370fee)) (q (w 0x34404c88930395 0xa2a08ec11d09ca 0x18343de87310486 0x24ec18f86b10776) (w 0x1d043a1811907fa 0x150c1538215023a 0x27d43b9411d879a 0x1f244e9893a8397)))) (q (q (q (w 0x1dca10ac1c90396 0x72c3e486a9047a 0x24f41e6811d0f8e 0x53402b809f03e6) (w 0xf5c25184e0823b 0x1a42b58a1f0ad2 0x25ec3be41cb9372 0x15c43fb81f38a82)) (q (w 0x153441081cb059a 0x8f643386cc8397 0x20844dc85411431 0x1952153c54d059a) (w 0x28644f2845b047a 0x1cec16685710e92 0x8f63a0874307fa 0x72c00f82a70e7d))) (q (q (w 0x298c3f541cb8ae2 0x15c412d820f0042 0x1bc3b94021859a 0x1a401089f50592) (w 0x83412f40219042 0x26444981f280d3 0x1a416685710606 0xed43c1406f8042)) (q (w 0x1fe440086a90e56 0x1bc10a87c683e7 0x2084010806903e6 0x1cfc4fa87328043) (w 0x146411e4069803e 0x15c43a18a190232 0x24f4410802100d2 0x15c04f811d0396))))) (q (q (q (q (w 0x1a64d98021829a 0x10041fd88db0f71 0x9cc15784390b6e 0x1dc4304890d0336) (w 0x1f9c22a81190656 0x7243f486d50f4e 0x97c12d8033003e 0xd24430406f94aa)) (q (w 0x3f208ec51b00de 0x78c18489b7058a 0x7241478607021a 0x233449b80ad0ae2) (w 0xffa07ec033073e 0x27ac303809d0d92 0x2004395824512ee 0xd2428d803301fa))) (q (q (w 0x3f61cf88cd126e 0x1bc07e81610ee5 0x1a408e893d14aa 0x27c010814d00ae) (w 0x464126825c80df 0x1f9c0f8875d0d2a 0x22ac00f80330fd2 0x15342b4849f0ad6)) (q (w 0x476121825c81fb 0x21d403f88930ef1 0x1c844bb8607021a 0xecc2a484e107e2) (w 0x4743ae87bd1156 0x7c3f487e70232 0x3f449e825f0066 0x53402b809f04be)))) (q (q (q (w 0x562037c06900de 0xe7c44c888d042e 0x27c056857100de 0xa32034c0690042) (w 0x85c431406f838a 0xe7c44688990596 0x146c056801f0e7e 0x1a6034809f0042)) (q (w 0xb14263820f0fd5 0xcac184811904e6 0x1fb43f381c908ea 0x5342b8825f003e) (w 0x27c01080691366 0x15e03480571042 0xe7c10b831d0045 0x146c50180568047))) (q (q (w 0x8c39940578042 0x7c39f89b30ae2 0x8fa00fc02100ae 0xdc42b5402188fa) (w 0x7a02bc8cf0047 0xcc08e401f8356 0x27e04485b280d3 0x2e44b808f0015)) (q (w 0x23e2a583d712fd 0x52a010c5550041 0xf4428640fd8a76 0x52e2a988d0823b) (w 0x5363b487610ebe 0x25a429c82fd0b21 0x20942b0856506f6 0x1b620acc83501fa)))))))))) (q (q (q (q (w 0x52e37586dd0296 0x5862fe88930d85 0x20620cdc89301f1 0x4be07e8275025e) (w 0x6ae4bc88e703b1 0x3f44f8811d0eb1 0x181c4128835021a 0x6ac0e482910c0a)) (q (w 0x52417d88948397 0x154048801883e3 0x5842fe86bf0d6e 0x1104458822f0356) (w 0x1eaa00cc01f0352 0x195c502416191a2 0x1fdc06241f39172 0x171c3218387029a))) (q (q (w 0x3cc0f9801f016a 0x954458801901de 0x1fc47882ac8033 0x4340d484410336) (w 0x640cc82910c0e 0x7ec27f85728033 0x34180803e829b 0x176c05d80d900c6)) (q (w 0x15942e58641019e 0x741e980890462 0xbfc01f419b829a 0x3641b38063001a) (w 0x33c2ed863b0176 0x2240cd86a70d42 0x360a6801d07a6 0x209441a85cb0461)))) (w 0x22400682910c0a 0xd87a6 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945635287622766310694371332),(3,128657491853459),(4,128657491853475),(5,131953744617584),(6,170155308090113346795569774578550981238809),(11,126033025614159698469126149),(12,254551981368494064585007962433860663476249),(15,1040449),(16,1067482316853887130),(17,1139548159242576021),(18,1107986675685277831),(19,8523359633541422145688),(21,10330559509787811454981),(26,9740205143287027277828),(27,9740205152083120300036),(28,742796666782169733297973993489),(40,285108370457109357699441928623947172990393462965911577),(42,102815948365981),(43,9335178520515183075512),(44,16980598910),(45,95668115996806),(47,23576857594766550171230217),(48,237708063293524588113074257929),(50,118477608307068424572575750),(51,2271867584580155762065474714730502),(52,2048704128861886609078791503609881),(53,1062181872851422762905601449992),(54,119686534126683053747281926),(55,18777536198219978401174215792364199961),(58,124824616366432827151122451),(59,76473782476084228031479836),(61,117658147291287),(62,117661972979867),(67,10330361346456203501573),(71,1139543212245655771),(74,4685981958111746170921),(79,29319919496391667547873305),(82,1252047977422446610),(83,2535603289261842334881037848903688),(84,819742003801809042),(85,886468435123296013548869959702),(91,21744517994633356406227219733328504717242702924921713924816900),(94,92366560895079),(97,132506520567852),(98,102816552427548),(99,1384611),(100,8154420250116200046739),(102,75565907348601459046580370),(103,3547417),(105,12986944721039938265109),(106,257522055946651336867326459912),(112,628940037776913478527738871934),(114,794791661212995920788770365481),(116,1585320401322631191),(118,34155954888303855178162196),(122,105015240040582),(123,1515560),(124,102816551370780),(126,1711436583985127484),(129,703177749821822150881258446868),(130,1031443625975152818),(131,11806208974137992650769),(134,3449113),(135,1843399),(136,14295523485),(139,1265562078530797588),(141,1085497817693896828),(142,14020088508100792393788),(143,1013405584475791494),(145,67962460569664718479803338910710571014),(148,10920940892388331905032),(150,123157853053024),(151,169917428699017197364551759481122305270385048094198879564486197252),(153,1148547113099509926),(162,1324114368627277863),(163,1515544),(164,4612235507615410913300),(165,7010604990415623602183),(166,4612068860131788660758),(167,860287595661549730),(168,1035923583082487970),(169,140203505017022),(171,123315045777652445849600045),(172,126045311546572743184597052),(173,1761449),(176,9408965501206523461699),(188,128654404575399),(197,139104999047196),(201,139104999973021),(202,12953395363),(203,1085480221950713996),(209,140204578537530),(210,37782916796561984982482973),(211,37782916742528135302717465),(212,1532073),(213,2398346968101550194705),(219,517249968732870609721648218416342255255558),(221,2654360106766767139432033658853576631491737588927851200518),(227,1040454673587929240),(229,1393950396662641854645624508937874789141520404),(230,12618036868861838139465),(231,619035912999743154159323676818),(232,1085464828586475654),(233,869292046204256390),(234,12550856873),(235,1148524019462701190),(236,11806208974137992618001),(237,869299743725060230),(239,2023617),(241,1835104),(248,254429624368594978638599217450019634425045798392823814),(249,37782510954692559606382612),(251,279807698323495990643430916169),(257,140204712829085),(258,193),(259,57430765657770610398552216),(264,1148520721598955670),(265,1581240),(269,1581239),(273,111225344823623436009480237),(280,14020088513048594620445),(282,628911625031406149845175746576),(283,104466155389082),(288,77076917049169904617586839),(293,1711436584387567645),(302,2048704128861886613582391130980360),(304,8412557552662201335836),(305,9335065914029743022141),(307,77077323008161509486805144),(308,138001259675772),(309,1531274456680013844),(311,1148524020670529670),(312,14020088513050473963580),(316,1148522920890466438),(320,13208364211565901963334),(331,1715889051892105236),(333,1148520721666203798),(335,111225344864159682825560109),(336,1753174),(337,139103322087597),(338,108312768168070),(340,116009349562502),(348,11953868503918762827780),(349,11953940561512800755716),(350,11953940565911115702276),(352,9335119974269178150956),(353,37886689704291405790510426912700235784),(357,1884359),(358,1753287),(359,96718677764131256136867865),(360,10872832079),(361,34155881083312061513310249),(365,99136086636484344456749124),(368,140204713033918),(372,14942340130748496445506),(373,112710814679174),(374,120407396073606),(376,128657491853447),(378,1139548160517742797),(379,140203706245335),(380,100063142289449),(386,3121509),(387,132507124736176),(389,1876180),(390,76473302842704113206362140),(393,17114833116),(400,1080995317913796782),(408,11843372712350867529757),(409,12396644407632368042000),(410,4612122917624860950588),(414,12752183446),(418,207996898847158477818741964804),(419,13134563722822712401961),(425,137455464046739),(426,981902380739747986),(428,279800141245680154722638733337),(429,619044377214654560520776073350),(441,869292046472691846),(444,8117540287063797284998),(445,15385147558010427047996),(446,8117526748223207784582),(457,999917878962077846),(458,102807290314780),(459,2292179710789637620605844837441561),(460,13577880060690558484528),(462,13208332683068834390054),(465,631420150498008126055739801686),(466,59152755438073713203621795264626827309),(471,1286291),(474,14295687325),(476,959355791273533464),(478,1139543211641077784),(482,1135024216435081340),(508,2150175607069896720337866078683142),(513,1085481873164337325),(514,8032096675049588280127517135863814),(515,37783433282889047305846804),(516,12913288357932669026334),(517,14757962764753532796958),(522,1008928926708973726),(523,13503584176538450182190),(524,309521886228293921512698118192),(536,5111731758258414539489968646234137),(542,13134568225872584187940),(546,132506923606212),(548,125908377247917),(553,12550627475),(554,11806353092076257017881),(562,126455112343653),(571,89464347903039054343880729),(579,1126004372997906579),(589,1867876),(592,14020088513050473627693),(594,1026913081601368137),(618,13503584177088541573166),(619,3300651862799550348130901652447504217611141126),(623,1148557009711120606),(625,1053962173263609884),(631,11806425149670295044137),(636,1139534411319984213),(660,4612172460518827106333),(689,7708197100478522779962659396091940),(705,140203706269886),(706,812160000843639427809382047752),(708,14610172612439680614406),(709,14499438098204019703812),(710,14647012050793696116740),(711,1764762774112797123438590556241924),(712,14794766178158820032578),(715,14351918195407746891782),(716,139105066270805),(718,13134568225872584286281),(719,3514709),(723,3350793),(725,3219725),(726,3350797),(727,3481929),(728,4612068869479650795545),(731,3481969),(732,111225344855152482161369129),(733,3514697),(734,2924887),(735,3219733),(742,250085952602926880966257614870),(744,1126004372998037667),(747,3416349),(751,3449161),(752,3252519),(754,3350823),(757,3449129),(760,3547433),(761,3186987),(762,3219755),(763,3416365),(764,3547437),(765,3383611),(766,311984466277949301900057903110),(767,3350847),(768,10872832072),(774,3547457),(775,3006801),(777,3252549),(778,179),(779,14295646365),(782,14499618272979467206722),(786,14352044320389790793794),(788,14610298737421724516418),(790,139648849559678),(791,15053020595190753755202),(796,2793753),(797,3449173),(801,3383639),(802,17114529976),(803,12654934852911363571720),(807,89070912028700),(813,2892105),(814,3514721),(815,117658617004118),(819,3449189),(820,99135754568056224639950865),(823,3383655),(824,137451705688218),(825,116559105376340),(828,12215140498),(830,132506520682669),(835,89070643593240),(836,138549337931900),(840,123156175143008),(842,9335106465116342353948),(843,11843886117762129264688),(846,126035128867289459990167588),(847,16980345025),(853,837764099160416317),(854,111225344864159682825420845),(860,14228570212),(862,107598567378293647781240873),(864,100058309795849),(869,1585389670891225120),(871,99136086609449551411879961),(873,16510550169),(875,1769598),(880,1139548708125474840),(881,137455463973027),(882,279803768465896887926265290777),(884,5152044034373157658817156859895833),(894,5152326288631123639267378678013977),(896,1324114368627269669),(926,1053962173263708200),(930,76473782489603825892761810),(936,5172633493308537641615927313563680),(937,425883413369146834369548369936),(941,1139541013222342768),(955,9372085537597586505756),(964,107598567364772951415431204),(965,1139541012483776624),(972,1062975420973654229),(973,96718234970215894344900633),(976,11806713380046446755872),(978,1531274456545304595),(982,9335119983066211024996),(984,9335119983066211024940),(985,140202431144114),(1001,14093884496544566927422),(1005,1080992568060772464),(1007,1135035763589218428),(1009,1144042962843959422),(1019,183),(1029,10330460425648139870216),(1030,1769665),(1035,19647258394216945212899336),(1036,2150158270771006118228631549427716),(1037,139104999973083),(1038,1458197),(1039,864796144299327633),(1040,16980517093),(1041,2629929),(1042,3416405),(1043,1499314),(1044,3481957),(1045,139102516387966),(1046,2015401),(1047,1532052),(1048,14295687321),(1049,16510525593),(1050,3416445),(1051,3121473),(1052,309521885637894506920878243865),(1055,132506990542897),(1057,2089144),(1058,16175112365),(1059,2015425),(1060,12987070831177568092189),(1061,2015385),(1063,2089129),(1065,11806353092076257116191),(1067,1126035161471426738),(1068,14020088513049399885853),(1069,1148553160010981566),(1070,96718234826097956214775833),(1071,14295646361),(1075,3383679),(1077,14430150825),(1078,14429913241),(1079,14295695507),(1081,3121521),(1082,84628386370172851560062996),(1083,9408965510005369086167),(1084,1053968221517553861),(1085,37783433305411993916112928),(1086,1589806406750928928),(1087,1445708813008863264),(1088,1715907196182986784),(1089,1892536),(1090,17114833132),(1091,1053965472738410592),(1092,15772459181),(1094,1892568),(1095,2089176),(1096,628950013407461923093472321662),(1097,1499284),(1098,2150158270771006118235229424582662),(1099,1507491),(1100,14430150840),(1103,1126035161202704531),(1104,1769655),(1105,1245208),(1106,139105000005805),(1107,138550948839547),(1109,139105000104109),(1110,3416421),(1113,1148555909394112725),(1114,2941225),(1115,1384596),(1116,15385147560759206051860),(1117,1139539363417735325),(1119,311989604766107510881617313798),(1120,16980418733),(1121,103669189516143932406808617),(1124,309521886228302930912586727472),(1128,1148555359034204350),(1130,140203907670214),(1132,1711437685778645052),(1134,121506639339669),(1135,131403183644834),(1136,309519165702428369790238531609),(1137,940942028867007175288410308644),(1139,2629913),(1140,3514649),(1143,16980418765),(1144,10330505466592283009044),(1145,84628386370159656615223316),(1147,12544240881519320178708),(1151,102762421346442267177754644),(1154,12987016787981905764384),(1155,2056361),(1159,30528955996465789566951449),(1160,257511175429753319072771342344),(1165,14020088505352818630716),(1166,1589806406616612896),(1168,1148553161084821670),(1169,111225344855152483302449200),(1170,1540278907021344790),(1171,77078245480485829444559047),(1172,1148553159742546110),(1173,1139543212245614718),(1174,1572928),(1176,1932097572764876832),(1177,279803768465896887926399508505),(1178,128657491853494),(1179,1008892082800304153),(1182,1523770),(1183,10367525083570372157460),(1187,13134568226422339739683),(1188,2023550),(1189,1148555359906701527),(1190,589888),(1192,1736788),(1195,8707854109071897624645),(1197,12281438231),(1198,2064508),(1199,1376296),(1200,1212563),(1202,11806208974139200757801),(1204,186923151433795),(1206,9224480020230516654214),(1208,153933775577095),(1214,8892344075504718553248),(1215,1139548160853319900),(1216,1531270607113756691),(1218,89464348029139843910148101),(1222,10201759768),(1225,11806353092076122800153),(1226,96717644530287597777657881),(1227,14295720093),(1228,1148553161084854494),(1229,139105000104171),(1230,13134568228071808999492),(1231,7261734063094273548142895705088070),(1234,309519165554800374005033672729),(1236,37782916774043986845630496),(1237,1139548160852934813),(1238,309521886228275893918706802729),(1239,986392784549593245),(1240,84627943648315082530856985),(1241,1843415),(1246,140203907670230),(1249,140204712804530),(1251,135255031455928),(1253,3468402264857574424596),(1254,16980590701),(1256,1745049),(1258,15237506058024618074182),(1260,76473302856242410617045036),(1261,1540282755446382662),(1263,16980467941),(1265,15839182948),(1267,11806479192865823391789),(1268,99136086636478846428848136),(1269,19647332235236435579551752),(1271,8707655931443618734229),(1272,1711436585461702716),(1275,15503646889),(1276,1499305),(1278,1053967671761666148),(1280,118780098020886115820675078),(1282,12987070831177568526368),(1283,106390084249006641368277017),(1284,1053962173263577112),(1285,2089153),(1288,1711436585058664493),(1289,120960709206164),(1290,1892521),(1293,1139548160853123229),(1294,1711436585059000380),(1295,16980590797),(1297,13134644792563942072356),(1299,75566940505900969258008722),(1300,140204578537635),(1305,1507386),(1307,9408979023553634287838),(1308,1148553160883134647),(1310,12986944727637813633041),(1311,4685981958111478079561),(1312,76473192162267170082062360),(1314,139649319411838),(1317,139105000054957),(1319,75566940483363176556175494),(1320,17114833101),(1322,131956697014313),(1325,16980476091),(1328,831929560123145891236173897744),(1330,89464237222583958203867144),(1338,1878068670753316884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfe3b088d10ebd 0x8c405f85350ce1 0xf4c2eb883501ae 0x36006801880c7) (w 0xa42031c08900c5 0x18c302800d0332 0x1efa006c2550032 0x1dea00cc7af02c2)) (q (w 0x18e4a5857f0a46 0x18c3a140bb825a 0x7543c340638176 0x1d0205dc5530e9a) (w 0x213c39b40d7909e 0x6dc42786ba81b3 0x70c508823501b2 0x56c3fd40d9837a))) (q (q (w 0x12642b2412d8e9a 0xa5a06cc0fd01b2 0x19e20adc82f00fe 0x58640c81270fee) (w 0x5840098015031d 0x140427f807506c6 0x4e508807f0abe 0xd8c00b83431031)) (q (w 0xc4403882ab0052 0x37406d80090676 0x49c02d809b135e 0x237c0d6847f0006) (w 0x12040c0818300c6 0x17242fb88250026 0xd5c05680b50b8e 0x59c05f81b502f6)))) (q (q (q (w 0x8ec03c807f0472 0x56c0f18a1103d2 0x17f407380ef105e 0x2ec0a5812d0032) (w 0xeec1e483c307a2 0x4e0cc822f04aa 0x19e446f851d0afd 0x12044ab8364802b)) (q (w 0x20d42b0856509fe 0xa405985c9104a 0x36c004833b00e2 0x26c02d80cb01ba) (w 0x54001817502ee 0x3bc03f88dd00f2 0x8e42fe882f01ce 0x52c09681e30476))) (q (q (w 0x9541ab80ad0176 0x2812001c1e9045e 0x33c32e8971117e 0x4ba00bc6a70d4a) (w 0xb54228817d028a 0x19ec01b84d505b2 0x55c30e85a70bca 0x20941bd80b912d2)) (q (w 0x20c045866f019e 0x7cc32a86610cae 0x12c07780f3140e 0x36427e84990302) (w 0x3f450885610aca 0x7c0098003002e 0x7140da817b045e 0x340de81990386))))) (q (q (q (q (w 0x4e3fb87868007 0x4c410880c70e65 0x4c4178079002a 0x2ec11d823900f6) (w 0xc1c0801583d2 0x95400f80ad037a 0x52001c00d02f6 0x5e00981e311a2)) (q (w 0x28140ac80f30815 0x2ec00b80198792 0x5ec12a801f015a 0x3f4305865d001a) (w 0xc1488605106a 0x7c0568014802f 0x22e200ac38104aa 0x5400b4029903a))) (q (q (w 0x201200ac00d02f6 0x5e2a987fb1366 0x48c2c682bb1301 0x6340c38495026a) (w 0x184c2d6802b007a 0xde468877a8057 0x5c0f180130fee 0x7c00c8255003e)) (q (w 0x20d407e860b0cba 0x5e00182910c0a 0x25c4317802b0c51 0xae19e876e8033) (w 0x17fc023804504c9 0x59c015862f0032 0x2b411d823900f6 0x660f4822f04aa)))) (q (q (q (w 0x1161e884991351 0x64023c5530025 0x43441285f7003e 0x20d450880fd0c0e) (w 0xc02282910c0a 0x5c1c08015001a 0xac0db82908007 0x274077860d0d42)) (q (w 0x18ec24c853b003a 0x69c203814d0c82 0xf4c00b833f04d6 0x3412a80030112) (w 0x3623f81788007 0x6340c480110079 0x26bc2438a268023 0x342bf40158aa6))) (q (q (w 0xdc2918217040e 0x8ec11c81e30026 0x11c0bd81e904aa 0xf4417f835e801b) (w 0xcf400a8712802f 0x8ec03d80131292 0x95402381e906ae 0x7c056800d0702)) (q (w 0x3600181190216 0x1c9436f848712d9 0x17440f4852111a2 0x1c8c243865e8033) (w 0x6601f85d10032 0x1cbc2e884870c59 0x18b200cc0190ed2 0x10c07080e300f2)))))) (q (q (q (q (q (w 0x1cbc3f1805507ce 0x15542ab88050ed2 0x252428a402b8aa6 0x641c0807d006f) (w 0x40408c802b0476 0xc085800d003e 0xe1ab81e904aa 0x93c128801f0031)) (q (w 0x1f400f8036801b 0x9541ab823b0702 0x954001800d03d2 0x6606d81fe801b) (w 0x93c38885d10c9d 0x5bc00c8236806f 0x20143b4872f023e 0x342a9802b0dda))) (q (q (w 0x9440f48255003e 0x1d3a006c003049e 0xc12780198fee 0xaac08b88748057) (w 0x27bc0f0867d0c02 0xf603f82830972 0x984300893f10e9 0x14c178807f007a)) (q (w 0xf240f4894912da 0x20bc00f83950352 0x26bc006824f04a2 0x5bc0b985d1090e) (w 0xc11d82390056 0xda006c1e904aa 0x8ec229825504a2 0xc00681e904aa)))) (q (q (q (w 0x1541d7862c801b 0x154c3b4872f0057 0xc128824f001a 0x7a400a4003803e) (w 0x2241e989ca801b 0x23443eb800d0e3a 0x154c18b831506ae 0x3600f89490fc2)) (q (w 0xc5c127881d03e5 0x17444b640378232 0x7a424380370ea6 0xb8c027804d0092) (w 0x154c36882e705ca 0x1f6400f89490fc2 0x2240f94037801a 0x46401b871d04a2))) (q (q (w 0xc18b800d0fb2 0x28040f8400384aa 0x3629e816b02d2 0x340c680170021) (w 0x17e408a80650b56 0x157c350863b0d4e 0x157c440853d048e 0x6ac0a48894801b)) (q (w 0x7340dd864c802f 0x1dcc3c0803308da 0x1b0c3b7877509b6 0x1e0c248800c806f) (w 0x1dbc3ba81bd006e 0x1ccc19f85b10d86 0x14f400f8949105a 0x1040cb400d848e))))) (q (q (q (q (w 0x13640e8805b126a 0x1cca01bc6c509ba 0x122c4f1403d85f2 0x72401e88c90902) (w 0x343a780370f06 0x16c4389882d0e66 0x14f4123877b067e 0x1fdc260801f1292)) (q (w 0x15fc42d83f70822 0x7c4a488d10b02 0x21ec1fb8580801b 0x91c3be81190792) (w 0x3400f89490a7a 0x3612a825704b2 0xcf42c0838f1141 0x24f43fb800c806f))) (q (q (w 0x7c009400d8006 0xb7a006c00d007f 0x18342ef81d900ce 0x10601986a70d42) (w 0x177c478835d05b9 0x20fc1488607021a 0x1042b0855f0902 0xcc3c0846d058e)) (q (w 0x43c19c877311aa 0xbcc36187750f06 0x4a2020c7330836 0x27c440c8895005e) (w 0x181c41a85eb01fa 0xa44041808b0c0a 0x10401e81c90396 0xbcc361876f0eea)))) (q (q (q (w 0x191c0e6402f8e66 0x1e041fb846d058e 0x1dcc46a842b0066 0x1e0c033810f0672) (w 0x106c17986c30eea 0x1c0426b40418e66 0x232420c80510986 0x10e35385f10906)) (q (w 0x5c04580b1016d 0x96412386a70086 0x1784142833f0b62 0x225200bc25700da) (w 0xf400b80fd13e2 0xbc08081150082 0xcfc2d8871307ce 0x20b439989b30ef6))) (q (q (w 0x91c29a85090836 0x1dbc3ba825904ae 0x154449a82f30d86 0x3200bc00d0a9e) (w 0x100c3a7402f920e 0x1ccc4d289950f06 0x10940da8323005e 0x1a94306865d0522)) (q (w 0x4641e485610d4e 0x14d449a80170efa 0x91c006854f0aa2 0x47a001c003127a) (w 0x5e2c1842b09ba 0x1cca001c7f70005 0xe84133402f909e 0x1dfc25585848083))))))) (q (q (q (q (q (q (w 0xb1c32488c30b5e 0xce41f380168087 0x26c431c826a802f 0x5c389808907a6) (w 0x1dec02181cd07ee 0x235401987810082 0x1b143c1810f0ee6 0x1e1a00bc0ad126a)) (q (w 0x342888003104e 0x154c3c64003803e 0xc4ae400d8a8e 0x11629080368007) (w 0x1262b4847b1269 0xb842c0841314a2 0x12e00f85990a42 0x136238813b02b9))) (q (q (w 0x12c00f85990089 0x12e003835a808b 0xa8400182550089 0x15a423d88ba808b) (w 0x287c024404f8ad6 0x1464d887728093 0xb844a4885b0091 0x12600f859904aa)) (q (w 0x1c4c024809f0ef9 0xb842c083f7009e 0x166419f82551292 0xbc40254049803e) (w 0x1263fb80488097 0x287c2b4847b0095 0x15fc2b58929009f 0x114024800280a7)))) (q (q (q (w 0x1dda001c01f0f0e 0xa022c243048a 0x37c0ff40038fee 0x16e1f3897c8093) (w 0x16c19c80f509ed 0x1d0c087804080c7 0x1cca032c84f01ae 0x19e00f8949105a)) (q (w 0x7c036c9491059 0x19e3fb806680e3 0x82203ac87d1209 0x26cc3bd407984ee) (w 0x136c49388d480f7 0x3a4052407d911a 0x56432e87a50b8a 0x27ac302860b104a))) (q (q (w 0x4641e480330516 0xc3ba877d0ee6 0x7a401486048107 0x26940e4893d0512) (w 0x20a014c7830efa 0x161203dc06700f6 0x16bc49a877f093a 0x276c32480431186)) (q (w 0x1e0416383f7081a 0x1dfa021c10f11aa 0xb7c223861913aa 0xf64215832309e6) (w 0x137408f805b126a 0x1b142be84c109b2 0x12ac16140838ee6 0x15ec08080630966))))) (q (q (q (q (w 0x153c49a801700b6 0x11b402180830aa2 0x1dcc3c08033058e 0x139408788d50d8a) (w 0x5e00f89490006 0xe2402dc0f10811 0x1e043b982c7039a 0x1644328841b067e)) (q (w 0x3f43ba876f13e2 0x6740084063823a 0x13ac13c841700ba 0x7a407c8491002a) (w 0x9c435c40118d8a 0x18c2278011114e 0xba4312867f0b52 0x16dc07e89f1023a))) (q (q (w 0x182432185f7106a 0xf427786030c0a 0x1dbc3ba87830392 0x25240018357002e) (w 0xe040338155003e 0x298422c401180f6 0x9e43c0805d0282 0x15f42c084c109b6)) (q (w 0x206431283f70c62 0x22c17e8a07084a 0xdec32e87a50aca 0x19bc41288351172) (w 0x229c30186050c16 0x14d427e85390a76 0x4641e488390516 0x1b0c3ba86c50efa)))) (q (q (q (w 0x252400184e50ede 0xc0088029003e 0x46389807b00ce 0x562a98277006d) (w 0x463c287f70021 0x1af200bc48d072d 0x1fdc008402988d6 0xde3fb87128023)) (q (w 0x1da01ec01f09f2 0x4202ec71114a2 0x1b94300403d807a 0x221c00480070e7a) (w 0x287c2b4875b0946 0x7c2cc856b07be 0x182c1fb893080c7 0x11ec14580678afa))) (q (q (w 0x18c3fe89fd0232 0x287c2b48003105a 0x16642b583df0776 0x1d9a031c01f1292) (w 0x1e2c08c803304ba 0xc3203bc8010e92 0x1be240874300de 0x1bc372801713b1)) (q (w 0x10dc0018077094a 0x11ec033879a802f 0x1d0c39e830d0232 0x19e1dd801f0b32) (w 0x1f2408c887f1325 0x12f423d857d07ee 0x7c4a4859902f6 0x15f2037c1c9086e)))))) (q (q (q (q (q (w 0x197427584c10d96 0x264c304860b0b6e 0x11c403789d90232 0x5c3e780670392) (w 0x12044a4806300e2 0x15a450f83bb07be 0x7c2cc89ab0ad6 0x228200bc03d0022)) (q (w 0x15f428a84150716 0x14c1ef827d009e 0x148c00f85990ad6 0x4401e801703ce) (w 0x1eb424f88088023 0x4401b40178eb6 0xf6198828a8023 0x13e14388e71361))) (q (q (w 0xe8a031c4af05e9 0x23441c0827b1036 0x18c290840f1332 0x144c1a7804a80cf) (w 0x9fc07d82cb0736 0x266443b806300ce 0x103c29084df0366 0x29d4302406791a2)) (q (w 0xf61e9828b007a 0x9ac32080cf00a1 0x1e141e9802f0ef6 0x224056810f0082) (w 0x14601e874a8083 0x1dfa020c0410021 0x266447b8935011e 0xcc2e48043104a)))) (q (q (q (w 0x1dec01787731362 0x19c03189490112 0x44141801f0b32 0x72402740418082) (w 0x1c43b987330f06 0x104008810b0006 0xf43c240418fee 0x44044810b0006)) (q (w 0x13e218874a8087 0x183441483a5050d 0xac439886410c7a 0x10bc48788ff08ca) (w 0x1dfc044810b0006 0x243c3ff40638efa 0x1dcc0318747100e 0x10c2cc88211156))) (q (q (w 0x213c0208011003e 0x18e43f828a8087 0x1dcc4018933101d 0x42c044803d00a2) (w 0xd64400403d8006 0x18a028c7c90e86 0x28dc1fb80510796 0x440858003007a)) (q (w 0x10c020801f1292 0x1e84183404380e2 0x153c08688870c0e 0xbdc3e4807d1362) (w 0xc05684db00ca 0x7c4a480110216 0x18e1c080430082 0x440318a1500a1))))) (q (q (q (q (w 0x772028c0430082 0x211418381af103e 0x1f4402787df0b06 0x154c2a7838d1072) (w 0x1f446a85350a8e 0x248426d884f05ee 0x440018283111a 0x144021801f1292)) (q (w 0x23040de8766809f 0x4344048607050e 0xc3a488f3121e 0xc03a80890216) (w 0xf43b983cb0216 0x44028804f00e2 0x2b40e340118082 0x104008804306ae))) (q (q (w 0x252429640118fee 0x10624589a8807b 0x163a021c8370ac9 0x13e09481630286) (w 0x1fdc00f80110f0d 0x129c1eb87e28023 0x1da2028c56b0546 0x1fdc061402b8056)) (q (w 0x44127874e80c7 0x91c49e8251018a 0x1fdc3c287f70022 0x19e3d983f280cb) (w 0x7a402580490041 0xf7c2b48a511292 0x19400f85990ad6 0x1ec424f87668043)))) (q (q (q (w 0x24cc16040498f16 0x90c18689d90092 0x1c40018021127a 0x64c068856914a2) (w 0x1664008856b07be 0x19a010c065003e 0x7a42b58a511366 0x14c13b82628093)) (q (w 0x7c2cc894903d2 0x223a029c01100ca 0x2b40248053075a 0x1942cc802106ae) (w 0x1a5c2be4049803e 0x72423883b1051e 0x1cac39384e3126e 0x2294253805d0e1e))) (q (q (w 0x1aac12182451156 0x25240388003127a 0x15a4240856b14a2 0x7c03285990022) (w 0x1c52010c0490042 0xaa024c251048e 0x7c0088813049e 0x22442b4402b8042)) (q (w 0x201437e8a1b0ad6 0x166452281930e9a 0x7c01080030056 0x9a40288a5a8057) (w 0x944409824d0ed2 0x84008802b0e5e 0x1ba43a64051803e 0xc45581a91022)))))))) (q (q (q (q (q (q (q (w 0x1da412882691026 0x1444028011049a 0x8400f802b0e5e 0x204c2cc80448007) (w 0x44001878f048e 0x271a001c01f0042 0x25fa008c5711292 0x10c3cd40218a8e)) (q (w 0xe7c447402b8922 0x12a43cc80208087 0x1161cf86d68043 0x14619583990ea1) (w 0x73a017c7f7005d 0x265c0498a4f10ae 0x22da029c1e9105e 0x151c11286450046))) (q (q (w 0x129c1ed873c8047 0x151c52885690ad6 0x196075880a80bb 0x25b4012c2170049) (w 0x1254471406783ce 0x1360e0804c80df 0x1c3203ac39f0599 0x1de00f87f10006)) (q (w 0xa4203dc2271085 0xa02041c113049a 0xf6c52040898986 0x1e629180788117) (w 0x1592028c11900a1 0x54a047c49104a6 0x1db204dc133029e 0x11b423b409f842e)))) (q (q (q (w 0x15c401086d68163 0x2ce26d8a388043 0x2d6264814308ad 0x125c0c882ff0885) (w 0x22b441a8562816f 0x22b409d806e8177 0x67c03040bf906a 0xa240ae816501d6)) (q (w 0x74a030c5f10c1a 0x30e14c829504da 0x1282060c0c10465 0x12442dc40c58492) (w 0x35e3fb87808197 0x241206cc53b0291 0x14f406240db923a 0x3761828270818b))) (q (q (w 0x147436286150049 0x220c06b40258d8a 0x38622782ca81bf 0xc82071c45b01ad) (w 0x113c0a840e7889e 0x3be28c80d681d7 0x35a078c51f01ad 0x235406b40f3911a)) (q (w 0x3e64fb80d681eb 0x35a07eca1501ad 0x9c06b4101937a 0x1f603e80d6804f) (w 0x35a04dc09b01ad 0x88406f40b38166 0x33c43a860081af 0x92c1be86a700fe))))) (q (q (q (q (w 0x44327869107ea 0x19c10b83b50346 0x19cc2ac82eb05da 0x7c31689490006) (w 0x18b40178679004a 0x18544e14011803e 0x18b415480110d12 0x2008c025003e)) (q (w 0x941374001803a 0x19e01281da803b 0xa92085c0250551 0x941b9410f804a) (w 0x45e012896c822b 0xde208ec02503ad 0x940e9411f804a 0x49e012837c8247))) (q (q (w 0x30a029c02500a5 0xf6c3ed4025804a 0x15406640c387d6 0x2aa002c00502e2) (w 0x167202ac6430cde 0x2ae16389250b7a 0x336482865b0d9d 0x13aa06fc22901bd)) (q (w 0x1e22094c18502fe 0x256c2e6412d8276 0x215c002412f80d2 0x7bc03c413381de) (w 0xdbc22287e280f3 0x14ac49583eb07b6 0x1d429541459292 0x5261d381e280eb)))) (q (q (q (w 0x78a0a5c3a103c5 0xf840f1414d8756 0x5461f481e2829f 0x78a0a9c3e503c5) (w 0x10340f14157881e 0x56e1eb81e282b3 0x78a090c12103c5 0x106c20a4125824a)) (q (w 0x9610c802482c3 0x2d20b1c24f1329 0x840a240b588d6 0xae127802a8043) (w 0xb42072c46f01c9 0x51644b81f903da 0x3c42a3807d0201 0x59e0a6853280fb))) (q (q (w 0x146c110814b0a5d 0x51410b877482d3 0x24087844a828b 0x23bc2a58549000e) (w 0x5be0a2858882d7 0x165a0b8c1450c51 0x51430e4173828a 0x5de0a2859082eb)) (q (w 0x163a0bcc1451129 0x51402f417d828a 0x13e0a2804e80bf 0x14ba030c14500c1) (w 0x54c370822b029a 0x52436b41458a12 0x6060a686d282ff 0xae40b8c61302e1)))))) (q (q (q (q (q (w 0x45400e82928307 0x214a00ec121024a 0x484091411584b2 0x61610f8293052a) (w 0x19e03381250049 0xe7204ac09501dd 0x5760ae8125916a 0xe420c3c8230161)) (q (w 0x12542b2418d8296 0x17042df808c831f 0x227a046c073014a 0xe0c04640a583da) (w 0x1b3c211806501a6 0xa4443a80b9130a 0x17c42ef865d08aa 0x1a14345860d019e))) (q (q (w 0x724195846f0d1a 0x5dc32840658066 0x4840918292811b 0x9610c802500ce) (w 0x42a033c961024d 0xec40b040d3869a 0x14f406e843a8217 0x376231842f0916)) (q (w 0x1d12090c2410535 0x25244194123829e 0x3fe07f810a824f 0x42e29c84c31191) (w 0x15aa03ac07501e9 0x7d428a414f82d6 0xa740b882bc82c3 0x5de0a4852e82e3)))) (q (q (q (w 0x13a028c06500a1 0x1634051816f0372 0x50c09240658142 0x4dc09e817d00ca) (w 0xad4000803308da 0x267421e894700e6 0x33c33388750172 0x121450e86a70d42)) (q (w 0x19608c803308e6 0x6e40a1818712c9 0x19603281788143 0x190c337899f0399) (w 0x52c29540a3858e 0x1b0439940b98a36 0x4640e480da819f 0x32c439856481b7))) (q (q (w 0xc4a840cb8922 0x1c1400187e4824b 0x3c403a8a54826f 0x4f600f892c81e3) (w 0x5040af416f9022 0x277c045415f88d6 0x54c5044179829e 0x28c331415b82b6)) (q (w 0x1b844cd40a38b3a 0x54e1de815302b6 0x53e0a789df02b5 0x4b42ce80df0de1) (w 0x273431e80191052 0x56c0a2835f1496 0xcfc0a987090776 0x1bfc158814b0e0a))))) (q (q (q (q (w 0x1a7c40681490e06 0x37c0a7870681bf 0x28e21780a281bf 0x167c1af83bb0625) (w 0x3f4378812d0cd6 0x2e4382833f0146 0x1c1c23782b1091a 0x7c4a480590e1a)) (q (w 0x54c38480df0df2 0x28e37f83570616 0x7c051817f0e05 0x56a051c0df0df2) (w 0x1c344428313094e 0x6406f86f9003e 0x70435640a38146 0x6c409880ea8173))) (q (q (w 0x1e603c8a390242 0x1e0a06fc1b301cd 0x2a073c16f0436 0x1fb40018709044e) (w 0x2e0738a0b0f3a 0x62073c17b0979 0x5ec25f40eb894e 0x47608e80188243)) (q (w 0x62098c4490031 0x14c00c405d80ba 0x516444801880a7 0x62064c0c90031) (w 0x4cc00c4005800a 0x6600e80188267 0x1da00ec221013d 0x89c00e801f02fe)))) (q (q (q (w 0x14bc0a68076803b 0x1de00f894902ee 0x24b204fc01d0425 0x7604f801d00ee) (w 0x7411080190239 0x51c421801c8033 0x64001892c80ef 0x154c099401980ee)) (q (w 0x27e0bf895080ef 0x6600e85710032 0x1dfc1388837059d 0x7637a87130f06) (w 0x30a08ec01f0dad 0x1642b5856901d6 0x36c04540c3901e 0xf6c1dd80eb0582))) (q (q (w 0x1642b58a1f0ad2 0xb3407a80c30f0a 0x7c00c811d073e 0x30e4e8874b0117) (w 0x2744011808b00b9 0x8c42780c28047 0x34029893c8047 0x1a52006c01f1292)) (q (w 0x2214101831301d6 0x8c122878506ae 0x24c4b0400d801a 0x25c1dc40238022) (w 0x1da011c02300ce 0x444389405383d6 0x40400e40238046 0xbc29e825101a2))))))) (q (q (q (q (q (q (w 0x21e44598856803b 0x7202ec44b028a 0x217c00ec05d0086 0x3400f894903d6) (w 0x252400e405d8046 0x217c0068023003e 0x8e0088686803b 0x144c0f6811f0752)) (q (w 0x202200ec05d003a 0x145202ec7cb01b6 0x7a42a9805301a6 0x7c4a4801d127a) (w 0x1060e48040803b 0xeec128805d0f06 0x1bd4017811900ea 0x7400f89491066))) (q (q (w 0x47202ec00d0032 0x1f6c04d82cd073e 0x1cac08883dd07da 0x7c4a480fd00ea) (w 0x1c6a033c05d003a 0x14c08b80c900a2 0x238449e81e90aa6 0x174078811906ae)) (q (w 0x1bd401780670392 0x7400f89491066 0x26a006c00d0032 0xfb406689fd058a) (w 0x1c9c3e5811107ba 0xeec02e8067001a 0x1bd4017811901fa 0x7400f89491066)))) (q (q (q (w 0xdbc079400d8032 0x3600e800d0896 0x24c0118899004d 0x85c0f3885f1126) (w 0x229c42c400d801a 0x7630288350f0a 0xb1c053833500c9 0x1dfc3b980cf08ce)) (q (w 0x1b0c3b7877b0dea 0x41c08a89650a7a 0x7600e87130f0a 0x12a013c02f0e26) (w 0xc4c52883db01d6 0x215a028c547110a 0x1c01140538aa2 0x1c4c122801c800f))) (q (q (w 0x1fdc098802f0086 0x2640118a29018e 0x20cc00680190126 0x154c49e801f1292) (w 0x252428a805103fe 0x9c49e401d803e 0x143c00280d2804f 0x9c0248784800b)) (q (w 0x22841b581fc804f 0x36c3b94043842e 0xf3c03188a30f06 0x1e143898049004e) (w 0x10c30b802f0032 0x741a48071000a 0x14c028800d1066 0x8a002c01f1292))))) (q (q (q (q (w 0x140f581ed13a2 0x814496801f0026 0x228c0018778800b 0x663fb800d8eda) (w 0x7600f89491095 0x14b4013c2170019 0x1400e801f1292 0x77c4238005925a)) (q (w 0x2141b04005800a 0x24003401d8686 0x1c2c001809e800f 0x342b8817e8013) (w 0x145c0c08a0b042e 0xc3e240439086 0xc3f740498dfe 0x282c00640518e16))) (q (q (w 0x1ac043817c801b 0x17bc12b814111d2 0x29942e6806902ba 0x1dec23680330276) (w 0x1dcc37a877f0ede 0xbc0de87130226 0x24b4002807d1056 0x11401080431416)) (q (w 0x28cc3fb8571001a 0x1a006ca0b004e 0x15a452883db093e 0x24b400685470626) (w 0xfe43bd400d9416 0x28f442481430ede 0x17ac0de81190162 0x1b0c305865d0c0e)))) (q (q (q (w 0x20d42b284990912 0x9441e781630c0a 0x1c4c3c280050ee6 0x145c37a8075005e) (w 0x340218a0b125a 0x864cb8571008a 0x145c10b801500f1 0x145c01089f90166)) (q (w 0x177c334817c802b 0x244430381350272 0x58c05082c7102e 0x1dec067846d0232) (w 0x6f43b986f50ede 0x1d4121802f0f0a 0x24b428b884f000a 0x24f400680431416))) (q (q (w 0x15c43fb8045002a 0xfc03d8a0b0032 0x2ea006c205125a 0x5609d849504a6) (w 0xee2010c24f017d 0x4604b80930022 0xf2013c24f031d 0x40c0b6402f8442)) (q (w 0x17cc0b980810782 0x11e430883450306 0xe415c81a10256 0x110c02680b90312) (w 0x12341118985016e 0x934001813b08e2 0x181445685f70bae 0x18242db86070bd6)))))) (q (q (q (q (q (w 0x246a01ec1c10106 0x131c0fb403f891e 0x116371810e8087 0xda029c2c700a9) (w 0x26401b40558c2e 0x18e09b879480bb 0x1cfa032c0490f21 0x1e7a033c7350006)) (q (w 0x24c32f405180a2 0x5c08d880e80d3 0x11b405e87ce802f 0x11c4384407182aa) (w 0x39404140758e0e 0x18144f34077837a 0x4a03cc1bd0042 0x1a74341407b82ae))) (q (q (w 0x93c246822308de 0x20600687b680fb 0x1132042c00d0e11 0x564009408786da) (w 0x24e12c80c08117 0x5a04bc00d0f9d 0x91c06e4017886e 0x24e12280928133)) (q (w 0x69204dc4830215 0x148c009409f84a2 0x29e29080128143 0x4a058c54f0025) (w 0x9dc00940b38aa2 0x2ee2bf80128173 0x4a05fc5810025 0x24401b40138afa)))) (q (q (q (w 0x3061f780368123 0x2aa01bc151006d 0x2bc16e40ab891a 0x11a416380ed0156) (w 0x167433585bb0562 0x1ec0c640ab891a 0x37c05f40af9292 0x1aa045c08b0026)) (q (w 0xf12018c031037e 0x7ac011406b912e 0x2fa061c0ad03da 0x30c0ff40bf80f6) (w 0x28405c820a818f 0xde01b856a8193 0x82404e813f00a5 0x2840f780b90192))) (q (q (w 0x276113816680a7 0x18630680610521 0x18433686a700dd 0x186127813b037a) (w 0x15201bc059006d 0x28c385406f8186 0x18603a80608143 0x126a03ac49b0006)) (q (w 0x1d44a8806f00c2 0x3404e892d000a 0x27449680370012 0x30c02a80668013) (w 0x27400487350de2 0xccc30784168013 0xd1c0968029033a 0x199c01c8189016e))))) (q (q (q (q (w 0x9c35386a10bf2 0x540658683053e 0x9340de813b07a6 0x284002848d08e2) (w 0x126c00480850006 0x24b44a88003013a 0x2cc05880068013 0x257c0bf8008800f)) (q (w 0x5611681668013 0x26433180531279 0x3e423782b10b3a 0x21410e848b0092) (w 0x22014c0030142 0xa437a4015802a 0x3dc297814b026e 0x5400181551292))) (q (q (w 0x24b44a880090936 0x252407b8176802b 0xbc00a800902aa 0x5605380be8013) (w 0x15a450f847b01cd 0x67c02f81908053 0xca402681650bf2 0x32c2f486a70212)) (q (w 0x1e40138041013e 0x11c412783c90042 0x724002813b091a 0x1400582d30fa2) (w 0x244a8800d12be 0x1e0a010c92d0936 0x27440104027801a 0x82020c6f5006f)))) (q (q (q (w 0x1bfa010c0411062 0x14042813b00fa 0x24b4004849b0042 0x8401b870a8043) (w 0x1bc4a8402192be 0xde010892d0006 0x140de8495013d 0x2424d892d006e)) (q (w 0x2b40378050806f 0x10601b80210f3e 0x1401e800d101d 0x1e7c37387bb0082) (w 0x84004849b006e 0x244011402192be 0x4c43680fe8047 0x15ac4a482270176))) (q (q (w 0x24014804900b2 0x254416984e500b2 0x2401080050936 0x3042b54013925a) (w 0x8402c80130053 0x2e006800a8027 0x8400980590315 0x7942a280928027)) (q (w 0x162c0ba817302da 0xd42d285a30bea 0x11e401d829d0256 0x2dc02684eb033a) (w 0xe40c481910886 0x17dc45685eb0b6e 0x181c304801b0bf6 0x1dc48886030c0a))))))))) (q (q (q (q (q (q (w 0x44c09d81bd0522 0x126c2468471049a 0x24b400280130012 0x214093800b0027) (w 0x164014400b8026 0x4e496800312a2 0x22b401e829d0885 0x20c06a86050036)) (q (w 0x4ec2468013049a 0x126c23881c9000a 0x24b400481190042 0x4bc49e40138016) (w 0x228410b8057012e 0x2408c800d0f06 0x164002813b037a 0xc4a880130936))) (q (q (w 0x257c0058021125a 0x9a001c02f00da 0x25442340098fee 0x2e00480030936) (w 0x1a6c511812911b1 0x131c24686630d02 0x126c00484630006 0x123402180028027)) (q (w 0xcac07e849b0012 0x25444a6800912be 0x180200dc003003e 0x802010c19510de) (w 0x8451f819500d2 0x24b4110886b01fa 0xc004801b003e 0x943b9401b92be)))) (q (q (q (w 0xc00f892d0036 0x943bd402192be 0x5a44a880210156 0x6c07e809d0142) (w 0x257c001801f125a 0x1aa010c49b0012 0x5dc28585090246 0x88400d80210292)) (q (w 0x86001801f125a 0x219c3e982550309 0x14dc00d80fd0026 0x24b4004895f0042) (w 0x24b40058003003e 0xe0028003003e 0xa004c02d05b9 0x111c001400b886e))) (q (q (w 0xd2c1a980448027 0x7e15f80028037 0xa010c4b50005 0x128c00140258896) (w 0xa643c8002804f 0xa016c30b0005 0x2c0b8402f82d6 0xd60bc80028017)) (q (w 0xa01bc1050005 0x21c0014017802e 0xd2405280448007 0x11ec00380e3059a) (w 0x94009801f0242 0x14496813d001a 0x1e077883301ae 0x94013801b0051))))) (q (q (q (q (w 0x12a009c02f0026 0x1a00dc021004e 0x6a003c0ef0026 0x1c0164013805e) (w 0x261598008800f 0x2344ed805b1249 0xbbc045401b8c86 0x81409e401f800e)) (q (w 0x96102892c8043 0xa602e8027818e 0x3a402780730001 0x17ac32e803111e6) (w 0x182c09a8139021a 0x58c40b89110c0e 0x6f41268119079e 0x1c0198025000a))) (q (q (w 0x89401b85308003 0x25a018c0211292 0xac04080710002 0xa40068005079e) (w 0x94061803112be 0x5c0014001800e 0x203c01786e310ae 0x4c0014017801a)) (q (w 0x1f4401786e310ae 0x2174303810d10ea 0x9c03f8011002e 0x934018895f0002) (w 0x1401089490052 0x2a000c0250186 0x27a416d8089001e 0xefc5098705058e)))) (q (q (q (w 0x177c01f85650776 0x1a1402e866f106a 0x248c29486810d06 0x7141ab824f0922) (w 0x11a41958025000a 0x1c00080850dfe 0x6400080350e16 0x840bf4001840a)) (q (w 0x3ec00a40038002 0x228428783510152 0x52c03d80af0726 0x1c000802101c2) (w 0x94092898c8017 0x4d40af400f8006 0xd7c20282d70b1a 0xe1405a8009003a))) (q (q (w 0x19bc2f885df0c76 0x1a84193832f0c86 0x23c065869b0d4e 0x1bc435986fb07a6) (w 0x71441680bd0136 0x2840428005049e 0x18c1638951067e 0x844a480650016)) (q (w 0xc0008025024a 0xd52004c205000e 0x340238161003e 0x8400080031292) (w 0x24401280230016 0x6a004c009001e 0x3144d6869b064e 0x36400486f70a7a)))))) (q (q (w 0x18c163800f00fe 0x1bc405e809b0016 0x714127882d00ca 0x1bec04280a11292) (w 0x40018951024a 0x1c0108025000a 0x4f40934001840a 0x1682050002)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4149,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2392,Z3613⟩,⟨Z441,Z1604,Z2753,Z3826⟩,⟨Z758,(R u37 Z1915 37),(R u57 Z2925 57),Z3950⟩,⟨Z1089,Z2170,(R Z3260 u128 128),(R Z4045 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u124 (R u90 Z1433 90) 124),(R (R Z2458 u44 44) u64 64),Z3658⟩,⟨Z497,(R u37 (R u1 Z1677 1) 37),Z2783,Z3876⟩,⟨Z794,(R u101 (R u71 Z2000 71) 101),(R u121 Z3037 121),Z3971⟩,⟨(R u7 Z1148 7),(R u124 Z2255 124),Z3339,Z4078⟩⟩,⟨⟨Z287,Z1499,(R Z2566 u58 58),Z3715⟩,⟨Z602,(R (R Z1760 u66 66) u100 100),Z2806,Z3902⟩,⟨Z921,(R u57 Z2070 57),(R u57 Z3117 57),Z3991⟩,⟨Z1195,Z2333,Z3424,Z4102⟩⟩,⟨⟨(R u7 Z339 7),Z1568,(R Z2646 u113 113),Z3764⟩,⟨(R Z701 u94 94),(R Z1844 u44 44),Z2855,Z3928⟩,⟨(R Z994 u28 28),(R (R Z2140 u44 44) u58 58),(R (R Z3181 u58 58) u64 64),Z4010⟩,⟨Z1233,Z2367,Z3501,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4154,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1389,Z2406,Z3617⟩,⟨Z453,(R (R Z1628 u28 28) u64 64),Z2762,Z3830⟩,⟨Z768,(R u101 Z1936 101),(R u121 Z2935 121),Z3956⟩,⟨Z1098,(R (R Z2194 u44 44) u59 59),Z3318,Z4052⟩⟩,⟨⟨Z141,(R u124 Z1438 124),(R Z2484 u128 128),Z3665⟩,⟨Z540,(R u101 (R u65 Z1703 65) 101),Z2790,Z3880⟩,⟨(R u1 Z814 1),Z2025,(R u121 Z3041 121),Z3975⟩,⟨(R u71 Z1167 71),(R u124 Z2265 124),Z3372,Z4086⟩⟩,⟨⟨(R u7 Z306 7),Z1509,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3721⟩,⟨Z631,Z1788,Z2813,Z3912⟩,⟨Z947,(R u121 Z2093 121),(R u121 Z3136 121),Z3995⟩,⟨Z1200,Z2341,Z3433,(R Z4107 u100 100)⟩⟩,⟨⟨(R u7 Z344 7),Z1582,Z2653,Z3780⟩,⟨(R u7 Z710 7),(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64),Z3936⟩,⟨Z1028,Z2145,(R (R (R Z3206 u94 94) u122 122) u128 128),Z4016⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2371,Z3509,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4164,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1393,Z2418,Z3632⟩,⟨(R u90 Z472 90),(R (R Z1632 u28 28) u64 64),Z2768,Z3835⟩,⟨Z773,Z1957,(R u121 Z2941 121),Z3961⟩,⟨Z1102,Z2217,Z3324,(R Z4067 u100 100)⟩⟩,⟨⟨Z160,Z1469,(R u57 Z2493 57),Z3689⟩,⟨Z557,Z1726,Z2794,Z3886⟩,⟨(R u65 Z849 65),Z2031,(R u124 (R (R Z3102 u116 116) u122 122) 124),Z3980⟩,⟨(R u71 Z1174 71),(R u101 Z2304 101),Z3384,Z4090⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1516,(R Z2615 u59 59),Z3754⟩,⟨Z652,Z1817,Z2824,Z3919⟩,⟨Z966,(R u121 Z2106 121),(R u121 Z3143 121),Z4001⟩,⟨Z1212,Z2346,Z3439,(R Z4112 u100 100)⟩⟩,⟨⟨Z386,Z1589,Z2660,Z3787⟩,⟨(R u7 Z723 7),(R u101 (R Z1904 u69 69) 101),(R Z2885 u64 64),Z3940⟩,⟨Z1054,Z2156,Z3211,(R Z4037 u27 27)⟩,⟨(R u121 Z1276 121),Z2375,Z3515,Z4139⟩⟩⟩,⟨⟨⟨Z88,Z1425,Z2434,Z3652⟩,⟨(R u90 Z485 90),(R (R Z1658 u94 94) u128 128),Z2773,Z3868⟩,⟨Z777,(R u37 (R u7 Z1974 7) 37),(R u124 (R u121 Z3027 121) 124),Z3967⟩,⟨(R u7 Z1137 7),Z2221,Z3331,Z4073⟩⟩,⟨⟨Z261,(R Z1495 u94 94),Z2560,Z3708⟩,⟨(R (R Z571 u28 28) u44 44),Z1734,Z2798,Z3898⟩,⟨Z876,Z2051,(R u57 Z3110 57),Z3986⟩,⟨Z1187,(R u101 Z2320 101),Z3390,Z4096⟩⟩,⟨⟨(R u71 Z330 71),Z1556,(R Z2620 u59 59),Z3760⟩,⟨Z678,Z1834,Z2834,Z3923⟩,⟨Z973,Z2124,Z3158,Z4006⟩,⟨Z1224,Z2359,Z3454,Z4118⟩⟩,⟨⟨(R u65 Z418 65),Z1594,(R u37 Z2716 37),Z3818⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),(R (R Z2910 u116 116) u128 128),Z3945⟩,⟨(R Z1072 u69 69),(R Z2166 u122 122),(R (R Z3236 u59 59) u64 64),(R Z4041 u27 27)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2383,Z3534,Z4143⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4151,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1372,Z2394,Z3614⟩,⟨Z444,Z1606,Z2755,Z3827⟩,⟨Z759,(R u101 Z1932 101),(R u57 Z2926 57),Z3951⟩,⟨Z1092,Z2188,(R Z3261 u128 128),(R Z4046 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u90 Z1434 90),(R (R Z2460 u44 44) u64 64),Z3660⟩,⟨Z500,(R u37 (R u1 Z1678 1) 37),Z2784,Z3877⟩,⟨Z799,Z2011,(R u121 Z3038 121),Z3972⟩,⟨(R u7 Z1149 7),Z2256,Z3351,(R Z4080 u100 100)⟩⟩,⟨⟨Z293,Z1502,(R Z2567 u58 58),Z3716⟩,⟨(R Z620 u5 5),(R (R Z1761 u66 66) u100 100),Z2807,(R Z3905 u27 27)⟩,⟨Z924,(R u57 Z2074 57),(R u57 Z3118 57),Z3992⟩,⟨Z1196,Z2335,Z3425,(R Z4103 u100 100)⟩⟩,⟨⟨(R u7 Z340 7),Z1569,Z2648,Z3775⟩,⟨(R Z702 u94 94),(R u37 Z1873 37),Z2856,Z3930⟩,⟨(R Z995 u28 28),(R (R Z2141 u44 44) u58 58),(R Z3183 u58 58),Z4011⟩,⟨(R u57 Z1253 57),Z2368,Z3505,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4156,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1390,Z2408,Z3618⟩,⟨Z455,(R (R Z1629 u28 28) u64 64),Z2764,Z3831⟩,⟨Z770,(R u101 Z1937 101),(R u121 Z2937 121),Z3958⟩,⟨Z1099,Z2197,Z3319,Z4055⟩⟩,⟨⟨Z155,(R u124 Z1439 124),(R Z2485 u128 128),Z3666⟩,⟨Z541,Z1712,Z2791,Z3881⟩,⟨(R u1 Z823 1),Z2028,(R (R u124 (R (R Z3099 u116 116) u122 122) 124) u128 128),Z3976⟩,⟨(R u71 Z1169 71),(R u124 Z2268 124),Z3373,Z4087⟩⟩,⟨⟨(R u7 Z311 7),Z1510,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3722⟩,⟨Z635,Z1791,Z2815,Z3913⟩,⟨Z952,(R u121 Z2096 121),(R u121 Z3137 121),Z3997⟩,⟨Z1202,Z2342,Z3434,(R Z4108 u100 100)⟩⟩,⟨⟨Z360,Z1584,Z2654,Z3782⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),(R Z2881 u64 64),Z3937⟩,⟨Z1032,Z2147,(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4034 u27 27)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2372,Z3510,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4167,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u90 Z1422 90),Z2420,Z3635⟩,⟨(R u90 Z476 90),(R (R Z1654 u94 94) u128 128),Z2770,Z3854⟩,⟨Z774,(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121),(R Z3963 u27 27)⟩,⟨(R (R Z1123 u82 82) u94 94),Z2218,Z3327,Z4070⟩⟩,⟨⟨Z161,Z1470,(R u57 Z2497 57),Z3690⟩,⟨(R Z567 u28 28),Z1727,Z2795,Z3895⟩,⟨(R (R Z859 u82 82) u113 113),Z2033,(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128),(R Z3982 u27 27)⟩,⟨(R u71 Z1175 71),(R u101 Z2310 101),Z3385,Z4092⟩⟩,⟨⟨(R u71 Z319 71),Z1520,(R Z2616 u59 59),Z3756⟩,⟨Z664,Z1819,Z2829,Z3920⟩,⟨Z968,(R u121 Z2109 121),(R u121 Z3144 121),Z4003⟩,⟨Z1213,Z2348,Z3443,(R Z4113 u100 100)⟩⟩,⟨⟨(R u1 Z389 1),Z1590,Z2663,Z3789⟩,⟨(R u7 Z725 7),Z1905,Z2888,Z3941⟩,⟨Z1058,Z2158,(R (R Z3232 u59 59) u64 64),(R (R Z4038 u27 27) u100 100)⟩,⟨(R u121 Z1277 121),Z2377,Z3517,Z4140⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u124 Z1427 124),Z2435,Z3653⟩,⟨(R Z488 u66 66),Z1659,Z2776,Z3873⟩,⟨Z778,(R u101 (R u71 Z1988 71) 101),(R u124 (R u121 Z3028 121) 124),(R Z3968 u100 100)⟩,⟨(R u7 Z1139 7),Z2222,Z3333,Z4074⟩⟩,⟨⟨Z264,(R Z1496 u94 94),(R Z2562 u58 58),Z3710⟩,⟨(R (R Z572 u28 28) u44 44),Z1735,Z2799,Z3899⟩,⟨Z877,Z2052,(R u57 Z3111 57),(R Z3987 u100 100)⟩,⟨Z1191,Z2329,Z3397,Z4099⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1557,(R (R Z2641 u113 113) u116 116),Z3761⟩,⟨Z679,(R Z1839 u44 44),Z2837,Z3924⟩,⟨Z982,Z2126,Z3178,Z4007⟩,⟨Z1225,Z2361,Z3458,Z4121⟩⟩,⟨⟨(R u65 Z424 65),Z1595,(R u101 Z2729 101),Z3820⟩,⟨(R u71 Z748 71),(R u37 Z1910 37),(R (R Z2911 u116 116) u128 128),Z3946⟩,⟨Z1076,(R Z2167 u122 122),Z3252,(R Z4042 u27 27)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z2385,Z3589,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4152,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1385,Z2395,Z3615⟩,⟨Z447,Z1614,Z2758,Z3828⟩,⟨Z761,(R u101 Z1933 101),(R u57 Z2928 57),Z3952⟩,⟨Z1094,(R (R Z2191 u44 44) u59 59),(R Z3262 u128 128),(R Z4048 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u124 (R u90 Z1435 90) 124),(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨(R Z519 u27 27),(R u101 (R u65 Z1692 65) 101),Z2786,Z3878⟩,⟨Z804,Z2022,(R u121 Z3039 121),Z3973⟩,⟨(R u71 Z1161 71),(R u124 Z2259 124),Z3352,Z4083⟩⟩,⟨⟨(R u7 Z304 7),Z1503,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3718⟩,⟨(R Z621 u5 5),Z1765,Z2808,(R Z3906 u27 27)⟩,⟨(R Z942 u27 27),(R u57 Z2076 57),(R u57 Z3124 57),Z3993⟩,⟨Z1197,Z2339,Z3427,(R Z4105 u100 100)⟩⟩,⟨⟨(R u7 Z341 7),(R Z1579 u27 27),Z2650,Z3776⟩,⟨(R Z704 u94 94),(R u37 Z1879 37),Z2859,Z3932⟩,⟨(R Z996 u28 28),(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64),Z4012⟩,⟨(R u57 Z1254 57),Z2369,Z3506,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4157,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1391,Z2411,Z3619⟩,⟨(R Z465 u26 26),(R Z1630 u64 64),Z2766,Z3832⟩,⟨Z771,(R u101 Z1939 101),(R u121 Z2938 121),Z3959⟩,⟨Z1100,Z2201,Z3321,Z4063⟩⟩,⟨⟨Z157,(R u124 Z1440 124),(R Z2487 u128 128),Z3668⟩,⟨Z546,Z1723,Z2792,Z3883⟩,⟨(R u1 Z830 1),Z2029,(R (R u124 (R (R Z3100 u116 116) u122 122) 124) u128 128),Z3978⟩,⟨(R u71 Z1171 71),(R Z2271 u100 100),Z3380,Z4088⟩⟩,⟨⟨(R u7 Z315 7),Z1514,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3724⟩,⟨(R Z647 u69 69),(R Z1813 u100 100),Z2817,Z3914⟩,⟨Z958,(R u121 Z2100 121),(R u121 Z3138 121),Z3998⟩,⟨Z1209,Z2343,Z3436,(R Z4109 u100 100)⟩⟩,⟨⟨(R u71 Z368 71),Z1585,Z2657,Z3783⟩,⟨(R u7 Z719 7),(R u101 Z1898 101),(R Z2883 u64 64),Z3938⟩,⟨(R Z1049 u5 5),Z2152,(R (R Z3209 u94 94) u122 122),(R Z4035 u27 27)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2373,Z3512,Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u90 Z1423 90),Z2430,Z3645⟩,⟨(R u90 Z478 90),(R (R Z1655 u94 94) u128 128),Z2771,Z3861⟩,⟨Z775,(R u37 (R u7 Z1971 7) 37),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3964⟩,⟨(R (R Z1127 u82 82) u94 94),Z2219,Z3328,Z4071⟩⟩,⟨⟨Z163,Z1473,(R u57 Z2499 57),Z3696⟩,⟨(R (R Z569 u28 28) u44 44),Z1728,Z2796,Z3896⟩,⟨Z865,Z2034,Z3105,Z3984⟩,⟨Z1182,(R u101 Z2311 101),Z3386,Z4094⟩⟩,⟨⟨(R u71 Z320 71),Z1553,(R Z2618 u59 59),Z3758⟩,⟨Z671,Z1822,Z2830,Z3921⟩,⟨Z970,Z2112,(R u121 Z3149 121),Z4004⟩,⟨Z1220,Z2349,Z3449,Z4115⟩⟩,⟨⟨Z410,Z1591,Z2666,Z3791⟩,⟨(R u71 Z739 71),(R u37 Z1906 37),(R (R Z2907 u116 116) u128 128),(R Z3943 u27 27)⟩,⟨Z1060,Z2161,(R (R Z3233 u59 59) u64 64),(R Z4039 u27 27)⟩,⟨(R u121 Z1279 121),Z2379,Z3519,Z4141⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u124 Z1429 124),Z2437,Z3654⟩,⟨Z493,(R u37 (R u1 Z1666 1) 37),Z2780,Z3874⟩,⟨Z780,(R u101 (R u71 Z1997 71) 101),(R u124 (R u121 Z3029 121) 124),Z3969⟩,⟨(R u7 Z1145 7),Z2250,Z3335,Z4075⟩⟩,⟨⟨(R Z269 u5 5),(R Z1497 u94 94),(R Z2563 u58 58),Z3712⟩,⟨Z588,Z1737,Z2802,Z3900⟩,⟨Z880,(R Z2060 u100 100),(R u57 Z3112 57),Z3989⟩,⟨Z1193,Z2330,Z3401,Z4100⟩⟩,⟨⟨Z334,Z1562,(R (R Z2642 u113 113) u116 116),Z3762⟩,⟨Z683,(R Z1842 u44 44),Z2841,Z3925⟩,⟨(R Z992 u28 28),Z2135,(R (R Z3179 u58 58) u64 64),Z4008⟩,⟨Z1229,Z2362,Z3469,Z4125⟩⟩,⟨⟨(R u65 Z431 65),Z1598,(R u101 Z2736 101),Z3823⟩,⟨(R u71 Z749 71),(R u37 Z1911 37),(R u57 Z2923 57),Z3947⟩,⟨Z1080,(R Z2168 u122 122),(R Z3258 u128 128),(R Z4043 u27 27)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2388,Z3610,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4153,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1388,Z2401,Z3616⟩,⟨Z451,(R Z1627 u28 28),Z2760,Z3829⟩,⟨Z764,(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3954⟩,⟨Z1097,(R (R Z2193 u44 44) u59 59),Z3317,(R Z4049 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u124 (R u90 Z1436 90) 124),(R Z2482 u128 128),Z3663⟩,⟨Z538,(R u101 (R u65 Z1698 65) 101),Z2788,Z3879⟩,⟨Z811,Z2023,(R u121 Z3040 121),Z3974⟩,⟨(R u71 Z1163 71),(R u124 Z2261 124),Z3359,Z4085⟩⟩,⟨⟨(R u7 Z305 7),Z1504,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3719⟩,⟨Z628,Z1773,Z2811,Z3908⟩,⟨(R Z943 u27 27),(R u57 Z2080 57),(R u121 Z3132 121),Z3994⟩,⟨Z1199,Z2340,Z3432,(R Z4106 u100 100)⟩⟩,⟨⟨(R u7 Z343 7),Z1581,Z2651,Z3778⟩,⟨Z705,(R u37 Z1880 37),Z2862,Z3935⟩,⟨Z1023,(R (R Z2143 u44 44) u58 58),(R (R Z3205 u122 122) u128 128),Z4013⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2370,Z3508,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4163,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1392,Z2414,Z3620⟩,⟨(R u90 Z469 90),(R (R Z1631 u28 28) u64 64),Z2767,Z3833⟩,⟨Z772,(R u101 Z1941 101),(R u121 Z2940 121),Z3960⟩,⟨Z1101,Z2203,Z3322,Z4064⟩⟩,⟨⟨Z158,Z1447,(R u57 Z2490 57),Z3670⟩,⟨Z548,Z1724,Z2793,Z3885⟩,⟨Z833,Z2030,(R (R u124 (R Z3101 u122 122) 124) u128 128),Z3979⟩,⟨(R u71 Z1172 71),Z2299,Z3382,Z4089⟩⟩,⟨⟨(R u7 Z316 7),Z1515,Z2594,Z3733⟩,⟨(R Z651 u69 69),(R Z1814 u100 100),Z2821,(R Z3916 u100 100)⟩,⟨Z964,(R u121 Z2102 121),(R u121 Z3142 121),(R Z4000 u27 27)⟩,⟨Z1210,Z2345,Z3437,(R Z4110 u100 100)⟩⟩,⟨⟨(R u71 Z369 71),Z1588,Z2659,Z3784⟩,⟨(R u7 Z722 7),(R u101 Z1901 101),(R Z2884 u64 64),Z3939⟩,⟨Z1051,Z2154,(R (R (R Z3210 u94 94) u122 122) u128 128),(R Z4036 u27 27)⟩,⟨(R u121 Z1274 121),Z2374,Z3514,Z4138⟩⟩⟩,⟨⟨⟨Z61,(R u124 (R u90 Z1424 90) 124),Z2432,Z3651⟩,⟨(R u90 Z482 90),(R (R Z1656 u94 94) u128 128),Z2772,Z3866⟩,⟨Z776,(R u37 (R u7 Z1973 7) 37),(R u124 (R u121 Z3026 121) 124),Z3966⟩,⟨(R (R Z1128 u82 82) u94 94),Z2220,Z3330,Z4072⟩⟩,⟨⟨Z164,(R Z1494 u94 94),Z2541,Z3707⟩,⟨(R (R Z570 u28 28) u44 44),Z1732,Z2797,Z3897⟩,⟨Z868,Z2035,(R u57 Z3106 57),Z3985⟩,⟨Z1184,(R u101 Z2316 101),Z3388,Z4095⟩⟩,⟨⟨(R u71 Z321 71),Z1555,(R Z2619 u59 59),Z3759⟩,⟨Z675,Z1831,Z2832,Z3922⟩,⟨Z971,Z2117,(R u121 Z3150 121),(R Z4005 u100 100)⟩,⟨Z1222,Z2358,Z3452,Z4116⟩⟩,⟨⟨(R u65 Z415 65),Z1592,(R u37 Z2703 37),Z3816⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),(R Z2909 u128 128),Z3944⟩,⟨Z1067,(R Z2164 u122 122),(R (R Z3234 u59 59) u64 64),(R Z4040 u27 27)⟩,⟨(R u121 Z1280 121),Z2382,Z3528,Z4142⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u90 Z1431 90),(R (R Z2456 u44 44) u64 64),Z3656⟩,⟨Z494,(R u37 (R u1 Z1672 1) 37),Z2781,Z3875⟩,⟨Z788,(R u101 (R u71 Z1999 71) 101),(R u121 Z3036 121),Z3970⟩,⟨(R u7 Z1146 7),(R u124 Z2252 124),Z3337,Z4077⟩⟩,⟨⟨(R Z270 u5 5),(R Z1498 u94 94),(R Z2565 u58 58),Z3713⟩,⟨Z599,Z1755,Z2803,Z3901⟩,⟨Z917,(R u57 Z2067 57),(R u57 Z3116 57),Z3990⟩,⟨Z1194,Z2332,Z3413,Z4101⟩⟩,⟨⟨(R u7 Z335 7),Z1563,(R (R Z2644 u113 113) u116 116),Z3763⟩,⟨Z685,(R Z1843 u44 44),Z2843,Z3926⟩,⟨Z993,(R (R Z2138 u44 44) u58 58),(R (R Z3180 u58 58) u64 64),Z4009⟩,⟨Z1231,Z2365,Z3477,Z4129⟩⟩,⟨⟨Z440,Z1600,(R u101 Z2742 101),Z3824⟩,⟨(R u71 Z751 71),(R u37 Z1912 37),(R u57 Z2924 57),(R Z3948 u100 100)⟩,⟨Z1087,(R Z2169 u122 122),(R Z3259 u128 128),(R Z4044 u27 27)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2389,Z3612,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
