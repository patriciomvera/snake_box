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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3539273) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 125359358771296) (lf 1384489) (lf 1384489)) (lf 1925325) (lf 16846266603)) (node (node (lf 1187857) (lf 3359091) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 51132995624981) (lf 9372022478413690945710)) (node (node (lf 1261025489527685128) (lf 10201194520) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 170428463464470) (lf 53332555816989) (lf 9372081034554964132026)) (node (node (lf 35736342749209) (lf 126456320278586) (lf 35736342749209) (lf 35736342749209)) (lf 35738356260897) (lf 12986944728738600452128) (lf 3424537))) (node (node (node (lf 78582687194285503361908741) (lf 3424599) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 101166412513416) (lf 14027432133) (lf 62129722466349)) (node (node (lf 14027202705) (lf 3359103) (lf 14027202705) (lf 14027202705)) (lf 26941055115281) (lf 990910679573217476) (lf 1085498367919390896)) (node (node (lf 102814874558611) (lf 10469629980) (lf 102814874558611) (lf 102814874558611)) (lf 94905178124558541550665770) (lf 123709890977949) (lf 69826438225983)) (node (node (lf 123705863954589) (lf 1695811) (lf 123705863954589) (lf 123705863954589)) (lf 581699) (lf 7181475939) (lf 3309861))) (node (node (node (lf 2751602697) (lf 3440993) (lf 2751602697) (lf 2751602697)) (lf 129205167038635) (lf 1827023) (lf 139104396091597)) (node (node (lf 46731190509587) (lf 12483354682) (lf 46731190509587) (lf 46731190509587)) (lf 132503030833321) (lf 9076770979996205891734) (lf 137455463973042)) (node (node (lf 121506840682645) (lf 13892911144) (lf 121506840682645) (lf 121506840682645)) (lf 68723839311901) (lf 9298167940976811344028) (lf 3252619)) (node (node (lf 1335331) (lf 16913031292) (lf 1335331) (lf 1335331)) (lf 125908377247941) (lf 1876164) (lf 3178801))) (node (node (node (lf 139271) (lf 3539303) (lf 139271) (lf 139271)) (lf 97318390292621) (lf 1080978823360118928) (lf 69826572574767)) (node (node (lf 1677910035) (lf 15301927012) (lf 1677910035) (lf 1677910035)) (lf 1532083) (lf 6107586587) (lf 8389615707)) (node (node (lf 6375596055) (lf 117659287601196) (lf 6375596055) (lf 6375596055)) (lf 69823216705567) (lf 105785658223678075989245982) (lf 3195149)) (node (node (lf 55528088969221) (lf 16913129596) (lf 55528088969221) (lf 55528088969221)) (lf 12101532530699875680264) (lf 7584161895) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 139653010145376) (lf 26940786663433) (lf 26940786663433)) (lf 1925315) (lf 1941613)) (node (node (lf 5435957257) (lf 3539315) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 1531274456545771540) (lf 62129856716849)) (node (node (lf 119307817394313) (lf 123155503644696) (lf 119307817394313) (lf 119307817394313)) (lf 12953526441) (lf 53332555767885) (lf 1711436586065690684)) (node (node (lf 53328528777241) (lf 12885450816) (lf 53328528777241) (lf 53328528777241)) (lf 1441187619047702560) (lf 1585320401323032608) (lf 3195163))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (lf 32438747504683) (lf 15906480325) (lf 68726792233005)) (node (node (lf 5570256915) (lf 3473791) (lf 5570256915) (lf 5570256915)) (lf 35737416572945) (lf 990910679573102740) (lf 1007699)) (node (node (lf 981871590655615122) (lf 123155772080156) (lf 981871590655615122) (lf 981871590655615122)) (lf 1126004372998078634) (lf 123709890928845) (lf 1720444884026638398)) (node (node (lf 106113677893777) (lf 14228676692) (lf 106113677893777) (lf 106113677893777)) (lf 1630403) (lf 7181459491) (lf 3375401))) (node (node (node (lf 92368641532038) (lf 3539297) (lf 92368641532038) (lf 92368641532038)) (lf 1417261) (lf 7583965261) (lf 139104127590573)) (node (node (lf 46731190509573) (lf 1105987) (lf 46731190509573) (lf 46731190509573)) (lf 106114751733905) (lf 14564384981) (lf 17114783975)) (node (node (lf 990879889489084556) (lf 125355600674856) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362592315) (lf 1826911) (lf 3326211)) (node (node (lf 2886000675) (lf 14228774996) (lf 2886000675) (lf 2886000675)) (lf 6912925767) (lf 13208364209916567371814) (lf 3424567))) (node (node (node (lf 647215) (lf 3211631) (lf 647215) (lf 647215)) (lf 129754184655018) (lf 5704933395) (lf 69826438291503)) (node (node (lf 5838725143) (lf 16107233392) (lf 5838725143) (lf 5838725143)) (lf 12550824083) (lf 14832853203) (lf 8523833403)) (node (node (lf 10805829783) (lf 131952938975276) (lf 10805829783) (lf 10805829783)) (lf 106115691405471) (lf 123710025162911) (lf 3260687)) (node (node (lf 2751782947) (lf 123159530176596) (lf 2751782947) (lf 2751782947)) (lf 647245) (lf 62129454227497) (lf 3506497)))) (node (node (node (node (lf 106663500726406) (lf 3375445) (lf 106663500726406) (lf 106663500726406)) (node (lf 10920688686960707141640) (lf 139653278580836) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5436448837) (lf 68726792478821)) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040583343) (lf 119311307530437) (lf 111225344864161882050265136)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 1515689) (lf 53332555702301) (lf 139105067180253)) (node (node (lf 35736342700049) (lf 116561118134336) (lf 35736342700049) (lf 35736342700049)) (lf 106115691389105) (lf 123709622460577) (lf 3391773))) (node (node (node (lf 1368199) (lf 3211615) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 15906480269) (lf 139104396091627)) (node (node (lf 10403111059) (lf 10201653272) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 1540282755446358038) (lf 679987)) (node (node (lf 51129505521685) (lf 138548935098396) (lf 51129505521685) (lf 51129505521685)) (lf 35738222026797) (lf 123709890863261) (lf 1148555360443678910)) (node (node (lf 123705863905425) (lf 15033983072) (lf 123705863905425) (lf 123705863905425)) (lf 6778626117) (lf 13134568226422340206660) (lf 3506473))) (node (node (node (lf 24740957888517) (lf 3457381) (lf 24740957888517) (lf 24740957888517)) (lf 59926672416781) (lf 6510223377) (lf 8855504637150434525356)) (node (node (lf 117108525670547) (lf 1695879) (lf 117108525670547) (lf 117108525670547)) (lf 8855234388183685070992) (lf 15101272277) (lf 2015448)) (node (node (lf 2214846491) (lf 139649252048936) (lf 2214846491) (lf 2214846491)) (lf 4362592287) (lf 53332690001951) (lf 3449251)) (node (node (lf 11476983971) (lf 15034081376) (lf 11476983971) (lf 11476983971)) (lf 8486466157489704943750) (lf 135255904018598) (lf 3359035))) (node (node (node (lf 1433745) (lf 3342703) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 14698586323) (lf 140203907735787)) (node (node (lf 1253401) (lf 17046757502) (lf 1253401) (lf 1253401)) (lf 12349489300) (lf 16846151899) (lf 16980599019)) (node (node (lf 12819095707) (lf 12482797626) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 8265145767599913156766) (lf 3490065)) (node (node (lf 6912548903) (lf 138552693194836) (lf 6912548903) (lf 6912548903)) (lf 876623) (lf 7449976939) (lf 3211591)))) (node (node (node (node (lf 2483134469) (lf 3490133) (lf 2483134469) (lf 2483134469)) (node (lf 10920940892388331929608) (lf 138554572243056) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7315497029) (lf 62129722662989)) (node (node (lf 11879456905) (lf 3441021) (lf 11879456905) (lf 11879456905)) (lf 35737416622121) (lf 121510599237829) (lf 132507192107217)) (node (node (lf 10404368998033204142098) (lf 102265050841116) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12953526425) (lf 68725718556701) (lf 139105000063196)) (node (node (lf 87045020344130017658339344) (lf 126456722931776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 869299194036617376) (lf 1013431976714698912) (lf 3277089))) (node (node (node (lf 1677795333) (lf 3318163) (lf 1677795333) (lf 1677795333)) (lf 102816082665643) (lf 778319) (lf 139104127639725)) (node (node (lf 7748434236364146507923) (lf 11275395112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783081) (lf 122610110881991) (lf 2023603)) (node (node (lf 88521223397525) (lf 105564391079976) (lf 88521223397525) (lf 88521223397525)) (lf 68723570860077) (lf 139103053717661) (lf 9408965512754617893054)) (node (node (lf 8264866511433774596240) (lf 15436636262) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042086981) (lf 13134568226422339960868) (lf 3375405))) (node (node (node (lf 95118293082253) (lf 3408231) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651620) (lf 132506252353741) (lf 69826572574827)) (node (node (lf 14295441557) (lf 14362402902) (lf 14295441557) (lf 14295441557)) (lf 417827) (lf 1794139) (lf 1769656)) (node (node (lf 2080595991) (lf 13087637548) (lf 2080595991) (lf 2080595991)) (lf 4228341807) (lf 69825364418591) (lf 3522821)) (node (node (lf 55528088969251) (lf 15436734566) (lf 55528088969251) (lf 55528088969251)) (lf 7047094341) (lf 1108016365720617126) (lf 3195197))) (node (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 14698569875) (lf 140203773485287)) (node (node (lf 18143619751945) (lf 102264782405656) (lf 18143619751945) (lf 18143619751945)) (lf 4228276247) (lf 9224371956933029675162) (lf 17114816731)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 1144019871287689374) (lf 53332690051153) (lf 3211543)) (node (node (lf 127004935774371) (lf 126458199326806) (lf 127004935774371) (lf 127004935774371)) (lf 12175328519692063703106) (lf 7449960491) (lf 3408201))))) (node (node (node (node (node (lf 548899) (lf 3162443) (lf 548899) (lf 548899)) (node (lf 26940786663461) (lf 126458870415456) (lf 26940786663461) (lf 26940786663461)) (lf 1794255) (lf 15906726059)) (node (node (lf 1140957193) (lf 3391859) (lf 1140957193) (lf 1140957193)) (lf 12819243183) (lf 46734814781461) (lf 1974385)) (node (node (lf 1261025489527668744) (lf 13892780056) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 170427658059798) (lf 68725718605909) (lf 2072701)) (node (node (lf 53328528793625) (lf 131953878499386) (lf 53328528793625) (lf 53328528793625)) (lf 35738356162593) (lf 1585320401457348640) (lf 3473689))) (node (node (node (lf 1105927) (lf 3473751) (lf 1105927) (lf 1105927)) (lf 828759099802173576) (lf 14832771277) (lf 68726792429645)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 990910679573217428) (lf 132507124760752)) (node (node (lf 120407060603027) (lf 13892812828) (lf 120407060603027) (lf 120407060603027)) (lf 94905178124558541550665754) (lf 139103053766869) (lf 1720444884832075870)) (node (node (lf 106113677910169) (lf 1597519) (lf 106113677910169) (lf 106113677910169)) (lf 680003) (lf 6778806307) (lf 3227943))) (node (node (node (lf 2751668233) (lf 3473761) (lf 2751668233) (lf 2751668233)) (lf 102816082649251) (lf 1958095) (lf 139104396091565)) (node (node (lf 15944596496389) (lf 12885426183) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 9076798002144061472918) (lf 2089207)) (node (node (lf 121506572181645) (lf 116559507521576) (lf 121506572181645) (lf 121506572181645)) (lf 68723570745373) (lf 9298167940976811278492) (lf 3260675)) (node (node (lf 2617548835) (lf 17046683715) (lf 2617548835) (lf 2617548835)) (lf 116561924366530) (lf 15839568068) (lf 3309873))) (node (node (node (lf 253969) (lf 3391851) (lf 253969) (lf 253969)) (lf 130303739125901) (lf 1728595) (lf 69826438324327)) (node (node (lf 2080579607) (lf 15435874311) (lf 2080579607) (lf 2080579607)) (lf 1466531) (lf 8255135771) (lf 8389615675)) (node (node (lf 6375858207) (lf 123156845821996) (lf 6375858207) (lf 6375858207)) (lf 8523341871) (lf 123710025195735) (lf 3162383)) (node (node (lf 55528357404677) (lf 17046683727) (lf 55528357404677) (lf 55528357404677)) (lf 1477237857080344584) (lf 62129454243881) (lf 3408193)))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 126459138850916) (lf 57727649128487) (lf 57727649128487)) (lf 1925339) (lf 62129722712165)) (node (node (lf 3288604689) (lf 3252619) (lf 3288604689) (lf 3288604689)) (lf 16040452267) (lf 1531270608053633044) (lf 62129722499121)) (node (node (lf 7969714099905612644488) (lf 125354526933016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953526425) (lf 68725987057749) (lf 1711436586065559612)) (node (node (lf 35736342732817) (lf 13087801408) (lf 35736342732817) (lf 35736342732817)) (lf 11806208975238779502624) (lf 123710025212065) (lf 3244315))) (node (node (node (lf 581639) (lf 3490139) (lf 581639) (lf 581639)) (lf 32438613270563) (lf 13758931085) (lf 110016382146554406048989228)) (node (node (lf 82814444134824463330082835) (lf 3506559) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62126769446953) (lf 1761367) (lf 1007667)) (node (node (lf 981886983952621714) (lf 125354795368476) (lf 981886983952621714) (lf 981886983952621714)) (lf 1126004372998078618) (lf 139103322218709) (lf 14093884496544365527102)) (node (node (lf 123705863938193) (lf 14362001475) (lf 123705863938193) (lf 123705863938193)) (lf 1728707) (lf 1876069) (lf 3408169))) (node (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (lf 59926403964965) (lf 62128917192781) (lf 130307497500845)) (node (node (lf 10182728842672787832836) (lf 1597575) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 132504104607913) (lf 15101272279) (lf 17114783959)) (node (node (lf 990878240020267148) (lf 126455112319016) (lf 990878240020267148) (lf 990878240020267148)) (lf 35738356244511) (lf 53332690034775) (lf 3350935)) (node (node (lf 6644097059) (lf 14362001487) (lf 6644097059) (lf 6644097059)) (lf 98531217821735768159698950) (lf 13208337187768711561254) (lf 3473719))) (node (node (node (lf 9961593105864873607174) (lf 3260783) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1062946280693907596) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 84023517438318590189256710) (lf 16912449543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12416606357) (lf 16846135515) (lf 8255266875)) (node (node (lf 12819112095) (lf 138550008840236) (lf 12819112095) (lf 12819112095)) (lf 140200686117051) (lf 140202833862815) (lf 3293455)) (node (node (lf 56627600613411) (lf 125358553464916) (lf 56627600613411) (lf 56627600613411)) (lf 630851) (lf 7047258153) (lf 3522881)))) (node (node (node (node (lf 872488965) (lf 3391829) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929636) (lf 131956831289446) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 7315529805) (lf 59930565189677)) (node (node (lf 10805715085) (lf 3375485) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 119311307530389) (lf 13577312605488510795824)) (node (node (lf 32437673631771) (lf 139648178307096) (lf 32437673631771) (lf 32437673631771)) (lf 1515673) (lf 68725987057693) (lf 139105000063196)) (node (node (lf 53328528744465) (lf 117660629778496) (lf 53328528744465) (lf 53328528744465)) (lf 106115624272048) (lf 1013431976714764496) (lf 3522845))) (node (node (node (lf 1630343) (lf 3244383) (lf 1630343) (lf 1630343)) (lf 10994736881380318609451) (lf 1695823) (lf 132507057873069)) (node (node (lf 12013723795) (lf 10469212167) (lf 12013723795) (lf 12013723795)) (lf 97318524526761) (lf 1540278906820018198) (lf 1666398938913718322)) (node (node (lf 51129237020685) (lf 139648446742556) (lf 51129237020685) (lf 51129237020685)) (lf 35738222026781) (lf 139103322218653) (lf 1148555360443547838)) (node (node (lf 123708011454617) (lf 15301640259) (lf 123708011454617) (lf 123708011454617)) (lf 6778691653) (lf 13134568226422340206628) (lf 3522857))) (node (node (node (lf 9887797112474236461060) (lf 3506533) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59927477723173) (lf 7583965201) (lf 9298240007368015970476)) (node (node (lf 14295408787) (lf 14227767303) (lf 14295408787) (lf 14295408787)) (lf 8855301943827497287824) (lf 14564368537) (lf 2015416)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (lf 8523358271) (lf 69825498701855) (lf 3482023)) (node (node (lf 12013854883) (lf 15301640271) (lf 12013854883) (lf 12013854883)) (lf 5436399685) (lf 130857387475110) (lf 3391803))) (node (node (node (lf 1695889) (lf 3375473) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 14295916691) (lf 140203907735783)) (node (node (lf 18143619768341) (lf 85772107743256) (lf 18143619768341) (lf 18143619768341)) (lf 1458324) (lf 14967070875) (lf 16980599003)) (node (node (lf 14966579355) (lf 13087752250) (lf 14966579355) (lf 14966579355)) (lf 140200551866527) (lf 9371954918371161129118) (lf 3358995)) (node (node (lf 6912532515) (lf 139652204838996) (lf 6912532515) (lf 6912532515)) (lf 745539) (lf 7315742819) (lf 3227975)))) (node (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 10920940892388331913224) (lf 139654083887216) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 5167947789) (lf 62129722662957)) (node (node (lf 14026940553) (lf 3473789) (lf 14026940553) (lf 14026940553)) (lf 62125695688745) (lf 121510599237781) (lf 132507124990160)) (node (node (lf 10404369013426501156891) (lf 105563585773596) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416524441) (lf 105181121531399715726917660) (lf 16980476124)) (node (node (lf 87046200935750735069642768) (lf 131954281152576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115221553312) (lf 1013431976446263456) (lf 3359011))) (node (node (node (lf 2751537157) (lf 3342687) (lf 2751537157) (lf 2751537157)) (lf 129204361732267) (lf 909391) (lf 139104396091621)) (node (node (lf 1220629) (lf 11543085063) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 9076798002144061571270) (lf 2056403)) (node (node (lf 86322065875085) (lf 11274838056) (lf 86322065875085) (lf 86322065875085)) (lf 68723570860061) (lf 139103053652125) (lf 3187075)) (node (node (lf 8265006124671624773784) (lf 16107044931) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 46734412128261) (lf 15839568068) (lf 3391789))) (node (node (node (lf 112711552966797) (lf 3424615) (lf 112711552966797) (lf 112711552966797)) (lf 90673421238059478307651596) (lf 132505178579089) (lf 62129856929839)) (node (node (lf 14295474325) (lf 15033171975) (lf 14295474325) (lf 14295474325)) (lf 417811) (lf 6376104027) (lf 2056315)) (node (node (lf 4228112411) (lf 11543371820) (lf 4228112411) (lf 4228112411)) (lf 4228341791) (lf 105784551419033653416149022) (lf 3547567)) (node (node (lf 55528357404707) (lf 16107044943) (lf 55528357404707) (lf 55528357404707)) (lf 5436383241) (lf 62129454243941) (lf 3277117))) (node (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 8043744303020015894674) (lf 140203773452463)) (node (node (lf 10330320810210796666888) (lf 105563317338136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 3422871575) (lf 1810525) (lf 17114816699)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019871287591070) (lf 53332689952801) (lf 3277079)) (node (node (lf 127005338427555) (lf 131955757547606) (lf 127005338427555) (lf 127005338427555)) (lf 1695949) (lf 7181459499) (lf 3424585))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 22542605918217) (lf 131956428636256) (lf 22542605918217) (lf 22542605918217)) (lf 1925327) (lf 16040943787)) (node (node (lf 2214731785) (lf 3424627) (lf 2214731785) (lf 2214731785)) (lf 16040468655) (lf 51132995510293) (lf 62129856946257)) (node (node (lf 119307817394325) (lf 116558433779736) (lf 119307817394325) (lf 119307817394325)) (lf 170428463366166) (lf 51133398294557) (lf 68726792364093)) (node (node (lf 53330676293663) (lf 138550948364346) (lf 53330676293663) (lf 53330676293663)) (lf 11806208975238779502624) (lf 12986944728738600452128) (lf 3490073))) (node (node (node (lf 73735) (lf 3490135) (lf 73735) (lf 73735)) (lf 101166882300040) (lf 15906513101) (lf 68726792429613)) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (lf 35737416605713) (lf 972894631594852500) (lf 132506990543024)) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124557991190806554) (lf 121510733455517) (lf 1720444884832075838)) (node (node (lf 123708011454623) (lf 1695939) (lf 123708011454623) (lf 123708011454623)) (lf 811075) (lf 7181492323) (lf 3260711))) (node (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (lf 1053937981860438178) (lf 1712209) (lf 132507057627309)) (node (node (lf 46731190542357) (lf 12886007872) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 9076798001593970114710) (lf 2023655)) (node (node (lf 720662262378037388) (lf 117659019165736) (lf 720662262378037388) (lf 720662262378037388)) (lf 11658900734477227884572) (lf 9298154428528259072156) (lf 3285391)) (node (node (lf 2885984291) (lf 17047249022) (lf 2885984291) (lf 2885984291)) (lf 125358017388738) (lf 1892455) (lf 3359031))) (node (node (node (lf 647185) (lf 3309933) (lf 647185) (lf 647185)) (lf 130304007577741) (lf 5839167571) (lf 61030076833839)) (node (node (lf 5838675991) (lf 15436144742) (lf 5838675991) (lf 5838675991)) (lf 1466515) (lf 104576584825608357357961242) (lf 8523833451)) (node (node (lf 86441664369572614550798358) (lf 125355869110316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8523341855) (lf 140202833862875) (lf 3211535)) (node (node (lf 10773096719422698307588) (lf 17047347326) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1477237857751449608) (lf 7047274537) (lf 3440961)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 131956697071716) (lf 26940786647049) (lf 26940786647049)) (lf 1053962173398220994) (lf 68727060930667)) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (lf 12819226791) (lf 12544200348022960848916) (lf 13577312605488510992464)) (node (node (lf 7969822186296669536392) (lf 126454038577176) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1581241) (lf 53332555767837) (lf 14020088513050138345532)) (node (node (lf 53328528777233) (lf 12885549120) (lf 53328528777233) (lf 53328528777233)) (lf 1441187619047604256) (lf 123709890961617) (lf 3277083))) (node (node (node (lf 1122439) (lf 3277149) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 15906611405) (lf 110016824881924623630434348)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 62125695639569) (lf 52232641372183) (lf 811091)) (node (node (lf 1286173) (lf 126454307012636) (lf 1286173) (lf 1286173)) (lf 1126004372998013082) (lf 123709890928797) (lf 140203773386943)) (node (node (lf 123708011454621) (lf 14362894422) (lf 123708011454621) (lf 123708011454621)) (lf 1613893) (lf 55531981545509) (lf 3424553))) (node (node (node (lf 24740152582149) (lf 3391845) (lf 24740152582149) (lf 24740152582149)) (lf 33538393350181) (lf 53331750395921) (lf 139104127393965)) (node (node (lf 10268876947) (lf 1695751) (lf 10268876947) (lf 10268876947)) (lf 132504104607889) (lf 123709622509721) (lf 16577781975)) (node (node (lf 990879889489035404) (lf 131952670539816) (lf 990879889489035404) (lf 990879889489035404)) (lf 69823350956091) (lf 69825498701915) (lf 3391749)) (node (node (lf 6644129827) (lf 14362992726) (lf 6644129827) (lf 6644129827)) (lf 963883583311200390) (lf 13208364209916567142438) (lf 3506487))) (node (node (node (lf 1187975) (lf 3285391) (lf 1187975) (lf 1187975)) (lf 129753983303820) (lf 5839151123) (lf 110621361574202983892762670)) (node (node (lf 711652314142883974) (lf 16912539772) (lf 711652314142883974) (lf 711652314142883974)) (lf 1507506) (lf 14832853147) (lf 8255135803)) (node (node (lf 14966595743) (lf 139649520484396) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 140202699612375) (lf 3326223)) (node (node (lf 3154452519) (lf 126458065109076) (lf 3154452519) (lf 3154452519)) (lf 745549) (lf 7584161833) (lf 3547567)))) (node (node (node (node (lf 2483101701) (lf 3424597) (lf 2483101701) (lf 2483101701)) (node (lf 89464347790445215167578120) (lf 138553901154406) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 5436448781) (lf 68726792478765)) (node (node (lf 11879456909) (lf 3391869) (lf 11879456909) (lf 11879456909)) (lf 26941189365801) (lf 121510330785941) (lf 13577312605488242360368)) (node (node (lf 32437539397651) (lf 92369446043676) (lf 32437539397651) (lf 32437539397651)) (lf 106115288604825) (lf 68725718556749) (lf 16980590828)) (node (node (lf 53330676293657) (lf 123158187999296) (lf 53330676293657) (lf 53330676293657)) (lf 106115624272032) (lf 8302034753247350751392) (lf 3522847))) (node (node (node (lf 1122313) (lf 3277151) (lf 1122313) (lf 1122313)) (lf 10994736881380318601250) (lf 663631) (lf 139104127639781)) (node (node (lf 12013756563) (lf 10470088732) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 1540282755446259734) (lf 2056439)) (node (node (lf 85837127663781805736280084) (lf 94569274638376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311931) (lf 139103053717709) (lf 1148555359906676926)) (node (node (lf 123708011454609) (lf 15302418532) (lf 123708011454609) (lf 123708011454609)) (lf 5704818693) (lf 13134550210374361710628) (lf 3309867))) (node (node (node (lf 9887797121270329483268) (lf 3539301) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59926403915789) (lf 62128917192721) (lf 1957999)) (node (node (lf 10537345173) (lf 14228185172) (lf 10537345173) (lf 10537345173)) (lf 1466419) (lf 15101272217) (lf 16510550200)) (node (node (lf 4228128799) (lf 105564659515436) (lf 4228128799) (lf 4228128799)) (lf 69823350956079) (lf 69825364451415) (lf 3490053)) (node (node (lf 97867944738979) (lf 15302516836) (lf 97867944738979) (lf 97867944738979)) (lf 4765294601) (lf 135255433986214) (lf 3440955))) (node (node (node (lf 1302663) (lf 3408241) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 14698602707) (lf 132507192058031)) (node (node (lf 13745439023113) (lf 92369177608216) (lf 13745439023113) (lf 13745439023113)) (lf 1507476) (lf 14698569883) (lf 16980598971)) (node (node (lf 12819095703) (lf 12482895930) (lf 12819095703) (lf 12819095703)) (lf 864796144299262110) (lf 9371950412022486253726) (lf 3490067)) (node (node (lf 6912598055) (lf 123159664394326) (lf 6912598055) (lf 6912598055)) (lf 876611) (lf 7315742763) (lf 3342663)))) (node (node (node (node (lf 4630683653) (lf 3359063) (lf 4630683653) (lf 4630683653)) (node (lf 828759099802173576) (lf 139654889193596) (lf 828759099802173576) (lf 828759099802173576)) (lf 7315628109) (lf 68727060930637)) (node (node (lf 11879587985) (lf 3506557) (lf 11879587985) (lf 11879587985)) (lf 62126769446959) (lf 119311307415701) (lf 132507124990128)) (node (node (lf 10404369013426501148690) (lf 10469531676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 123709890978005) (lf 2089087)) (node (node (lf 87046201075363972919820304) (lf 138551351017536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1597507) (lf 1013430876934635680) (lf 3391779))) (node (node (node (lf 22541666230281) (lf 3375457) (lf 22541666230281) (lf 22541666230281)) (lf 102815948431523) (lf 1712335) (lf 132507057823949)) (node (node (lf 15944596496403) (lf 11543830572) (lf 15944596496403) (lf 15944596496403)) (lf 106114751766697) (lf 8191327264458147414166) (lf 2056371)) (node (node (lf 121506572230805) (lf 13087604776) (lf 121506572230805) (lf 121506572230805)) (lf 35738221912093) (lf 9298167940976811344076) (lf 3195139)) (node (node (lf 8265006124671624741008) (lf 16107724912) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 55531042021381) (lf 1933541) (lf 3457325))) (node (node (node (lf 112160656195725) (lf 3457383) (lf 112160656195725) (lf 112160656195725)) (lf 90673421238057828838834188) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 954848893111279762) (lf 15033491552) (lf 954848893111279762) (lf 954848893111279762)) (lf 3959840803) (lf 6241869851) (lf 8523849851)) (node (node (lf 6375596059) (lf 13892943916) (lf 6375596059) (lf 6375596059)) (lf 8523341883) (lf 105785658228184424664121374) (lf 3383707)) (node (node (lf 24741763391493) (lf 16107823216) (lf 24741763391493) (lf 24741763391493)) (lf 1477237857751449668) (lf 7047274597) (lf 3326269))) (node (node (node (lf 1695919) (lf 3506545) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 1261025489527685140) (lf 10201096216) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 4228177943) (lf 53332555817045) (lf 16846250171)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 1144019321196232862) (lf 53332555735073) (lf 3375385)) (node (node (lf 783718705347707014) (lf 138552827412566) (lf 783718705347707014) (lf 783718705347707014)) (lf 1679555) (lf 109412288176133265261609002) (lf 3457353))))) (node (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (node (lf 57727112241189) (lf 138553498501216) (lf 57727112241189) (lf 57727112241189)) (lf 1794243) (lf 1126030764565946538)) (node (node (lf 3288473609) (lf 3506547) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 1531274456545771588) (lf 62129856946225)) (node (node (lf 119309428007061) (lf 117657945423896) (lf 119309428007061) (lf 119309428007061)) (lf 1396149972701069334) (lf 68725718605853) (lf 1711436586065690716)) (node (node (lf 35736342732825) (lf 139650460008506) (lf 35736342732825) (lf 35736342732825)) (lf 1441187619047702576) (lf 1585320401457250336) (lf 3522841))) (node (node (node (lf 188423) (lf 3539287) (lf 188423) (lf 188423)) (lf 1400875) (lf 14832738501) (lf 59930162339885)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 990909030104334484) (lf 1007715)) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (lf 855786745484361882) (lf 139103053766813) (lf 1720444884831944766)) (node (node (lf 123705863938201) (lf 14227767363) (lf 123705863938201) (lf 123705863938201)) (lf 1614019) (lf 6913024035) (lf 3309863))) (node (node (node (lf 83572548509830) (lf 3514795) (lf 83572548509830) (lf 83572548509830)) (lf 1053944579064422562) (lf 6510223437) (lf 139104127590605)) (node (node (lf 46730922074117) (lf 1597447) (lf 46730922074117) (lf 46730922074117)) (lf 132503030833297) (lf 123709622509781) (lf 2023639)) (node (node (lf 990879889489084564) (lf 123156577386536) (lf 990879889489084564) (lf 990879889489084564)) (lf 1564735) (lf 9298167940976408625308) (lf 3293443)) (node (node (lf 6644080675) (lf 14227767375) (lf 6644080675) (lf 6644080675)) (lf 1630279) (lf 13208364209916567371846) (lf 3408183))) (node (node (node (lf 647199) (lf 3342701) (lf 647199) (lf 647199)) (lf 96768634470540) (lf 6107603027) (lf 69826438324271)) (node (node (lf 5838659603) (lf 16107044871) (lf 5838659603) (lf 5838659603)) (lf 12550824099) (lf 14967087323) (lf 8523833435)) (node (node (lf 10805829787) (lf 126455380754476) (lf 10805829787) (lf 10805829787)) (lf 106115691405487) (lf 140202833862871) (lf 3244303)) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 1477237857751433224) (lf 7584161893) (lf 3473729)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (node (lf 57727649128457) (lf 138553766936676) (lf 57727649128457) (lf 57727649128457)) (lf 1679437) (lf 62129722712109)) (node (node (lf 5436219409) (lf 3187075) (lf 5436219409) (lf 5436219409)) (lf 16040452263) (lf 1531274456545656852) (lf 13577312605488510992432)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12416524441) (lf 68725987057741) (lf 1711436585126035516)) (node (node (lf 53330676293661) (lf 13893107776) (lf 53330676293661) (lf 53330676293661)) (lf 1441187618913386528) (lf 123709890961569) (lf 3326235))) (node (node (node (lf 1237127) (lf 3162463) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 14832738445) (lf 132507057873125)) (node (node (lf 10403094675) (lf 10200743943) (lf 10403094675) (lf 10403094675)) (lf 62126769446929) (lf 1540282755446358086) (lf 811059)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (lf 1126002723126591642) (lf 139103322218701) (lf 1148555360443678942)) (node (node (lf 106113677861009) (lf 15033172035) (lf 106113677861009) (lf 106113677861009)) (lf 5704884293) (lf 59930162274341) (lf 3457321))) (node (node (node (lf 24740957921293) (lf 3424613) (lf 24740957921293) (lf 24740957921293)) (lf 59926672416805) (lf 7584096337) (lf 9298240007368016167116)) (node (node (lf 10537312403) (lf 1105999) (lf 10537312403) (lf 10537312403)) (lf 7084346957107568115856) (lf 14564384921) (lf 16577667257)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 4362592303) (lf 69825498701911) (lf 3416479)) (node (node (lf 87650737709102135901454371) (lf 15033172047) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1035941177349128326) (lf 135255904018630) (lf 3522871))) (node (node (node (lf 1302673) (lf 3309935) (lf 1302673) (lf 1302673)) (lf 129754184654988) (lf 14430150867) (lf 132507192090855)) (node (node (lf 963853893275631750) (lf 17046683655) (lf 963853893275631750) (lf 963853893275631750)) (lf 12349489300) (lf 14967070931) (lf 17114833147)) (node (node (lf 10671579287) (lf 105565599039546) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 140202699579551) (lf 3457297)) (node (node (lf 56628003282983) (lf 131955623329876) (lf 56628003282983) (lf 56628003282983)) (lf 745551) (lf 1925227) (lf 3227973)))) (node (node (node (node (lf 4630585349) (lf 3473749) (lf 4630585349) (lf 4630585349)) (node (lf 10920940888539839889416) (lf 139653412798566) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 6241755205) (lf 68727060930661)) (node (node (lf 14026940557) (lf 3416479) (lf 14026940557) (lf 14026940557)) (lf 35737416622125) (lf 117112149942421) (lf 13577312604388730732592)) (node (node (lf 50031738724379) (lf 94568469331996) (lf 50031738724379) (lf 50031738724379)) (lf 12953526441) (lf 51132995575837) (lf 16980590812)) (node (node (lf 53330676293649) (lf 125357211287616) (lf 53330676293649) (lf 53330676293649)) (lf 106115624206496) (lf 1013431976714764448) (lf 3178785))) (node (node (node (lf 22541666164741) (lf 3293535) (lf 22541666164741) (lf 22541666164741)) (lf 96218878664867) (lf 647239) (lf 130307900350637)) (node (node (lf 14161240211) (lf 11274616839) (lf 14161240211) (lf 14161240211)) (lf 132503030849709) (lf 122610110882003) (lf 2023635)) (node (node (lf 85837127663781805736230924) (lf 102265856147496) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 33539064438813) (lf 121510330736797) (lf 1148553160883421374)) (node (node (lf 7084274890716363292816) (lf 15435874371) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 6778560517) (lf 13134568224772871192612) (lf 3326251))) (node (node (node (lf 9887797121271134814221) (lf 3359079) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 90671650296583557193433100) (lf 101553901350691461298487312) (lf 62129856929895)) (node (node (lf 117108525703317) (lf 14362001415) (lf 117108525703317) (lf 117108525703317)) (lf 483379) (lf 1008925627905638552) (lf 16510550200)) (node (node (lf 6375612447) (lf 11543273516) (lf 6375612447) (lf 6375612447)) (lf 69823350956063) (lf 52232909938719) (lf 3514795)) (node (node (lf 24741763391523) (lf 15435874383) (lf 24741763391523) (lf 24741763391523)) (lf 5436399625) (lf 1108016365720617126) (lf 3522875))) (node (node (node (lf 1433735) (lf 3441009) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 14430134419) (lf 140203907735727)) (node (node (lf 18143619768329) (lf 94568200896536) (lf 18143619768329) (lf 18143619768329)) (lf 4228276263) (lf 16846119067) (lf 17114816747)) (node (node (lf 14966579351) (lf 13893058618) (lf 14966579351) (lf 14966579351)) (lf 1144019871287689390) (lf 1843297) (lf 3195157)) (node (node (lf 88859811084653856798556166) (lf 125358687682646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 876635) (lf 7449960547) (lf 3375433)))) (node (node (node (node (lf 4630814725) (lf 3408215) (lf 4630814725) (lf 4630814725)) (lf 101166882300070) (lf 7315496973) (lf 68727060930605)) (node (node (lf 14027071633) (lf 3539325) (lf 14027071633) (lf 14027071633)) (lf 35737416605737) (lf 121510330671253) (lf 1085498367919390896)) (node (node (lf 102815008792731) (lf 13087506460) (lf 102815008792731) (lf 102815008792731)) (lf 94902964506261946789871642) (lf 139103322218715) (lf 69827243663455)) (node (node (lf 106113677910173) (lf 139650862661696) (lf 106113677910173) (lf 106113677910173)) (lf 565315) (lf 6913040483) (lf 3424547))) (node (node (node (lf 1677860873) (lf 3408225) (lf 1677860873) (lf 1677860873)) (lf 129204227498147) (lf 1695943) (lf 132507057823917)) (node (node (lf 46730922074131) (lf 12482723847) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 9076798002144061571222) (lf 1728691)) (node (node (lf 88521223348365) (lf 11274936360) (lf 88521223348365) (lf 88521223348365)) (lf 68723839311917) (lf 8265136760400524181660) (lf 3227907)) (node (node (lf 8265006124671490523280) (lf 16912449603) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 97926681115943859833552900) (lf 15839568068) (lf 3522861))) (node (node (node (lf 112161729937549) (lf 3506535) (lf 112161729937549) (lf 112161729937549)) (lf 90673421238059478307602444) (lf 1008921229322190992) (lf 62129856897071)) (node (node (lf 1237015) (lf 15301640199) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 6376087579) (lf 8389615723)) (node (node (lf 4228112407) (lf 116559775957036) (lf 4228112407) (lf 4228112407)) (lf 69823216705583) (lf 105785658228184424395685918) (lf 3178765)) (node (node (lf 55528357437477) (lf 16912449615) (lf 55528357437477) (lf 55528357437477)) (lf 1477224662940811272) (lf 57731273498665) (lf 3350935))) (node (node (node (lf 927837191354318982) (lf 3539313) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 51132995625029) (lf 9372026984762365821102)) (node (node (lf 1261021641035644936) (lf 13087473688) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 170428463464486) (lf 68725987057755) (lf 16846119099)) (node (node (lf 35736342749213) (lf 125356808634426) (lf 35736342749213) (lf 35736342749213)) (lf 1581121) (lf 1585320401457348688) (lf 3408153)) (node (node (lf 1035923583082487942) (lf 139652339056726) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1794253) (lf 16040960235) (lf 3490121))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc0250fc6b905d9 0xd44510c4b10d62 0x1032511c0e90aa2 0xbfa512c5270a76) (w 0x7c42e48a278d5e 0x25e41d984869453 0x68403f4a2b92fe 0x1be42064a2d8356)) (q (w 0x223c3e04a2f8dee 0x1f0603582b10ec6 0x1d22518c7c50601 0x1c223a4c0050e96) (w 0x18242de4a338dc6 0x15162058544946b 0xfe439f888b100d 0x147c38b4a37800a))) (q (q (w 0x28ee05d82f29473 0x28f6037807106e9 0x103251fc63b0b79 0x204a520c51f0a5e) (w 0x14d42064a43912e 0x1d6c3f54a458a46 0x291e43d88508fd7 0x1439fc7410e7d)) (q (w 0x1cf444887648e83 0x44c524c00500d6 0x4dc09a8051022a 0x293644687e49497) (w 0x1f84527c8a30f89 0x7c41c282ff14a3 0x228c42b4a53853e 0x1b4a52ac84b10af)))) (q (q (q (w 0xc241c94a578622 0x296e06c82f094b3 0xbc252ec45d0b31 0x134c36a4a5f81aa) (w 0x298e44b889494c3 0xe243858a658fc6 0x29a644b87e294cf 0x299a535ca650711)) (q (w 0x1d5c40c4a67832a 0x29b60ca83888eaf 0x1b4a537c0bb05dd 0x18fc2de4a718d86) (w 0x29d618686d294e7 0x1db253bc5130b05 0x1fd43b6c06b0e96 0x29ee18782f494f3))) (q (q (w 0x1641374a7d81b2 0x2a0616b830294ff 0x2a0e2e486af0605 0x1222542c0db05e5) (w 0x1aca543c4650a32 0xc4c3694a899102 0x2a3628c870a9517 0x1c2c44088a31125)) (q (w 0x1b0c52b4a8f8d66 0x2a4e44b877e9523 0x1a9254ac46f0975 0x18fc163826f012e) (w 0x2a5e45187e0812f 0x16ea54cc4710d81 0x22344104a9b8782 0x1f2254fc8a7153b))))) (q (q (q (q (w 0x2a8645387c9911a 0x160a551c187071d 0x2c40764aa58a9e 0x36417940b182de) (w 0x2a9e37a86c082df 0x2aa642d888d114d 0xbb2555c8a31141 0x63c2c14aad8d7e)) (q (w 0x1d6c3e74aaf8a1a 0x2ac636386d68f9f 0x223442d4ab3899e 0x228654b88a090b7) (w 0x34c1774a978e4a 0x2aac4394ab585ca 0x2ae65318874956f 0x130255dc5ff0b9d))) (q (q (w 0x225c41f4abd88de 0x160c560c895157f 0x2b161898a609587 0x1fa4422c8471089) (w 0xe3a564c583158f 0x1b143694acb94ca 0x2b3e3778714959b 0x128a568c5390e2d)) (q (w 0x1f841c44ad38a5a 0x2b5e24885c095ab 0x1b4256cc3ad0949 0x1b0c3684adb8d8a) (w 0x2b7e448880495bb 0x2b8603583f90eca 0x1f163e288a30ef9 0xbb2571c35d0e4d)))) (q (q (q (w 0x132436a4ae585c6 0x5cc0944ae78d8e 0x2bae37886c095d3 0xbca576ca4f0f51) (w 0x2aac41e4aef85c6 0x2bce1a48a5295e3 0xe1a57ac3110db1 0x21b43d24a97952e)) (q (w 0x2bde06c810c8f4b 0x4257cc6bd05d9 0x213a57dc9731182 0x272403f484f911a) (w 0x11943594afd91aa 0x26a64d4801095ff 0x1c52580c2e105d9 0xb2c4b44b038c92))) (q (q (w 0xb044cd4b0592aa 0x2132582cb05057a 0xc2410e4a6994d2 0x2afc409421d857a) (w 0xbba583c589157f 0x2c2e1728b09819a 0x1e223ddc8970f75 0x1b2c25f47899122)) (q (w 0x2c3e232848a961b 0x1c5438d86f11489 0x1d463a888409623 0xcaa589c6430e29) (w 0x225c4264b1586d6 0x16e458cc875162f 0xae403f4b1b8d2e 0x1ef643d87bc963b)))))) (q (q (q (q (q (w 0x1a5c409889710e9 0x1e4e3ad8792963f 0x2c86141816b00fd 0x1a5a591c8471139) (w 0x21ec40b4b2590ea 0xda403f4b2790a2 0x2ca641f858886d3 0xcaa595c87b1135)) (q (w 0x1b1c1e84b2d8d6a 0x1aa438543d18d8a 0x2cc652a85ca965f 0x2cce36e86250e11) (w 0x1c4a59ac30f14b5 0x135436c4b378dde 0x10a421387129673 0x2cf616082249677))) (q (q (w 0x2cfe30484fb0e25 0x16f23c8c8970f21 0xa2403f4b418c92 0x2d1611e82689687) (w 0x1fa5a3c50b0b11 0x10321b7c36d06de 0x2d2e3788b498de6 0xbc2594c74f1651)) (q (w 0xc441764b4d81b6 0x35e06b810a969f 0x2d0a085c2b300fd 0xace195832f02d6) (w 0x153c3934b4382ce 0xda61b3836896a3 0x28723a5c74b1019 0x128a5a9c6f50df6)))) (q (q (q (w 0xcaa5aac53908de 0x2d5e1a3835316a6 0x267a5acc23d065d 0x1b2c3994b5b86ba) (w 0x79c0ea4b5d8ace 0xdc41b9807e96bf 0x281c19f896296c3 0x2d96198898496c7)) (q (w 0x16da5b3c80507f1 0x19743464b698bea 0x2db6355870a96d7 0x20525b7c35d0601) (w 0x2dc644c8815911a 0x2dce14782850445 0xc825bac6ab0e4d 0x2241ee4b778dd2))) (q (q (w 0x2141c64b7987c6 0x1bc0df4b7b810e 0x178c51441bb8376 0x2d220dfc3530cba) (w 0x1c6c38b86310c82 0xa4414583289693 0x1c225bec5ff0cfe 0x115434b4b7f8dba)) (q (w 0x153c3944b81855e 0x200c1fc4b838cba 0xaec03f473b8e76 0x18bc2dd4803859a) (w 0x2e1e5278892970b 0xe1a5c4c4710941 0x11d425d4b8b86a6 0x19bc34d4b8d8ac6))))) (q (q (q (q (w 0x2e4623884a6971f 0x2bc5c9c4ed0251 0x2076451881c972b 0x2e5e29584d10951) (w 0x1c225c8c5231721 0x85a5ccc1951596 0x2a5a5cdc1f10bca 0x7c41094a978d56)) (q (w 0x1a9c3844b9d8bbe 0xc0a5d0c5b3173f 0xe1a5d1c0270052 0x1b8c1a4870914ca) (w 0xb0c1be8398974b 0x7c417f4ba780e2 0x1c543788a409753 0x113c1f24a418e36))) (q (q (w 0x29343c04bab8bda 0x2ebe4238784975b 0x91e14381d1048d 0x20225d8c05b04dd) (w 0xe1a3a2c3f90e8a 0x77410d48098662 0x2ed632385bc9767 0x40a5dbc4d50da9)) (q (w 0xeb42474bb98086 0x2ef60c48bb89777 0x123a512ca250e35 0xecc5874bbf8766) (w 0x2f0e26589ff1783 0x2f162da86ad0915 0x3f25e3c50d177d 0x179c2dc4bc9832a)))) (q (q (q (w 0x228c4404bcb8766 0x11942458aff1022 0x10bc13748818b3e 0x2d3c021895095ff) (w 0x113c26783e71226 0x2f0c2328a0913fe 0x1d4c3fc88170916 0x286c42688510e9e)) (q (w 0xecc30486410b72 0x21362cf85b08e9f 0x16e45e1cb170f55 0x204e5498812979b) (w 0x13ec0ca8bbf0206 0x2714520871b1412 0x1e0a520c04313ca 0x40c549c7af10f6))) (q (q (w 0x2f3e15580430436 0x61c1c44bd1832a 0x201e40383f897a7 0x28ea5e9c33317a5) (w 0x113c2c44bd58d7a 0x2f6635e8b4e97af 0x29064898a41133d 0x1b44189830d0e9e)) (q (w 0x1ad45ec89510da6 0x27144f28b4b0d7a 0x29343fd474f8dde 0x6541f3838d17b7) (w 0xc345204bdd889e 0x25b432682ed0626 0x27945a586bd03be 0x1d3e3a786ef138a))))))) (q (q (q (q (q (q (w 0x1af43a78b4f12a1 0x1af4177474f8dde 0x293652687ac9483 0x2f8610d8bdf871a) (w 0x25423a7cbd50e9d 0x1d3c2f58bd594ae 0x8623a7c6ef0d6a 0xd240f88ba915da)) (q (w 0x2b1c2c44be385ae 0x27945da8b4a97cb 0x1bbc3a78a11138a 0x2f9e0628bbc8e9f) (w 0xbb25f4c42b0b85 0x22343d64beb8612 0x2fb6526821a8f5b 0x108e21284230e35))) (q (q (w 0x9b23a9c7530f5d 0x1f245d447af80b6 0x3945184bef8fca 0x5cc095475d8eba) (w 0x5e4168839697e3 0x16642ba806f00f2 0x6244cf8a09098e 0xe5e0be89e5030e)) (q (w 0x129c1cb80db1265 0x2d2432684290942 0x1bcc35d8b110846 0x1d3c4f98a451696) (w 0x1bbc4f286f1138a 0x167421084a0872f 0x128408384a69693 0x10a45884bf38d76)))) (q (q (q (w 0xe5c4898bf317eb 0x1d3c4f98a451696 0x1bbc4f286f1138a 0x1aec5a443978402) (w 0x2fde5fa84a69693 0xc244998187133d 0x129c5f9891301b6 0x1d3c4f98a450d76)) (q (w 0x25444f286f1138a 0x2d2c5fa86ef072e 0x1d3c4f989c513ca 0x2bc09543978dde) (w 0x10c40a48171029a 0x24cc4cf8a25072a 0x27944e28189032a 0x5e42ba4a2582fa))) (q (q (w 0x1bcc21283950b32 0x5f45a484c7072e 0x1d3c4f986f1148a 0x1bbc4e289e51696) (w 0xe5c5128a091622 0x2d2c3a789f3148a 0x1bcc37a89c513ca 0x24ca512c6ef0de2)) (q (w 0x28944cf8187169a 0x1bbc3a789f30d7a 0x296c4894a25872e 0x27cc35e8397144a) (w 0x2fda1cbc6ef0e9e 0x29145a586bb01b2 0x1bc44e2874f13e6 0x2982512c6ef13ca))))) (q (q (q (q (w 0xc645304a5b8636 0xf242cf85c69693 0x28443238a9a969b 0x2d2c5ec89510bd6) (w 0x1d3c4f989c513ca 0x27945884a9b8dde 0x1bbc3a789f3138a 0x2fce18682ec9623)) (q (w 0x2f3c4cf8bf58d7a 0x25b425381df0176 0x19342148a1b1422 0x1aec58886410c8e) (w 0x1d3c4f98a451696 0xe5c4f286f1138a 0x2a6c3778a251226 0x1d963b2806a872f))) (q (q (w 0x1bbc1cb8bd912a1 0x1d6e3ad8786872f 0x1c223c0c88d0f01 0x2c8c3c247878c2e) (w 0x214659588508f0b 0x12742e04a258e0e 0x2a6e0c48588948b 0x1fa588c8510b61)) (q (w 0x172a595c2c3056a 0x3941804b4b8792 0x2f6655c8696979f 0x132c36a4bf78e12) (w 0x2fee5b8848897f3 0x170a5fec6b10911 0xecc4264bff8c12 0x2e9619a8ba4909b)))) (q (q (q (w 0x300607180e11491 0x2f3a601c6a90911 0xb5c1c28c0594a2 0x142c2444c078692) (w 0x16942d38a369813 0x122c59385b09817 0x303e2328c0d8766 0x1292608c8410b11)) (q (w 0xbca609c2f10d7e 0x11441f24c158d7e 0x306618686d8982f 0x177c5ce8bc30b65) (w 0x2eb41c74c1b8b3e 0xb841794c1d8202 0x2f3c5288388983f 0x203640683f89843))) (q (q (w 0x1c2a611c30905e9 0x309e3718c258a26 0x1b5a614c7eb0711 0x215c3d44c2b8d8a) (w 0x30be26584be985b 0xe4a618c7c50201 0x2ca444a4c33857a 0xc4417a4895889e)) (q (w 0x1d463a888209653 0x20743fb48218b06 0x1b0261ac3dd095e 0x19cc2e74c378d92) (w 0x222c3f74c398d92 0x30ee36e87268fdf 0x12ba61ec8990e0d 0x75261fc46b0a96)))))) (q (q (q (q (q (w 0x8f41334c41847a 0x181630282449887 0x311606f8549097d 0x25ce37d8973145d) (w 0x1cba517c8c100fd 0x37c25f4c478ce6 0x151c1ff85409893 0x151e33985d08a83)) (q (w 0x113c34b4c4b8d92 0x189430f8a0c989b 0x314623284b2989f 0x1c2c629c6a9090d) (w 0x2064591870e98ab 0x151620085449033 0x1cd639b86b50e69 0x1cba39bc2c91639))) (q (q (w 0x11942444b1d8d76 0x1ab424185b49647 0x315e1d685be8907 0x316633886330d41) (w 0x51262dc6450d41 0x153c4bd414580b2 0xcaa62ec97d130e 0x175a62fc4eb09da)) (q (w 0x182438345d78caa 0xcb435e832698c3 0xcb64368768864f 0x130a3b4c6dd0e15) (w 0x166a25ec4bd0d6e 0x1a52261c441087a 0x228c518459b8caa 0x318e33c87309463)))) (q (q (q (w 0xdf6038806f06f9 0x16fa632c6550d39 0x223c3cb4c678c7e 0x1ac0cc8c698ec6) (w 0x15fc1e984ae8333 0x31a6634806a98d7 0x121a636c1e70445 0x15545704c6f8906)) (q (w 0xdac39a4c718ab2 0x28be4bb8a2e98e7 0x1cca63acbfb0e15 0x1eda63bc4eb09ce) (w 0x1d2e11883f90e96 0x19ac402889110d1 0x1e41bb47b787f2 0x1cfc3c5437786f2))) (q (q (w 0x7521bcc119000a 0x1bf4194473f847e 0x201611e83288f17 0xade16382b700fd) (w 0x2c82544c8a31511 0x228c3e84b21813a 0x1f5e3f687d68fa3 0x9a263cc5490e71)) (q (w 0x7c410b4c7b847e 0x31fe1d983e298fb 0x20c239ec73d0009 0x2b7e2ad83f915be) (w 0x12c2196c32d00d5 0x165a640c46501ca 0x300c3854c838ace 0x321e26289cc990b))))) (q (q (q (q (w 0x1974644c59f0b91 0x2c601780b09917 0x18125cac13d1729 0xbc077428b8516) (w 0xf3e1d483ce81df 0xf32302c4430d01 0x11042b843cd8752 0x15d622085748ae3)) (q (w 0xf1233fc4430cfd 0xeac23d43c5874e 0x15ce220857288f7 0x19f20fec03103f9) (w 0xc40ff467d8886 0x3b601780ec83ff 0x118222fc43d08bd 0xb40234461887a))) (q (q (w 0x1260168048808f 0xf421e1c3a70785 0x9c07543d18752 0x157e21c855e81d7) (w 0xf2a22bc43508ad 0xe7c1df43cb8056 0x157621c855c877f 0x15822adc4390ab5)) (q (w 0x10ec33645618872 0x19ae21d866a8cdb 0x2dba0fbc02903ed 0x1b1c617468185ae) (w 0x2bce1988af296df 0x2df25a1c07b1685 0xe946054b7d8886 0x1ede21d87b69817)))) (q (q (q (w 0x30025d3c06f174d 0x17b45e84c01804e 0x292e19b8a4a97a3 0x123a1c7430009) (w 0x1d3401040058e8e 0x1d363aa80208e8f 0x1aa010c7590041 0x1d8c03547558ece)) (q (w 0x1ae3b5806a8eb3 0x2423b1c7710121 0x1dd405540918ede 0x2ae3b980aa8ecf) (w 0x73a0b2c79502c9 0x1e7c0e7476b8f3a 0x73e3cd81ce8edf 0x13921fcc80b07f1))) (q (q (w 0x20a427247719056 0x17f643185fc89cb 0x1aca3b9c8830d65 0x22243594775910a) (w 0x1ace44386b28f2b 0x73a055c8a30155 0x228c27241cf9146 0x1e6e43d87fc89cb)) (q (w 0x21e23cec87b10b9 0x21ec048479f90f6 0x1ff642387fe8123 0x1d323ffc8471049) (w 0x211c3b1474d908e 0x1d9e42387668ec7 0x1f4a3b8c8470ee1 0x225c3a347d3912e)))))))) (q (q (q (q (q (q (q (w 0x1dae44b876a8e8f 0x1dca2fec8970bf9 0x22343fd4773912e 0x1dbe446876e8ff7) (w 0x1efa3bac88d0ee9 0x1fb43d947bf8fda 0x863f680208f67 0x20ba0b2c7ed02c9)) (q (w 0x223c3ac47ed911e 0x1d8644887608eb3 0x1f623bbc8910eed 0x224439e47d99122) (w 0x202e4488b668e7b 0x1e8a3f9c88b0fe5 0x21b443547a39116 0x1d0e4368742904b))) (q (q (w 0x12414c839106d 0x20e403540059072 0xfe641c83f880d7 0x1f723c7c7df0f1d) (w 0xe9c00847dd8fbe 0xff61fe8010874f 0x421d5c3ab0021 0xe7400844098812)) (q (w 0xea61d48010873b 0x42203c4070021 0x268c00847df918e 0x20be4d280109057) (w 0x4241bc9590021 0x27140084839927a 0x21764da8010908f 0x42431c91f0021)))) (q (q (q (w 0x26b4008486b9372 0x21e64c5801090db 0x4243dc8ff0021 0x26c400848839382) (w 0x464de8010910b 0x1032006c00d0819 0x232c206400f801e 0x10dc1d083ca881b)) (q (w 0x20be468882e8797 0xf321e7c43f079d 0x10fc1e843cd887e 0xe76464839c87a3) (w 0x1f7a1d4c0330751 0x233c41547df8046 0x1036468840c9057 0x20e241bc8bd106d))) (q (q (w 0x23c442348399172 0x2176470885c908f 0x21aa431c8b510c5 0x2364436486b91ca) (w 0x221e46a89a890db 0x21ea43cc8c510f1 0x23b4441487b9162 0x221646e88849107)) (q (w 0x2bca008c8e90021 0x1d45a1488985ae 0x223600688789117 0x18fc319800f10b9) (w 0x22461d384a6911f 0x221a44bc54f1875 0x49c20348a3801a 0x49c174832e824f))))) (q (q (q (q (w 0xcba093c6ff080e 0x1bfc09388c785ce 0x47c193412789da 0x2532276c36900fe) (w 0x2cb2465c9490c2e 0xb0c27648d18d72 0x1bec58a44ed856a 0xba4173840691ab)) (q (w 0x12fc36683ce91ff 0x1e2c007491f897a 0x1834570493d847a 0x236c5244959853a) (w 0x29224c5c9af139e 0x173a4d1c93f1276 0xbba4d2c6c90cf2 0x16744f449a9861a))) (q (q (w 0x13c3b1844508a2 0x26c60f682fe935b 0x30c60049b585ae 0x10c0818101135a) (w 0x8424d6c9c7134e 0x26b44dcc1e903ae 0x1e043d689b50086 0x1f843f287e9149e)) (q (w 0xd245e98187053e 0x26b460c8990935b 0x257c4928943120a 0x26f60ef821a935b) (w 0xc3438b86b50da9 0x13c22887629383 0x27144dc8c00938b 0x10c5de81010186)))) (q (q (q (w 0x279c4da84cb13d2 0x301c52787810f5a 0xa7c3f087e50fd2 0x269c1a48bd3030e) (w 0xb42579c337138e 0x2be438b42d180de 0x2644596c30d162b 0x24944af89ad15e6)) (q (w 0x25e4482894313e2 0x2ea456d890c935b 0xd241c387e1149e 0x23dc47c829f05ae) (w 0x1f943c08bb895e7 0x40a5b3c3891687 0xa7c021838f175a 0x2d9e5b3834912a6))) (q (q (w 0x2bcc617c0c5030e 0x122428b880c95e7 0xc8427186a90dd6 0x1d246008229063e) (w 0xc7e07080c505ae 0xb9423b874f0d81 0x704115883916ee 0xe401f86c7063e)) (q (w 0x2f3c07e8103128a 0x293c3e88a430f02 0x61c3f087e30fca 0xb5c1a48bd3018a) (w 0x22dc49d88f5129e 0x2bcc49a8937127e 0xccc19e8952863f 0xf0a18fc31f09c7)))))) (q (q (q (q (q (w 0x17042de8af38852 0x2ea456d892c991b 0xd241c387e1149e 0x245414f82d70662) (w 0xc7e18f89171232 0x323e36286c713f1 0x138c48b83311231 0x3246153869689c7)) (q (w 0xf2a18fc31f1359 0x1c5a53cc43714f2 0xc344ca4c938d6a 0x7a40eb8216992b) (w 0x3266186899a992f 0x326e34b87ad10ed 0x1b4264ec2a30d2d 0x1e046084c9f9926))) (q (q (w 0x12ca650c44f1823 0x119407287cd0ffe 0x27f41ae8ba90792 0x1b143638a1d142a) (w 0x1b54651c2d70d86 0x329664f899d061a 0x32944b789c11309 0x3fc3e28680994b)) (q (w 0x32a60f48c00994f 0x23ea655c2291491 0x253a656c9111382 0x32b465289391382) (w 0xde218fc9ad063e 0x1c9c115837989be 0xb5c3748b770646 0x161c27e85609383)))) (q (q (q (w 0x1d0422888330b12 0x26e4419c0e31802 0x31c07189c11373 0x6545b38101017e) (w 0x26d449384cb1252 0x1e043d68845179e 0x1fa452787d11556 0x10c1c387e10fca)) (q (w 0x248448e82d70692 0x138c61789191166 0x29d44c94b67853e 0x32543694ca59926) (w 0xd661ac89b4992b 0x13c1ec8c971496 0x210409b848f0b12 0x293c3c88a430ea6))) (q (q (w 0x1df43bf87830f02 0x26244c68043177a 0x62428680c51186 0x32942658c9514ea) (w 0x1d3c38b4ca59926 0x10c0728ca7195b 0x32c60218ca6995f 0x32960628caf1949)) (q (w 0x32944ce8ca314e9 0x25bc59689849947 0x32be596891a994b 0x24c2659cca51946) (w 0x328e6598ca51946 0x328c19b8caf1261 0x7b46544ca3994a 0x26b45b38ca29953))))) (q (q (q (q (w 0x153411687b696cf 0xb5c3748b770e4a 0x244c3a78c46995f 0x113c2a4890f195e) (w 0x63c2c48583088e 0xd2419b88fd0a1a 0x175c3924c47921a 0x242a2ebcaab0dd2)) (q (w 0x114c0ef890f0c76 0x104027876304be 0x7743a34caf8c12 0x32402883b50076) (w 0x1d540c58cae8e8f 0x1d3c38987470e82 0x39c0f381e90bae 0xf3418082ff01d2))) (q (q (w 0x311c48484cb120e 0x2aac48088af11fa 0x1fa442287e30f76 0x243436287d1136a) (w 0xe1c3f08a4f1752 0xd2416b8337053e 0x1d1e59688fa8baf 0x244447c88f30bae)) (q (w 0x175e18f89ad16ce 0x2d9e48b84e3185d 0x23dc5b38b2d12a9 0x175e4d685d712d6) (w 0x16245b3c3db091d 0x251426589470a1a 0x1e044228bcf0206 0x1f943f48a4f1486)))) (q (q (q (w 0x61c5e987e10fc6 0x23d406282d70692 0x32be5968938988f 0x24dc48a894f188e) (w 0xc7e4d6831f0bae 0x19342ebc00f1145 0x1c5c38d86f10de6 0x32ce0218baa9147)) (q (w 0xbfa65acc8f0da1 0x2ea465a4cb79952 0x1f845278cb5979e 0x3c00688629973) (w 0x3c0068afa9977 0x1bc4379864d197b 0x21ea65fc7170e36 0x1934660c00f001a))) (q (q (w 0x1c5c38d86f10de6 0x331617282ec9987 0x1a02663cae515f6 0x32de1ae82d7196e) (w 0x6242868ca117cd 0x22d461788b09943 0xc7e4d6831f09c6 0x1b42404c29f1011)) (q (w 0x1f4c3f148b58d6a 0xa7c19883870646 0x332617186c0935b 0x5243dd804b04bd) (w 0x26b41c381110fc6 0xe32665c29f0662 0x258c4b481950556 0x182434b4ccd9012))))))) (q (q (q (q (q (q (w 0x11542ad4ccf8bda 0x19ac01e81910122 0x1e24412832d1062 0x52408c804b0f1a) (w 0x2ddc08884df045a 0x4b414f8331135a 0x1622412c43b0dd2 0x113c5dc83e7090a)) (q (w 0x1c9a242c0430bda 0x1f445558725104a 0x209640487e10fce 0x1c94668c6550ba1) (w 0x33563f08aab19a7 0x1754006800f0751 0x33546664cd78c82 0x25844b384cb19ae))) (q (q (w 0x38c0f381ed104a 0x1a045d182ff01c2 0xd2416b8bcf1752 0x340078836904b) (w 0x10942cc8ccc9747 0x1c9c2a48ba30c82 0x1f243f088a71012 0x1bcc1cb8825149e)) (q (w 0x1c6c35a86db0de2 0x1212412c3490e2e 0x209464f4ccd832a 0x5640ee89c0904b) (w 0x26b43408ccb014e 0x1c6c36d83970c12 0xcc416b812d0e2e 0x1f8455587d1149e)))) (q (q (q (w 0x23f445783491012 0x25f2412c82511ee 0x4ac0b9859917a2 0x5240ef80bb019e) (w 0x10c44c1897f029a 0x32f43208647084a 0x1c5c38d86f10de6 0x2096412895311f2)) (q (w 0x5340a480cf0255 0x1cc03d840300be 0xc7e18f882507f6 0x1fec412c8450909) (w 0x143da8230935b 0x15242cc888497a3 0xe343938445032a 0x1e7c3f088a70d2e))) (q (q (w 0x327e3e58a4f0f92 0x17642b980790cfd 0x21ac0f384cb098a 0x2ea417f80df10da) (w 0xea416b8681179e 0x217415585e9193e 0xd24006800f0022 0x2f3c06f8c86993f)) (q (w 0xe343f08a4f0d02 0x166415589d1032a 0x110421e843f13ba 0x1b42643c34905ae) (w 0x190c3248c87193e 0x1bcc1cb86090c9a 0x1ad436d86ef0de2 0x321e38b871b0d76))))) (q (q (q (q (w 0x2b8263fc5eb18fd 0x1e6c1f14c9f8896 0x332e08183b50f06 0x1f943f487811359) (w 0x33560ca82ab071a 0x38407e4cd99436 0x12fa052c119014a 0x33c23b81470162)) (q (w 0xb9406782ee99b7 0x4266fc88519bb 0x330a670cae519ba 0x32fa643cc871206) (w 0xc7c6438cbf92ee 0x70466d8882863f 0x29419285f90462 0x1ac19687b50f1a))) (q (q (w 0x27f415482990d8e 0x153c2a9854d071a 0x24444ef88eb032a 0x1f1c3e9812d05ae) (w 0x293c3f087cd175e 0x1ba439385490e4a 0x321e3e488a70692 0x332a661c79b0f05)) (q (w 0x82c65b8a79018e 0x38c5d48bcf0552 0xd2417f81ed0d02 0x2862665c04305ae) (w 0xb8c4414cdb99aa 0x2d60a382ef016a 0x33c671cae51105 0x3145a18bd299cb)))) (q (q (q (w 0x33a64988ce7830e 0x1c9c50385490b2d 0x229c1a486e9190e 0x2b7450e4c878f92) (w 0xb5c4888cb5190e 0x2e6a643c2490692 0x17e4600866b038a 0x2ee41928101018e)) (q (w 0x21bc3c680a50086 0x154c2a6806b065a 0x23ac37487270e4a 0x1f4c16b89df137e) (w 0x2ebc3e587530f8e 0x2963e488a70f9a 0x220c62c81230019 0x16402d81c108be))) (q (q (w 0x31c0a3814d1066 0x2ee408080bb017e 0x277c4df88eb0086 0x15dc4228baf13c2) (w 0x12ac26b4833943a 0xaac50c80a51066 0xe3414982a90532 0x24444f88577032a)) (q (w 0x1f843e6812d0692 0x21bc33540a5949e 0xc9413c85f900d6 0x2872419c6e90e4a) (w 0x118434188331872 0x534088805900b6 0x6040c88a15028e 0x4041e480bb0b32)))))) (q (q (q (q (q (w 0x10c25980ff0a92 0xf3423280e51902 0x29450384cb13fa 0x1f4c5d787ff114e) (w 0x27c43e387cd0f92 0x23b448889df11d6 0x242052c34905ae 0x534600804b08a2)) (q (w 0x1e0408180bb018e 0x7b40f487e50fce 0x1a0466582ff071a 0x654021834905ae) (w 0xecc2e08a0e8097 0x17b45ee486f875a 0x1a6a5eec0430556 0x16c22f86a304ca))) (q (q (w 0x17ac1f14c5980b2 0x29cc61c8a0f078e 0x2ec5dc87830f36 0x28643398c59029a) (w 0x12c50e886f17ba 0x132c5038043032a 0x2f3c5d489fd142a 0x26fc4758c87014a)) (q (w 0xd2416b891113be 0x24444f88ce913e2 0x18c65b404b8692 0x186c5e540a59382) (w 0xb5c65c880890df 0x26e24e0c9110692 0x40c07080c7014a 0x281c02181950202)))) (q (q (q (w 0x27c409689c10996 0xa7c4ef89bf11d6 0x1f943d687811556 0xcc44da87e9108a) (w 0x293c5e789fd0fa2 0xd2416b88090fc2 0x30bc49840a59222 0x12c4b58331014a)) (q (w 0xc7c4f88911130a 0x2962658ada8097 0x1c9218fc0bb05e9 0x7b433082ff1542) (w 0x40c6618baa936b 0x38c65b8a79018e 0x22324dcc0430d02 0x27064c7888d801e))) (q (q (w 0x1c6c617c64d0c72 0x2fcc643c7170de6 0x1a5a65ac7170d7a 0x196440686210bda) (w 0x1c9c392854d0af6 0x1f2c3e4879f114e 0x1886151898d1312 0x2eac10d87b31001)) (q (w 0x29e407b81dd0bda 0x2f3c5d48681196e 0x60c0c9876d0c42 0xa8c4c689891186) (w 0x188616b86e9136a 0x1f343cd8baf1049 0x196451b48258f96 0x1c9427e8509018e))))) (q (q (q (q (w 0x1e0c45485891772 0x1a5a65cc44f1086 0x1e7c048821b04aa 0x113c4dc8cb90ea6) (w 0x3840f480430bda 0x2f3c5d4868105fe 0x19044464091904a 0x1bcc1cb86211336)) (q (w 0x263c38d87170de2 0xa8c4da809084ab 0x26344c488c305ae 0x1af417940918dd2) (w 0x2ec412c7170c43 0x22363e68baf1772 0x1c5c31886f319ad 0x324c4cc81e70e36))) (q (q (w 0x266c4468ba905fe 0x9544c782d70122 0x264465689551322 0x1114667871a8123) (w 0x229c39385490b32 0xa8c3e587c90f3e 0x2944cc425592aa 0x2965e78ba91326)) (q (w 0x17ac2dc425584aa 0x18ec4cb81df0766 0x1f1c58b871b0c12 0x9544cd80a512aa) (w 0x26544c882d70dd2 0x32d44c88cad0122 0xe5c38b4091965a 0x1222048c09106ba)))) (q (q (q (w 0x3442e40a588d2 0x25a43208ba284ab 0x2724451488d92ba 0xa84027825e9147) (w 0x11a407080aa809f 0x12c04887468157 0x3f401e8c008123 0x11d436047478206)) (q (w 0x10c2f6821a9373 0xf40c981029927 0x15342a98ae0996b 0x330e08c83249973) (w 0xcb43da878d0462 0x190c38d423180d6 0x333e37987169997 0x24602580911949))) (q (q (w 0x2f3c5d48c8f0da5 0x27f40728cb0994b 0x2a7c6404cb18996 0x1b1c2a489fd0e4e) (w 0x1ba465886d50b2e 0x1b1c3694cb186ba 0x1c9c2a789fd19af 0x281c65287c9114e)) (q (w 0x267418682d71962 0x32964c2835d0dd2 0x2ec06280b51261 0x328c672814c816b) (w 0xdbc161809512d6 0x23b44f0839b072a 0x329450e86c30daa 0x2564ce830d016a))))))))) (q (q (q (q (q (q (q (q (w 0x2d62f583b31789 0x172a651c2751801 0x32c60f88ca58b3e 0x1e5a672c7fb10ed) (w 0x55c0ce855d0fda 0x3f464084db007a 0x2ebc3ff848901fe 0x11943e387cd1486)) (q (w 0x254488479781ca 0x12e025809113e2 0x32e2048c65d0e49 0x24204ac451088e) (w 0x1ba41a683871142 0x182432a868e8fdb 0x13f4284880c99d3 0x33b61d985b499d7))) (q (q (w 0xa8c30d844f1635 0x1c8c54f84ae9637 0x1754147867e99df 0x1e046664cf18b9e) (w 0x1fa442287e50ff6 0x33ce3748090999b 0x122267ac6e916a1 0x21f267bc0c50a1a)) (q (w 0x2c643474cf9908a 0x21f43ad89ac99f7 0x113c34a887f10ee 0x33f658b85b2935b) (w 0x1df267fca43091d 0x2f242588d01903a 0x21142c14d0388ca 0x6540c389289a0b)))) (q (q (q (w 0x34261d983e69a0f 0x2d42685c1df0b65 0x2efa686c6e9069a 0x16d2687c77f1486) (w 0x2c5c3fc4d1190aa 0x14346878be69a27 0xd5c3aa4d15818a 0x19542e74d1786aa)) (q (w 0x3fa68dc3c71a33 0x4268ec027004a 0x1bcc68fc00d001e 0x132c4c94d2193ba) (w 0x17644ec4d23932a 0x349e1a68bd29a4b 0x34a637886350e31 0xb4a695cab70d1d))) (q (q (w 0x13e2696c07900de 0x1c9a697c1110a92 0x182c3474d3186c2 0x13f42444d338cb2) (w 0x16842d94d3588ce 0x11142c34d378c16 0x34ee32e87229a73 0xe3a69ec5ed1899)) (q (w 0x33361558195199a 0x20e269fc34d19e5 0x251a6a0c00f001a 0x11944a284cb0a1a) (w 0x1e326a1c48b091e 0x137c08c81f70f4a 0x384071827d0392 0xc8c69f87270e4a))))) (q (q (q (q (w 0x2aac34082ff16ee 0xe243f08a4f0fa2 0x1e96374834905ae 0x340e072854f1a05) (w 0x2b9417682e51071 0x1a043e28bc89a8b 0x22a43ce85c69793 0x352617282f29a8f)) (q (w 0x2fe26a5caef1072 0x25046a04bf98d8e 0x132c0b985749a83 0x10c42ce85990292) (w 0x1bc43798d410846 0x251c48a871b0e2e 0x1e926a6c195030e 0x19344a689350662))) (q (q (w 0x1bc43798d410c82 0x1b426a7c71b0e2e 0x2f3c4a28d518d8e 0x311c5e987e1149e) (w 0x23d438e8d4d1a9e 0x32bc656834905ae 0x12c49b8943129e 0x16e41dc880a8097)) (q (w 0x198439243b99a6e 0x2a22623c6e906be 0x32be0ec85a30906 0x353637485531a61) (w 0x353e1d183a51511 0x354e21d84390e45 0x1c9a0cecc690339 0x34c26aac15502ae)))) (q (q (q (w 0x1392698c6e902c2 0x139623384fd0a9a 0x355e23384db0911 0x35660c0816101f9) (w 0x356e15481910719 0x35760c0834b0711 0x357e1d1839f0915 0x146a6b0cba91065)) (q (w 0x122a28dc745105a 0x202c20bc489082e 0x10d421c8586905b 0x35961d586c09ac7) (w 0x1a526b3c6491419 0x4026b4c4350876 0x160a6b5c027004a 0xb5c6a74d6d89fa))) (q (q (w 0x35be13a87249a9f 0x201a6b8c34d1011 0x1cf43a087650cb6 0x35ce067887a8cb7) (w 0x35d610980150431 0x355c24484170a35 0x35de5d8800e8a37 0x35e6199818f0711)) (q (w 0x240c37886f31981 0xf40c881029983 0x35f60ec85b29af7 0x35fe1b283630ec9) (w 0x360615182ab12a9 0x25526c1c3470e61 0x18ec4954c87990e 0x18ec4b24d85925e)))))) (q (q (q (q (q (w 0x190c6b34d8792d2 0x190400782549acf 0x347a12aca0d13aa 0x18ec3238d1f93ba) (w 0x190c3268d1e9b13 0x363622c85989b17 0x266a6c7c5bd132d 0x9526c8c9c10c82)) (q (w 0x1bcc4e042559b12 0x18ec3894d938de2 0x175e4e485d69b2b 0x220a6cbc5490e4d) (w 0x36664f0800f001a 0x1d2423480bf0915 0x186430585af101a 0xee430c880a8c17))) (q (q (w 0xd6c18043b99a6e 0x34de021810086b7 0x366e10d81c30431 0x367601b81e10435) (w 0x2ec46cfc3c30b85 0x368e539896a9b43 0xc026d2c1910ea9 0x84a6d3c2ff1952)) (q (w 0x2eca6d4c1d703d2 0x36a43a08bb3806e 0x36b63798d409b57 0x36be38d86410c62) (w 0x35026d8c2a71269 0x36ce69486f30c8e 0x274c4d988df15c1 0x22ec4ab8ae09b6b)))) (q (q (q (w 0x357c5704db792b6 0x8dc0ea4d1d9a3a 0x35f62d18d7c9b73 0x7a46ddc35d05fd) (w 0xb541794dbd85ba 0xe8c1cf84869b7f 0x145430e87069b83 0x2a240e683249b87)) (q (w 0x24a406788849b8b 0x5660ac83229b8f 0x60e0c180e30201 0x37261548191071d) (w 0x372e46d89af15c1 0x373647389bb15c1 0x373e47789c315c1 0x22126e8c467090d))) (q (q (w 0xb8c4234dd39a92 0xfe44324dd585ca 0x1c92315c62b07f3 0xb5c5d4486586ba) (w 0x3766172887a9baf 0xbcc17282e310f5 0xef40f08bc49bb7 0x2bea6eecb171486)) (q (w 0xe1a57dc2e505c6 0xe3a6efc29906aa 0x378e14f8de1832a 0x2b826f2c2fd0431) (w 0x1d026f3c8b3123a 0x1cba6f4c8070b46 0x172a6f5c6710dee 0x38c1ad4ded8d5a))))) (q (q (q (q (w 0x17e4661435b85ae 0x37be13a87b69987 0x2a320a8c1510645 0x1dca6f8c6e30676) (w 0x221a16fc2df08d2 0x16f44854df3819e 0xd2c0a883889beb 0x54c0b0858282a3)) (q (w 0xe6c161836e8697 0xf2c1f24df7872a 0x37ee1e383e49bf3 0x29fa6feca7312fd) (w 0x156c3934a7f8586 0x38061d685c09bff 0x380e49680cf10d5 0x372a702c29f1731))) (q (q (w 0x20542434dcb939e 0x28d43844e079132 0x123a705ca631c13 0x1392706c899102a) (w 0xb9436044e5822e 0xaac5cc447988f2 0x33ca707c6e3066a 0xb5c1ae8ba91542)) (q (w 0x299e2858a669c23 0x1c1c1f387fb1131 0x2f3a709c50b089e 0xd7416b8cf51542) (w 0x10c1d98e129c2b 0x2a22709c6170bd2 0x64c5a34e178bee 0xaac5514b4788aa)))) (q (q (q (w 0x35a467283e49547 0x1c1a70cc435086e 0xbca706c50b1c1a 0x337441b4e1b819e) (w 0x1ffc3e64e1d922e 0x187c1518bf69c3f 0x388e2658c829c43 0x119c2818e070e15)) (q (w 0x3140c38bb89c4b 0x4643c7880c9c4f 0x38a619083230bea 0x121a715c323014e) (w 0x17ac716c5b10d5a 0x204c07f4e2f8766 0x132c3684e318916 0x7f271ac6c71c67))) (q (q (w 0x1b142ea85cf051e 0x38e63128d0a9c6f 0x135a71dc2c50735 0x1b6471ec6d30d8e) (w 0x32bc0f087489c7f 0x1ac42348483101a 0x389424386230c22 0xecc2f58bbf1c5e)) (q (w 0x226442788151126 0x1c8a657c50b0e16 0x207455584af1a36 0x383e30b8e0e9a37) (w 0x1c22720c54f0e45 0x38e43128a471136 0x391632a85c69c87 0x17941e48c5707c5))))))) (q (q (q (q (q (q (w 0x2c7e2278b1e98af 0x1a3a723c7811081 0x392e5bf8e499572 0xbfa726c30d1bed) (w 0x7c42e486551b06 0x394655b868c9c9f 0x1a9c2d88d1307cd 0x10c30b8e130766)) (q (w 0xc346634d13889e 0x2b2e565870e9c27 0x2032410c8211901 0x394e38386df0dc2) (w 0xb1e163845b18b5 0x1ffc5d486b1095d 0x172c430885f0f9e 0x387c257445b83e2))) (q (q (w 0x116c35786ad1752 0x77c60d445b8bca 0xb6416d873c98b7 0xa8c30d8c1a9cab) (w 0x155c3aa4e5783be 0x11b43a08557900e 0x28da72cc4b3096a 0x1c9272dc46b08da)) (q (w 0x30c0814e5d8d56 0x15942cb4e5f806e 0x11642ce4e618a3a 0x1f2a732c5291cc7) (w 0x2ea42e68e678f3a 0x34545074e6983e2 0x1543b087649cd7 0x15609a813702b6)))) (q (q (q (w 0x1e6c2e3868507b9 0x2c3c408881710ae 0xecc2cf83c9181e 0x9160e882449cdb) (w 0x387e5e78e1f1901 0x39be17481210655 0x912402c2e71009 0x2c9c2dc4245850e)) (q (w 0x39c61d985eb177e 0xa3e146828f0e61 0x2a52739c3111601 0xbfa73ac6c70992) (w 0x2fec6f84e77949e 0x1f9a5fdc0c50a32 0xe2c34b8e798f3e 0x39f619a8cc69cf7))) (q (q (w 0x39fe1a881850711 0x3652740c5351979 0x2fb41c74e83872e 0x37c2a4891e97db) (w 0x7c42ea89809d0b 0xb8c1d34e8783ce 0xbc46098e8985ca 0x3a2e52682189827)) (q (w 0x32f255dcabb0b79 0x3a364bb86350c8e 0xf12722ce450e5d 0x109c1e24b3b9676) (w 0xaac6494e8f8946 0x210e3cd88429d23 0x33e62c48cf90d2d 0x10c10d8a930201))))) (q (q (q (q (w 0x14ac38b4e938bd6 0x1c5428f8e8c9d2b 0x14bc38d4e978e2e 0x1bc47468cbd1d33) (w 0x3a5e4bb8e970de6 0x2eda74dc7e50709 0x1ffc42f4bb78626 0x2ea4528838c9d3b)) (q (w 0x3a86646897e9d3f 0x3f222dc3c908b5 0x1bbc3604ea38312 0x148c7404ea58d86) (w 0x11bc3604e8192ee 0x12c468080fc9d4f 0xe3439085869d53 0x1e7c3f288410d2a))) (q (q (w 0x17b408187830f02 0x6541558043089e 0x1c6c3788e808e43 0x18e47404eab8e2a) (w 0x33e2740ceab197e 0x33e6286844f031e 0x25ea756ce790d1d 0x28fc4bf4eaf8792)) (q (w 0x3ace3788cbc9d63 0xaac1a98bef1715 0x1bc42978cbc9d6b 0x25dc38a871b0de6) (w 0x119423e8a2a9d6f 0x122440980fc9d73 0x19a46384ebb830e 0x12bc2e38b790be2)))) (q (q (q (w 0x20742cf83c90b62 0x291c3cd881110ae 0x1ecc6494ebd902e 0x32f2760c8551d7f) (w 0x1bcc37884a10852 0x23e2761c9770d76 0x111407a859309aa 0x12bc1ee83e30a92)) (q (w 0x214c40e87fd0966 0xecc60785b11096 0x3b161e484650b3e 0x16c4763cb27090d) (w 0x119476283b309f6 0x24da762c5dd0b3e 0x3a5c4bf4ec994ae 0x25ec75b86091d8a))) (q (q (w 0x11f46464e979c6a 0x246429988249d8b 0x10c71880bb018a 0x25ec2328311126e) (w 0x1b4426a88f90da6 0x1f32765ce350d8a 0xecc7654ecd8eae 0x25ec0728ec512fe)) (q (w 0x1b4426a88f91c6a 0x3a5e74b89810d8a 0x13442958ec30e2d 0x3a5e75b8e9712f2) (w 0x12ba75bca43103d 0x3b2e40e8ec38792 0x25e423284891022 0x25ec62e80bb0936)))))) (q (q (q (q (q (w 0x1b1c27d82ef1302 0x1b4c38b86b90d8a 0xc3460c8af914e2 0x3adc2574ecf9d2e) (w 0x3fa768c4650912 0x1c52769c3030f8a 0x14ec7468cbd0de2 0x3a3276ac9770a4e)) (q (w 0x3b5438b871b0de6 0x149c29d8eb29dab 0x3ace4bb871b0e2a 0x229c25786a91c81) (w 0x171c42f885b0ffe 0xf8c10285ca9daf 0x2c5c3cd879d0b6a 0xe3276cc81f1046))) (q (q (w 0x290c2444edb832a 0x32e422a85889dbb 0x1c9439386590cc2 0x1f843f48aab108a) (w 0xd4c0c7840f071a 0x1bcc3a789190a7e 0x1c5475984fb0db6 0x22fc4b889750e36)) (q (w 0x25bc1558e9712fa 0x254a759c47d1d9e 0x13ec0ef8cbf997e 0x2c5c4bf8e2f1796) (w 0x246443a8ed51486 0x113c2f68cf90d2e 0x25bc1558e9712fa 0x33e675986091d9e)))) (q (q (q (w 0x1ecc7488ac511f1 0x1b14227869710fe 0x17a40ef8e571302 0x1c5a72bc9530556) (w 0x3a34759c6f30a46 0x3aac3048e5712fe 0x25f467c89791d02 0x33e6767896f1d2e)) (q (w 0x395e22785ed0d29 0xe32740c5490e5d 0xd1c2c38e8d958e 0x3aae39787310a92) (w 0x1c5267cccf91d91 0x1ad45b58ec98c12 0xd4c5c188a90f3e 0x1b0c4c38ecf12de))) (q (q (w 0x1b1c4bd86c51302 0x113c2f08e9712fa 0x1b144c08e9712fa 0x2cfc4264b8399f2) (w 0x207c75e8b171456 0x119461a84af088e 0x261c62e897b0792 0x25d435a86c30d8e)) (q (w 0x25f423e88bf12e2 0xecc2ee85ab1d2e 0x17742cf8ed8967f 0xc4c59f86d299f3) (w 0x2cfe5c189831d62 0x134c758c3130db1 0x2cfe59f89791d7b 0x260476ac6c51515))))) (q (q (q (q (w 0x28fc4c14b3f967e 0x1ac46d34ed99706 0xd4c1cb87149dbf 0x3422770cecf12de) (w 0x25e422280430bd6 0x25ec32a84c90d36 0x2aac3fd8b510e4a 0xe5c53687e10fca)) (q (w 0x25f477087150db6 0x260c767896f1d2e 0x25fc59f88f91706 0xc02684c6d11db2) (w 0x7b43a386af01ea 0x36a46ce85b30436 0x25d42f581df0426 0xa7c4be819512e2))) (q (q (w 0x293c58b87810f5a 0x29b43f087e30fca 0x12d23a3c97d06a6 0x39440e85d3078e) (w 0xdd44bd87e1051e 0x5e42a4856d070a 0x19cc398872f068e 0x306c4c08747130e)) (q (w 0x254c379829f03be 0x18c43208643197a 0x260c4bb8d090c12 0x2cfc47c81951706) (w 0x3b3c4b78e9712fa 0x138a147ced912fe 0x19043218cbd0a4e 0x25dc38a87170c62)))) (q (q (q (w 0x2e0c4c18ecf12de 0x1c944508eda8e8f 0x1a6c35286550526 0x32f41a986410846) (w 0x1b6c37986f1072e 0x25f44bb828f0e8e 0x260c767896f1d2e 0xa3e59f88f91706)) (q (w 0x3941c48a510609 0x26044bd835303e2 0x1b143638747130e 0x65414786b50d86) (w 0x3a5c4be8b3f11f2 0xa3e49b8ecf12de 0x2e0e25886a916a1 0x29b43f0881d1556))) (q (q (w 0x1a6c14286049837 0x34262dd84210d4a 0xa3a6d4c6ad0b6d 0xd4c60d428f8622) (w 0x1b0c4c38c5d01ca 0x306e363897b12fa 0x306a147c28f0da5 0x23e414786b50e8e)) (q (w 0x3b3c4b78e97167e 0x2f3c35884b0851f 0x115464f474781ca 0x306e29184a2967f) (w 0x12f264fc6ad0b8d 0x1f641a24e9781be 0x1b9c57047d98eca 0x3b6623784a09d9f)))))))) (q (q (q (q (q (q (q (w 0x3b861aa829d0719 0x1fda771c5bd12fd 0x11942574ee590ae 0x3b3e3728ece9dcf) (w 0x1a4e1c68e790d25 0x3ba63ac875f00a5 0x33c4775c6350b79 0x1ffc4538b829ddb)) (q (w 0x1c925c1c7cd0f92 0x3bbe3448b3f0dca 0x3bc63948ab71cad 0x12ec0bb80ad01d9) (w 0x113c2c34ef38982 0x16f432383c29deb 0x1b142e84ef78b82 0x3bee74e84b49df3))) (q (q (w 0x29aa77ec33f070d 0x3b8a77fcb7f06a6 0x12d2771c6090c2e 0x1c1c4c24f01953e) (w 0x171c570828f0be2 0x15442bc844708a2 0x12d41f286a90d5a 0x298c3cd8c3f0966)) (q (w 0x1dfc3c1881d10ae 0x25d40ca81010efa 0x17941e488bf12e2 0x3c0461d4f038086) (w 0x2d3632e8b4c9e03 0x121a645c5db1915 0xf92782c84518d6 0x1c3a783c5e10792)))) (q (q (q (w 0x29fc0234ac19582 0x20fa53fc2bd044a 0x62453b4edd9dba 0xe245d681009e13) (w 0x3c365558c3a9e17 0x25ba561cac30e15 0x19645704e139c26 0x1b7c3844f0f8cc2)) (q (w 0xa744ac8ae11e23 0x3c463068f1092b3 0x3c4e2f1865f0d29 0xd5e1aa835715c1) (w 0x25ec28584cb12f9 0xa3c4c28b0f091e 0x16c435387069e2b 0x205c40a8a471132))) (q (q (w 0x16ac23e850b1456 0x3c5e1d985e70c2e 0x40a5eccbd90e1d 0x3c0c4c04c119822) (w 0x39162a48e449e33 0x172c78dc79d102d 0x3c762d5859f1d72 0x3c7e2578a7118b9)) (q (w 0xf242558811103a 0x152c5704f2188ca 0x298c40f454b8aa2 0x317430484af0e0e) (w 0x172c3538a710b76 0x12ac14789850f3a 0x31761e485e503e2 0x12ac62e88231e3d))))) (q (q (q (q (w 0x25fc7908487075a 0x7c41e4850b1e3a 0x119414789850bca 0x13544be84d312f2) (w 0x3c7636186d498bb 0x298262ecc5d0db1 0xaac54b4a618d86 0x3ad61a98eb50cba)) (q (w 0xe3a78fc4d30db1 0x3232790c2a9032e 0x3902791cc2b09a6 0x30e432a89870dba) (w 0x20444c18aab0b9e 0x11942858eb91e2e 0x1354269897d12f2 0x12ac1e6828f130a))) (q (q (w 0x30ac4bf86c51182 0x317662e89811e46 0x39fc1a7819715c1 0x2daa720c387071e) (w 0x2dae36e87071572 0x23e462e8ab312f5 0x2164521848698bb 0x1b7c3f58e409d73)) (q (w 0x2fdc43f84ff0a1e 0x31725ecc69717b2 0x1c2a5fbc8f90626 0xc6c3694c5d8dc2) (w 0x3c8e18d8cc69e2f 0x24da792c6c3176d 0x2fde47c8bf71e46 0x34aa791ca630f55)))) (q (q (q (w 0x12f2793c0910cba 0xc0a794c5670996 0xaa460087651caa 0x85c10c81e103b2) (w 0xd441a787cf0f66 0x65469c86a09e57 0x159c2b7897d056e 0x3abc2a489771182)) (q (w 0x1cc439a89730c8a 0x17242e589530caa 0x212442a88611c72 0xd4c4c386c31e56) (w 0x22fc4b88975068e 0x7c4147898512ee 0x15be2cf8bf70086 0x25ce06d8c1515a5))) (q (q (w 0x1d6c3d98de50201 0x113c34b887f1a73 0x37961558043032a 0x339634b8ce507cd) (w 0x1cf2757c50315c1 0x3fc796c0bf018e 0x366c0c882fd0eca 0x1d6c3d98d390432)) (q (w 0x46a797c351069e 0x2ac24484dd0a32 0x784750411b88d2 0x1d4c748811b0e7a) (w 0x3cb407f877d0f06 0x26140f482fd05ee 0x206c1a8847d051e 0x22fc5fb80431e5e)))))) (q (q (q (q (q (w 0x46e3c4897512e2 0xf1c23184c112f5 0x122c78a8b0f01be 0x31c1da80ff07c6) (w 0x38cc4be42f797ee 0x2ee4072819512f6 0x1b0c5fb804301fe 0x121471a897c961f)) (q (w 0x2fdc07280f312f6 0xbdc72a8b0f0606 0x1ea43d88a4f175e 0x261c361811b0432) (w 0x212440d880106a6 0x22fc5fb80431e5e 0x25ea08dc97512e2 0x19b41e487350ace))) (q (q (w 0xf944be860d0caa 0x114c5a386970d2a 0x21fc08d88690eca 0x261c79788011092) (w 0xd1c1a7835306a2 0x261445f897112ea 0x46e5fb8043051e 0x121610c8aed0609)) (q (w 0x25ec1e680e51d0e 0x1b0c36884cb0cdb 0x21a65fb80431182 0x2c3e4528b170b61) (w 0x26045a3c6c50ba9 0xf3424281e703e2 0x23042558e3381ca 0x1c92743cbf70086)))) (q (q (q (w 0x3b8c6688d2b9a56 0x1b740f381f11302 0x25ec363828f130a 0x19846004f159d0e) (w 0x1c9417b8d5b05b2 0x2ebc3fe87e505fe 0x1eb45278aab1486 0x12143d487ab0f62)) (q (w 0x25ec3638f150432 0x21a44c386dd1d0e 0x25d408d8cd512fa 0x10c147898512e2) (w 0x2dbc4be411b97ee 0x30ec76d846f0a92 0x39455587e512f6 0x12143d487ad01be))) (q (q (w 0x2fdc14789850432 0x356e26486d090d3 0x3a1e5fb80e512f6 0xc0478ac0bb1b7d) (w 0x10c3ad87cf01fe 0x3cc44568cd29e63 0x79c14789850dba 0x7c44c086c51d0e)) (q (w 0x46c4bc898710d2 0x19b2434cbf70086 0x10c43486c31182 0x21a43618d5b17ee) (w 0x3792336c11b12f2 0x261a434c97d1dc6 0x334e336835315ba 0x19b466984d110d1))))) (q (q (q (q (w 0xa3c4c2811b12f2 0x36c569411b97ee 0x21a63638d5a8cdb 0x8642c484511951) (w 0x1fec42282f70202 0x1fa452187810f5a 0x142c76d87e30fca 0x25e471a897d032a)) (q (w 0x25c44ba86c710d2 0x2fdc021828f130a 0xbdc719897a85ef 0xbde5fb80431182) (w 0x2b4e1f183c71871 0x10c2b783b31302 0x334e1a9898717ee 0x379607283c918a1))) (q (q (w 0x3cbc4008cd31d41 0x22fc4b8897512f2 0x2fdc08d89830086 0x30e478c4cd385ee) (w 0x25ec1e6897d01ca 0x1b4466984c909a2 0xd3c1a989870d86 0x230408d898305ee)) (q (w 0x2a84182411b97ee 0x1b741a982f78e4a 0x173c4c381e70caa 0xf340728c390baa) (w 0xa3c4c288c112f6 0x260443486c517ee 0x46c2f689830bca 0x46c2f5897f191a)))) (q (q (q (w 0x18440ec8a368237 0x119c241862319a7 0x28ac71780c7017e 0x25d45218b17177e) (w 0x17ac5fb88bf12e2 0x26144bc850b12fe 0x38c53c4483851e 0x1dfc3fc810107c6)) (q (w 0x38d44be81950906 0x29cc4bf85eb0766 0x12ac02188bf0b8a 0x40a45fcbf712f2) (w 0x1f1c3bf8ba91e2a 0x29cc24149718086 0x38d44be819512e2 0xa645fb88bf1302))) (q (q (w 0x254c15589830552 0x15ca241c11b053e 0x3bcc0bb84a309ce 0x13243638e75157a) (w 0x2bc42c1497188de 0x356c24149758e4e 0x15bc6fe44838d8e 0x132445f89810bca)) (q (w 0xa6436384830da2 0x254c15589830552 0x12ca241c11b053e 0xf24181856f8d62) (w 0x293c40e898103e2 0x261c080877d1872 0x260c02183530706 0x22fe5fb80e50556))))))) (q (q (q (q (q (q (w 0x13443ff8de512f1 0x3c0c182897d0f9a 0x28ae5fb80e503e2 0x26026fec28d03f9) (w 0x1b0c3688a2b1872 0x19540f382f69c5f 0x28ac4c085cf0baa 0x1b745fb80e50da2)) (q (w 0xf3445f8e2f130e 0x260c241897b1182 0x261408d82990556 0x1d6c456428f851e) (w 0x28ae0ca8b510202 0x29cc3ce8ca512fd 0x17941e483050f96 0xa3c362898103e2))) (q (q (w 0x25ec1e680e5117e 0xa7c4c189530906 0x2fdc460811b0556 0xa3e72a87648237) (w 0x654241c50b0b05 0x230626886d0917f 0x11dc07681750e65 0x159c25d84bd0d76)) (q (w 0xc0c35785ca97ef 0x209c41187cf0f3a 0xc0c73385ca9c5f 0x38bc25986b10d5a) (w 0x29d2717c0e50792 0x46c7094e338d8e 0x384e1da848a8237 0x3b2743c30d14e1)))) (q (q (q (w 0x391c080417782ee 0x7b40f48a489d43 0x3c0e418855c9dc7 0x1b6278ac3c90969) (w 0xc5c3694f19862e 0x24dc1888cc69e5f 0x2cbc604411b8236 0x24de5318a430a16)) (q (w 0x3c62597c3111cf9 0x176c7934cc789a2 0x3cc641a85609e4f 0x3cce36f86150e11) (w 0x3cd623784c90945 0x2ac626483111561 0x2f3a79bc6c514ad 0x37b42574f398d56))) (q (q (w 0x1cbc0bc87309e77 0x1cba79ec6730d92 0x67c03f4f3f8ace 0xb2c184821e9e83) (w 0x6a60d48f409e87 0x3d0629d86410e31 0xdb633d836d0e61 0x317233dc6ab0e11)) (q (w 0x1b241b645078a0e 0x31762d08de886db 0x160a6f4c44f0afd 0x16c2280c5010a9a) (w 0x1c227a2c48b0d5a 0x1c1a7a3c6df0c22 0x18cc63d4f499806 0x12ec26680ec9e97))))) (q (q (q (q (w 0x21b42b386cb098a 0x3400783ab0752 0x2f3c48644cd881a 0xcdc1914f4d9752) (w 0xb941858b089e9f 0x2fa62188be89613 0x110c3658b1d0989 0x26e258ec43f0882)) (q (w 0x7524dcc6f90d96 0x36627a8c289051a 0x33ba7a9c6f50dfe 0x153c76b86a70d5a) (w 0x1aa43914cef8792 0x229c42f87ff095e 0x2aec6784ed790b6 0x248c65d4abb8d8a))) (q (q (w 0x32ee170832a9247 0x2f165218b171789 0xecc2f3869510ea 0x3d5e36e8c249eab) (w 0x882561c5131585 0x43a04cc21f0132 0x2e1c38540498092 0x43e16b83351752)) (q (w 0xc8a10fc1951771 0x1e3457081190dd6 0x176c2e446eb865a 0xd741834b878b3e) (w 0x215c5c3430785ae 0x2cca5c3c65d1126 0x1e1407d4f5994c6 0x110c220872e9eb7)))) (q (q (q (w 0x3d7e17288789ebb 0x2e1c3834f6183a6 0xc1c5508b50970f 0x2e1a7b1c0e506ba) (w 0x160a5c3c6170dba 0x176c2d94edd9dba 0x154c3934f658b3e 0x3d926bfcd7f0eca)) (q (w 0x19dc3984f678c2e 0x3da630b890a8cef 0x88e01680310445 0x128c25080d3074d) (w 0x1844311880c9ed7 0x3dbe19f8b329edb 0x32ea7b8c4fb0e2d 0x33c4954f738dea))) (q (q (w 0x20642444f7590ba 0x392a40cc0c50a32 0xd7467a4f778c2e 0x3dee572886c9ef3) (w 0x2c0408d4f7d99ba 0x3e065808e7c9eff 0x3c9e36e86171e4d 0x37627c1c18f11e5)) (q (w 0x3b727c2c2ed15ca 0x1c9276ec18f0a1a 0x2dfa1aac3550cd2 0x37b42594f878c3e) (w 0x2b0656085889bdb 0x21e27c4c1890a26 0x246a7c5c2e505c6 0x3a3c2524f8d8676)))))) (q (q (q (q (q (w 0x3e3e428870e9d1f 0x31565218a6318a9 0x2b06289818f1581 0x3e3e2858f8f1099) (w 0x38b27c8c4b90e5d 0x1c3444c8815109e 0x3e262278f889c5b 0xf240728efb0b8d)) (q (w 0x3e4e32a8e809df7 0x39ee0ca844f1cf5 0x1b027cac7ff10a5 0x17fc38a4f9788f6) (w 0x1ccc39782910cfa 0x21627cdc6ef1f33 0x8ac0ed85cb0ed6 0x1dae16b859f03e6))) (q (q (w 0x1a8c212809f08bd 0x1b743914f9d8d3a 0x26e04d82249f3f 0x12ba023c0470441) (w 0x3e862a78b510d52 0xecc6f28f950b69 0x28da7d1c59f0bba 0x25d27d2c3b1076e)) (q (w 0x36c5944fa78d52 0x17742cf8b4a9f53 0x3eae3a884b49697 0x161a7d6c1210295) (w 0x65c2c44faf88a2 0x2640234fb188a2 0x2661a08ac2808f 0x2292561c5dd1949)))) (q (q (q (w 0x79c2ea4ca59eb2 0x3ece0628bc69eb3 0x2c1e0c4850d160e 0x17042de849d15e5) (w 0x33ba579caf51652 0x12ea7dac5e10cba 0x14ec38d4fb78d7e 0xf3601983cc9f73)) (q (w 0x36ce38d8db30e2d 0x12ca7ddc3b30915 0x327e40e8857193e 0x387a7dec5e10792) (w 0x18e438d4fbf8a9e 0x167c2ee85b29f83 0x3f1657288469f87 0xe327e3c31119ba))) (q (q (w 0x3b345e74fc98fca 0x3c00688469d9b 0x20ec2ae4fcb93ca 0x17947174fcd8eda) (w 0x1474294800e9f9f 0x292601d8a489fa3 0x244c7e7c1f11f9d 0x3f4e188831312a2)) (q (w 0x287a7eacfcf12a1 0x27fc3628a171fa6 0x43a7e9c6c30d8e 0xf72087c6e30692) (w 0x3a8a7ebc44f0bc2 0x18e438a4ea381ca 0x3f6e31785bc9fb3 0x2b627eec241065d))))) (q (q (q (q (w 0x215c5614ad98176 0xf742248e5a9587 0x3ef43fe84b30cae 0xf244258853103a) (w 0x3ef63d982129cb7 0x37c01a80bb0219 0x1d5c25983e30916 0x212c429881d0ffa)) (q (w 0x167c2ee83b30b6a 0x122a086c3c908ca 0xf241d985cb1e36 0x213278dc59f08ca) (w 0x1c5c30484fb1d8e 0x3f7e1d986b50e2a 0x2d3a75dc5191d75 0x1f3c3ca4fe18d72))) (q (q (w 0xa3a7f2cbcf1fc7 0x3fc6bd828f806e 0xa3e01e828e9fcf 0x211a7f4c81319ed) (w 0xf3a7f5c1470242 0xcc1e843cf8066 0x176215805c87a3 0x3d4a57dc2e115f5)) (q (w 0x25dc65e4f538dfa 0x2e8e4ae8ba2997b 0x36226b3cd671b0d 0x18e46c54d878c6a) (w 0x35ce06a8d729b13 0x29826c5c0db1be5 0x1bc4454df38632 0x22366c4888c9117)))) (q (q (q (w 0x386a53cc02b14f1 0x1b2c79f4e1b85ca 0x21362ee884c9e7f 0x2aa63dc63718f5) (w 0x1bb427240ab85b6 0x1bb63708e2489cb 0x3c4a5a6c5db1699 0xcec6134e258536)) (q (w 0x24f6173893c984f 0x223a4d1c8b71345 0x6344e2488f8c8a 0x3c4e100804a938b) (w 0x37326f3c9211bcd 0x278c6e74dcd93b6 0x39b62f08e6c9b9f 0x3d8a560c3411581))) (q (q (w 0x10e465c4f638dd2 0x31c621c8c709973 0x3b7a2abc4390aad 0xa477143a38746) (w 0x152e21c854a9dbf 0x3c3a59fc435167d 0xc245384ee38876 0x3e3e2ee8f8e9e1f)) (q (w 0x3e9204ac4390129 0x941474fa5873e 0x2c6e2f68b1a851f 0x196a53fc31714fd) (w 0x17b44d6465b8876 0x146e21c851a935b 0x396a4acc2af12b1 0x21146354e5b8bc2)))))))))) (q (q (q (q (w 0x226440a8487113a 0x224c40e84650a9e 0x31ae28586dd0e16 0x1bec37b86f91979) (w 0x2ae05f80aa997b 0x344a1e8c3d10da1 0x77c58d4d138bce 0x342631e8d089637)) (q (w 0x146a75dc0c51d75 0x10d4777451b9abe 0x35418582ee9ddf 0x1b427f7c6b91fdb) (w 0xc6c36c4ff19fa6 0x19bc3034ff389aa 0x3662337c2410c66 0x33427fac6450c66))) (q (q (w 0x28ec2454ff783ce 0xa646004ff99036 0x86416c81e10552 0x1ecc5d483051736) (w 0x3fee0f880430f9e 0x3ff62378ef31d1d 0x7c40218f2b1ff5 0x2f7e5ef82189e57)) (q (w 0x3ffe08087c50609 0x31024dec5eb1379 0x2dd45d44c4185ce 0x216c3e788a72003) (w 0x7c42ef85cb10c2 0x30e450a50038b3e 0x253c1e690059f9e 0x46a803ca1d13fa)))) (q (q (w 0xd2439990098df6 0x60476f500b868e 0x300407f8101017e 0x8641f381ed08a6) (w 0x10c3be87a90fee 0x283c0f48d9d0766 0x293c64684850ea6 0x2f3c15585ed0f96)) (w 0x80402190071432 0x27c438e89df137e 0x803c9fd01ca 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14942159955973048942596),(6,1053962173398220947),(7,1053962173398220963),(8,131952268165232),(16,130868728892618215167950853),(35,101166412513432),(36,65288783417701809146478736),(37,66498742336053757865033852),(39,742796666782169733297973993489),(42,212522434585259103273066868442397856799337966311882756),(46,108312365498509),(53,14942214005766452543494),(72,14093884496544566927422),(74,314468810091802614296410963974),(75,132506520494225),(76,37783433305411992103944221),(77,941353489002733713),(82,1531274456545263635),(85,1860033377093230611),(88,10403119255),(90,107606942186582413404307476),(107,65289853292827638014066824),(117,10256777031044749778962),(118,86871620378770),(119,117657945956498),(133,62266210636771150550663302),(134,534845713204154164546376474660),(135,4612149939770904502313),(141,1523770),(147,995415926722871430),(162,6383294111765882896529),(168,792376530320781445275872280607),(172,777463219196383572383053897751),(178,130869688240410236721250326),(183,14295646361),(187,122605748281490),(193,1261061224058265608),(204,1582186419313723367543556622385158),(206,1947304459941199242945950717706246),(212,7600927848764735201414),(221,1008911880453062808),(223,108210298408854293053972521),(231,124825206662251983023669283),(251,10847144907794660253730),(254,95668787273890),(255,126455515512999),(270,869289847181066376),(271,10330613566178083414036),(273,101166882300039),(280,15768827496442123310264593983873584913044992463107832351424518),(290,128654404575399),(291,128655344099495),(298,9335119983066211024996),(325,131403183644834),(327,193138595286318047908881178633),(345,619032286222284303674125713542),(347,8892258482369632387206),(355,1085498365838729361),(360,8855234388183685071007),(367,15385134050510079746067),(379,4686022494354065899542),(387,1396185707432951830),(399,1507349),(403,104466155389082),(406,14794640053176776130566),(421,1585320401322631191),(426,14093884496543895527471),(427,21103644591356310488466182758950109190),(428,170428262113321),(429,170428261982233),(436,7600927858112328761478),(438,1148555359436677295),(439,9408767325230800699526),(443,139650863194298),(444,1926992330709070757955680296026116),(446,139650796044433),(459,16980598910),(462,10872832067),(465,767547912445664095210085416964),(467,108312768168070),(468,13355991186),(469,116009349562502),(476,65305546110558776927524043133746167844),(479,11953940565911115702276),(481,14228750533),(482,15302492357),(485,179227241136199),(486,1753287),(487,1884359),(488,1769671),(508,13466600604851732316226),(510,112710814679174),(515,120407396073606),(516,129203489095814),(518,128657491853447),(523,1531270608053706772),(529,16980254925),(555,12396716473473078755344),(557,463922444504645673),(559,123159329734800),(560,131955422757008),(572,137455464046739),(573,981902380739747986),(577,12987070831177568526368),(578,31434358922440823179231240),(606,999917878962077846),(609,123709555335328),(614,631420150498008127156727824470),(625,837764099160416317),(626,124826276785104381853261853),(630,510089633756252594936701231238),(640,12987079838376621506589),(643,1711436583984922653),(653,6896326306411387140988765131210772),(672,1135030266232471708),(674,1135036313546424476),(675,1148553161084821670),(677,2150175607069896720337866078683142),(683,8032096675049588280127517135863814),(685,12913153249393756520478),(686,12913288357932669026334),(687,12913288357932668993566),(688,12913288357382577635358),(695,1540278906014556182),(696,1008928926708973726),(697,1144037465621479582),(698,1144036915530088606),(717,13577880060690558484528),(747,1053962173800874068),(766,126035018195834416413818922),(770,1144045712696983726),(773,31058169933765299298639091808047630361364256571396),(784,2056340),(789,2271899778577775274351287710793772),(813,153826074712310752356334116195437035700228),(821,13503521126143666995246),(822,1013428677710069917),(823,9224457533573092040877),(827,9408965512754818957487),(829,1711436585125773363),(830,1080995317913796782),(831,1144046262788374702),(832,170432825614358),(841,279807698323392388059248328736),(857,1927607717301207090),(885,1924881752448672614255098183005977527084704378400391954438),(886,562999986905186364),(912,38387564173810035390095380),(922,140203706269886),(923,7600927850414539522182),(925,14352044320389790793794),(926,14499438098204019703812),(927,1058443780578132131),(928,14647012050793696116740),(929,14794586003383372529668),(930,14794766178158820032578),(931,12618969113984703643673),(932,15089733908562725355524),(933,2150158270771006118235230364327970),(934,129659803073003585993244677),(935,139105066270805),(936,2892119),(937,3481897),(938,14610172612439680614406),(939,3514709),(940,14351918195407746891782),(941,3547417),(942,1860034479020982297),(944,3219725),(945,129660245848911147956273160),(946,14462598659850004201478),(947,129660319644891343849947155),(948,1711437685778513980),(949,31435871794161591941177379),(950,15089787958356128956422),(951,127243058301481241373081635),(952,129661795582611912733114394),(953,1878068121400131634),(954,1896082519909613618),(955,3219733),(960,3449113),(962,3121433),(963,14020088513050473963580),(964,3219739),(965,1058450378587521194),(967,3350811),(968,3416349),(969,3547421),(970,1945622115810689074),(971,51676294157459449485213293235885252628),(973,3481929),(974,3481959),(975,3481969),(977,3252519),(978,2576145813759899083544367745695769),(982,3449129),(983,1062962223612510365),(985,3547433),(987,277332120402588647808542720046),(989,3416365),(990,3481901),(991,3547437),(992,2271823009066154195719340926566406),(994,2547993),(996,3449143),(999,3547447),(1000,3383611),(1001,3416379),(1003,3547451),(1004,20604616113661496774801512640108691462),(1006,3350845),(1007,10872832007),(1013,3547457),(1014,38387564200831634429665328),(1015,3252549),(1017,3252551),(1021,3449161),(1022,3514697),(1023,3514711),(1025,8892258491165993844870),(1026,1126004372998037667),(1027,14610298737421724516418),(1028,11806208975238712369193),(1029,14499618272979467206722),(1030,15053020595190753755202),(1033,2793753),(1034,3449173),(1036,37782916742528135302717465),(1038,3383639),(1040,29319919527919615060738073),(1042,16980344980),(1044,3318111),(1045,10872832079),(1046,7971828805501675551770195547144212),(1047,13892862098),(1049,34896852981153530136722841709611064350653622124550),(1051,94568872820780),(1052,92369849565224),(1057,2892105),(1058,3514721),(1059,139648849559678),(1062,1603340847884836949),(1063,3449189),(1064,3121509),(1067,3383655),(1069,3449191),(1070,125355198398564),(1073,89070912028700),(1074,1720444884832075835),(1076,1761493),(1077,126454710026342),(1078,117658617004118),(1079,13134590742770135441444),(1084,105563989098560),(1085,89070643593240),(1088,302088503152122026567353647124),(1089,138549337931900),(1090,123156175143008),(1091,116559105376340),(1092,3800322045598559969312),(1093,1126002723126517919),(1094,9335119983066211024940),(1095,72846525370370326178971748),(1096,66498779337624997000790150),(1098,1715933586945441824),(1099,14093884498192760496190),(1104,3137857),(1105,1139531666232287316),(1114,2056408),(1119,106390084249006641368277017),(1120,16510623957),(1123,1126002722589663386),(1125,8855464068462991482920),(1128,135802438246554),(1130,1148524020402372762),(1151,120409074065542),(1167,8191327264458147020934),(1169,1053962173263609884),(1179,15385147560759206051860),(1182,65894058146394448495747235),(1196,4237311747681449916591401668566320081977720838),(1208,9371954913972779008152),(1209,123709555384477),(1210,38387896215219308503482400),(1221,554626153516774707917492453380),(1233,415961757322706005379592093700),(1234,140203505017030),(1236,12953469076),(1238,279807697917586527088516792345),(1240,1396149972701143081),(1242,38387896287259307536670761),(1244,140202431144114),(1246,10920927381589718278152),(1248,1053962173263904832),(1250,129660873038216801711955976),(1295,2023608),(1296,12618969113984703643670),(1297,12618969115633971109919),(1298,1607853794636169308),(1299,170430946590758),(1300,108210298332288151586324521),(1301,2576168106353008928520021565685768),(1302,8301962670360853979270),(1303,837765198806908986),(1304,227053312294934),(1305,1711436585125773371),(1306,1876077),(1307,2150158270771006118228631549427716),(1308,139104999973083),(1309,1458197),(1310,105565935583377),(1311,16980517093),(1312,16845832340),(1313,3416405),(1314,125908645748885),(1315,3481957),(1316,12961311711839647129479849493827493894),(1317,25942680003081725013854013281011702741382419578886),(1318,2629929),(1319,3383607),(1320,2629943),(1321,255035295425023582961746124832),(1322,2941285),(1323,2015401),(1324,106115624206505),(1325,135254225789081),(1326,8892344075504718184593),(1327,101167016419481),(1328,140202028236953),(1329,3416445),(1330,3121473),(1331,309521885637894506920878243865),(1332,2924865),(1333,1715907196317302816),(1334,11806353092076257116185),(1335,12349489173),(1336,2089144),(1337,16175112365),(1338,2015425),(1339,12987070831177568092189),(1340,3763523139640452431888),(1341,11342651540),(1342,14295572633),(1343,8707732492638089355416),(1344,170428262039574),(1345,108210298332288151586127894),(1346,14295646365),(1347,12544348967910376710164),(1348,1860053722890649650),(1349,2015385),(1350,14020088513048594579485),(1351,37783433309914493360767026),(1352,2089129),(1353,2433305),(1354,9076798002144061595846),(1355,38387453349228757064769584),(1356,1126035161471426738),(1357,12986944727638283100185),(1358,3449175),(1359,3137879),(1360,3137847),(1361,96718234826097956214775833),(1362,12987079838376689066016),(1363,1139545959749345458),(1364,3137895),(1365,3383679),(1366,1728696),(1367,12986944728738130567197),(1368,14430150825),(1369,14429913241),(1370,14295695507),(1371,3137905),(1372,3121521),(1373,1144046262251462854),(1374,9076770979996407218326),(1375,2892117),(1376,4612172460518827106333),(1377,1860043277731414054),(1378,16510525593),(1379,2892097),(1380,1445708813008863264),(1381,37782916774043986845630496),(1382,1892536),(1383,17114833132),(1384,139104999874717),(1385,99141326133371694966407176),(1386,1855518784765788192),(1387,125908645748947),(1388,972894631593811989),(1389,1892568),(1390,2089176),(1391,2150173131189928875084353894891550),(1392,2150158270771006118235229424582662),(1393,1720444884831944763),(1394,1507491),(1395,14430150840),(1396,1004422574141300882),(1397,1139545961427255474),(1398,2548009),(1399,1335444),(1400,3137889),(1401,1876137),(1402,1769641),(1403,7969952807728494854280),(1404,2056376),(1405,1466426),(1406,954858789118541908),(1407,1062971021853065389),(1408,1532088),(1409,139105000005805),(1410,797230050293841964),(1411,3726679198787797491737),(1412,12953264275),(1413,12349284499),(1414,9408839395470833500310),(1415,14130692406402655993924),(1416,14056905430107817787460),(1417,139105000104109),(1418,16980345016),(1419,3416421),(1420,3023205),(1421,4169419077551600803881),(1422,140202162643094),(1423,12581188424408415084592),(1424,927846538478362758),(1425,1531274456680013844),(1426,15348200035464847687728),(1427,2924885),(1428,1384596),(1429,7600927850414807957638),(1430,16980345025),(1431,837762447812599869),(1432,13171443699621292458022),(1433,14020097521898190503981),(1434,117109935120537),(1435,140204713017564),(1436,15101001881),(1437,139104999997637),(1438,1085468676877262984),(1439,2292174757820739162940200003551238),(1440,16980418733),(1441,1445678022521987092),(1442,1062952328209211555),(1443,15503769766),(1444,135254225985689),(1445,1612345298226176038),(1446,13208440776058035019863),(1447,1458345),(1448,14093884496543493054526),(1449,138001259675772),(1450,9335025397028340605076),(1451,6899884008971761623103),(1452,9224214307853240131738),(1453,1144019862763855931),(1454,1148555359034204350),(1455,97867944714279),(1456,9408767324131020636294),(1457,9298167914030587977789),(1458,9297996750854388424749),(1459,12544200348022893346825),(1460,107598346003851213390831652),(1461,314474553079800153585719410768),(1462,1711436584052031539),(1463,1013431976379170966),(1464,3121493),(1465,1076461477756739720),(1466,1720444882952634419),(1467,94905362591999278646181930),(1468,1477237857080344593),(1469,1441187619047350281),(1470,76776013998561125484421298),(1471,1711437685778645052),(1472,111225344855152483302383633),(1473,93998668384932987299938326),(1474,132506923606212),(1475,38388006967746293205270566),(1476,990912329042010308),(1477,1441221704109490224),(1478,9076811514592278274246),(1479,1085497268340842704),(1480,1139531116543770772),(1481,995382389537726610),(1482,121506639339669),(1483,1139534415078654100),(1484,309521886043776919737882509337),(1485,1333122117302255624),(1486,10920936417926232481828),(1487,1711436585126092860),(1488,940942028867007175288410308644),(1489,1053962173263740972),(1490,563009331411771440),(1491,76773910826512101852577937),(1492,1396172513494843433),(1493,12101573072442370629640),(1494,2629913),(1495,3514649),(1496,1062962223813861533),(1497,89464347790447414392070149),(1498,16980418765),(1499,16510623897),(1500,1261030437799796756),(1501,1531332181376016404),(1502,10330613552983138574356),(1503,1531279404817883156),(1504,1531279404482338836),(1505,2924841),(1506,126034354072502719222153236),(1507,12544240887016877957140),(1508,38386973733881188999938068),(1509,13134590746619500208164),(1510,10957852425724612870180),(1511,1396163717401821209),(1512,2150098839976533167854894152990724),(1513,11806208975238712238105),(1514,139654486540328),(1515,1585329197751697440),(1516,1393950400484699764411160911033982307449307142),(1517,2695489),(1518,34155733378744086788644889),(1519,257511175503540295367743766536),(1520,257511175503540295367609548808),(1521,31435871632025957303656456),(1522,1445708812874547232),(1523,10330613577173199724569),(1524,15369609357),(1525,12953469097),(1526,257511175429753319072771342344),(1527,1445712109395918889),(1528,1004422576154566802),(1529,1581234),(1530,2056385),(1531,77078097811945552831103128),(1532,15101255864),(1533,4612068869479650795545),(1534,1531274456545517588),(1535,15369535597),(1536,193138595101796555179694358532),(1537,1531291499445788692),(1538,1445703313302896665),(1539,26296534923596183248306201),(1540,12544348973407935283220),(1541,255045572327589054522597621764),(1542,32644834507279763442909204),(1543,32644834507279763577151508),(1544,29319845686869884097691656),(1545,972894629849628806),(1546,1728660),(1547,12101532540045724098568),(1548,1769665),(1549,9335038908376978964628),(1550,19647258394216945212899336),(1551,1532052),(1552,26296534932603932393078809),(1553,12953395348),(1554,14020088513049399885853),(1555,1711436584387567645),(1556,1950094376940568608),(1557,15503917240),(1558,2941225),(1559,9335119974268373672000),(1560,1400637077976170504),(1561,869299194036592809),(1562,31435539689724468865318980),(1563,1148555359436816562),(1564,140203907670214),(1565,1720444885033271358),(1566,1891580571160510556),(1567,1540284404982276166),(1568,102815948390563),(1569,842269898952695948),(1570,9076770979996205047831),(1571,1720444884227678255),(1572,9076798002144061571095),(1573,140203907670182),(1574,13577312604388730871856),(1575,1080989263283986477),(1576,1540278907021344790),(1577,1531291499445788740),(1578,15385147558010427047996),(1579,99140625102983328589750280),(1580,8892402623396231487629),(1581,3984960646211441106985),(1582,2048768509300306193827614299308036),(1583,995415926924337330),(1584,1711498158918287452),(1585,9408965512754416640190),(1586,132506990280815),(1587,132506520682669),(1588,10662569380665836568582),(1589,4686035998007800537148),(1590,828759099801927719),(1591,7221379649562506696173300260044821),(1592,2576128491667288936085706539925510),(1593,1148548761762930875),(1594,37783433282889047305846804),(1595,1148553159742546110),(1596,9408965512754617630815),(1597,1058471818326024355),(1598,10920940922624901677064),(1599,12101519022649772417032),(1600,1540282755446382617),(1601,9408852908468806017184),(1602,114860497212360430753120276),(1603,1139531664889217068),(1604,13208364209916567396390),(1605,13208440776058035019814),(1606,1876180),(1607,16576725078),(1608,111225344855152482161532973),(1609,10920981424784978247705),(1610,135254963388480),(1611,10920940890739064463368),(1612,131953811390528),(1613,10957874945921974403120),(1614,111225344855152482161369129),(1615,124825649627337670324174870),(1616,4169401056554209484825),(1617,2251540604600547894077766844416004),(1618,14130777986340447813677),(1619,4685738720845612875784),(1620,193138594917351632440735694852),(1621,106179065807071620372715647736749119029252),(1622,139102985896021),(1623,20771662138204163540983986758116253702),(1624,13208337187768912887849),(1625,12101573072442370629657),(1626,10330613552982870097937),(1627,6287861437478485036451390524882948),(1628,2576128492272046993798200480104454),(1629,137451705688218),(1630,140204578537530),(1631,1139531664486514732),(1632,1139548708125474840),(1633,3501600854952173199940238378237804597796372498),(1634,1507475),(1635,123709353894057),(1636,137455463973027),(1637,139104395952301),(1638,34155733455305280319725593),(1639,16980345051),(1640,135255433724015),(1641,1393944954803470532306562123364968728857985028),(1642,34155733455305280453943321),(1643,1761464),(1644,5152326288631123639267378678013977),(1645,5111761468819357388612169588088857),(1646,12349317267),(1647,1008907482473668704),(1648,131953744650352),(1649,138550814326908),(1650,34156139369251541724037128),(1651,25692072022796067445907481),(1652,13577880128860883583024),(1653,123314344747336099095494722),(1654,13134550210374361849892),(1655,4685968447862754517079),(1656,9372054006909886062790),(1657,14093884491596093177915),(1658,14093884482798926413883),(1659,12544222866021097381913),(1660,12654930360856406949929),(1661,13171484235866900856880),(1662,15385071003414905503780),(1663,1878051627853185044),(1664,2810137),(1665,38386973832974677137629204),(1666,1932097572764876832),(1667,1008892082800304153),(1668,9372031485612945875149),(1669,107598382910851810972770345),(1670,14093884482798926438459),(1671,1265567026803023892),(1672,15938455309578213556260),(1673,37783101282034714451189785),(1674,3726679198785180246041),(1675,119688341966159519812812806),(1676,135255433986159),(1677,1022612829910598193043928178770),(1678,3791507817615253956627998588333557120564887568),(1679,1080992568060772464),(1680,9335183036760603590768),(1681,977386678698819648),(1682,9076870054789155962982),(1683,11806488200064876650521),(1684,139103993372892),(1685,314473646385444452012183240752),(1686,1080969475564830879),(1687,9224362949183414198299),(1688,1720444880603570199),(1689,111225861386506195044180016),(1690,1531277205727518740),(1691,1261030437799796758),(1692,1072087508416955247032837283848),(1693,14093884496544566927454),(1694,13577312604388260708393),(1695,14093884491596093202491),(1696,1053962173263708200),(1697,841864817138261532684948054036),(1698,12349407272),(1699,14130701413602044952646),(1700,1212563),(1701,11275501608),(1702,1720444883153936415),(1703,227057338966075),(1704,1769687),(1705,210015244730447),(1706,1720444884831445023),(1707,1531276106215890964),(1708,10330604558978157584404),(1709,16510542037),(1710,11806208974139200626713),(1711,186922681524244),(1712,285875021662148323149135787774604704763626077280141318),(1713,193520556695584),(1714,9224480020230516654214),(1715,1139541005369638956),(1716,1657386792259280944),(1717,153933775577095),(1718,12986944728738533384224),(1719,14093884496541143932975),(1720,11806488200064876781609),(1721,89070979162136),(1722,10920940892388331929605),(1723,584378428746855199988344184989),(1724,11806353092076257107997),(1725,10330469437794794242065),(1726,13134568226422339739683),(1727,7951650389209365051927854758100998),(1728,864785694038827049),(1729,1148555360443678783),(1730,9335119940178143903772),(1731,1139541013222342768),(1732,1139541012483776624),(1733,89070979162196),(1734,8892344075504718553248),(1735,129755257798720),(1736,76473302901278406085574720),(1737,1139548708125802560),(1738,1139548160853319900),(1739,1720497661725851710),(1740,1135035763589218428),(1741,10920940892388331905032),(1742,89464348029139843910148101),(1743,129757741744332),(1744,8707894643665621328029),(1745,1135039612617457708),(1746,980472087565787576298069237766),(1747,6287740115727709995855576563843076),(1748,13134568224771864559652),(1749,65968943141580608305769767914208116742),(1750,9335183033460055146536),(1751,9335183037309419585576),(1752,6346436628220253446184),(1753,1139536614571442216),(1754,564532698138107373520033136656),(1755,425883413369146834369548369936),(1756,801736952550572195),(1757,1396185707433050150),(1758,1396185707432976419),(1759,1212467),(1760,186923151433795),(1761,14020088513050473832525),(1762,8377412629528074147432745471860762),(1763,1008895386972848156),(1764,11806208974137992618001),(1765,554629177676250378731163729936),(1766,594245072691046850945888796688),(1767,628911625031406149845175746576),(1768,1531274456948449348),(1769,123156175159392),(1770,17047117950),(1771,1396172513494917161),(1772,98417163567128),(1773,10201759768),(1774,126034354072502717410082821),(1775,11806488200064943906857),(1776,11806353092076122800153),(1777,96717644530287597777657881),(1778,1540287703248707609),(1779,386269332112014665571836854288),(1780,1585329197751713884),(1781,1148553161084854494),(1782,886468435123296013548869959702),(1783,277332120402588647808542720049),(1784,1711436583582261277),(1785,140202028310681),(1786,129752573444120),(1787,77076621928286872986189958),(1788,99143944953966093065125896),(1789,1477290086164463624),(1790,105014636109986),(1791,7748747065010334078853788828418078),(1792,1876037),(1793,1035916984737120284),(1794,2535603290470620526492733315293209),(1795,1715922041267961924),(1796,1711493760871776316),(1797,1878126947084484668),(1798,37783433354953238614933524),(1799,309519165702428369790238531609),(1800,572019281995718697),(1801,1531270608053239813),(1802,572010484828954649),(1803,15237560105068705497138),(1804,508963937799503880),(1805,1286291),(1806,828756900308156444),(1807,3468379745758382276633),(1808,309521886228275893918706802729),(1809,1148541614803312800),(1810,13577312601638340780073),(1811,10330559522982555000857),(1812,234973840395912376422046390803157348393671558875545618),(1813,234973840395912376422046390803157348393671558875545623),(1814,2535603290470878943056946704973884),(1815,468430991934144537),(1816,25692699239097478362071048),(1817,1761473),(1818,1843415),(1819,127006881939618),(1820,107599010100150317097525289),(1821,1085473625417818272),(1822,1008925627771191448),(1823,123159530897560),(1824,435579043897361967706576557386363562229766),(1825,309521885896220999688657412137),(1826,7261734063094273548142895705088070),(1827,2892057),(1828,14056927951404959334448),(1829,314474553079809162984064254000),(1830,9408767325229592871046),(1831,59489240989777104305813159375188410409),(1832,14130714927699797540944),(1833,1010273924621906151859196362818),(1834,1769950940862922756),(1835,13577312605487772336169),(1836,31240779555874797202712214339394358102521114836996),(1837,485941997397844202081923952457252782260228),(1838,1720444884026376243),(1839,10330361346456203501573),(1840,9408852907919050186912),(1841,8892344074404938490016),(1842,8892344072205713907872),(1843,2941239),(1844,33249297426078882578448425),(1845,623990693146779118587936481305),(1846,4169428086951154196500),(1847,1126004372997906579),(1848,32644723786275774760517652),(1849,1532073),(1850,122060220833990),(1851,227053312294950),(1852,3023169),(1853,2292179711696774671144140467994649),(1854,837770694149808189),(1855,1441205211435073567),(1856,1148555360443678815),(1857,1139543212245614718),(1858,7969961829220125237271),(1859,2089153),(1860,13221912710),(1861,11843278096073809510408),(1862,1589806406750830624),(1863,1026939476592181396),(1864,10920981434130827083801),(1865,30527148017367840857464854),(1866,139104999973077),(1867,999917878962077719),(1868,139104060448973),(1869,15495557789980689825824),(1870,2941271),(1871,31132238211056951399620640),(1872,1589788262325731336),(1873,10330613578271906013204),(1874,140204712804530),(1875,1126035161202991282),(1876,28412966863725374375903252),(1877,5172633493308537641615927313563680),(1878,11843318662559813140528),(1879,170158797617887948390144828080598986915846),(1880,1769625),(1881,16980336853),(1882,4685981958109330374697),(1883,2810197),(1884,1616842849465811012),(1885,37782068178780597851987990),(1886,1745049),(1887,15975389300981395390489),(1888,13171484201777543544857),(1889,1540287703718486098),(1890,1876053),(1891,1607835650211070020),(1892,16980590701),(1893,1860043277261791314),(1894,1535775305850306585),(1895,2576170576490284032236265043787782),(1896,3468402264857574424596),(1897,1844845557902167146504),(1898,1892505),(1899,13245334262555582586950),(1900,990910679707459780),(1901,11806353092076257017881),(1902,29319919496391667547873300),(1903,193138594917351635189179219972),(1904,11806488226453558517792),(1905,2576145827663652890332513010057222),(1906,2941257),(1907,1540282755446382662),(1908,1582216129874555527191914881269764),(1909,16980467941),(1910,76776124706047714859458758),(1911,4259615215139057913819942755638923566038368262),(1912,314470926191611300159726944297),(1913,74356907868128918665101461),(1914,1585329197751713824),(1915,16980418772),(1916,15973802150),(1917,33249297426094277889024025),(1918,11806479192865823391789),(1919,4686036004053637890080),(1920,38388006882169102111588374),(1921,14462814860124271362078),(1922,8702000573715711570964129652580434),(1923,12101573075742046683144),(1924,12987070831177568067609),(1925,19647332235236435579551752),(1926,1860056473481756734),(1927,17114341545),(1928,1711436585461702716),(1929,66498742336049359281422377),(1930,1540287703718486038),(1931,16510165145),(1932,14497095849),(1933,31435871794170939534786580),(1934,17114529976),(1935,14295695513),(1936,11806353092076122742801),(1937,3121449),(1938,17114603673),(1939,38388006967746293205024816),(1940,1148541614467629206),(1941,71946574897503527742365602478664392710),(1942,118780098020886115820675078),(1943,16510361769),(1944,14757962764753532796958),(1945,1711436585058664493),(1946,120960709206164),(1947,1892521),(1948,1396183510288941081),(1949,886468435123296017398301769766),(1950,1148555360108077215),(1951,1148555359906701527),(1952,1139548160853123229),(1953,132504104542374),(1954,881516070650823149021578166292),(1955,1711436585059000380),(1956,114860497212369227316109332),(1957,1085496714625130659),(1958,93700237207002643710754857),(1959,777463219196379063835288641562),(1960,105015307264163),(1961,138002401026172),(1962,279807698065160497270849044500),(1963,14020097521897922068509),(1964,135255433986087),(1965,14056563113100126093320),(1966,140204511772879),(1967,105565130080320),(1968,105565130121280),(1969,4685909891718796591129),(1970,13134590746619634556964),(1971,13134644792563942072356),(1972,8412399913481976782872),(1973,8117540287063797284998),(1974,123315045777658493968957506),(1975,14020097521898190544941),(1976,16980590685),(1977,139100973129882),(1978,1026909785482362908),(1979,314474553079809160784839671856),(1980,1720444883154165819),(1981,117660093399126),(1982,117660093489238),(1983,1507386),(1984,101163458895933),(1985,5756068751471416713240),(1986,12349276184),(1987,14020097521898995810349),(1988,37783101313559910164963353),(1989,12886368320),(1990,7084252354570109820987),(1991,37782916823603376439337020),(1992,77078245480485829444559047),(1993,1148555360442638431),(1994,2924887),(1995,75566940505900969258008722),(1996,77078356178969069801488606),(1997,9408979023553634287838),(1998,1085498367113822369),(1999,1720444885033402462),(2000,115465033918153988346789950),(2001,3800484190580992409625),(2002,262473817026211139639362863110),(2003,38386973864503724028182560),(2004,14295572637),(2005,1589822351347335190),(2006,8117409651884117090444),(2007,1585320401456857105),(2008,1585320401322909713),(2009,12544240887016877957145),(2010,572019281996030039),(2011,9076798002144061472947),(2012,139104060285085),(2013,1531279404348096532),(2014,15975348768584749072420),(2015,38386973832974676936507417),(2016,139103993299117),(2017,1603340847884836900),(2018,139650325954686),(2019,139649319411838),(2020,1891547581784653856),(2021,1144042962843959422),(2022,2555821323262962247516906628186118),(2023,56630687637529),(2024,8634089657922559262883),(2025,2023550),(2026,9371702663457995939865),(2027,12101573075742717689924),(2028,139105000054957),(2029,16175161573),(2030,9224430485583491866778),(2031,76473671250628700692717650),(2032,2023593),(2033,1400686560898859058),(2034,36875853451942888619786265),(2035,3122210506860216020749182607884746194761711622),(2036,10367507065323370291225),(2037,628940037776863938931837796478),(2038,106114818744473),(2039,135802639327385),(2040,1769598),(2041,15100879001),(2042,9298244510966569345148),(2043,135255433273383),(2044,1945652901263851588),(2045,71946574897503527742365602480073809945),(2046,74357350594493037107789976),(2047,2287567419519688425480),(2048,115463853326536569940066345),(2049,38387195256958904573607977),(2050,631425591254402086266342809625),(2051,42374254062766728127423316100808777753),(2052,17114816570),(2053,1148553159808393279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd248038a57129d 0xb5c3618bb71222 0x40365e18bcaa00f 0x307a807cedf0909) (w 0xecc71890118176 0x10c6468a0f2027 0x3942328e73129e 0x11f4803811b13fa)) (q (w 0x29d44ce50079c6a 0x338a803c6c3200e 0x1eb474d4ce399ba 0x1bec63c8ef49d37) (w 0x28747e9811b1092 0x19541a983491a72 0x65466a89ad068e 0x28642f682ab0086))) (q (q (w 0x1fc42298df8935b 0x31c79680e51802 0x1e043fd81030202 0x1f940f881ed03d2) (w 0xaac021838d17be 0x3cc80747f18bda 0x146a6fcc0bf018e 0x1ac45ba87250cb2)) (q (w 0x2aac52182ff0d56 0x8643d487ab149e 0x40566468a0ea01f 0x1f14180501783c2) (w 0x32a472a80ff2033 0x3fc07283caa037 0x1ec44008baf07c6 0x10c80b8c930f66)))) (q (q (q (w 0x406c1da81f10bda 0x7b43b687650fea 0x6440c38df9201e 0x28741a987f10302) (w 0x277c47589bf200e 0x17b4155804308fa 0x1fd64d68a071432 0x36624d6cc690335)) (q (w 0x31d2634c63d0c5e 0x25d26fcc51908ca 0x401e289818f0a9e 0x1c2c31184ff15c1) (w 0x403e36e8f4716fe 0x188c80bc50f0e1d 0x3c3678687e0a037 0xd4c508501d94da))) (q (q (w 0x40861708a84a03f 0x1c52811c2e305dd 0x149c38b50258c62 0x1e2e301878aa04f) (w 0x40a637f81250655 0x2b92463c6fd118d 0xb2c1cd502b861a 0x290c5318f48a05b)) (q (w 0x40be18c8b389e93 0x1c8a816c3172059 0x1c6a13fc72704fe 0x142c24747238c62) (w 0x4ee09d826ea063 0x40ce35184250d39 0x3e7281ac4210951 0xecc58d50378522))))) (q (q (q (q (w 0x32b62998cac9637 0x29267dc65d19f5 0x31c6ee40a5817e 0x1bfc47f8b589bbb) (w 0x1bcc38c48ff824a 0xb841774b598c92 0x52c049805ea073 0x3ed44a8405f828e)) (q (w 0x10460b503b929a 0x1c542168716982f 0xf8281fc6ef207b 0x2c5c3fe85b90d0a) (w 0xedc10d87ab0f62 0xf321f0c1e10076 0x185c2dc5041899e 0x17b42f58a0ca087))) (q (q (w 0x99c276837aa08b 0x8f417380091ea2 0x25342ed894aa08f 0x17a450950499292) (w 0x178c506504b8bbe 0x4126824904b1416 0x251c4a2903b1295 0x412e325800ea077)) (q (w 0x153c1e480e51e01 0x25144a7894b11ea 0x18e40074f01928e 0x3d441bd504d8c9a) (w 0xda45b088c702e2 0xb9c02d8059001e 0x413e11e800911fe 0x2522825c6372095)))) (q (q (q (w 0x414634190450bce 0x414e4a382ab1409 0x252a82ad04b04d9 0x25244a689511e4e) (w 0x416637a8ad0a0af 0x2462182bf0215 0xafe32e8f768217 0x24f2620c1f91881)) (q (w 0x2447f805b209e 0x413e072855a9eef 0x99a82dc2e71509 0x8f47bb905d89da) (w 0x2d7c17f505f8012 0x8f47bb826ca0c3 0x9b48268ff4a0c7 0x280466a8948a0cb))) (q (q (w 0x19fa833c90b13d6 0x1fd4488467f850a 0x26744f88c1f01aa 0x41a621681488feb) (w 0xc9c1978b211ea6 0x1fd44a7810b023e 0x418c82682e709da 0x23fc11e8f7720b6)) (q (w 0x8f47bb82670012 0x8f400488ff20ca 0x388c83347f59eee 0x30dc06a8b9508f6) (w 0x2447f800b183e 0xca41a3832f1882 0x2834173823d0df6 0x140c3b887b09ea7)))))) (q (q (q (q (q (w 0x2dbc77182190a92 0x41148338d2b0086 0x26cc07180e513ee 0x1b7450689eb11be) (w 0x355477150659216 0x1c1c1c687250a06 0x1f2453187e1114e 0x419e36e87c7149e)) (q (w 0xbfc18286b120c9 0x307c06a80ed20ce 0xc9c35d840f0222 0x284480f8805127a) (w 0x20404e8f53208e 0xa045068d2d05a6 0xa4c304888f03ce 0x27ac133826d03aa))) (q (q (w 0xb9c00589b311be 0x23fc11e8f7720aa 0x31043fa905b0012 0x3c341c6488fa0be) (w 0x35d2786c15302c2 0x140c72a8e531e46 0x3c3477187650eda 0xaac695843b0cc2)) (q (w 0x1ecc10c4e53804e 0x244c1d980431ff2 0x38346ff4f5381aa 0x212c47e8aab01ca) (w 0xcb42d880d5106a 0x10ec330839f07e6 0x3d4c6958f0d1ca6 0xbfc18286b1004e)))) (q (q (q (w 0x2ec30b82ab0bd2 0x29e41f043f3944e 0x241478680e51802 0x34ac06a83050cc2) (w 0xfcc4d389f3138e 0x185c15585e90b8a 0xf6c7a289f287c3 0x66c3cc832d0cc2)) (q (w 0x66e01280f702a6 0x196c16d84690ecd 0x35428189130302 0xfce05d89c313e6) (w 0x136c7718d5f134d 0x66c1f987271aaa 0x1a3c1c6857d004a 0x8646ba8d690d2e))) (q (q (w 0x1e7c3f088a70e0e 0x290c58b8a630ea6 0x1f2c3e68a4f0f92 0x17a409683e10f8e) (w 0x66e05d86170556 0x10c10c8a9301fd 0xfce3f58eda87c3 0x1eac5218b171e89)) (q (w 0x15f602183b30432 0x7540a681e70335 0x99c04081c1013a 0x1b6c207842d0222) (w 0xdec402893d064e 0x417c173807100de 0x3ddc82d87f5111e 0x1c600488ff047a))))) (q (q (q (q (w 0x99c0ea828105a5 0x8f417380710337 0x1c682f8c411eee 0x17a40f083bd2085) (w 0x122c3ab87b08f33 0x388c48480430432 0x35461b846308f6 0xecc549c0bb0016)) (q (w 0x17a427d850b029a 0x12326aac1e70556 0x35541d98a93163e 0x79c30b82ab0bd2) (w 0x2a4e05d8c3708c6 0x241410f8bad1db5 0x3547118a9313d2 0x307c23d80bb172a))) (q (q (w 0x416c155800b186e 0x2740ea832f06e6 0x223c47f87f504ce 0x1bec1948b611eee) (w 0x2403882e7047a 0x18cc49e834700e3 0x2a4e00488ff001e 0x2c7e0ea8f5103fd)) (q (w 0x42c49e82e71526 0x3ddc11e88c7023e 0x2a4e00488ff001e 0x2c7e11e82e7163d) (w 0x2c926aac0d505e9 0x142c828844f1e92 0x1b0423d8e23128e 0x250c00580bb172a)))) (q (q (q (w 0x2c841798b258d92 0x2c7c13390470526 0x416c3fa82e71526 0x42c49e86fd20aa) (w 0x3ddc11e88c7023e 0x2447f800f0c12 0x6540218bde9527 0x1b0423d8e23140a)) (q (w 0x35448790450d92 0x411c0ff82f3172a 0xd1c37e905b0016 0x3d4482a8a93129a) (w 0x24f41338b210526 0x42c31981d503ce 0x23fc00788c7023e 0xb9c11e8f770012))) (q (q (w 0x8f482e899a9527 0x23fc00786331eee 0x26525efca930012 0x2e5423d8e231a26) (w 0xc4c60f8c3711f6 0xbb44c882e70016 0x1fd44cb904703fe 0x2f7c37e905520b6)) (q (w 0x231c08f810b1526 0x3ddc1338b211ea2 0x23fc00781d5127a 0x13b4173823d0012) (w 0x3ddc11e800904ce 0x13b482e893889db 0x231c08f810b1526 0x8f400488ff001e))))))) (q (q (q (q (q (q (w 0x8f47bb826d1eee 0x7fe14081fe89db 0x3ddc173826703aa 0x415a463c201047a) (w 0xd4c1338293056e 0x47c085893912a2 0x415440283270df6 0x2447f823d1eee)) (q (w 0x2c7c463c8c70fea 0x9b408f9068927b 0x310c590893d0216 0x2411e8f77118e) (w 0x8f47bb905d09da 0x33ec7b2410b8012 0x41544478996918f 0x2447f823d1eee))) (q (q (w 0x1ec249ec10b20be 0x35d41de80370e9a 0x30041f0474d83c2 0x1d943b080570e9a) (w 0x270c47789e313e6 0xd4440286fb1226 0x1c41a38353069e 0x9240e0812d0bd2)) (q (w 0x79c149905b081e 0xbb4189808103aa 0x19140cd8c1f0176 0x99c1738c4120be) (w 0x42c49e9063047a 0x15f202bcf7709da 0x15c4f7890f208a 0x23fc82a905b0c12)))) (q (q (q (w 0x7540f382930012 0x13b449e90630c8a 0xc4c11e8f7704ce 0x307c05d82e705da) (w 0x23ec2f4857c80af 0x2ec02b89911336 0x307c14981e70626 0x417c13381d505da)) (q (w 0x3ddc82d860905ce 0x24f48318645047a 0x1bec592405789da 0x4144606407185ce) (w 0x419c51382ff0d62 0x524038895106a6 0x66c6968081013a 0x19140f380bb129a))) (q (q (w 0x307c1498609085a 0x250c133826d03aa 0x24e449d88b71292 0x42c620905f00ae) (w 0x416c3fa84ed081e 0x23fc11e8f7720aa 0x2b9202bc2e70012 0x299459940718622)) (q (w 0x2b2a1f0c33f1dfa 0xf32276c33f0a16 0x13447f8474d8996 0x23fe29987168ec3) (w 0x2b9249ecabf177d 0x149c0074a938612 0x65477f4b1f8a76 0x2f7e36285ce964b))))) (q (q (q (q (w 0x31ca606c43f0886 0x2dfa61bc4410886 0x310e5c58c4194ca 0x31ce0c785131595) (w 0x301a67dc3191565 0x3f8452b4d13830e 0xa5c15287649bff 0x32f439c4e539016)) (q (w 0x1b4a65ec3470692 0xa945704a1f943e 0x3d466ff89409e1b 0x1f403d8bf306e9) (w 0x1af422084430e6a 0x27947e98f5d0df6 0x142c512884c9ea7 0x110c16286a2944b))) (q (q (w 0xf244e64f65887a 0x10c2c983e30996 0x2edc383890309f6 0x213c4e887fd1132) (w 0x21341d98a2510a6 0x3dde2ef843d0882 0x164c261852d036d 0x10f42208bb709a2)) (q (w 0x400a821c07b00e6 0x410c4e8854f06a6 0x272473a89cd0792 0x1b7421f84411eee) (w 0x3d967a98f65131e 0x167c1e48b311099 0x273430489c91663 0x5bc4814f778d8e)))) (q (q (q (w 0x27340f88f771f9e 0x177c7b286b90d8e 0x2f7c4ec4f658c12 0x36247fa8f651eef) (w 0x277421f84030886 0xc3450f4f659ea2 0x110c35182cf143f 0x80403e8073087a)) (q (w 0x3d967a889dd1eca 0x410e14f833f1885 0x1b4c823c6b917e5 0x410c50f898ea0af) (w 0x1a8c1c882cea0b7 0x1104221873514e2 0xe4603e8073087a 0x25741c8905b13c9))) (q (q (w 0x275412a863f18d2 0x277420184051eca 0xe467a882010c12 0x164a0d9c1b30985) (w 0x1b2c5fb4f518a56 0x3d96531870897ef 0x34926ddc2d71b75 0x10fc22181e703e2)) (q (w 0x153c78a505b8d6a 0x41760f883049e2b 0xbca82fc1970ed9 0xd246bc5063972a) (w 0x419e05782f2a0cb 0x32f2834c5cf13b1 0x32f622083fb0886 0x390a835c3532039)))))) (q (q (q (q (q (w 0x1bec1ba4e43867e 0x110422187351eba 0x1a6a836c07d00f6 0xe444ee843d0886) (w 0x6ce26a81b28723 0x277625e847701d9 0x41b64f28fd320d9 0x12a837ce790d29)) (q (w 0x11044ee507182fa 0x7f24eec43f00f6 0x168c0e7507383a2 0x303660689d8a0eb) (w 0x1c1a83bc3911f6a 0x185c2438b7196e2 0x2be47ae50798766 0x41dc83dc9e51fa6))) (q (q (w 0x6cc4e88cfb139a 0x38547bf507d861a 0x39418f8ed2a0ff 0x3b405682ee9da7) (w 0xb5c76989cd163a 0x3d744bb86bd20b6 0x1ec4f28fd3186e 0x41f44818043061a)) (q (w 0x3b455684c4815b 0x2724650892319ba 0x11041fd86c71cea 0x10fc201807b080a) (w 0xe4483e8903061a 0x2ab483f89cc955b 0x240c18689d1015a 0x3f3c60640ada0fa)))) (q (q (q (w 0x2b45fc89cd155b 0x2b683e8903061a 0xb8c0fe8fcf1a49 0x80421f807d0886) (w 0x2c7648182ed0d72 0x2fe44e684c309aa 0x30dc0d38b1c986f 0x240a0d3cbf9139a)) (q (w 0x2ab60d38313155a 0x1b1c26589dd0975 0x69c1898aad139a 0x27720d3c43f0882) (w 0x110436a84bb0626 0x27924eec6c7087e 0x33541a3873506a6 0x27244ee84cf1206))) (q (q (w 0x10fc22084431cea 0x27761c880ad131e 0x27764ee90771399 0x69c4e880ad20da) (w 0x13443f889c8834f 0x240c0db81870986 0x10cc03d8073176e 0x69c49189a1119a)) (q (w 0xe441fd8403080a 0x2b44c7906d06a6 0x10cc4ee89d08867 0x1c5a219c0ad20da) (w 0x46c4f088d120c6 0x276475a8e110682 0x10cc35c86b50d8a 0x248c836871d06f6))))) (q (q (q (q (w 0xfec056898f034e 0x100c03e807b080a 0x187c725407b8722 0xb8c172882e80fb) (w 0x3b720d3cbf3015b 0xbb21bdc4650a9e 0x7c46454107820e 0x10160578c1e8807)) (q (w 0xbd2219c61f0e11 0xe1a261c0d50616 0x70c18147f18556 0x20be30e870e8387) (w 0xbc203ec2a700f9 0x1ec4a08311015a 0x234603d8940815b 0x2e2c1c38cbd13c9))) (q (q (w 0x23447398b2e9283 0x170424e83c293bb 0x234418886d707f6 0x2b64688fe1015a) (w 0x1b147e9809113b1 0x1e840f243fb8722 0x7c0e280a9000a 0x176c7b385b11512)) (q (w 0x1ec4d088cd0b3e 0xc8c44c884f0492 0x1c2444987d10642 0x2b44ea83910c2e) (w 0x25dc1a486e305ae 0x41a44ee88d11ce6 0x1c244498aab07f6 0x39cc4bb83490dc6)))) (q (q (q (w 0xe4430b843f0886 0x277446880ad13aa 0x27743628940800b 0xe44002895d054e) (w 0x176c15f906c80f7 0x227c3f5807b13b2 0x2b44ea86170e12 0x2574153837f13ba)) (q (w 0x41b2002c391000a 0x1600286dd06fe 0x2daa03dc6171449 0x2a622785e10a16) (w 0x29fc2df805d04dd 0x182430f895d057a 0x133c03d89d50152 0x263c468839100e6))) (q (q (w 0x272436e8c0d000a 0x1b5c21f84411cea 0x144c783170d8e 0x3ed44e6405d91a2) (w 0x1761c88c0d00ba 0x144c7831720f5 0x2bcc4ea407391a2 0x3794411879d169a)) (q (w 0x2fe44e68c0d0722 0x27440d98903062e 0x263c468807300ba 0x331c4e4407b800a) (w 0x1cc02e89d100f6 0x16002898f11a2 0x3f5a02ec6b917d5 0xc4446840738792)))))))) (q (q (q (q (q (q (q (w 0xe32054ccd700f7 0x2a44e640ada0de 0x213458c868c8153 0x3d4c7da83908367) (w 0x153c5c141c58152 0x110c0e28f7683cb 0x3fcc46841c5887e 0x2f3c35785c6857f)) (q (w 0x209c41187cf0f3a 0xf242f083531bca 0xafc48181a7131e 0x27441c88f530cba) (w 0x2b344ec80a9038a 0x13447a8407b80f6 0x7144e8807b1392 0x144f0843d0882))) (q (q (w 0x27f479a89f0800b 0x148c29a892280f7 0x14946cc40a98a72 0x69e4f889310a6e) (w 0x4620e2c2090201 0x18fc50c42bf8f1a 0x27f21c8cd6712d6 0x16d21fdca070996)) (q (w 0x1954756443d9786 0x11062f485b2887f 0x19ba221c3c71579 0x13c4360466f8dfa) (w 0x1e865b88c0889e3 0x16c2466c6f11a81 0x2cec25048d1948e 0x2506325826e9207)))) (q (q (q (w 0x257629386391f95 0x1fa4bbc0051459 0x141b4407f800a 0xace00282b286d3) (w 0xada401c0051005 0x141b742b7800a 0x263e0028b6086df 0x3a4d0c0051641)) (q (w 0x14595400f800a 0x36002800c9393 0x39324e6c0051aed 0x146fb49d1800a) (w 0x6a600281a893ab 0x1fd2266c0050999 0x1482a47f5800a 0x27760028fd093b3))) (q (q (w 0x41324f0c0052095 0x1439b49e5800a 0x223e002888e8e6f 0x15a085c0050215) (w 0x1458f4057800a 0x5de0bb84ba800b 0x2b42512c5491de9 0x12642df4a2d8dde)) (q (w 0x17ac2ee894a8b7f 0x2ab65af821894ff 0x2b822fac5f50c55 0xa9c6f0427784ee) (w 0x2c7614983849633 0x350258fc3ad07cd 0x1cca590c5270c72 0x149c2eb4b2b868e))))) (q (q (q (q (w 0x249259dc7170c72 0x280a5afc9e90a66 0x2b425b0ca01109a 0xcc2604b6b872e) (w 0x142c3d04b71805e 0x266c3188d908f43 0x2f0e3398f3e9707 0x2fae006800f10d5)) (q (w 0x1034006800f074d 0x3c4424c0d8782 0x3c4364c37801a 0x11d427c4c8b801a) (w 0x32f681a859c89f3 0x277400683a91529 0x1b0254ac529098e 0x148c7e54cc788ee))) (q (q (w 0x30342e04cd78a6a 0x30da6bbc6f91a4b 0x89c1334d918a6a 0x3bcc2524df7864a) (w 0x19e633c85d89c97 0x1cba28ec51d1529 0x25744b64a958dde 0x1c5c81e87151266)) (q (w 0x393660685ba92bb 0x395a75ac5271f95 0x39243844e578556 0x3b4e563838e9c93) (w 0x1a72779c3cd1871 0x1cc2050c69b0142 0x18e461b4f3f8dde 0x2c8449a4f5192c6)))) (q (q (q (w 0x3c42e4b21922a 0xa741c34f53801a 0x3443d4f5d869e 0x3f4618d8ab29eef) (w 0x3f5e37c856d0e5d 0x3f8639784b90b9d 0x40d638d864d1981 0x412e0d781a300fd)) (q (w 0x318a826c6fb1cdd 0x13ec2c14c638dee 0x1bdc37c800ea0ab 0x3dde0078f76a0b7) (w 0x48405c50638a6a 0x41a60698d648173 0x38aa5aac0db16a9 0x1fac1c3415982b2))) (q (q (w 0x35e44508d0c9c57 0x1ffc78248a1869a 0x119445288ab1486 0x37e636e8df89e0b) (w 0x401a428c8510b71 0x262803c9f10dba 0x2662a7818f0dba 0x160a836c6f50e29)) (q (w 0x31bc5df506f830a 0x31be1d98b171486 0xe3283bc42b0789 0x41ee3aa8d170532) (w 0x32483ec1d90e81 0x290c5e38c6f0182 0x314446b507f8a1a 0x26aa840c0270056)))))) (q (q (q (q (q (w 0x2aac40e83a11f42 0x42162a78ee6a107 0x421e0bf818b0ea9 0x3eba68bc2a91a2d) (w 0xd046124faf831a 0x21604289ac984b 0x26b2844c3810b05 0x422e1c383890552)) (q (w 0x2492846c6f11915 0x18c475a508f89a6 0x33e61d98cf89d6b 0x30da848c527186d) (w 0x1bc4379871b0a76 0x16d2849cb130c86 0x3b1e2cf83b31d8e 0x1c7e353871f0b91))) (q (q (w 0x1c941aa86631971 0x1aa46cb84c4a12b 0xeac4484d9788c6 0x11b405184b29123) (w 0x3b9677283e288db 0x24926b6c54d1ad9 0x177c71c50978152 0x345c1c750998b3e)) (q (w 0x345e6ef90870712 0x1ca2843cae51109 0x153c4fc509b8caa 0x427e27a847aa13b) (w 0x42864b08fb512d1 0x24ba851c2ab0fd9 0x27ea852c92d1f6a 0x27da853c9f92146)))) (q (q (q (w 0x36fc74f50a9991a 0x2e623b80b89b7f 0x3a7e19682a91ae9 0x40065278aab2001) (w 0x2592855c1ed0f6d 0xef42da50ad8766 0x82472a82fea15f 0x79c2e950b18076)) (q (w 0x39c76f50b38caa 0xbca85ac2ff0602 0x19248364f8b9f16 0x205c35388d0a16f) (w 0x142c782889691a3 0x18c46a050b98a9e 0x1c5c81e87150a4e 0x1dec74f873ca177))) (q (q (w 0x58433480eb0ef2 0x417451482d905b6 0xd4c0f88ba92002 0x2a9a74fc857149e) (w 0x346439250bd85c2 0x43067ac8dbaa17f 0x2e2861c29f1df9 0x370c77150c585d2)) (q (w 0xc4c6aa50c78dba 0x432e81c8e7ca193 0xeaa382c705090d 0xc12866c00f081a) (w 0x1c92867c0270052 0x41c60f4c5398a6 0x29cc507410785c2 0x434e5358768a1a3))))) (q (q (q (q (w 0x24b20c2c18520bd 0xd4c2a7845b1daa 0x37ba76ac4cf124e 0x3dea82fc2ab075e) (w 0xbbc05d80cd06f6 0x35e408d831305c2 0x3dee2f28e9e86f7 0xc4c6b18acd13f2)) (q (w 0x21148678aaf0a9e 0x1fa452790830f5a 0x3c41bd87e10fca 0x2c4c4f7437b831e) (w 0xa7c15586f512be 0x63c6bc838d0236 0xf4c0f085b4a107 0x3ebc2c390b50d4e))) (q (q (w 0x288c5a88fa116ea 0x20745558b17108a 0x1f843f187e9149e 0x32344f585eb2106) (w 0x269c4e389e70a9e 0x3b541a9818f06f6 0xd4c85c437b899e 0xf4e8478931124e)) (q (w 0x121a511c34121a5 0x290c394838d20be 0x1b943738aab0fd6 0x25d441e8849107e) (w 0x153c2328aaf08b6 0x143451189bf13fa 0x401c4f34aaf831e 0xdec1e98353155e)))) (q (q (q (w 0x40e21bdd0c9099e 0x1ba476e811b0176 0x1194189897507a7 0x63c26789450a9e) (w 0x250c48a83530a1a 0x42aa1bdd0c906f6 0x1b9437382ff088e 0x2dd4394857f1bd2)) (q (w 0x2aac52787272002 0x109e21383c2955f 0x204440a8841155d 0x3b5664689969bd3) (w 0x3b76170831305d9 0x25ba7d0c35d12de 0x14347828cf51602 0x264c7d083130a9e))) (q (q (w 0xdec4c8891b099e 0xcf41c3437ba192 0x62c1c64f05853e 0x28fc5024fa18552) (w 0x3844083897ca00f 0x29446dd4107a00e 0x1f3c16a8ba8a0bf 0x2d2c05d886105de)) (q (w 0x17940838a011e36 0x133c4fa835303e2 0x29a478241078626 0x280a534c1df10de) (w 0xc4c4a38107159a 0xb643a0410793d2 0x293c3f590b51a2e 0x224c44f80c90182))))))) (q (q (q (q (q (q (w 0x1da46fc818b02fe 0x281c1a085191446 0x236c4d789cf020e 0x27d44a3835313d2) (w 0xdec4ca8929099e 0x3a3477a4107a192 0x1444767437b8556 0x2abc07482ff04fa)) (q (w 0x28845a88b750e52 0x3ebc555881d149e 0x7c45a54aaf8a9e 0x36462918d909a2f) (w 0x3eda083c4d3020d 0xfe43164df98d72 0x226044858887f3 0xb5435f8c490601))) (q (q (w 0x3a360f090ae9893 0x3122782cc1f0235 0x3ebe1798c498d72 0x17427dbc2e310d9) (w 0x29947ab508383fa 0x1fe485883e2a11f 0x17ac83f83b30f8e 0x3bbc3e182b0a0ff)) (q (w 0x36ea158c08f00d6 0x7c464447c383e2 0x3bbe18982f49913 0x32855c3130dad) (w 0x42be17481211fba 0x22a43e7879d037d 0xd4c32e8729115a 0x28345898964837f)))) (q (q (q (w 0x259c5898a12a163 0x2f460538bd0a173 0x7c42f1871f0121 0x1f2445387cb0f3a) (w 0x149c31885d68e3f 0x434e38b903d0e2a 0x1ba46dd8aa10e4d 0x435e36290aaa1ab)) (q (w 0x24438f8aa91451 0x2ea2554c65d0bc6 0x1c7e38f8aa90d56 0x4a2083c1071d61) (w 0x3b7408d417182e2 0x37a47d384869553 0x417c6bc4de98766 0x29e483f4fa78236))) (q (q (w 0x3e8414c87550eca 0xe227d0c18f071a 0x3aa82fc341211e 0x3b8a83fc46508d2) (w 0x423e39487270dce 0xe343f287fb16f1 0x3b3c39250d9855e 0x1aa41e950db9dc6)) (q (w 0xf4e286818f12ea 0xfe2776c6c51dd9 0xa7c6df43f98826 0xb94171885c9b7f) (w 0x437e1718838a1bb 0x43864b5833512a5 0x35c68618d711309 0x30ea82fc18f20bd))))) (q (q (q (q (w 0x293c55583011d0a 0x21c4226876ca1c7 0x113659f866b0f6e 0x2cfe0c783410711) (w 0x4172872c2e7154d 0x439e5279001188a 0xcba874c4290ca1 0x46a0b8c32902e2)) (q (w 0x3a1439350eba072 0x3cea876c6e90d02 0x2ea279dc5e50792 0x1e7479d50ef96da) (w 0x22ac4548f3b8ffe 0x43ce3d98e9ea1e3 0x6fa7d7ca4f1f5d 0x371c17a41bf8e3e))) (q (q (w 0x6fe1a981be8e3f 0x310a87acddf0f6d 0xe2287bc2ab0c2e 0x175287cc18f067a) (w 0x10e439441f983f2 0x7462950fb8876 0x1ddc19680cb04fa 0x28c07587790ef6)) (q (w 0x9f419640a3a1f6 0x1aa483f87250ef6 0x28e87d80a30912 0xe2a065c0d514f5) (w 0x21e2075cbd7158e 0x221a3bbcae51616 0xc3c3bccae51616 0xe3404785888ef7)))) (q (q (q (w 0x9d41584197832e 0x41ba158c38d0b12 0x28c1804a7b8aa6 0x1dec08340a385fe) (w 0x133c6fc82ec98a7 0xf4c2a4854f10da 0x2c2c1d480cb10c6 0xd4c083831b00e2)) (q (w 0x186c2278c909bf3 0x42944934c918bce 0x41c18d8776a0df 0x121a3bbcc531bf2) (w 0x314e42788151b52 0x3954604801d090d 0x9d405187650d62 0x293c8678b8b032e))) (q (q (w 0x1c9487d889f0fd6 0xd4c36e88931556 0x29ec44c88151b82 0x142c3b4889d108a) (w 0x28e6298898803b 0x36a61a9905f0039 0x1dda6fccc8d13d5 0x306a3bbc10714fa)) (q (w 0x2c2c4424a7d88e2 0x41c1878c1b95ca 0x409450241078eee 0x1ddc81e90908eef) (w 0x293c86047778e2e 0x42468598724a0ff 0xb94852c2e31109 0x2f7e32a8bdea183)))))) (q (q (q (q (q (w 0x211a87ec6251dfd 0xc3c87fcae51616 0x440e18990fea203 0x394c7205105820e) (w 0x42243934e419cfe 0x146a729c6e70a9a 0x1c6228dc6a90dca 0x3dda844c53b0c9a)) (q (w 0x1c5c38a85270c62 0x149c7bb51079e82 0x154c77151098a76 0xa742bc8692a217) (w 0x1a4e77190db211e 0x423e284844b0b11 0x1dda886cc5f0a7d 0x40f488647778dea))) (q (q (w 0x1bd4869510d8e2e 0x443e01b8102a1a7 0x288a333c667100d 0x24a46838a238a32) (w 0x3c367998f0ca223 0x442e392910b0e4d 0x1c62889c6f50e2d 0x44146ed51158c8e)) (q (w 0x394c7718e56a22f 0x22940cb838714f6 0x31bc3f1883f10ea 0x39c430c85e90556) (w 0x22bc47e8ef71216 0x445c05d91051212 0x44660388d729ca7 0x123c15783af21b5)))) (q (q (q (w 0x1fac521838d1dc2 0x20f4424883f1556 0xf4c2a6855317ae 0xc4488c88f3031e) (w 0x445c05d8e5311ea 0x242445788fd1202 0xb8c71b4e53a20a 0xf2c86c511b85e6)) (q (w 0x1fcc1bd854f1972 0x19646758807030a 0xecc7aa86610cba 0xaac27e8509089e) (w 0x2ec646890b0bd2 0x22bc47e8901222e 0x441448483531ca6 0x32e688c8b28830b))) (q (q (w 0x23cc65c818511e9 0x24241a98e530a1a 0x190438d4185a20a 0x441c660853b1ca7) (w 0x190c8368fa69eab 0xd4c0f88dbf11ee 0x36fe7aa88f3031e 0x12ac3f185531f41)) (q (w 0x135c2f58c6f1bd2 0x63c45788fd1202 0x36fc4868adb1212 0x28fc4858f5511e6) (w 0x46a6dfc3531212 0x1f8c38a8d790dea 0x39c42f58c6f0c12 0x2ec2868a3f1216))))) (q (q (q (q (w 0x23cc28683531b7e 0x241a6dfc9091eaa 0x295c1e986c70a9e 0x23cc6df88f50622) (w 0x61448783531eaa 0xe220c2d1051212 0x29cc4b043d3958e 0x37a614f89bc9b7f)) (q (w 0x314e208841318a5 0x2032637c5eb18dd 0x1b9437383450fba 0xac439286e58dd2) (w 0x35bc3e042b194f6 0x39dc40846e78dca 0x1c5c37a8cbe8fbb 0x35be0098ee8997f))) (q (q (w 0xc1273bce551b4d 0x3e860f6821101ea 0x3e9e49a8b131299 0x2d9c08150d99cee) (w 0x1d9486d90d896cf 0x28ec5b35107a1f6 0x1e04422858905c2 0x1f8c3f287e91486)) (q (w 0x28c288bc195071a 0x38c4ba883d0d56 0x28c60ca855314f6 0x9c01280291ffd) (w 0x290c3c08b66a233 0x44762c487e30fca 0x153413a83af220d 0x441e00b89750e4a)))) (q (q (q (w 0x34548588d670b79 0xaac19687db068a 0x25326b3c7030532 0x359c49a8b1317ae) (w 0x6546b1911d14da 0x300c1cf91069acf 0x1d6c5218103091e 0x212441f8a4f1556)) (q (w 0x2d3c0ca8d67107a 0x404417086f5063a 0x290c6014d67a22e 0x29ec4ba883f2163) (w 0xaac4734a7b8aa6 0x22ec7398b13116e 0x391c08151078dea 0x23c0438c10a23f))) (q (q (w 0x404453d91071ace 0x442a53dc195222e 0x25d42a6908f1b82 0xfd41184c118dd2) (w 0x9f43b290d90006 0x359e37482d71b76 0x32dc48a8fb91a81 0x1bcc3788dc1111a)) (q (w 0x30445948d679ace 0x2ec06280c7017e 0x21143928d6b223a 0x1f445558a430f02) (w 0x1f8c3f287e9149e 0x154c2a684390fc2 0x17f2608c6e912ea 0x20342d488a5045e))))))))) (q (q (q (q (q (q (q (q (w 0x1db44d1893b0562 0xaac84786890d16 0x154c2a68439053a 0x16241c686e912ea) (w 0x20cc2239094853b 0x1f1c3e487d3114e 0x154c21c86e921b2 0x2c4c4dd45fd85ae)) (q (w 0x4642fe468992ae 0xa6419687650f1a 0x349c2a9854d0872 0x3e9c3448195071a) (w 0x3d4c2ef85b88bfb 0x425420784110826 0x1f4c58b88a71066 0x1ba465b87c70f92))) (q (q (w 0x1a2e16b85530872 0x1c0c14e86210bf9 0x349c53686e912ea 0x2fc063811b1822) (w 0x3e9e0ca85890176 0xb5c6dd81c90649 0xaac3c689a30232 0x1c9413a8d67065a)) (q (w 0x293c3e88aab1486 0x2ca47d3883d107e 0x10e405d80c7017e 0x1ba44ba85530a9a) (w 0x6546088d27071a 0x5c2474d678236 0x1d6c521829d0206 0x2f2445688a501c2)))) (q (q (q (w 0xaac847893b0562 0x1ba44ba854d0872 0x349c0ca838d14da 0x1f445558d60853b) (w 0xdc081877d149e 0x38408c85fd0563 0x349c2a682d71792 0xe3414c832d0f1a)) (q (w 0x35862a98439032a 0xfd44d9862d1ce1 0x1ba44ba868b07d6 0x4642de82b1032a) (w 0x223416b8bc901c2 0x1e346b086f30de2 0xa643b6832d10ce 0x154c2a684390e06))) (q (q (w 0x349c1c686e912ea 0x36ea158c1951822 0x9d413887251542 0xa7415883eb8f82) (w 0x25d42a984390e06 0x46c608838d0dd2 0x6542c48a7b1ace 0x80422783ea853b)) (q (w 0x154c21c8589053a 0x30441c686e912ea 0xa7653d811b032a 0xac61cf83af1dc5) (w 0xe7c1588cb70f81 0x40c2478275002e 0x2aac3ad8a430e4a 0x20f4424883f149e))))) (q (q (q (q (w 0x153421c8d67053a 0xe3437489750aa6 0x29ec08d81951822 0xe3214ec1952232) (w 0xfae157845517ca 0x1bcc378853b1a81 0x253458986430e36 0x3ec21fac915126a)) (q (w 0xaa41c687e9108a 0x2ec0628b2907ea 0x40a22ac19507d6 0x1fa43c088450112) (w 0x447c0cb40898fca 0xa7422a808916f6 0x13ec4124089832a 0x22422ac0bb053b))) (q (q (w 0x33c41c462d830a 0x1a2e48a893500ae 0x219e02b8e1b0021 0x13ec65f4a7b92d2) (w 0x8bc01c874096f7 0x1f5c08c8103064a 0x1d54456878d0eb6 0x3848858ae1065a)) (q (w 0x24fc16b8bc901c6 0x3b8415588b71276 0x8be3748195071a 0x400182d70461) (w 0x311c6b590db0cb2 0x1e0487d8d4d0e4a 0x1f843f287d11556 0x1ba40ca8b29045e)))) (q (q (q (w 0x1f5c08c8df68003 0x442c19688ad0f1a 0xb5c5e480e301c2 0x24d449d893f027e) (w 0xc7402588b7122a 0x33c1ce40038dd2 0xd4636422f923a 0x1d6c3e781031b76)) (q (w 0x4464117910b115a 0xaac00180710622 0x1c0c1c68ee10526 0x3472001c6e9032a) (w 0x35343928c470cb2 0x2aac521878121f6 0xc3f087e30fca 0x222000c6e90002))) (q (q (w 0x25a2001c185053a 0xa7639286551f3a 0x2c4c6c484f913f5 0x362438d44f98e32) (w 0x152414e84f90de6 0x8246dd429d8e4e 0x22b43ad87cf0206 0xe341498e15053a)) (q (w 0x13e61fa86e9032a 0x1e46968ccb059d 0x33d414e809d037a 0x4e427c87e11556) (w 0x1c0c882804b0376 0x1b9a0dec6e9063a 0x9c43e0429da1f6 0x1f3c4228dbb1ac6)))))) (q (q (q (q (q (w 0xe3414e88ad1156 0xa760ca911914da 0x425419682bf1065 0x43ec392872704fa) (w 0x293c3e88aab1b76 0x38c070829d0fc2 0x8bc16b8bc92232 0xc0de820100e2)) (q (w 0x18b45bd86e90002 0x143427d81950e06 0x61404484fd0a12 0xfc0814003a20a) (w 0xb7408c8dc4837b 0x33ac40387410f1e 0x31c05f84811a9e 0x1f4427e85090a1a))) (q (q (w 0x1c9432c81bd053b 0x1f843f28aab0f02 0x1840ca82af071a 0x186374806300ca) (w 0xaa4031c7811f91 0x4215fc195196a 0x2be47b8462d819e 0xafc1fa83110dcf)) (q (w 0x2dec03088250176 0x22427d850d0006 0x2f5a001c353030a 0x6541c687e9108a) (w 0x253485d89148113 0x39dc3558d7e87eb 0x1a4a3e0d0fb1b4e 0x13ec38c86091abe)))) (q (q (q (w 0x290c88c86f5223a 0x1f8455590fb0fc6 0x1fa4422908f1ada 0x1f943c080fd01c6) (w 0x65488e4693832a 0x1a4a3ebc7e9108a 0x1e04081803f0176 0x654153838d0fca)) (q (w 0x1f5a419cc1f0176 0x1bd414f838d1ee2 0x20cc5a783f5032a 0x1bd41708c1f0176) (w 0x1624228832c9067 0x2fc08c829d0f1a 0x1e046b58d4d21f6 0x1fa44228d6d0fca))) (q (q (w 0x2aac392827d0646 0x8b45278dbb0dd2 0x1f843e882d716ee 0x11460ca83310712) (w 0x40c3c6803f0659 0x9f422880e10232 0xb5c3408dbb0646 0x353487d87d1149e)) (q (w 0x1ba43f08aab0e4a 0x35b43f287811ad6 0xcc41c487e9108a 0x1146419811b032a) (w 0x31428687d721f1 0xc1a984511067 0x394c0074003830a 0x113c5834451800a))))) (q (q (q (q (w 0xd343eb8bd2960f 0xbca5bdc50d018a 0x24a45f2c0571b8e 0x1eb46494c1185c2) (w 0x32fe1c68c6d8fca 0x3b7c1828aed0421 0x31c05f80f901e6 0xcb452789b095db)) (q (w 0xd1420b87db1022 0x1aac35486e90dca 0x369c0f6828e9363 0x22b2147c2130436) (w 0x8ec8414cf59d7e 0x1bc431c8607047e 0x12c293853b186e 0xcb43ed8345063a))) (q (q (w 0x26c439286550cc2 0x236c4d789cf0e06 0x258c8498a05128e 0xe1a11dc6c51252) (w 0x2bb467a823b18da 0x32fc0be81910302 0x280c82989af139e 0x258c8498a05037e)) (q (w 0x1dda11dc9471252 0x273c65b811b1926 0x1eb43f08a4f135e 0x401c50049b18fca) (w 0x32fe10d8c930bd6 0x32fc01e80371361 0x26c61c687e50f5a 0x3946288d0101fd)))) (q (q (q (w 0x33d629d9114997f 0x340623a8eeb186d 0xdc41387cf1ced 0x27d40728cbf18a2) (w 0xf1c85e8cf51a02 0x236c4d789cf1dda 0x1ddc34186f5128e 0x377473b40378d8a)) (q (w 0x32fe3d487ab149e 0xdc50085e91926 0x236c4d789cf0eca 0x146a01bc777128e) (w 0x1c9439486ab0fba 0xc1407b82108a37 0x146c45687cf0f66 0x280c01b81ed0cc2))) (q (q (w 0x2bb43818777037e 0x24a44d881910302 0x273c4d78947053e 0x137c1dd880c806f) (w 0xc8c393848f0eda 0x290c2f78359196e 0x30dc52787d11556 0x149c29d87e10fc6)) (q (w 0xcc440482d709f6 0xdc4be804b0dd2 0x5f40c8818115da 0x26bc4e787031362) (w 0x251c14f892911b6 0xc0c291050476 0x1c41888cde806f 0x24a41a980370477))))))) (q (q (q (q (q (q (w 0x2d0c1c240378006 0xe3228dc33d053e 0x2bfc29f47299686 0x2c4c32186f30e36) (w 0x4b4394829320a6 0x1dde4a380c5030e 0x61c3bb851b12c5 0x37228dc947018a)) (q (w 0xbb4594877785ca 0x1e9a3eec311025a 0x45c0fb855b1052 0xd4c3ee851a822f) (w 0x44140c28003006e 0x15c6b982f28007 0xcfc533403791ee 0xdc47941858dba))) (q (q (w 0x188c6298c3c806f 0xecc05187068a37 0x162428d8ae10c22 0x28e28586dd1ada) (w 0x35ca28dc68b05e5 0x33c441482980ae 0x15c6b98c1e92fb 0xcd447b89b18236)) (q (w 0x7600e8aff867e 0x39f4865882911ed 0x12ac00e4829867e 0x31aa00ed05f11e6) (w 0x23cc00e890715fe 0x76882891120be 0x20a44794aff8006 0xd4c57f48298682)))) (q (q (q (w 0x290c0ca8b6695ff 0x2d0e3f287810fc6 0x31c7d08fb10f81 0x293c55587ad1686) (w 0x16241c687e10fca 0xa643ec4b43832a 0x28c45a1829f0552 0x1c943a086668fb3)) (q (w 0x1f0435582db05b2 0x199e5558a4f1b4e 0x307a5b3c0c7221d 0x1f0261ec05712fa) (w 0x32da3e0c2a90532 0x314e3e3877f16ce 0x25ac6298c6f21a1 0x26fc5a1829f0552))) (q (q (w 0x31be0ca89df11d6 0x1f94333878116cd 0x2da419246678fc2 0xb7c3b9811908fe) (w 0xcb4570878d0b42 0x353208ccb170fa6 0x4342192c35b1542 0x199c76d82990232)) (q (w 0x23ac4df819518a6 0x142416b86e913be 0x4661928b7b12d6 0x1d6c76d8b670f81) (w 0x21245278aab0fd6 0x2dd223fc195107a 0x3efc6408a9f953e 0x34543ec4aa18a9e))))) (q (q (q (q (w 0x199c31f8a6d141e 0x111c63786a512d6 0x2d0c149829f0552 0x16242228d6d13be) (w 0x6544df88eb08fe 0x286415580888fb3 0x4052044c94f0fb2 0x1f943d6821b0bd6)) (q (w 0x253c0218195071a 0x30f408c811a8fb3 0x1f6414f82a912d6 0x23ac4a7847f1ada) (w 0x14344988195137e 0x2bfc4a7808919b6 0x32344b240898006 0x15c7ba82f28233))) (q (q (w 0x11f408c8a731256 0xaa414c80a305c2 0x10e40c2905f1686 0xcd408d89750aa6) (w 0x65488c86dd14ce 0x182434f40a38a16 0x3b6c38386550526 0x2aac3f588990e4a)) (q (w 0x3704408881b102a 0x162422286dd0146 0x24ba051c50b032a 0x417c5a182ab14f6) (w 0x299c19a811b030a 0x142c0ca91190dba 0xaac1f9881a8233 0x28c08c89bb1b82)))) (q (q (q (w 0x290c6e040a38a16 0x142c051883f08fe 0xbda051c1952232 0x146a08cc27104ea) (w 0x61482f83110146 0x299c19a811b05c2 0x15c7ba40a38dba 0xbb2138c92b12ca)) (q (w 0xcd408d82e10146 0x11f457f86dd14ce 0x3dfa051c71d06fe 0xd4c0514275869a) (w 0xbde646890a8147 0x2dec1f9cce31261 0x44144888b010236 0xdfc23e80030146))) (q (q (w 0xd4c044451b8e3a 0x11f4051851b0622 0x36a2044c71d06fe 0xdfc882882918d6) (w 0x3e0453340a38e3a 0x28e36e80a304ea 0x9d610687d71db5 0xdfc38e83530039)) (q (w 0x1044315401d8e06 0x123c2c485f10b5e 0x210415587251b82 0x3b6c5558a431e92) (w 0x1f5c3be877f0f02 0x2ec34582750206 0x153408d82e105e6 0x6144ba83350872)))))) (q (q (q (q (q (w 0xc441a9905f14ce 0x740ca850b0dba 0x368200ec0890146 0x77c47b40a38c7e) (w 0x44147c241859216 0x160a28dc37f0e3a 0x21b426285491ee2 0x11fc06f88830752)) (q (w 0x8bc5e48d032232 0x1afc17282e30176 0xbb417a86b90d7a 0x2dec0ca8353003a) (w 0x146e580851b0236 0x2f5a315c6c714ad 0x142400047d9927a 0x627d806109fa))) (q (q (w 0x20e2030caf11de9 0x1ae417282e314ae 0x61227ec51b05da 0x242a0c2cb13147e) (w 0x244423e8ef70fb2 0xdfc38e9105003a 0x243c05d850d031e 0xb8437a82f3030a)) (q (w 0x23d400e89110112 0x1c7488284fd0622 0x11342c4418586fe 0x2ddc6a687250bf2) (w 0x139442283591752 0x1fa452787d11556 0xb5c1998d790fc2 0x14340c2811b0dd2)))) (q (q (q (w 0x23f44578353031e 0x13f418888f51202 0x6161bf871d220a 0x1fd447b81df05ed) (w 0x11f417082f31ae6 0x740c288f30112 0x441427e831111ea 0x37ea17bc37f0e3a)) (q (w 0x19642a685d9089a 0x79c10382050caa 0x36ec6a687250e4e 0x1f945278aab0ff6) (w 0x240447e88af0fc2 0x26d40df890d0d8a 0x9b2103c6e905ae 0x149c00289e5047e))) (q (q (w 0x23dc78980058286 0x81c1c6880902fa 0x243c155847d1ae6 0x376c08d89111eaa) (w 0x2240c288f305ee 0xc4447a801d06a6 0xdfc38e910509fa 0x1f0400f848e830b)) (q (w 0x1dfc5278aab1486 0x1f5c0818edb0efa 0x25aa103c19504ea 0x30f45368edb049a) (w 0x143428489310cce 0xbcc05d82bf040e 0x35b44ef808905c2 0x6544df88eb08fe))))) (q (q (q (q (w 0xbde00e818506a6 0x80c08187c51b75 0x14243338edb041a 0x11fc6b682bf040e) (w 0x7648684509832a 0xaac4b587411432 0x3b6c6b8819720f6 0x277c4df88eb032a)) (q (w 0x79c6688a14832f 0x2aac6dd8ba90e4a 0x1b1c0cb87e1149e 0x46c19282d70dd2) (w 0x3cb40e38772832f 0xa64154876518a6 0x1c9228dc2d70dd2 0x2aac14e8a890bee))) (q (q (w 0x120428d8edb0fc2 0x142405f80c7032e 0x46c37482d7064a 0x11fc55089fd05ee) (w 0x22447589bf13be 0x6140ca8353003a 0xbde67f877e832f 0x9d41038103073e)) (q (w 0x3dc4103c1952232 0xb8437a82f30176 0x65c0c283530112 0x202415584f884eb) (w 0x81408144f99db6 0x1f9452787811b76 0x6ec09c84f90fc2 0x2ec10384fb1e26)))) (q (q (q (w 0xdfc38e910508fa 0xc441a9801d0112 0x46c5bd8197032a 0x81e0c284fd04ea) (w 0x2d9c22a85fd0b11 0x10e40708baf0a12 0x43547ff847f0f9a 0xaa415586891b76)) (q (w 0x3b6c404820d0406 0x81c17986bd2232 0x65c13a811b0112 0x65427e83530622) (w 0x1e346614197830a 0xa7222ac743089a 0x11542c484811c2e 0x7a410281031a9e))) (q (q (w 0x1c945b38d6d01c2 0xd646dd8ba91aa6 0x2aac3c088450d02 0x1f943f48a4f0fa2) (w 0x446419281970fc2 0x2dec10382f305aa 0x22413a811b0dd2 0x2260c2819506a6)) (q (w 0x123a0cbc19517ad 0x2aac52187250562 0x15340cb883d107e 0x8160ca83eb12ea) (w 0x8146018abf032d 0x24d45188b13129a 0x65e45b88330a1a 0x1f9434987810379)))))))) (q (q (q (q (q (q (w 0xfd434582a7071a 0x1bd417980bb032e 0x744a7819505c2 0x6141a983110112) (w 0x1bcc228419789fa 0x24541fa894d0de2 0x8141988000837b 0x33c41c81bd0f4a)) (q (w 0x1c74882847d0176 0x253c0ca835306fe 0xc9437488b7003a 0x65c08d8b7b122a) (w 0x22427e8311030a 0x22427e83111a96 0x766e38c1e8003 0x1f1c3bf81c50609))) (q (q (w 0x39405c89f48113 0x2f944b140b981be 0xc5039111025a 0xb84882890906a6) (w 0x1c741bf847d0002 0x1f8c7058a00830b 0x430c19f819787c2 0x281c36e8185053e)) (q (w 0x41a9847d0006 0x8c20c2c37f0e3a 0x372405385f909be 0x2ddc1918c3b0e4a) (w 0x1fac340835906b6 0x227c52787d11556 0xb5c19a86dd1126 0x18445398a00837b)))) (q (q (q (w 0x377c6e4905315c2 0x236c4e783871aba 0x71619a8201135e 0x1f440acc1590d01) (w 0x140c0e287e1149e 0x7163b487090a2a 0x224c0de8a4f1b79 0x71616b81c5037b)) (q (w 0x26bc46d89cf12c6 0xd4c888812d0dba 0x46c19a91051212 0x11f40018a07030a) (w 0x816000871d06fe 0x65a0acc2d702b1 0xcd41028d71053e 0x281c36e81850236))) (q (q (w 0x11f400083530006 0x712001c71d06fe 0x273c02b811b066a 0x1b744b189af11b6) (w 0x24241a99111025a 0xdfc38e91050002 0x24248888e1b110a 0x1c741bf8353220a)) (q (w 0x1e0471341858002 0x341c1c681978fca 0xd4c88289091252 0x716000871d06fe) (w 0x71409687f51b8d 0x80437a8b1320a6 0x40c28a0712c6 0x8166738928838b))))) (q (q (q (q (w 0x14789817d0e51 0x4b48498dc720a6 0x2424100811b040a 0xdfc23e8353220a) (w 0x61450389630e3a 0x6160e280bb0002 0x40c28aef1ba5 0x71651a8c42830b)) (q (w 0x41ca102c29f067e 0x17447b9832f051a 0xb8485e8b7d09ea 0x3fdc39242078de6) (w 0x1f845278aab1b76 0x81c08d86e91012 0x16f431a8647186e 0x28fc0df8a030d8a))) (q (q (w 0x8041028a07200e 0x77c500871d06a6 0xe0008003030a 0x1c7a0c2c1910ec9) (w 0x441418880710fba 0x11f40008003128e 0x36ea000c71d06fe 0x1ddc176400383ce)) (q (w 0x81e1d98a00840b 0x8c627084690239 0x9d62cf85df1a15 0xa760ef861b118d) (w 0xf246288e9d0b99 0xc962ee8f1a8563 0x21321f5c5030e15 0x119476143f58e0a)))) (q (q (q (w 0x115628a880a88a3 0x3e1a23fc3411519 0x381c23f44e1867e 0x77c42844f98a32) (w 0x121a27ecf6f0c4a 0x145463841318262 0x13e623284f88a13 0x92e426824b0b69)) (q (w 0x1c4c2cc86f30ae9 0x17f629787128a37 0x1f4c58b824b0641 0x3442125c3b30b3e) (w 0x1440f180390042 0x199e532847e8043 0x1f2344c3411546 0x178c14e407d867e))) (q (q (w 0x389c5d68aa2853b 0x28342cf8e428d27 0x61c5114705a092 0x64401f8c1c8e3f) (w 0x1d0e3c280fc8e53 0x1dde7c090a31efd 0x1e161a090c91259 0x298c23f8d551259)) (q (w 0x1b743c28b8b0fc6 0x2b9470147858556 0x1e14486868905ea 0x3a7a3bbc6dd0eee) (w 0x1eb482e8cb1095a 0x1f9452788572002 0x422a256c3530fc2 0x1e166ef838902ae)))))) (q (q (q (q (q (w 0x293c28c87e11cfa 0x46c86a8dbb021e 0x239c00085771602 0x1e360f8835313b6) (w 0x1b745bf81511c51 0xb7c3f08e7d0f83 0x293c28a85030fa6 0x43c16b81bd0f8e)) (q (w 0x167c580811b1b76 0x239c36e8a0d0e0a 0x1c7c0f889bb13b6 0x1c161a98a130f1a) (w 0x1b7419085f516fd 0x298c3f090c31cfa 0x293c28a85030fa6 0x36ec08782d70f8e))) (q (q (w 0x1c142d58b010236 0x26ec509835303e2 0xbb22fac77713b6 0x2454382ccdd21be) (w 0x2444528a6308fe 0x17d44a6894b06a6 0x6fc50a45f58dba 0x17d43bbc94f1432)) (q (w 0x42c7018c1e8beb 0x46a3ebc92d0f1b 0x140c3eb815982b2 0x1f4453189670e16) (w 0x1f8c30e861f149e 0x1b745c58c430fc2 0xd4c4db89d70556 0x42bc37e800c8faf)))) (q (q (q (w 0x1f7629085310fb3 0x16415986ff0fb1 0x1e3408d482980b6 0x1f5c19f833512ce) (w 0x6fc4868689125a 0x35a23ebc6dd0626 0x17d2419cd53156e 0x140c56f47d78fae)) (q (w 0x39407186630a2a 0x298c82e87250e16 0x1f8c5278aab2002 0x31d2428c6dd0fc2) (w 0x224c527905d01e6 0x231e28184670e16 0x293c800904f20b9 0x1e742f28a28927b))) (q (q (w 0x1c9445688a90f9e 0x1c2c28a8ae10be2 0x231c49e889316fe 0x37240c0876d1076) (w 0x15dc4288ddf0712 0x21461a986dd0002 0x46c085862d183d 0x214419f833512d2)) (q (w 0x243c1a9871f125e 0x26ec4ed88e70626 0x42e2fa87d71426 0x3c4415781811d5d) (w 0x2e2c7ae83890e16 0x1f5e36e8dc306a6 0x46c345c68b183d 0x1f5c463c3351153))))) (q (q (w 0x22943f58a6309c2 0xd4c048871f115a 0x22dc36e831311ea 0x252c4a6893f1276) (w 0x862085c5f50216 0x42c3bb45f58086 0x1dde26a90d68217 0x37d23ebd0c91255)) (q (w 0x298c5bf86090c2e 0x24f615583870fc6 0xd0447b89b111e5 0x24f44d8c33f066a) (w 0x185c2de87d6927b 0x298c23f8b7f0c12 0xaac36e83870fc6 0xfaf)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123153825833025),(1,170435510526011),(2,9335047891933377831061),(6,128657491853459),(7,128657491853475),(8,131952268165232),(14,1008909131740610588),(16,2109620692288900911336410864320517),(27,6899884007866880983064),(35,101166412513432),(36,65288783417701809146478736),(37,66498742336053757865033852),(39,742796666782169733297973993489),(42,212522434585259103273066868442397856799337966311882756),(43,102815948365981),(46,16577470633),(47,8117486221324723634324),(48,1724940786200199200),(49,1265547233580154912),(53,14942214005766452543494),(56,1384611),(57,12101573075742717829188),(61,9298149886439818182740),(62,38388006967750141697073197),(63,95668115996806),(66,1947304454500553425822304320954374),(68,125730572856885498031054870),(72,14093884496544566927422),(74,314468810091802614296410963974),(75,132506520494225),(76,4686035998007800373277),(77,941353489002733713),(80,132507124990097),(81,8892362084402716844189),(82,1531274456545304595),(84,1139539363417989148),(85,1860033377093230611),(86,279807698175818435469571915808),(88,10403119255),(90,107606942186582413404307476),(92,4543722794595658824290705032290327),(101,11342684313),(107,65289853292827638014066824),(117,279803768724115274511912665120),(118,86871620378770),(119,117657945956498),(131,123158188466303),(133,76171182108797300386734145),(134,534845713204154164546376474660),(135,4612149939770904502313),(139,1137468689340286303850910360659114189786423323),(140,4686022467964914491414),(141,1523770),(147,995415926722871430),(152,102761830983068565528354837),(157,8707655931443618734229),(162,6383294111765882896529),(168,792376530320781445275872280607),(172,28685426501315926974669425012399350959106114945052),(178,130869688240410236721250326),(183,14295646361),(184,75565907348601459046580370),(187,609131789255712101704511185042),(193,1261061224058265608),(194,970568567251504534098876243974),(203,11843192537026738233369),(204,1582186419313723367543556622385158),(205,4868253727655068799777709921271948),(206,1947304459941199242945950717706246),(211,9298212976966775767068),(212,869290396399935622),(217,279807698323500495343643697232),(221,1008911880453062808),(222,4248464844533249168241334703872585519914491910),(223,572019281995767849),(225,1396143374758862870),(226,8449180811635489996848),(231,124825206662251983023669283),(242,11474446824332170084374),(251,10847144907794660253730),(252,1108012515215089827),(254,95668787273890),(255,126455716839591),(258,954864286542528661),(259,1026943866785931333),(270,869289847181066376),(271,10330613566178083414036),(273,101166882300039),(279,89070441619484),(280,10404346509174138716187),(285,123156644995168),(290,128654404575399),(291,128655344099495),(293,567611260860686721980350311699085496041517),(298,9335119983066211024996),(312,8412557552662201335836),(314,13134568225872583958569),(315,17614096554156082120569493596040986630),(319,1720444884831944751),(325,131403183644834),(327,28319894875146052523283197565211249944071181041668),(334,38387564200851424833544233),(344,33249297426088229970690070),(345,75564763609927145485369478),(347,1085464828586475654),(351,29318849481630058291560465),(355,1085498365838729361),(360,8855234388183685071007),(367,15385134050510079746067),(379,1265562078530797588),(387,1396185707432951830),(399,1507349),(402,3800484190580992426004),(403,104466155389082),(406,14794640053176776130566),(421,1585320401322631191),(426,14093884496543895527471),(427,21103644591356310488466182758950109190),(428,170428262113321),(429,170428261982233),(436,869299743993495686),(438,1148555359436677295),(439,1148524020670529670),(443,139650863194298),(444,1926992330709070757955680296026116),(445,34155733495837677100277792),(446,139650796044433),(456,8744788083430233243692),(459,16980598910),(462,10872832067),(465,767547912445664095210085416964),(467,108312768168070),(468,13355991186),(469,116009349562502),(476,65305546110558776927524043133746167844),(479,11953940565911115702276),(481,14228750533),(482,15302492357),(485,179227241136199),(486,1753287),(487,1884359),(488,1769671),(489,1589806406750928928),(496,38388006913682204338290733),(501,14020088513048997437500),(505,138550814146588),(506,7221379655909441076658795851579453),(508,2515296122368746757361809918279724),(509,1135026411431264342),(510,112710814679174),(513,13208440776058035019817),(514,12550627475),(515,120407396073606),(516,129203489095814),(518,128657491853447),(523,1531270608053706772),(529,16980254925),(531,14832795845),(537,14020088513050473627693),(542,10957834409676634619940),(543,11843886117762129264688),(544,107598567396306946577735716),(545,9076770979996406825031),(550,151102985252886795056965713345359145844742),(552,1540287703718486101),(554,973058653721300481107919749186),(555,12396716473473078755344),(557,463922444504645673),(559,123159329734800),(560,131955422757008),(566,1540278906014310419),(572,137455464046739),(573,981902380739747986),(575,14020088513048594620445),(577,12987070831177568526368),(578,31434358922440823179231240),(598,436943662730543717582576790924813324713990),(606,999917878962077846),(609,12953297049),(614,77077655090088882574966870),(624,14020097521898995851309),(625,837764099160416317),(626,124826276785104381853261853),(630,309517654397525855717827125280),(632,1108008118578200754),(636,37783433260371048229511197),(638,314474552747727215267796066345),(640,12987079838376621506589),(643,1711436583984922653),(644,172884213733441533455185132102503672971270),(653,5152358508322328073107571115032734),(654,74357571995958167096451285),(672,1135030266232471708),(674,1135036313546424476),(675,1148553161084821670),(677,2150175607069896720337866078683142),(683,8032096675049588280127517135863814),(685,12913153249393756520478),(686,12913288357932669026334),(687,12913288357932668993566),(688,12913288357382577635358),(695,1540278906014556182),(696,1008928926708973726),(697,1144037465621479582),(698,1144036915530088606),(702,2190757759251064872840724094328852),(717,13577880060690558484528),(735,1062975420973654229),(747,1053962173800874068),(762,10920940892388331929625),(766,1139548160517742797),(770,1144045712696983726),(773,31058169933765299298639091808047630361364256571396),(784,2056340),(789,1761449),(790,1080952981548081264),(813,153826074712310752356334116195437035700228),(819,11843372712350867529757),(821,13503521126143666995246),(822,1013428677710069917),(823,1085496718316232877),(827,9408965512754818957487),(828,9408947492308324499622),(829,1711436585125773363),(830,1080995317913796782),(831,1144046262788374705),(832,170432825614358),(836,309521886228190317278174355481),(837,842265492248133660),(841,34155290643372768688840729),(857,1927607717301207090),(882,2576173065970851905684681366274076),(883,16980050013),(885,1924881752448672614255098183005977527084704378400391954438),(886,562999986905186364),(898,101166345330728),(911,38388006841624610300207129),(912,38387564173810035390095380),(913,139104396075228),(916,2398346971949840908305),(922,140203706269886),(923,869292046204256390),(925,14352044320389790793794),(926,14499438098204019703812),(927,1058443780578132131),(928,14647012050793696116740),(929,1715889051892105236),(930,14794766178158820032578),(931,12618969113984703643673),(932,15089733908562725355524),(933,2150158270771006118235230364327970),(934,15101272263),(935,139105066270805),(936,2892119),(937,3481897),(938,14610172612439680614406),(939,3514709),(940,14351918195407746891782),(941,3547417),(942,1860034479020982297),(944,15101239422),(945,129660245848911147956273160),(946,14462598659850004201478),(947,129660319644891343849947155),(948,1711437685778513980),(949,31435871794161591941177379),(950,15089787958356128956422),(951,127243058301481241373081635),(952,129661795582611912733114394),(953,1878068121400131634),(954,1896082519909613618),(955,15503990937),(956,116560581828692),(957,116559575195732),(960,3449113),(962,3568292111159958510854785162214837159291191302),(963,14020088513050473963580),(964,3219739),(965,1067482317055287474),(966,8486344542155004755996),(967,3350811),(968,3416349),(969,3547421),(970,1945622115810689074),(971,51676294157459449485213293235885252628),(972,107599010140682712871411717),(973,3481929),(974,3481959),(975,3481969),(976,37783433354953238615048212),(977,3252519),(978,2576145813759899083544367745695769),(982,3449129),(983,1062962223612510365),(985,3547433),(987,277332120402588647808542720046),(989,3416365),(990,3481901),(991,3547437),(992,19084351104842115153379502448199372888566279106744968823406610),(993,1396185710385913897),(994,2547993),(996,3449143),(999,3547447),(1000,3383611),(1001,3416379),(1003,3103523143911785271413280508182569),(1004,8043699253277296402579),(1006,8302030231502895423635),(1007,10872832007),(1013,3547457),(1014,38387564200831634429665328),(1015,3252549),(1016,11806425149670295044137),(1017,3252551),(1018,842268249014116476),(1021,3449161),(1022,3514697),(1023,3514711),(1025,1085473624947933318),(1026,1126004372998037667),(1027,14610298737421724516418),(1028,11806208975238712369193),(1029,14499618272979467206722),(1030,15053020595190753755202),(1033,2793753),(1034,3449173),(1036,37782916742528135302717465),(1038,3383639),(1040,29319919527919615060738073),(1042,16980344980),(1044,3793251354828830221730260119036038),(1045,10872832079),(1046,7971828805501675551770195547144212),(1047,14020088508101262155836),(1049,4686022496006152249392),(1051,94568872820780),(1052,92369849565224),(1057,2892105),(1058,3514721),(1059,139648849559678),(1062,1603340847884836949),(1063,3449189),(1064,172884213672569541309197736343917312548870),(1067,3383655),(1069,3449191),(1070,125355198398564),(1073,89070912028700),(1074,1720444884832075835),(1075,1080966726517235824),(1076,1761493),(1077,126454710026342),(1078,117658617004118),(1079,13134590742770135441444),(1084,105563989098560),(1085,89070643593240),(1088,302088503152122026567353647124),(1089,138549337931900),(1090,123156175143008),(1091,116559105376340),(1092,3800322045598559969312),(1093,1126002723126517919),(1094,9335119983066211024940),(1095,571984821815220293478453354537),(1096,8117526748223207784582),(1098,1715933586945441824),(1099,14093884498192760496190),(1104,4685909891719199416349),(1105,1139531666232287316),(1108,756636626188566556),(1114,2056408),(1119,106390084249006641368277017),(1120,16510623957),(1123,50779496402600366562410524),(1125,8855464068462991482920),(1126,9335183024663962124328),(1128,12581233460404688822340),(1130,1148524020402372762),(1151,139104999973021),(1153,76473782489603825892761810),(1167,8191327264458147020934),(1169,1053962173263609884),(1179,15385147560759206051860),(1182,376372159949723328969200443416),(1184,1031437026422268044),(1196,4237311747681449916591401668566320081977720838),(1198,9372085537597586505756),(1208,9371954913972779008152),(1209,123709555384477),(1210,38387896215219308503482400),(1211,1013405584475791494),(1214,1134996177076527228),(1221,554626153516774707917492453380),(1223,1148522920890466438),(1232,105015240040582),(1233,415961757322706005379592093700),(1234,140203505017030),(1236,12953469076),(1238,1947304454500553425822304321011718),(1240,684615867199627288),(1242,38387896287259307536670761),(1244,140202431144114),(1246,10920927381589718278152),(1248,1053962173263904832),(1250,129660873038216801711955976),(1252,869292046472691846),(1254,71335257415371104779002013),(1256,1148524019462701190),(1258,9408708773486634729606),(1260,8449590665596907053196),(1262,1053966022695624867),(1264,1067479020399337635),(1266,1139541012483776675),(1295,193),(1296,12618969113984703643670),(1298,1585389671965007904),(1299,170430946590758),(1300,108210298332288151586324521),(1301,2576168106353008928520021565685768),(1302,140204712829085),(1303,837765198806908986),(1304,38386973855481679956926489),(1305,1711436585125773371),(1306,1876077),(1307,2150158270771006118228631549427716),(1308,139104999973083),(1309,1458197),(1310,105565935583377),(1311,16980517093),(1312,16845832340),(1313,3416405),(1314,125908645748885),(1315,3481957),(1316,12961311711839647129479849493827493894),(1317,25942680003081725013854013281011702741382419578886),(1318,2629929),(1319,3383607),(1320,2629943),(1321,255035295425023582961746124832),(1322,2941285),(1323,2015401),(1324,106115624206505),(1325,135254225789081),(1326,8892344075504718184593),(1327,101167016419481),(1328,140202028236953),(1329,3416445),(1330,3121473),(1331,309521885637894506920878243865),(1332,279804977391680472108146958365),(1333,1715907196317302816),(1334,11806353092076257116185),(1335,12349489173),(1336,2089144),(1337,16175112365),(1338,2015425),(1339,12987070831177568092189),(1340,3763523139640452431888),(1341,1080966725443125292),(1342,1139531116745236628),(1343,126455112343653),(1344,170428262039574),(1345,108210298332288151586127894),(1346,14295646365),(1347,12544348967910376710164),(1348,1860053722890649650),(1349,2015385),(1351,37783433309914493360767026),(1352,2089129),(1353,12953395363),(1354,1148557009711120606),(1355,38387453349228757064769584),(1356,1126035161471426738),(1357,12986944727638283100185),(1358,3449175),(1359,1544804497485185075),(1361,96718234826097956214775833),(1362,12987079838376689066016),(1363,1139545959749345458),(1364,1253434),(1365,3383679),(1366,732914306728545102716891111432),(1367,562204958761311084268300692567911022436358),(1368,14430150825),(1369,14429913241),(1370,14295695507),(1372,3121521),(1373,1144046262251462854),(1374,9076770979996407218326),(1375,2892117),(1376,4612172460518827106333),(1377,1860043277731414054),(1378,16510525593),(1379,2892097),(1380,1445708813008863264),(1381,37782916774043986845630496),(1382,1892536),(1383,17114833132),(1384,139104999874717),(1385,99141326133371694966407176),(1386,1855518784765788192),(1387,125908645748947),(1388,972894631593811989),(1389,1892568),(1390,2089176),(1392,2150158270771006118235229424582662),(1393,1720444884831944763),(1394,1507491),(1395,14430150840),(1396,1004422574141300882),(1397,1139545961427255474),(1398,947887850003419409791487543849531981078634512),(1399,1335444),(1401,1876137),(1402,1769641),(1403,7969952807728494854280),(1404,2056376),(1405,1466426),(1406,954858789118541908),(1408,1532088),(1409,139105000005805),(1410,797230050293841964),(1411,4169419077552741523481),(1412,12953264275),(1413,12349284499),(1414,9408839395470833500310),(1415,14130692406402655993924),(1416,14056905430107817787460),(1417,139105000104109),(1418,16980345016),(1419,3416421),(1420,96718234970215894344900633),(1421,4169419077552741654569),(1422,11806713380046446755872),(1423,1477288986652835848),(1424,626469296887594293143093444636),(1425,1531274456680013844),(1426,38388006945224994117353497),(1427,2924885),(1428,1384596),(1429,1148555360443547711),(1430,16980345025),(1431,837762447812599869),(1432,32644834516288612099334182),(1433,14020097521898190503981),(1434,117109935120537),(1435,140204713017564),(1436,15101001881),(1437,626473226486839899643503157332),(1438,1085468676877262984),(1439,11806479210458210877469),(1440,16980418733),(1442,1062952328209211555),(1443,15503769766),(1444,135254225985689),(1445,1612345298226176038),(1446,13208440776058035019863),(1447,1458345),(1448,14093884496543493054526),(1449,138001259675772),(1450,1139529467410686109),(1451,6899884008971761623103),(1452,1139536614571860141),(1453,1144019862763855931),(1454,1148555359034204350),(1455,9335047913369357680668),(1456,107602884474919770533920853),(1457,9298167914030587977789),(1458,9297996750854388424749),(1459,10330559509787811454981),(1461,139102516387966),(1462,1711436584052031539),(1463,1013431976379170966),(1464,1108004270019068039),(1465,1076461477756739720),(1466,1720444882952634419),(1467,94905362591999278646181930),(1468,1477237857080344593),(1471,1711437685778645052),(1472,111225344855152483302383633),(1473,9335119974268373172288),(1474,132506923606212),(1475,38388006967746293205270566),(1476,990912329042010308),(1477,1441221704109490224),(1478,9076811514592278274246),(1479,1085497268340842704),(1480,1139531116543770772),(1481,995382389537726610),(1482,121506639339669),(1483,1139534415078654100),(1484,309521886043776919737882509337),(1485,1333122117302255624),(1486,10920936417926232481828),(1487,1711436585126092860),(1488,940942028867007175288410308644),(1489,1053962173263740972),(1490,563009331411771440),(1491,76773910826512101852577937),(1492,1396172513494843433),(1493,12101573072442370629640),(1494,2629913),(1495,3514649),(1496,1062962223813861533),(1497,89464347790447414392070149),(1498,16980418765),(1499,16510623897),(1500,1261030437799796756),(1501,1531332181376016404),(1502,10330613552983138574356),(1503,1531279404817883156),(1504,1531279404482338836),(1505,9408965510005369086167),(1506,126034354072502719222153236),(1507,12544240887016877957140),(1509,13134590746619500208164),(1510,10957852425724612870180),(1511,1396163717401821209),(1512,17613609697087759711067297850243203076),(1513,11806208975238712238105),(1514,139654486540328),(1515,1585329197751697440),(1516,1393950400484699764411160911033982307449307142),(1517,2695489),(1518,34155733378744086788644889),(1519,15503769711),(1520,257511175503540295367609548808),(1521,31435871632025957303656456),(1523,10330613577173199724569),(1524,15369609357),(1525,1053968771273293926),(1526,257511175429753319072771342344),(1527,1445712109395918889),(1528,1004422576154566802),(1529,1581234),(1530,2056385),(1531,9408852906269715513496),(1532,15101255864),(1533,4612068869479650795545),(1534,1531274456545517588),(1535,15369535597),(1536,193138595101796555179694358532),(1537,1531291499445788692),(1538,1445703313302896665),(1539,26296534923596183248306201),(1540,12544348973407935283220),(1541,255045572327589054522597621764),(1542,1053968221517553861),(1543,32644834507279763577151508),(1544,1008909132478808092),(1545,972894629849628806),(1546,1728660),(1547,12101532540045724295185),(1548,1769665),(1549,123157651595360),(1550,19647258394216945212899336),(1551,1532052),(1552,26296534932603932393078809),(1553,12953395348),(1554,14020088513049399926813),(1555,1711436584387567645),(1556,1950094376940568608),(1557,15503917240),(1558,2941225),(1559,9335119974268373672000),(1560,1400637077976170504),(1561,869299194036592809),(1562,31435539689724468865318980),(1563,1053965472738410592),(1564,140203907670214),(1565,1720444885033271358),(1567,1540284404982276166),(1568,1445725307763785788),(1569,4686036004053637890096),(1570,9076770979996205047831),(1571,1720444884227678255),(1572,11437981243578883924030),(1573,140203907670182),(1574,13577312604388730871856),(1575,1080989263283986477),(1576,1540278907021344790),(1578,15385147558010427047996),(1579,99140625102983328589750280),(1580,8892402623396231487629),(1581,3984960646211441106985),(1582,2048768509300306193827614299308036),(1583,995415926924337330),(1584,1711498158918287452),(1585,1148553160682168510),(1586,132506990280815),(1587,132506520682669),(1588,9298244510967307911292),(1589,4686035998007800537148),(1590,11843318628470455828505),(1592,2576128491667288936085706539925510),(1593,37782916796561984982482973),(1594,37783433282889047305846804),(1595,1148553159742546110),(1596,9408965512754617630815),(1597,1058471818326024355),(1598,10920940922624901677064),(1599,12101519022649772417032),(1600,1540282755446382617),(1601,9408852908468806017184),(1602,114860497212360430753120276),(1603,1139531664889217068),(1604,13208364209916567396393),(1605,1053962173935091798),(1606,1876180),(1607,16576725078),(1608,13577312600539970150445),(1609,10920981424784978247705),(1610,135254963388480),(1611,10920940890739064463368),(1612,131953811390528),(1613,10957874945921974403120),(1614,111225344855152482161369129),(1615,124825649627337670324174870),(1616,4169401056554209484825),(1617,2251540604600547894077766844416004),(1618,14130777986340447813677),(1619,4685738720845612875784),(1620,193138594917351632440735694852),(1621,106179065807071620372715647736749119029252),(1622,1139534411319984213),(1623,20771662138204163540983986758116253702),(1624,13208337187768912887849),(1625,12101573072442370629657),(1626,10330613552982870097937),(1627,6287861437478485036451390524882948),(1628,11342684184),(1629,137451705688218),(1630,68010194893609954538946708),(1631,4382500704245182201253621463317937882566623238),(1632,1139548708125474840),(1634,1507475),(1635,1126035161202704531),(1636,137455463973027),(1637,139104395952301),(1638,34155733455305280319725593),(1639,16980345051),(1641,1393944954803470532306562123364968728857985028),(1642,34155733455305280453943321),(1643,9372085528807870210174),(1644,5152326288631123639267378678013977),(1645,5111761468819357388612169588088857),(1646,12349317267),(1648,131953744650352),(1649,138550814417020),(1650,34156139369251541724037128),(1652,13577880128860883583024),(1653,123314344747336099095494722),(1654,13134550210374361849892),(1655,4685968447862754517079),(1656,9372054006909886062790),(1657,14093884491596093177915),(1658,1139548160047816861),(1659,12544222866021097381913),(1660,12654930360857413599273),(1661,14429986969),(1662,15385071003414905503780),(1666,1932097572764876832),(1667,1008892082800304153),(1668,9372031485612945875149),(1669,107598382910851810972770345),(1670,14093884482798926438459),(1671,1265567026803023892),(1673,26296534923596183248281625),(1674,3726679198785180246041),(1675,1612345298226176041),(1676,135255433986159),(1677,1022612829910598193043928178770),(1678,3791507817615253956627998588333557120564887568),(1679,1080992568060772464),(1680,9335183036760603590768),(1681,977386678698819648),(1682,128658230165717),(1683,11806488200064876650521),(1684,139103993372892),(1685,314473646385444452012183240752),(1686,1080969475564830879),(1687,9224362949183414198299),(1688,1720444880603570199),(1689,111225861386506195044180016),(1690,1531277205727518740),(1691,1261030437799796758),(1692,1072087508416955247032837283848),(1693,14093884496544566927454),(1694,13577312604388260708393),(1695,14093884491596093202491),(1696,1053962173263708200),(1697,841864817138261532684948054036),(1698,12349407272),(1699,14130701413602044952646),(1700,1212563),(1703,227057338966075),(1704,1769687),(1707,1531276106215890964),(1708,10330604558978157584404),(1709,16510542037),(1710,11806208974139200626713),(1711,186922681524244),(1713,193520556695584),(1714,9224480020230516654214),(1717,153933775577095),(1719,1582216129874555527191914881294342),(1720,792357794332039885884364267561),(1721,89070979162136),(1722,10920940892388331929605),(1723,1148555909394112725),(1724,11806353092076257107997),(1725,10330469437794794242065),(1726,13134568226422339739683),(1728,864785694038827049),(1729,1148555360443678783),(1730,9335119940178143903772),(1731,1139541013222342768),(1732,1139541012483776624),(1733,89070979162196),(1734,8892344075504718553248),(1735,129755257798720),(1736,9335106466769972928608),(1737,1139548708125802560),(1738,1139548160853319900),(1739,945860546884928576610397478974),(1740,1135035763589218428),(1741,10920940892388331905032),(1742,89464348029139843910148101),(1743,129757741744332),(1745,1135039612617457708),(1746,980472087565787576298069237766),(1747,6287740115727709995855576563843076),(1749,65968943141580608305769767914208116742),(1750,9335183033460055146536),(1751,9335183037309419585576),(1752,6346436628220253446184),(1753,1139536614571442216),(1754,564532698138107373520033136656),(1755,425883413369146834369548369936),(1756,801736952550572195),(1757,170432825614374),(1759,1085493418639671340),(1760,186923151433795),(1761,14020088513050473832525),(1763,1008895386972848156),(1764,11806208974137992618001),(1765,554629177676250378731163729936),(1766,594245072691046850945888796688),(1767,628911625031406149845175746576),(1768,1531274456948449348),(1770,17047117950),(1771,1396172513494917161),(1772,98417163567128),(1773,10201759768),(1774,126034354072502717410123781),(1775,11806488200064943906857),(1776,11806353092076122800153),(1777,96717644530287597777657881),(1778,1540287703248707609),(1779,386269332112014665571836854288),(1780,10920927390935567114248),(1781,1148553161084854494),(1782,886468435123296013548869959702),(1783,277332120402588647808542720049),(1784,1711436583582261277),(1785,140202028310681),(1788,14227898452),(1790,105014636109986),(1791,169),(1792,1876037),(1794,2535603290470620526492733315293209),(1796,1711493760871776316),(1798,37783433354953238614933524),(1799,309519165702428369790238531609),(1800,572019281995718697),(1801,1531270608053239813),(1802,572010484828954649),(1804,508963937799503880),(1805,1286291),(1806,828756900308156444),(1807,3468379745758382276633),(1808,309521886228275893918706802729),(1809,1148541614803312800),(1810,13577312601638340780073),(1811,10330559522982555000857),(1812,234973840395912376422046390803157348393671558875545618),(1813,1950094376940568624),(1814,2535603290470878943056946704973884),(1815,468430991934144537),(1816,25692699239097478362071048),(1817,1761473),(1818,1843415),(1819,127006881939618),(1820,107599010100150317097525289),(1821,1085473625417818272),(1822,1008925627771191448),(1823,123159530897560),(1824,435579043897361967706576557386363562205190),(1826,7261734063094273548142895705088070),(1827,2892057),(1828,309521886228302930912586727472),(1829,609131789255725619103550439576),(1830,1062978170289602773),(1831,59489240989777104305813159375188410409),(1832,14130714927699797540944),(1834,1769950940862922756),(1835,13577312605487772475433),(1836,31240779555874797202712214339394358102521114836996),(1837,485941997397844202081923952457252782260228),(1838,1720444884026376243),(1839,10330361346456203501573),(1840,9408852907919050186912),(1841,8892344074404938490016),(1842,8892344072205713907872),(1843,2941239),(1844,33249297426078882578448425),(1845,623990693146779118587936481305),(1846,4169428086951154196500),(1847,1126004372997906579),(1849,1532073),(1850,122060220833990),(1851,65304613033049719966354836219492352004),(1852,3023169),(1853,2292179711696774671144140467994649),(1855,1441205211435073567),(1856,1148555360443678815),(1857,1139543212245614718),(1858,7969961829220125237271),(1859,2089153),(1860,13221912710),(1861,11843278096073809510408),(1862,107598235323386772274356229),(1863,1026939476592181396),(1864,10920981434130827083801),(1865,30527148017367840857464854),(1866,139104999973077),(1867,999917878962077719),(1868,139104060448973),(1869,10957658747848140128288),(1872,1589788262325731336),(1873,10330613578271906013204),(1874,140204712804530),(1875,1126035161202991282),(1876,28412966863725374375903252),(1877,5172633493308537641615927313563680),(1878,11843318662559813140528),(1880,1769625),(1881,16980336853),(1882,628950013407461923093472321662),(1883,2810197),(1884,1616842849465811012),(1885,37782068178780597851987990),(1886,1745049),(1887,15975389300981395390489),(1888,13171484201777543544857),(1890,1876053),(1891,31435871794173688314216484),(1892,16980590701),(1893,1860043277261791314),(1894,1535775305850306585),(1895,2576170576490284032236265043787782),(1896,3468402264857574424596),(1897,1589806406616612896),(1898,116561118265408),(1899,13245334262555582586950),(1900,990910679707459780),(1901,11806353092076257017881),(1902,1532057),(1903,193138594917351635189179219972),(1905,2576145827663652890332513010057222),(1906,1616849445528829960),(1907,1540282755446382662),(1908,1582216129874555527191914881269764),(1909,16980467941),(1910,9372085532107076313286),(1911,1253524),(1912,314470926191611300159726944297),(1913,140203907670230),(1914,1585329197751713824),(1915,16980418772),(1916,15973802150),(1917,33249297426094277889024025),(1918,11806479192865823391789),(1919,4686036004053637890080),(1920,5111736740246034083332251198144552),(1921,14462814860124271362078),(1922,1212474),(1923,12101573075742046683144),(1924,12987070831177568067609),(1925,19647332235236435579551752),(1926,34712057805698466077407168145950454178217357197318),(1927,17114341545),(1928,1711436585461702716),(1929,66498742336049359281422377),(1930,12618144960201368461334),(1931,16510165145),(1932,14497095849),(1934,17114529976),(1935,14295695513),(1936,11806353092076122742801),(1937,3121449),(1938,17114603673),(1939,38388006967746293205024816),(1940,1148541614467629206),(1941,71946574897503527742365602478664392710),(1942,118780098020886115820675078),(1943,16510361769),(1944,14757962764753532796958),(1945,1711436585058664493),(1946,120960709206164),(1947,1892521),(1948,1396183510288941081),(1949,129672974350054076610584614),(1950,1148555360108077215),(1951,1148557009711120574),(1952,1139548160853123229),(1953,132504104542374),(1954,881516070650823149021578166292),(1955,1711436585059000380),(1956,15385147566806989971476),(1957,1085496714625130659),(1958,93700237207002643710754857),(1959,777463219196379063835288641562),(1960,76473302856242410617045036),(1961,1053967671761666148),(1962,1139543207413219352),(1963,14020097521897922068509),(1964,135255433986087),(1965,14056563113100126093320),(1967,105565130080320),(1968,105565130121280),(1969,4685909891718796591129),(1970,1878069772278399036),(1971,13134644792563942072356),(1972,8412399913481976782872),(1973,8117540287063797284998),(1974,123315045777658493968957506),(1975,14020097521898190544941),(1976,16980590685),(1977,139100973129882),(1978,1026909785482362908),(1979,1053962173263577112),(1980,1720444883154165819),(1981,562195654165355444835430335579779823239174),(1982,117660093489238),(1983,1507386),(1984,101163458895933),(1985,5756068751471416713240),(1988,37783101313559910164963353),(1989,12886114368),(1990,7084252354570109820987),(1991,37782916823603376439337020),(1992,77078245480485829444559047),(1993,1148555360442638431),(1994,2924887),(1995,75566940505900969258008722),(1996,77078356178969069801488606),(1997,9408979023553634287838),(1999,1720444885033402462),(2001,3800484190580992409625),(2002,262473817026211139639362863110),(2004,14295572637),(2005,1589822351347335190),(2006,8117409651884117090444),(2007,15238010522763051302974),(2008,1585320401322909713),(2009,12544240887016877957145),(2010,572019281996030039),(2011,117659757854806),(2013,1531279404348096532),(2014,15975348768584749072420),(2016,139103993299117),(2017,1603340847884836900),(2018,139650325954686),(2019,139649319411838),(2021,1144042962843959422),(2022,2555821323262962247516906628186118),(2023,56630687637529),(2024,14429790361),(2025,2023550),(2026,9371702663457995939865),(2027,1148553160883396823),(2028,139105000054957),(2029,16175161573),(2030,9224430485583491866778),(2031,76473671250628700692717650),(2032,77078245480485830384099543),(2033,1400686560898859058),(2034,36875853451942888619786265),(2035,3122210506860216020749182607884746194761711622),(2036,10367507065323370291225),(2037,628940037776863938931837796478),(2038,106114818744473),(2039,135802639327385),(2040,1769598),(2041,15100879001),(2042,9298244510966569345148),(2044,1945652901263851588),(2045,71946574897503527742365602480073809945),(2046,74357350594493037107789976),(2047,2287567419519688425480),(2048,15237582618667923259433),(2049,38387195256958904573607977),(2050,631425591254402086266342809625),(2052,17114816570),(2053,1148553159808393279),(2054,10957874945921773117476),(2055,4237314471934450431324449309025285611068719110),(2056,1531925),(2057,56521008692137853228072968),(2058,138552693194852),(2059,14020088505352818630716),(2060,154485544861718),(2061,14020088501504527933500),(2062,314474552489441271389002104857),(2063,1144039656389091391),(2064,14295720093),(2065,12349366420),(2066,139105000104171),(2067,139104999923869),(2068,986392784549593245),(2069,1581219),(2070,132504104542368),(2071,15101075609),(2072,12544348973407935168532),(2073,132507124736176),(2074,9335183025761393246232),(2075,8892339554859707916449),(2076,12550865044),(2077,76775645018635407138816040),(2078,16980590797),(2079,17114833101),(2080,14564253849),(2081,4686036004053637767209),(2082,131956697014313),(2083,2023617),(2085,869290396399902854),(2086,1148522371134759059),(2088,125355600781417),(2089,8855446054062535483441),(2090,1585388571379613728),(2091,1581240),(2092,139102516633757),(2093,140204578537635),(2094,1396172513494769686),(2095,4686035998006323953693),(2096,11437783059903021563954),(2097,76473192162267170082062360),(2098,1441205211435065373),(2099,11946647699),(2100,75566940483363176556175494),(2101,38388006895683748948836377),(2102,16980476091),(2103,72544035643007747563986972),(2104,66498742336053757327933473),(2105,95668988608679),(2106,124825317342716425280978979),(2107,15302434957),(2108,37783433377473436244942930),(2110,982954919004692093313122091012),(2111,15238118617399304380475),(2112,188030850342919),(2114,12618144956902162473030),(2115,123157651538016),(2116,1139548158436941981),(2118,9335183024664633507926),(2120,115460939060741693392797735),(2123,9335106465116342353948),(2124,13134644787066249257001),(2125,1720506457818644542),(2126,8486466114052485292127),(2127,963886882651070610),(2128,72543445158030259979558956),(2129,38387564200831634429665321),(2130,123157315993696),(2131,4868347821976689386396483087458345),(2132,117661972070486),(2133,16510550169),(2134,1026915278745280556),(2136,1878068670753316884),(2137,127006881472551),(2138,51509349599439603462513838925725958148),(2139,139103590375597),(2140,9335178527655229964332),(2142,139104731414715),(2143,115461492611721725381394494),(2144,15033852000),(2145,11806479192865823367209),(2146,7932942211147155800211),(2147,517250301749840558460161341250384785702918),(2148,1286297),(2149,828743703685767229),(2150,1053962173733765266),(2151,20804255751),(2153,9335137985368012595284),(2154,572008833883791398),(2158,15302287460),(2160,9297996777242667491372),(2161,8377170021392622209718424800051250),(2162,1139545959749345443),(2163,8377244298097395597152883340460073),(2164,8855504637150434468012),(2165,12349243450),(2166,7748648056709222342689555539804219),(2167,940928126220059082455077322793),(2168,14130669882906021011494),(2169,4828673503055637359210086632851275110666141702),(2170,3568292113818739090314101131651704618240933929),(2171,38388006967745191277461545),(2172,11806353092076256993309),(2173,210015244378174),(2174,38388006913682204204048416),(2175,139650326012030),(2176,139649319379070),(2177,17046904958),(2178,139653010686105),(2180,9335106465116410019864),(2182,626473226007224546031413117084),(2185,16980345019),(2189,127006881939604)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x288e09087dd028d 0x24f43eb83351551 0x1ddc00047d786a6 0x42c3eb88f5151b) (w 0x20ce2f688328faf 0x307a550c74d1575 0x24ac554c0571eea 0x16f44d9896502b2)) (q (w 0x1c2c30486170a06 0x298c2708dc316fe 0x1f843f18a4f0fa2 0x1b7434482ab070e) (w 0x13868068e9082b3 0x6040c88e770ec9 0x1fac3d9838d1b3a 0x2ade449889f149e))) (q (q (w 0x1d0407082db0601 0x293c58b87991afa 0x2b7e2f487e10fc6 0xe340c081910ed9) (w 0x140c403880d15be 0x22ec55b8dc30e0e 0x2bc62f482ab12ae 0x2bfe1cf83a50b61)) (q (w 0x10c10c8029156e 0x227c44c87b3109e 0x201a55bc5e90556 0x140c6e1865915be) (w 0x34ac3308ab70e0e 0x433c15585e90dba 0x1f8c5278b1715fe 0x307a56fc5e90fc2)))) (q (q (q (w 0x1212117c057045e 0x431c01380250052 0x6040c88de7045e 0x1c1c2818adf071a) (w 0x19845788ab71b86 0xaac2f48d2b0cb2 0x2592117c6dd0d12 0x8ba554c92b1552)) (q (w 0x1b743448aa90c2e 0x1f943d685f4845f 0x227c3d985f4956f 0x223c70d83a895bf) (w 0x1c1c2818db71bce 0x6040c88adf1b86 0x17440f38ab7071a 0x195432c86610b9e))) (q (q (w 0x1b7434482ab1a56 0x28d436285ed0b56 0xcfc19a811b045e 0x1f5c085835302b2) (w 0x56636e82ab1066 0xb5c19081c903ed 0x1e9c345811b1b76 0xa9c157818100d6)) (q (w 0x1c941c383890cc2 0x293c3e88aab0fd6 0x232c3848893113e 0x1c7c49f88b70dba) (w 0x1744001811a845f 0x2aac39286550d16 0x310c44982a7149e 0x28d436e86c50e12))))) (q (q (q (q (w 0xd4c38f85c5045e 0x8bc19f88c6845f 0x1f5c0ac83530e3e 0x80c2dc41598216) (w 0x2264527884f1b76 0x1b743848ba51126 0x30ec26f87b6845f 0x2aac1ac83230e4a)) (q (w 0xb5c36e8a4f0fa2 0x1fac3c28c3a855f 0x1a26449889f1556 0x16da3d3ca8d121d) (w 0xef40f0866b0bee 0x1d9473b872510e2 0x293c555884f0eda 0x22640c081910532))) (q (q (w 0x1c2477f8c431126 0x37322dbc3530dba 0x140c6ef8dc91aba 0x6f4157870b0fc2) (w 0x18444b488670236 0x28342db8c4f0c46 0x26ec4ed88e70dba 0x17de1a9871f125e)) (q (w 0x25a40de88670235 0x1b743848c43053e 0x24bc1a989db11ce 0xd4c38f85f7146a) (w 0x219c49745f78b8a 0xcd41a089690236 0x1e9c2fb87d7867e 0x5660858159129a)))) (q (q (q (w 0x78422984490cb5 0x1d2a2fbcbcb0d2e 0x29c2fb86190c36 0x1c9c0f48d3109be) (w 0x1a0419083230e4a 0x1e7c6998dbb06b2 0x293c3e88aab162e 0xe1c3f087e30fce)) (q (w 0x17de16b86e90556 0x196e00087770215 0x1d2e2de8ce90ba1 0x196e0ac865b1221) (w 0x16c43bbc6af1b4d 0x1f8452783b308a6 0x1e9e2f487e3162e 0x1e7c4ef89bf0d2e))) (q (q (w 0xaac2f48d9d0fce 0x369a419c7e50f5a 0xf9c3428453152e 0x1f8452780430766) (w 0x1eb42f48d9d0ff6 0x1a1615583870fca 0xbcc433c97d1261 0x186c3fac96b0fea)) (q (w 0x65c49882e11066 0x7a407083789067 0x36ec34083230e4e 0x46c37482d706b6) (w 0x17a46ce81971066 0x1f4452789bf11d6 0x1f943d687e11556 0xf8a1bcc2ab070e)))))) (q (q (q (q (q (w 0x17b402183c71c02 0x1fec1bc8a0f1576 0x286415583870fca 0x42c4a7865b06a6) (w 0x1fd2085c1590e3a 0xde6170893103be 0xecc7488bc50f55 0x367414747f58bd2)) (q (w 0x1abc1de8da6851f 0xef62f484410b72 0x1c943ed86610659 0x186430d86e5068a) (w 0x1eac5558b17077a 0xc741bc828f0f52 0x17a44ef89bf11d6 0x1d9465f8d9c851f))) (q (q (w 0xa3c08d8359196e 0x17a44ef89bf11d6 0x1d9c26e83b8851f 0x3f9c3b28469014a) (w 0x84c07b81ed1dbe 0x6440c08aed0436 0x17a41558d9d175e 0xb7c2d6848c81ef)) (q (w 0x1d94796873d08d2 0x12c3748c4709f6 0x3dc0ec83790236 0x2c5c3a988a71b3a) (w 0x1f2c3e687c91486 0x6040c8828f0f8e 0x23ac23e817d030e 0x3c415589df137e)))) (q (q (q (w 0x17a4085865b06a6 0x3de0ac8a19129e 0x27f47d780bb1771 0x1c9c5e7854907f6) (w 0x1e0408d86e905ae 0x1f944198a4f1556 0x15dc07b838d0fc2 0x196c1a98a190556)) (q (w 0x40540ac8001129e 0x369207bc47d02b2 0x1354758410b8302 0xaa40ab89ac82b3) (w 0xe246ef84f92006 0x12b41d983c9070e 0x240448589070bbe 0x15dc48688af11fa))) (q (q (w 0x227a147c6dd0002 0xa3a1a2c89321e6 0xd4c0008bf91672 0x22b43e7905c86f3) (w 0x1e144d68c3b02a6 0x377c154834508fe 0x12ac25683870712 0x2404485828f0bbe)) (q (w 0xc4c48688af11fa 0x1b74000857706f2 0xb8401b415386a6 0xcd41a0811b1dba) (w 0x38da01bc153067e 0x8241f3415380ae 0x1e1415490d508ae 0xabc3f087f7070e))))) (q (q (q (q (w 0x1cec407815311f2 0x1a245bf8f470c46 0x171400085770dda 0x23cc48088fd115e) (w 0x17ac1d984fd11ee 0xcd40a9811a851f 0x13f447988f7051e 0x241c2f583b309f2)) (q (w 0x2edc71a890b079a 0x1b1436e80010d06 0xde07b8353006e 0x293c42b8a270b95) (w 0x29cc47b428f8fc2 0x11f46468036855f 0x3143a1847e806f 0x2c5c1fa4345830e))) (q (q (w 0xf241f187f91486 0x21421bcc3b308ca 0x27e44e588d71356 0x85c3d987948773) (w 0x1d040f482d903b2 0x2fc063880718ba 0x16dc71886230c22 0x238c4eb89b701ca)) (q (w 0x10c1d986ed1f9e 0xef61dc84650dba 0x119c234841319a5 0xf9c4268e8d0b6a) (w 0x3fec40088551ff2 0x272c46b89ab0b3e 0xfd61d9804313f2 0x104e496878d12cd)))) (q (q (q (w 0x104c021837907e9 0xcfc19a811b05c2 0xde638f8a7f077a 0xde45058fcf13ed) (w 0xef67728cb086f3 0x1a0c1a98e3506f1 0xde601b80f70002 0xc1451081ed18e1)) (q (w 0x18a430a8a4f103a 0x430c62187290fc2 0x3945398967053e 0xd4c7e788e3136e) (w 0xee60008e350772 0x36fa1face1b10d9 0xd0408d84131f9e 0x38d41dc833f066a))) (q (q (w 0xdc07b83790002 0x155413e87b686f3 0x1c947998629060a 0x298c62180e51442) (w 0x27dc527881d1556 0xf843f087e31366 0xee636e829f2186 0x7a416c8fe30609)) (q (w 0x2fc063874918ba 0x1bb426ece31101a 0x10c1d986230c22 0x24ac23280e50b6e) (w 0x249c4598921123a 0x137227cc71f0dba 0x119407286230c22 0x256c45d89570b6e))))))) (q (q (q (q (q (q (w 0x1bb402186dd12c2 0x43d439244dd8766 0x1fdc4008aab0fd6 0x201c3f983cb07c6) (w 0x26ac2db86230c22 0x10c36e89cb11ae 0x38a227ec3b30dda 0x15643e98773074a)) (q (w 0x387c31187c70872 0x46c16b822f0d02 0x39471880bf02a6 0x1bb426e84fd08ca) (w 0x171436e80430766 0x13e41dc83cd0e3e 0x171423e8c8d06a6 0x1f8428a87c0845f))) (q (q (w 0x1da405f85550fa6 0x329c70f87c7149e 0x46c16b8681037a 0x27dc02180e51552) (w 0x1c7c4e988df1366 0x6f42f5822e837b 0x32342e283530772 0x10c80941bd88fa)) (q (w 0x8be493846501ca 0x3941dcca3b1c61 0x13761d9804308ca 0x1f345d7901101fd) (w 0x13f63a48f6c89f3 0x155631186111bdd 0xcfc26e815312c1 0x54e19a811b05c2)))) (q (q (q (w 0x1f3c45390910609 0x8ba26ec827153a 0xd0408d8aa902a6 0x32340de833f066a) (w 0x1a0c23e8e35079a 0x3dc01b83790002 0x22c2f88508806f 0x1da461d872506aa)) (q (w 0x229c1c3838916fe 0x207c54e87eb14c6 0xd4c36e8de5104e 0xc1416c81f68117) (w 0x1d5452787a3179e 0x3dbc08c82a51126 0x3941a986dd07c2 0x1f2445390be81ef))) (q (q (w 0x3dc345811b0d02 0x13744a48c810ab2 0x22c4a586c5191a 0x38d44a283cd01ca) (w 0x22dc23e83530e3e 0x56447a893f1276 0x22a2045c0010dba 0x22c19f83350682)) (q (w 0x10046844037806e 0x3de149869c8117 0x208cca6f0649 0x35444fe415382b2) (w 0x85a0dec57707f6 0x7de76f8765197e 0xa640fb907d0215 0x6040c88edf090a))))) (q (q (q (q (w 0x7dc7ac8ffe83ef 0xecc71880bf018e 0x323450781f78bd6 0x3f3c0728a150d8a) (w 0x11f402183cd06a6 0x277c4df88eb129e 0x119425581531222 0xde0008037037a)) (q (w 0x3ddc534863911ed 0x40f447f851f11e6 0x54e37a87150e2e 0x23dc299903511fd) (w 0x17dc199833111e6 0x242c1a9815311f2 0x243c45788fd1202 0x444a0a9d0450002))) (q (q (w 0x5640a9422f8a66 0x24320a9c001006e 0x2e8a1bcc90f037e 0x18d428f8923067a) (w 0xfee38a8717207a 0x54e23e8c8d02a5 0x142631c851f1245 0x2e722accaa115b5)) (q (w 0x167c14f81df087a 0x1c6c2978cc0887b 0x3dda2d6c6431626 0x1c5c81e86310a3e) (w 0x1f822dbc6f50e2a 0x1bc16745f7a0fe 0x116433a851b0d4a 0x1be3898cc10b9e)))) (q (q (q (w 0x147c2c68b8f1eed 0x97a037c06f0a5e 0x293c3df90b500a2 0x18242dc884b10aa) (w 0x5f40c5817f00de 0x241c16b85f7070a 0x1b1456d874d0996 0xecc0ef843d121a)) (q (w 0x1c741bf890b0bd6 0xa7c1a9890111fa 0x23cc2d688f7067a 0x54c2db88f91eaa) (w 0xdc51f8001006e 0x11947ef405182a6 0x1ae408c896080df 0x4661898bb717f2))) (q (q (w 0x40f4318851f1ea5 0x1ad40bfc7150e2e 0x1ad45db418b976e 0xecc21e81191626) (w 0x7c400085e50316 0xa7c7648c5a8233 0xe140988bc08317 0x215442987eb0eae)) (q (w 0x77c38a86090b72 0xecc2f5829f067a 0x297c49690b908ca 0xd4c35c86b5191e) (w 0x4645058313176e 0x426a8adb0d06 0xdc0288a3f006e 0x1a143d3405182a6)))))) (q (q (q (q (q (w 0x1fec1f383e30742 0x38643f187e51bba 0xd4c02182ab070e 0x2eb469341198766) (w 0xbdc71341319c4e 0x1c5c49784fb018a 0xe120a9c6f5045e 0x1f946dd80b50406)) (q (w 0x1e045278a43162e 0x314713877d0efe 0x26f205ac353030e 0x223414f81df179a) (w 0x1bc428dc6f30c12 0x24bc29988ff0e36 0x4640a9811b016a 0x4661d980430002))) (q (q (w 0x291c07f8aff1801 0x7b440d88170eb6 0xbcc05d857d091e 0x33940f081d908a6) (w 0x1c5427d860909c2 0xecc37a82e10e2e 0x163602182ab1c32 0x16b6297864d0e35)) (q (w 0x16de37886f31245 0x142638b85090e29 0x17de27185ad0b6e 0x114c5278d4f196d) (w 0x138467287e103c2 0x1c6c0be8609071a 0xccc2fb85330096 0x38642c6811b0dd2)))) (q (q (q (w 0xdc381847d0556 0xd4c02180f10002 0x3f04690458d8766 0x25a429988ff0b5a) (w 0x46c1998331125e 0xecc08c858d02a6 0x27da08cc001006e 0x37c072854916de)) (q (w 0x1aec36d86810e4e 0x23fc5278aab0236 0x24ac3f085332226 0xd4c00086931716) (w 0x18e44b241538556 0x24ac28f833d1ea6 0x8bc38b8715207a 0x1bcc7a9458d8dea))) (q (q (w 0x14cc47f85ad1f82 0xccc198892b12ca 0x28340a9858d0236 0x14400080370232) (w 0x3741794119a08a 0x40f428f8631001a 0xb8411787170e2a 0x2f3c49341538dea)) (q (w 0x1ea456d8a4f0996 0xa7c21e89bd125a 0x16da2c6c5eb0086 0x163448b8b130b5a) (w 0x1c6c391851a8b1b 0x2d42c6853311fe 0x10c34185eb0766 0x3d4a05ac2d7069a))))) (q (q (q (q (w 0x1bc437982551d32 0x46c34180b502fe 0x2d623e80f102a6 0x1c6c39186f31119) (w 0xcc42fb853311fe 0x54c08d80b50666 0xdc34180f108fa 0x2d602881190002)) (q (w 0x46649790a31259 0x147c6c386931245 0x1c5438b903d0c6a 0x367a0bfc6f5045e) (w 0x21aa28dc6490b5a 0x3400782ab0fda 0x1c6c37986471b0e 0x46429988ff1a52))) (q (q (w 0x15640bf811b0262 0x8bc1fd41198e3a 0x191c5d141318dea 0x34a438d86f302ff) (w 0x138c198853311fe 0xfee28d81310236 0x11f41fd8a3f0231 0x401b80b50233)) (q (w 0x419c0b8405180a2 0x194430182e1065e 0x1c5c28f8d40816b 0x1bd483685ad0c72) (w 0x2fe403789448b1b 0x29fc26a83132156 0x13544a48adb1296 0x144000803711ea)))) (q (q (q (w 0x40f428f80b480df 0x8bc2c687150e2e 0x14cc838422f8dea 0x3c438189150f4a) (w 0x1c9c0e481168b1b 0x2ddc1918d3f188e 0x2aac1ad8dbb179e 0x2f4c3f08a4f0fa2)) (q (w 0x15dc23e82d70b1a 0xd34374894d00de 0xdc028822f0236 0x3f046d641178002) (w 0x24d429988ff0b5a 0x45c1998331122a 0x401b822f0236 0x39407e411780a2))) (q (q (w 0x3146a1881b0eb6 0x23fa0e4c3b3030e 0x2512117c5331b5e 0x1bc4a484cb0392) (w 0xdc08b822f122a 0x268a0e4c0510002 0xa9414b81f301c2 0xe141ad8dbb0d02)) (q (w 0x8412587e30f8e 0x61c1a686e90766 0x92e2cf82d7018a 0x163658985ad1199) (w 0x1634199824b1269 0x22044a286c7171a 0xf444a58a7f05ae 0x245406281c915b6)))))))) (q (q (q (q (q (q (q (w 0x46c1d986e9045e 0xdc23e811702a6 0x3c402889490002 0x146c49a406f80de) (w 0x350208bc7ed054e 0x1c5481e851f0c6a 0x252a0e4c6f51b66 0x1c741fd8559022e)) (q (w 0x11f40e4811b129a 0x1bc02880370002 0x601b806f147e 0x2ca201bcc431429) (w 0x1c92028c0710c5a 0x2dfc4498aab06a6 0x1be32e86170dba 0x213208bc1810309))) (q (q (w 0x37fc0004185964e 0x726304884c8003 0x1dfc5218f711645 0x92e321906c845f) (w 0x2512023c311008d 0x2aa44bf451b837e 0x145431187068ab3 0x21601280848b1b)) (q (w 0x16de048859f161d 0x18666ac8d571a39 0x18b60c380c501f9 0xf42143c28720e5) (w 0xb8c54246498e9a 0x198631d8c688cb7 0xe4233ac6431fe9 0x1b2433c43918b56)))) (q (q (q (w 0x1a163648c628cf3 0x3f5a344c6c31e7d 0x14ac6c846af8d96 0x7e636281f88dcb) (w 0x1c5a376c52716b1 0xccc68947138dde 0x14a62948cbc8e3f 0x32223a1c42d1641)) (q (w 0x4164869474d8bbe 0x1da61888ce28ecf 0x2cc23c2c0571fd5 0xe9462e478d8bba) (w 0x20e0418d6e8f47 0xfe23d2c35d21a9 0x42dc09843f9886a 0x10d61b189b48263))) (q (q (w 0x3f820d9c5e10365 0xba405c47a78d9a 0x15f62f5857c8173 0x82226c43b0899) (w 0x17ac7954021876e 0x1f0619f8f0c8f6f 0x3b1a041c0250105 0xa8c14e47db8bba)) (q (w 0x860618020853b 0x38aa14bc2970f81 0x2b9441b47c18556 0x20ce11e81708fdb) (w 0x123a3b8c4670ee1 0x63c07543bb8776 0x3c6b240eb8a1a 0x2de05b909e90a3))))) (q (q (q (q (w 0x119c30548818d82 0x290c58b848b1e8a 0x1fd43bf81d903c2 0x3142f483b31c4e) (w 0x13860ef84e08c17 0x2f3a3facf2d022d 0x223e5278aab1cba 0xe3a454d0190c59)) (q (w 0x231e0c38aa31b62 0x93e426824f0b69 0x1f2465cd7305e9 0x243203ec5e30cba) (w 0x34c43d48cd959a 0x241c2a7845a92fb 0x134448483530992 0x36c17a497f8db2))) (q (q (w 0x23364bf88cc935b 0x23cc58088a111f1 0x132448489071972 0x1b6446688f509a2) (w 0x4412466c001120a 0x233438e837f02b2 0xf8614f83e082b3 0x16e410d83db0d2d)) (q (w 0x1f9c58b87ad0f3e 0x186c0ef87e30fca 0x25fe35c8b34919b 0xf147bb89dd1711) (w 0x5f41498e651e96 0x26d61a983891716 0x2aac4868bdf0e49 0x17ac4da87e1095a)))) (q (q (q (w 0xd0487b890f0c92 0x22bc06d897d11e6 0x134436e890111fa 0xd4c48583e111ee) (w 0x26d6189831111ea 0x23e249ec3531279 0x128c27d8c1f021e 0x26d456d890d182a)) (q (w 0x1344189831111ea 0xcd460f88f8936b 0x23dc14790c293a7 0xf240f885e514e6) (w 0x38d456d8907121a 0x13444da893d121e 0xc4c1a9831111ea 0x36c4e990f6851f))) (q (q (w 0x39fc6ef900e927b 0x22943f58a631e42 0x19bc47c49b5915a 0x293c8738681121a) (w 0x37c3858f771126 0x12fc27d85370a4a 0x132423786c71e6a 0x225c61d89070a92)) (q (w 0x240447e88af136a 0x23cc1f088f70dba 0x243c4e9835320be 0x417c47980db127a) (w 0x1c3a1f0c90906a6 0x1f8c531866f946a 0xd042898b3f127b 0xc4c1a980db11e6)))))) (q (q (q (q (q (w 0x132444b890693b7 0xde43f08adb1556 0xd4c34182ab1716 0x225c7bd49dd9212) (w 0x1f843f28aab0f5a 0x240447e88af2186 0x242448682af06a6 0x13ec5b690e2855f)) (q (w 0x13242378f3516e2 0x2aac5318897120e 0x23dc86187e10fc6 0x243c15786c514e6) (w 0x242c4ed89d313ba 0x23d4147890907c2 0xa3e18983530622 0x1aec66084290941))) (q (q (w 0x14ac157c7170e36 0xc4c147891109a2 0x1324557890687c3 0x1f8448088fd115e) (w 0x23324e9c7e9108a 0x241a4edc5e90556 0x22843408727188a 0x2a9c36088f90db6)) (q (w 0x279438c49dd86a6 0x277435d8471092a 0x2aac4e989db11ee 0xe3436287e1149e) (w 0xd4c34182ab06f2 0x19046604495831e 0x126c4edc71b0e2e 0x33048128f7693bb)))) (q (q (q (w 0x277415785350a46 0xbac4798495121e 0xc4447a80db12fa 0xf84484828f1222) (w 0x346477842af8626 0x132448383cd0a9e 0xde436282ab06a6 0xc4c18888f50d06)) (q (w 0x3ddc6ec8aea892b 0x2bbc60a84a30a6a 0x23d434183790d8a 0x242424a8a7d0622) (w 0xa3c48882af07c2 0xabe189890b0626 0x35e447b824b11f1 0x27767aa88f321f2))) (q (q (w 0x2b6c48685df0959 0x3d5447989dd13a6 0x22bc48582af121e 0xc4447a890111fa) (w 0x2424147891106a6 0xde2157c31307c2 0x23d4341849515b6 0xc4c1f089090622)) (q (w 0xde451f890e86f3 0x24141478911055e 0x3f8c5d4428f8626 0xa3c0ac42af8b3e) (w 0x303425041598002 0xa3e35d86fd0dfe 0x9aa0e2c2ab0389 0x9ae83b83c50852))))) (q (q (q (q (w 0x307c1bcc0571b15 0xd044bc892507c3 0xaac4af90f7174a 0x250c4f781df0c2e) (w 0xc1224ac9f113d6 0x394527888f2166 0x1ea47ac8216895b 0x3f3c4f686c5095a)) (q (w 0x10c32484cb13ce 0x152474b488f86a6 0x279c527900120ba 0x27b45cd8fcf0f52) (w 0xd4c447804315b6 0x27ac4a186490bd6 0x446a447c1590002 0x12b43be80ff0176))) (q (q (w 0x279c0728fcf13da 0x250c02186490996 0x53c3b249d386a6 0xabc07682a91caa) (w 0x37c2318477090a 0x1b1c2a484bd0976 0x22b44f38c3b06aa 0x27b43db8fcf03e2)) (q (w 0x17ac1a989d315b6 0x192402186dd03c2 0x269c4f889eb1286 0x3c400088d3138e) (w 0x11a447c88f02b2 0x177471789d383ce 0x3cdc71a89ed13ce 0x223c00080f113d6)))) (q (q (q (w 0x326c748488f82b2 0x113c82886170556 0x250c4f7849513d2 0x125600089f113d6) (w 0x277619f86251c09 0xabc1f382d91f49 0x198c2a68d97012a 0xd5436380df01c2)) (q (w 0x279c7ff874d1876 0xf3c4008861115a 0x17143db8fcf03e2 0x10c4d389c711a6) (w 0x65400085eb0dba 0x394515435586a6 0xb8c6c54a2186a6 0x1552515c2f505da))) (q (q (w 0x3bfc5f687250a9a 0x65436e89b5203a 0xedc1f1455586a6 0xcd41f08978936b) (w 0x271c469855514bf 0x417c49285eb134e 0x1b744ee895f06a6 0x29a64f4804313e2)) (q (w 0x3bfc070854d09f9 0xd4c0ca8f0b203a 0x7840ec8a5f09fb 0x417c492835514d2) (w 0x1b744ee895f06a6 0x27ac4a189e90086 0x234c4e389a713e2 0x223c24a86830002))))))) (q (q (q (q (q (q (w 0xcfc87e435582b2 0x417c5158924892b 0x44f889e906a6 0xd561aa8311111e) (w 0x3d1c283862306ad 0x223e2a7901c86af 0x1dfc53183570e11 0x3c2c60e81010552)) (q (w 0xe221abc1870dba 0x10c1a98b9b149a 0xb6c3a04a4d830e 0x141c527880705fe) (w 0x227c31186110fc2 0x1edc0f88eff0712 0x7840c388d706a6 0x29367e78a4d03b2))) (q (q (w 0x10ec21c8efb1395 0xe841cf83bc94bf 0x25ca1dec0430bbe 0x196c1fa497389a2) (w 0xef45268fcf124e 0x5642ef859f14be 0x13243638ffc877b 0x17141e783bd07eb)) (q (w 0xef60ac835501e2 0x293630b8c411545 0x2dfa534c4d115b5 0x29be30b8e911e46) (w 0x275c4fc80e506ad 0x3947854a7d91c6 0x29f64db8a7c951b 0x272c46b855513e9)))) (q (q (q (w 0x3944e78356952f 0x2a5c1abc09911b6 0x2644d74a4d949a 0x13f44fa4a9d9356) (w 0xd5c550c9cb11ae 0x2a7452681e103b2 0x17ac0218a7d14d2 0x29360be814c86af)) (q (w 0x3942548f0b20ee 0x24b406d852d06a6 0x10c2688a6913f2 0x15545014a7d86ae) (w 0x155647189d7136e 0x12c254ec65b1c6d 0x188c6e58c7108d6 0x6446ef87091e8e))) (q (q (w 0x236c3f088930302 0x28842568f0b09ba 0x1b7454b835301ca 0x10c2f58a6f0aaa) (w 0x26ac51089ae88d7 0x275c27e8a02895b 0x2a7449444b191c6 0x76455084b11442)) (q (w 0x29f4256846b03c2 0x80436e83cd06ae 0x36743a441e18086 0xb6c2838def101a) (w 0x298c3d6872505b2 0x1f8c3f28aab21c6 0x19b449743578fc2 0x26bc4e7835688d7))))) (q (q (q (q (w 0xe24311861111b6 0x61c1a98eff20be 0xd5e87b85eb0dba 0x24a4258c0db1d1d) (w 0x40747428f0a89bb 0xd4c26e84fd832a 0xfd45b8864906ae 0x784264846f0d8e)) (q (w 0x5641aa80f10086 0x34c00841e1877a 0x281404c89fa86af 0x1f8440e8e58877b) (w 0x7cc0fa8039007e 0x3c2c1c486230c22 0xf241a98eff1c5e 0x22dc49d894501ca))) (q (q (w 0xe62cf85dd14be 0x152461a44dd95ea 0x165c23183ad088a 0x14b433684a90b3a) (w 0x251448a83c901b6 0x61c2688af509a2 0x13442ee84dd02fa 0x251c0ca803889bb)) (q (w 0x27d41a9905e8073 0x258c01a8b3c8a0f 0xd4c24a80e51e16 0x61c1de85070132) (w 0x3ea449340358622 0x223c11d89288133 0x56401a83530132 0x1bc0ac8039006b)))) (q (q (q (w 0x252a01cc15909ba 0x134457a406f94d2 0x41aa037c06f0133 0xef64a389450a9e) (w 0x185c79b8b251405 0x1bc1de8159006a 0x7841aa81590072 0xe61888c2a806b)) (q (w 0x1be078864907e9 0x15245278c491509 0x417c80e87e1122a 0x251c0ca83530712) (w 0xf3c0378c2b0622 0x78401a84c907ea 0xd61aa815901e2 0x78625080d1074d))) (q (q (w 0x249a24acab510c5 0x104a26ec2e1150a 0xcfc26e8fcf14d2 0x10c51045078682) (w 0x167681085559252 0xd0436e850709ba 0x32cc5ed8eda8a0f 0xbec10c488f8556)) (q (w 0x438c3c087ad0202 0xd4c76d87e10fca 0x1e6c4da8e7691c7 0x4043be8783149e) (w 0x1d942a4891f01be 0xd4c36e8a3112ea 0x17ac47182a90532 0x8f413549b58086)))))) (q (q (q (q (q (w 0x26d427d8ed91ed6 0x10c2f588e30526 0x22cc48e89171242 0x11bc5b88d071252) (w 0xfd41e384c90d8e 0xb840378a8501e2 0xcfc1aa81590a0e 0xd419a811b0682)) (q (w 0xbb4188868a80df 0xd0419f826b85c2 0xcd408d806f0a0f 0x407c5464035806a) (w 0x2934785406f830e 0x12a483b901f01ca 0x1bc49580db0a5a 0x10c4fb871d09a2))) (q (q (w 0x2884500406f82b2 0x10c4fb86dd00de 0xd042ac406f82b2 0x1be0378335067e) (w 0x4072254c56f179d 0x28042a7871d203e 0xd5403789490132 0x2cba2acc9f702b2)) (q (w 0x1bc4a485590a0e 0x12c4495406f86aa 0x192450084fd0682 0x1c74021901f07ea) (w 0x1324470815901e2 0x12c61aa806f08de 0x1bc2588ab11291 0x220a01ac355006a)))) (q (q (q (w 0x367473b406f956a 0x1f9408b8a4f0f5a 0xe1c78587290fc2 0x10c2f5848503da) (w 0x18e03181008963 0x27f47e78a691429 0x28840f28f3889fb 0xd4c07284fd140e)) (q (w 0x5644fe83550086 0x1c40374559806a 0xd542ac894f0622 0x293c8764559806a) (w 0x12ac0de456f9556 0x87c56c83e28e53 0x238e02187810ff6 0x2242f8820319f9))) (q (q (w 0x168406f87251ffe 0x111c04a891f1d9e 0x28c42c185890a92 0x6542f5804306a6) (w 0x9ba044c2a90532 0x3b6483b83c50c8a 0xa7c4b5808909f6 0x21044538edb0526)) (q (w 0x223c50c88e30fca 0x283c2f58729140e 0x23ac4df89df11da 0xf1c1a984c908de) (w 0xd542ac803507ea 0x253a044c15901e2 0xfd41e780890072 0x3c401a85590992))))) (q (q (q (q (w 0x128a01ac35502b2 0x323401a403983c2 0x2562a48e748113 0xaac30f807d006d) (w 0x1eb411e8aac806f 0x2e2c06987e510d6 0x259c02185ed183e 0xb841558037037e)) (q (w 0x439c0c38ad4806f 0x27ec23786c708d6 0x17940f883531c5e 0xde26880371426) (w 0xe2415381870d15 0x1c9445687eb1716 0x25344a5865d06a6 0x1b0201bc6dd006e))) (q (q (w 0x170424b849f051e 0x134436282e1183e 0x36aa01bc03700fb 0x136c4d588070bca) (w 0xb6c5b680e5083a 0x2ea482e86632086 0x1f943d687e314c6 0x2aac87d8a4f219e)) (q (w 0xd4c14f8b8b0fc2 0x10c0c38c1c83c3 0x784647892d01ca 0x1f845558c3b0e4a) (w 0x1b7414f83531716 0xa3e7e789608407 0x12a2101c20312ce 0x1f841aaca4f103a)))) (q (q (q (w 0x3941e481870712 0x252c4a2891506a6 0x1adc539866d0406 0xdc5348e350da2) (w 0x38d426e403789a2 0x1f4209868b1f9e 0x56401b833f0682 0x1d2a01bc089006a)) (q (w 0x429a03ec21903ce 0x7c47e787a5012a 0x19b41014095879e 0x38d436886b714e6) (w 0xcd404a420389a2 0x2540e28a12812b 0x1f204ac3350406 0xaac36280430bda))) (q (q (w 0x256534809480fb 0x24540e2c7e117a5 0x1adc5e7866d149e 0x134471a86d1128a) (w 0x46c1a6809505ae 0x22401a8159006e 0x2560728354806f 0xda101c6c71579)) (q (w 0x252a01bc0890132 0x171a04cc5e10bda 0x1bfc60643558b4a 0x11ae2ff86c1083b) (w 0x27d424fcfcf1405 0x28a40f08dbe8947 0x40743f08a4f10ae 0x7864fc85e514da))))))))) (q (q (q (q (q (q (q (q (w 0x27ec0f0834109b9 0xd4c0f0c9f90a36 0x1672254c4c90946 0x12a42a7901d0682) (w 0xd4c26486dd0946 0x2b5c173846a8953 0x173c71b85bd0b82 0x12a4780446b8d8a)) (q (w 0xf3423580f106a6 0x375c4fc44a98992 0x40743f0854f149e 0xcd41a684a314da) (w 0x74c24e82f289bb 0x1b142ea8e370b82 0x46c19a83bd09ba 0x56426483cd0952))) (q (q (w 0x127601b8089006a 0xd4c78081e10945 0x1ffc3a341e181e2 0x2d4445688ab0f9e) (w 0x128c36e81e10a9e 0x2b6c07883531e02 0x1bf437f8d2483c3 0x11bc36382e10d82)) (q (w 0x2b6c26e41e183c2 0x25c21dec335077a 0x46c1de84a987a2 0x3c438e849d03c2) (w 0xdc044803502b2 0xef6069888483c3 0xbc224eca4505e1 0x24a406d8cdd214a)))) (q (q (q (w 0x293c18887e11a4e 0xd344fa82d7179e 0x293c001804689bb 0x3c426e8a6d0fc2) (w 0x46c5978ab1069a 0x22401b81e11ce6 0x13f44a7400382b2 0x2262b781c4806f)) (q (w 0xda0e2cadb1429 0x44f881591c6a 0xde01a8af30006 0x3ffa0f0cfcf13f9) (w 0x17540f3835301ca 0x6540f08a150d8a 0x281c4fe83cd0086 0x13760ac8003006e))) (q (q (w 0x1bf437f86611c99 0x223c50c82e10d82 0x27c42378971078e 0x3c438e800106a6) (w 0x13f6363894f140e 0x223c6b88da31431 0x25c42b783c70fc2 0x44f884c908de)) (q (w 0x137427e811b069a 0x564078871d129e 0xdc50388ed006a 0x79c18240358006) (w 0xd4c07281e5008e 0xd3650380f113fa 0xd340008ab113e1 0x5640018037006a))))) (q (q (q (q (w 0x1d6440784568007 0x140c2338c74806b 0xd3637e86c0806f 0x137631486151019) (w 0xaac03144fd8e1e 0x54c49289ef030e 0x250c37a80f111fe 0x156626b8ada8a37)) (q (w 0x39402189ed0a36 0x44a189e71f9e 0x42741bd451b81e2 0x40ec25181bf032a) (w 0x404439041bf8e3a 0x1d1c3a88ef48b3b 0x2514072854f03ca 0x362437281950b3a))) (q (q (w 0x1c5c29180b50c72 0x146c82c903d0e2a 0xa7c031459d8dea 0x322c446804301ca) (w 0x341c31885231a82 0x1d9c81e87150e2e 0x1bd474a859d0d06 0x1c7a28dc51b08fa)) (q (w 0x23344af459d8556 0x5f42eb838d0c9a 0x3c4c38d86f10de6 0x16744928b5f11fe) (w 0x279c4f790450556 0x3c4000894313d6 0x16762bb851b0e06 0x61c390c3331519)))) (q (q (q (w 0x175a3a5c9250e53 0x1bc4379871b0c82 0x10c3a588ff0a66 0x1674000894313ce) (w 0x1d2e00089ee8b3b 0x1d4614f8e9b1379 0x44f38e1513d1 0x27c230459d8b3a)) (q (w 0x165c2c98b970842 0x1c9c08185490176 0x1f843f28aab0f02 0x165e29584d1071a) (w 0x24742fb80e50961 0x61c493892b1166 0x10c1558e190b2e 0x1ca449744b1a08a))) (q (q (w 0x10c37484b113f6 0x23fc35d866c8963 0x293c340472989a2 0x349c07287e10f4b) (w 0xf12455c945122a 0x2ec2c98b9708b2 0x1e0439381030a92 0x13443f087e51556)) (q (w 0x2f4c2fb43c58a56 0xf1637483c50712 0x11664938fcf1259 0x29a422c81870789) (w 0x146c45580430962 0x1a021e2c59d0e52 0x10c07281871862 0x12c64a689fb125e)))))) (q (q (q (q (q (w 0x17de4fb875112c1 0x414c4fd88a1125d 0x4cc2c448a18556 0x114c3b189f5124e) (w 0x12b42588ca901ca 0x43ec08182190036 0x2aac3c087ad108a 0x18c3f087e50fd2)) (q (w 0x341c4508be1071a 0x209200dc0430dd2 0x411400d80db0a72 0x18200dc3c50b3a) (w 0x251c2a78d0d032a 0xf1400d8945129a 0x14d4291908c8037 0xccc2fb8ccb1626))) (q (q (w 0x1c842aa4061924e 0x10c3748d0700c2 0x30dc5108c8a80c3 0x1c8c38d86f30c82) (w 0x10c030853915a2 0xcc41c440618dd2 0x13ec3f58ccb126a 0x153c6868975115a)) (q (w 0x1844a28947032a 0x167437483c50036 0xc0ac851b0236 0x18d42eb401b86a6) (w 0x1c5c81e87150a3e 0x284a030ce950232 0x3bb40df89fb1f9e 0x28fc03083cd0e3a)))) (q (q (q (w 0x2aac84d40618dea 0x3a54776903a8267 0xf1637a83cd147e 0x3bd42e781331079) (w 0xf3438e894d2076 0x4ce4a289470a9e 0x18400083c51285 0x428c4f640618e3a)) (q (w 0x1c743a58abb07f6 0x61c2cb43c5879a 0x10c25884590556 0xf143948eed0dd2) (w 0x28fc08c83cd0e3a 0x1c7477681be8233 0x28120dfc119079a 0x4640df89fb1c2a))) (q (q (w 0x1ca44554119947e 0x4ca0dfc0011286 0x251c81d81950d8a 0x28fc08c81bf0e3a) (w 0x56400d80610236 0x2f4200dc3530006 0xc8c6ce8d9b1a66 0x1eb43cf868116ee)) (q (w 0x1f9c4668a4f0fa2 0x10c5c587e10fca 0xb5c37484350556 0x46671a801a80c3) (w 0x154c2a68b811dc5 0x2b41d885af0f3e 0x2f743f38be106f6 0x27a476d8195089e))))) (q (q (q (q (w 0xaac4f588d3134e 0x41143a580430002 0xbcc87290688267 0x11bc5b882e10dea) (w 0x42f20dfc4c90d8e 0xdee363813308de 0x26bc494833300c1 0x1eb410c80291402)) (q (w 0x10c683838d0fca 0xf1c4b840618556 0x3c438e8061111e 0x238a030c4c916aa) (w 0x3c2c3f280df0886 0x281449783331af2 0x11bc363804300c2 0x4cc2648b551a0e))) (q (q (w 0x4641bd811b208a 0x56400d83530006 0x65419e875080c3 0x27a43b3895f212e) (w 0x2c4c000804313d6 0x1bd438a86310e2e 0xdee19887508267 0x211472f8fb1196d)) (q (w 0x1f943f48a4f0f02 0x14ec4928d790fc2 0x13ec27586f10bae 0xdec4af8ccb1626) (w 0x271c4d389e9032a 0x46c021800113d6 0xd4c00181590266 0x12a2030c11900c2)))) (q (q (q (w 0x3c438e80610992 0x18608c801b02b2 0x3ff208cc2a71cf5 0x250c2648adb079e) (w 0x6c36380f10002 0x27b2030c06102b2 0x2b41e3865d1576 0x17b4227888f032a)) (q (w 0x44f789e90556 0x18471a83530e3a 0xc51f81590036 0x6c3638d5b00c2) (w 0x2454044811a80c3 0xd4c0ac8b55037e 0x250c264846f1172 0x6c00180610002))) (q (q (w 0x6e301832e8007 0xa030c49b0e2d 0x2a7c3a340039bfe 0xdea044c1e5179e) (w 0x2dd47a741338086 0x56637481130aa6 0x41520dfc5db0b6d 0x62c4b143538a92)) (q (w 0x3942a7808886f7 0x7d40f98c008113 0x37421d8c2ff0602 0x2c2c00843c58a06) (w 0x26c448843fb95ca 0x110e5398934886b 0x2d92254c63b20d9 0x12b653990e1067e))))))) (q (q (q (q (q (q (w 0x12c67d6805b0fb1 0x33c7d688291445 0x3f7228dc2e1000e 0x334c2d8454d8dfa) (w 0x154e1e287a30b6a 0x2dda00dc6fd0035 0xfaa2aac2dd0456 0x145441743eb8dc2)) (q (w 0x167637d8b5c8b2f 0x16be4b6896312c2 0x370436f84190e89 0x290c385870f18aa) (w 0x235a20cca6307d6 0x16d647788db0b3a 0x262c4e1859d1355 0x37222cec2d91caa))) (q (q (w 0x8ca2dbcd7b175a 0x83c83a8d7d0c22 0x165c68e420f841a 0x298c3c083eb1e22) (w 0xe3c3f187e51486 0x2ee2119c5b70556 0x3dd22fbc9370efe 0x7047a386df1c12)) (q (w 0x2d142de8f748e43 0x3d1c36f87090c12 0x2b8428a8c848e47 0x357c391c7230e8f) (w 0x16bc5dc877f1486 0xd1c739868b01ca 0x16ba3a5c29307d6 0x290c6408d5f0e46)))) (q (q (q (w 0x3f43be877f103a 0x15741a382930e96 0x1c8e196883507d6 0x2d9c60087210e8d) (w 0x290c3c08d5f01fa 0x1c8c1c787e30fca 0x16dc2fb8c1f07d6 0x40440018e730d16)) (q (w 0x29cc37d8a1a8e43 0xb843b782270652 0xdc20b8ae08e47 0x1c8c35386ad0b52) (w 0x16bc0e0820f1eea 0x39417c820d1802 0x40c5b38d5f05fa 0x2054427838f01fa))) (q (q (w 0x227c44c87eb0eb6 0x17dc60f87211126 0x16dc18e806b0f6a 0xd1c739868b0466) (w 0x3202106d0110006 0x24dc80585b50a92 0x3f4c3be877f103a 0xd1c1068d6b11de)) (q (w 0x1dc2106d0110006 0x26aa107c6e10a06 0x20fc241423396ba 0xd4410642f9926e) (w 0x1aa475d420d869e 0x107c02a4345868a 0x40c09b80870026 0x300c40d875b0f26))))) (q (q (q (q (w 0x1464062847f0e1e 0x15220fc345004e 0x123c04380130836 0x1e4c40a8103026e) (w 0x107c44f88990eb6 0xd140138519018a 0x298c601847e8027 0x1561c787e31486)) (q (w 0x4e28c80c50026 0x21e4b18b5d12c1 0x11fc08886db1975 0x14643c88a63026a) (w 0x4e009820c883f 0xe3a20fc0c5083d 0x107c3f1801304e6 0x270a009c347041a))) (q (q (w 0x2512106c9af0466 0x2a4449d42339522 0x11fe54888b6883f 0x3ccc6e7841f052e) (w 0x1dd214bc29f054a 0x1204796859d0b52 0x3f4c3984481818e 0x167402389508b3b)) (q (w 0x5460081c10516 0x3f4081808304ba 0x56113824901e2 0x52023c23b128d) (w 0x17bc36f82450902 0x834194880d09ba 0x142c12482e1068e 0x1db43b285150a06)))) (q (q (q (w 0x1ad437d8bd48477 0xcac08880aa8903 0xb841a385b50476 0x3f3211dc50b0902) (w 0x1efc11d8c811ad6 0x227c44c881d0eb6 0x140c28a82971126 0x9cc15280030a16)) (q (w 0x16a61a88013053e 0x17bc1228a3b0029 0x1efc3ad8249101a 0xa2c2ce40158eda) (w 0x92439e81c1048b 0xca42da8765041a 0x120419581110156 0x167644982e1068e))) (q (q (w 0x27fa1ddc0c70775 0x16722d7c9510c56 0x205444f80150776 0xca410685b51132) (w 0x16bc17083470902 0x72e0e58302802b 0x157c10784dd0029 0x1db4195883b0222)) (q (w 0xd1c24085b5041a 0x8ca00ac89d05c2 0x286a1ddc7390d96 0xeee30483bb0d3e) (w 0x8343b683eb09f9 0x13f61a385b5002a 0xeec54781c704b9 0x3ba472a81c10516)))))) (q (q (q (q (q (w 0x1b8423380c71e5a 0x20ec2b083ed1a6a 0x1db43b28549088a 0x35ac6e084830b12) (w 0x1d6c3df8815108a 0xd1c44f8899113a 0x1c3a0e3c2270492 0x9761f582970c52)) (q (w 0xb841a381c70651 0xc444a841c7802a 0x71c37d82ef052f 0x20ec2b08d350176) (w 0x546b584830eda 0x205444f875b05c2 0x5644e88451132 0x12cc24383d50201))) (q (q (w 0x205400a846501ca 0x227c44c881d0eb6 0xd442d4825d1126 0xa9415382930006) (w 0x56009829f04e6 0xb8424082450651 0x24a47118926838f 0x20403f811f02ce)) (q (w 0xcac3c084fb0476 0x16bc0e382430012 0xd1c24083290492 0x7c12b416785c2) (w 0x28dc063804d091a 0x1c2c27e86290d52 0x71c0e081671596 0xca408882270156)))) (q (q (q (w 0x16d42d7820d0656 0x92417083470902 0x290c3dd87e50fc2 0x1f8c5318f3307d6) (w 0xc0098015071e 0x3cc200fc351069e 0x7c28584830832 0x1fa4422800306a2)) (q (w 0xe3c3f18a6307d6 0x58c798401f802a 0x13628584830832 0xe8440585150831) (w 0x15746288831106a 0xc1a88c8101ca 0x24da0b3ca6307d6 0xb8400f81671476))) (q (q (w 0x298c79987e1103a 0x4c00a838f0fc6 0x2b8451d85b6803f 0xd1c001820d02cf) (w 0x8ee1a8834f05c2 0x1bec4ff8e351411 0xfac28a823a848b 0xd1c2da801f1e66)) (q (w 0xe3c3f18a63048a 0x8ee0018013002a 0x8ec565862902cd 0x3ccc1f5834f06a2) (w 0x91410685b5003e 0x541c787e314c6 0xb841a380030026 0x1fa44228003009a))))) (q (q (q (q (w 0xe3c3f18a6307d6 0xf4196404d802a 0x3942ae8c1d106a 0xc1a783511902) (w 0x1e046b587e1103a 0x298c1f5838f0fca 0x7c00a838f0fc6 0xf646cd403d809a)) (q (w 0x315426e87490086 0x13b42c480a51b82 0x35ac5b3803d0a16 0x1eb43c08a43003e) (w 0xfac3f488450fca 0x541c787e314c6 0x28ec08140158026 0x20c41d0880a803f))) (q (q (w 0x3204072855d18a2 0x206201ec00306a2 0x9443b287890462 0x1e4c09a813702b6) (w 0x9cc28c80c5113e 0x9740af8344809b 0xd1c00185b5009a 0xa9400a8519063a)) (q (w 0x31402a801304e6 0x97202ac0150a32 0xe3c1528273009a 0xd143f18163004e) (w 0xc02a893705f2 0x14640628013063a 0x3941a24013802a 0x4e00a8013004f)))) (q (q (q (w 0x96200ac41f1385 0x1efc3a0825b0032 0x136449889f0156 0xfac79984550e1d) (w 0x83c44e4055809a 0x154081c4dd07d6 0x71c08882270382 0x542d7832b0652)) (q (w 0x16d412482e10902 0x1db419688350abe 0x3f1c499415b8b6a 0x58e37d895102bf) (w 0x16d4085815b022d 0xc0ca81910302 0x13472a81c282b7 0x96408581170032))) (q (q (w 0x20743df908104b6 0x136449889f149e 0x1454570847f1b9d 0x1341f58f330e1e) (w 0xc00a81910302 0x39540e58a8e809b 0x1b8428180c71e5a 0x420401e8619022e)) (q (w 0x20743ad88151902 0x224c44f8899149e 0x12ac1a781950322 0x22da01ec0e508ca) (w 0xfac5708db515e6 0x18a43128615007a 0xca40888227009a 0x60417080150656)))))))) (q (q (q (q (q (w 0xc0c381630322 0xd3c0ad80e50956 0x561a380130706 0x15741f683f70079) (w 0x314419683a1106a 0x224c40e8c812102 0x6540c881810006 0xf607284ab069e)) (q (w 0x96c12c801900a5 0x73c44d8b9e8033 0x7a412c87b90f7a 0x40c02a82d903ae) (w 0xcac1948111044e 0x1362da82e1041a 0x44405585ed1b55 0x1ecc00c8227064e))) (q (q (w 0x1c24449889f0f7e 0x14c47318a1b0c3e 0x27fc7e584cb081e 0x1bfc4e18a091266) (w 0x13436d86fb0dfa 0x1d9441a875f0abe 0xcb43ac87550eda 0x7a411a404d8b6a)) (q (w 0x1aac28a83030032 0x14e79987090e1e 0xe841cf80f907bd 0x18a426e84571a3a) (w 0x290c3cd80530c3e 0x208c3ad87cf0f7e 0x15746408827103e 0x20d43da875f101e)))) (q (q (q (w 0xcb403587590eda 0x14e79983eb01ca 0x1bec8148e6f1f2d 0x22cc4778fd300ab) (w 0x134255803d00a6 0xd1c001847d069e 0x61c0be82e1063a 0xe0c0ca81910302)) (q (w 0x359200ac0150026 0x2d7449488dd1cde 0xf640282e10d96 0xf44938e6f10d9) (w 0x211a01ec087100a 0x25b449988051cde 0x2bc423403d807a 0x14c402d87850292))) (q (q (w 0x25b44998fcb00ae 0x1bec37e86ff1412 0x14e7e986c0809b 0xcac01e84ab016e) (w 0xc0be8195009a 0xd1c0098187002a 0xf2009c47d05c2 0x5619f83410006)) (q (w 0x12ac05b800300a5 0xb841a3847d0656 0x561a38013002a 0x218a01ec13905e5) (w 0x14e19f8917100a 0x25dc11c803d064d 0x23c4504896d1266 0xc00a86fb009a))))) (q (q (w 0xcfc1a082e1068e 0x90c41b40158026 0xb847378329067e 0x1d6c5b3873c807b) (w 0x3024408881b0156 0xb8413586c108c6 0x3f4c4ab88bb1e5a 0x70403f80810eca)) (q (w 0xf441b88bb0012 0xe04001834f06a2 0x44400a833f0682 0x4c195811f1cde) (w 0x1ec2e1068e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8523522113),(1,1040449),(2,9335047891933377831061),(6,128657491853459),(7,128657491853475),(8,131952268165232),(9,463027356760892989013896953881),(10,463027357166752890979858505753),(12,49851485795126144171606686325478227984),(13,1067482316853887130),(14,1008909131740610588),(15,1261105754346299400),(16,31435797993660752312082437),(19,4612077878328575631385),(26,2271867584580155762065474714730502),(27,4612235507615410913300),(28,66498890031626627358892166),(30,41542168104773332355272804811187675161),(35,123155839189032),(36,65288783417701809146478736),(37,66498742336053757865033852),(39,742796666782169733297973993489),(40,131952738017392),(41,5071072874650884159220455221731356),(42,631423776869611571027643875485),(43,102815948365981),(46,16577470633),(47,8117486221324723634324),(48,1139548159242576021),(49,19647332181193240051105800),(55,1135024216435081340),(56,1384611),(57,12101573075742717829188),(61,9298149886439818182740),(62,911213337948118513379933757465),(63,95668115996806),(65,23576857594766550171230217),(66,237708063293524588113074257929),(68,572010484828979225),(69,1144046811940167885),(72,14093884496544566927422),(74,1860034479557951513),(75,132506520494225),(76,126455112409193),(77,941353489002733713),(80,132507124990097),(81,8892362084402716844189),(82,1531274456545304595),(84,1139539363417989148),(86,279807698175818435469571915808),(88,10403119255),(90,5071196683769042097880036061577372),(92,554653660674861599778922504215),(101,11342684313),(107,65289853292827638014066824),(117,279803768465860857479978942493),(118,86871620378770),(119,117657945956498),(123,132507124990001),(131,123158188466303),(134,534845713204154164546376474660),(135,4612149939770904502313),(139,118477608307068424572575750),(140,2292179711696774671144140467970073),(141,1523770),(147,995415926722871430),(152,9335083949319308976189),(153,250083535267877555513474678809),(157,8707655931443618734229),(162,6383294111765882896529),(168,792376530320781445275872280607),(169,9335137992516516143256),(172,7748657933326583041130878101348381),(175,139649319157788),(178,130869688240410236721250326),(183,14295646361),(184,75565907348601459046580370),(187,609131789255712101704511185042),(191,76473302901284455144849452),(193,1261061224058265608),(194,1535786853474279509),(197,76473781926588441394782249),(203,11843192537026738233369),(204,1582186419313723367543556622385158),(205,4868253727655068799777709921271948),(206,1947304459941199242945950717706246),(211,9298212976966775767068),(212,869290396399935622),(217,34156213174254881670340688),(221,1008911880453062808),(222,138553565610070),(223,314473646385435442063948152894),(226,138552961630310),(228,1603411766384828501),(229,1396170313666158614),(231,124825206662251983023669283),(240,9298122851646504771609),(242,11474446824332170084374),(251,1508148485020894102486635592434936398135654630716122136582),(252,127006881947811),(254,95668787273890),(255,126455716839591),(257,972895731307823254),(258,954864286542528661),(259,1026943866785931333),(270,869289847181066376),(271,10330613566178083414036),(273,101166882300039),(279,10368209717575285383188),(281,140202094542888),(291,128655344099495),(293,139104395681965),(295,7220795341561732568801488344064045),(298,9335119983066211024996),(309,102807290314780),(312,8412557552662201335836),(314,13134568225872583958569),(315,17614096554156082120569493596040986630),(319,1720444884831944751),(323,11476992167),(325,131403183644834),(327,7895981139311397773337),(331,139650392899624),(334,4685981958111746170921),(343,36876037982434020498489385),(344,33249297426088229970690070),(345,75564763609927145485369478),(347,1085464828586475654),(351,29318849481630058291560465),(355,1085498365838729361),(360,8855234388183685071007),(367,15385134050510079746067),(379,1265562078530797588),(380,37782510954692559606382612),(387,1396185707432951830),(399,1507349),(402,3800484190580992426004),(403,104466155389082),(421,1585320401322631191),(422,1108014715043799218),(425,1585389679212765216),(426,13208364211565901963334),(427,1080981019430133872),(428,170428262113321),(429,170428261982233),(436,869299743993495686),(438,1148555359436677295),(439,1148524020670529670),(443,139650863194298),(444,842268248611397716),(445,5132068667449707349702987406123049),(446,139650796044433),(456,1067479014090604588),(459,16980598910),(462,10872832067),(465,767547912445664095210085416964),(467,108312768168070),(468,13355991186),(469,116009349562502),(472,6287802016356599351713942051356676),(476,53800335288676083415826440),(478,1008923425392205920),(479,11953940565911115702276),(481,14228750533),(482,1531292598890307652),(485,179227241136199),(486,1753287),(487,1884359),(488,1769671),(489,1589806406750928928),(496,102815948316756),(501,1711436583985127484),(505,138550814146588),(506,1026938926836269208),(508,307042983687591156904517713964),(509,131953744617584),(510,112710814679174),(513,13208440776058035019817),(514,12550627475),(515,120407396073606),(516,129203489095814),(518,128657491853447),(521,1035930725477875740),(523,1531270608053706772),(524,126045311546572743184597052),(526,9261319493223376789691),(527,17113309224),(529,16980254925),(531,14832795845),(537,14020088513050473627693),(538,1134990673343651864),(542,31435871794160492832202793),(543,11843886117762129264688),(544,107598567396306946577735716),(545,1085493415552319528),(550,18445188629502782599727253331441336326),(552,1540287703718486101),(556,8486466129991309688857),(557,463922444504645673),(559,123159329734800),(560,131955422757008),(565,69823915668928824230764712),(566,1540278906014310419),(572,137455464046739),(573,981902380739747986),(578,31434358922440823179231240),(586,959367886572584988),(590,1031443625975152818),(591,8486511133005321674777),(593,8486511197877111693337),(596,139104396026043),(598,9298244506566374465597),(600,66498963701488990584733843),(606,999917878962077846),(609,12953297049),(614,77077655090088882574966870),(624,279807093602250681709723197465),(625,837764099160416317),(626,124826276785104381853261853),(630,309517654397525855717827125280),(632,1108008118578200754),(636,1400722290127323144),(640,12987079838376621506589),(643,842241854157594664),(644,76473782476084228031479836),(653,68010194762983571891372179),(654,74357571995958167096451285),(660,8302007727800557240468),(672,1135030266232471708),(674,1135036313546424476),(675,1148553161084821670),(677,2150175607069896720337866078683142),(678,1058448728716058778),(681,266421884743309767549864571620832230993162666822909956),(682,94905362591999278646140963),(683,8032096675049588280127517135863814),(684,1040454673587929240),(685,12913153249393756520478),(686,12913288357932669026334),(688,12913288357382577635358),(695,1022603762377029078334768136251),(696,1008928926708973726),(697,1144037465621479582),(698,1144036915530088606),(702,267425576998750096620148432916),(710,14020088513049668526157),(715,14020088508100792393788),(717,13577880060690558484528),(726,139103322087597),(735,1062975420973654229),(747,1053962173800874068),(762,10920940892388331929625),(766,1139548160517742797),(770,1144045712696983726),(773,18777394174305288690739199647972270086),(784,2056340),(790,10330559522981749661718),(804,1843399),(813,14295523485),(816,1085497817693896828),(819,11843372712350867529757),(821,13503521126143666995246),(822,1013428677710069917),(823,1711493760871530556),(826,1085497816955330684),(827,9408965512754818957487),(828,1148547113099509926),(829,1711436585125773363),(830,1080995317913796782),(831,1144046262788374705),(832,170432825614358),(834,140203505017022),(836,140204713033918),(837,842265492248133660),(841,34155290643372768688840729),(855,140203706245335),(857,1927607717301207090),(882,1139539363417989216),(883,16980050013),(885,1924881752448672614255098183005977527084704378400391954438),(886,1139536614504374429),(898,101166345330728),(905,17114833116),(911,3210026235240055545881),(916,139103322153117),(922,140203706269886),(923,869292046204256390),(925,14352044320389790793794),(926,14499438098204019703812),(927,1058443780578132131),(928,14647012050793696116740),(929,76473302842704113206362140),(930,14794766178158820032578),(934,1612349146651205673),(935,139105066270805),(936,250083535267882059113102049288),(937,3481897),(939,3514709),(941,3547417),(942,1860034479020982297),(944,15101239422),(946,14462598659850004201478),(948,138549807784060),(949,31435871794161591941177379),(950,15089787958356128956422),(953,1878068121400131634),(955,6287792112836285068666795056037892),(956,116560581828692),(957,116559575195732),(960,3449113),(963,14020088513050473963580),(965,1067482317055287474),(966,3984960646214058680358),(967,3350811),(969,3547421),(970,1945622115810689074),(971,51676294157459449485213293235885252628),(972,107599010140682712871411717),(973,3481929),(974,3481959),(975,3481969),(976,37783433354953238615048212),(977,250093812170447533423001124868),(978,227057674444822),(979,9408965508356101578967),(982,3449129),(983,1062962223612510365),(985,3547433),(987,8782538404557521016523986663841798),(989,3416365),(991,3547437),(992,15975389310328653709353),(993,1396185710385913897),(994,2547993),(996,3449143),(999,3547447),(1000,3383611),(1001,3416379),(1003,1080932637562380349),(1005,3800484193329771855908),(1006,8302030231502895423635),(1007,10872832007),(1013,3547457),(1014,101166613676076),(1015,3252549),(1016,11806425149670295044137),(1017,3252551),(1018,14124629646591547907388547224081440774),(1021,3449161),(1022,3514697),(1023,3514711),(1025,1085473624947933318),(1026,1126004372998037667),(1027,14610298737421724516418),(1028,11806208975238712369193),(1029,14499618272979467206722),(1030,15053020595190753755202),(1033,2793753),(1034,3449173),(1038,3383639),(1040,29319919527919615060738073),(1045,10872832079),(1046,7971828805501675551770195547144212),(1049,619035912999743154159323676818),(1051,94568872820780),(1052,92369849565224),(1057,2892105),(1058,3514721),(1059,139648849559678),(1062,1603340847884836949),(1063,3449189),(1064,619044377214654560520776073350),(1067,3383655),(1069,3449191),(1070,125355198398564),(1073,89070912028700),(1074,1720444884832075835),(1075,1134996176539451420),(1076,1761493),(1077,126454710026342),(1078,117658617004118),(1079,13134590742770135441444),(1084,105563989098560),(1085,89070643593240),(1088,9224480040025081659547),(1089,138549337931900),(1090,123156175143008),(1091,116559105376340),(1092,3800322045598559969312),(1093,1126002723126517919),(1094,9335119983066211024940),(1096,8117526748223207784582),(1098,1715933586945441824),(1099,14093884498192760496190),(1105,1139531666232287316),(1108,25692072022791118838243350),(1114,2056408),(1119,106390084249006641368277017),(1120,16510623957),(1123,792333615151501756252408750105),(1125,101165942677528),(1126,97020466456664539434164265),(1128,12581233460404688822340),(1130,1148524020402372762),(1151,139104999973021),(1153,76473782489603825892761810),(1169,1053962173263609884),(1182,1445781382856671292),(1184,1031437026422268044),(1196,4237311747681449916591401668566320081977720838),(1198,9372085537597586505756),(1208,9371954913972779008152),(1209,15101239453),(1210,38387896215219308503482400),(1211,1013405584475791494),(1214,959355791273533464),(1215,135803981602969),(1223,1148522920890466438),(1232,105015240040582),(1233,415961757322706005379592093700),(1234,140203505017030),(1236,12953469076),(1238,14295695517),(1244,140202431144114),(1246,10920927381589718278152),(1248,1053962173263904832),(1250,129660873038216801711955976),(1252,869292046472691846),(1254,71335257415371104779002013),(1256,1148524019462701190),(1257,11342643239),(1258,9408708773486634729606),(1260,8449590665596907053196),(1261,1139543211641077784),(1262,309521885785522502704942096409),(1264,1067479020399337635),(1266,1139541012483776675),(1295,193),(1297,68008977214817165452148883),(1298,1585389671965007904),(1299,170430946590758),(1300,108210298332288151586324521),(1301,12349317204),(1302,140204712829085),(1303,837765198806908986),(1305,1711436585125773371),(1306,1876077),(1307,2150158270771006118228631549427716),(1308,139104999973083),(1309,1458197),(1310,105565935583377),(1311,16980517093),(1312,16845832340),(1313,3416405),(1314,125908645748885),(1315,3481957),(1316,12961311711839647129479849493827493894),(1317,25942680003081725013854013281011702741382419578886),(1319,3383607),(1320,2629943),(1321,255035295425023582961746124832),(1322,2941285),(1323,2015401),(1324,106115624206505),(1325,135254225789081),(1326,8892344075504718184593),(1328,140202028236953),(1329,3416445),(1330,3121473),(1331,309521885637894506920878243865),(1333,1715907196317302816),(1334,11806353092076257116185),(1336,2089144),(1337,16175112365),(1338,2015425),(1339,12987070831177568092189),(1340,3763523139640452431888),(1341,1080966725443125292),(1343,126455112343653),(1344,170428262039574),(1345,108210298332288151586127894),(1346,14295646365),(1347,12544348967910376710164),(1348,1860053722890649650),(1349,2015385),(1352,2089129),(1353,12953395363),(1354,1148557009711120606),(1356,1126035161471426738),(1357,12986944727638283100185),(1361,96718234826097956214775833),(1362,12987079838376689066016),(1364,1026923526088917020),(1365,3383679),(1368,14430150825),(1369,14429913241),(1370,14295695507),(1372,3121521),(1373,1144046262251462854),(1374,9076770979996407218326),(1375,2892117),(1376,4612172460518827106333),(1377,1860043277731414054),(1378,16510525593),(1379,2892097),(1380,1445708813008863264),(1382,1892536),(1383,17114833132),(1385,99141326133371694966407176),(1387,125908645748947),(1389,1892568),(1390,2089176),(1392,2150158270771006118235229424582662),(1393,1720444884831944763),(1394,1507491),(1395,14430150840),(1396,1004422574141300882),(1399,1335444),(1401,1876137),(1403,7969952807728494854280),(1404,2056376),(1405,1466426),(1406,954858789118541908),(1408,1532088),(1409,139105000005805),(1410,797230050293841964),(1411,4169419077552741523481),(1412,12953264275),(1413,12349284499),(1414,9408839395470833500310),(1416,14056905430107817787460),(1417,139105000104109),(1418,16980345016),(1419,3416421),(1420,96718234970215894344900633),(1421,4169419077552741654569),(1422,11806713380046446755872),(1423,1477288986652835848),(1425,1531274456680013844),(1428,1384596),(1429,1148555360443547711),(1430,16980345025),(1433,14020097521898190503981),(1435,140204713017564),(1437,626473226486839899643503157332),(1439,11806479210458210877469),(1440,16980418733),(1443,15503769766),(1444,135254225985689),(1445,1612345298226176038),(1446,13208440776058035019863),(1447,1458345),(1448,14093884496543493054526),(1449,138001259675772),(1451,6899884008971761623103),(1453,1144019862763855931),(1454,1148555359034204350),(1455,9335047913369357680668),(1456,107602884474919770533920853),(1457,9298167914030587977789),(1459,10330559509787811454981),(1461,139102516387966),(1462,1711436584052031539),(1464,1108004270019068039),(1465,1076461477756739720),(1467,94905362591999278646181930),(1468,1477237857080344593),(1471,1711437685778645052),(1473,9335119974268373172288),(1474,132506923606212),(1475,38388006967746293205270566),(1480,1139531116543770772),(1481,995382389537726610),(1482,121506639339669),(1484,309521886043776919737882509337),(1485,1333122117302255624),(1486,10920936417926232481828),(1488,940942028867007175288410308644),(1489,1053962173263740972),(1490,563009331411771440),(1491,76773910826512101852577937),(1492,1396172513494843433),(1493,12101573072442370629640),(1495,3514649),(1496,1062962223813861533),(1497,89464347790447414392070149),(1498,16980418765),(1500,1261030437799796756),(1501,1531332181376016404),(1502,10330613552983138574356),(1503,1531279404817883156),(1504,1531279404482338836),(1505,9408965510005369086167),(1507,12544240887016877957140),(1511,1396163717401821209),(1513,11806208975238712238105),(1515,1585329197751697440),(1516,1393950400484699764411160911033982307449307142),(1521,31435871632025957303656456),(1523,10330613577173199724569),(1524,15369609357),(1525,1053968771273293926),(1527,1445712109395918889),(1528,1004422576154566802),(1529,1581234),(1530,2056385),(1531,9408852906269715513496),(1533,4612068869479650795545),(1534,1531274456545517588),(1535,15369535597),(1536,193138595101796555179694358532),(1538,1445703313302896665),(1539,26296534923596183248306201),(1540,12544348973407935283220),(1541,255045572327589054522597621764),(1542,1053968221517553861),(1543,32644834507279763577151508),(1544,1008909132478808092),(1545,972894629849628806),(1546,1728660),(1547,12101532540045724295185),(1548,1769665),(1549,123157651595360),(1550,19647258394216945212899336),(1551,1532052),(1552,26296534932603932393078809),(1553,12953395348),(1554,14020088513049399926813),(1555,1711436584387567645),(1556,1950094376940568608),(1558,2941225),(1559,9335119974268373672000),(1561,869299194036592809),(1563,1053965472738410592),(1564,140203907670214),(1565,1720444885033271358),(1567,1540284404982276166),(1573,140203907670182),(1574,13577312604388730871856),(1575,1080989263283986477),(1576,1540278907021344790),(1578,15385147558010427047996),(1579,99140625102983328589750280),(1580,8892402623396231487629),(1583,995415926924337330),(1584,1711498158918287452),(1586,132506990280815),(1587,132506520682669),(1589,4686035998007800537148),(1590,11843318628470455828505),(1592,2576128491667288936085706539925510),(1593,37782916796561984982482973),(1594,37783433282889047305846804),(1595,1148553159742546110),(1596,9408965512754617630815),(1597,1058471818326024355),(1598,10920940922624901677064),(1599,12101519022649772417032),(1600,1540282755446382617),(1601,9408852908468806017184),(1602,114860497212360430753120276),(1603,1139531664889217068),(1605,1053962173935091798),(1606,1876180),(1608,13577312600539970150445),(1609,10920981424784978247705),(1610,135254963388480),(1611,10920940890739064463368),(1612,131953811390528),(1613,10957874945921974403120),(1614,111225344855152482161369129),(1615,124825649627337670324174870),(1616,4169401056554209484825),(1617,2251540604600547894077766844416004),(1618,14130777986340447813677),(1619,4685738720845612875784),(1620,193138594917351632440735694852),(1621,106179065807071620372715647736749119029252),(1622,1139534411319984213),(1623,20771662138204163540983986758116253702),(1625,12101573072442370629657),(1626,10330613552982870097937),(1629,137451705688218),(1632,1139548708125474840),(1634,1507475),(1635,1126035161202704531),(1636,137455463973027),(1637,139104395952301),(1638,34155733455305280319725593),(1639,16980345051),(1642,34155733455305280453943321),(1643,9372085528807870210174),(1644,5152326288631123639267378678013977),(1645,5111761468819357388612169588088857),(1646,12349317267),(1648,131953744650352),(1653,123314344747336099095494722),(1654,13134550210374361849892),(1655,4685968447862754517079),(1656,9372054006909886062790),(1657,14093884491596093177915),(1658,1139548160047816861),(1659,12544222866021097381913),(1660,12654930360857413599273),(1661,14429986969),(1666,1932097572764876832),(1667,1008892082800304153),(1669,107598382910851810972770345),(1671,1265567026803023892),(1674,3726679198785180246041),(1675,1612345298226176041),(1677,1022612829910598193043928178770),(1679,1080992568060772464),(1681,977386678698819648),(1684,139103993372892),(1686,1080969475564830879),(1687,9224362949183414198299),(1690,1531277205727518740),(1691,1261030437799796758),(1692,1072087508416955247032837283848),(1693,14093884496544566927454),(1694,13577312604388260708393),(1696,1053962173263708200),(1698,12349407272),(1699,14130701413602044952646),(1700,1212563),(1704,1769687),(1710,11806208974139200626713),(1713,193520556695584),(1714,9224480020230516654214),(1722,10920940892388331929605),(1723,1148555909394112725),(1724,11806353092076257107997),(1726,13134568226422339739683),(1728,864785694038827049),(1729,1148555360443678783),(1730,9335119940178143903772),(1731,1139541013222342768),(1732,1139541012483776624),(1733,89070979162196),(1734,8892344075504718553248),(1735,129755257798720),(1737,1139548708125802560),(1738,1139548160853319900),(1740,1135035763589218428),(1741,10920940892388331905032),(1747,6287740115727709995855576563843076),(1754,564532698138107373520033136656),(1755,425883413369146834369548369936),(1756,801736952550572195),(1759,1085493418639671340),(1763,1008895386972848156),(1770,17047117950),(1771,1396172513494917161),(1773,10201759768),(1776,11806353092076122800153),(1777,96717644530287597777657881),(1778,1540287703248707609),(1780,10920927390935567114248),(1781,1148553161084854494),(1782,886468435123296013548869959702),(1784,1711436583582261277),(1785,140202028310681),(1788,14227898452),(1790,105014636109986),(1792,1876037),(1798,37783433354953238614933524),(1799,309519165702428369790238531609),(1800,572019281995718697),(1801,1531270608053239813),(1802,572010484828954649),(1805,1286291),(1806,828756900308156444),(1807,3468379745758382276633),(1808,309521886228275893918706802729),(1810,13577312601638340780073),(1811,10330559522982555000857),(1814,2535603290470878943056946704973884),(1815,468430991934144537),(1816,25692699239097478362071048),(1817,1761473),(1818,1843415),(1819,127006881939618),(1820,107599010100150317097525289),(1821,1085473625417818272),(1822,1008925627771191448),(1823,123159530897560),(1824,435579043897361967706576557386363562205190),(1826,7261734063094273548142895705088070),(1827,2892057),(1828,309521886228302930912586727472),(1829,609131789255725619103550439576),(1830,1062978170289602773),(1831,59489240989777104305813159375188410409),(1832,14130714927699797540944),(1834,1769950940862922756),(1835,13577312605487772475433),(1837,485941997397844202081923952457252782260228),(1839,10330361346456203501573),(1840,9408852907919050186912),(1843,2941239),(1844,33249297426078882578448425),(1845,623990693146779118587936481305),(1846,4169428086951154196500),(1847,1126004372997906579),(1849,1532073),(1850,122060220833990),(1852,3023169),(1853,2292179711696774671144140467994649),(1856,1148555360443678815),(1857,1139543212245614718),(1859,2089153),(1860,13221912710),(1861,11843278096073809510408),(1862,107598235323386772274356229),(1864,10920981434130827083801),(1865,30527148017367840857464854),(1866,139104999973077),(1872,1589788262325731336),(1873,10330613578271906013204),(1874,140204712804530),(1875,1126035161202991282),(1876,28412966863725374375903252),(1877,5172633493308537641615927313563680),(1878,11843318662559813140528),(1881,16980336853),(1882,628950013407461923093472321662),(1883,2810197),(1884,1616842849465811012),(1886,1745049),(1887,15975389300981395390489),(1888,13171484201777543544857),(1890,1876053),(1892,16980590701),(1893,1860043277261791314),(1894,1535775305850306585),(1896,3468402264857574424596),(1897,1589806406616612896),(1898,116561118265408),(1899,13245334262555582586950),(1901,11806353092076257017881),(1903,193138594917351635189179219972),(1907,1540282755446382662),(1908,1582216129874555527191914881269764),(1909,16980467941),(1910,9372085532107076313286),(1911,1253524),(1913,140203907670230),(1914,1585329197751713824),(1915,16980418772),(1916,15973802150),(1917,33249297426094277889024025),(1918,11806479192865823391789),(1921,14462814860124271362078),(1922,1212474),(1923,12101573075742046683144),(1924,12987070831177568067609),(1925,19647332235236435579551752),(1927,17114341545),(1928,1711436585461702716),(1930,12618144960201368461334),(1931,16510165145),(1932,14497095849),(1934,17114529976),(1935,14295695513),(1938,17114603673),(1939,38388006967746293205024816),(1940,1148541614467629206),(1942,118780098020886115820675078),(1943,16510361769),(1945,1711436585058664493),(1946,120960709206164),(1947,1892521),(1949,129672974350054076610584614),(1950,1148555360108077215),(1952,1139548160853123229),(1953,132504104542374),(1956,15385147566806989971476),(1958,93700237207002643710754857),(1960,76473302856242410617045036),(1961,1053967671761666148),(1962,1139543207413219352),(1963,14020097521897922068509),(1965,14056563113100126093320),(1967,105565130080320),(1968,105565130121280),(1969,4685909891718796591129),(1970,1878069772278399036),(1971,13134644792563942072356),(1972,8412399913481976782872),(1973,8117540287063797284998),(1976,16980590685),(1977,139100973129882),(1979,1053962173263577112),(1980,1720444883154165819),(1982,117660093489238),(1983,1507386),(1984,101163458895933),(1985,5756068751471416713240),(1988,37783101313559910164963353),(1989,12886114368),(1990,7084252354570109820987),(1991,37782916823603376439337020),(1992,77078245480485829444559047),(1993,1148555360442638431),(1994,2924887),(1995,75566940505900969258008722),(1996,77078356178969069801488606),(1997,9408979023553634287838),(1999,1720444885033402462),(2001,3800484190580992409625),(2002,262473817026211139639362863110),(2005,1589822351347335190),(2008,1585320401322909713),(2009,12544240887016877957145),(2010,572019281996030039),(2011,117659757854806),(2013,1531279404348096532),(2014,15975348768584749072420),(2017,1603340847884836900),(2018,139650325954686),(2019,139649319411838),(2021,1144042962843959422),(2023,56630687637529),(2024,14429790361),(2025,2023550),(2026,9371702663457995939865),(2028,139105000054957),(2029,16175161573),(2034,36875853451942888619786265),(2036,10367507065323370291225),(2038,106114818744473),(2039,135802639327385),(2040,1769598),(2041,15100879001),(2044,1945652901263851588),(2047,2287567419519688425480),(2050,631425591254402086266342809625),(2052,17114816570),(2053,1148553159808393279),(2058,138552693194852),(2059,14020088505352818630716),(2061,14020088501504527933500),(2064,14295720093),(2065,12349366420),(2066,139105000104171),(2067,139104999923869),(2068,986392784549593245),(2069,1581219),(2070,132504104542368),(2071,15101075609),(2072,12544348973407935168532),(2073,132507124736176),(2075,8892339554859707916449),(2076,12550865044),(2078,16980590797),(2079,17114833101),(2080,14564253849),(2082,131956697014313),(2083,2023617),(2085,869290396399902854),(2086,1148522371134759059),(2088,125355600781417),(2089,8855446054062535483441),(2091,1581240),(2092,139102516633757),(2093,140204578537635),(2094,1396172513494769686),(2096,11437783059903021563954),(2097,76473192162267170082062360),(2098,1441205211435065373),(2100,75566940483363176556175494),(2102,16980476091),(2103,72544035643007747563986972),(2108,37783433377473436244942930),(2112,188030850342919),(2114,12618144956902162473030),(2115,123157651538016),(2116,1139548158436941981),(2123,9335106465116342353948),(2124,13134644787066249257001),(2125,1720506457818644542),(2128,72543445158030259979558956),(2132,117661972070486),(2133,16510550169),(2134,1026915278745280556),(2136,1878068670753316884),(2142,139104731414715),(2144,15033852000),(2145,11806479192865823367209),(2146,7932942211147155800211),(2148,1286297),(2149,828743703685767229),(2150,1053962173733765266),(2158,15302287460),(2164,8855504637150434468012),(2165,12349243450),(2167,940928126220059082455077322793),(2168,14130669882906021011494),(2175,139650326012030),(2176,139649319379070),(2177,17046904958),(2180,9335106465116410019864),(2182,626473226007224546031413117084),(2185,16980345019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319c1d682f7043d 0xdfc325813b05a6 0x343c10f404d8176 0x103405d804d04e2) (w 0xb847e98d6500da 0xc1358e730a16 0x5419f8341183e 0x9044028e6f2052)) (q (w 0xcac194803d0472 0x5617083470026 0x10141a3834100a5 0x5417083470656) (w 0x386c42340158026 0x25b4499803d80ae 0xd0419f80150df6 0x1b42009c0030026))) (q (q (w 0x2ba200ac6c1096e 0xb8402a404d89e6 0x31428c8ed080a7 0x2d744e580531242) (w 0x1bec21c843708fa 0x14e0018fd313c6 0x10e419f8a3b05f1 0x20146b2406b832a)) (q (w 0xb84737806b1b6e 0xfa4034806700ca 0x1bec46783f107de 0x273c0018fd313c6) (w 0x31417c406b80a6 0x65403589210682 0x4c21c8053139e 0xd2408d4013868e)))) (q (q (q (w 0x272a009c01300a7 0x2152035c4371dce 0x177c84c81df1f7a 0x2ae2658bf6810f) (w 0x3cb472a81cb0ee5 0x2f0475b8450816f 0x1ae21c806a81f3 0x40e37786fb1309)) (q (w 0x1b2c39982e10029 0x42e2868134802b 0x3e5a088c00d10a1 0x1034088411f8016) (w 0x40f438a85ff0223 0x1cc438b8c770273 0x190429d8b368277 0xd2400a898482b7))) (q (q (w 0x4c4fe83470026 0x58e1a48102802b 0xcaa00ac013002a 0xd244c282e11102) (w 0xd1c001847d1fa6 0x58c00a84ab0026 0x195463c40158026 0x4ea0b1c6950b0e)) (q (w 0xc3a783471fa6 0xb840294015802a 0x1e2c7e54015802a 0x40f438a851f00a7) (w 0x1d3c1a382e10e2e 0xd244c38013143a 0x1c520b3c003002a 0x4434092903d00a6))))) (q (q (q (q (w 0x11f40b382e11ee6 0x4c50e874f068e 0xc00a8349130e 0xcc4199895c8027) (w 0x14e09e82f2802b 0x4f62cb83eb12b1 0x20d445f80e30ac1 0x293c20c88450602)) (q (w 0x1b843f087e30fd2 0x142c53383890d56 0x14c46c64167832a 0x70e39786710222) (w 0x59a0e3c0e304ed 0x4f20b3c0130006 0x1f8444983871aba 0x1aac602413d8026))) (q (q (w 0x4c0ca8a670712 0x20c4796882c8397 0x5742fd81cd0aba 0xa4c35141cd89be) (w 0x83e3e0889e841b 0x70e0e1852114b9 0x2aa118ca6b0e11 0xc447be42358c92)) (q (w 0x358c0b3423b928a 0xe243f488450483 0x38d40238243832a 0x251a023c23b0026) (w 0x8ce5488233046a 0x384a106c20d0709 0x60408b89a31e5a 0x11740e1872d041a)))) (q (q (q (w 0xdc44c789770102 0x11940018fd30026 0x22e449f88b7083e 0x46c02a86fb1522) (w 0xb6c16b82d903ea 0x290c5e7830505aa 0x209c40f87eb0f9e 0x192461c894b1bca)) (q (w 0xc7e9801308fa 0x251c0728a910956 0x2f3a106ca910396 0x1f8c5278a630cf6) (w 0xa9c30f83870fc2 0x4c52b894d0d16 0x8d610680031fa6 0x253416b875d0279))) (q (q (w 0x295c45b893b127e 0x3f4c00982350236 0x73209ec20d0006 0x1ffc19083232102) (w 0x10e41d287d31486 0x387c7f287c70f9a 0x12ac07282d70602 0x3f4c52b41cd88ca)) (q (w 0x11a11ac003041b 0x59c4944047827a 0x4f649089271c6a 0x46c0e6c6e30399) (w 0x9161e98bd68477 0x11e0238a911229 0x94614f8e8b2185 0x288c826837112ed)))))) (q (q (q (q (q (w 0x236402b886d019e 0x18bc31e8c8a84af 0x70c2b2872d0d36 0x263c4fb897708ba) (w 0x15414f808706e2 0x1bec170825712c2 0x27da12dc8d90236 0x89c05182690392)) (q (w 0x25843e98b170642 0x2ea4149829f0f8e 0x96c37182d717c6 0x27e402181f10bca) (w 0x3c432480ab1872 0xc7e9801308fa 0xbfc0e383008393 0x20438480190d56))) (q (q (w 0x1544b0898f0c3e 0x235c08d82e104ae 0x3c4439d875f11b2 0x42a200cc9ab1396) (w 0xfac00c86e30f0e 0x293c3dd8a630b2e 0xaac1c387e10fc6 0x11f40e48e3513f6)) (q (w 0x11c0018fd30026 0x7c42f282508033 0x9020e3ca030086 0x1fa442281c7032a) (w 0x258a0e4c0132186 0x4c121424194e6 0x71c33987a68487 0xc7f882430482)))) (q (q (q (w 0x154a0e3c6fb0026 0x1aa42348e8d0b1a 0x3fe440d8855113e 0xecc2f5859f0f6e) (w 0x273c46d8aa91406 0x7241708243135e 0x19cc7c88c388393 0x71c0e4425195b6)) (q (w 0xc7e986fb04a2 0x30043328a36838f 0x122c20b8503076a 0xb640c880f30912) (w 0x2ea451483850d62 0x293c42b8a430fca 0x1ea43d587ad01c2 0x10c0098219090a))) (q (q (w 0xb7a079c5e503e2 0x1bac3848ae10be6 0x1f4c53187e102a2 0xaa414c87c7149e) (w 0x3cc5d485030a2a 0x273c4d78a03021e 0x1b8c53382d711b6 0x19143d741518026)) (q (w 0x28f41469033059e 0x1cd42e88247186e 0x94435784b90dee 0x54456d86731872) (w 0x71c08d86e314ce 0xc7e9801306fe 0x59c4fa41518402 0xb6451b41679396))))) (q (q (q (q (w 0x165c1f58d7505b6 0x298c3d68ba91e22 0x1f843f187e5149e 0x280c1c385e303e2) (w 0x273c46d8a0520a6 0xf8a0e3c201135e 0x10c2f6807d040e 0xfac40387f30796)) (q (w 0x1fec3cf8f110b2e 0x1f943f38a630f5a 0x71c1c385c50fc6 0x26bc4e78a0520a6) (w 0x54410080130486 0x4f4023801902ce 0x1f60638ede8033 0xe1407f83050302))) (q (q (w 0x209c3f5875b0f9e 0x152470f8c8105b6 0x263c4bb80810386 0x275c14f805506e2) (w 0x10c20988e5136e 0x12ac009847d1f9e 0x8ec17086fb01ca 0x30e42bb80130006)) (q (w 0x4f60018fd30c92 0x5463f890c314f5 0xe8407f82db00f9 0x1e045e7830500d6) (w 0x1f94527881d012a 0x6040c881510fc2 0x39425580131e16 0x15dc0e6811b0086)))) (q (q (q (w 0x1ae09e80030026 0x11a03ec1610ab9 0x127a035c01900d6 0x11f407881cb0ab2) (w 0x64023806b0956 0x192461c845880d7 0x1d0408b8b66827b 0xb640f688071016)) (q (w 0x3c442cb83eb05b6 0x298c3c08bcf060a 0x1f843f187e5149e 0x24a409e892f0fe2) (w 0x22cc49080e50396 0x64255806b123a 0x401200cc0470026 0x11e4a781bd0c92))) (q (q (w 0x323450783b30771 0x11944a7847d0086 0x1f7428d406b81ca 0x1ac4fe41218242) (w 0x5463b482e11c6a 0x366c07f81ed0fe9 0x4c02185ed090a 0x1d4c5d781678556)) (q (w 0x301c5e787cb0f9a 0xb5c71a89fd01ca 0x28641558151130a 0x4c3b4894f008e) (w 0x5464df89df11d6 0x24c40dec769129d 0x3a2c1c241c38032 0x219c8628882838f))))))) (q (q (q (q (q (q (w 0x71c14f896b00ae 0x17944fe8fff01be 0x24c450a8fcf03e2 0x94426b41c98086) (w 0x11f407881c915b6 0x281c0ca8fd30026 0x2d4c0e1893102a2 0x1cf20e4c0030032)) (q (w 0x283c5cd8b6703b2 0x28c3a98baf0eca 0x38414982a90532 0x25ac3e587cd01c6) (w 0x22245d48fff17c6 0x11f450a81f10bca 0x26fc4ef88eb0026 0x9b2051c04305ae))) (q (q (w 0x40cc1678c590cea 0x17441238d99051a 0x94439a86f7147a 0x30e426b86af0972) (w 0x3c40518adb0ce6 0xc7e9847d06fe 0x26141008a07032a 0x24c40a881c90147)) (q (w 0x70c66d81c30032 0x24c40098151140e 0x186c27040198032 0x38e0e5824281c3) (w 0x121a0a8c6491871 0x2ac09e41c39ee2 0x2a4448a864901e2 0x7260018cad027b)))) (q (q (q (w 0x72e48b903f0a11 0x245464680e11255 0x24bc7e9847d14ae 0x1d3c65681cb0392) (w 0x73600c81c98006 0x62c43583a91871 0x954006800f111a 0x2a4429386311a82)) (q (w 0x1a0c0ad87130e2a 0x30dc6668d4082b7 0x40f438a8d870c6a 0xc3a787170a4e) (w 0x1fa42a48d0483b3 0x6542ff83890e5e 0x295c0ec8a011ea6 0x13ec81e87150026))) (q (q (w 0x3f4c3a787170a4e 0x1d444b442078006 0x25346c481950086 0x4643a1423b940a) (w 0x3d4208cc609128e 0x414408c8ccd01c2 0x8d42d580130476 0x1c5481e8527040e)) (q (w 0xc3a7815b0e2e 0x1ddc68540e18032 0x73407041198bd2 0x9543188a0c81c3) (w 0x18c4502415b9b0e 0x19cc4964207986e 0x245c273818b0e5e 0x40f45898d850a7e))))) (q (q (q (q (w 0x2a4448a87150e2e 0x1d3c23e8fd3125e 0x245200cc0030032 0x3f4c00c8a57199a) (w 0x73407080031252 0x1a6421284608033 0x159c51e8a950b32 0xdd2070c6cb16ba)) (q (w 0x3840b58a950522 0x3863658b5d0ace 0x22a20c5c6670711 0x118c35884c501be) (w 0x19042fe41cd8026 0xdcc51c84cc8477 0x159c6f58b5d0956 0x442121c23b0d96))) (q (q (w 0xf3c26286bf08ea 0x8ec121837502ea 0x2a541488deb1786 0x8ee5ae85670d96) (w 0x18b2070c0e1166d 0xe12117c0e5045e 0x204c3164197832e 0x62c85887e28487)) (q (w 0x8ca0c5c5190712 0x2ea2123c0f1004e 0x27e416b8e270f8a 0x2ff45d442558026) (w 0x1df43bf8a4f1486 0x31400989f91c4e 0x11c28c8247004e 0x5443248a910156)))) (q (q (q (w 0x253a013c57701e2 0x3140c542478316 0x96e0098019030e 0x96c50c82ab032d) (w 0x4c0138235048e 0x9e00c80c5030e 0x65e07882550465 0x4c16b80e51151)) (q (w 0x3c40a9811b032e 0x1d3c11d857708fa 0x641bf81510006 0x10c0e34197804e) (w 0x251404c81f10556 0x3e6204cc9fb13f2 0x61c0728ea90a92 0xc3a78fd3018a))) (q (q (w 0x4c11a809908ca 0x65c71a8019030e 0x182c4fb4099804e 0x272c4d589fb128a) (w 0x314117423b91ae 0x8be11d80030e9e 0x26479b8c8d1c6a 0x65c013801908fa)) (q (w 0x2660628a86804f 0x131467b80df0485 0x65e2b68475039a 0x258c5218bbb18cd) (w 0x3cc713829f0efe 0x236c50389470a32 0x3ce06289af139e 0x215c1498c651451)))))) (q (q (q (q (q (w 0x7c43be81c7149e 0x19845de80430bca 0x4c0718197129e 0x3f4c00c80c5030e) (w 0x9c00c80f30006 0x2852079ca91079e 0x123a0cbca0301c6 0x14641d987b71036)) (q (w 0x236c5038a01128e 0x73606289af139e 0x62c11dce6b129d 0x4c0cb80f3039a) (w 0x9c00c80c5030e 0xdec4a340f39522 0xa7c0e341979402 0x259402185e503e2))) (q (q (w 0x93c1c241c79292 0x206c40b87eb148e 0x2f1c53f83b3126a 0x61c009859f1a2a) (w 0x4c0cb81c7018a 0x65e001874f030e 0x252c5058d151405 0x1d3c51f8b13032e)) (q (w 0x9c00c800301e6 0x135c36840f39522 0xc7e9847d01e2 0x3ce01380f3032f) (w 0x281a0e3cac90711 0x3140c5824719b6 0x28120c5c013030e 0x71a0e6c9470d26)))) (q (q (q (w 0x3e6c2a481cd0a1a 0x640c380130316 0x3cc01380031fa6 0x2c7481940f3846a) (w 0x1bdc3c08c370fca 0x8cc35782511c4e 0x61c00980f10ce6 0x9c0018fd30032)) (q (w 0x7320e3c4ab01e6 0x9c00c81c71e6e 0x28f416741c781e6 0x1cd45399033051a) (w 0x12e4533823b1b32 0x1b6c37786fb0dee 0x2a4435782511872 0xdfc56d85470ce6))) (q (q (w 0xc7e980190026 0x25a20e6c1c701e6 0x1f941c28b41053e 0x2ef468a8781141a) (w 0x3140c38013129a 0x14340c38013048a 0x71c0e682350316 0x156200cc0270032)) (q (w 0x64079847d01e2 0x3f4c3694019804e 0x1e1a079c003004f 0x293c53183010d56) (w 0x1c3a0c5c7e10fc6 0x263c33b41c794ca 0x7dc50841cd80fe 0x3947e78a17191a))))) (q (q (q (q (w 0x10c71a89ff08ca 0x11f43248a5712a2 0x270c4f188ef0026 0x7de00180191fa6) (w 0x26f449981d91421 0x1e043d68be70086 0x25b414f83850fca 0x1d3c52b8b1312a2)) (q (w 0x28240ca80e3143a 0x647e9801303ee 0x147c7e540e38006 0x76638b85ad0c72) (w 0x1fa4422850d17ad 0x57c0ca80130712 0x7dc50480e31436 0x25420afc0030032))) (q (q (w 0x38c50d815f199a 0x6400181f71412 0xf601e896c8033 0x36fc2218fcf0825) (w 0x46c5548e3502a2 0x11c1a0833f066a 0xed41d140e39522 0x2104604848f1ac6)) (q (w 0x1dfc3c08a4f1486 0x4c15f8bb90efa 0x57e51d850b032a 0xcfc12081f785c2) (w 0x6419f84430032 0x2aa400c83350236 0xd0419f83350236 0x8ce00c80e31522)))) (q (q (q (w 0x8643d88baf003d 0xa7c50a85e503e2 0x1bec170896b04a2 0x3f4c00c84ad14e6) (w 0x135c4a780430006 0x654548847d01e2 0x283c0018ff1140e 0x7e00c80e30466)) (q (w 0x38e4b08fcf1269 0x38c12b8fcf0d15 0x4f40a880ab0826 0xcd408d80f10c92) (w 0x11c00c8341067e 0x57c5b140479522 0x13e418240ab8032 0x221402181f10172))) (q (q (w 0x57c02b8a031b8e 0xb8400c83410026 0x2e40af89288173 0x2ac17080190682) (w 0xd0402382510d16 0x46c17086fb067e 0x2a440018fd3066a 0x2ae02381970032)) (q (w 0x1d3423385f107f1 0x21847fc83e7109a 0x1edc21e880110aa 0x285453f80430766) (w 0x26fc4ef868304a2 0xc7e988eb129e 0x71205cc2e10df6 0x27f407884d71f9e)))))))) (q (q (q (q (q (q (q (w 0x2e64a7847d0172 0x46c19980a31261 0x2a444a7801f0172 0x7e02380ab0032) (w 0x4c5b18cd512d1 0x141c00c40478032 0x4c66a892e8147 0x11c0fb8c108157)) (q (w 0xcfc1a08e350146 0x3cb471840b98032 0x7b40f490ad022e 0x10c2428063191a) (w 0x256c23280e50bda 0x11f44b088bb12ae 0x38c2071c2ab0026 0x2aa4796813d8766))) (q (q (w 0x7b40f48c8d022e 0x17b4021848500c6 0x20ac08bc46501ca 0x48412b87df073a) (w 0xaac009847d00ae 0x249a071c68b01c6 0x24744598921022e 0x1f5c34582ab01c6)) (q (w 0xcfc1a0801308fa 0x38e00c82e1169e 0x6402b83410039 0x6419f804703ee) (w 0x740558928803b 0x38c00c83410146 0x6419a811b0172 0x1a9c220401d803e)))) (q (q (q (w 0x2c5c5318707008f 0x27f452b806a8147 0xb840018fd31c6a 0x39cc66a894e80d7) (w 0x2864009806b140e 0x2ae18883f280d7 0x4c71a8cd5140d 0x40205cca19129e)) (q (w 0x1d4c5d7804302ce 0x3945e787cb0f9a 0x2ac4a780b913fa 0x1ac08d833305ae) (w 0x26fc4ef80190026 0x7400f8a1911d6 0x7e733874c803b 0x6a035c9b90a7d))) (q (q (w 0x3f4c170811100a6 0x1c5c2938715207e 0x6e00e80030e9e 0x3624446863112d1) (w 0x1d0c7a88cd500a7 0x4c00d811b0662 0x4b438a903f046a 0x6438b852711fe)) (q (w 0x6e00e80030e9e 0x1c5c81f8e3500d5 0x54c117406b85c2 0x6c03581310392) (w 0x74001874f046a 0x2ae078847d0032 0x1ac05584d715b9 0x1d3c00d847d01e2))))) (q (q (q (q (w 0x1cba035c003003a 0x17a4273838d087e 0x24ac4918d070556 0x18e40e58915125e) (w 0xcc41998b131606 0x8d4009811b09c6 0x182438b903f1fa6 0x743a780190e2a)) (q (w 0x6e035801b0006 0x760a58093028d 0x1ae01680310441 0xf2055c9e10b85) (w 0xc00c8a1d067e 0x3ad438a403d8036 0x336405ccf410e2e 0x3f1c47f89511412))) (q (q (w 0x6c009803d0e9e 0x33c423403d8006 0x2d4c0ec906c81c7 0xd0450e833d12da) (w 0x6c00c803d1266 0x33544a841178006 0x4c5898e731436 0x25b41a08b53143a)) (q (w 0x45c5048019067a 0x6c001803d1266 0x28743a780148027 0x640098987066a) (w 0x250a009c0030036 0xc445154015a042 0x152432a8efa8033 0x6e1a3900b0e62)))) (q (q (q (w 0x251a01ec0130031 0x23044a341178ec2 0x4c7e9803d1286 0x6400a403d8e3a) (w 0x250a00ac3490236 0x3edc17841218032 0x36c1888ae719ba 0x1bdc74486c08263)) (q (w 0x3cd42528525181a 0x22e44a284c908de 0x36c38e8fd30262 0x189454889488263) (w 0x1b8c5e781310e12 0x484810811b05ae 0x1f843f18a4f14c6 0x540ca833f0712))) (q (q (w 0x24d200ac1bd0026 0xf400980150032 0x663778d94802b 0x48201ed0210235) (w 0x5437787170a72 0x178434b40158026 0x13244fa4121889e 0xb84360413193d2)) (q (w 0x71c58c414b8df6 0x132456e41518c3e 0x18ec2df801882a7 0x46c2718c068033) (w 0x59e2648ff082bf 0x12d40cbc5492015 0x256072881d012a 0x251c59f81971e11)))))) (q (q (q (q (q (w 0x1f8441e8ff109a2 0x30e44a583c9012a 0x25340b38945079a 0x1c747e980131286) (w 0x1c3c2898116832f 0x187c46387e314c6 0x1c740098943032e 0x2a4448a8935067a)) (q (w 0x166c7554117802a 0x54c4a14197889e 0x4bc2c041bd8026 0x209c3518165088a) (w 0x154477d84b50caa 0x7cc1c289a30526 0x167c717801b03ea 0x251c00c894914fe))) (q (q (w 0x2f401f8add09a2 0x20f407e81010186 0xf2404a877d0fc2 0x25341e68c391296) (w 0x1c747e980131286 0x251407286ef030e 0x15c409c872e8037 0x1c5c09d852306e6)) (q (w 0x1c747e982e11d2a 0xa9c0af803f8dde 0x253c0de89450036 0x24d40c3833d022e) (w 0x4c5488943122a 0x27c0db4015802a 0x25630b8f888037 0xd246138a65167d)))) (q (q (q (w 0x45e2638c8281fb 0x250a097c61713d5 0x2f4a0afc0131522 0x46a0b2cbcf14a2) (w 0x1fec1f241b78dc6 0x2b0c3fb41bd8fca 0x41a454c8832838b 0xb8460f902101a6)) (q (w 0x1c747e98015038f 0x2a4437d88b902be 0x72e0a9815e8393 0x72c4a282d702c9) (w 0x2a440e4811b0692 0x5944b9891482cb 0x293c3f08a6d128e 0x57c16b8349179e))) (q (q (w 0x253c0e4811b066a 0x57e54881cb128a 0x5968448b3b0e29 0xc4478e80611651) (w 0x148c6a040618dde 0x40fc38a87170c72 0x2a444a181c98dde 0x56009801502be)) (q (w 0x6a0a5c6cb0295 0x2c3408b859302d2 0x6e263856708de 0x28f40ba829100fd) (w 0x147437b8b5d0e5e 0x2dc4336814b0036 0x159c2378b0d0d96 0xe040cc401b898e))))) (q (q (q (q (w 0x52e1a48dd6822f 0x265c4aa81df1271 0x6663128ba082d3 0x38e20e5c0d3183d) (w 0x7c454141d98bd6 0x215c527865d0bc6 0x1c5c3798b8283e7 0xa5412c41f58e36)) (q (w 0x13c52581f78452 0x1c3444f87930f7e 0x144c19b86250dc6 0x102c32842218312) (w 0x3940f9422f87fe 0x1b1436389991326 0x13241e641f39fa6 0x3a5426888b48467))) (q (q (w 0x1c5c37989e48477 0x9e439242418e36 0x244a121c35f0642 0x91600189f30026) (w 0x29c2123c0c51d45 0xcf41c7424f8626 0x195c1aa4255831e 0x96e81088f284af)) (q (w 0x1c9a12ec52320c5 0x9ae1b0832302ba 0x65a138cfcf13cd 0x298c6424197832a) (w 0x17044cb42739486 0x146424783ad0766 0xf5c2594277818a 0x4742b080a701f6)))) (q (q (q (w 0x2034405878f1062 0x57420a86a90dbe 0x37c47ab83eb0e16 0x1e4c44c810b026e) (w 0x29dc13b881b102a 0x207c3bf883f0b12 0x3144c6898904e6 0x1c3a07dc1890a32)) (q (w 0xc92085c61f0686 0x26647f9893903e2 0x2ec36389930d8a 0x1ae4189899705e2) (w 0x47618984d50dae 0x4740838a71133d 0x2642083cec50626 0x1c1a083c1071d7a))) (q (q (w 0x37f4342411d9622 0x3f3c4cc41378cf2 0x57649c88fb15b6 0x19ba13bc6fd0839) (w 0x31c05b42798a26 0x1d943e78a431812 0xd8c0c98827103e 0x3944108c8106ca)) (q (w 0x1b742a784650112 0xcec07d40b78a16 0x3cdc4cc40fb9236 0x10c40e89391bca) (w 0x3945e08e311022 0x41c47d83b308ca 0x41c579815c8327 0x264c762899109a2))))))) (q (q (q (q (q (q (w 0xc440ae428d9c6a 0x1b6432483f51326 0x64a0aec28d09a2 0x264414689970176) (w 0x38d44c9415d82ba 0x328a0aec10702ba 0x32d407f82191d1a 0x1d6c3d98a470e9a)) (q (w 0x204440d881710ae 0x2672146c1f10b3e 0xa9627d850b0e26 0xa343cd8ad31331) (w 0x7041528bbf102e 0x345448d80cf10f2 0x26240a989910766 0x5744ca80bb131a))) (q (q (w 0x295c49c80430bd6 0x41c47d899b0d8e 0x173c1b1909a854b 0xf8c2bd83c714f2) (w 0x2ee465a818307ce 0x2aac3ad879b1332 0x204440d8817051a 0x10c2f5898d1312)) (q (w 0x26720c1c1c10766 0x2efc27d850b03ea 0x246c06788790306 0x5744ca80bb1a2a) (w 0x24e4255810711f6 0xa944cf86c714ae 0xfd426483d08307 0xa340c18990851b)))) (q (q (q (w 0x26720c1c1070b56 0x7d42a786551f3e 0x30e424d899f0b9e 0x3f3c4cc86c515b6) (w 0x23ec0ae89951336 0x3c544cc41f5820e 0x24e452b8f371fa6 0x1df440e8aab03ea)) (q (w 0x264406d891b1d46 0x264c1e6819301ca 0x2ec08388fb0306 0x3b540aec15d132a) (w 0x64e18889388307 0x64a0faca45132d 0x266436389931f9e 0x2b6c36c81938da2))) (q (q (w 0x60c08388fb03ea 0x1e944b7415d82ba 0x23ec56d81928307 0x5cc19541938db2) (w 0x7364c781cd0e66 0x18820c9c1070325 0x1b3c36041f582ba 0x1f3c18142a585de)) (q (w 0x3d7c15242a98f2a 0x5745778193182a 0x2bbc7af415d83ea 0xa962f285f483eb) (w 0x91e2328fe9048d 0x1b0215fc4b90799 0x3fc2167cadb0922 0x85a00cc71d0032))))) (q (q (q (q (w 0x85e2f28b4b185a 0xaa62cf81f10551 0xb5632586371381 0x219216cc4c915b5) (w 0xd742b742db8dd2 0x3ed44b8899285bf 0x26540ae8999079e 0xf3217bc107133e)) (q (w 0x5743418eed05b2 0x8ee56e823b05ee 0xab602082ad0431 0xb6632f81ef0b99) (w 0x189c12f841b0b71 0xe9c1d584a085ef 0xbe6206800f001a 0x412a17fcc2f12a9))) (q (q (w 0xc161c9839b206e 0xc12196cd470e55 0xc641658ff30446 0x2d2c52a8fc28447) (w 0x88e11189ee860b 0x134c1a2c3190db1 0xc644bf86d686ab 0x1f32111c22309a6)) (q (w 0xd7e2a787cb1e76 0x225a1b1c35513dd 0xc645384365994a 0x85460b8a4886e3) (w 0x39c33487b30ffa 0xcb43b5886110be 0x153c1e48d17060e 0x133c4f489e706be)))) (q (q (q (w 0x234c4d389c709aa 0x7c42cf81df0bd6 0x5d44bc80490dd2 0x27cc18c839506d2) (w 0x257c149894306e2 0x68c0a78075058a 0x68e16682bb15fa 0x1ae41cd81051351)) (q (w 0x41618c86d90da6 0xc6456689ed0346 0x18ec44b89f08347 0x7c42a785bd21e2) (w 0x3f4c36389e913ce 0x2b3436989ed205e 0xd544a181a313d6 0x68e18c822306c6))) (q (q (w 0x2ddc08981151955 0xda2089c6e90646 0x6be1cd8393035e 0x2fc2111c5130215) (w 0x77451b42bb89e6 0x179c0ae42c583ae 0x185c2f385b0865b 0x2c5c0ef819886c7)) (q (w 0x9ec042437194c6 0xe1c109821b02aa 0x2432042c7b30fd6 0xc7e9427b802a) (w 0xe0635e8fec86f7 0xe8637c86f717d5 0x5621d1c2e510d5 0x77c110415986c2)))))) (q (q (q (q (q (w 0xd862868a9a8443 0x168c0f4822b039d 0xe9631c8bea83d3 0x4661518bb30231) (w 0xe8e57283a305d9 0x10ca14dc29b0431 0x1ba457143b98672 0xf2e30f8c9c8777)) (q (w 0xf4637084ff0e0d 0x24321d1c30d0745 0x285c1e9c013049e 0x27b41d189990006) (w 0x285c1e989ec87ab 0x148c1d243d38006 0xf5438b8715207e 0x26640018a170dde))) (q (q (w 0x54c4fc43a58746 0xf660ca8c0707af 0xa7c48689810662 0xdec1ea8ac504f6) (w 0xe8c4cc8003142e 0x27e21efc3a512ce 0x1ca4070892d0e3e 0xa7c1ef8a030a56)) (q (w 0x259c562890d04f6 0xdec4c086ef074a 0xe8c4cc8003142e 0x1d841ea40e187aa) (w 0xe961d189990006 0xa7c1d283d91405 0x38450a833507aa 0xc50b827b1302)))) (q (q (q (w 0xe961d18999121a 0x1f845278f4d07ad 0xf541a482d714da 0x26040708a15066a) (w 0x24340018a1704f6 0x181a1ebc3a31332 0x2fac1d086710c66 0x5f405d8e610a52)) (q (w 0x284c021810101fe 0x1f8419087f1044e 0x1f3452787d3175e 0x27e45e780e50f8e) (w 0xf5c50184d10036 0x243413d83a512ce 0xc50b834905ae 0xe8c4cc833507aa))) (q (q (w 0x26040708a150dc6 0x26641bd83d5158a 0xb84753401b8746 0xc50b86fb06f6) (w 0x38600d83a31332 0xe8614f80431839 0x243413d80e5030e 0x26640018a171e4a)) (q (w 0xe8213dc9f90746 0x63c4fc815f01ca 0x285419f827b1406 0x285c37d81c712ce) (w 0x2664070837b0006 0x2394810892d0746 0xdec562890d0036 0x38401f83a31332))))) (q (q (q (q (w 0x26640018a170036 0xe8c4cc83d30746 0x38618a81ae8037 0xe541cd82cd06d1) (w 0xdee1558de084f7 0xda201bc6e1006d 0xb0e1cd83950586 0x18121d0ced317ad)) (q (w 0x1b8c1dc43a38522 0xb9c026832a874b 0xba402643b98016 0xee41458329064e) (w 0xa2e37d87310e66 0x6bc1ca82c906d1 0x95c63842c9862a 0xc5629a840c85d3))) (q (q (w 0x31f2194c6b51625 0xd1c5e743b98086 0xc56291831487a7 0x23521eac0311e85) (w 0xbc79443d785c2 0xc3417a43d98066 0xf965a388e487bf 0xfae0198031168d)) (q (w 0xcc01885e507c9 0x21e400188f087cb 0x2400383d51522 0x28bc37d816287ab) (w 0xd1c1a4879f1082 0x40403187830f02 0x1d4036844f032a 0x24003884700ee)))) (q (q (q (w 0x18e07280031fa6 0x4c4238f251161 0x2400388870006 0x76c72d884c82c7) (w 0x3e8c1d9861b03c6 0x87400d88e1117a 0x233c0118f3715e6 0x394018802d1192)) (q (w 0x1aa0f1c013118a 0xfb645c821d862e 0x1c0018015108d 0xc6c03543f38012) (w 0x1ae43c83f31162 0x142c83c88d1090d 0xc3418f43f78766 0x6c7e783ec87f3))) (q (q (w 0xf9403143ed87d6 0x21e41f982ab0086 0x23a41f68009000e 0x4c18688c480c7) (w 0xfb60048007110e 0xf3a202cacd0035 0x19cc00d43cf8b8a 0x103e2e7801a881b)) (q (w 0x6a209c5d50035 0x176400d44158ba6 0x10662e2867c882f 0x6a20dc6c50035) (w 0x1b2400d441d8d9a 0x7ee0fd801a883f 0x6a219cadb0035 0x269400d443f9872))))))))) (q (q (q (q (q (q (q (q (w 0x110e71b801a8883 0x22a22acd1b0035 0x3be400d408b8b8a 0x11fe79e801a88af) (w 0x3e6a240ccf10035 0xdb400d44838b8a 0x122e79b801a86db 0x6a0ffc5c503fd)) (q (w 0x19e400d448d9de6 0x127e2e28a7e8923 0x6a252c5c516c1 0x171483744ad9576) (w 0x7e60fc801a896b 0x1162235c46b0035 0x171425144598b8a 0x946128801a8947))) (q (q (w 0x6a25bcc4b0035 0x4dc00d42cf859e 0xe8e2e283a2826f 0x23a200dc3eb0035) (w 0xc4c43d43d587aa 0x3f4c00d8fcf0daa 0xc42383d910da 0x20e4004800710f2)) (q (w 0xf6660c8009000e 0x3f4c52d43eb9e32 0xfcc001816310f6 0xf6410083eb10f2) (w 0xf520b1c009000e 0x2bf4265886d03c6 0x1b403b807509a2 0x1c0b184d510f6)))) (q (q (q (w 0xc7c71841e38012 0x10c42e83b307ab 0xfb40f18839191a 0x2bf443d80e508ca) (w 0x132c26884d510da 0x1b4004800702c6 0x38fc036c07700ea 0x21e203bc3ed01e2)) (q (w 0x415c004800701e6 0x2403b887b0626 0x3ed400d4077800e 0xcd401e886282c7) (w 0xf600480070682 0x218c43d84d301ad 0xbc0be818f032a 0x1c0368885005a))) (q (q (w 0x152c43640d78012 0x143c77a85491cea 0xcc46480230742 0x24003806d110a) (w 0xf41c787e9108a 0x7c471282ad01ae 0x395c34b85f10036 0x1f943f387ad0f3e)) (q (w 0xaac01e80d7071e 0x113c41c83e500ee 0x24003806d110a 0xbc26482028037) (w 0x211451240238066 0x395c056887d2016 0x3f4c1cb8eab0caa 0xc15580d7108e))))) (q (q (q (q (w 0x113c03b883907ca 0x24003806d110a 0x124418a8716807b 0xe5c6f9887b1f9e) (w 0x20e40198031108e 0x21e403b802310da 0xc60048007007a 0xc545c98603064d)) (q (w 0x46c836911320b2 0x21ec0448e15068e 0xc47da841b1692 0x221403a803d10f2) (w 0x1dc011886d00da 0x21b2018c009000e 0x221403b802302c6 0xf6004800700da))) (q (q (w 0x211c6f9806310f5 0x220c00d8879007a 0x1b444286830062 0x24003802310da) (w 0x2b1443d401b80ee 0x211c7e9843f1f9e 0x8c43688390066 0x2400d801100ee)) (q (w 0xc6457b401b800e 0x21e4016802f09a6 0xb600480070006 0x3f3c017c30d0809) (w 0xc43c802d10f6 0x8c43688390036 0x6e003800900ee 0x804004800700d5)))) (q (q (q (w 0x1e00d821d0036 0xfdc35486ad0239 0x142c2f383b30c2e 0x6e184839a8013) (w 0x1324011c1770981 0x8047e78442805b 0x21b4381884702be 0x221c0018fd3005a)) (q (w 0xea41d580f10026 0x2c4c0084031800e 0x1c7c14f82ab106e 0x1c4c01680a910da) (w 0x3c420483a915f6 0x1bbc7e98013110e 0xeac01888831d4a 0x1c0018847002a))) (q (q (w 0xc609789ee805b 0x2fca019c3370225 0x18e4cd803d85c2 0xda2035c00700fd) (w 0x1c159406d800e 0x1de003880280eb 0xdba03fc007056d 0x1c4c740a9800e)) (q (w 0x35e00389a0815b 0x49a089c00707f9 0x1c1d5411d800e 0x4be0038408824f) (w 0xe9a0b1c007080d 0x1c4e44177800e 0x80e0038c1283c7 0x275210ec00713a1)))))) (q (q (q (q (q (w 0x1c0d442ad800e 0xace0038f6a8353 0x41a215bc0070e6d 0x1c8254315800e) (w 0xdbe003889086d3 0x71a01cc0070071 0x1c0d741c7800e 0xb7e00382de835f)) (q (w 0x3820e6c0070399 0x1c13d40e1800e 0xb0e00382c284f7 0x260a003c0070591) (w 0x148c68f406380c6 0x107436042c98a6a 0x15c0b843a788de 0x420b8c00b047a))) (q (q (w 0x215c6f643ab9612 0x3e5442643d9903a 0x286a1f2c3c918a2 0x266c4878003002a) (w 0xfae10083170636 0xfb65eb88431965 0x1a021f9c3170809 0x93434743f781ca)) (q (w 0xa0c1ba424d84a6 0x1a740508179015a 0x2212050c7310e5e 0x148c1034253956a) (w 0x28243898715207a 0x10343974207940e 0xc2c584908686eb 0xc3458a8a0687fb)))) (q (q (q (w 0xc3424d82f4880f 0xc3471e4407880e 0xff418686d9080e 0x101e0ef886e87fb) (w 0x102648483131835 0x3d4429189e90026 0x924389903f0e2a 0xc50383971412)) (q (w 0x70a20ec3fd132a 0xe5c20388530eae 0x1194502841d12c6 0x281c1898ab313ea) (w 0x4c48480030766 0x212a0e1c3fd132a 0x120c25285491d96 0x11940e189470916))) (q (q (w 0x24241898ab313ea 0x282450389e90026 0xff44ca80031fa6 0x281420e89630c36) (w 0x80400a41c39402 0x46c1a381328907 0x148c2ff80b50e62 0x1c4c81f87150dca)) (q (w 0x10744b18a01072e 0x341c5048483128e 0x2b144848a0716d6 0x26540018fd30386) (w 0x81c4f441c387fa 0xe5c0e186830026 0xff44ca8003140e 0x70c12789088387))))) (q (q (q (q (w 0xff44ca80031412 0x28245308ef68387 0xc50381c30626 0x46a103c3fd132a) (w 0x1324098803f180e 0xcf424190531a0e 0x70c00c841d12c6 0x27a45b589291412)) (q (w 0xc10389090026 0xfe1fe8995140e 0x2c41708b570909 0x7c455e811b01be) (w 0x10cc1e784a31112 0x258c02185ed007e 0x341c502841d20a6 0x27a44a38b6b0032))) (q (q (w 0x81c48480130906 0xc5048fd30386 0xfe50383fd132a 0x2824001902b1329) (w 0xef410140b195ba 0xc4ca830d0162 0x251a058cadd1412 0x2bcc05884c90946)) (q (w 0x17fc6bb86c08263 0x16f456b82e31412 0xc444ca84430006 0x13241e6840f061a) (w 0x2c409884050836 0x70e1de82f08263 0x26543d58b6306e1 0x1c0c202830d137a)))) (q (q (q (w 0x251c2f58043007e 0x80e4b181311402 0x258c101829f1929 0x70a101c9470836) (w 0x10fc504420795ca 0xc344ca800320a6 0x430426483cd040e 0x106c54c8170877b)) (q (w 0x46c37d844307fb 0x10fc5028617174a 0xc344ca80031412 0x430426483cd007e) (w 0xef410181311402 0x70a01fd0c1040e 0x430401f831103f2 0xfe21984c9079a))) (q (q (w 0x128a098c07104a5 0xfe058803f0992 0xfc4a383110261 0xc3486082ec807f) (w 0xfc4f48013132a 0x3f4c797403f8812 0xb8c18482f08163 0x7403a81468263)) (q (w 0x51e15e8a58803b 0x205c3538a4706c5 0x78c1b383928387 0x67e161819f0352) (w 0x264a023cb17008d 0x3f2a0d4c6c71c2a 0x14d42918499170a 0x80e7e986d11d06))))))) (q (q (q (q (q (q (w 0x81e223850f0b11 0x171a119c2330da1 0x1b02129c4370876 0x177412940b38166) (w 0xc4c642538b3e 0x410436c436793c6 0xb2c07043bd887e 0x6b60d6803e8813)) (q (w 0xfa20ec4d1007d 0x135401f44858996 0x128e295803e8923 0xfa252c533007d) (w 0x14b401f41ab8356 0x1306297803e8973 0xfa262c531007d 0x159401f44c78ace))) (q (q (w 0x13362b5803e8997 0xfa268c569007d 0x117401f44d58b16 0x13762c8803e88bb) (w 0xfa26fc58f007d 0x148401f44e18a3e 0x13f62b1803e89f3 0xfa0d2c1a5007d)) (q (w 0x6d401f41a18342 0x6c60d8803e836b 0xfa281c593007d 0x165401f45078b32) (w 0x14262bb8540807f 0x15ca287c5770ae1 0x15dc0dd451b8aee 0x117e2bb845e8377)))) (q (q (q (w 0x14f226bc57709ad 0x15dc29f451d8aee 0x14862bb85428a3f 0x2d7a0dcc5770371) (w 0xcfc6f145298946 0xb662f182d88a57 0x54200cc0190405 0x76c0f44151867e)) (q (w 0x7a62f283b883b7 0x9aa101c5e71199 0x55408b426b8dd2 0x5563748242822f) (w 0x1c5a02ac0550515 0xb9441542438946 0x12321dccae505da 0x94620f86ef04a2))) (q (q (w 0x12364c680131201 0x14b649f8af31b69 0x4192297c4910db1 0x130438d4531958e) (w 0x14ee24286d48a67 0x263229ec6c7061a 0x3fc436c8003061a 0x3eac6b1453f883a)) (q (w 0xc344c6819501ca 0x150629f8439086e 0x1b5c1868add06cd 0x150436943678992) (w 0xd9c4e58ac51202 0x94c2f2852c86cf 0x1b1c4e58ed719de 0x10dc1b38fd30836))))) (q (q (q (q (w 0x19c03284390876 0xfc41f783e900d2 0xc4c24640658a7e 0xee403289c7061a) (w 0x19e165839280cb 0x1a647b801312a9 0x2ea43f884b7121d 0x1f543e887c90fc2)) (q (w 0xd2416b82538642 0xcd4371807111ea 0x50c82d87191222 0x9bc5d8822703a2) (w 0x23e4001891304d2 0x4c067887b00ae 0x11fc035432181aa 0x7540ff81fb05a6))) (q (q (w 0x98402d805920b6 0x89c0e8825283ff 0x1b8c19a82d70692 0x7440ff826c83a3) (w 0x23e447a80031226 0x1c5a0ffc01300ae 0x89e48886ef000a 0xb8c001891303fe)) (q (w 0x33c06a801310f6 0x8dc03541ff8642 0x9860028b3684a7 0xa4c2de8f691749) (w 0x24440ff82c1121e 0xc489832104c2 0x33c43d805711f2 0x41820ffc0d50026)))) (q (q (q (w 0x1f1a130c2d70692 0x244c0e882611eca 0x1b8c19a860905c6 0x23e4001807111ea) (w 0x4c067887b00ae 0x244c11381ff01aa 0x33c009800310f6 0x21e20e8c0d500d2)) (q (w 0x7fe0e880cf00e2 0x276696809d04a5 0x33c43c80050481 0x9b402c82d2844f) (w 0x90639f823f0502 0x2fa43d7809d0291 0x31ec4e64253801e 0x904095825284c3))) (q (q (w 0x15c17182611a5a 0x94c1ff83c284a7 0x265c2e184270b86 0x1a0c113899d0c2e) (w 0x57430480cf10f2 0x986341815c84a7 0x204436081f302b9 0x13ac274899d1812)) (q (w 0x7ce05d852709f2 0x9b2129c47d04a5 0x27609f826f013a 0xa0627a84f70d81) (w 0x1f1c3cb8a431811 0xd1c1bb8bcf0e3a 0xb064b782d708ca 0x36e2169c4ef09e1)))))) (q (q (q (q (q (w 0xb4c0bd806b03f6 0xa040a480590582 0xaa40f9841b013a 0x1a0c16b80e50c9e) (w 0x4b405d815d01de 0x24e417180d511f6 0x1194255840b07fe 0x265c113899d0dc6)) (q (w 0x33c43c805712de 0x1ac11b819a83e7 0x66e09f81a10356 0x25bc7e98e110835) (w 0x1e5c70881fa844f 0x3940bd830300d6 0x79c07782c105ae 0x52402c826303aa))) (q (q (w 0x66c113828105a6 0x1b8c4cd87a109f2 0x1bb42de899d0c7e 0x2ec255846503e6) (w 0xb8c06a88fb025a 0x33c43c805712de 0x1182077c2531272 0x12140a4803f00b2)) (q (w 0xffc02b82270502 0xb8c4cd84fd09f2 0x5ee4c980cf10f2 0x5ea025c7030095) (w 0x12a0bdc93904c2 0x1cf2002c057000a 0xd6465a8765076a 0x3d243e3877f06b6)))) (q (q (q (w 0x142c3d084691c1a 0x5ec002899d0dc6 0x23ec46180bb08fa 0x25bc0e0898901aa) (w 0x24e4067887900ae 0x12e03280ef04a6 0x2747068e010c9d 0x2674371815d0d06)) (q (w 0x5ee02b896f0176 0x5ec37986c70d81 0x5ee23a840b07fe 0x8dc0cd807f04cd) (w 0x66e0d081ab00d6 0x264c025813f02f6 0x33c43c82e301de 0xb8c0cd404b84a6))) (q (q (w 0x3be09f80cf10f2 0xb544ce8009132d 0x9844cd809d185e 0x12c067887901de) (w 0xa4c0f3857c813b 0x276413381d5132e 0x50c26289c1047e 0x522077c9390176)) (q (w 0x994095cd2d0256 0x2164727899e827f 0x1e543b9835d0f9e 0x50e16b859f055e) (w 0x1ac23084d1007d 0x99c02c814303f6 0x1b0408f8463090a 0x100411f860103aa))))) (q (q (q (q (w 0x265c2f4805712de 0x141a01fc99b05aa 0x10c421281490576 0x15c09f803f001e) (w 0x16c095403f9272 0x16602b800f139a 0x16411f824104d1 0xb8c0778227007e)) (q (w 0x9844cd896f0dc6 0x11f4002899d0096 0x15c49c8253013a 0x33c43c80d511f6) (w 0x265c3cc873c807f 0x32d4055884f0eca 0xeb444c835b06b2 0x1c1c23487c70efe))) (q (q (w 0x142c3d08f491c1a 0x1b8c130899b007e 0x12c04e8005133a 0x230c05d847d04a6) (w 0x7044c480d511f6 0x33c43c805712de 0x7440ff80651272 0x2702002c0d500d2)) (q (w 0x5dc2e0403f8006 0x1bcc378800d001e 0x1e4168404b976a 0x16e0328c0080b3) (w 0x201a03cc0651815 0x194654409d80ca 0x3be03287648157 0x1d1208fc0650ed9)))) (q (q (q (w 0x194570412b80ca 0x50e0328da6827f 0x32ba0bdc0650339 0x194774419b80ca) (w 0x6860328ede833b 0x33aa0d5c06517b1 0x1947d241c180ca 0x75603287b683a3)) (q (w 0x20a0f9c0650f45 0x194720408380ca 0x7fe03283b083f7 0x28da01ac0650069) (w 0x1942a9422780ca 0x8fe03282c4846f 0x882019c0650065 0x19408b422180ca))) (q (q (w 0x2de03280b6822f 0x21208cc0650231 0x124436a406580ca 0x13046608319010b) (w 0x10747f842418d6a 0x9860f7854a84a7 0x212131c4912155 0x272042c0031fa6)) (q (w 0xc49c409d8fde 0x34a467a800c84cb 0x107c1ba42678096 0x45405e81348503) (w 0x1384260803e822b 0x1bfc092801c807f 0x4962948716803b 0x362c00e84b1110d)))))))) (q (q (q (q (q (q (w 0xf3200ec05705c2 0x6d40364057890a 0x2642154c2c30726 0x41b44f842af8006) (w 0x1b2c26387328583 0xa26144806a858b 0xb4632286330bad 0x25e443087cf0d01)) (q (w 0x167c2ee806d0b8e 0x135c1e489eb08ba 0x250c16586a515e6 0x17fc48280e51f9e) (w 0x1a0c1a383a30346 0x1b6474389f3080a 0xc3436986c713ce 0xc3403342d38caa))) (q (q (w 0xb567e7890480cf 0x222c03b43038a5e 0x1ad435c827b0726 0xd740d182d48643) (w 0x19c4a1832112f2 0x3a1c4f9868305a6 0x1b4c36389e7080a 0x3d8c1814067861a)) (q (w 0x68c482840503e2 0x1a0c74389f306ba 0xc3436986c713ce 0x1a040f284dc85a7) (w 0x250c16583990d46 0x68c48280e505a6 0x1a0c190897906ba 0x279c36c8e8713e6)))) (q (q (q (w 0x19c18686d30d8e 0x40b426b84dc83cb 0xb4c4a182cb0d46 0xd1c0d180670db2) (w 0x1b4c363868303ca 0x27c35142d3861a 0x25e4036827b059a 0xc3403381e505a6)) (q (w 0x1b6242827080cf 0x77414a82a100b5 0x10c0f482a5192e 0x9d44af409f83e2) (w 0x24920f2c6090c86 0x2bc02641e9831e 0x175a026c3e1183e 0x27c438a903d0c72))) (q (q (w 0x9d61a7813e84e3 0x1bec170804d0655 0x74094404d8e5a 0x5cc60f8b95015e) (w 0x1bd413840af89e6 0x144c4ba412993e2 0xaa40cf817d124a 0x152436e830d0586)) (q (w 0x27cc0bc81e3068e 0x228a0b9c0af07ae 0x67e4f8812909ce 0x1aa138c30d0585) (w 0x9c414ac1a5036a 0x67c0b983270472 0x5b41384239815e 0xcac37f82390a36))))) (q (q (q (q (w 0xb841eb819f02e6 0xc4f9416d815e 0x8e619586fb02e7 0x9c64c882e102f2) (w 0x512150c2af13e5 0x1fc35041459b16 0x1fc22789ee80ff 0x1c3c2c28609088a)) (q (w 0x1f8c3f48a63108a 0x2cfc1a0818f0a26 0xd1c0568145124a 0x1341978cbb047a) (w 0x152417082a10df6 0x2bc0b682711322 0x14242168bb080ff 0x35c38184e70a3a))) (q (q (w 0xa8403f86fb1976 0x9c60b680af033e 0x6ec44380cd183d 0x8f403f8271003a) (w 0xa8437d82e1065e 0x1fe0b680af033e 0xe240c5894113d5 0xb1c48289ef01ca)) (q (w 0x279c06b80930362 0x131c65d80750bae 0x153437d804d0996 0xd040be82e1015e) (w 0x1fc26a801d124a 0x1d60cf816d1322 0x27cc61d8c291159 0xd040be854900ea)))) (q (q (q (w 0x1fc26a801d124a 0x760cf816d1322 0x7403ac3470471 0x5b44c880af05c2) (w 0x26441708074803b 0x27cc0b682ae80eb 0x39482e84568317 0x293c1768313120a)) (q (w 0xa1c1a087f10fc2 0x27bc4928e731286 0x279c05682c7028a 0xcbc65d85d702e2) (w 0x1bec02684cb098e 0x1fc00e80750316 0x15340b68991033e 0x3ab200ec2e1015e))) (q (q (w 0xaac3f886170bd2 0x13847568eda809b 0x4a416087130c12 0xd1c397865513e2) (w 0x241400e86fb0e66 0xaac17082ed0626 0x250c361803d1322 0xd0402640759ce6)) (q (w 0x1cbc32a85e900ea 0x7437d8733068e 0xf44c88e731286 0xbcc1bc89250d86) (w 0x754430404d85c2 0x1344f782810e9a 0x1cbc32a88d3134e 0x39cc4a1801d0df6)))))) (q (q (q (q (w 0x2414361803d1322 0x37e417082ed0626 0x1362708716803b 0x264200ec01d02e5) (w 0xa8200ec01d007a 0xef201ec0671522 0x241452783130296 0x8c438481951126)) (q (w 0x27cc1a483350dc6 0x1d603389910006 0x1cbc5d48655003d 0x1be403a84cb0502) (w 0xc1a489f31fa6 0xb5c4f580671322 0x744bc803d1286 0x295c4a1401f85a2))) (q (q (w 0x1fac36183490fe2 0x7c4f78709113e 0x744bc83350dc6 0x2c24443401f82e6) (w 0x26441868cc4807b 0xc345728887003e 0x7e646801f1322 0x27cc7e983d30e65)) (q (w 0x2aac52782d71ef2 0x2f5c298899080eb 0x62436386d3061a 0xc346bc899080ff) (w 0x3f4c3998a71068e 0x1f8441e8aa513e6 0x62403f89e700ea 0x2414189877880eb)))) (q (q (w 0x27bc00e897900ea 0x138427384fb0c86 0x1bcc0b289250e2e 0x27c432686390bae) (w 0x5ac144401f803e 0x1d6137809304d2 0x1fe1c9839b003e 0x2ea41c3840d01ed)) (q (w 0x224c44f8a4f0fd6 0x1b0c52b89430e12 0x2b3c4f883350dc6 0x25e41a482d7003e) (w 0x93803a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8523522113),(1,1040449),(2,864777450117832748),(3,869297543762411673),(4,563012082607071317),(6,128657491853459),(7,128657491853475),(8,131952268165232),(9,5704785945),(10,140192094945305),(12,1139543212245557374),(13,106114684625056),(14,116560783319124),(15,1067469671530070100),(16,31435797993660752312082437),(17,74356907868128918665101458),(19,1507454),(22,89070240276505),(23,1581158),(24,8855464092652247294036),(25,3501389870579092290673567386909221339546042372),(26,277327586008310771481005129734),(27,562999986905120788),(28,8117540287063797285021),(30,954869234747514964),(31,9335106465118758625376),(35,126035055102833362311913508),(36,65288783417701809146478736),(37,16980599013),(38,139104999923808),(39,742796666782169733297973993489),(40,131952738017392),(41,1139541012483276844),(42,631423776869611571027643875500),(43,14564253792),(44,1080961228892078239),(45,19948973277232295430979588),(46,16577470633),(47,8117486221324723634324),(48,140204712829097),(49,131948912050234),(50,589386341418282894916238396016171080187928),(51,132505379807316),(52,864785696656367660),(53,11678236816),(54,65592047597504429392470041),(55,1135024216435081340),(56,1384611),(57,12101573075742717829188),(58,1062954527232467105),(59,132504104607902),(60,31133492715769044853112836),(61,9298149886439818182740),(62,12913288357932669026327),(63,64080189711546898216484948),(65,2804112281281264459785),(66,101165338198081),(67,37782732347126299540922406),(68,572010484828979225),(69,1144046811872862311),(72,14093884496544566927422),(73,77077913285934373898190913),(74,37783101282034712773369881),(75,132506520494225),(76,12544348967910376710169),(77,941353489002733713),(78,1463728159052103746),(79,732891939128581644600161280023),(80,77078245480487480121458880),(81,1032479775865320711377205403684),(82,1531274456545304595),(84,140200686117008),(85,19948788832309556472315908),(86,140200551866512),(88,12953395326),(89,1126035160866939027),(90,5071196683769042097880036061577372),(91,314474552489409757186994937862),(92,9372085537605304950910),(101,11342684313),(107,12819243169),(112,869297544232247449),(113,1144003376331268222),(117,279803768465860857479978942493),(118,86871620378770),(119,1765436344710070278),(121,1507393),(124,3800484194429417725972),(125,475416127804673910423859716121),(126,563003284097818653),(129,140204577882170),(130,12953452697),(131,12886155328),(133,14020088508101261893661),(134,534845713204154164546376474660),(135,4612149939770904502313),(136,9224480051020600803506),(137,13758644370),(138,703177749821822151431014260755),(139,155998882765956126695959429126),(140,32521868449031462147208287491973818775835087413264),(141,1523770),(142,121510733242538),(143,1841997538375368710),(144,13577312604388663762992),(146,1139548151121346588),(147,14161297554),(149,1806001730732261442),(151,15771910290),(152,106114214813844),(153,250083535267877555513474678809),(155,9408897932367230156902),(156,9335178536459846762674),(157,9408979025753059868850),(158,30528513261070832101392392),(159,262470491963644309505084358662),(161,767542773920580879481858818052),(163,106115624181929),(165,1396172513696243753),(168,37783101264017565820493849),(169,17114521813),(170,115464000900465517767573551),(172,945881095376780154737839562781),(173,1139541012483276900),(174,12885819456),(175,1148556447806980121),(177,14698168466),(179,14430150782),(180,8412580083309285474341),(183,14295646361),(184,9224353924389826568355),(187,13221773458),(189,237703832053155936910962720774),(191,76473302901284455144849452),(193,15237875398275649503254),(194,1535786853474279509),(201,14497087552),(203,61149660439599434079562256816061939737),(204,940942028866989159237881798692),(205,2535603288355000432242424348483590),(206,188180789725234124029280960516),(208,19948788832312304915841028),(209,869278848238911550),(210,106113677910112),(211,9298212976966775767068),(212,74658253482938139291377689),(213,170159960996667451710346736853957298487302),(214,106113677893728),(215,869297544769175705),(217,34156213174254881670340688),(218,106113677795424),(219,12483272827),(220,5940563246247708852321),(222,1445712660359856136),(223,314473646385435442063948152894),(224,15053020599040051159106),(225,12581242475850884751428),(226,1481740909032292390),(227,1126035161068560557),(228,9408979005407195627560),(229,14295720083),(230,77078245480487476698431632),(231,124825206662251983023669283),(232,32040260867452464355491846),(236,13134644785966536302633),(237,124825317383253220443627555),(240,9298122851646504771609),(241,106114751766686),(242,7221164289406398416636419148251177),(244,7822122102126671306785),(249,30529029805961730265759748),(250,105565129965632),(251,742796666782232786991896141860),(252,108862993883238),(253,53171270007002193249724695824124190726),(254,95668787273890),(255,767553956632040315534732034052),(257,11843318657607983800361),(258,954864286542528661),(259,1585335794821341216),(262,1384574),(263,14056927926662860341289),(267,31133566489215300698144776),(270,140200685969568),(271,10330613566178083414036),(272,1393934065102628239501694128520255545387679750),(273,14020088508101597437981),(275,262470491963644302907209203716),(279,1080994217999425708),(280,37783433354935644885319712),(281,16510525639),(282,1384513),(283,32522202727454805609114326985675555213968918233092),(285,9335083944373252522048),(287,2150158270166174178968100162125830),(288,9335183026312490778648),(289,139104999874656),(290,139652205051969),(291,436896998315237401),(293,139104395681965),(294,111225344864159680141041701),(295,2089113),(296,140204713058406),(297,14295220320),(298,11806353092075317469213),(299,13208377722364784074822),(301,959369535167889432),(302,9335106465120168116248),(304,144296839352552605758951502419591453343750),(305,16510034016),(306,105564391596072),(307,9335083946572611035283),(309,115464000900465517767573535),(313,15385147558010426982420),(314,2150158270166174269052186867662854),(315,1130529414847176891),(316,14020556889059913859101),(317,1085473625619234976),(319,1720444884831944751),(320,1148555360108003430),(325,9408947467566359871644),(326,125358755717272),(327,7895981139311397773337),(330,106114550341728),(331,139650392899624),(333,89464680084043419808481288),(334,4685981958111746170921),(338,10920936388788704559129),(340,7121285486749087539296),(342,1148524020201005216),(344,33249297426088229970690070),(345,990910679573217442),(347,106114751733918),(349,122608030015634),(351,14967054535),(353,869297544769151136),(354,1148555358362910816),(356,9335133493865295290480),(359,9224480039474319212646),(364,13208377720163478659113),(365,210015244632123),(367,15237983500615195549755),(372,32702515386423971390909749122457290711147001020422),(379,7221280614359363798183568682098724),(380,8634067138275356352716),(383,9335119974268372779052),(386,3984960646214058295332),(387,1396185707432951830),(394,9224480039473044013205),(399,1507349),(400,9113777046038339084472),(402,3800484190580992426004),(404,139104798777517),(406,105560163524672),(418,14497095833),(421,1585320401322631191),(422,1108014715043799218),(425,1585389679212765216),(426,14295769241),(427,1080981019430133872),(429,170428261982233),(431,93998668411956234331430950),(432,12986944723789992402969),(433,13134644792563807830084),(434,314474552637028746872188534829),(436,106114550341785),(438,1148555356886392934),(439,990909026882715794),(440,126035128849273409461657641),(445,96718234970215894344867865),(446,139650796044433),(448,138001662582937),(456,1067479014090604588),(459,16980598910),(462,10872832067),(464,34155733486830477711376416),(465,1144045712696664167),(466,1711436585461309485),(467,1126018118638256230),(468,13355991186),(469,1080970024313888880),(477,210015244501051),(479,11953940565911115702276),(482,1531292598890307652),(485,111225787599528249327460393),(486,1753287),(487,1630311),(488,1711436585126076507),(490,55613724018098027177885704),(492,124825428261896388948049942),(495,1581204),(498,3984960646214058680342),(501,131953811857520),(502,34155733486833225215246361),(505,12953395302),(506,1026938926836269208),(507,1396185709312172057),(508,1581077),(509,131953744617584),(510,75565722881160722152448102),(513,13208440776058035019817),(514,1507430),(515,13134590742770135441449),(516,1085473625619112089),(518,140203907735654),(519,135255903748198),(521,135253219131494),(522,130855172620390),(523,1108016363505762406),(524,1080995317913337959),(525,2023526),(526,14564368480),(527,17114783846),(529,16980254925),(537,1769574),(538,1134990673343651864),(542,31435871794160492832202793),(543,140203907399782),(544,140203504746598),(545,108862926766182),(550,18445188629502782599727253331441336326),(552,1540287703718486101),(554,1022612826073652896719088312402),(556,7895909081717158412313),(557,463922444504645673),(559,114912656490593),(565,69219010019241095029129318),(566,1540278906014310419),(572,137455464046739),(573,981902380739747986),(575,1148555360107487334),(576,9372054006909885792358),(577,140199074471961),(578,14564384864),(581,1384550),(584,14563876960),(586,959367886572584988),(590,1031443625975152818),(591,92366024007781),(593,139103053717600),(594,139103053258848),(596,139104396026043),(598,1144046262116991078),(602,72543445085972665941631004),(604,121510330343520),(606,999917878962077846),(608,139103053652064),(609,12953297049),(610,121509793472608),(611,140202699579488),(613,140202699612256),(614,140202699120736),(619,977398781111894113),(623,121510598811744),(624,139103053766752),(625,837764099160416317),(626,124826276785104381853261853),(630,309517654397525855717827125280),(636,121510732996704),(640,12987079838376621506589),(641,999920078052524128),(643,999920077515260000),(644,1135028616360591457),(647,1004422578033639521),(654,9298154428528259072097),(655,8154442781860312612961),(656,9298154428527721807969),(661,96718677692073662367473689),(663,12349284448),(665,139104060285024),(669,135254360129632),(670,14429986912),(674,1135036313546424476),(677,2150175607069896720337866078683142),(682,94905362591999278646140963),(683,8032096675049588280127517135863814),(685,12913153249393756520478),(698,1144036915530088606),(813,14295523485),(816,1085497817693896828),(821,13503521126143666995246),(831,1144046262788374705),(832,170432825614358),(836,140204713033918),(855,140203706245335),(857,1927607717301207090),(883,16980050013),(898,101166345330728),(905,17114833116),(911,3210026235240055545881),(926,14499438098204019703812),(928,14647012050793696116740),(935,139105066270805),(939,3514709),(957,116559575195732),(960,3449113),(965,1067482317055287474),(966,3984960646214058680358),(969,3547421),(973,3481929),(974,3481959),(975,3481969),(982,3449129),(985,3547433),(989,3416365),(991,3547437),(992,15975389310328653709353),(993,1396185710385913897),(999,3547447),(1000,3383611),(1001,3416379),(1005,3800484193329771855908),(1007,10872832007),(1013,3547457),(1014,101166613676076),(1016,11806425149670295044137),(1021,3449161),(1022,3514697),(1023,3514711),(1026,1126004372998037667),(1028,11806208975238712369193),(1034,3449173),(1038,3383639),(1051,94568872820780),(1052,92369849565224),(1058,3514721),(1059,139648849559678),(1062,1603340847884836949),(1063,3449189),(1067,3383655),(1069,3449191),(1070,125355198398564),(1073,89070912028700),(1076,1761493),(1078,117658617004118),(1084,105563989098560),(1085,89070643593240),(1089,138549337931900),(1092,3800322045598559969312),(1098,1715933586945441824),(1125,101165942677528),(1153,76473782489603825892761810),(1169,1053962173263609884),(1182,1445781382856671292),(1210,38387896215219308503482400),(1214,959355791273533464),(1236,12953469076),(1238,14295695517),(1246,10920927381589718278152),(1248,1053962173263904832),(1250,129660873038216801711955976),(1257,11342643239),(1261,1139543211641077784),(1262,309521885785522502704942096409),(1295,193),(1299,170430946590758),(1301,12349317204),(1302,140204712829085),(1305,1711436585125773371),(1306,1876077),(1309,1458197),(1311,16980517093),(1312,16845832340),(1313,3416405),(1315,3481957),(1319,3383607),(1320,2629943),(1321,255035295425023582961746124832),(1323,2015401),(1329,3416445),(1334,11806353092076257116185),(1336,2089144),(1337,16175112365),(1338,2015425),(1339,12987070831177568092189),(1344,170428262039574),(1346,14295646365),(1348,1860053722890649650),(1349,2015385),(1352,2089129),(1353,12953395363),(1356,1126035161471426738),(1357,12986944727638283100185),(1361,96718234826097956214775833),(1362,12987079838376689066016),(1365,3383679),(1368,14430150825),(1369,14429913241),(1370,14295695507),(1372,3121521),(1374,9076770979996407218326),(1375,2892117),(1376,4612172460518827106333),(1378,16510525593),(1383,17114833132),(1387,125908645748947),(1390,2089176),(1394,1507491),(1395,14430150840),(1399,1335444),(1401,1876137),(1404,2056376),(1408,1532088),(1410,797230050293841964),(1411,4169419077552741523481),(1413,12349284499),(1417,139105000104109),(1418,16980345016),(1419,3416421),(1421,4169419077552741654569),(1423,1477288986652835848),(1425,1531274456680013844),(1428,1384596),(1429,1148555360443547711),(1430,16980345025),(1433,14020097521898190503981),(1439,11806479210458210877469),(1440,16980418733),(1444,135254225985689),(1445,1612345298226176038),(1446,13208440776058035019863),(1448,14093884496543493054526),(1453,1144019862763855931),(1461,139102516387966),(1462,1711436584052031539),(1465,1076461477756739720),(1467,94905362591999278646181930),(1468,1477237857080344593),(1471,1711437685778645052),(1475,38388006967746293205270566),(1480,1139531116543770772),(1484,309521886043776919737882509337),(1486,10920936417926232481828),(1489,1053962173263740972),(1490,563009331411771440),(1491,76773910826512101852577937),(1492,1396172513494843433),(1493,12101573072442370629640),(1495,3514649),(1500,1261030437799796756),(1502,10330613552983138574356),(1503,1531279404817883156),(1504,1531279404482338836),(1507,12544240887016877957140),(1511,1396163717401821209),(1515,1585329197751697440),(1521,31435871632025957303656456),(1527,1445712109395918889),(1529,1581234),(1530,2056385),(1533,4612068869479650795545),(1535,15369535597),(1542,1053968221517553861),(1543,32644834507279763577151508),(1547,12101532540045724295185),(1548,1769665),(1550,19647258394216945212899336),(1551,1532052),(1552,26296534932603932393078809),(1553,12953395348),(1554,14020088513049399926813),(1555,1711436584387567645),(1558,2941225),(1559,9335119974268373672000),(1561,869299194036592809),(1567,1540284404982276166),(1574,13577312604388730871856),(1575,1080989263283986477),(1576,1540278907021344790),(1578,15385147558010427047996),(1579,99140625102983328589750280),(1583,995415926924337330),(1584,1711498158918287452),(1587,132506520682669),(1589,4686035998007800537148),(1590,11843318628470455828505),(1593,37782916796561984982482973),(1594,37783433282889047305846804),(1595,1148553159742546110),(1599,12101519022649772417032),(1600,1540282755446382617),(1603,1139531664889217068),(1605,1053962173935091798),(1606,1876180),(1608,13577312600539970150445),(1609,10920981424784978247705),(1612,131953811390528),(1613,10957874945921974403120),(1615,124825649627337670324174870),(1616,4169401056554209484825),(1619,4685738720845612875784),(1632,1139548708125474840),(1635,1126035161202704531),(1636,137455463973027),(1637,139104395952301),(1639,16980345051),(1643,9372085528807870210174),(1646,12349317267),(1648,131953744650352),(1654,13134550210374361849892),(1657,14093884491596093177915),(1658,1139548160047816861),(1660,12654930360857413599273),(1661,14429986969),(1675,1612345298226176041),(1679,1080992568060772464),(1681,977386678698819648),(1684,139103993372892),(1687,9224362949183414198299),(1690,1531277205727518740),(1691,1261030437799796758),(1692,1072087508416955247032837283848),(1693,14093884496544566927454),(1694,13577312604388260708393),(1698,12349407272),(1700,1212563),(1704,1769687),(1723,1148555909394112725),(1726,13134568226422339739683),(1728,864785694038827049),(1729,1148555360443678783),(1733,89070979162196),(1735,129755257798720),(1737,1139548708125802560),(1740,1135035763589218428),(1770,17047117950),(1773,10201759768),(1776,11806353092076122800153),(1778,1540287703248707609),(1780,10920927390935567114248),(1781,1148553161084854494),(1784,1711436583582261277),(1799,309519165702428369790238531609),(1800,572019281995718697),(1802,572010484828954649),(1805,1286291),(1806,828756900308156444),(1807,3468379745758382276633),(1808,309521886228275893918706802729),(1814,2535603290470878943056946704973884),(1815,468430991934144537),(1816,25692699239097478362071048),(1817,1761473),(1821,1085473625417818272),(1826,7261734063094273548142895705088070),(1827,2892057),(1828,309521886228302930912586727472),(1829,609131789255725619103550439576),(1830,1062978170289602773),(1832,14130714927699797540944),(1834,1769950940862922756),(1839,10330361346456203501573),(1844,33249297426078882578448425),(1846,4169428086951154196500),(1849,1532073),(1852,3023169),(1853,2292179711696774671144140467994649),(1856,1148555360443678815),(1859,2089153),(1864,10920981434130827083801),(1865,30527148017367840857464854),(1872,1589788262325731336),(1873,10330613578271906013204),(1878,11843318662559813140528),(1881,16980336853),(1884,1616842849465811012),(1886,1745049),(1887,15975389300981395390489),(1888,13171484201777543544857),(1890,1876053),(1892,16980590701),(1894,1535775305850306585),(1901,11806353092076257017881),(1907,1540282755446382662),(1909,16980467941),(1911,1253524),(1918,11806479192865823391789),(1921,14462814860124271362078),(1922,1212474),(1923,12101573075742046683144),(1927,17114341545),(1931,16510165145),(1932,14497095849),(1935,14295695513),(1939,38388006967746293205024816),(1943,16510361769),(1945,1711436585058664493),(1946,120960709206164),(1956,15385147566806989971476),(1961,1053967671761666148),(1962,1139543207413219352),(1963,14020097521897922068509),(1965,14056563113100126093320),(1968,105565130121280),(1969,4685909891718796591129),(1971,13134644792563942072356),(1979,1053962173263577112),(1983,1507386),(1984,101163458895933),(1985,5756068751471416713240),(1988,37783101313559910164963353),(1989,12886114368),(1990,7084252354570109820987),(1991,37782916823603376439337020),(1993,1148555360442638431),(2008,1585320401322909713),(2009,12544240887016877957145),(2010,572019281996030039),(2013,1531279404348096532),(2018,139650325954686),(2023,56630687637529),(2024,14429790361),(2025,2023550),(2026,9371702663457995939865),(2028,139105000054957),(2029,16175161573),(2039,135802639327385),(2040,1769598),(2052,17114816570),(2053,1148553159808393279),(2058,138552693194852),(2059,14020088505352818630716),(2061,14020088501504527933500),(2064,14295720093),(2065,12349366420),(2066,139105000104171),(2067,139104999923869),(2070,132504104542368),(2072,12544348973407935168532),(2073,132507124736176),(2076,12550865044),(2078,16980590797),(2079,17114833101),(2080,14564253849),(2082,131956697014313),(2083,2023617),(2091,1581240),(2098,1441205211435065373),(2102,16980476091),(2108,37783433377473436244942930),(2112,188030850342919),(2114,12618144956902162473030),(2123,9335106465116342353948),(2124,13134644787066249257001),(2128,72543445158030259979558956),(2133,16510550169),(2134,1026915278745280556),(2142,139104731414715),(2145,11806479192865823367209),(2148,1286297),(2149,828743703685767229),(2150,1053962173733765266),(2158,15302287460),(2164,8855504637150434468012),(2165,12349243450),(2167,940928126220059082455077322793),(2175,139650326012030),(2176,139649319379070),(2177,17046904958),(2180,9335106465116410019864),(2185,16980345019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x744bc82ab1749 0x2140f48230815f 0x57c18889050196 0x24c4f780af1286) (w 0x27c437183350692 0x744bc801f159e 0x7c7438990803f 0x1d603a839a803f)) (q (w 0xc4c8830d00fd 0x101203fc01f13e6 0x1fc15e89431c22 0x2644033830d13de) (w 0x25e400f89f30006 0x2a41c9401f803a 0x1fe0d281b503c6 0x1824042cbf50e29))) (q (q (w 0xf46c582048127 0x26441868ae505ea 0xc2054c003007b 0x27cc56789f10b7a) (w 0xc600f86090152 0xb5c1a48bef0fe1 0x1b436840a9866a 0x1f840018fd314da)) (q (w 0x19c4c88ba9149e 0x1b4545890480db 0x27cc54889431fa6 0x1b603389910006) (w 0x29b42f580430379 0xf1c02b8905088a 0x10fc18989eb0d36 0x10145398433081a)))) (q (q (q (w 0xcd416b834900da 0x2b3c54889f11286 0x19c4c8800313e6 0x182400e89790062) (w 0x69415b401d803e 0x7e1848393072a 0x27cc241877b1209 0x39e41c540318006)) (q (w 0xcf41a3818f1922 0x42ac492828b0922 0x744af82a72192 0x1b60018fd313e6) (w 0x293c58b87ad0231 0x2043f087e30fca 0xa2c1a380ad070a 0x269c096833d030e))) (q (q (w 0x17a44af82a70c36 0x1fc40ef8c6c815b 0x80c6f040af854e 0x2bc1a38055058a) (w 0x1bec170895f054e 0xe3202ac01d13de 0x4ec0ca83470406 0x15419f89f1024a)) (q (w 0x250c0368905015a 0x744af82a70062 0x1bec1708fd313de 0x3a02018c00313e6) (w 0x13ec328857f0bfe 0xe5c3898715207a 0x298c42283a513e2 0x3244227887510fa))))) (q (q (q (q (w 0x744af90ab0922 0xc7e989f313de 0x1564f5803112f2 0x27ac018834912f1) (w 0x61c0c0819c80db 0xedc03681330322 0x97c17b85b90452 0x1eac3dd8b1704b2)) (q (w 0xa9c30d88d31d22 0x77c01889790662 0x27bc2f4801d12be 0x27cc241894313d6) (w 0xc602a89050006 0xf202ac29d0835 0x394467940318062 0x1b6c4ee403d8cba))) (q (q (w 0x94415f89f10502 0x250c4f5801d12be 0x27cc548843f00ae 0x10cc03389910006) (w 0x79438a406d8062 0x2c5c84c89f1072e 0x27ac0218de90f56 0x2a444a1890500da)) (q (w 0xc00e895f13e6 0x7601880671322 0x1b61098c2d1695 0xc4f9824f0039) (w 0x7601880671322 0x72018c3391465 0x108434d401d991a 0x294440440ad8b76)))) (q (q (q (w 0x140a057c3490296 0x34ec3468549088a 0x121425d40cb8cba 0x4661878b0a81ef) (w 0xd60b0827d0069 0x244c00980b1133d 0x2ad47e24125a202 0x496188812513e6)) (q (w 0x4a61a482d71841 0x2e2099c6250e1d 0xb9401140b9872e 0x11cc423413b8d7e) (w 0xe620e865b0072 0x63c48990c91265 0x3f4c1314145832a 0x12e401c4161828a))) (q (q (w 0x244c12281871266 0x1c5a01cc14502c2 0x5161cb8fd919ae 0x3b6a0b0c2e5198d) (w 0x59643f87eb1a72 0x5b602182ab0bce 0x20d20b9d1030489 0x156c32c812b8256)) (q (w 0xd741dd82db179e 0x12520c0c2d706b6 0x34c089418b95ca 0x236046857e8323) (w 0x160a0cecb0b10b9 0xae41b4408d811a 0x69612d8904833f 0x2c2c48a8a9310c5)))))) (q (q (q (q (q (w 0x35241b741b18616 0x6ee06d865b036b 0x49a0dec0030e9d 0x1464139412788e6) (w 0x78e273850e83ab 0x27ec4ff8cf312f5 0x7a67da884683cb 0x80e4f783251419)) (q (w 0x24ca102c5550065 0x148417c4229896a 0x8c609781630226 0x8e62cf85dd19d9) (w 0x3d5a12dc3cd082d 0xe8a134c1891eb6 0x9be35186a50bfe 0x812138c2950731))) (q (q (w 0xc4aa420585ae 0xc241896c84e7 0xc6c4aa88f704fb 0x3c5a143c40507e6) (w 0x3644af42898d86 0x20dc19d813118d6 0x130c4b68953122e 0x258418d8a711602)) (q (w 0x25b208cc1191fa2 0x2554001813194e2 0x25ac18d852f0232 0x1ffc2cf86b28233) (w 0x42144b282d70dd2 0x257c2328a3f12a6 0x258485084090792 0x1b647e8895509a6)))) (q (q (q (w 0x464538896d0006 0x466143831b0a5e 0x2b1214ac4a31205 0x9cc7f8429d9fa6) (w 0x23dc269835504e7 0x23dc1a282728543 0x153c22a881084e7 0x42b44b684870dba)) (q (w 0x142c20d8c8d087e 0xa844af896108ca 0x42b475c8d16855f 0x89a15cc46512ca) (w 0x169c2d284470076 0x172c07383dd07c6 0x215c1ec879b187e 0x121c4088817103a))) (q (q (w 0x17941e481f108ca 0x172c07380788583 0x207442b83d9187e 0x1b7463085ba858f) (w 0x224c1898a7112da 0xeb41da83af058e 0xf242f282b90582 0x255c45d82af03e2)) (q (w 0x41044b48119126a 0xa844af84910a16 0x9cc267896112d6 0xc4c47b427391ee) (w 0x2acc8508fd2855f 0x23dc15784050da6 0x42aa139c2730d06 0x124400182af9fa6))))) (q (q (q (q (w 0xb3647b8273058f 0xb34168c34512a9 0x9ce47b82730922 0x13ec43988a70195) (w 0x100c5c3885710b6 0x7c430b85e90dba 0xb3624883448197 0x23dc248800305a1)) (q (w 0xabe47b8491055e 0x1012168c3190dcd 0x258418c89350572 0xae64af82d119f6) (w 0xae42028a3f2141 0xc4aa831919f6 0x9cc15088f70232 0x23dc1898131055e))) (q (q (w 0x1b7c32b8e488233 0xc129895e8263 0x464078895500d2 0xa8620e86d084e7) (w 0x1014157cfcf0231 0x323215cc273061a 0x3f3c21982d1883a 0x245c0d6902c85a7)) (q (w 0x46440f8a430132 0xc5c36c841d12be 0x379408c42d584e6 0x122c36c841d12be) (w 0xae449a831705aa 0x258215cc96904e6 0xae613982b90a7a 0xf5216ac30d04e5)))) (q (q (q (w 0x10c17bc46501ca 0x12144b082d50232 0xc0e20e895f215a 0x24d407283e50915) (w 0x4644b286170606 0x258420e895f0572 0x24d215ccaf3090a 0x258420282b9055e)) (q (w 0xb5436c82d5090a 0x5fe31a817e855f 0xae6157871512d5 0x1ad415c804d02fd) (w 0x136157896b0da2 0xb56157824312d5 0x259416a83e512bd 0x39415c8609009a))) (q (q (w 0x1b4435a86c712c2 0x2bcc4b2404d8232 0x3947e783e5126a 0x257c24289610232) (w 0x136304804d083a 0x1bc437985331745 0x1c54157896b009a 0x136157896b009a)) (q (w 0xbda157cc1904e5 0x46402190ad061a 0x9cc0268287126a 0x10744af848512c2) (w 0xabc20e8c8d055e 0x1c5c293817e809b 0x257a139c04b0e2a 0xe440bf85231942))))))) (q (q (q (q (q (q (w 0x46449a87170e2a 0x9cc48b804b009a 0x17479742738e06 0x33743f6405d84e6) (w 0x6147d94273861a 0x1824029852312be 0x10145fa87150e2e 0x1744b2804d0232)) (q (w 0x6161398917061a 0x2ad424d9023106d 0x40f4328840b0a3e 0x306457c87150e2e) (w 0x17402681850d06 0x213202ec273061a 0x3ecc40b8a470126 0x138c1a38e7a8127))) (q (q (w 0x36042f480b50d12 0x14c4b286310bfe 0x148c304817f1746 0x134389903f0e2a) (w 0x9f449a839712da 0x3c4034895f16d6 0x1744aa80030232 0x176119843e80a7)) (q (w 0x25ac30b816d1899 0xaac026819500a6 0x46413e89350bda 0x1340ca8164816b) (w 0x59608c827d126a 0x182437b86f91c99 0x17b41558c4d032e 0x17b405a896502ca)))) (q (q (q (w 0x257c49a82ab0086 0x4c13e896d1fa6 0x2d602681190006 0x6240b2ca2b122d) (w 0xc34026811917ae 0x5920bfc0b512aa 0x25ac026817f0a26 0x2d44aa830d00a6)) (q (w 0x59418f903082cb 0x1fe43fd8a431082 0x113c029896b07ce 0x17b408c8043009a) (w 0x5fe05a8955061a 0x25843fd8f070809 0x257c0b28ae71082 0x2d41fc895482cb))) (q (q (w 0x1342278164830b 0x255418681190086 0x1a1c10c4165816a 0x1e411381eb0b92) (w 0x3d240528d350c1a 0x20fc42b87b31486 0x255c45d883d1092 0x14c4b5850b0232)) (q (w 0xd8470e4079809a 0x1342278ae500f2 0x6142f681190086 0x59420283af076a) (w 0x2d44aa830d02fe 0x1b4c36390a080f3 0x1a0c02684050162 0x255403c8935062e))))) (q (q (q (q (w 0x2dc7e94079816a 0x4644ab88bb0da6 0x14e029896b009a 0xc34202828f0231) (w 0x3f3c02e40a590d2 0x2554001896d1fa6 0x258403c8969014a 0x2964af811910d2)) (q (w 0x22408d83470641 0xc444aa8fd31c2a 0x29449a827d14ae 0x4644af886912c2) (w 0x13603c8969009a 0x1a2029c05312c1 0x13408c80f11c66 0x134034830d00a6))) (q (q (w 0x397a026c11901e2 0x12c38b4053830e 0x1bc487484a080d3 0x1e6121871b0d76) (w 0x1b02044c1790a1d 0x1bbc12140a585ce 0xd2c1a883008163 0xeec26d8180816b)) (q (w 0x4662898a9a816f 0x1ba41918d2f0775 0x1a0b2c2d706ba 0x99c8664007833e) (w 0x14e46948b91094e 0x186c64d8c9282f3 0x2a14171836e82ff 0x5e402f8c0d0246)))) (q (q (q (w 0x14e46948cf501b6 0x1414243405f8096 0xfac369412388ce 0x1a7403b80a082f3) (w 0x28623f841f081a 0x6062c484db0b0d 0xefa0c2c6f50485 0x1b5204ec39f013a)) (q (w 0x1b1c29d419f883a 0x248c0dc84e084cf 0x3c3c00d816b06fa 0xc5c15e8c331fb2) (w 0x40f438b82010362 0x10b4388851f045e 0x2c5418b8a93092a 0xf9200dc3170d06))) (q (q (w 0x6c29e892701ca 0x23cc245892b0c12 0x1c5200dc2010362 0x125400e801b15f2) (w 0x249200dc3171526 0x260c5892b0012 0xc7400d8931062e 0xf9417d8a8882d7)) (q (w 0x1e3442684651096 0x249c2cf818b124a 0x1b8c0b5853d0916 0xc5c00d89310c2e) (w 0x1aa00dc31d1256 0xe6c1be81750506 0x30cc145406b872a 0x83c387416b86d6)))))) (q (q (q (q (q (w 0x293c53190ee8363 0x21a0dcc7e10fc6 0x70c83c4087853e 0x70e23283b3090e) (w 0x65a107c4cd056d 0x1694130416d82da 0xa7c633804c832f 0x8660f885e50432)) (q (w 0x1cc2117c6171899 0x141a130c6fb06d6 0x14540f94273888a 0xf141b180c7017e) (w 0x290c58b8bc1090e 0x4620f9c3b308ca 0x114213ec1891d42 0xf2440e88571c8a))) (q (q (w 0x19546c18a268507 0x293c42b85cd0b96 0x13242378e4a850f 0x114c174428b8d8e) (w 0x3c1c1f1879d0822 0xac43fb882303de 0x178432e8c9f18a2 0x1b420f7c0430792)) (q (w 0x4212147c6c7090a 0x31fa157c3c919f2 0xd745bb41c5838a 0x83c39942b185ae) (w 0x1244024420f84e2 0x384420d825a8093 0x7f42a2867f04b7 0x46c47a8ae5056a)))) (q (q (q (w 0x38ec48789130a7a 0x2e9c1cd82bd0092 0xc3416182ad00d6 0x33740978f7684e3) (w 0x12413884f9098a 0xab45d3806b15ca 0xc341cd82bd0586 0x1ae57288ca8093)) (q (w 0xc3403585090091 0x2c8c0f284048093 0x224c44c8aab102a 0x1ae08d80c51be2) (w 0x1b4c70f81ef0835 0x253c4fe8a1d01ca 0xb5c03588eb137e 0x96c499406b8236))) (q (q (w 0x1ae08d806b122a 0x24bc4fd8ecd0131 0x151433f806b1432 0x1ae08d82d709f6) (w 0xea4708867f0829 0x4417a80e3025e 0x14f4035870519ba 0xb0c08d82ad1c76)) (q (w 0xad40fe8395068e 0x74572839b057a 0x1472024c30d0092 0x142466e811302c6) (w 0x1261868ae50092 0x2b9417a849b0461 0x107436c406b956a 0xc3402489ad00d6))))) (q (q (q (q (w 0xf7c24d86d88093 0x50417a406b861a 0x137c82386d481c7 0x12403580e30a12) (w 0xaac1d04049861a 0x38e08388fa80d7 0xc5411e811d02e1 0x44e1708c1f0df6)) (q (w 0x6c20a0c01511e9 0x41920d8c349146a 0x9b20f2c335127a 0x474290842d085e) (w 0x72c24d8231047a 0x654035411d983e 0x227c3e0890e80d7 0xd24087870b00ba))) (q (q (w 0x43e36183350dc6 0x17a411780a310e9 0x160a051c2ab0c2e 0x152c422845b0706) (w 0x188c308829910be 0xc140368b4b0082 0x17940f88907042e 0x28c487805d02ce)) (q (w 0x23f445786c30e3a 0x1f8412a81a48083 0x7c448383c9050e 0x11f402e81670bca) (w 0xc48986fb1fa6 0x2ae4387406d853e 0x46a051c61f0796 0x28c02681130362)))) (q (q (q (w 0x3f4c27d844f0bda 0x2bc08d41a58006 0x1264633804d00da 0x6944878add00ba) (w 0x244c7e98911086a 0x44c02641a58006 0x10408781df0236 0x244427d81a51216)) (q (w 0x10600189131fa6 0x3f4c0208a5711e9 0x26c22f40418006 0x43e35190330137) (w 0x17ac151844f02fd 0x4c00e411383be 0x3f4c001899282ff 0x4c4f341a58d8e))) (q (q (w 0x29cc02641b1920e 0x7f6009890a83df 0x85e20f805d2089 0x8be0ca80e51839) (w 0x8c61ae833906c9 0x96e5088003132d 0x9c650d800302b9 0xeaa14cc06713dd)) (q (w 0x852156c30b15ca 0x2cfa0f5c5e303d6 0x6e61a085130372 0xe3c3f18a6304f1) (w 0x23ec1a0818f0556 0x113c51a8ac0842b 0xf6c10c427991f6 0x211405083ad0b12)))))))) (q (q (q (q (q (q (q (w 0x1fa43048c550f5a 0x95427687e30fca 0x144c0c78341053e 0x86607e811b0df6) (w 0x86402680970399 0x3f408d86fb05c2 0x243c00189131fa6 0x25e48288fb042a)) (q (w 0x8560018a911225 0x25e47d809711ea 0x315c32a82090b99 0x1c3c14986090d3a) (w 0x1fac53187fb071e 0x212441f884110ae 0x8262f283c9107a 0x1a9410cc63f0099))) (q (q (w 0x171a149c293053e 0x195442d85cd032e 0x298c38786090d36 0xa4c1c787e30fca) (w 0x162453b8fb1088a 0x23d42f28209040e 0xf3421f83c9042a 0x243c56e84c9120e)) (q (w 0x22bc47e809704f2 0x63c00189130682 0x97204bc8fb0a26 0x3dda0cbc0691dd6) (w 0x18f405642098982 0x8262708208815b 0x85642682831095 0x13041048cc12049)))) (q (q (q (w 0x3bac104427993b6 0xfcc47a428380d2 0x1345238407109a 0x121c7ec8ec9102e) (w 0x243c27d82090482 0x1214483846504f2 0x306420e89050766 0xa0c4854241965a)) (q (w 0x167c10a42418482 0x121c27d8712842b 0x23d420388530eae 0x241c23282150916) (w 0x179c1d9861b051e 0x3f4c1cb89131216 0x243c12088fb0006 0x3e4c734427984f2))) (q (q (w 0x9e2141c3c908b6 0x241213cc47d191a 0x23ec001827904a6 0x18e410442798482) (w 0xc4898acf0e26 0x9e4026824111f6 0x9061b483988413 0x1c5462f878b1ea5)) (q (w 0x9e61709113207a 0x2b3c38b84e1185d 0xad61a48b5a8527 0x132003c00701c1) (w 0xd5c61140e19682 0x27ea15bc2991526 0x314049853d1782 0xadc028892f0916))))) (q (q (q (q (w 0x14f46f289fa8573 0x207404982b70916 0x24bc24582b91022 0x51a049c2b700a2) (w 0x313c0268b0500ea 0x205c523884d0c12 0x122c1bf83eb1f66 0x16ac15b8051125e)) (q (w 0xf7203ac0931432 0x12cc2e38b79006a 0x207442b879b0c46 0x17744088817181e) (w 0x80c07c83c90766 0x14f44fd84651646 0x24c50c851900ea 0x11f447385ab0b3e))) (q (q (w 0x144497848b018a 0x2bcc5064035856e 0x2a4c1d54035806a 0x5e201ac035121e) (w 0xd601a82710d86 0x47a028c2910831 0x11344388589031a 0x9ac16d85f90cd6)) (q (w 0x139442282b102aa 0x224c44e87d11556 0x83a03ac50d05ae 0x9c2049c41f06da) (w 0x33844974147859a 0x1f1c521809902ab 0x3941868a1b0d02 0x243c7bf853d13f6)))) (q (q (q (w 0x9c418689ef028e 0x4c131890e8133 0x2643618e871336 0xc4c1fd409993de) (w 0x266c4f78013121e 0x1f0c03a41479d0e 0xd44a689bb11ce 0xcec6138893149e)) (q (w 0xc34670892f1efe 0x2640a38a1b04e2 0x13203ac9ef1432 0xaf4026414784da) (w 0x63611e804c82f3 0x132101c2490ca1 0x924329423d8c72 0x9b6665804c84d7))) (q (q (w 0x13215bc2491b01 0x2014026421d843a 0xaf6589804c8573 0x1320e4c1c90099) (w 0x9240b441c7838e 0xb0e194804c82d3 0x13216acfd90099 0xff4026417182e2)) (q (w 0x166124805885cf 0x132125c24b0099 0xaa40264145828a 0x1fe03f804c8553) (w 0x1e202fc24900bd 0x12402640798492 0x47608e804c8093 0x27ea026c2930099)))))) (q (q (q (q (q (w 0x243c36986c7048e 0x9c40008c99055a 0x464c81550e3a 0x41278a1a8003) (w 0x4c64c8a7082ab 0x450d8155121e 0x10ac0c681468003 0xacc17c87010852)) (q (w 0x3e320a3c6bb0942 0x1bc416a4155866a 0xfe643803f031b 0x264c0e182d304b5) (w 0x1b44123c15d090a 0xc4449c80e309f6 0x26444cf803f133a 0x9ca124c30d0542))) (q (q (w 0x4041f3854902fa 0x207c3bf87f91902 0x17b412d81f30766 0x264c07282d30086) (w 0x264412486d1090a 0x230c071815d0542 0xfc4ce83111272 0x6920bec30d133e)) (q (w 0x24e40be841b1f9e 0x5f6186831101c6 0xc124c2530489 0x5f6189817d04e3) (w 0x67c36a84910489 0x2842139c0031fa6 0x119416980e5027a 0x244c17a80bb0086)))) (q (q (q (w 0x14f44f9849113fe 0x267c4a8819f0daa 0x5f413981251fa6 0xa4e0728ca6827b) (w 0x3dfa150c17d20ad 0x144ce891b17f6 0x119415080e3007e 0x7409e817d04e6)) (q (w 0x38445798938827b 0x96c2028b010236 0x9cc150899f02ba 0x3f3c69142ad82fa) (w 0x2da065c15d0196 0x7cc87587c7114a 0x91c4c98515027a 0x67c36a801d090a))) (q (q (w 0x262407180cb0836 0xfc4ce815d1186 0x5f413982ad133e 0x23c1db81fe816f) (w 0x3c9c0df803d0f9e 0xb6c15a82d7115a 0x1014739865d0236 0x38c19680b71272)) (q (w 0x267430b86dd1312 0x574156899f007e 0xf6150817d04e6 0xf4186807f0439) (w 0x1fe0fe8996807f 0xf2047ca710079 0xec11b40b795ba 0x188c2368a43162e))))) (q (q (q (q (w 0xc9442c81c519f2 0x7c468b83c90f1a 0x307a065c5eb0766 0x146408d88f3000a) (w 0x185c15581c3174a 0x1fc065843f00ea 0x121402b8907191a 0x23f447a8911016e)) (q (w 0xfc01e88fb115e 0x11f404783130622 0x5ec0d0829a816f 0x4041f3815708a6) (w 0x31405f80c71902 0x207c3bf87ab0ff2 0x119407281f31c62 0x2fe1d980430026))) (q (q (w 0x1fc05f828f1325 0x11f41898c8d208a 0xc4449c88c31312 0x4c0ae8683011e) (w 0x2dc009899d007e 0x1bec17340b7807e 0x31e129801c817f 0x2de01e871d016e)) (q (w 0x90c104817f0099 0x23c18980b7072e 0xf601f803d0e3a 0x363a01fc5e50505) (w 0x3fc2026c6090c2e 0x8f4164408f8006 0x28641cb87170e2a 0x27f40ca8128816f)))) (q (q (q (w 0x1ac12e413d9222 0x1c5c38a84fb047a 0x10fc05b813d072e 0xf404784c9079a) (w 0x3af44a7813d8006 0x18409e81c882f7 0x120c0bd40619d7a 0x18675e80611222)) (q (w 0x3f4c08181c70235 0x8f484b41038006 0x11f45678a2d0e26 0x4dc1e383ec827b) (w 0x13ec0d3805d016e 0x5401e819508fa 0x3f4c75e89110906 0x4f4498865b0006))) (q (q (w 0x2de08180610666 0x2f3c3e68baf1a6d 0x36c05b807b01ca 0xb5c1a48195002a) (w 0xccc09e89111262 0xf475e810300c2 0x34c6a4401588fa 0x3644be4061805a)) (q (w 0x4a2030c061036a 0xb8c05f407b866a 0x1ec0a98926816f 0x23cc0ca80b70236) (w 0x184171865b02de 0xf2030c03d002a 0x186030801501fa 0x1b0205fc02d10f5))))))) (q (q (q (q (q (q (w 0xb8437d80b7024e 0xc7e980610236 0x3f408e811a80c3 0x1c0c01e8061025a) (w 0x132404740b7802a 0x14dc68f8137079a 0x174497865b0a4a 0x1840018fd30916)) (q (w 0x1bec0b6408f816e 0x85c0ca8e0f0236 0x1040af808f0556 0x1840018fd3158a) (w 0x40e00a8703007a 0xfb47a983c7026d 0x24ac32d85250a6e 0x13ec05b808f0206))) (q (q (w 0x1040af81950916 0x1840018fd3158a 0x5600a8703007a 0x542e084990865) (w 0x1164479401580c2 0x1860f089108083 0x23e3f08a4f0295 0x23e04790650081)) (q (w 0x1be454c40b78282 0x3600680be8207 0x1c40a08153011d 0xf406980db017e) (w 0xc7e98ac5002a 0x1b0417986fb0236 0x46a047c0031fa6 0x5c409340b7816e)))) (q (q (q (w 0x144c0f241278d76 0x2a1405b803c8253 0x23c2378235024e 0x3f4c0818015158a) (w 0x3af405f40158006 0x5600a82e305ca 0x23e00a80030289 0x49c4ff807b0235)) (q (w 0xe435f847108de 0x3af4489808f143a 0x87a05bc0150006 0x29b43f287811476) (w 0x244c01e837f056a 0xcd409289511d7a 0xc00a808f143a 0x5c437e81468207))) (q (q (w 0x40840e5811d108e 0x23c01e81030236 0x3752081c0150006 0x13ac360411d8006) (w 0x2dc08e81030566 0x2de0018fd3002a 0xb9c15c83470371 0x3f408d41278dfe)) (q (w 0x2dc32d8933024e 0x23c50e811d0206 0xc0928951007a 0x1b6c61240b7802a) (w 0xb8432d82e71266 0x394080877f14c6 0xf403d811b0086 0x4944a88fcf0072))))) (q (q (q (q (w 0x13244ff8ebd1226 0x540478a1d016e 0x72c01641018006 0x27fc03d811b0202) (w 0x3af448980b70992 0x540478a1d0072 0x1fec58f40158006 0x3e24227884117fe)) (q (w 0x6240218bd70bda 0xe6289815d01c6 0x38c01c809504b5 0x295c49c403982ba) (w 0x6a448d81550072 0x2fcc4ce80e3133e 0x5401e82e30cb6 0xb7c41e8bd68073))) (q (q (w 0x38544c9846f0992 0x144c0ae811b133e 0x1ee0718189133a 0xb7c1e387f71755) (w 0x264c264813b0086 0x2a1449c86bf1c2a 0x1ec48d80db1652 0x57408380e30352)) (q (w 0x46c00a803d133e 0x25d42a7886c80f7 0x1324374851306ba 0x62415988471106) (w 0xbd40c586bf12fa 0x2fcc5158ab51d7a 0xe403d830d0092 0xe623e803d0236)))) (q (q (q (w 0xf347da834d0901 0x1b3c26484931326 0x1260ae8683133e 0x6245528e471d45) (w 0x1ec0d286d080f7 0x38c4ce85130092 0xbb448d80bb133e 0xb848108c1f17e6)) (q (w 0xe600a803d0072 0x1b5435e849b05dd 0xc3416182bd04da 0x1ee59680388093) (w 0x14d464581e90809 0x124008807b0a46 0x6345728ab515ce 0x4601c803d061a))) (q (q (w 0x14d417f8d930e29 0x4401c80150a46 0x5401c8011190e 0x322c7e784048023) (w 0x4bc78784c91072 0x25f40c8816310f2 0x1afc17182eb0566 0xe60698011002a)) (q (w 0x24e4024ce471771 0x113c03881890232 0x38c4ce88791236 0x5401e8bf302ba) (w 0x1ee06d80d30176 0x1ea024c04917ad 0x443898ebd0072 0x9f40dd891a8073)))))) (q (q (q (q (q (w 0x264c072844f0086 0x574071899d1272 0x2ca43898015007a 0xf7c01c80111e6a) (w 0x540fa40398072 0x560088e8705e6 0xe400a849b1fe1 0x5cc008c0110e3a)) (q (w 0x3ab41c640158006 0x402c0c786550073 0x442427388f30e5e 0x8f415585e91eee) (w 0xaf438a890f0c12 0x24440de8713207e 0xc7e9803d1dde 0x66a00ac0150026))) (q (q (w 0x22bc19a807b8dc6 0x9d2047c01311fa 0x23c7824095840e 0x46a047c03d002a) (w 0x432c1ce87df00f6 0x23c1898b0b2072 0x5601e8aef002a 0x545948eef11e9)) (q (w 0x1f8a00acf8b0026 0xaac1bd8b99008e 0x54008801c808f 0x1ee0088c8c802b) (w 0x23e488809711e5 0x4c4f881291249 0x2bbc05f4097811e 0x4401e80971c36)))) (q (q (q (w 0x38460f811b1f16 0x1fe03f89ea812f 0x25e00a8011012e 0xc4c03d8aef0339) (w 0x561ef8015012e 0x405203dc01301f5 0x2afc5e340978022 0x14340c7809717ae)) (q (w 0x35405d803d1262 0x20fc5eb4097802a 0xd040c7850b03aa 0x4400e80150176) (w 0x6dc63a40b7807a 0x249c2328f811602 0x2ec47983131566 0xf42858013002a))) (q (q (w 0x1405b8011003a 0x2de008801d002a 0x23d415585e90071 0x195414884190916) (w 0x139c63b872f2016 0x182411e890b1eee 0x38481f86ef0e26 0x23cc4888acf031e)) (q (w 0x4c00a8005048a 0xc7e98011003a 0xe605b803d0d06 0x40fc38981630a3d) (w 0xc4c008803d15ca 0xc4c87f8015019a 0x1405b8039012e 0xc008801d002a))))) (q (q (q (q (w 0xc7e98a8a8073 0x2d404a8b3e812f 0x1b7c3f187c7107e 0x66c0ea80370d56) (w 0x46c37d81cd0102 0xbac047890b01fa 0x2ec48883410da6 0x143447e88af048a)) (q (w 0x23d401e88f3031e 0xc7e9890f14ae 0x540028039012e 0x206008801d0026) (w 0x243c04083970579 0xc0098039012e 0x246a01cc011003a 0x265c00a8005160e))) (q (q (w 0xf40ae80e301c2 0x206008801d0072 0x62428680bb0091 0x46c73989391236) (w 0x54002815d00f6 0x26740718011003a 0x1601c803d0102 0x16002904714ea)) (q (w 0x4623480c10911 0x2532006c00f0019 0x9bc1cc400f806a 0xe618c8240802b) (w 0x12441ee85790fb5 0xf24086846508a2 0x1ff4425881d0766 0xf60ef823910a6)))) (q (q (q (w 0x1264fb8fcf1215 0x7203dc013018d 0x1bbc10480130486 0x98c3418e8702ba) (w 0x1ec48840818d86 0x3a1c0ae871d00f7 0x20436182630d06 0x23e38e82528103)) (q (w 0xe140ab8e551e05 0x132c805845b007e 0xa1c3f0871d09b2 0xfe2f283c903e2) (w 0xfc7bb863d0b79 0x22bc47e829f067e 0xfe7ed81dd0026 0x17042de84291eed))) (q (q (w 0x4c7ed803f0df2 0xa1c0a59008807f 0xfc10987a9149e 0x7c41e480cb0092) (w 0x121421f89070bca 0x23f44578add00ae 0xa7c047801d0026 0x1a0c743815d0282)) (q (w 0x1b0c13180051522 0x4c4f8403f8102 0xd2486140499222 0x1894018889f0fd6) (w 0x294a02bc14100fe 0x15b400640819f06 0xa0426b86310c82 0x3a1c0ae84330142))))))))) (q (q (q (q (q (q (q (q (w 0x23e377803f0d06 0x4c0a08f550101 0x2a44002801d0662 0x5741a482d7011e) (w 0x20601f86831d0e 0x504020818f1111 0x2a44002825116d6 0xfc3418e8702ba)) (q (w 0x20638e808102ce 0x25604084a90235 0x740a083b30879 0x20408d824b1522) (w 0x1fc341815d0bba 0x2060478e87012a 0x40fc29186310019 0x20437787130e2a))) (q (q (w 0x2063418e8702ba 0x2a44002806d11e9 0xfc3418e8702ba 0xa7c0f882a480db) (w 0x1429587e50f5a 0x120c02e814100c2 0x3a1c0ae86c300da 0x59c040803f0d06)) (q (w 0x2bc0a040618e3a 0x1b0c548800500ba 0x46c3418e8702ba 0x2b4006405d80c2) (w 0xafc0028deb00ae 0x135c357848b087e 0x124361811b0866 0x57401f808100ba)))) (q (q (q (w 0x15e20686831d0e 0x1b0c21f82bf0da1 0x15e02b86fb0502 0xfc38e84d71fe1) (w 0x3e3c03f406180ba 0x2caa036c6090432 0x341c386f90ada 0x227c31e862f0fd6)) (q (w 0x3e3c387829f00fe 0x142c02b86c300da 0x20402e8049007e 0x57400988f500c2) (w 0x182454886831d0e 0x1b619f800480c3 0x4264047c5bd00fd 0x140308899109e))) (q (q (w 0x2a4400988f500ae 0x20402e804900da 0x15e743868302ba 0x15c3878625011d) (w 0x1b4285800500c2 0xfc040805d0092 0x74743868302ba 0x133c6a8403f80ba)) (q (w 0xa40e2405793fa 0xfa012c02b004a 0x2d240334029849e 0xc8406b827a8057) (w 0x46c01fca8b035e 0xb34163815c80bb 0x10f420240618d06 0x17ac1d980050626))))) (q (q (q (q (w 0x27ca033c68302ba 0xc7e98067158a 0x2544014868302ba 0x1a0c0ae825b0006) (w 0x13c01940678052 0x3240ed833706ba 0x409c81c89270236 0x2efc64586b10176)) (q (w 0x13ec30486310fb6 0x26ac38b8715207a 0x21543df884b0fa2 0x77c11c88530eae) (w 0x249c05d8bc68067 0xcc35e83811352 0xf442989ff0eae 0xc6420280290472))) (q (q (w 0x9400281df19f6 0x1a0c14c8319080a 0x153c18f80f8804b 0xa4012894512a2) (w 0x127c341829919f6 0x19c0308319080a 0x7041da82c0804b 0x39c077811f0e7a)) (q (w 0x19a47bf830701d2 0x172c2e685a70b4a 0x208c3cd879d182e 0x153c1e4835f08a2) (w 0x25244fb85e503e2 0x9450888df1366 0x18401486830532 0x19c18c840519f6)))) (q (q (q (w 0xfa012c06706aa 0x38b2019c0670632 0xac1d985eb0a16 0xae0148fd312a2) (w 0xac1ae8f8f0345 0xae34186e30c4a 0xf66358cfb13ed 0xf401fc3390009)) (q (w 0x2844507835d0346 0x140158404807b 0x1012015c03f0632 0x28741ae81a3055e) (w 0xf40158057129e 0xc6401280330236 0xa4341806100ce 0xc6c148810e804b))) (q (q (w 0x9478c84910596 0x4245b9810e8057 0xb2c18d802b0732 0xae0128f190922) (w 0x117c20083a32065 0xb2c1128015008a 0xfcc248803906d2 0x57478c82cb0056)) (q (w 0x9418d81250006 0x2dca012c0290d06 0x5435183690212 0x45a00ac2cb0136) (w 0x160c046827f0686 0x1b742a78c6b16a2 0x59402e402b8a16 0x3fbc28489270686)))))) (q (q (q (q (q (w 0x2114840802b1916 0x22743e8881d1556 0x1b7428587071126 0x28fc341829901e2) (w 0x3f4c35a86b719f6 0x16f4317860903de 0x1244369808b06aa 0x9418c84050db2)) (q (w 0xebc160402b8052 0x198c08f813f0382 0x1e7460b85cd0cd2 0x136422888230f36) (w 0x17940f8854f0792 0x15c47589bf1b32 0x1dc0a7802b129e 0x16f43178015020a))) (q (q (w 0x28fc2488fd30116 0xa6420286d90da6 0xa4341831906aa 0x25c0ae4015804a) (w 0x57200ac683002a 0x1ae434180f317e6 0xc340ae40258da6 0x5401482708057)) (q (w 0xae01286830056 0x132479a8353097d 0x8bc06f89ff08de 0x1fa40218845183a) (w 0x254414f833f0a56 0x2874092800501b6 0x6547e982450172 0xa400a80031226)))) (q (q (q (w 0xac3418a1f02ba 0x8440eb805a8067 0x30740a180ab069e 0x65402189c500a6) (w 0x1f8452787e9053e 0x2db43f287ad0f02 0x144c29587e314c6 0xc00289c3067a)) (q (w 0x77c0728e928073 0x64146825b13fe 0x1414f8039143a 0x544898195048a) (w 0xc01989330056 0xa43418a1f02ba 0x287c0ae8003052e 0x563418029004a))) (q (q (w 0x23ca00cc0bd047d 0xc49984830512 0xb4478c40259236 0x1b1c114841a8053) (w 0x29c40148f2f0057 0x9600a8025062e 0x24ba014c18b1249 0x2601280150012)) (q (w 0x19741fa81b31249 0x24bc227892b096a 0x5aa019c3cf002a 0x3b2401989331fa6) (w 0x24c400386f507e6 0x24bc00d89190012 0x852003c025002a 0x249c49282a90c36))))) (q (q (q (q (w 0xb140cf8261050a 0x1bec1b5820f0126 0x6c48c89331fa6 0x5449780070bce) (w 0xaa2004c0251256 0x14ec493403382f2 0x21344258857169a 0x24bc30d819f124a)) (q (w 0x21340144039802a 0x249c5a68859162e 0x186c00480390d8e 0x6c48c80070066) (w 0x944958015125e 0x29c449940078916 0x1e003891b0006 0x246c24180031265))) (q (q (w 0x1c18d831711e6 0x8c13b80b2800f 0x1324237828b157a 0xc3448d40098d8e) (w 0x8e49980030037 0x1324237813b0d81 0x24543778041079e 0x22012c6c3000e)) (q (w 0x1c48a8041079e 0x21c054892b1232 0x4c49280251262 0x7c4002830d1236) (w 0x1c48a8015125e 0xb3a012c02311e6 0x104c2e08d7703a6 0x1b0c11984430882)))) (q (q (q (w 0x6e009801a8053 0x8c00380291919 0x6c4794025804a 0xa619f83708037) (w 0x21dc64880b11262 0x246c64987ab0f5a 0x1418682a303be 0x8c479801b124a)) (q (w 0x24bc012892b0bd2 0x6e0038915002a 0xcfc30b81df008d 0x6e189801a8047) (w 0x29c2012c41b0da6 0x10448a40338036 0x6c1338025000e 0xcc015801b0a5e))) (q (q (w 0x1e00d86d3002a 0x364069802d12f9 0x9619f81328037 0x3242013c30d004d) (w 0xa8c12a87e70f3e 0x144430780188057 0x31345de8e910302 0x21142f6844f00d6)) (q (w 0x1fa43c087ad0f3e 0xcf412a87e50fce 0x1415189c311de 0x4944a880151436) (w 0x66013899f032a 0x187c2958e791899 0xa8c2f6805f143a 0x4944a880151436))))))) (q (q (q (q (q (q (w 0x2dac50e402d800a 0x1c0168a110046 0x9c4cf82450032 0x286c002812512a2) (w 0x92200cc0f1002a 0x101a011c01901e2 0x67c4f9802d9d82 0x77c011899f061a)) (q (w 0x5450d82a31fa6 0x64002812512a2 0x3f4c53a899e8047 0xf347ea84ac8067) (w 0x10ca01cc01513fe 0x2408d403d883a 0x17b4078803917c6 0x254402180151436))) (q (q (w 0x286c151803d079e 0x140928951002a 0x284401982450066 0x2607880190046) (w 0x2600491031225 0x34f200cc1ad000d 0x405a011c2a30c3e 0x19740d940338c3a)) (q (w 0xf6285870e8073 0x2201fccc902ed 0xc3413289390282 0x1166a283130083) (w 0x1a023ca85000d 0x8c4cd405381b6 0xa7c15b899a8047 0x8e011899c80af)))) (q (q (q (w 0x250a02dc1b11325 0x16ca02ec9390026 0x89a02fc5a10c26 0x2672030c22b045a) (w 0x34c43640498092 0x56c3308a1880cf 0x1b600a904480d7 0xa4a03bc5ed1335)) (q (w 0x243a040c043018a 0x1a043c90b0bd2 0x1f8c77e408b829a 0x962014c29f0052) (w 0xb746be81cf0416 0x2360ef85a30456 0x26ea047c4c70011 0x544874093802a))) (q (q (w 0x25e24b85c2812b 0x239a04dc4cb0011 0xc4402040a1802a 0x1ae2d5806a8083) (w 0x4c2054c4e1199d 0xd0463940ab8c1a 0x1a60348078815b 0x81203cc5e5013d)) (q (w 0x1bec004409f866e 0x2ce36580088163 0x2205ac6f70011 0xdcc00440b78df2) (w 0x2f639880088173 0x22060c7330011 0x1c742ba40098e5e 0x32606a8006818f))))) (q (q (q (q (w 0x1a065c0cf000d 0x14e400340cd81a2 0x3462528006819f 0x372003c149000d) (w 0x186c1f240d5825a 0x35c07a83e281af 0xecc2f083c91cda 0x186c42688530ffa)) (q (w 0x3f4c04780f681af 0x2402880c081b3 0x36e065887880a3 0x3b144cb81690059) (w 0x57400a893900ae 0x352016c0e3000a 0x1c417680db05ca 0x41c23e802d0622))) (q (q (w 0x3324221402d9f16 0x264c1e68fcf15ae 0xb400e823b0992 0x83449c83971fa6) (w 0x2e44044407181c6 0x195405d8009017a 0x113c072869101fe 0x74264841d1326)) (q (w 0x10c1cb8fd3005a 0x1eb443b87b1175e 0x1eac58b85b9075a 0x5402b80e31926) (w 0x24e40ae85e90c36 0x265c002820d02d2 0x1c67e986d100e2 0x1ea40c280e50305)))) (q (q (q (w 0x740ae89bd0226 0x5402b8071005a 0x122c49c8043000a 0x128c034408981c6) (w 0x2244c984c90226 0x57400a848b1272 0x38c002802d003a 0x25bc3e783f68113)) (q (w 0x3ed45a6818510c2 0x2241e783f51326 0x1c4016801d02ba 0x2264cb80e3020e) (w 0x42f40f38f6312dd 0x3ed420d8ad70826 0x132420e8993079a 0x57407180890476))) (q (q (w 0x1c6038802d003a 0x3f3c71789d31271 0x5742f084d311f6 0xb400e84c91326) (w 0x2674026815c8113 0x3d84178404d80e2 0x46406680d58082 0x21e406980d4819b)) (q (w 0x1dc49c81f90826 0x134c26483cd002a 0x22420d802d003a 0x21f442280cc80ef) (w 0x7e4026868d10f2 0x267426988fb0402 0x57420e844f00e2 0x104c207865500ee)))))) (q (q (q (q (q (w 0x13241e680890836 0x110a026c02d003a 0x7426483cd0016 0x2702005c089005a) (w 0x17fc3608e15016e 0x16f456b896f0782 0x264c0e9846b0b82 0x103c20e84d311f6)) (q (w 0xf34044841b0826 0x336016801d0992 0x134066800b10f1 0x13602990ea8017) (w 0x15c0ef8ebf10fd 0x57400a80050046 0x7420e84d311f6 0x1c40058997005a))) (q (q (w 0xe94111804c8047 0x43ac0f38a80809b 0x46432a8053082a 0x293c3cf88450d1a) (w 0x134449889b113a 0x185c01180050082 0xf3403b800b132e 0x267426988fb0992)) (q (w 0x7420e844f00e2 0x394044815d005a 0x1324269899311f6 0x2e0c9802d003a) (w 0xe6a011c09b00a1 0x2b94037402d8032 0xb9417180be809b 0x23c060405781e2)))) (q (q (q (w 0x1c61a380bc80df 0x1fa03bc05705e5 0x437417980c900a6 0x2254111408986fe) (w 0x545068a0f0a26 0x9e408d409b831e 0x7407583470692 0x14bc04d8f1f072e)) (q (w 0xc044833d0626 0x1400a8a0d054e 0x283c11182528137 0xa9c1c787e314c6) (w 0xcf40c38015141a 0x78c09c8008817b 0x9e48898eb30172 0x1fc7e980bd030a))) (q (q (w 0x2c4255805706fe 0x26c485871f0236 0x1400a8a0d054e 0x27da004c0030112) (w 0x26c03f800902ce 0x1a2004c00306fe 0x1a600a84a3083a 0x32c28382bb000d)) (q (w 0xc3486e82ec800f 0x1c5a004c009132e 0x34438d407f81a2 0x1b42f3800e8113) (w 0x7b4041406d8012 0x14ba041c21b0426 0x1941c7409b8626 0x227c0cc40658fd6))))) (q (q (q (q (w 0x77c14f806510aa 0xe5c03f4065867e 0x2e602b804680ff 0x19205ec2091221) (w 0x240098065810e 0x2e40328008810f 0x2c0028087003a 0x1fc03d80150136)) (q (w 0x172032c09b0016 0x24e447a8057008e 0x101a023c09b00ca 0x14640128899109e) (w 0x25400980bd000a 0x4c04d8009008e 0x32012c00b003a 0x92006c0b7016a))) (q (q (w 0x14ba012c04504a6 0x3bf2023c0250636 0x1e341f287eb05fa 0x121442681b110aa) (w 0x10424582a70daa 0x189410080951fa6 0x140238013017a 0x2c00e80250012)) (q (w 0x3f4c020819e80bb 0x11c02e80250402 0x2f3c4fd4025804e 0x11e059806e8083) (w 0x22428384230405 0x80a02ec01501a2 0x19638a903d0bfe 0x1e06880070115)))) (q (q (q (w 0x1140028b1b00e9 0x24012801d002a 0x1f8c58b81d880df 0xf4480d86a703f6) (w 0xcfc3128f330e12 0x1be75e806e80f7 0x1ecc1a8808304bd 0x227c014844b0f7e)) (q (w 0x1ec2f481ab015a 0xa7c0ef8625067e 0x22bc47e8005012a 0x2c012800900de) (w 0xa403789108053 0x2e400e4029808a 0x1be014800b0026 0x1414f86250159))) (q (q (w 0x94004800b00de 0x3c405c804880df 0xa60378029133a 0xac03dc0151431) (w 0x1bc4ce8029000a 0xa602280250012 0x72037c0cb017d 0x9400280091636)) (q (w 0x20e067871680ff 0x1fe014839700fe 0x54043c0010039 0xe5c38b80cf0117) (w 0xa4012807f015b 0x94015800880ff 0xae005800500fe 0xa74015808b0049)))))))) (q (q (q (q (q (q (w 0x27ea03fc02b012a 0x2474980e5074e 0x1c41c2408b802a 0x2e743d687e500ca) (w 0x940ca80570116 0xe5c00281df053e 0xcf47e980150012 0x7401580ad000a)) (q (w 0xa4012800b0026 0x9c106804500fe 0x9627380508027 0x57400a8355010d) (w 0x3ba013c0130006 0x884061873d03ee 0x6240468159022a 0x224c55587d10a26))) (q (q (w 0x13c44c884f0f26 0x227c3df862503be 0x2400983431666 0x20c0298a408053) (w 0xc3403d8001003a 0x132416f402b82ba 0xc435f89fb1126 0x14c87582ef0462)) (q (w 0xac381862500ea 0xc0ae830d0012 0x27a015c0150026 0x1f4c5d7804f1cbe) (w 0x1043e387cd0f76 0xcdc00782d706ba 0x74573860900c6 0x24c03d8001010a)))) (q (q (q (w 0xc0ae830d0142 0x5400781df0026 0x25401581890012 0x29c0e84001804e) (w 0x16e409a82690a02 0x2ec021805f1afa 0x1e4c427884500da 0x227c44c889d2072)) (q (w 0x144c0148f570236 0x62400086250686 0x3c18681df0056 0x2840138095002a) (w 0x24001815d0126 0x18415840018026 0x31c02e4027866e 0xb438b80590de2))) (q (q (w 0x2a4009801901a2 0xa60008015006a 0xa458080810235 0x1a404a89fb003a) (w 0x3c186809b0a7a 0xc0ae807b002a 0x3062007c0010026 0x4c001800b083a)) (q (w 0x5400780010132 0x2402a8a748003 0x1a007c0010026 0x9345bf40078862) (w 0x212c43988931ece 0x176c009865d0c36 0x1a014c0090002 0x1c5c37882030846))))) (q (q (q (q (w 0x6406880892226 0xc00580010d06 0xe400940078026 0x122c00480010c36) (w 0x740008045089e 0x2a4c03382f48033 0xc34558848b1f6a 0x400c80030016)) (q (w 0x9a00cc0450026 0x123c08d84690a2e 0x3140108b011f76 0x1f443ab80070246) (w 0x214c4fe88d71356 0xecc42680d71096 0x14f4186861b003a 0x176c2cf809b017a))) (q (q (w 0xc00580190916 0x2400080450026 0x1ad414a804c800f 0x1c20e819f0d6e) (w 0xc005830d0032 0xd1c00f40078026 0x122c0148aab0122 0x11400386dd0032)) (q (w 0x4c001800b0002 0x4c001800b001e 0xe001800a8003 0xf8a000c0010009) (w 0x16ac00040078076 0x3e2de80008013 0x4e2388479007d 0x200cc3c10001)))) (q (q (q (w 0x1704000401f8c8e 0x9e31a80008043 0x2014cc0d0001 0x12c000402b991a) (w 0x26004809c805b 0x2018c1970001 0x1ac0004035893a 0x604b80008073)) (q (w 0xf342378161007d 0x9ac2ff800d081e 0x54010800f0032 0xbc002800b0006) (w 0xa2006c41b158a 0x3c01080270026 0x9c088400f805a 0x3c0064013803e))) (q (q (w 0xb4009400d8836 0x36006802a801f 0x3142003c3b5000d 0x102c012401380fa) (w 0x4c7734019801a 0x8a009c81d0256 0xa00fc00d0816 0x287c0054021943e)) (q (w 0x14c011c0770017 0x1f943d68078804b 0xcf40ca852b183a 0x10c0058005053e) (w 0xd436b4027801a 0xa60108fd30622 0x144c0a88093004d 0xa40228025000a)))))) (w 0x13c00b00ae 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,129756667994261),(1,1572991),(2,44),(3,12101532533448654528517),(4,3911115113777477492740),(5,64),(6,102),(7,1139545961561538738),(8,1531274456545337363),(9,68623951128478647918109619389087662146),(10,241),(12,9224480054319337136254),(13,117108861214785),(14,1736788),(15,9224480054319202156640),(16,127),(17,1212441),(18,14294417433),(19,117106377760793),(20,14295646377),(21,212),(22,2072827),(24,139102516346904),(25,14020088508101597700156),(27,562999986905120788),(28,130306758639728),(30,14020088505352818696252),(34,1376296),(35,1126018117094326368),(36,1135023667216056444),(41,14295408668),(43,12013019161),(45,963886881375977558),(55,729666712517484572),(57,12101573075742717829188),(71,122609975935072),(74,10201464856),(81,309519165813086324480763338793),(82,1126035160867233955),(85,37783101309060161714225200),(87,463906499706855465),(88,16845856894),(94,83571205996568),(101,10000424988),(108,968389381894160480),(118,86871620378770),(133,14020088508101261893661),(141,1523770),(144,13577312604388663762992),(191,14227611673),(245,732894659211594710523152982024),(271,10330613566178083414036),(297,14295220320),(299,13208377722364784074822),(334,14295441534),(364,13208377720163478659113),(466,1711436585461309485),(487,1630311),(573,981902380739747986),(578,14564384864),(606,999917878962077846),(683,8032096675049588280127517135863814),(928,14647012050793696116740),(960,3449113),(975,3481969),(985,3547433),(1021,3449161),(1034,3449173),(1038,3383639),(1067,3383655),(1295,193),(1323,2015401),(1329,3416445),(1356,1126035161471426738),(1361,96718234826097956214775833),(1376,4612172460518827106333),(1574,13577312604388730871856),(1636,137455463973027),(1773,10201759768),(1808,309521886228275893918706802729),(1923,12101573075742046683144),(1946,120960709206164),(2025,2023550),(2102,16980476091),(2185,16980345019)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2478501 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x332454c80390001 0x600a8a19005a 0x2a8c3f28781043d 0x8c05d801b0002) (w 0xcf40148045004e 0x140108fd3004a 0x22000c00b00ae 0x3c1c0398257002e)) (q (w 0x13fc79a89070792 0x1fec019870f09f6 0x21dc029885714c6 0x3134560887310ea) (w 0xa9c23e833f0c3e 0x1784227800b000a 0x24440068001012a 0x482000c0010062))) (q (q (w 0x187c01e889b0f3e 0x254153801d067e 0x2c002800102fe 0x640074009801a) (w 0x46c170906d2226 0xb452b88f5015e 0x847e98015000a 0x34005800102fe)) (q (w 0x3c0048048801f 0x94a000ca1f0002 0x11a004c0010042 0x1aec23b80ed02ea) (w 0x121404780d9097a 0x340008021079e 0x2c0bf8dda801f 0x75c0f540178012)))) (q (q (q (w 0x121c2ab83db0e82 0x12bc16c80070022 0x215c3d987fb102a 0x22642248453103a) (w 0x42c0518893113e 0x23d445788fd0a32 0xa9c52b85e10156 0x2f404a8005067e)) (q (w 0x16c1e4801d08ca 0x5fc0108fd3001e 0x3400480010016 0x7c23d4007943e) (w 0x3f4c00a80b1014a 0x3c01080010012 0x5c065800b00de 0x11240094007800e))) (q (q (w 0x1b8c1d28e211126 0x2ec01b800711f2 0x3c02d83c9002e 0x295c47a85e10156) (w 0x2f47e982a7067e 0x740bf88fd012a 0x2c00280010012 0x650f800d0042)) (w 0x287c00080030539 0x56 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h36 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3660,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z970,Z4147,Z970,Z970⟩,(R u101 Z1892 101),(R u101 Z2734 101)⟩,⟨⟨Z334,Z3833,Z334,Z334⟩,(R u71 Z1161 71),Z2124,Z2858⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3949,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2333,Z3155⟩,⟨⟨Z764,Z4060,Z764,Z764⟩,Z1609,(R Z2457 u44 44),Z3434⟩⟩,⟨⟨⟨Z61,Z3719,Z61,Z61⟩,(R (R Z1020 u82 82) u116 116),(R u101 Z1932 101),Z2769⟩,⟨⟨(R u71 Z370 71),Z3880,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1194,(R Z2164 u122 122),(R Z2909 u128 128)⟩,⟨⟨Z631,Z3969,Z631,Z631⟩,Z1469,Z2359,Z3231⟩,⟨⟨Z788,Z4082,Z788,Z788⟩,(R u37 (R u1 Z1672 1) 37),(R u57 Z2493 57),Z3495⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3760,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),Z2793⟩,⟨⟨Z447,Z3908,Z447,Z447⟩,Z1221,Z2220,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z691,Z3989,Z691,Z691⟩,Z1516,Z2378,Z3322⟩,⟨⟨Z811,Z4100,Z811,Z811⟩,Z1755,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3545⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3792,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1105,(R Z2060 u100 100),Z2815⟩,⟨⟨(R u27 Z496 27),Z3928,(R u27 Z496 27),(R u27 Z496 27)⟩,(R u121 (R u90 Z1268 90) 121),(R u37 Z2294 37),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z723 7),Z4009,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1569,Z2408,Z3373⟩,⟨⟨Z880,Z4129,Z880,Z880⟩,(R u36 Z1841 36),(R u36 Z2653 36),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,Z4152,Z976,Z976⟩,(R u101 Z1899 101),Z2753⟩,⟨⟨(R u7 Z341 7),Z3841,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),(R (R Z2140 u44 44) u58 58),Z2869⟩,⟨⟨Z590,Z3953,Z590,Z590⟩,(R u90 Z1431 90),Z2340,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z771,Z4065,Z771,Z771⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2461 u44 44) u64 64),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1025,(R u101 Z1937 101),Z2773⟩,⟨⟨(R u1 Z405 1),Z3884,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1199,(R Z2169 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z647 u69 69),Z3973,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1495 u94 94),Z2366,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z798,Z4086,Z798,Z798⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2506 57),Z3508⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3764,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1076,(R u36 Z2023 36),Z2797⟩,⟨⟨Z458,Z3913,Z458,Z458⟩,Z1225,(R u124 Z2252 124),(R u121 Z3036 121)⟩,⟨⟨(R Z702 u94 94),Z3993,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u27 Z1554 27),Z2382,Z3327⟩,⟨⟨(R u1 Z823 1),Z4115,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1773 36),(R Z2616 u59 59),Z3575⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3820,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1124 u82 82) u94 94),(R u57 Z2074 57),Z2824⟩,⟨⟨(R u27 Z512 27),Z3932,(R u27 Z512 27),(R u27 Z512 27)⟩,(R u121 Z1280 121),(R u101 Z2307 101),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z736 71),Z4013,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1582,Z2415,Z3386⟩,⟨⟨(R u27 Z919 27),Z4133,(R u27 Z919 27),(R u27 Z919 27)⟩,(R u37 Z1873 37),Z2660,Z3618⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3707,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨(R Z991 u28 28),Z4157,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1906 37),Z2758⟩,⟨⟨Z360,Z3868,Z360,Z360⟩,(R u71 Z1175 71),Z2145,Z2882⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,(R u124 (R u90 Z1435 90) 124),Z2344,Z3192⟩,⟨⟨Z775,Z4070,Z775,Z775⟩,Z1637,Z2479,Z3452⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3752,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1046 u5 5),(R u101 Z1941 101),Z2781⟩,⟨⟨(R u65 Z424 65),Z3896,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1205,(R (R Z2193 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨Z665,Z3978,Z665,Z665⟩,Z1502,Z2370,(R Z3259 u128 128)⟩,⟨⟨Z802,Z4090,Z802,Z802⟩,(R u36 Z1724 36),(R Z2562 u58 58),Z3514⟩⟩,⟨⟨⟨Z264,Z3780,Z264,Z264⟩,Z1092,(R u36 Z2029 36),Z2802⟩,⟨⟨Z473,Z3920,Z473,Z473⟩,Z1231,(R u124 Z2261 124),(R (R u124 (R (R Z3099 u116 116) u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z707 7),Z3998,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u27 Z1559 27),Z2389,Z3333⟩,⟨⟨(R u65 Z849 65),Z4119,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1817,(R (R Z2642 u113 113) u116 116),Z3589⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3825,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1135 7),(R u121 Z2096 121),Z2834⟩,⟨⟨Z546,Z3938,Z546,Z546⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),(R u101 Z2316 101),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z745 71),Z4051,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1594,Z2430,Z3397⟩,⟨⟨(R u27 Z926 27),Z4138,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u37 Z1880 37),(R u37 Z2703 37),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3713,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z995 u28 28),Z4163,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1911 37),Z2765⟩,⟨⟨(R u71 Z366 71),Z3876,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1187,Z2154,Z2888⟩,⟨⟨(R Z621 u5 5),Z3964,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 Z1439 124),Z2348,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z779,Z4074,Z779,Z779⟩,(R Z1657 u128 128),(R Z2485 u128 128),Z3472⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3756,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1051,(R u37 (R u7 Z1973 7) 37),Z2788⟩,⟨⟨Z436,Z3900,Z436,Z436⟩,Z1213,Z2201,(R u121 Z2938 121)⟩,⟨⟨Z679,Z3984,Z679,Z679⟩,Z1509,Z2374,Z3263⟩,⟨⟨Z806,Z4094,Z806,Z806⟩,Z1729,(R Z2567 u58 58),Z3527⟩⟩,⟨⟨⟨Z287,Z3786,Z287,Z287⟩,Z1098,Z2051,Z2808⟩,⟨⟨(R u90 Z482 90),Z3924,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u57 (R u27 Z1250 27) 57),Z2276,(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z716 7),Z4004,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u27 Z1564 27),Z2401,Z3338⟩,⟨⟨Z868,Z4123,Z868,Z868⟩,(R u36 Z1830 36),(R Z2646 u113 113),Z3599⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3829,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1145 7),(R u121 Z2109 121),Z2843⟩,⟨⟨Z557,Z3944,Z557,Z557⟩,(R u27 Z1353 27),Z2325,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z751 71),Z4056,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1602 u91 91),Z2437,Z3424⟩,⟨⟨Z947,Z4142,Z947,Z947⟩,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3661,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z971,Z4148,Z971,Z971⟩,(R u101 Z1895 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z335 7),Z3835,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1163 71),Z2126,Z2859⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3950,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2335,Z3158⟩,⟨⟨Z765,Z4061,Z765,Z765⟩,Z1614,(R (R Z2458 u44 44) u64 64),Z3436⟩⟩,⟨⟨⟨Z88,Z3721,Z88,Z88⟩,(R Z1021 u116 116),(R u101 Z1933 101),Z2770⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1195,(R Z2166 u122 122),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z632,Z3970,Z632,Z632⟩,Z1470,Z2361,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z790,Z4083,Z790,Z790⟩,(R u37 (R u1 Z1677 1) 37),(R u57 Z2497 57),Z3501⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3761,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1060,(R u101 (R u71 Z2000 71) 101),Z2794⟩,⟨⟨Z451,Z3909,Z451,Z451⟩,Z1222,Z2221,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z696,Z3990,Z696,Z696⟩,Z1520,Z2379,Z3323⟩,⟨⟨(R u1 Z814 1),Z4101,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1760 u66 66) u100 100),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3550⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3803,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1112,Z2064,Z2817⟩,⟨⟨(R u27 Z499 27),Z3929,(R u27 Z499 27),(R u27 Z499 27)⟩,(R u121 (R u90 Z1270 90) 121),(R u37 Z2296 37),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z725 7),Z4010,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u27 Z1571 27),Z2409,Z3382⟩,⟨⟨Z883,Z4130,Z883,Z883⟩,(R (R u36 Z1842 36) u44 44),Z2654,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,Z4153,Z977,Z977⟩,(R u101 Z1901 101),Z2754⟩,⟨⟨(R u7 Z342 7),Z3854,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1171 71),(R (R Z2141 u44 44) u58 58),Z2875⟩,⟨⟨Z594,Z3954,Z594,Z594⟩,(R u90 Z1432 90),Z2341,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z772,Z4066,Z772,Z772⟩,(R Z1630 u64 64),Z2465,Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3739,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1028,(R u101 Z1938 101),Z2776⟩,⟨⟨Z410,Z3885,Z410,Z410⟩,Z1200,Z2170,(R u57 Z2925 57)⟩,⟨⟨(R Z651 u69 69),Z3974,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1496 u94 94),Z2367,(R Z3237 u59 59)⟩,⟨⟨Z799,Z4087,Z799,Z799⟩,(R u101 (R u65 Z1703 65) 101),Z2541,Z3509⟩⟩,⟨⟨⟨Z247,Z3775,Z247,Z247⟩,Z1083,Z2025,Z2798⟩,⟨⟨(R Z461 u26 26),Z3914,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1226,(R u124 Z2255 124),(R u121 Z3037 121)⟩,⟨⟨(R Z703 u94 94),Z3994,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1556,Z2383,Z3328⟩,⟨⟨(R u1 Z827 1),Z4116,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1791,(R Z2618 u59 59),Z3577⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3822,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1125 u82 82),(R u57 Z2076 57),Z2829⟩,⟨⟨Z515,Z3935,Z515,Z515⟩,(R u90 Z1317 90),(R u101 Z2310 101),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z739 71),Z4015,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1583,Z2418,Z3388⟩,⟨⟨Z921,Z4134,Z921,Z921⟩,(R u37 Z1874 37),(R u36 Z2663 36),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z992 u28 28),Z4158,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1908 37),Z2760⟩,⟨⟨(R u71 Z362 71),Z3873,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,Z2147,(R Z2883 u64 64)⟩,⟨⟨Z602,Z3959,Z602,Z602⟩,(R u124 (R u90 Z1436 90) 124),Z2345,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z776,Z4071,Z776,Z776⟩,(R (R Z1654 u94 94) u128 128),(R Z2482 u128 128),Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3753,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1047 u5 5),Z1958,Z2783⟩,⟨⟨(R u65 Z427 65),Z3897,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1209,(R (R Z2194 u44 44) u59 59),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z670,Z3979,Z670,Z670⟩,Z1503,Z2371,(R Z3260 u128 128)⟩,⟨⟨Z803,Z4091,Z803,Z803⟩,(R u36 Z1726 36),(R Z2563 u58 58),Z3515⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3782,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1094,(R u36 Z2030 36),Z2803⟩,⟨⟨(R u90 Z476 90),Z3921,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1233,(R u124 Z2265 124),(R (R u124 (R (R Z3100 u116 116) u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4001,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u27 Z1560 27),Z2392,Z3335⟩,⟨⟨(R u65 Z851 65),Z4120,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u36 Z1819 36),(R (R Z2643 u113 113) u116 116),Z3591⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3826,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1137 7),(R u121 Z2100 121),Z2837⟩,⟨⟨Z547,Z3939,Z547,Z547⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z746 71),Z4052,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1595,Z2432,Z3401⟩,⟨⟨(R u27 Z932 27),Z4139,(R u27 Z932 27),(R u27 Z932 27)⟩,(R u37 Z1882 37),(R u37 Z2706 37),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z996 u28 28),Z4164,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u37 Z1912 37),Z2766⟩,⟨⟨(R u71 Z367 71),Z3877,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1189,Z2156,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R Z623 u5 5),Z3965,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u124 Z1440 124),Z2353,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z780,Z4075,Z780,Z780⟩,(R (R Z1658 u94 94) u128 128),(R Z2486 u128 128),Z3477⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3757,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1053,(R u37 (R u7 Z1974 7) 37),Z2790⟩,⟨⟨Z440,Z3901,Z440,Z440⟩,Z1217,Z2217,(R u121 Z2940 121)⟩,⟨⟨Z683,Z3985,Z683,Z683⟩,Z1510,Z2375,Z3318⟩,⟨⟨Z807,Z4095,Z807,Z807⟩,Z1730,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3528⟩⟩,⟨⟨⟨Z293,Z3787,Z293,Z293⟩,Z1100,Z2053,Z2810⟩,⟨⟨(R u90 Z485 90),Z3925,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2278 37),Z3105⟩,⟨⟨(R u7 Z719 7),Z4006,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u27 Z1565 27),Z2404,Z3339⟩,⟨⟨Z871,Z4124,Z871,Z871⟩,(R u36 Z1831 36),Z2648,Z3602⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3830,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1146 7),Z2112,Z2850⟩,⟨⟨(R Z568 u44 44),Z3945,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u27 Z1355 27),Z2329,(R u121 Z3144 121)⟩,⟨⟨Z754,Z4057,Z754,Z754⟩,(R Z1604 u91 91),Z2444,Z3427⟩,⟨⟨Z956,Z4143,Z956,Z956⟩,(R u101 Z1889 101),(R u37 Z2719 37),Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z973,Z4149,Z973,Z973⟩,(R u101 Z1896 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 Z339 7),Z3837,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1165 71),Z2135,Z2862⟩,⟨⟨Z585,Z3951,Z585,Z585⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2336,Z3178⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,(R Z1627 u28 28),(R Z2459 u64 64),Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3722,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1022 u82 82) u116 116),(R u101 Z1934 101),Z2771⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1196,(R Z2167 u122 122),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z635,Z3971,Z635,Z635⟩,Z1473,Z2362,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z794,Z4084,Z794,Z794⟩,(R u37 (R u1 Z1678 1) 37),(R u57 Z2499 57),Z3503⟩⟩,⟨⟨⟨Z184,Z3762,Z184,Z184⟩,(R Z1072 u69 69),Z2011,Z2795⟩,⟨⟨Z453,Z3910,Z453,Z453⟩,Z1223,Z2222,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R Z699 u94 94),Z3991,(R Z699 u94 94),(R Z699 u94 94)⟩,(R Z1525 u26 26),Z2380,Z3324⟩,⟨⟨(R u1 Z817 1),Z4102,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1761 u66 66) u100 100),Z2594,Z3572⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3816,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1118,(R u57 Z2067 57),Z2819⟩,⟨⟨(R u27 Z503 27),Z3930,(R u27 Z503 27),(R u27 Z503 27)⟩,(R u121 (R u90 Z1271 90) 121),Z2299,(R u57 Z3116 57)⟩,⟨⟨Z728,Z4011,Z728,Z728⟩,(R u27 Z1572 27),Z2411,Z3384⟩,⟨⟨(R Z885 u26 26),Z4131,(R Z885 u26 26),(R Z885 u26 26)⟩,(R (R u36 Z1843 36) u44 44),(R u36 Z2657 36),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4154,Z982,Z982⟩,(R u101 (R Z1904 u69 69) 101),Z2755⟩,⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1172 71),(R Z2142 u58 58),(R Z2880 u64 64)⟩,⟨⟨Z596,Z3955,Z596,Z596⟩,(R u124 (R u90 Z1433 90) 124),Z2342,(R Z3183 u58 58)⟩,⟨⟨Z773,Z4068,Z773,Z773⟩,(R (R Z1631 u28 28) u64 64),Z2472,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3746,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1032,(R u101 Z1939 101),Z2777⟩,⟨⟨(R u65 Z415 65),Z3886,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1201,Z2188,(R u57 Z2926 57)⟩,⟨⟨Z652,Z3975,Z652,Z652⟩,(R Z1497 u94 94),Z2368,Z3257⟩,⟨⟨Z800,Z4088,Z800,Z800⟩,Z1712,Z2551,Z3510⟩⟩,⟨⟨⟨Z259,Z3776,Z259,Z259⟩,Z1087,Z2026,Z2799⟩,⟨⟨(R u90 Z469 90),Z3918,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1228,Z2256,(R u121 Z3039 121)⟩,⟨⟨(R Z704 u94 94),Z3995,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1557,Z2385,Z3330⟩,⟨⟨(R u1 Z830 1),Z4117,(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1813 u100 100),(R Z2619 u59 59),Z3578⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3823,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1127 u82 82) u94 94),(R u57 Z2080 57),Z2832⟩,⟨⟨(R Z540 u91 91),Z3936,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R u101 Z2311 101),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z740 71),Z4016,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1588,Z2420,Z3390⟩,⟨⟨(R u27 Z922 27),Z4135,(R u27 Z922 27),(R u27 Z922 27)⟩,(R u37 Z1875 37),(R u36 Z2666 36),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3710,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,Z4160,Z993,Z993⟩,(R u37 Z1909 37),Z2762⟩,⟨⟨(R u71 Z363 71),Z3874,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1183,Z2150,(R Z2884 u64 64)⟩,⟨⟨Z605,Z3960,Z605,Z605⟩,Z1437,Z2346,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z777,Z4072,Z777,Z777⟩,(R (R Z1655 u94 94) u128 128),Z2483,Z3467⟩⟩,⟨⟨⟨Z141,Z3754,Z141,Z141⟩,(R Z1049 u5 5),(R u37 (R u7 Z1962 7) 37),Z2784⟩,⟨⟨(R u65 Z430 65),Z3898,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1210,(R (R Z2195 u44 44) u59 59),(R u121 Z2935 121)⟩,⟨⟨Z675,Z3980,Z675,Z675⟩,Z1504,Z2372,(R Z3261 u128 128)⟩,⟨⟨Z804,Z4092,Z804,Z804⟩,(R u36 Z1727 36),(R Z2565 u58 58),Z3524⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3783,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1095,Z2031,Z2806⟩,⟨⟨(R u90 Z478 90),Z3922,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1235,(R u124 Z2268 124),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4002,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1562,Z2394,Z3336⟩,⟨⟨(R (R Z859 u82 82) u113 113),Z4121,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,(R u36 Z1822 36),(R (R Z2644 u113 113) u116 116),Z3593⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3827,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1139 7),(R u121 Z2102 121),Z2839⟩,⟨⟨Z548,Z3940,Z548,Z548⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨⟨(R u71 Z748 71),Z4054,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1600 u91 91),Z2434,Z3408⟩,⟨⟨(R u27 Z935 27),Z4140,(R u27 Z935 27),(R u27 Z935 27)⟩,(R u37 Z1883 37),(R u37 Z2710 37),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3716,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1017 u82 82),Z4167,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u37 Z1913 37),Z2767⟩,⟨⟨(R u71 Z368 71),Z3878,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1191,Z2158,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R Z625 u5 5),Z3966,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1447,Z2356,Z3211⟩,⟨⟨Z782,Z4077,Z782,Z782⟩,Z1659,(R Z2487 u128 128),Z3479⟩⟩,⟨⟨⟨Z158,Z3758,Z158,Z158⟩,Z1054,(R u101 (R u71 Z1988 71) 101),Z2791⟩,⟨⟨Z441,Z3902,Z441,Z441⟩,Z1219,Z2218,(R u121 Z2941 121)⟩,⟨⟨Z685,Z3986,Z685,Z685⟩,Z1514,Z2376,Z3319⟩,⟨⟨Z809,Z4096,Z809,Z809⟩,Z1732,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3531⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3789,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1101,Z2057,Z2811⟩,⟨⟨(R Z488 u66 66),Z3926,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u57 Z1253 57),(R u37 Z2285 37),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z720 7),Z4007,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u27 Z1566 27),Z2406,Z3341⟩,⟨⟨Z876,Z4125,Z876,Z876⟩,(R (R u36 Z1839 36) u44 44),(R u36 Z2650 36),Z3604⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3831,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1148 7),Z2117,Z2855⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3946,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u27 Z1358 27),Z2330,(R u121 Z3149 121)⟩,⟨⟨Z758,Z4058,Z758,Z758⟩,(R Z1605 u91 91),Z2450,Z3432⟩,⟨⟨(R Z964 u91 91),Z4145,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u101 Z1890 101),Z2722,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z974,Z4151,Z974,Z974⟩,(R u101 Z1898 101),(R Z2748 u113 113)⟩,⟨⟨(R u7 Z340 7),Z3840,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),(R (R Z2138 u44 44) u58 58),Z2863⟩,⟨⟨Z588,Z3952,Z588,Z588⟩,(R (R u27 Z1367 27) u59 59),Z2339,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z770,Z4064,Z770,Z770⟩,(R (R Z1628 u28 28) u64 64),(R (R Z2460 u44 44) u64 64),Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3724,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1023,(R u101 Z1936 101),Z2772⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1197,(R Z2168 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z644,Z3972,Z644,Z644⟩,(R Z1494 u94 94),Z2365,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z797,Z4085,Z797,Z797⟩,(R u101 (R u65 Z1692 65) 101),(R u57 Z2503 57),Z3505⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3763,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R Z1075 u69 69),(R u36 Z2022 36),Z2796⟩,⟨⟨Z455,Z3912,Z455,Z455⟩,Z1224,Z2250,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R Z701 u94 94),Z3992,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1553,Z2381,Z3325⟩,⟨⟨(R u1 Z821 1),Z4114,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1765,(R Z2615 u59 59),Z3574⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3817,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1123 u82 82) u94 94),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u27 Z509 27),Z3931,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u121 Z1279 121),(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨⟨(R u71 Z733 71),Z4012,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1581,Z2414,Z3385⟩,⟨⟨Z917,Z4132,Z917,Z917⟩,(R (R u36 Z1844 36) u44 44),(R u36 Z2659 36),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4156,Z989,Z989⟩,Z1905,Z2757⟩,⟨⟨(R u7 Z344 7),Z3866,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1174 71),(R (R Z2143 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z597,Z3956,Z597,Z597⟩,(R u90 Z1434 90),Z2343,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z774,Z4069,Z774,Z774⟩,(R (R Z1632 u28 28) u64 64),Z2474,Z3449⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3750,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1041,(R u101 Z1940 101),Z2780⟩,⟨⟨(R u65 Z418 65),Z3895,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1202,(R (R Z2191 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z659,Z3976,Z659,Z659⟩,(R Z1498 u94 94),Z2369,(R Z3258 u128 128)⟩,⟨⟨Z801,Z4089,Z801,Z801⟩,(R u36 Z1723 36),Z2560,Z3512⟩⟩,⟨⟨⟨Z261,Z3778,Z261,Z261⟩,Z1089,(R u36 Z2028 36),Z2800⟩,⟨⟨(R u90 Z472 90),Z3919,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1229,(R u124 Z2259 124),(R u124 Z3088 124)⟩,⟨⟨Z705,Z3997,Z705,Z705⟩,(R u27 Z1558 27),Z2388,Z3331⟩,⟨⟨Z833,Z4118,Z833,Z833⟩,(R Z1814 u100 100),(R (R Z2641 u113 113) u116 116),Z3579⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3824,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1128 u82 82) u94 94),(R u121 Z2093 121),Z2833⟩,⟨⟨(R Z543 u91 91),Z3937,(R Z543 u91 91),(R Z543 u91 91)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),(R u101 Z2313 101),(R u121 Z3132 121)⟩,⟨⟨(R u71 Z742 71),Z4050,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1589,Z2427,Z3395⟩,⟨⟨Z924,Z4136,Z924,Z924⟩,(R u37 Z1879 37),Z2700,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3712,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z994 u28 28),Z4161,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1910 37),Z2764⟩,⟨⟨(R u71 Z364 71),Z3875,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1184,Z2152,(R Z2885 u64 64)⟩,⟨⟨Z609,Z3961,Z609,Z609⟩,(R u124 Z1438 124),Z2347,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z778,Z4073,Z778,Z778⟩,(R (R Z1656 u94 94) u128 128),(R Z2484 u128 128),Z3469⟩⟩,⟨⟨⟨Z155,Z3755,Z155,Z155⟩,Z1050,(R u37 (R u7 Z1971 7) 37),Z2786⟩,⟨⟨(R u65 Z431 65),Z3899,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1212,Z2197,(R u121 Z2937 121)⟩,⟨⟨Z678,Z3983,Z678,Z678⟩,Z1508,Z2373,(R Z3262 u128 128)⟩,⟨⟨Z805,Z4093,Z805,Z805⟩,(R u36 Z1728 36),(R Z2566 u58 58),Z3525⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3784,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1097,Z2035,Z2807⟩,⟨⟨Z479,Z3923,Z479,Z479⟩,(R u57 (R u27 Z1248 27) 57),(R Z2271 u100 100),(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩,⟨⟨(R u7 Z714 7),Z4003,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1563,Z2395,Z3337⟩,⟨⟨Z865,Z4122,Z865,Z865⟩,(R u36 Z1825 36),(R Z2645 u116 116),Z3596⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3828,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1141 7),(R u121 Z2106 121),Z2841⟩,⟨⟨Z551,Z3941,Z551,Z551⟩,(R u27 Z1352 27),(R u101 Z2322 101),(R u121 Z3142 121)⟩,⟨⟨(R u71 Z749 71),Z4055,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1601 u91 91),Z2435,Z3413⟩,⟨⟨Z940,Z4141,Z940,Z940⟩,(R u37 Z1885 37),(R u37 Z2712 37),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3718,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1018 u82 82) u116 116),(R u37 Z1915 37),Z2768⟩,⟨⟨(R u71 Z369 71),Z3879,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1193,Z2161,(R Z2908 u116 116)⟩,⟨⟨Z628,Z3967,Z628,Z628⟩,Z1468,Z2358,Z3225⟩,⟨⟨Z787,Z4078,Z787,Z787⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2490 57),Z3481⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3759,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1056,(R u101 (R u71 Z1997 71) 101),Z2792⟩,⟨⟨Z444,Z3907,Z444,Z444⟩,Z1220,Z2219,(R u121 Z2944 121)⟩,⟨⟨Z689,Z3988,Z689,Z689⟩,Z1515,Z2377,Z3321⟩,⟨⟨Z810,Z4099,Z810,Z810⟩,Z1737,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3534⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3791,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1102,(R Z2059 u100 100),Z2813⟩,⟨⟨Z493,Z3927,Z493,Z493⟩,(R u57 Z1254 57),(R u37 Z2291 37),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z722 7),Z4008,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1568,Z2407,Z3372⟩,⟨⟨Z877,Z4128,Z877,Z877⟩,(R (R u36 Z1840 36) u44 44),Z2651,Z3613⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3832,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1149 7),Z2122,Z2856⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3947,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2332,(R u121 Z3150 121)⟩,⟨⟨Z761,Z4059,Z761,Z761⟩,Z1606,(R (R Z2456 u44 44) u64 64),Z3433⟩,⟨⟨(R Z968 u91 91),Z4146,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u101 Z1891 101),(R u101 Z2729 101),Z3658⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
