import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (node (lf 141841429315588) (lf 17046683715) (lf 141841429315588) (lf 141841429315588)) (lf 7449468971) (lf 123709622493385) (lf 3178773)) (node (lf 7674638256168252833928) (lf 1531963) (lf 69825364451415) (lf 3522881)) (node (lf 32437673631771) (lf 4899512325) (lf 7315497005) (lf 3211631)) (node (lf 87045020344130017658339344) (lf 909391) (lf 1720444884832075870) (lf 138548935098396))) (node (node (node (lf 22541666230281) (lf 15034081376) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 6376087579) (lf 3277083)) (node (lf 1677893637) (lf 139101174472877) (lf 53332689952801) (lf 3260747)) (node (lf 10478164982626875818004) (lf 40136939708425) (lf 69826572574767) (lf 3449251)) (node (lf 24741763391493) (lf 132506252353737) (lf 16980582641) (lf 139649252048936))) (node (node (node (lf 9887797121270329483268) (lf 138552693194836) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132504104607917) (lf 53332555767837) (lf 3408169)) (node (lf 1252047977422446610) (lf 106115691405487) (lf 23891312676) (lf 3473751)) (node (lf 6375612447) (lf 7969930299079227113608) (lf 1657386792661942320) (lf 3539327)) (node (lf 1333091880732508196) (lf 12544200348022960848916) (lf 3162371) (lf 109963645616186))) (node (node (node (lf 1140957193) (lf 17046683750) (lf 1140957193) (lf 1140957193)) (lf 1556664) (lf 123709890928797) (lf 3473717)) (node (lf 84122774184073) (lf 1441187619047604256) (lf 7449960491) (lf 3539297)) (node (lf 14966841503) (lf 7315497029) (lf 8523833451) (lf 138548666662936)) (node (lf 11068532859376786292772) (lf 12617996332616565440534) (lf 3383707) (lf 117660629778496)))) (node (node (node (node (lf 4630585349) (lf 117661166649416) (lf 4630585349) (lf 4630585349)) (lf 12819243183) (lf 119311307448473) (lf 3277079)) (node (lf 5570207763) (lf 12752224443) (lf 105785658223678075989245982) (lf 3211591)) (node (lf 50031738740763) (lf 117111747322053) (lf 139104396091565) (lf 3408241)) (node (lf 106113677910169) (lf 1958095) (lf 17114587327) (lf 105564391079976))) (node (node (node (lf 9740061028098951421956) (lf 16107823216) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 62126769446929) (lf 14832853147) (lf 3440925)) (node (lf 5704425477) (lf 1135012671898615964) (lf 1585320401457348640) (lf 3342673)) (node (lf 103914654638235) (lf 12101424440460528091144) (lf 110620845065368920025317422) (lf 3391869)) (node (lf 2751766533) (lf 5704933395) (lf 16980517057) (lf 11543371820))) (node (node (node (lf 112160656195725) (lf 131955757547606) (lf 112160656195725) (lf 112160656195725)) (lf 8855301943827497320592) (lf 68725718556749) (lf 3195179)) (node (lf 14429708439) (lf 12953575583) (lf 196819964190758) (lf 3178845)) (node (lf 4228112407) (lf 876635) (lf 1007699) (lf 102264782405656)) (node (lf 127555161366664) (lf 990910679573102740) (lf 3252619) (lf 117660227125306))) (node (node (node (lf 3288473609) (lf 16913465468) (lf 3288473609) (lf 3288473609)) (lf 1556630) (lf 139103053717661) (lf 3391803)) (node (lf 119307817394327) (lf 1441187619047604256) (lf 68727060930667) (lf 3457381)) (node (lf 35736342749209) (lf 7315496973) (lf 8255135803) (lf 102265050841116)) (node (lf 129754989985965) (lf 118761685827734) (lf 3178765) (lf 16644571200)))) (node (node (node (node (lf 2483200005) (lf 16644636744) (lf 2483200005) (lf 2483200005)) (lf 62125695688749) (lf 136904298930329) (lf 3408153)) (node (lf 82814444134824463330082835) (lf 12752216218) (lf 140202699612375) (lf 3408201)) (node (lf 102815008792731) (lf 56630687899719) (lf 131957301805228) (lf 3506545)) (node (lf 123705863938201) (lf 62128917192781) (lf 17114833121) (lf 13892911144))) (node (node (node (lf 110511187435657) (lf 16913129596) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783085) (lf 53332555817045) (lf 3178785)) (node (lf 14228324501) (lf 69823350956091) (lf 15101321437) (lf 3391829)) (node (lf 8117288054694580748428) (lf 114912455614661) (lf 1974385) (lf 3506557)) (node (lf 56628003282983) (lf 102157552558725185994768402) (lf 16711950529) (lf 123156845821996))) (node (node (node (lf 1216014783430770704) (lf 15033221216) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 169328146415636) (lf 105180088500219139439820828) (lf 3522861)) (node (lf 18143619768329) (lf 17114325179) (lf 136905372803241) (lf 3318163)) (node (lf 10805829783) (lf 1794255) (lf 16712016089) (lf 10201194520)) (node (lf 32438747504683) (lf 1761367) (lf 3318163) (lf 16644522042))) (node (node (lf 5436219409) (lf 12416524441) (lf 9298167940976408625308) (lf 3277119)) (node (lf 6789122479188201341064) (lf 565315) (lf 8389533805) (lf 3408231)) (node (lf 53328528777241) (lf 15906480325) (lf 208915598884956) (lf 10469629980)) (node (lf 1062952877965025420) (lf 136903762043093) (lf 3162383) (lf 1695811)))) (node (node (node (node (lf 13745036271621) (lf 14228774996) (lf 13745036271621) (lf 13745036271621)) (lf 35737416605737) (lf 6376104027) (lf 3522841)) (node (lf 1946329107) (lf 103916399599773) (lf 9371954918370892693662) (lf 3539273)) (node (lf 119859250970779) (lf 13826064583) (lf 69826572574827) (lf 3424627)) (node (lf 7084274890716363292816) (lf 62128917192721) (lf 17114800321) (lf 11275124776))) (node (node (node (lf 24740957921293) (lf 123159530176596) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766697) (lf 51133398294557) (lf 3260711)) (node (lf 47830433718291) (lf 69823216705567) (lf 7315431461) (lf 3539285)) (node (lf 8117414157133615890572) (lf 119310502125705) (lf 62129722499121) (lf 3408255)) (node (lf 26940786663461) (lf 51132995510293) (lf 1144052860462039232) (lf 138550008840236))) (node (node (node (lf 1433759) (lf 139653010145376) (lf 1433759) (lf 1433759)) (lf 169328146415636) (lf 139103053766869) (lf 3309873)) (node (lf 1261025489527685140) (lf 17114325151) (lf 136355549880488) (lf 3440993)) (node (lf 12819095707) (lf 6241787981) (lf 8523849851) (lf 123155503644696)) (node (lf 1417261) (lf 1540282755446358086) (lf 3449251) (lf 109964048269376))) (node (node (lf 11879456909) (lf 136902151184553) (lf 53332690034719) (lf 3408193)) (node (lf 7969822190145161576584) (lf 46734412161093) (lf 68727060930605) (lf 3539303)) (node (lf 35736342700049) (lf 1695823) (lf 139104060407996) (lf 123155772080156)) (node (lf 4228259887) (lf 123709622509721) (lf 3293455) (lf 835651))))) (node (node (node (node (node (lf 872488965) (lf 13422420040) (lf 872488965) (lf 872488965)) (lf 4228243495) (lf 136904298930389) (lf 3227925)) (node (lf 1543675923) (lf 11585104751532957909034) (lf 52232909938719) (lf 3547567)) (node (lf 32437539397651) (lf 5704884293) (lf 68726792233005) (lf 3285391)) (node (lf 87046200935750735069642768) (lf 1712335) (lf 1720444884832075838) (lf 139648446742556))) (node (node (node (lf 40133852274697) (lf 835663) (lf 40133852274697) (lf 40133852274697)) (lf 35737416572945) (lf 6107586587) (lf 3326235)) (node (lf 5704458261) (lf 139101174472861) (lf 53332555735073) (lf 3293515)) (node (lf 10478164982626875817996) (lf 44535120453641) (lf 69826438324327) (lf 3187075)) (node (lf 3020234789) (lf 132505178546321) (lf 16980582625) (lf 105564659515436))) (node (node (node (lf 9887797121271134789636) (lf 139652204838996) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030833297) (lf 68725987057741) (lf 3424553)) (node (lf 10671562903) (lf 106115691405471) (lf 195720318058532) (lf 3490135)) (node (lf 2080595991) (lf 8560262138234951729288) (lf 1657386792527724592) (lf 85772107743256)) (node (lf 1333091880732491784) (lf 1531274456545656852) (lf 3187075) (lf 12482895930))) (node (node (node (lf 2214731789) (lf 16644964464) (lf 2214731789) (lf 2214731789)) (lf 12752191638) (lf 123709890863261) (lf 3506485)) (node (lf 101715094462613) (lf 175926223028272) (lf 13355992209000642732074) (lf 3375461)) (node (lf 1318945) (lf 5167947789) (lf 8523833435) (lf 139648178307096)) (node (lf 11068532859376786243596) (lf 122060287959238) (lf 3178761) (lf 123158187999296)))) (node (node (node (node (lf 1409392645) (lf 123158724870216) (lf 1409392645) (lf 1409392645)) (lf 16040583343) (lf 136903762026649) (lf 3293463)) (node (lf 1812127763) (lf 104466222637210) (lf 123710025195735) (lf 3227975)) (node (lf 10404224882845128286226) (lf 13691846853) (lf 132507057627309) (lf 3441009)) (node (lf 123705863954585) (lf 1712209) (lf 140203706269886) (lf 11274838056))) (node (node (node (lf 9740205143287027277828) (lf 2031695) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 91880723694654925561987088) (lf 14967070875) (lf 3490077)) (node (lf 83418980732527781374738436) (lf 1564735) (lf 12986944728738600452128) (lf 3227987)) (node (lf 86322065875085) (lf 1477220814650114056) (lf 110621361578709332567638062) (lf 3416479)) (node (lf 3020201989) (lf 6107619411) (lf 16980385985) (lf 13892943916))) (node (node (node (lf 253969) (lf 16644751446) (lf 253969) (lf 253969)) (lf 483379) (lf 51132995575837) (lf 3309867)) (node (lf 117658348617879) (lf 17114341567) (lf 196819494158374) (lf 3277149)) (node (lf 6375596055) (lf 12175328519692063703106) (lf 1007667) (lf 105563317338136)) (node (lf 127555698237576) (lf 120960776315028) (lf 3260675) (lf 123157785346106))) (node (node (node (lf 5435957257) (lf 17047683198) (lf 5435957257) (lf 5435957257)) (lf 12953526441) (lf 139103053652125) (lf 3440955)) (node (lf 119307280507017) (lf 175926222913568) (lf 62129722712109) (lf 3506533)) (node (lf 53328528793625) (lf 14027432133) (lf 2072701) (lf 105563585773596)) (node (lf 129754184654988) (lf 122060220711062) (lf 3195149) (lf 138551351017536)))) (node (node (node (node (lf 4630683653) (lf 138551887888456) (lf 4630683653) (lf 4630683653)) (lf 35737416622121) (lf 136903761928345) (lf 3424537)) (node (lf 1220629) (lf 106115557187757) (lf 140202699612319) (lf 3424585)) (node (lf 120407194837147) (lf 12027664488512367419458) (lf 138554371571884) (lf 3539313)) (node (lf 106113677893777) (lf 62128917192777) (lf 17114833089) (lf 116559507521576))) (node (node (node (lf 110512261177481) (lf 17046683727) (lf 110512261177481) (lf 110512261177481)) (lf 132503030849709) (lf 68725987057755) (lf 3277089)) (node (lf 14228357269) (lf 69823350956079) (lf 15101321433) (lf 3424597)) (node (lf 8117414157133615939732) (lf 110514274869385) (lf 62129856946257) (lf 3539325)) (node (lf 161631296618535) (lf 1744981) (lf 16175079617) (lf 11543560236))) (node (node (node (lf 1302673) (lf 131956428636256) (lf 1302673) (lf 1302673)) (lf 20669939748) (lf 105181121531399715726917660) (lf 3178801)) (node (lf 18143619751945) (lf 140200551866543) (lf 132506789159081) (lf 3342687)) (node (lf 12819112095) (lf 14631420108) (lf 16712016057) (lf 13892780056)) (node (lf 58827831877675) (lf 52232641470535) (lf 3326211) (lf 138550948364346))) (node (node (lf 82209907429036952849055752) (lf 16711622825) (lf 1826911) (lf 3309887)) (node (lf 7969714099905612644488) (lf 581699) (lf 7584194637) (lf 3424615)) (node (lf 35736342732817) (lf 13758931085) (lf 1711436586065690716) (lf 13892812828)) (node (lf 1433647) (lf 119311441764505) (lf 3211535) (lf 14227767363)))) (node (node (node (node (lf 22541666164741) (lf 14362001487) (lf 22541666164741) (lf 22541666164741)) (lf 26941055115281) (lf 6241869907) (lf 3162395)) (node (lf 5704425491) (lf 139100906021037) (lf 1843297) (lf 3162443)) (node (lf 1286173) (lf 14362984647) (lf 62129856929839) (lf 3506547)) (node (lf 8265006124671624773776) (lf 101553310987325458780586000) (lf 17114734817) (lf 131952670539816))) (node (node (node (lf 24740957888517) (lf 14227914836) (lf 24740957888517) (lf 24740957888517)) (lf 97318390276241) (lf 68725718605853) (lf 3309863)) (node (lf 47830836387863) (lf 11732417495893935505438) (lf 23891640388) (lf 3359063)) (node (lf 1302559) (lf 128106595147913) (lf 1657386792662171728) (lf 3441023)) (node (lf 22542605918217) (lf 1531274456545771588) (lf 1144052859925168320) (lf 139649520484396))) (node (node (node (lf 1695903) (lf 16107044966) (lf 1695903) (lf 1695903)) (lf 20669825044) (lf 121510733455517) (lf 3375413)) (node (lf 1261025489527685128) (lf 9371810785588751483038) (lf 131957033337000) (lf 3473761)) (node (lf 14966579355) (lf 7315529805) (lf 8389615723) (lf 10201382936)) (node (lf 59926672416811) (lf 1540282755446358038) (lf 3482023) (lf 12885549120))) (node (node (lf 10805715081) (lf 136902151184537) (lf 69825498701911) (lf 3440961)) (node (lf 7969822190145161560200) (lf 5167980613) (lf 62129722466349) (lf 3359083)) (node (lf 53328528744465) (lf 663631) (lf 2089087) (lf 10469818396)) (node (lf 7449485359) (lf 136903762043081) (lf 3326223) (lf 16107044931))))) (node (node (node (node (node (lf 1409359877) (lf 13893173320) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 123709622493337) (lf 3211543)) (node (lf 1812111379) (lf 11585104751532957909018) (lf 69825364418591) (lf 3178821)) (node (lf 50031738724379) (lf 5704818693) (lf 110016824881924623630434348) (lf 3309935)) (node (lf 88521357631641) (lf 1695943) (lf 1720444884831944766) (lf 94569274638376))) (node (node (node (lf 40134926016521) (lf 1695846) (lf 40134926016521) (lf 40134926016521)) (lf 62126769446953) (lf 104576584825608357357961242) (lf 3375389)) (node (lf 1946329093) (lf 139100905906333) (lf 1585320401457348688) (lf 3342667)) (node (lf 10478164982626875768844) (lf 44535120437257) (lf 69826438324271) (lf 3219847)) (node (lf 2751766533) (lf 5839167571) (lf 16980582593) (lf 11543273516))) (node (node (node (lf 95118293082253) (lf 123159664394326) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 53332555702301) (lf 3457321)) (node (lf 118208171548823) (lf 140200686117051) (lf 61029808136231) (lf 3539287)) (node (lf 4228112411) (lf 8560262142083443769480) (lf 16175177961) (lf 92369177608216)) (node (lf 101166882300040) (lf 121510330671253) (lf 3195139) (lf 13893058618))) (node (node (node (lf 3288473613) (lf 138554572243056) (lf 3288473613) (lf 3288473613)) (lf 1507478) (lf 139103053717709) (lf 3522869)) (node (lf 119307280507029) (lf 175926223028256) (lf 1941613) (lf 3391845)) (node (lf 35736342749213) (lf 7315628109) (lf 8523833403) (lf 92369446043676)) (node (lf 130304812884109) (lf 999917878962077846) (lf 3211529) (lf 12885737536)))) (node (node (node (node (lf 2483134469) (lf 13422608456) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 136904298930377) (lf 3326231)) (node (lf 5570224147) (lf 104466222637210) (lf 140202833862871) (lf 3342663)) (node (lf 10404368998033204142098) (lf 14228750533) (lf 139104127393965) (lf 3457393)) (node (lf 88521223381137) (lf 53331750395977) (lf 17114833145) (lf 109962437656616))) (node (node (node (lf 9740205152083120300036) (lf 2031823) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 91882494582086001678942224) (lf 122060556427418) (lf 3522845)) (node (lf 117108525703317) (lf 35738356244527) (lf 1585320401457250336) (lf 3277139)) (node (lf 121508719730843) (lf 1477224663142154248) (lf 131957436039342) (lf 3441021)) (node (lf 368677) (lf 5839151123) (lf 16712081633) (lf 116559775957036))) (node (node (node (lf 385041) (lf 138552827412566) (lf 385041) (lf 385041)) (lf 417811) (lf 68725718556701) (lf 3440941)) (node (lf 1253401) (lf 12819325103) (lf 1612349146650951718) (lf 3211615)) (node (lf 6375858207) (lf 1695949) (lf 679987) (lf 10201096216)) (node (lf 1044936280432255112) (lf 118761551593620) (lf 3285391) (lf 12483084346))) (node (node (node (lf 3288604689) (lf 139654889193596) (lf 3288604689) (lf 3288604689)) (lf 12953526425) (lf 8265136760400524181660) (lf 3522875)) (node (lf 119309428007063) (lf 12953575601) (lf 8389501035) (lf 3539301)) (node (lf 53330676293663) (lf 15906513101) (lf 1711436586065690716) (lf 10469531676)) (node (lf 1062952877965025420) (lf 123709622509781) (lf 3244301) (lf 139650862661696)))) (node (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 62125695688745) (lf 9150593986187843240136) (lf 3473689)) (node (lf 1677893651) (lf 106115557187741) (lf 9371954918371161194702) (lf 3457353)) (node (lf 120409073885339) (lf 12027736546106405347394) (lf 1957999) (lf 3359091)) (node (lf 106113677861009) (lf 53331750363153) (lf 17114800369) (lf 117659019165736))) (node (node (node (lf 110512261243017) (lf 17047347326) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 53332555816989) (lf 3211559)) (node (lf 1237015) (lf 69823350956063) (lf 15101321425) (lf 3473749)) (node (lf 8117414157133615939724) (lf 128107132035271) (lf 62129856946225) (lf 3359103)) (node (lf 161635054764071) (lf 51132995625029) (lf 1144052860462170336) (lf 131952938975276))) (node (node (node (lf 1433745) (lf 16644833376) (lf 1433745) (lf 1433745)) (lf 20669939732) (lf 105181121517887267174711324) (lf 3211569)) (node (lf 10330320810210796666888) (lf 140200551866527) (lf 136904835670185) (lf 3375457)) (node (lf 14966595743) (lf 1679437) (lf 16711884985) (lf 116558433779736)) (node (lf 1342104577880981547) (lf 52232641470487) (lf 3350935) (lf 139650460008506))) (node (node (lf 9731940489) (lf 16711622809) (lf 53332690034775) (lf 3350935)) (node (lf 7969822190145161576596) (lf 680003) (lf 7584194605) (lf 3457383)) (node (lf 53328528777233) (lf 15906611405) (lf 208915598770268) (lf 116558702215196)) (node (lf 3288719403) (lf 123709622509769) (lf 3244303) (lf 14362001475)))) (node (node (node (node (lf 40133852209157) (lf 14362992726) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672361) (lf 8255152219) (lf 3195163)) (node (lf 1946361877) (lf 139100906021021) (lf 53332690051153) (lf 3195211)) (node (lf 51129237069845) (lf 1646665) (lf 69826572574823) (lf 3539315)) (node (lf 8265006124671624741008) (lf 101553901283135817486237712) (lf 17114734785) (lf 16644374568))) (node (node (node (lf 42334217805837) (lf 131955623329876) (lf 42334217805837) (lf 42334217805837)) (lf 132503030833321) (lf 53332555767885) (lf 3326247)) (node (lf 1252017190694215698) (lf 11732696719070832476190) (lf 23891640356) (lf 3408215)) (node (lf 2214846491) (lf 128106595131529) (lf 1657386792662171696) (lf 3473791)) (node (lf 26940786663433) (lf 1531274456545771540) (lf 1144050660901912768) (lf 105565599039546))) (node (node (node (lf 113261375897744) (lf 2031718) (lf 113261375897744) (lf 113261375897744)) (lf 12819308695) (lf 139103053766813) (lf 3391797)) (node (lf 1261025489527668744) (lf 1581121) (lf 7449976939) (lf 3490145)) (node (lf 12819095703) (lf 5436448781) (lf 8389615707) (lf 131951596797976)) (node (lf 26941055082509) (lf 1540278906820018198) (lf 3514795) (lf 13893107776))) (node (node (lf 11879456905) (lf 136901614182553) (lf 53332690001951) (lf 3473729)) (node (lf 1269787) (lf 5704851525) (lf 8389501005) (lf 3539307)) (node (lf 53330676293657) (lf 647239) (lf 69827243663455) (lf 131951865233436)) (node (lf 3154468903) (lf 119311441666201) (lf 3457297) (lf 2031683))))) (node (node (node (node (node (lf 2483101701) (lf 116561655005256) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 136903762026697) (lf 3227927)) (node (lf 3422724115) (lf 11585104749883086422042) (lf 105785658228184424664121374) (lf 3227973)) (node (lf 50029859659795) (lf 97926090784102505085681668) (lf 139104396091597) (lf 3375473)) (node (lf 106113677910173) (lf 1827023) (lf 1720444884026638398) (lf 102265856147496))) (node (node (node (lf 40134926082057) (lf 16107044943) (lf 40134926082057) (lf 40134926082057)) (lf 62125695639569) (lf 14967087323) (lf 3391773)) (node (lf 5704491029) (lf 1135012671898730668) (lf 12986944728738600452128) (lf 3178833)) (node (lf 88521223397517) (lf 1477224663142154308) (lf 69826438291503) (lf 3375485)) (node (lf 335909) (lf 6107603027) (lf 16980517089) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 14362132566) (lf 112711552966797) (lf 112711552966797)) (lf 132503030800529) (lf 68725987057693) (lf 3522857)) (node (lf 14429659287) (lf 12953575599) (lf 196819964190790) (lf 3359067)) (node (lf 6375596059) (lf 8560262142083443753096) (lf 8892402629997261095088) (lf 94568200896536)) (node (lf 127555698294953) (lf 120960776315076) (lf 3227907) (lf 116560715481146))) (node (node (node (lf 2214731785) (lf 139654083887216) (lf 2214731785) (lf 2214731785)) (lf 12752191638) (lf 121510330736797) (lf 3359035)) (node (lf 88520954929289) (lf 1441187619047604256) (lf 7584194667) (lf 3424613)) (node (lf 53328528793629) (lf 6241755149) (lf 8255266875) (lf 94568469331996)) (node (lf 103365905588364) (lf 122060287959190) (lf 3227913) (lf 131954281152576)))) (node (node (node (node (lf 4630618117) (lf 131954818023496) (lf 4630618117) (lf 4630618117)) (lf 35737416622125) (lf 123709622395033) (lf 3375385)) (node (lf 5570256915) (lf 12617998490) (lf 140202833862815) (lf 3375433)) (node (lf 10404369013426501148690) (lf 1630279) (lf 138554573168844) (lf 3482023)) (node (lf 106113677893785) (lf 62127843418185) (lf 17114833137) (lf 11274936360))) (node (node (node (lf 92919001391241) (lf 16912449615) (lf 92919001391241) (lf 92919001391241)) (lf 97318524526761) (lf 1810525) (lf 3522847)) (node (lf 10470228117) (lf 35738356244511) (lf 1585320401323032608) (lf 3375445)) (node (lf 6936696433977169445004) (lf 1477224663142137864) (lf 139654017433774) (lf 3473789)) (node (lf 303109) (lf 6107586579) (lf 16712081601) (lf 117659287601196))) (node (node (node (lf 385055) (lf 139652339056726) (lf 385055) (lf 385055)) (lf 3422855189) (lf 68725718491165) (lf 3457325)) (node (lf 18143619768341) (lf 12819325087) (lf 136905372803273) (lf 3244383)) (node (lf 86441664369572614550798358) (lf 1794253) (lf 203417839091762) (lf 109961363914776)) (node (lf 1044936280432255112) (lf 120960574849172) (lf 3293443) (lf 131953878499386))) (node (node (lf 5436088337) (lf 16711688377) (lf 9298167940976811344028) (lf 3244351)) (node (lf 101715631349897) (lf 7121298999747529801888) (lf 68726792478765) (lf 3359079)) (node (lf 35736342732825) (lf 14832738501) (lf 208915598884972) (lf 109961632350236)) (node (lf 129754989961356) (lf 119311441764553) (lf 3326221) (lf 13422362691)))) (node (node (node (node (lf 1122313) (lf 14227767375) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 1794139) (lf 3490073)) (node (lf 46730922074131) (lf 139101174472891) (lf 9371954918371161129118) (lf 3490121)) (node (lf 119857371906203) (lf 12027736550504854511682) (lf 62129856929895) (lf 3391859)) (node (lf 123705863905425) (lf 62127843385361) (lf 17114800353) (lf 123156577386536))) (node (node (node (lf 109961364504713) (lf 117661971955796) (lf 109961364504713) (lf 109961364504713)) (lf 132503030849705) (lf 68725718605909) (lf 3227943)) (node (lf 17044108140563) (lf 69823216705583) (lf 8302034753247350751392) (lf 3490133)) (node (lf 8117414155484147122316) (lf 114912455614601) (lf 62129856716849) (lf 3383707)) (node (lf 1384489) (lf 46734814781461) (lf 1144052860462170304) (lf 16644407340))) (node (node (node (lf 1695889) (lf 138553498501216) (lf 1695889) (lf 1695889)) (lf 169328146415636) (lf 123709890978005) (lf 3244337)) (node (lf 10330320810210796666888) (lf 17114325167) (lf 136355549880520) (lf 3408225)) (node (lf 10671579287) (lf 5436448837) (lf 136904768684216) (lf 117657945423896)) (node (lf 1342130966160048171) (lf 52232641372183) (lf 3416479) (lf 12885450816))) (node (node (lf 10805715085) (lf 106115288604825) (lf 69825498701915) (lf 3375425)) (node (lf 7969822186296669536392) (lf 1613893) (lf 68727060930637) (lf 3506535)) (node (lf 53330676293661) (lf 15906480269) (lf 16980484285) (lf 117658213859356)) (node (lf 3288719399) (lf 136904298930391) (lf 3260687) (lf 15033172035)))) (node (node (node (node (lf 40134925950981) (lf 15033172047) (lf 40134925950981) (lf 40134925950981)) (lf 35737416605713) (lf 6241869851) (lf 3244315)) (node (lf 46731190542357) (lf 106115557073053) (lf 53332690051105) (lf 3244363)) (node (lf 10477894764999764770828) (lf 44535120453701) (lf 62129856897071) (lf 3252619)) (node (lf 3020234789) (lf 123709085556937) (lf 17114603713) (lf 138549740404776))) (node (node (node (lf 9887797112474236461060) (lf 16644735060) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751766673) (lf 68725987057749) (lf 3375401)) (node (lf 10256777031044749778962) (lf 12953575611) (lf 195720318058532) (lf 3424599)) (node (lf 4228128799) (lf 8560262142083443769540) (lf 13577312605488510795824) (lf 3506559)) (node (lf 26940786647049) (lf 1531270608053633044) (lf 1135043461647171776) (lf 12482797626))) (node (node (node (lf 1187857) (lf 16912449638) (lf 1187857) (lf 1187857)) (lf 12752191638) (lf 139103322218709) (lf 3424565)) (node (lf 88520954929301) (lf 35738356162593) (lf 7315742763) (lf 3514795)) (node (lf 14966579351) (lf 6241755205) (lf 8389615675) (lf 16644243480)) (node (lf 59926672416781) (lf 1540282755446259734) (lf 3547567) (lf 116561118134336))) (node (node (lf 11879587985) (lf 1116998273120665752) (lf 69825498701855) (lf 3506497)) (node (lf 17044376608787) (lf 46734143692805) (lf 8389500973) (lf 3195245)) (node (lf 53330676293649) (lf 778319) (lf 69826438225983) (lf 16644276252)) (node (lf 4228243499) (lf 136903762043033) (lf 3490067) (lf 16912449603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2437c22105c5 0x12ba438c43508ea 0xeea439c391088a 0x1f043e3887585fa) (w 0x21e614c81ec90ef 0x21ee2f887230ca5 0x15ba43ec72b0cb9 0x176432f487f8abe)) (q (w 0x171c38f869e9103 0x1ac2441c0010696 0x177c34048858e56 0x221e12582528d03) (w 0x1984444c70f0dd1 0x171a446c4bd1117 0x172600085c78b92 0x1442e287250be5))) (q (q (w 0x1c8433d488f8002 0x224e39b86ee9123 0xbc0e248958dc6 0x22663958728912f) (w 0x22762b8889b8cf2 0x19e244fc17d05ca 0x226c17248a18e56 0x229612582549147)) (q (w 0x1cb2453c5dd0d6d 0x15cc12a88a99102 0x5f417248ab8496 0x22be1ff8808915b) (w 0x92c458c1a704a5 0x22d60d682529167 0x94a45bc0450101 0x17542fd48b9833e)))) (q (q (q (w 0x22ee34685fb80a2 0xa2a45ec04503e1 0x1c8c2f148bf8222 0x2306028802d0be2) (w 0x172461c7150a9d 0x11342b848c5832e 0x23264538662918f 0x15c438a87370e4d)) (q (w 0x1cac30847158a9e 0x1992466c65d1197 0x1cdc33b46658bbe 0x234639086be919f) (w 0x23561ed88d38e76 0x12a246bc16f05d5 0x147429e48d988f6 0x237637784c891b7))) (q (q (w 0xaac46fc0b504c5 0x238e155826091c3 0x239637987210e75 0x1cd2473c0b504c9) (w 0x5dc25448e98e6e 0x1c8437948eb8882 0x233e46787348de7 0x23a438348ed8b06)) (q (w 0x1c22478c58111df 0x19e417548f39132 0x23de39586d691eb 0x23e625487298e52) (w 0x1b7247dc40b0aad 0x23f633f86dd8dbe 0xf2a47fc89b05d5 0x11841e5490188be))))) (q (q (q (q (w 0x241617b83cc9207 0x984132815d0195 0x17cc392869c920f 0x145c484c0510696) (w 0xfc4483490b8a3e 0x243e39b8706921b 0x1b52488c3d1120d 0x24562c0891391d2)) (q (w 0x18e248bc8ed05c5 0xff442546398e06 0x165c41f49198826 0x1b9a48dc8391086) (w 0x206402e46e78e42 0x104c204883e923b 0x24861d08344923f 0x19e2491c7250c91))) (q (q (w 0x2284372492590fa 0x23de47b86b09143 0x1c9430e4927895e 0xefa494c6050c3b) (w 0x111c092492b874a 0x24be2ec86d8925b 0xd141a1836b0619 0x17462e8860a86d7)) (q (w 0x104c305c4d50aad 0x24ce39586e49263 0x8d402e49358e12 0x193e387864e846b) (w 0x1cac38449378e5e 0x177c31649398d62 0x24ee2ed86608c5b 0x24f6104815300b9)))) (q (q (q (w 0x1ad249fc6df0e61 0x1724a0c6e90e1e 0xddc02442c38586 0x1302024c1e703d2) (w 0x251612b89439116 0x7224a3c017039d 0x9c41324949845e 0x253620385569297)) (q (w 0x15ba4a7c70f0e5d 0x12b249bc1e3126e 0x15242b849518dae 0x157c2b849538782) (w 0x156427f856e92ab 0x19742eb88f492af 0x155a4adc25b12b3 0x257e203895d84e6))) (q (q (w 0x96a4b0c23d039d 0x1cac3134963924a 0x259646482588c4f 0xefa4b3c2d104c5) (w 0xafc12f49699192 0x243e48786ee92d7 0x1c9a4b6c43f095d 0xaac12f496f91d2)) (q (w 0x25ce23483ca92e3 0x25d6210841f0955 0x97a314c8810c51 0xb4c1444977859a) (w 0x18a6314825a85a7 0x16124bcc22f00b9 0xb04161497b88f6 0xd2c2ea86a48583)))))) (q (q (q (q (q (w 0xb3c13142c38c1a 0x183605689728bab 0x17862f086670509 0x25f62eb86b1077d) (w 0xa3a4bfc27304c9 0x260e1a98981822a 0xa22315c5dd0c55 0x44402e8985859a)) (q (w 0x1a741a54987851e 0x262e49a85429313 0xf024c6c51d0a75 0x9924c7c3a7086e) (w 0xb3c145499184ea 0x152c2b849938222 0x1cb435b8952932b 0x197c33185d90bba))) (q (q (w 0x177639086b28bb3 0x15c41e086b38e5a 0x176412c854b0a9a 0x63c0c887e28bb3) (w 0x176621f85d88d6f 0x13044a9c88b04a5 0x152c2c249978a96 0x266e2b282829333)) (q (w 0x28c12a854d077d 0xcac0358326933b 0x26861d283da933f 0x56e0ad842b092d) (w 0x1cb24d1c1bb0365 0x22a42b749a58e42 0x26a62ac856e934f 0x10ae145842b0b15)))) (q (q (q (w 0x26ae11483990a85 0x161a4d6c7250b89 0xd2a4d7c51d08f6 0xd4a2e1c5c30d36) (w 0xd40e645078a0e 0x26ce11b805c9363 0x1cd639a87370cb5 0x1802245c48b07c5)) (q (w 0x405585c10e46 0x17dc38186708c03 0x26de02882bd136b 0x96a35dc7370d75) (w 0x1c8c2f449b98146 0xe641a5803f0d36 0x23fc2b7469b8722 0x152c48b49bb82fa))) (q (q (w 0x1b9637284bc922f 0x9924dec89b05c5 0xe4c19649bf818e 0x23160c588c49383) (w 0x184a4e1c24b1171 0x36417089c59122 0x99413080b50556 0x272636f8616938f)) (q (w 0x7c24e5c1570231 0x173435049cd808e 0x1a8636585cd8696 0xefa0d0c1a10385) (w 0x9c413149cf8146 0x9c06e49d1818e 0x98a4eac17113a7 0x9d413049d7818e))))) (q (q (q (q (w 0x276e17e83c293b3 0x276a4eec2fd1255 0x278605389df8882 0x98a4f1c17d01b1) (w 0xbf426149e584e6 0x27a606383e893cf 0x374322870f0c29 0x89401381c313d7)) (q (w 0x249c4ed49ed82fa 0x27c60b782e493df 0xefa34fc69f0695 0x12ba4f9c4c11282) (w 0x224432149f58726 0x27de0e182e91123 0x27524fcc5a310b1 0x1c8432149d5813e))) (q (q (w 0x27ee44881c28c87 0xb9a2ebc5d70dc9 0x1c8c2f846e58d02 0x19124fec0510d4e) (w 0x175c33c45db8bb6 0x280602381ee93ff 0x131a501c17d10b1 0x233406e4a058622)) (q (w 0x92c0d38251140f 0x282643e869084a3 0xb922f9c5f300a1 0x177c30c4a0b8cf2) (w 0x184e39086128bbf 0x185a30cc4f10add 0x253c3744617927e 0x12ba49fc56d0dd3)))) (q (q (q (w 0x1ba425d494f82e2 0x21ee43d8050941b 0x8c402e422b8456 0xc442654a0f847e) (w 0x284e47985429423 0x13c44334a158ade 0x1acc1de4a1789a2 0x191250dc5731433)) (q (w 0x11cc1f546459276 0x28762a683bc9277 0x19743588a1f84ae 0x1ac617e84ba8cbb) (w 0xef2510c5490779 0x145c4414a23887e 0xefc4a084ba944b 0x12f2513c3a505fa))) (q (q (w 0x152c2b98a298dd2 0x28b605180dc9457 0x15c2517c2ab04d1 0xfaa518ca230d66) (w 0xcb219cc3e70672 0x11642164a33872a 0x54c0a88268946b 0x28de272857882a7)) (q (w 0x37451cc8cd04a9 0x36c4e282ea9477 0x374465865c947b 0x70a32ec0a3087e) (w 0x133c2dd48cb834e 0x28ea520c557147f 0x233406a4a438146 0xd2a522c255119b))))))) (q (q (q (q (q (q (w 0x111c2b846a58d4a 0xef2524c55f148f 0x293612a8a4b9192 0x1afa527c8930e4d) (w 0x1aec34746bf925e 0x24be188832707b2 0x104c26a8035068d 0x179e38f85e694a3)) (q (w 0x2343c71f0d0d 0x4e22e0c7230b82 0x1612529c045031a 0x11d41ec4a558ab2) (w 0x92c12c4a578756 0x296e23983e694b3 0x26942b84a5d816a 0x269612a865f8cbe))) (q (q (w 0x297e13b82cb04c1 0x11be238834f08dd 0x99a238c3930a85 0xe941ee42678186) (w 0x298e14a828a94c3 0x3e2532c1ad0979 0xb6402e4a67818e 0x91411a4a6985ae)) (q (w 0x9164468252846b 0xbdc19f4a6b9456 0xb24163805c94db 0x29be21383e2858f) (w 0x15d232fc5590cbd 0xc3c5364a7189fe 0x29ce1d283bc94db 0x70253ac3b70981)))) (q (q (q (w 0x2372322c2570c8a 0xe8c45b48dd8e6e 0x1f5423d87c8916f 0x1c0c2fb4a778f96) (w 0x26d64da80508bef 0x15c253cc5c30d09 0x29c4d24a7b8ab2 0x29f628e87cc934b)) (q (w 0xa7c02e82c1117d 0x18c2118c23f0462 0x60411fc5f10e46 0xc7c1ec418180a2) (w 0x8fc02848bf894a 0x12142408908847f 0x2a06168828894ff 0x79a43cc04510f1))) (q (q (w 0x261a541c299008a 0x69c3a249878532 0x2a1e06383e4950b 0x1bbe39b86ef098d) (w 0x982544c4e503d1 0x28642b84a8b84e2 0x2a3606382689433 0x96a547c48d0b15)) (q (w 0x2a4e2b88a919152 0x98a50eca1d04a9 0x3241314a9584da 0x1c9432481d6952f) (w 0x2a6623983e28c93 0x14a434e87250e01 0x171c30f469d8696 0x2a6e08685c78002))))) (q (q (q (q (w 0xa3245bc031116d 0xa641444a9d822a 0x2a8604d888e953f 0x8ce121823300b9) (w 0x172461c7371185 0x2a0e16682cf1506 0x196a551c2cd04c1 0x2a9e4528aa59186)) (q (w 0x199a49ec07f1279 0x1a0c33646678e6e 0x1ccc554c2850cdb 0xbba555c95501fa) (w 0x1cac39c4aad857e 0x171400046698cd2 0x2abe05188a48b8b 0x89c15dc9b50575))) (q (q (w 0x8542c0853d029a 0x17224dac5830a7a 0x2ace1268ab1834a 0x18124d2c44d1349) (w 0x1424d6c001135a 0x28842b845f78bee 0x2ade28e84c8956b 0x14ba0adc38702b5)) (q (w 0xe1c24a452f8712 0x12661c38498892b 0x14b224bc387092d 0xb442c5452d8712) (w 0xe6e1bd839a9573 0x121a183c2f1060d 0xdfc244448786fe 0x14a61c085288913)))) (q (q (q (w 0x14aa1cec37b0739 0xbd41d8452b8702 0x298e15f8a628763 0x1a6a34ec3810d39) (w 0x174c000469b86f6 0x172e2e580008ba7 0x142000c5cf0001 0x17c402845cf8bea)) (q (w 0x1462fc80508be3 0x242039c5fd00e5 0x18bc0a740918bfe 0xd2e351834a829f) (w 0xec22fac6ad0761 0x1b1c21243b18d56 0x17e637e84e2884b 0x153a271c6fb09c5))) (q (q (w 0x1c642a745fd8e2e 0x18be38e854e8bff 0x10922a7c71b0a9d 0x1cdc27144258e6e) (w 0x1a56387869489c7 0x1c32351c70f0de9 0x1c3c03946ab8e1e 0x1a5e36f869680e7)) (q (w 0x242356c6df0d85 0x1cac2fe40918dbe 0x1a4e39086928bfb 0x19422ffc7210bfd) (w 0x1a0c32346518d06 0x53e341814e8c8f 0x17c230dc7230c35 0x1c942f545f18e46)))))) (q (q (q (q (q (w 0x1a0e39286fe8bd7 0x26222e2c7250b89 0x1c7c34546c38e4a 0x180e38f86028d17) (w 0x18da303c71f0c0d 0x1c7c1d846378e3e 0x172e38185ca8763 0x142000c6d10001)) (q (w 0x1b441a540518da2 0x17be33a85ee8697 0x18f2311c6750c45 0x19d42e9463d8cea) (w 0xc4e17983128ba7 0xc5a18ac2f30629 0xdf4189431785e6 0xc561be83148627))) (q (q (w 0xc6218bc37d062d 0xe1418d4319870a 0x172427e869e8637 0x1b1e0d387648ceb) (w 0xf3a368c4f10f35 0x172236fc37506e2 0x45453146f5849a 0xc41d180808df7)) (q (w 0x1bf616882908103 0x1bfe11c827705dd 0x9b41778267141d 0x712381c2bf0526) (w 0x174017870d8476 0x99413080c3059a 0x1c5e11d89788e1f 0x242238cc5fb0da5)))) (q (q (q (w 0x223a38dc21709d2 0x48238ec78f0f16 0x37238fc44702ee 0x139425e4721938a) (w 0x1c9611085428e47 0xc5e1be88bb062d 0x12f2395c21d0a85 0x168c3f147378346)) (q (w 0x108454d49798b4a 0x270601389c09313 0x12ba531c21905c5 0x274c55dc32f0772) (w 0x1a4c36e80270726 0x2afe32581d6957b 0xe444844ac18002 0x2b1634a86149587))) (q (q (w 0x952563c4f513cd 0x21f445c4ac98146 0x191c34c4acb8cf2 0x2b3e2c687ec959b) (w 0x28241974ad18b4a 0xea41de4a0984ae 0x86c01c81e295a7 0x2b5601381c28437)) (q (w 0x2b5e010817b01b9 0x2b6623b847f1211 0x1cea56dc38b0a85 0xbf42604add8d26) (w 0x173c345831495bf 0x2b8e28e858295c3 0x2b9e4748ae58eb6 0x14643614ae98cee))))) (q (q (q (q (w 0x2bb629085ce95d7 0x1ab4577c8e71341 0x1b742574af18e7e 0xe3456c4af38e22) (w 0x2ba41714af5872a 0x1d742b282b1044a 0x16342d0874b0ec6 0x6945504ae98b4a)) (q (w 0x233c5714aa182fe 0x2bde2b282b105c6 0x2be6218843d0d49 0x2bee2c088d307b1) (w 0x1302574cae90e91 0x15945714afd85ee 0x25ea580c85115ff 0x11041de4b038aca))) (q (q (w 0x1b743884b05813e 0x2bce5798540960f 0x326064849707c5 0x2af2584c9350a79) (w 0x1c4c38587110bbe 0x183a55ec3930a82 0x278c1ed8b0b8d76 0x5bc3bc4b0d874a)) (q (w 0x238c1714b0f82fa 0x1594158897a9623 0x184444289da9627 0x27564ea809f0882) (w 0x130258ac9330d21 0x2c663208b179266 0x2c6e1ce85c30d4d 0xb8c17582b11405)))) (q (q (q (w 0x280e452887d0cf2 0x173a4f5c9eb1195 0x256a58ec2b3056a 0x1a8c3304b1f833e) (w 0x1bd41898257098e 0x152c12b4b218d16 0x23a443e8ae31647 0x2c7417486770cf2)) (q (w 0x843e6851d1642 0x69c4f589ed0036 0x1efc11280a307a2 0x161a4f6c17d0f86) (w 0xba4290867711d2 0x842e48b1d0b9e 0x5f411289eb0036 0x1f2458680b90176))) (q (q (w 0x1f2c3ea89ed14ee 0x89450187bf0f86 0x27ae2c685a30146 0x27b63f083a51185) (w 0x12f42c084e715b1 0xc0c3f2851d0362 0x27244448ad70982 0x196c331866111d2)) (q (w 0x28c0d382570c8a 0x25e42d287db0fae 0x19161258ad10aca 0x173a501c51d1641) (w 0x1f945718a030572 0x15943ed87d707a2 0x95c32d88e915a2 0xbf44f685a50496)))))))) (q (q (q (q (q (q (q (w 0x198444484c1060a 0x28c0d382570cb6 0x8541258ad10aca 0x19162d28645044e) (w 0x1ef2064c0c907d1 0x19162d289eb0c8a 0x5f44f5c92505c9 0x2c3615889ed914a)) (q (w 0x219c3e787e710a6 0x168c2c685a10c8a 0x2292322c0a30b4a 0x69c25e495992b2) (w 0x2ec05c888e964b 0x2ca649282e2964f 0x27ae45282b113d5 0x242595c7dd06a5))) (q (q (w 0x17ec1d48103016e 0x74c34f86a50b92 0x2cb6051824b03a2 0x2ba2597c0b504d1) (w 0x170c2f446458c8a 0x78c0f0803f03a6 0xf401d8b2c83a7 0x198c10d81e303c2)) (q (w 0x67c4dc86610c9e 0x86e1378264807b 0x229c12b854d139d 0x130437686eb0cca) (w 0x29e653c830695d3 0x894596caf71075 0x16843ef8843107a 0x94a598c5a50b1a)))) (q (q (q (w 0x2cc43e34b33924a 0x23bc29e46458c8a 0x2cd628485789663 0xb8c2c882b110d5) (w 0x21f40be867910aa 0x2cde11288a512b2 0x95a59cc2b90b09 0x13940d38b3b911a)) (q (w 0x1d7c12580a30af2 0x139c29e4b3d907e 0x10c41de4b3f8a32 0x139c25e4b41874e) (w 0x2d1629b85869687 0x13ac1614b47895a 0x40c1d2803d0182 0x4841de8b410202))) (q (q (w 0x229c36e887301b2 0x5c422089c90c56 0x1edc3bf8663043a 0x2cf415082a304aa) (w 0x2cdc3f485ab10aa 0x20fc051882b0ffa 0x21aa01ec24b0ebe 0x163c3f48855161a)) (q (w 0xf443185a90b4e 0xf63af883f0146 0x18ba151c51d0b01 0xf43e842c3874a) (w 0x1594161403d8c8a 0x1a7c501885e8587 0x2b7c5a18303060a 0x22241618b410982))))) (q (q (q (q (w 0x198c3308665114e 0x20bc3ff81a704ae 0x16c442b824b0146 0xb0e3e987611082) (w 0x89445282b11651 0x28c3e982c30fd6 0x2562161c7611082 0x215c275c22502fa)) (q (w 0x21b42cc85970fd6 0x210405187d30586 0xe4c4f742c38ec2 0x27be58385408c8b) (w 0x5c4220839315e5 0x21b458688569407 0x219405185950b5a 0x2bce43285af0fd6))) (q (q (w 0xac458988cf05c9 0x21a41618af2960f 0xf442087610fa6 0xb0e0d784c0807b) (w 0x1a7a579c2b115fd 0x28c4f54b0d89e6 0x2cde2ff873a9653 0x2cf639e86a3098d)) (q (w 0x1b0a5a4c79106a5 0xea44614b4b8606 0x13025a7c5c5169b 0x160a5a5cb431696) (w 0x2d462b282b70a42 0x150c29e839115d5 0x159423f8b3895d7 0x2d5617a88c296a7)))) (q (q (q (w 0x2d5e1c0837f0b01 0x16125a7cb4f0be5 0x2ce25acc13f0282 0x30259cc5650296) (w 0x11dc2124b5b935a 0xef25aec3a70862 0x3625afc3a70832 0x2ce62b28b591672)) (q (w 0xb8a5b0c1a704ad 0xb925b1c213055a 0xefa5b2c169055e 0x18d25b3c2f505e2) (w 0x114a5b4c0150b8a 0xefa229c5cd0d96 0x12925b5c3bd06be 0x12b25b6c391087a))) (q (q (w 0x14f25b7c37b06fe 0x80c10381c10972 0xe042a04b71842a 0x10c42544b7386f6) (w 0x2dde1588a6296eb 0x17242f9851b0d3d 0x1994452451b8b8a 0xef45b5845296f3)) (q (w 0x5dc172445396be 0x2bac1cc85f296bf 0x2bfc3ad4aeb8a86 0x840bc80dc96f7) (w 0x2dfe2e48b1c96fb 0x2dfa5c0c1a704b5 0x1a7a5c1c24d034a 0x20a41a94b858dea)))))) (q (q (q (q (q (w 0xd4a5c3c5090a1a 0x8941714b899032 0xd4a5c6c2b11717 0x27f41cd4b8f9062) (w 0xea404b83be93fb 0x139c25c86a50ba6 0x13cc4414b9189e6 0x2e5627081d69727)) (q (w 0x159c2b48b6b0d49 0x6a40e14b978a92 0x5e42e74b998036 0x2e760b482e49737) (w 0xb1a0d0c01b0341 0x1aec1ee48bd917a 0x2e862e285e4973f 0x79a5d1c517098d))) (q (q (w 0x2d9c4844ba58256 0xbd417883ba974f 0xdec1bf84a49753 0x112427b856c9757) (w 0x2ebe0a18284975b 0x283a228c6a108a1 0x160a350c2ef152e 0x226430c4bb18a32)) (q (w 0x2ed60bc82ea9767 0x1fdc4844bb78446 0x2eee3fd89089773 0x17125dec4ed0add) (w 0x22942f980950142 0x2f061118908977f 0x24cc18281a90981 0x22f645e82ee9787)))) (q (q (q (w 0x11240b482071211 0xbac171855b0aba 0x14f45db856f0aea 0xacc1714bc5844a) (w 0xad41724bc78426 0x2f265e3890902d2 0x8645e5c17d05d5 0x4f609e8284979b)) (q (w 0x7021cdc39b0a81 0xb925e7c20503f6 0x9a209ec2af027a 0x11cc52a42d785ae) (w 0x2f265db8bc897a3 0x26ea5e9c3a9077d 0x207c5dc4bd58432 0x1cb42ee83ba9773))) (q (q (w 0x1cb42ee83c297af 0x227e21f889e97b3 0x147429e81b90991 0xf6c06784a897b7) (w 0x10fc1d2847b1446 0xe641c8890a97bb 0x235a485c5430a7a 0x2f642b648d7844a)) (q (w 0x28c1de4bd9887e 0x15b439685dd17bf 0x12925f0c3a5087e 0x23bc2a04915922a) (w 0x10dc5eb857097c7 0x5bc4e94be5874e 0x188c3524be7813e 0xa0c14284df021a))))) (q (q (q (q (w 0x2fa6142808b0c47 0x25525f5c4ff0e6d 0x2fbe5578bed9152 0x29d435281a90ba5) (w 0xeec27e84ed0752 0xbf44ed86b117ca 0x15c439686e70bba 0x22a41294bf1887e)) (q (w 0x2fce27881a70ade 0x2fd62b788f30a75 0x15ba5fbc47b0b01 0x13fc5fcc8890e5e) (w 0x13c42ba4bfb97d6 0x19e43968bc497fb 0x198443e88810d56 0x2f1627881a71372))) (q (q (w 0x2ffe4d488f30a79 0x1b9c3558bdb0979 0x1c9c396872f1126 0x15643e684f10ada) (w 0x1f543e5843f17b7 0x14ea600c5990b62 0x15d2477c58111de 0x120c2e748ff91fe)) (q (w 0xf7c1d685c90d3e 0xeb4441448387ba 0x27412a4c038756 0x301e18583c6980b) (w 0x12a2604c8bb0625 0x272436e80d914ba 0x289651284c694bb 0x289418985c50d11)))) (q (q (q (w 0x302e1828303144b 0x6a427984e71105 0x1bac60584c10976 0xe944268a5d0dee) (w 0x20bc3ff83a70752 0x6ec29984c88353 0xc6a605c4c10976 0x302c17b834107ce)) (q (w 0x1abc449838b002e 0x12bc06e86b51112 0x1ae42ef80d9016a 0x177436c84a908e6) (w 0x110404f81a9160a 0x133c432885f02e2 0x215c2a889d51026 0x219432288128353))) (q (q (w 0x6a43cf84d109aa 0x215c2208171013e 0x131c0d88c088353 0x69c57449d58992) (w 0x204c17e809f15d3 0x2c1626884cf0f3e 0x17ca604c88b1371 0x4940a280410bd6)) (q (w 0x25a412b4c0d8242 0x303e0d2888e92d3 0x2f9c309867b11ad 0x19ec47182e897cf) (w 0x19f2608c2250c26 0x30561748c138d46 0xe2c60582f70681 0x1aac2638541061e))))))) (q (q (q (q (q (q (w 0x19e433e88931266 0x35446b80170cee 0x27c6088265016a 0x89428e8be71026) (w 0x1fac436885f02de 0x154c2a885b10b2e 0x235e58288650352 0x2c1643e88851339)) (q (w 0x184417288e101b1 0x5bc04f8b050cf2 0x6a42a985b10fd6 0x1e7c26a881305fa) (w 0x14cc19341a991ae 0x1ad44498695098e 0xc44513892b0d5e 0x91c4d948d785fa))) (q (q (w 0x1c004896891c3 0x26ce0d7825692d3 0x95c513c015139d 0x374308887d110a) (w 0x1c824b4c0a112d2 0x2844ad82eb000e 0x2f9e34483128e43 0x2aba605c3f107c5)) (q (w 0x15ba608c2e5124a 0x1aac33e4c179136 0x306e17385431833 0x3ea521c17d1485) (w 0x5b41724c1d82c6 0x17fe2ff872c983f 0xbaa610c4090799 0xdbc18549fb93f6)))) (q (q (q (w 0x89456a4c238796 0x309e34a86da984b 0x1f52614cb3117ed 0x5f455e851d0b1a) (w 0x5c406c4abd844a 0x101c03e80369857 0x30b62ab81c70396 0x2c2e1ed8b0b01b1)) (q (w 0x1504174857f0959 0x184c355867b0db2 0x9c1c980dd0c2a 0x21da30ac17d044a) (w 0x1e1a617c3a50766 0x28c5744c3184e6 0x12ec4a083ba9867 0x30d643e8ac89283))) (q (q (w 0x130261bc9251591 0xbf45744c39834e 0x15245fb4ae98146 0x1bcc356873b07b2) (w 0x21da61dc4c70dee 0x6ec2654c3d910a 0x1a5435184c10656 0x30fe35e86c11266)) (q (w 0x237c06c4c4187b2 0x311648784c69887 0xbaa623c17d05d1 0x24cc5924c498d02) (w 0x313604e825a9897 0x14f2627c8850779 0x249412a4c5189ea 0x31561c9854098a7))))) (q (q (q (q (w 0x2b0a62bcc450a81 0x158c2c04ac38732 0x316e22c83ca98b3 0x1f244d783111679) (w 0x2cf63ea851d0f96 0x5c62ec20d0389 0x1a5c355832f0a82 0xb8a62fc73f0e7a)) (q (w 0x318611287410d02 0xe642508c1513a9 0x5fc1744c15844a 0x1c4c449868113aa) (w 0x1f3460a85410e0e 0x11ec11287c3063a 0x5c1964c6388fe 0x31c1f280f9061e))) (q (q (w 0x311c174874902c6 0x1c4c38586810d26 0x318c3e0839318aa 0x1f2c2c3847314ee) (w 0xc9a1f2c2250faa 0x11ec56c831705f6 0x31962b1890898c7 0x1f546308a7d07c9)) (q (w 0x16843e7858d0b46 0x21da1f2c5a50f7a 0x1524239849f1816 0x2214571858705d2) (w 0x1c4c38488e90d02 0xe4c28e85410e0e 0x24d425d48778f82 0xe4c27982fb131a)))) (q (q (q (w 0x161c2b08ad898cf 0xf1a634c51d15c6 0x12943e38c6b885e 0x317c56c82f705fa) (w 0x1b74355853b09ce 0x319c634873f0e7a 0x2cf443b8229042e 0xc643e0851d0726)) (q (w 0xf943c384d50f9a 0x1f3c3e587bf0f86 0x1ef42d085570faa 0xf962c685a30b4a) (w 0x5fc11489ef0959 0x27be05a80f890ef 0xf9243bc39910ed 0x139c58643e591c6))) (q (q (w 0x1b7455d80dc961b 0x1c2c38885df0d26 0x29f42a04abb8e26 0x5f411480231576) (w 0x309c1934abb8726 0x2b6421e82f9095e 0x14742908519062e 0xc5e1c9847f08f6)) (q (w 0x2cf6159821705d1 0xc9c26388930d1d 0x150410681c6984f 0x73a62fc6930e16) (w 0x1c1c2a081cf841a 0x5c0d984c91126 0x173c31b8c5f065e 0x5f43e1867d167a)))))) (q (q (q (q (q (w 0x73a62fc7870726 0x1aac1978541002e 0x2af43c38c5f0d2a 0xc5c1c9847f0f9a) (w 0x1d240be85511576 0x1f1c2d287bd07fe 0x29dc1fd87c107e2 0x1f3c2c687d507ca)) (q (w 0x1efc2d187cb0b42 0x1f043e382fd0f86 0x163453b83fb07e2 0x2fda0e7c3e50b46) (w 0x139c3e489090ac6 0xd8417e87c707e2 0x14ec3df87c3065e 0x1d2451687c6862f))) (q (q (w 0xc5c3e08413080e 0x8943c381cd002e 0x161c2a082b5041a 0x177c36a88e910ee) (w 0x1b6c35586d90d26 0x12b43708681167a 0x21de1d283d8862f 0xfec20387c90f8e)) (q (w 0xc5e53e8316945b 0x17ec58e85210b0d 0x319253ec68d0d16 0x2fdc1598abb8ac2) (w 0x29f418a851d135e 0x23a451689a10176 0xe643df87c30d76 0x1f1c20987490722)))) (q (q (q (w 0x1f041fd87c9080e 0x15844844abd8726 0x14744d78bf7056a 0x2bc63df87c315e2) (w 0x268418a80bb1175 0x104c3a487c3145a 0xfec3e484070f8e 0x146457d48bb8f82)) (q (w 0x29f448483150ac2 0xad45a282e8945b 0x22ec468873b145a 0x2cf4254843115e2) (w 0xe9455e86770daa 0xfec20387c90f8e 0xe4c1cc83910f82 0xc5e3df87c3062e))) (q (q (w 0xcbc1df80050051 0x1aac2a082fd044a 0x1cfc39e88850d2e 0x158428c8bf70e72) (w 0x42a45dc3a50726 0x1aec5ae89a10116 0x158c21884a50daa 0x2db447b83ba8217)) (q (w 0x161a516c43d05f2 0xacc290821717c6 0x22ec08586c294fb 0x173c2f985e70c3a) (w 0xe4c1d28a2d14fa 0x102c3e087c90f8e 0x5fc3a4841307fe 0xc5c0b6817d02ee))))) (q (q (q (q (w 0x1f2c3df87c3039e 0x16842c687d50f9e 0x15442d185a50f7a 0x306429f410b87ca) (w 0x8a417541cf85d2 0x17c42f4803e862f 0x2d446a8586807f 0xf9613082650556)) (q (w 0x12b229fc8f70951 0x232c3c348bb91fa 0xe2c1a2801704e6 0x19fc32186dd095a) (w 0x1d240be82eb0cf6 0x89461848d58f96 0x129246ac7cf11aa 0x24245758ac306ca))) (q (q (w 0x5fc29085190ac6 0xba42c3897b02da 0x19ec36c870b0e76 0x1ef413a88d491ef) (w 0x15542a985a10b4a 0x16342d18a770216 0x42a46ac7c10636 0x11fc60a48fd9862)) (q (w 0x1f3428e85870a82 0x19dc33e88e90d56 0x1f0c13a8749188e 0x16343ea85a30f96) (w 0x23f411283d10216 0x1ef42d087cf11aa 0xe644ea4a2d8b4a 0x844654abd8a3a)))) (q (q (q (w 0x8941e887c313aa 0x42c13a8749056a 0x16843e7851d0de6 0x1ef451686430f9a) (w 0x1f5446a88fd0b4a 0x2545904aeb8b1a 0x69c0e1801b0b92 0x2af42e786f90c8e)) (q (w 0x1f0c28e85410732 0xacc15a83d10f7e 0x9d43a48aeb0e16 0x1f2c2c687d5145a) (w 0x23f4112810b0b46 0x1ef42d087cf11aa 0x1b8246ac7cd0b4a 0x25cc3b448fd9892))) (q (q (w 0x24c051809d0f8e 0x9d43c387490c2a 0x15543ea87cb04e6 0x16843e7810b11aa) (w 0x168c2d287bd0b1a 0x185662988ac8217 0x15ca46ac3930959 0x1c9c12c83c10972)) (q (w 0x18bc46186650d5e 0x2f6c2238768945b 0x135407c8787031e 0xfa43ea83190676) (w 0x1f4c2d885990f96 0x2af61ff826f0216 0x10fc1d28c3d0d21 0x2bae08587d30f8e))))))))) (q (q (q (q (q (q (q (q (w 0x2bc628e85591369 0x1c2c57885990fa9 0x2c9437186e711d2 0x13543c387c30f7a) (w 0x2bc608587d309e2 0xf6c485814905cd 0x127420e84a30a92 0x19ec39685750ade)) (q (w 0x1aec2a187bf0f86 0x89459286e30dce 0x14742cb87d4883b 0x2c92251c70b0a7a) (w 0x8942518b218dce 0x2d1627889a88947 0x2fdc5aec8d307bd 0x31c3e48a770622))) (q (q (w 0x86c3ea851d016a 0x3e210dc49b0b32 0x11f44db4bdb82c6 0xc045934be388f6) (w 0x6c41ca87bf0f86 0x1d244c887d0982b 0x28406e4991816a 0x305419586990bbe)) (q (w 0x26440be8027164e 0xe5418887bf0f86 0x10bc2b849918362 0x19e404988990796) (w 0x30561118bb712b6 0xb92618c87d04b5 0x24c1e54c3d963a 0x314e2c482609893)))) (q (q (q (w 0xbaa588c2251621 0x1f3262fc17d044a 0x16241314af195e2 0x128a632c0c707ce) (w 0x13543e6878709e2 0x2812251c10b0fa6 0x224c3e68a058a3a 0x42c3e989a90e4e)) (q (w 0x1f4c2cb87d509e2 0x155c25187c10216 0x31b618c89e898cf 0xc641f44c6f8f92) (w 0x31ce28e84c698e3 0xeb463ac6070179 0x13b427e869f0292 0x295c1ef83d912f6))) (q (q (w 0x2264356873b1352 0x156437886f70de6 0x31e6056876898ef 0x31ee21784470796) (w 0x1b741ef89910949 0x15c439387310d76 0x132c63d83110ab2 0xc445f887c718ee)) (q (w 0x29dc3e087870ab2 0x133c26887bd0faa 0x1efc3e185af0b2a 0x1f2c066810b0fa6) (w 0x26463e482750aae 0x13c42b788f30839 0x1f4c57884d50f0e 0x5c5ed48f38216))))) (q (q (q (q (w 0xf7419684af016a 0x1cc435d86930dba 0x15c4578c7270e5a 0xf325edc43f074a) (w 0x12bc17b817718f2 0x1cc434986dd064e 0x1f1c63d85710e5a 0x86c18887bd17b6)) (q (w 0x1f4c47987c10726 0x9d42ab87cb0216 0x13c43e9421b8f9e 0x2bc42ba48f38216) (w 0x17ec02f8a6895e3 0x11f428a851f0b16 0xbdc4978c2708e6 0x1a943b480ad0792))) (q (q (w 0x2bc42178443088e 0x1f143df87c311e6 0x1f5413a810b0fa6 0xf62479c3110726) (w 0xbf41934af18d7e 0xc4447987c715d6 0x1c22479c31d0726 0x1e1c278841d1896)) (q (w 0x1ef447987c109aa 0x156c2ae87d50b32 0x1f4c10d85490ab2 0x9d42ab87cb0216) (w 0x86e3e489910f9e 0x10762b687290949 0x1f3a10dc21b0f99 0x23ce06385af157a)))) (q (q (q (w 0x42c2988c650b75 0x9d42ab821b11e6 0x1f3c2678c7091e7 0x155c10d80c711e6) (w 0x22fc1dd421b84ea 0x1cc435d85dd0dba 0x15642b887270e5a 0x1f2c21f87d514ee)) (q (w 0xcb2479c7c9074a 0x177461749918622 0x2bae04180bc957b 0x315a55ec43f1579) (w 0x2ff25edc3110a3e 0x16543e78abd0e5a 0x1f2420987c111e6 0x102c3e3843f07fe))) (q (q (w 0x42c3e987cb0436 0x281452789a88437 0x319a479c7cd09e2 0x1ef42d687cf0822) (w 0x31bc13a821b0b62 0x1ef43e785570946 0x86c2d885ad0822 0x25bc4d4421b84ea)) (q (w 0x293e2a9826092df 0x2b8c55ec4f112dd 0x293c15587cd17fb 0x293e08587d30ab2) (w 0x1ac44b686dd0dd5 0x312e2788c2f8726 0x12ec2ba82f718d5 0x235436b89331132)))))) (q (q (q (q (q (w 0x312c3e383e308e6 0x13543e0831909e2 0x2c92625c10b0fa6 0x19e44998c5789e2) (w 0x1e1c11282eb18cb 0x165c3e5817d1896 0x1d242a88a4f0faa 0x293e08587d30436)) (q (w 0x9cc3968b210f0d 0xfdc3ea85571352 0x1f4c2788a4f0b2e 0x21f41294b218216) (w 0xbac4dd86790a96 0x9cc3c38225034e 0x42c3e984f10aae 0x1ca42ba4c4b82fa))) (q (q (w 0x1f0461787c698cf 0x5f462583fb07e2 0x1d242788b210f96 0x293c08587d30436) (w 0x42c60087d2949f 0xfec26a833e9643 0xc3c3e0838b05ee 0x31cc358898d0976)) (q (w 0x1c9c44984f10f9a 0x1cbc355872d0dce 0x15642b88b210f0e 0x1f2c21f85990faa) (w 0x1ef408587d30b62 0x182a590c7c9149e 0x13c450a4c0187f6 0x30be62786d6942b)))) (q (q (q (w 0x1b9c474870b1369 0x13c428e8b250dc6 0x1f0c60087870f9a 0x1f4c2ac87bd04de) (w 0x11cc4784c4f8216 0x13c428e83e3131a 0x1f041c987cd0632 0x16c43e583f1189e)) (q (w 0x1ef42cc87d50ab2 0x42c3e987c9149e 0x23c459087c691e3 0x15c452e873091e3) (w 0x2c8621f80a3149f 0x1cb45e484ed1351 0x69c12d88810cf6 0x1f0c52784430866))) (q (q (w 0x293e0be85590f7e 0x94c45686f51639 0x69c3408665182a 0xf2c21785710e66) (w 0x1f1c52780930142 0x155c13987871642 0x1efc3e183fb099e 0x16b43e5817d0f92)) (q (w 0x16bc3de821b0e92 0x1f3c2ca87d50ab2 0x293e08587d311e2 0x1da41b7845b06a5) (w 0x24c04e83cb079a 0x156459087c70f8a 0xdbe3e5817d0faa 0x96c4568bb71705))))) (q (q (q (q (w 0x1844309887d0cf6 0x9c1b78a3b01ba 0x1f0c13985550f0e 0x16543ea87c90f7e) (w 0x1f2c0be810b0fa6 0x1ef410d87490b5a 0x1f0447887cf0b5e 0xe34484436f949e)) (q (w 0x2f1c5db8523056a 0x105c2c08a55095a 0x11cc474867b0db2 0xf8c30786130192) (w 0xfa401380b501b6 0x13443e683190f0e 0x1f243df87c30aae 0x1d242d687cb02fa))) (q (q (w 0x15642d787bd0436 0x23c43e785950faa 0x293c3e0810b0fa6 0x25c0604b2186de) (w 0x9c4e98b8381b6 0x251c5c180dc982b 0x2c743038c150f0e 0xbac257820d00e2)) (q (w 0x1cc434085df0dba 0x227c2b882b50e66 0x15441f887c7087e 0x1f243e1836f1642) (w 0x1d242d687cb02fa 0x15642d787bd0436 0x23c43e785950faa 0x293c3e0810b0fa6)))) (q (q (q (w 0x227e45082e686df 0x23c610d891106dd 0x23c2488c3931319 0x9cc483494784e6) (w 0xb944e280da949f 0x2e0e33282529643 0x15c260ac8e914a9 0x5f42ac88f991f2)) (q (w 0x16543de87d514ee 0x1d2408587d30b5e 0x126c1b783d10436 0x154c2aa8c4a989f) (w 0x1d24478826f0f7a 0x13745e44c4b8436 0x19ec39685811352 0x2e0432d888111d2))) (q (q (w 0x10fc2ac87c71892 0x29dc21784430866 0x1f3c2ca8c4f0faa 0x9bc2aa87bd1896) (w 0x1f0c4a3878711e2 0x1d2408587d30f7e 0x126c1b783d10436 0xe9421f8a3091e3)) (q (w 0x96c5598254928f 0x148428c89089463 0x85c05d89b694ef 0x156c2b74bc98452) (w 0x85c38d89091897 0x312e2748c4a989f 0x1502637c4d51299 0xad44844c718a3e))))))) (q (q (q (q (q (q (w 0x2e6437a4c778566 0xb8c5db8b1d17e6 0x89439986810c8e 0x1f0c1398787168a) (w 0x1f3c10d87490f7e 0x15642d887bd0b5a 0x42c3e985970faa 0x155a63cc8f10f96)) (q (w 0x16c43de8c790946 0x1f2c20185ad0f9e 0x23cc3e94c7991e2 0x16b43e7836f0216) (w 0x23c43e585970faa 0x23ce63c87c106df 0x17cc0d2824d0b89 0x9cc5e2878698f3))) (q (q (w 0x1d243df87c30aae 0x1ef42d687cf0436 0x1f1c08587d30b62 0xdbc3e0840d11e6) (w 0x1f0425188f10f96 0x16b43de87cf06de 0x42e47887cb0b62 0x2fe210dc1a70381)) (q (w 0xdbe0d384c3132e 0x1a7a251c6f51185 0x152452547bf89da 0x28c4ca85711592) (w 0x19942ee8a1c8f83 0x28c3e087330e5a 0x1f0e50985748f83 0x69c46585d70c81)))) (q (q (q (w 0x25412a48f189e2 0x173c2e288f38dea 0x69c4fd4a138be6 0x31ee05086f49497) (w 0xf2a63ec25b04a6 0x32060498c7f885e 0x5bc503ca0704b5 0xc646054c83813a)) (q (w 0x2336466825a990b 0x1f0a643c2b51425 0x11d44844c89843a 0x2bc42524c8b88fa) (w 0x323644c86bc95e3 0x323e111817f05d5 0x69c17e899717e1 0x324e44283ba9923))) (q (q (w 0x15bc1b284330d3d 0x15742b84c958ae2 0x3d264cc433192f 0x15c264dc18f015a) (w 0x32362ae8a57191a 0x2c5625d8b15064d 0x2cc264ec0ad0791 0x35264fcae30a3a)) (q (w 0x10dc4844ca18126 0x1ce449984ba9947 0x2cc65988582994b 0x244e2c289130951) (w 0x15c2653c2f7078d 0x1b0a640c2551902 0x121a654c4330886 0x13dc38d44878d9a))))) (q (q (q (q (w 0x233c45646cd8452 0x32ae37489a88e37 0x15ba656c4d50631 0xf2a657c55b09de) (w 0x19945094cb187e2 0x32d61f885569967 0x32de2e286350365 0x12b2089c1130859)) (q (w 0x1f4265cc06b00ce 0x1ac2a147d18216 0x8f44e64cbb80d2 0x32f60d384c2939b) (w 0x171465fc09904a9 0x1322660c1af0dea 0x27a2661c1fb03ee 0x5342e74cc587e6))) (q (q (w 0x7e425784a900e2 0xbdc4a1825a998f 0x250e1e583c70126 0x54407b4cc988be) (w 0x30c07c4ccb81f6 0xaac5454ccd84e2 0x17043428306999f 0x334e57e83c699a3)) (q (w 0x15ba66ac475117d 0x6b427f82530a96 0x10ec22787be99af 0x152c4ca85c90ade) (w 0x96c1298099014a 0x325e21d8c968f7f 0x129266cc4f514c9 0x10bc2574cdb8726)))) (q (q (q (w 0x17d42b088c299bb 0x11dc2544cdf8d3e 0xe9c1df4ce1886a 0x2ef225cc4b91722) (w 0x25412b4bbd8ab6 0x15b2671c1a7049a 0x20b42834ce59442 0xfb422f8c068a0f)) (q (w 0xc4423d8c3a99cf 0xf642a485809877 0x1bcc39d86f70d5a 0x23a453f858499d3) (w 0x2854393838f072e 0x2cc428c85210ade 0xd4a1c7c55909e2 0x15645234b318ee6))) (q (q (w 0x33ae22388f8948f 0x33b6053809d0ea9 0x33be0e3807d0395 0x2204453872d1569) (w 0x1b9c25e4cf18cc6 0x29540a280bc99e7 0x1564240842507c2 0x2b8a1f0c8e90d76)) (q (w 0x25c42c24cf591c6 0x24061f6890099ef 0x33e6050801d01b9 0x274a0abc1570195) (w 0x7d444749d382fa 0xb7e0bf82df0506 0xcfa447c4d51361 0xd341c18385061a)))))) (q (q (q (q (q (w 0x147446e87269363 0x35e30b80d699f7 0x1f7c67ec5af1079 0x1f8c2d7885299ff) (w 0x16642d788669a03 0x15b429c84a49a07 0x1ce439f88990dba 0x14dc29a841c9a0b)) (q (w 0x156423d8d0517ee 0x30be61784a89a0b 0x12f2683c47f0b09 0x199452c4d0989e2) (w 0x343635d89a09a17 0x1a924bcc97910ad 0x16944204d0f89fa 0x16bc4244d118fbe))) (q (q (w 0x33c412c4d138fc2 0x16b42d887e699e3 0x1fb42ca87e69a2b 0x16843f54d179a06) (w 0x16944324d198fce 0x346668c85af1a37 0x34762788cab1a11 0x347e3f282210f65)) (q (w 0x34863ef82210f59 0xf9623d851d07c9 0x348e3dc858d0f75 0x348c1108ad10fd5) (w 0xf961d283e49a4b 0x349e3f082210f5d 0x34a642085a11079 0x34ae432858d10cd)))) (q (q (q (w 0x215c696c5a110a5 0x34c616882609a5f 0x327a699c4f117fd 0x30ba64fc55909e2) (w 0x160a617c1770882 0x2fda69ac2b30a4e 0x30a269bc5fd0e72 0x238c64f4c298a3a)) (q (w 0x34ee15f82609a73 0x4d269ec4f91351 0x147469b4d3f808a 0x243e487853c9a6f) (w 0x2fe62788bf91a11 0x1ab42b7854907b9 0x132c37886f71132 0x33bc1244d4189e2))) (q (q (w 0x55c37e4249838e 0x319e63384ae9a87 0x15d2611cc230799 0x10bc25d8d458dd2) (w 0x351e1e683cb05ee 0x319a6a4c90d0aad 0x14ea633c44702ee 0x28342b94c45988a)) (q (w 0x13d40d68b3a941b 0x5f41c98c1a9677 0x352e15287a29837 0x153e1ee86ad0a9d) (w 0x16026a6c0370399 0x5741304d4f8ab2 0xdc0e54d5184ca 0x25ec2a483d89aa7))))) (q (q (q (q (w 0xc044414d5588f6 0x2ef464a4d5785f6 0x356e1ca84ac9ab3 0x35761ca817f095d) (w 0x24526a9ccef1aa5 0x27c4ef4d5f88e6 0x249e0b88441124e 0x301a4efc51d1875)) (q (w 0x302c064834f084e 0x358e1f883191ac3 0x35961638a9700b9 0x26326b3c0cd120d) (w 0x35a627a8cd9126a 0x1464290817b18c5 0x1aac36e853b095e 0x1cbc398847f0d26))) (q (q (w 0x13c42b6841d0e5a 0x16d220ec3930ab2 0x22f214bc2ef052e 0x13c41b748bd853e) (w 0x35ae21f87c098c7 0x28e406c4d6d90da 0xb0e18082c29473 0x66a6b7c393064d)) (q (w 0x14300415382a6 0x35ce04989049ae3 0x5ec1968ac501b5 0x324c3484d75872a) (w 0x5c04980f69927 0xf7419583bf016a 0x1bac35d8697114e 0xe9417e84c10dc6)))) (q (q (q (w 0x58c07a4d778622 0x5c60e4d79816a 0xea45124c1d85d6 0x5fc2e74a25874e) (w 0x35ee17182eb055a 0xd4a6bec82d06a5 0x34546804d7f8f8a 0x223e13e888e9a03)) (q (w 0x27325f2c55d17c9 0x85463849cd8a16 0x54e03d815298e3 0x2eea387c2710e1d) (w 0xbd46014bbb904e 0x33461788cd09807 0x2b626c0c26b1a75 0xdfc53f4ad986fe))) (q (q (w 0x322e1bf8c8a94ff 0x29da561c37b1585 0xdfc5f14a778702 0x2bd61bf8af497c7) (w 0x331a6abc2f11aad 0xeac66a4cc796de 0x146e1c0851a99ab 0x242a229c37f08a5)) (q (w 0xeac1f0490b96e6 0x2dce1148c4e87c3 0x23da4dacb571369 0x14741ce48f788f6) (w 0xc541ab85f10d4e 0x129403785cf0d16 0x26840a483810952 0x1b7445f897b040e)))))))) (q (q (q (q (q (q (q (w 0x1cb42ee83bb0e62 0x1aec1d2847b07b2 0x15c439388e917ee 0x35d218ac43f0ab2) (w 0x2d9c2294c4f8046 0x10b608a842c88a7 0x110405383a51499 0x35d6139879e96cf)) (q (w 0x7226c1c50b171d 0x14642294d8580f6 0x8fe11f818288a7 0x35626c3c4cf1299) (w 0x226412d825318f6 0x10cc4844c7b90fa 0x2ef44d4857109fa 0x2a7c3ba4d898ab2))) (q (q (w 0x221c67687c71b17 0x69c15580cd04b6 0xabc54f87c69b1b 0x111c21987751212) (w 0x2ef42b7857109fa 0x1eb46c688810e5a 0x2f2c5db82130432 0x1fcc40b8c7b0cf2)) (q (w 0x4826c6c1a70556 0x5146c5844719da 0x110c2ba4d8b8556 0x362c4848d8f89fa) (w 0x2edc10982190f5a 0x18ac33d872d1796 0x94c3e386631102 0x152c2af855b0aba)))) (q (q (q (w 0x5f406687f3102e 0x19da6c5cd8d034e 0x30260ac8ad182a 0x1a726c6c5f70c12) (w 0x23a43498bf71322 0xe5425686d50db2 0x13c427689090046 0x22a42b94d9188f6)) (q (w 0x13fc0d6855f14b2 0x36564428a1e9b27 0x17826cbc2fd1419 0x14438245e181fa) (w 0x161410385809b33 0x3676281869e9b37 0x2fba6cfc1ab0de9 0x14745844bef887e))) (q (q (w 0x160429984a49b43 0x2b62299c56308ee 0x95a6d1c227042a 0x12e605189b30972) (w 0x1bd26d2c2991301 0x88c58e8da7814a 0xbac172825b04a6 0x22644ca82549b53)) (q (w 0x277c3d04dab90fa 0x945194dad8f36 0x21542cd88629b5f 0x165c3f14db190d6) (w 0x165c3dd4db38fda 0x5bc4ad4db58f6e 0x119c1e34db7813a 0x2f1c6c44db98612))))) (q (q (q (q (w 0x1d443b187451b77 0x5f433d872d0e9a 0x256c440816d02fe 0x13c42614dbd84b6) (w 0xc2c1b88a008987 0x119c1a94a018532 0x369450083c71b7f 0x28046dc83529403)) (q (w 0x36b43cc4dc19b4a 0x36b63cb878d0f2a 0x15e46e1c50d06a5 0x37166d2829908d2) (w 0x1fb46e3c9df0fc9 0x37263f187e70fb2 0x21344248d1d109d 0x37360ac805c9b97))) (q (q (w 0x373e6d2804706a5 0x21244048c1b0fc1 0x4d260dc8450eae 0x36fe6d282991b7e) (w 0x21126e8c3f11b81 0x216442b8853071e 0x374e3fb881f1016 0x1d8a6eac55912f5)) (q (w 0x375e40a87a113a6 0x1e7c40989d30ec1 0x22643098dd71352 0x374c17186790cf6) (w 0x24c36f83529ba7 0x2a0460d8dc91ba6 0x37146d2829909ca 0x8c410682ab1ba2)))) (q (q (q (w 0x8cc104805d0476 0x373c49e8dbf02b2 0x375443246df9506 0x1b7c0f74a8390ce) (w 0x214a36fc2991b9e 0xa2260dc797044a 0x79a36fc2990dbe 0xa3c0ac8dcf0466)) (q (w 0x28026e8c2990512 0x2e2a36fc6df0816 0x100c5004c6598ca 0xc6c1a046df8dbe) (w 0x1e8464f87989403 0x118425b4dd38f36 0x1b7c2038dc09baf 0x1e6c68e87a09b83))) (q (q (w 0x24cc6844dd98f3e 0x376e2ac8ae30e72 0x21ac42e886310d2 0x376c63287ec9bbb) (w 0x27fe4ff8b8a98cb 0x376e15582d11bb9 0x377643184f110d1 0x1e726efc1a70f35)) (q (w 0x37346df4de1834e 0x79c11d893d0412 0x376a6dfcdcf0532 0x37146e08dd11bc2) (w 0x1c5c0f34dbf9b7e 0x371628e8d329b83 0x36fe14c8dbf0511 0x219c2ac889d05c5)))))) (q (q (q (q (q (w 0x373c11881e6913b 0x264c6e04dcd8532 0x26b45754ddb8f3e 0xa646e781ee935b) (w 0x7bc6e18d829bc7 0x3796051875e83df 0x2ea46f3c09b0b89 0x37a613a89be9753)) (q (w 0x31cc151830f1531 0xa2254cc89311d2 0x236c4364deb8556 0x1b9c385885f1502) (w 0x219414c81a7097a 0x370c2728ddb041a 0xa646d28dcf1bc6 0x376e6d08b2491b7))) (q (q (w 0x79a69dc26f1a75 0x7bc14c8dcf11b6 0x7be6e78da50532 0x1cb433285dd143d) (w 0x28c21f856d0e66 0x15644768b8a91b7 0x36966d2835291db 0x374e10682331ba5)) (q (w 0x31963f28c650fcd 0x219c655ccab1649 0x15ac6ec8c6513fe 0x79c0d38dd293ff) (w 0x2a437a4c658532 0x21f41298dd384b6 0x10dc34f82e30cf2 0x1fec41e889d09da)))) (q (q (q (w 0x1f9a44ec4f1104e 0x22743f287ed193e 0x27fc27281ed041a 0x36fc6e6829918ca) (w 0x2a046d2835503de 0xa646e789931b82 0x7b628581ec913b 0x35ac42949ff8466)) (q (w 0x2272632c83d0eba 0x36944c989ff1bd6 0x12f244ec2991b9e 0x147443549ff9b42) (w 0x52406c4c9f90ba 0xb8c44d89569b43 0x370621f88fe9b4b 0x37366a88aa300b9))) (q (q (w 0x33626e7c39118d1 0x21b428e8b099612 0x378e27a822105a2 0xa246f182bf0fd5) (w 0x20c444e87b910be 0x2c2627a8b089bdb 0x378c6f7c27304c1 0x1ee46f682950fd6)) (q (w 0x378e418885f113a 0x168c2a1839310b1 0x14c412484d5102a 0x336427a86e70e16) (w 0x98416887bb0442 0x378c16e82731546 0x37b62c688348493 0x378c6f6889d0491))))) (q (q (q (q (w 0x260e14e89828493 0x349c6f8c9df0f4d 0x1eba693c2dd0442 0x14746938b091be2) (w 0x37c61108b089a4f 0x349e28e8d270f62 0x279c4c5c3931315 0x20ec428880d035a)) (q (w 0x1e9a6f9c7b31a3e 0x24cc58487ad0d62 0x1ec26fac53d0e12 0x1ac4373870b1222) (w 0x37d41108d210f4e 0x37ce16e8df30a3a 0x4e40ce893d1b09 0x37cc26a8a510162))) (q (q (w 0x102c616493d85ba 0x24f41e385550aa2 0xdb4144828f0222 0x15e4272837706e2) (w 0x227414e846b0b46 0x15446a9436d9306 0x9cc1f18de91802 0x2014637881886ef)) (q (w 0xddc40e89df07ca 0x20841c2838704e6 0xdb61b688250b46 0x9221bbc45d0859) (w 0x373a124cde306da 0x35a4371821111d2 0x17c1558cd91612 0x14741398dcd04c2)))) (q (q (q (w 0x1e8c3f285a30fc6 0x16943eb87db113a 0x1f7249ec5a5159e 0x378c124893d0b4a) (w 0x69c4a98b248493 0x254e4458886927b 0x71a4c1c1a7164a 0x16844164acf84e6)) (q (w 0x354e0d68244985b 0x20a26c2c9530979 0x30b61a68513185a 0x20d26e7c21f1211) (w 0x157c2ac8d7f1572 0xd441c3834d0712 0x8f42688ace9aff 0x1e44616882d1bc7))) (q (q (w 0xac41724c2d9052 0x32ac2ca88349be7 0x365a6c1cd8309ca 0x2e1c6c14d97887e) (w 0x360e616882906a2 0xa24148829d022d 0x1f7202dc35100b6 0x16c15582bf14c6)) (q (w 0x1a0433289c30fa2 0x1ac202dcb250dda 0x16c28942919266 0x13941a68d830f56) (w 0x7a202dc82d185a 0xc4424441e98526 0x30b61f683e28a27 0x96a6c1cdeb05c5))))))) (q (q (q (q (q (q (w 0x15fc2634df5833e 0x2ace55989b89bef 0xc543a983ff1039 0x223463e4df99ad6) (w 0x10cc2218b1d1b22 0x23e415982b50446 0x9c0be8c1513f6 0x11ec0d387f106f2)) (q (w 0x37ee21789429b23 0x1aec6fec0b507bd 0x3624056872701ea 0x5fc0bb816d1662) (w 0xde41a8834d02c6 0x23e26ffc47b0fe2 0x30ec2938dff1bf6 0x1d4c20588250622))) (q (q (w 0x302c40e847b1b22 0xde41c38c911032 0x20840d387f1070a 0x20a42ca88350b5a) (w 0x37e440c4d91905a 0x2014267894d1362 0x165441088351b22 0x35fc41688290b5a)) (q (w 0xc44620494d8f22 0x26c617e83a508f6 0x20a44a685a11061 0x238c6d2494d905a) (w 0x16543d58831106a 0x151c106823d0b42 0xe0c1c4894d09a2 0x2536416805b1052)))) (q (q (q (w 0x20a44a685af0fb9 0x9bc416494d905a 0x31ec47a4c41929a 0x15643f88379034e) (w 0x165441a85a11062 0x25342a98547041a 0x5f402d83830712 0x20b441485ad1042)) (q (w 0x253202dcc410fba 0x1e422a9c82d04e6 0x1d4a02dc55300b6 0x20b44a6805b04ea) (w 0x12f423b8b9280b7 0x96c4cc824d000a 0x69c4658b3f04a6 0x19dc47487f106f2))) (q (q (w 0x190c33c893310fa 0xb8c33e86ab0cf6 0x15022a9c05b044a 0x89469948299832) (w 0x2b2c17148f58a3a 0x34ec3e8494d922e 0x1ace359856c9597 0x2e4e17e84f10776)) (q (w 0x30661c988fd095d 0x31061c383891571 0x2c7405285e70055 0x25344ad8db713f6) (w 0xe6462a8379033e 0x163441a851d0a82 0x894175867d0d56 0x20842d287dd02ee))))) (q (q (q (q (w 0x2b0a6c8c05b0b46 0xacc15a85610ac6 0x302c40e89af17ee 0x1eac14d857908da) (w 0x15043e884e51b22 0xe1c28e8af70a7a 0x163441a87f1070a 0x19f4355867711d2)) (q (w 0x5dc02d822505d6 0xd4459885a31042 0x20942d287dd069a 0x223451487be88db) (w 0x1fc41bc81a709e2 0x2cc4236883100b6 0x29ea1a6c34d06a2 0xffc543446d885e))) (q (q (w 0x36461c28387150f 0x37e60d38d1d00b5 0x1f446ffc29d0511 0x1f742a982ab0562) (w 0x20c42d185a51042 0x2fca1a6c34d1bf2 0x1f146bf85538496 0x20d42c68ab91062)) (q (w 0x16c1c38389069a 0xe261528578869b 0x5f411288fd11a9 0x1bd404d825491fb) (w 0xd344164ab99562 0x35fe6d3825a869b 0x369e136818f05dd 0xa226fcc4f90add)))) (q (q (q (w 0x13dc2ba4e01857e 0x381657188249c07 0x156402d8bb30e71 0x16c7028bb3906a) (w 0x310662088350ab2 0xd343c88def1059 0x2bca620cc410556 0x1f1402d88351766)) (q (w 0x10bc66a4bb39882 0x145c40e83c91212 0x2fd4605840b042e 0xe4c17d88190a86) (w 0xe1c52888051b2e 0x1fc41c283790706 0x1b7435d834d0f22 0x92c340813d0e62))) (q (q (w 0x229404987270cce 0x12ec17b87330cca 0x1aac4d5872d0dce 0x157c278856f0e5e) (w 0x335602d8c410f8a 0x2f2c702c2171425 0xde44d58cd50ea6 0x19945fc81af0fe2)) (q (w 0x1a0409e872f0d56 0x1c9c333824b0e66 0x1f142af84f10ade 0x20821bcc05b1882) (w 0x20b45d983790b2e 0x1f1620f86cc86f3 0x20923f8c31107b1 0xd343c8437986f2)))))) (q (q (q (q (q (w 0x1e464748cf4869b 0x20d25d9c9a90e4e 0x13c46cb48358b32 0x156402d83fb100a) (w 0xe141c38c0b1032 0x31061c2838707c6 0xeec3a982f714a1 0xe0c1d2843f17ba)) (q (w 0x22144ef8805069a 0x1cfc36e86ad0e72 0x1474620881d17ee 0x2f762ac805b104a) (w 0xbdc66ac4f10975 0x2f7440c8407067e 0x201439c84d51266 0x310440e89df17ee))) (q (q (w 0xe141c185590a3a 0xcfe02d8825069a 0xe0e1bc88350fb9 0xe0c19f85b11041) (w 0x2e4a19fc3790fba 0xcfc4164379874a 0xe0e1358260867f 0xc5a37fc18f0dfd)) (q (w 0x2b41e5483582fe 0x2f761888d6e9727 0xa22620c6371639 0x37b44184cf58536) (w 0xa6c2bc4d97867e 0x381e17c83ba9bdb 0x20c2704c93319b1 0xba2705c33f0b4a)))) (q (q (q (w 0x15446a648299052 0x15ec1a880570192 0x20c460085a31b2e 0x15e1c2834d067e) (w 0x1eac11088e31051 0x32602d839302fa 0xa9436e8cdd0af1 0x280c2a087730e22)) (q (w 0x5f40648057041a 0xe141c38c0b1032 0x300440283930ea6 0x20c42d18821069a) (w 0x209428e805b067e 0x365c02d8e0b0fba 0x15e1a68273103a 0x32629d82910e11))) (q (q (w 0x16c28e84e50726 0xd462d188208523 0x209460088050522 0x20c41a6805704e6) (w 0x302c40c8d97067e 0x36441c28387103a 0x9cc1f24057903a 0x16c6cb8057069a)) (q (w 0xa444af88188523 0x16c4ef880509aa 0x209402b8d97069a 0x20b419f883106a2) (w 0x2174268885a80af 0xa4617e89ce80b7 0x21a43db8b3510c5 0x11642328b30867f))))) (q (q (q (q (w 0x116c5c7434d88d2 0xd46420878108ce 0xd6625483590959 0x20fc3bf846910d1) (w 0xe1e0ad828a870b 0x1d4e4238cb11075 0x21323b9c1a71705 0x1eae434885707ee)) (q (w 0x11b23eec1a71285 0x94c44089430e5a 0x1e603c8138900b 0x31ba32fc65f04a5) (w 0x1e64406881984e6 0x1ace3598a22903b 0x208622c84651af9 0xa42412c29b0f6d))) (q (q (w 0x17c58e42919192 0x20b605189e29053 0x1e0a418cbbd0ce9 0x462501c057113a) (w 0x2cc609781390852 0x17244ec0571139 0x15c160405d80ae 0x261e02b89868583)) (q (w 0x8ca462c0571189 0x15c534423380ae 0xb1e02b82c694d3 0xd4a381c0570e05) (w 0x15c118435380ae 0x1c3e02b870e8463 0x283a38bc0570e2d 0x15c3504a0f80ae)))) (q (q (q (w 0x238602b88e08d43 0x36fa59ac0571ac9 0x15c0f74b8f80ae 0x22f602b88bc83df) (w 0x374236fc0570dbd 0x15c6e14cdd80ae 0x8d602b82349a9b 0x2e9a02bc0571b99)) (q (w 0x14341854d659896 0x22743e84d91878e 0x36fe21784aa9b2f 0x370e0d681a70f09) (w 0x22ee0be88bb05c9 0x2802232c4651655 0x8845e54dcd85ee 0x210c2c688409ba3))) (q (q (w 0x16342cb88569c17 0x38344fc886c9c1b 0x280e50187d093f3 0x38362d8859910b1) (w 0xc64629cc531815 0x1cb430c4e0f98de 0x38346d94e119102 0xb9463d86789b67)) (q (w 0x205426a87a09c1b 0x1ace21f86b29c27 0x218a70aca9d1af9 0x17246ac4e178b1e) (w 0x1c8e39185789c33 0x1eda616c48d1859 0xe742524b8f971e 0x36e61f78db8873b)))))))))) (q (q (q (w 0x4dc0a880770339 0x37742b741378266 0x3876440872d1c37 0x35f270fc2d104d1) (w 0x15e222ec45d08d6 0x261a235c50d08d6 0x2ddc3db4a5394a6 0x388614e82a50fa2)) (q (w 0xb8a711c17713d5 0x32b44ae4e25945e 0x1044713c0c707d2 0x38ae1128c549c53) (w 0x172716c18d01f5 0x5b416f4e2f8062 0x38b60188e2c85bf 0x2a2a718c3ff13d1))) (q (w 0x24c6a34e3394d2 0x294e14c8a529c6b 0x22da71bcd970f6d 0x327245bc243031a) (w 0x165c4294c9d88d2 0xe398b2a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222655533957124),(30,8117522257817988202537),(31,193141617416327579002919297028),(36,846773498580009104),(40,1824000733125787664),(43,12550865040),(45,128104446951526),(46,11678236816),(57,128451320029296518781566984),(60,66497856851801424912351377),(64,72845197015620544632070284),(72,129660319644891343849947155),(100,4169459615996702228553),(107,14056563113100126093320),(133,16711630906),(137,999920078253449373),(155,4543804502870635766708869174321300),(158,96725650673923516201844767),(167,130869688240410236721250326),(169,1008911880453062793),(171,117658147291287),(173,139653010940059),(192,193137990638882247014594314256),(208,10920688689159931633669),(212,76171514163677233965932569),(231,279807698323392388059248328736),(233,27404360062709763976092039114932252269254893764612),(244,1062955627482316973),(246,8892253984817520418956),(247,102815948316796),(269,162730942472230),(277,193137990749621265949394190352),(280,869297544299389085),(281,132503030833310),(282,106114751733918),(287,237708063293524588113074257936),(290,7248166948),(292,9187320814756944642161),(296,2176900465876313210888),(307,104465953972377),(328,1391659019605188633),(331,42208019498031710403140963465357033632),(337,14093884496544566927454),(349,23576414949485369178177552),(352,106115691405456),(353,23891353605),(355,12953575568),(361,140200350539951),(363,17114194070),(367,3501383070082836891460200092045889580944211972),(387,11953868503918762827780),(393,179226167279687),(394,572025878663061589),(395,1441214007527866385),(396,1638599),(397,1753287),(412,999917328266346633),(415,9150575955840374538284),(421,14942340130748496445506),(422,139103053717532),(424,1135028610454421532),(425,1786060),(428,1585320401457225760),(437,8560262144282467025032),(438,626472922410516907989666766913),(439,68726725050409),(443,1139532766213791901),(444,37783433377468488107073609),(449,12953567401),(450,1117014211944939548),(451,9371954918369281933499),(452,1139540462862180509),(455,2576175538828947977813032880816176),(461,7464758664006427611754161473191952),(462,7140240110045289805723028817510416),(472,14647120165776485146642),(496,68627034106740649407997228771019259922),(498,55615273684231053514563669),(526,21104030014091276007129770010742374425),(530,124826092304153396034289690),(533,9408911454712460968123),(534,999920078253678749),(552,2150173130585465956269840052797468),(553,462805123022207994702591139612684259131412),(558,139104865722525),(562,9335047916675745185856),(565,1139523418284466333),(566,208922041376893),(567,1135030266232471708),(568,13577312604388260913200),(577,465523891983550745289209698727642060161028),(579,14462814860124271362078),(580,12913288357382577635358),(581,1013430327178879174),(586,1144037465621479638),(587,1144037465621479582),(588,1144037465621446814),(593,15238798601011868483588),(604,6896781870461943915561599875039257),(609,1603350194404491300),(625,15237560104519016996906),(629,34155733365229987962232852),(643,1139547061341757658),(649,866596112463541223880080810014),(653,2292187135104995256009496572592132),(660,13503521126143666995246),(661,13503584177088541573166),(662,16108085422),(663,17047609518),(665,945892580172138578800318054491),(671,1535780805556273184),(679,4501397412237386596374),(681,563017031214391337),(736,213859440934916),(737,14352044320389790793794),(738,216058464190468),(739,155585324662788),(740,218257487446020),(741,220456510701572),(742,14794766178158820032578),(743,1783468336479453200),(744,3318039),(745,224854557212676),(746,102816686530710),(747,27985281060),(748,4612122914325050720276),(749,3481897),(750,3449173),(751,3547417),(752,15237708729900702588978),(755,3252489),(757,3219725),(759,3350797),(760,1751943139087859728),(761,1765453937969971216),(762,14757800630218742456338),(763,1805986334616305680),(764,15938536379319979958314),(765,1842015131635269648),(766,229256362344498),(767,209465153044530),(768,25389877308238927444983812),(769,3252501),(771,3252503),(773,1121515067961442473),(774,1139529467276009625),(777,3449113),(778,3578961118363648204820),(779,3121433),(780,208915598884977),(781,3186971),(782,3219739),(785,28683330126454147512456834814838538996538088325138),(787,3416349),(788,19126321172),(789,3514653),(790,3547421),(791,237502699552818),(795,3252519),(796,3285287),(798,3350823),(801,3449129),(802,34155733486841473699938324),(803,3547433),(804,1769972930760245291),(807,3481901),(808,3547437),(814,37782510914133223046062088),(815,572025878327214116),(818,3547445),(819,3383611),(820,3137851),(822,3547451),(826,309517956961044677848062902276),(832,3547457),(833,3219821),(835,3252549),(837,3252551),(841,3449161),(842,3481929),(843,3514697),(845,2292174757820739162940198795452420),(846,277332120402588647808542720046),(847,14610298737421724516418),(848,64986884103286065670234272),(849,3481959),(850,15053020595190753755202),(853,3481969),(854,3514711),(856,195720318197833),(857,37783433354953238615048212),(859,725165861937872960),(861,3383639),(863,2892119),(865,14499618272979467206722),(867,92369446019100),(870,2535581007851886648684505523953694),(872,1080956277935153192),(878,3514721),(879,9187437925391700172957),(882,1950094376940470304),(883,3449189),(884,3121509),(887,227056533954630),(889,3449191),(890,218257487716356),(893,120409476784285),(894,17114292378),(895,58337681405925716353327257),(897,869297544030847129),(902,828757450534559880),(903,102815948415129),(906,563017029805293618),(907,97318390276254),(908,1580806353247780880),(909,1724931987959431193),(910,50776581704429685593735172),(911,85838345315541998721253396),(912,292760366205837317),(913,1603420570330300452),(914,13577312604387119996973),(916,3121505),(917,13577312604387119833129),(922,3137845),(923,195720317870121),(937,9187469421996084478036),(953,29058547753),(968,15237839337042702377063),(981,1135026411431264342),(991,114859316620732015485157405),(992,68725651447833),(993,4612194984565083340848),(994,20771479616323562120388180224109690907),(1000,1523770),(1006,120960776314921),(1016,12618036868861838114889),(1026,7969952776390533595172),(1036,136903493492905),(1038,1121513412049305640),(1040,139104865722581),(1042,1139547057851686956),(1044,14610474398148156989503),(1046,10330613577174810304534),(1048,940872212810547541005572390916),(1050,1441214009675620369),(1079,1441214007528112173),(1080,12986944727088997072925),(1081,12987016787980898795549),(1082,1531274456545771593),(1083,1540282755446382662),(1084,8707705472689861009553),(1085,1373640770388738064),(1086,3416373),(1087,208915598770235),(1088,3449141),(1089,32039854985043497655091204),(1090,3416405),(1091,20670013476),(1092,3481957),(1093,2924853),(1094,20737523748),(1095,1121506819946389657),(1096,2629929),(1097,3383655),(1098,2941285),(1099,828759099802067089),(1100,3416445),(1101,3121473),(1102,12550774941),(1103,1607820805260312608),(1104,2924865),(1105,209461327675424),(1106,20670013460),(1107,3514709),(1108,3121461),(1109,4612235516961729503252),(1110,1441205211435089945),(1111,9187455939787927240776),(1112,20669939753),(1113,20670013481),(1114,20669939757),(1115,8892235962171398496401),(1116,169328146489385),(1117,3579091732649453535257),(1118,71333744629234673265148061),(1119,7140254960792178717257078313394245),(1120,193140408490553001469529890820),(1121,227057339088946),(1122,123706736386201),(1123,1711436586065502237),(1124,2793781),(1125,162730942472200),(1126,1328309702240535478280),(1127,3137857),(1128,3449175),(1129,3137879),(1130,12987016787982039982112),(1131,4169428079254438486036),(1132,12987079838376689066016),(1133,37783433354953238614671385),(1134,227056533954598),(1135,12752191511),(1136,132503030800542),(1137,1507391),(1138,3137895),(1139,1507351),(1140,3383679),(1141,12986944728738130567197),(1142,38388006967750139079802921),(1143,38387896287285699708436560),(1144,563012079049842696),(1145,14648101939496175689732),(1146,4686036006804967137321),(1147,69787045924531515629300094734963294256),(1148,4612235510914550038560),(1149,1121523864859771033),(1150,34155733495842075348115481),(1151,4612172457769041264672),(1152,1139534415213011092),(1153,1013428677709635732),(1154,118761551200325),(1155,14362804376),(1156,262470492037476332792386404368),(1157,7464206541237490807727533867794462),(1158,1121515618522562712),(1159,1616854396015837232),(1160,111225861386506744732852297),(1161,38387896215219308503482400),(1162,38387896273767753061204048),(1163,4685968426419525935152),(1164,119310501748822),(1165,116556689047636),(1166,954858789118541908),(1167,119310501748820),(1168,72846340934460285912662152),(1169,3219755),(1170,2629941),(1171,3579051200253343801369),(1172,2318615),(1173,1531271707766587412),(1174,85838345315523856779345932),(1175,31133308234820811571667012),(1176,1121506820483260569),(1177,3416421),(1178,3023205),(1179,37783433354926297895436300),(1180,3023189),(1181,118210788769887),(1182,7248166953),(1183,1607853794636169308),(1184,486439342995816516),(1185,120960776314916),(1186,37386751082516),(1187,4612235510914080219156),(1188,1044931332428603528),(1189,11342651542),(1190,38387453349228756259414057),(1191,12986944727638283100185),(1192,1873550777608962080),(1193,23958347812),(1194,208915598639163),(1195,208915733127213),(1196,292766414593589268),(1197,292760366474330132),(1198,136904768684201),(1199,1121523864859910313),(1200,8892375579808234807432),(1201,21542240276),(1202,187470088273940),(1203,140200283406486),(1204,3136315815190006538245),(1205,106115422945430),(1206,12987070831176964505632),(1207,210565000568940),(1208,12349259839),(1209,1139529467276009620),(1210,12986944727088527310875),(1211,102816686661782),(1212,1121519460839850048),(1213,14093884496543493054526),(1214,1878047779361161236),(1215,16711491734),(1216,120409141239965),(1217,7248240681),(1218,12617998511),(1219,102815948316816),(1220,28714423321188556356075524),(1221,13171484234766650777648),(1222,13577375657532561612880),(1223,12544348970109400285204),(1224,12101528030949210136584),(1225,103366643671197),(1226,208915598639155),(1227,8254947364),(1228,1720444882952634419),(1229,11585127269531094761514),(1230,1531393203801456665),(1231,1477220814650114065),(1232,1540282755446382614),(1233,1324083581831913481),(1234,563017029335269405),(1235,169882936098924),(1236,208915733127276),(1237,13577312604388260847633),(1238,19948382936384840805793796),(1239,115457101755155197662519358),(1240,38387195238940658780151849),(1241,169328146284549),(1242,63478101039937523131317251726358560809),(1243,38084041293694983142096912),(1244,169330495225881),(1245,37783433354953237272592409),(1246,209461327675440),(1247,14429913241),(1248,99136086609449551411879961),(1249,169328750469161),(1250,2629913),(1251,6788694579491320832020),(1252,3514649),(1253,119859250946199),(1254,8892253984817319059613),(1255,1531270608053633049),(1256,118210252054681),(1257,84628386370172851560062996),(1258,7261375016048953841811329164492816),(1259,118210252177561),(1260,16711663769),(1261,1531274456545697812),(1262,1531271707766628372),(1263,4685981958111478079561),(1264,1531277205324767261),(1265,10330613566177009647636),(1266,136901949726870),(1267,1603340846676647972),(1268,118761685827737),(1269,571992890763640852),(1270,3578961118364252184596),(1271,7969822190145161461783),(1272,1441187619047448601),(1273,382851052866928660),(1274,12987016787981905764384),(1275,19647332181198188591710216),(1276,136897654390880),(1277,2398292924906760044552),(1278,237708971168674597677295714320),(1279,4685981960860659482660),(1280,7969957324525483360392),(1281,1144009421564100636),(1282,13208440776058034905161),(1283,162147180449267720),(1284,24181209923199609956630536),(1285,228702781161504),(1286,563017030879117380),(1287,106114751766686),(1288,1612345297286537254),(1289,762594640688454134413639417860),(1290,563017031214563376),(1291,76775977073509290317160557),(1292,4612235508165166907412),(1293,37783433354950489835978772),(1294,1531393204271357972),(1295,12545173129390964637716),(1296,1531291499445788692),(1297,12544348973407935283220),(1298,487303126865525482171872520840531027705860),(1299,12544168821173281562629),(1300,25569361956),(1301,563009333223645220),(1302,37783433282889047305764884),(1303,1228863),(1304,1788098381286285332),(1305,12101501001654192971784),(1306,1139532766214004890),(1307,139102986403949),(1308,225197575232471060),(1309,225197575232454664),(1310,2398292919958219440136),(1311,76776087826066517561778368),(1312,628949711471096375071395545272),(1313,3579051192005463056392),(1314,1844818536304402923528),(1315,1711437685778554909),(1316,1711436584387567645),(1317,292760366809874440),(1318,414377900465602580),(1319,136903560339608),(1320,9187415407943923081369),(1321,8117409660680814141588),(1322,1720444885033271358),(1323,1540284404982276166),(1324,169328750395412),(1325,118761685434463),(1326,1062217843633652317277527416852),(1327,140200685936793),(1328,1540278907021344790),(1329,1441187619047579689),(1330,23891640365),(1331,7969961814928219381896),(1332,17114325136),(1333,68726725247012),(1334,8560262142083442729029),(1335,995415928669397190),(1336,208915598639149),(1337,1531274456680013844),(1338,1603328202158407701),(1339,314470926228473253214418092048),(1340,2150158272584468679683760567369732),(1341,208915733127260),(1342,4685981953162534723631),(1343,314468810017979606455774724112),(1344,17114300603),(1345,945862966101815997614869110846),(1346,92369177583640),(1347,1121518367435964569),(1348,103365905588333),(1349,12752068761),(1350,14429962393),(1351,1148548761964437694),(1352,25568772116),(1353,563017029804916756),(1354,106115624018070),(1355,118210252177567),(1356,124829560836994051875938407),(1357,27203266046670269887692804),(1358,986392784616775837),(1359,104466155413661),(1360,132043682994970715371696767758147099279381),(1361,12550865071),(1362,169882734444594),(1363,549484238475771924),(1364,15975429841075831193626),(1365,46850487745575044143079474),(1366,7121289991998519247008),(1367,169330495414297),(1368,1787965338701570066),(1369,119997251173943606306480153),(1370,14021056788618216644628),(1371,1612358493171146790),(1372,119997251173943605635358724),(1373,314473947325474125028840947728),(1374,210565000568945),(1375,1819512526661320747),(1376,32038969397195177791209476),(1377,279806488991789448601098633246),(1378,2695449),(1379,13134590733973237112868),(1380,169330495340569),(1381,16711688250),(1382,2695465),(1383,136904768356521),(1384,139104932053056),(1385,1531274456545263635),(1386,10920801280799883427865),(1387,10330613552982870097937),(1388,314468810091802611547631894544),(1389,1657439569421631536),(1390,3137865),(1391,195718774595620),(1392,30830486416546751565774864),(1393,14093884496544566927422),(1394,115458024155419724357287960),(1395,124827199257433100461260824),(1396,46734143463449),(1397,1252017190694215701),(1398,119688342123810796544966672),(1399,1540332233939411029),(1400,29319919527919614859804742),(1401,14093884491596093202491),(1402,314468810091802614296880889902),(1403,4685981958109330366512),(1404,123314344747336099095494722),(1405,38387896273766103323918406),(1406,23892369444),(1407,14093884491596093177915),(1408,115460680486561389589545019),(1409,14093884482798926413883),(1410,229253879201817),(1411,4685909891719199416352),(1412,62129789337645),(1413,28412966863725374375903252),(1414,14610330273065281896514),(1415,1008892082800304153),(1416,1441253043412148265),(1417,14093884482798926438459),(1418,486432745120645188),(1419,27984953380),(1420,19931889700),(1421,2271892346101135253292025345753104),(1422,14610393306415957008400),(1423,2398292927106118844436),(1424,2398355970353002627080),(1425,169333045362708),(1426,23891640361),(1427,215425143324316050159313223684),(1428,4685855836428640190489),(1429,119860459208768),(1430,64077754421523010229329968),(1431,1556503),(1432,56826376431345803499569292),(1433,21542354980),(1434,968380035106193552),(1435,210564664672306),(1436,115462746521867953882996756),(1437,62125762781204),(1438,11806488226453558517792),(1439,1657394489444884528),(1440,1531277205727518740),(1441,195720653922340),(1442,208915733127281),(1443,7748752016770159183487358692892704),(1444,119860459012136),(1445,973128469445624129426561712164),(1446,1860053722017972243),(1447,68623869946841310609643316055197745156),(1448,1720444884227678255),(1449,1720444883153936415),(1450,227057338966066),(1451,210015244730447),(1452,1720444884831445023),(1453,3173137234747667398660),(1454,1724930340168450070),(1455,1441205211435089949),(1456,169328146456596),(1457,1441187618846269481),(1458,1441187618846138393),(1459,436896998315409437),(1460,1328599827654942738),(1461,1531270608053706772),(1462,12987016787982040080461),(1463,193520556695584),(1464,111232096385982215399792681),(1465,63140865380785613009205485411976486942),(1466,12986944728738533384224),(1467,11806488200064876781609),(1468,29058621460),(1469,115458024155414773132386328),(1470,10330469437794794242065),(1471,314460346467232061434548584452),(1472,20669866004),(1473,29058547748),(1474,32039854985043497655361540),(1475,1139541012483776624),(1476,119860996178004),(1477,1441214007528112169),(1478,11806488226453558616105),(1479,1117009818126884908),(1480,56494482003042269768621744773675556868),(1481,990910679572783257),(1482,1342133714939117611),(1483,1010261835289819438783794733076),(1484,1333091880732401669),(1485,119686534126683053747322905),(1486,1441187619047464985),(1487,1860034480363323414),(1488,145689720012804),(1489,1612350796187099206),(1490,6936768500367501779093),(1491,56494339979131811298546373183506907152),(1492,14500672116392252841988),(1493,193520556802127),(1494,14020088513050473832525),(1495,94905178124557991190716439),(1496,14093884496544566960190),(1497,55615273738284695477387367),(1498,1441187618107891729),(1499,1441187617638129681),(1500,554629177676250378731163729936),(1501,594245072691046850945888796688),(1502,25502392427),(1503,762594640688512690005223874576),(1504,17614096554156082120668578286475223070),(1505,229253878980613),(1506,309519165112046991588771307545),(1507,1441221704109383721),(1508,20937633061322780924492008588056928279),(1509,1441205211434975257),(1510,11806353092075116109849),(1511,1333126515751460900),(1512,1720497661725876286),(1513,1531270607113715731),(1514,309521886043776919736875819033),(1515,1715922041267961924),(1516,37783433354953238614933524),(1517,34155954825249611298766895),(1518,99136086636484344456749124),(1519,1531274456545771545),(1520,37783433354953238749290521),(1521,29319956398876568391630864),(1522,68725584339012),(1523,215510050996295),(1524,28683330126454147512456834814838538996538088325143),(1525,195721458720809),(1526,169882935853115),(1527,563003285439995929),(1528,309521885637894514068442071081),(1529,563017031214317609),(1530,4612235519711716933712),(1531,14093884496544365551703),(1532,68727664943140),(1533,68727664386089),(1534,4686036011753440862270),(1535,4686036006805437251632),(1536,1121514518205628585),(1537,3911101602428973842436),(1538,169328146358297),(1539,990910679573168328),(1540,196268530106393),(1541,1121518367436087494),(1542,3166831055063889969479783024677033544958214148),(1543,193138595101828086974625497104),(1544,3136239260595223003161),(1545,2941249),(1546,38388006895683748948852761),(1547,176480005865580),(1548,34155733486834876093431840),(1549,8855446054062535483441),(1550,792346913925993517147199242249),(1551,1441205211435089951),(1552,959377234703098004),(1553,118761551626388),(1554,89464679944441726964629529),(1555,4058747610963085148228),(1556,314473646385435442063679873072),(1557,10330613546385800347668),(1558,1148541614467752134),(1559,29319919496391667547873300),(1560,27984691220),(1561,46733807919129),(1562,229253879054361),(1563,176477320921113),(1564,23891312681),(1565,4685968447312595968073),(1566,119695462630055500400820240),(1567,12654930345463244161065),(1568,10884151003526627581968),(1569,10331032466363766743060),(1570,4169459615997910188102),(1571,11806353092076257017881),(1572,120960776314901),(1573,208915598811243),(1574,169327206834201),(1575,3578997151557035933713),(1576,1657386792661680173),(1577,9408960992110882373816),(1578,13577312605487772540976),(1579,195721459277865),(1580,1720444884026638427),(1581,1139531116745236628),(1582,101166412267569),(1583,11806425167262682259481),(1584,1724940784052453417),(1585,68727060594729),(1586,8855446078255549882480),(1587,4612172460518827106333),(1588,519972560441794387891579454375608294162448),(1589,118761551593565),(1590,118761685844121),(1591,1121513418694000809),(1592,13577312601638340780073),(1593,1612358493171146822),(1594,1787945546351304722),(1595,2576128490155799620174094575067152),(1596,193138595286318047909350981648),(1597,1032479776197312552461947666457),(1598,1788098381286244377),(1599,118761551200349),(1600,114859317030633802570874930),(1601,292753768934744072),(1602,1121518367436087496),(1603,51177853896877520671843859036563963908),(1604,37783101313557162728202281),(1605,262472608284899501994368417808),(1606,4612122918174885339206),(1607,1441205211434917905),(1608,37782510914156315542044713),(1609,1481734860644696132),(1610,980563363679120083354257047618),(1611,208915598630941),(1612,208915598680155),(1613,65289853441461269392728214),(1614,9335025395927688126617),(1615,139654620651631),(1616,10330847735215691055112),(1617,20771337599839837449968851084057493520),(1618,25703579716),(1619,120960776314949),(1620,118781573940590636859768898),(1621,69827377856553),(1622,136904835653801),(1623,208915598762029),(1624,1121517267924459668),(1625,1072079650509799203138420473860),(1626,1121523864994226360),(1627,2435177405305369804804),(1628,1585320401456734217),(1629,1657386792527208457),(1630,195720318058537),(1631,169328146358291),(1632,14648484878508160753693),(1633,196819493986351),(1634,118211795796121),(1635,119696643086575925438324768),(1636,1139534415280119844),(1637,7969822189595405746312),(1638,7969754636151153696904),(1639,11342651455),(1640,3099395317541934088196),(1641,1603402428120211492),(1642,195721459277892),(1643,208927879831597),(1644,23891681325),(1645,12987016787982040137801),(1646,132503701921949),(1647,4605648401083009060496868769450559214023229458),(1648,12987079838376621506589),(1649,169327542345747),(1650,114860497212369227316109332),(1651,9335065929424987324616),(1652,13245334262555582586950),(1653,4612235510914549547037),(1654,116558433329173),(1655,127555698237585),(1656,4612100396325705908244),(1657,28253716516),(1658,139100973129901),(1659,14094141217117429514334),(1660,1261048029985841157),(1661,1715941284600668198),(1662,1121512868400726100),(1663,1121512862964678720),(1664,136896714637376),(1665,136902150701168),(1666,38388006967742994066366513),(1667,14093884496543492849695),(1668,195721459277860),(1669,238048227131412),(1670,1860038328989687830),(1671,123315045777661242748026946),(1672,1121512863769985088),(1673,1121513962476322880),(1674,136904298070080),(1675,136897654292544),(1676,136897520074816),(1677,1121528261563613296),(1678,69827377897508),(1679,864785694039261233),(1680,7822284272946888998961),(1681,1121490873671974956),(1682,75262716595423384055980081),(1683,554661822510672064261955313729),(1684,1121512863770214484),(1685,1121528257067319408),(1686,1139547609955696736),(1687,1121519460839981152),(1688,17114292408),(1689,572025879736991792),(1690,14093884496543895527471),(1691,314473646385412920766337007666),(1692,6788973845004851929136),(1693,16711688379),(1694,1711437685778685997),(1695,66497856833787026402918545),(1696,37783101291036415141134358),(1697,1148535565274251415),(1698,196271215050844),(1699,972894627433521260),(1700,1121523864859771032),(1701,9334917296339873693740),(1702,139104127500461),(1703,1720444885033402462),(1704,1507487),(1705,7248166957),(1706,115465033918153988346789950),(1707,3911115110478741282834),(1708,119697676230361337695944770),(1709,12986944728737324990481),(1710,12986944727637813633041),(1711,67402300466009932905021520),(1712,628948803854358431068067528902),(1713,9372067508911399936200),(1714,4237604392511310442481519437218821960135507984),(1715,14362804249),(1716,572019281995890733),(1717,68725986992153),(1718,9372080965826292391961),(1719,12101573072442572193860),(1720,25389877308238927444983817),(1721,118761550553109),(1722,1135044007711178792),(1723,534845713204154156849660764196),(1724,7969822186296534376471),(1725,980545228758610014862758510622),(1726,16644784332),(1727,14648101939497920659485),(1728,12953542825),(1729,1441255247401459760),(1730,7248240676),(1731,1121528812662235320),(1732,7707630123940124130314299134689296),(1733,524924359167910882125646471193),(1734,25994783020972103023345680),(1735,208915598680141),(1736,76473302838226913200767149),(1737,563000534915981332),(1738,15385971716742235586580),(1739,11611119674),(1740,1652863947285708816),(1741,1720444884831944751),(1742,980486294067751773994257760301),(1743,1787965339372724261),(1744,10330460425648139870228),(1745,2576145826152753955805151369764905),(1746,4686035980413936468013),(1747,7121298999746992775321),(1748,53175367128014906097874907505738645533),(1749,229256563752980),(1750,76775644991608310876930088),(1751,12101501001654193168401),(1752,136347898478688),(1753,136897654161472),(1754,123706601881644),(1755,292760366474305561),(1756,968391031631978653),(1757,517282369415833395092158159492293052317712),(1758,5152148033124517443714205163487252),(1759,12987503176741796053024),(1760,37782916796572980434305056),(1761,11544100901),(1762,572025879736934448),(1763,58033125323457012657889344),(1764,76775644991600613758001216),(1765,9372081028506306920484),(1766,7969957324525482868805),(1767,17614096554156082120668578286475255838),(1768,11806425167262682292249),(1769,14648101949944287879204),(1770,14093884498192760496190),(1771,68010268680586249578479773),(1772,9372081028503219535908),(1773,4685981960860659482665),(1774,138555110064237),(1775,131952670539813),(1776,16644374565),(1777,136905372311721),(1778,136349643087893),(1779,1769961387230142468),(1780,16711868569),(1781,12617998399),(1782,1139540462862295213),(1783,16711663785),(1784,62129789476909),(1785,1441221704109482016),(1786,169327810912276),(1787,13208440770559939756095),(1788,1711436586065731629),(1789,118761550749732),(1790,1540314091997552710),(1791,139100973129885),(1792,12953551035),(1793,1711436585461579853),(1794,51177569943143069548394864584169750532),(1795,12544200348022960922697),(1796,27985322029),(1797,1121512863904530516),(1798,20771662128294900128022951273590685721),(1799,9408960992110882259113),(1800,169882936098929),(1801,9372067513853228417064),(1802,9150503899350143819933),(1803,140204713115760),(1804,940872213290194412119412326404),(1805,14020660539480905588858),(1806,11401222881014149259386),(1807,17114292374),(1808,792358098851170328440436432937),(1809,4685909879624168611860),(1810,175931927306288),(1811,1121515068900843673),(1812,1121520016703168665),(1813,111225344864155832655814697),(1814,65289410679056260041703569),(1815,905319193217540233),(1816,136903627686041),(1817,140199075192976),(1818,972894625889878037),(1819,136349978411052),(1820,140204443566176)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296215 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294271dc18d00b9 0x223c17b820d15b6 0x11743bf4a518976 0x1edc2858d7c88bb) (w 0x2b6e063896a8a17 0x6260ca818900b9 0x1e020caca290add 0xb7a71ec7b9053e)) (q (w 0x29c6174e3f810a 0x39060d687b0985f 0x390e195899f0051 0x2fa2722c271137d) (w 0x141c2bc4baf975e 0x221c4928b7697d3 0x392604d82de9c8f 0xac46f988a505c6))) (q (q (w 0x1a0439386670496 0x10fc2b887330cca 0x11fc52a4e4b8ab2 0x17142e485f3163a) (w 0x94c12d80870152 0x1ccc332872711d2 0x39362ac843f0ae2 0x392c727c2990fa1)) (q (w 0x39340cf81a50f6e 0x1a0436e8bc71aba 0x15642b887330e62 0x392e3fe882b087e) (w 0x1f44723c19f1c8d 0x21a4152829d0f6e 0x2862725ce4b1ca3 0x29c2ac89a50a9a)))) (q (q (q (w 0x2c7e10c8b1e9ca7 0x394c434829b0f6e 0x29c22089eb0fa2 0x392e725877f02ee) (w 0x389200fc01f0de9 0x15642b887330d02 0x2a45bf4e558432 0x22e412d82e3010e)) (q (w 0x67c10c865b0cee 0x12642168506810f 0x11a42de89930af2 0x395e1d28c2e96ff) (w 0x15646754e59907e 0x1bd41ca8b1c9cb7 0x1b7445c84ad1332 0x19fc05288e910fa))) (q (q (w 0xbac4ad86770cf2 0x39760bb8219033e 0x89472fc821067d 0xcfa730c86905d6) (w 0x1b7425488d5085e 0x2c4a19fce610cfe 0x3942731cb5f119e 0x3432728c83f062a)) (q (w 0x5fc1318087016a 0x11ec17182eb0556 0x3a41324d0d8432 0x399605482de81d3) (w 0x37cc17188a50136 0x1d0434086650cda 0x2bac4524e679626 0x20f42fb89a10c12))))) (q (q (q (q (w 0x2e3409e817f104e 0x19b43568bc71be6 0x1d0439f86810cca 0x92c2b2847b1626) (w 0x39a6492888695d7 0x2c5c39c4e6b971a 0x2f1c4488bce962f 0xc543c9469d8d3a)) (q (w 0x11ec72b48918f2a 0x39be404876f1cdb 0x21344208e6d0f01 0x39ce0bb8e5a9ce3) (w 0x27ce0d382fd13e5 0x39d62ee86d913e9 0x268273bc3151025 0x39e623d8b0311a6))) (q (q (w 0x229216fc2df05c5 0x24cc61c4aa19542 0x8647124e7b85fa 0xb8c0d28e489c4b) (w 0x16f2724c887114a 0x360a73ec5790a12 0x69471f4d838432 0x221c452828505c6)) (q (w 0x92c2b282b11be6 0x1f1e40b87f30f8e 0x35fc1294e3f8f26 0x39fe12680bc9aff) (w 0x1aec1798d550fe9 0x374c45c4e8191d2 0x206c3d785cf033e 0x2b861be8ae09ba7)))) (q (q (q (w 0x21da6e9c7f51ba5 0xad460f487788f6 0x3a165588d7e9d07 0x3a1e0b281730b9d) (w 0x2ac2744c2231639 0x5d46ad4e8b8106 0x15c07280789d1b 0x1e6138826501d2)) (q (w 0x39622080a714e5 0xbaa074c8910f3d 0x5dc67548918432 0x1dd473d876e99d7) (w 0x3a461528e7c9d1f 0x1ddc3d781771121 0x1dec188876e9d27 0xac403682e29d2b))) (q (q (w 0x37cc5b1813d047e 0x8fa74bc5650496 0x1ec2033c1c300ce 0x92c4614e99913a) (w 0x22743d64e9b8aca 0x3a7e44e87b89d3b 0xbd43fa847b07b1 0x31d458e4ea185e6)) (q (w 0x2d64037818098eb 0x3a8e6cd84a9094a 0x1e9a752c89d0f5d 0x3a9e752889d1362) (w 0x3a72754c89d0f65 0x11fc2f94e9d8816 0x9344cc80a90b8a 0x23a443e88b904b6)))))) (q (q (q (q (q (w 0x19dc33c852700be 0xb34531894d00ba 0x8640cf82690556 0x31c4c9889d0f6e) (w 0x20fc42e87fd1056 0x1ce2755c3ff07e6 0x24ec2c24ead9cf6 0xc640638ead1277)) (q (w 0xff440883f3107e 0x1f44158856507fe 0x204441f8e4b1d56 0x3aae1ff83f307fa) (w 0x26644bd847f1ba5 0x23a443e88b90a96 0x253433b86790a4e 0x3a9c0ec821905c6))) (q (q (w 0xb3402e805f0556 0x374e14e89930512 0x23a443e89991171 0x34340438ea78cf2) (w 0x208c4238ea908f6 0x17c1558dd30ff2 0x264c14482cd00ba 0xecc20a8275053a)) (q (w 0x2bcc2d088489a1b 0x2cda6e9c8091d5a 0x92c2b28b13074a 0x16845754dd39ba6) (w 0x42c6e983b3108e 0xecc06684151a1a 0x261c45b85bc95d7 0xb8c7538676916f)))) (q (q (q (w 0x374e6f58d0d8432 0x11ec20988b70f6e 0x92c73348b79232 0x22dc3e885650562) (w 0x246441587fd1ca2 0x3aac1d98aeb0826 0x212c2058836916f 0xa745bf841495d7)) (q (w 0x399c6e98e9c9ccf 0x2bac23d891f053a 0x388405681329ba7 0x46c2b58415070a) (w 0x102c71f4e9d923e 0xa140b180fd1d3a 0x1a04332866d1be6 0xac41258b130e82))) (q (q (w 0x2bac6e987d10aca 0x1df245bceab116e 0x221450e4dd38b42 0x392c1444a1d90fa) (w 0x11ec48c4e3f9022 0xb9425482ab1c7e 0x1f4450e86790dae 0x5dc22080a713d6)) (q (w 0xaac67a4e3f8efe 0x287433c82e51d26 0x1ddc0bb8441014e 0x21dc74786bc9c97) (w 0xe94617877b0622 0x1f42747c3b308f6 0x392c0bb80a713d6 0x104c7378e8f0eee))))) (q (q (q (q (w 0x1dd271fce3f07fe 0xcfa725c77f0816 0xcfe2b587b70536 0x37ca72ec47b1cb9) (w 0x2c1c3e848cf919e 0x11ec72e833f160f 0x20fc40883f31096 0x5dc48f882b0ffa)) (q (w 0x201c4ef8d28867f 0xffc2058aeb1076 0x38fc48f8e4b067e 0x36b219fc56b116e) (w 0x1e741ff84130b42 0x239c530433f867e 0x239e33b86bb116f 0xaac44e87bb14c6))) (q (q (w 0x2184188829d0512 0x1af445b4e3f8f42 0x1e0c22080a7143a 0x22de43083111c7e) (w 0x69404d82f90a35 0x36bc6b78e2b08fa 0xf6452b8253114a 0x1aec43e86930d56)) (q (w 0x19dc33c867b0cfa 0xbe61258311074a 0xe4c1d282fd125d 0x29340548de68a37) (w 0xabc2f9851b093e 0x2d8c17182eb106a 0x1684433822505f2 0x92c1d288331002)))) (q (q (q (w 0x205442188b70fa2 0xffc209840b109e 0x21ac3d0886104ea 0xea451142f9867e) (w 0x173c0d28ab11752 0x3a0c6ae8e4d0be6 0x1a042ee86dd1a6a 0x1ccc396873111d2)) (q (w 0x29ec408833f8e4e 0x156418a843f1232 0x1ff442e879d10d2 0xcfc53d451b9056) (w 0x21344238559087e 0xcfe40d87f51012 0x22de1ff84131362 0x39da497c31510bd))) (q (q (w 0xffc19f892f116e 0xffc074851b0826 0x27ea28dc3b30a36 0x10cc484817f004a) (w 0x343472a82b50886 0x22743db8219033e 0x11ec3fe882b01da 0x1e7461d85270a46)) (q (w 0x3b642e83f31096 0x22743db88e31a19 0x212c23d879d01da 0x7c64a40ed87e6) (w 0x191c44c88b90386 0x67c36286bd0cca 0x22043968c94803f 0xeb405e82530c0e))))))) (q (q (q (q (q (q (w 0x7c1ec83df0a9a 0x8640cf8d0d056a 0xf7a00fc47b0ab2 0x221c4528c951d16) (w 0x1cfc33288990d5a 0x1f4458987410e72 0x148c739877f01da 0x212c61d847b0622)) (q (w 0x21a440883f30ab2 0x1ff442e879d107e 0x1292076c91f1056 0x5fc36e8909071a) (w 0x23e4646873102da 0x22de2ac847b14f6 0x1a04332866d0f8d 0x22743e88b130e82))) (q (q (w 0x1dd4291801f0f5a 0x11ec1888e731876 0x210440b87f3100e 0x102c57587931076) (w 0x247c06680ed07fe 0x238c531401f8a36 0x152c4a340ed91ce 0x210a28dc0a716ce)) (q (w 0x104c20588151922 0x200441987a110da 0x7e17c801f10d6 0x1ec217cc2fd187d) (w 0x15ac3cb80ed03de 0x1de405389f28f8f 0x20e41d282750f8e 0xffc42283110816)))) (q (q (q (w 0x1e5c42884131016 0x239e55288868f8f 0x15944f9c24b034e 0xe943cb87c70fa2) (w 0x102c41c83ff108a 0x113472947c790aa 0x1de40768e989447 0x3a5a076c7971446)) (q (w 0x1c9c39986670d02 0x3b44f987d09753 0xc443e388570ab2 0x21144058839074a) (w 0x9d41ff84130816 0x215442c88510f2e 0x26c43ef401f803e 0x104c20587e10fb2))) (q (q (w 0x1e243f187e507fe 0x7e00f87e90fda 0x1052076cea50eed 0x2b6220ac3b31c8a) (w 0x1f1e2c18d350a46 0x24ea20ac415003d 0x252c00f493b8a92 0x27ce47081cc9363)) (q (w 0x38fe01a8de789a6 0x394e2b0856318ed 0x218c4d782a316da 0x1ff4415805f1c7e) (w 0x261402e4b6d88f6 0x1f4414e8b6d1cab 0x234436a873b1626 0x39644d0877f0d76))))) (q (q (q (q (w 0x30c42e891908f6 0x9c420a89b1016a 0x38ea20ac3b3003e 0xaac4e84b6d830a) (w 0x24ec70387c69c77 0x1b746ae8e3b14aa 0xc6440888e90bba 0x1c9c3968731018e)) (q (w 0xc5453d884b1232 0x21744348559087e 0x105600f84150ffa 0x3c6017818d01e1) (w 0x17564bb85d500b9 0x175249dc3111aa9 0x3c613880ad01e2 0x148c484817f1ab5))) (q (q (w 0x43449480bc8bab 0xf7c52b808b0286 0x1cfc33686ad050a 0xac4589824b0e82) (w 0x46c07887d10aca 0x3c623d801f019a 0x242455d852317ed 0x6ac2e449298566)) (q (w 0x3fc116811d04b2 0x242434f8659029e 0xb9c2b085270696 0x1a042c289990b0e) (w 0xad449440ff8cca 0x3a34254835901fe 0x1b1435d86d519c2 0x11ec4ef831107be)))) (q (q (q (w 0x6cc26540ff82ee 0xd640a7c34b0c76 0x1b0435d86a30daa 0x35542b085630a4e) (w 0x1ff441585850b0e 0x25c40bb847b0622 0x133232cc271036e 0x1b0c2fb852303ee)) (q (w 0x24a605e86050c12 0x13c61d8523029d 0x20ac0db80cd1252 0x31d20a7c3110ffa) (w 0xeb40a782e7056a 0x295c1ec8e8d06b2 0x1ab436e86a307be 0x1d0439f873d0d02))) (q (q (w 0xc4441580cd0cb2 0x392c0a7c17708f6 0x2044188801f01e2 0xfcc575885d123e) (w 0x1cec07f40f1907e 0xc4423d83df11a2 0x10cc15a85d481ff 0x29546a78d3506ca)) (q (w 0x21a42ac89a914f6 0x1f4407f877f1cce 0x226436a873b1626 0xf7c35e86bb11a2) (w 0xc4423d80f1016a 0x247c1f9881115d6 0x20ac3fe885d107e 0x3c600f81b7082a)))))) (q (q (q (q (q (w 0x1aec1ec854919ed 0x3c607887e8882b 0x2954409893b1099 0x10522eac8e90d76) (w 0x3c442a441591d2 0x1966693884881e3 0xc4439f86ad10ed 0x39b43bd49299626)) (q (w 0x278249dc83b108e 0x21244b8c4411cea 0xffc57588090eee 0x277c41e49e18826) (w 0x8ec32c4aeb900e 0x73410488e100ba 0x154467bc26118eb 0x30c20983ff04e2))) (q (q (w 0xe345dd4d4f81d6 0xb9c217816d15e2 0x203c14e831100f2 0x73410688e11506) (w 0x15842b185270aa2 0xaac4bd89af0b0e 0x1a041d280eb0826 0x2a8c02e805f0d8a)) (q (w 0x234439d8b130fa2 0x9c405a847b1342 0x1e613882610186 0x20f4541c4d113e5) (w 0x353c03c880713be 0x102c209801f04e2 0x26c407580c301e2 0x16841b6885a80f3)))) (q (q (q (w 0x234439d8b130fa2 0xe94497847b07b6 0x7c03c883b108e 0x2d4078840b07fe) (w 0x13444f040799362 0x33dc1ff877702ee 0x30c20983ff04e2 0x277c3be436d81d6)) (q (w 0x11ec1d28e6f185e 0x2bae2688aeb13c3 0xc544f085a11ce1 0x1fcc07f877493c3) (w 0xdb44f08807102e 0x102c20983ff036e 0x7c03c893b016a 0x26c4078840b07fe))) (q (q (w 0x1f845418dc880f3 0x26c406180eb00f2 0x104c1ff801f04e2 0x2814429407981e2) (w 0x31cc429436d89a2 0x1a8c1b681cd11c2 0x30c0758a610d82 0x102c41c8271016a)) (q (w 0x2114209880b0622 0xbf44be41cd87fe 0x24ee1d2836d0de2 0x1e442881cd04c9) (w 0x1e600f827101e2 0x21aa078c7170389 0x1c0429541cd80f2 0xbf46b7497d8d86))))) (q (q (q (q (w 0x72c4d8c4d110ce 0x3ac53086c10d2a 0x210c138894b016a 0x104c40a83110816) (w 0x1b06220878281d7 0x391442780eb0399 0x7c03c885910c2 0x1e67348df2803f)) (q (w 0xb343ce87d1034e 0x6140c6805d04d2 0x7c06380f302c6 0x3ac19d89e881d7) (w 0x27a2075c01f18da 0x14242dc41cd861e 0x39ac3db88630a8e 0xb343ce87d11c8e))) (q (q (w 0xcdc13482090416 0x31c00f83e91c5e 0x1a046f987d08677 0xd1c1c584ad0dc2) (w 0x11cc24b834f061a 0x17413482cd07ce 0x3cc0b18185031a 0x7c63680c70766)) (q (w 0x131c4728586861b 0x7942a38ddf0a3a 0x125c21381310266 0xce46e1847302b6) (w 0x9a415582090416 0xfa4717833b066e 0x31b418680ef018e 0x5841f340ef803e)))) (q (q (q (w 0x3ac0e680ef04d2 0xb92075c01f018e 0x110450e8679145e 0x3ac3bf8177014e) (w 0x11dc5ba40eb818e 0x3ae075884a81df 0x79c35d80870f6d 0x1f4408831110ee)) (q (w 0x634079803100ea 0xb3c166805d00be 0x1e7472887fd1056 0x2a8444340758766) (w 0x19946f98bc71d06 0x1f658987410d02 0x1f43e8807504d1 0x7c41587fd0f3a))) (q (q (w 0x39643bf407581d6 0x3ac23d83b300ea 0x1f44710828880eb 0x2c4c434879d0efe) (w 0x1b5439d88eb062a 0x1b1435d88d10d02 0x1d405a825d07b6 0x1d6075847b074a)) (q (w 0xb92075ca5b0b09 0x1a04332866d1c92 0x11fc2e7415b8496 0x152c4cc86f51a6a) (w 0x49412a825b001a 0x17c474862710fa 0xb9402e86770cf2 0x5dc15582cf059a)))))))) (q (q (q (q (q (q (q (w 0x736220826902c3 0x389203ac0750fd1 0x67c12d88810cf6 0x796049889d0f6e) (w 0x24c0f281cd0efd 0x1ff4415807501c6 0x1d0407541cd8f3a 0xac403e815b1096)) (q (w 0x1e740e687d10aca 0x38c00f882b0ffa 0x35c203ac7e900ea 0x22e40e1825b049a) (w 0x1a7a075c219033e 0x1c425641cd86b2 0x82e44c8a468413 0xccc24b815501e5))) (q (q (w 0xf9c1e583cd084e 0x31c079c3e90632 0x97614e8b7e82ab 0x15ac44888251cc1) (w 0xf2417b8c38861b 0x11ec2548333885e 0xd84668433982ee 0x212c19c883e8677)) (q (w 0x19e433f89330dba 0x9743bf8177061a 0x20fc3ce801f04bb 0x2fec5c7433980ea) (w 0x20fc3bf85590f3a 0x19940d38da8868f 0x5dc52387330d02 0xce443483470b73)))) (q (q (q (w 0x1ff4415801f01e6 0x3ce03a883f0f3a 0x1ccc332864701d5 0x1ff444e87b712ae) (w 0x29ea075c77f0f3a 0x1ce449988990666 0x21a42dc80ea8667 0x33407980c70672)) (q (w 0x1d43ce87fd1056 0x19e443e8b8081e7 0xc36049830d0673 0x96c12a822318f1) (w 0x34d474182eb068f 0x1ccc47486810cca 0x21a42ac8a470e4e 0x2b43bf8177061a))) (q (q (w 0x1ff441580f30126 0x3ce03a883f0f3a 0x20fc2b583850795 0x2c4c0aa884a904b) (w 0x20945af867711d2 0x20963e882b1107e 0x55442583331625 0x20fc00f882510d2)) (q (w 0x296c42548778fa2 0x19dc4748b130b0a 0x38c056877f16be 0x1f442b282b110ee) (w 0x7c3ce883f01e6 0x11a41c4407580ea 0x1d603a87e881c7 0x3d44bb807b00b9))))) (q (q (q (q (w 0x5fc043407b81ee 0x22743db40879122 0x1aec340808701e7 0x21e05a89a10d8a) (w 0xa744c9847b00f6 0x1ff43ce877f1096 0x7c03a89bf1056 0x11ec72c407b907e)) (q (w 0x1d44df807b1096 0x1f44df884a80f7 0x1ff43ce883f0fa2 0x1ee03a807b1056) (w 0x20fc43483151095 0x1ee03a807b137e 0x7921c4c89d0f09 0x20ac72c877f010e))) (q (q (w 0x20fc23d879d0ffa 0x1ec03a89bf1096 0x266c2918abe810f 0x199c2c18d3500a2) (w 0x196c3a0816d02fe 0x56c1258e4713d6 0x1ff44158093114a 0x20fc15885650f3a)) (q (w 0x1ee043807b0fa2 0x972043cb790e81 0x26fc3ce807b0766 0x3aa0adc01f00ea) (w 0x3ae08d83b3019a 0x20ac07585b90efd 0x56c434879d0ffa 0x3a0c1a340eb80f6)))) (q (q (q (w 0x19e433282eb178e 0x111c5238dab0e66 0x1dfc0bb830d10d2 0x2b441587fd0f3a) (w 0x3ae03d80eb0126 0xecc412833310d1 0x7c0aa884b1626 0x398c42541558fa2)) (q (w 0x554056877f137e 0x3ac3ce87d10562 0x242203ac07500f6 0x36aa03dc35910e2) (w 0x1d43f440eb888e 0xb9474482ea80eb 0x32fa0aacbc71d0e 0x5540adce85049a))) (q (q (w 0x97644e87ca83cb 0x79203ac07510a9 0x199434087f91046 0x205c3f981e4861b) (w 0x291a199c6650d02 0x210419983478e66 0x217c1868346904b 0x67c4b18a62868f)) (q (w 0x1a0433281e490e3 0x21724bbc73310ef 0x5241ed407580ea 0x119622c846493c3) (w 0x19941e6809304b5 0x1e9c4ef87b49543 0xa746c14af18f5e 0x2dd65788b770216)))))) (q (q (q (q (q (w 0x8640cf86430385 0x2dd457880170cf6 0x168444e8e2d01f6 0xa24166805d031a) (w 0xb3613a829d1326 0x1ebc3da83e50f59 0xb340498871113a 0xa7414482ab0b42)) (q (w 0x89457b42cd84ea 0x1fec413807c96eb 0x42c5ba8d291092 0x58467a87ae96ef) (w 0x5dc0538441163e 0x1ddc41b881b0fea 0x30bc1f2877c82c3 0x394a5bcc47b074a))) (q (q (w 0x26bc5fb839906b6 0x1c4c3a0853d0a82 0x1dd428e82250666 0x2de43f988171a52) (w 0xb342d0856b02c2 0x9d42d0856b16ee 0x23dc4688aee82c3 0x1dec14e82890556)) (q (w 0x89423d810b185e 0x216c423807d074a 0x5843fc88231076 0x7c13a85a11bd2) (w 0xf943ca407d80ea 0x1e6c3c987991bd2 0x1d403e82750b42 0x204c0d38d7680fb)))) (q (q (q (w 0x58619f892f062a 0x1eb444e88250ee9 0x584420855917f6 0x196c44342cd84ea) (w 0x20dc23d81a70baa 0x42c15881611076 0x1f46f48275059a 0x34e20b0c01f00ea)) (q (w 0x28fc0b042cd844a 0xd120b0c07500fa 0x5842ab43338746 0x3a400f807504ea) (w 0x1f603e80751bd2 0x168413a84db11f5 0x245c5998b8a81d3 0x58614d82890556))) (q (q (w 0x89428e8b090f5e 0x16844238849034e 0x264c7168e54867f 0x26ba1d1c0ad053a) (w 0x26622eac8e318c2 0x56c129819b1052 0x5c43e80fb1996 0x27ec3a086790126)) (q (w 0x5dc18682eb12b6 0x1fe441181a70ef6 0x11ec13a82250baa 0x21f44cc8252861b) (w 0xb9433b867911d2 0x20960bb88e30bab 0x11ec1868ddf0efa 0x168419f83a304ea))))) (q (q (q (q (w 0x2122074c27501d2 0x221a186c84716ea 0x1a043328b8d1bbe 0xac41868b030e82) (w 0x3a62d080e90216 0xcfe47488e3135d 0x1d403e8de901d1 0x36fc2bc40e9803e)) (q (w 0x373229cc4e50a72 0x263425d88298716 0xb3c1738e2f0a72 0xa6c4c282890556) (w 0x1c1c0bb8cd90f0a 0x1d9433b86d50dc6 0x11ec3cd83a3067e 0x7c6f48dad0f2a))) (q (q (w 0x1e6403a82750b42 0x75c0d78b42859f 0x6cc31a89230b8a 0x33641d684c903fa) (w 0x24cc2fe86a30506 0x1d0439c873d0cda 0x1594158824b1606 0x1e6428e82cf0216)) (q (w 0x1e6c6f487950f16 0x1d403e85a101d2 0x16e45fd80ec81d3 0x213440d87f50ab2) (w 0x2d72076c319198a 0x1ecc3d38dd50622 0x17546bc847b0f72 0x9d4471847b1a1a)))) (q (q (q (w 0xb3e05686df034e 0x148c2938dfb116d 0x1db43b78e951876 0x69c3c0877b0ee2) (w 0x11ec16781a7104a 0x2952076c27501da 0x196c0bf88e90f8e 0x69c27e888700f2)) (q (w 0x213442387f5127a 0xb3e12582b10aca 0xb3c58187730e81 0x3b408582b10496) (w 0x2e4a076c319198a 0x149c45b8765085e 0x30ec1888e730a46 0x1e543cc878d08f6))) (q (q (w 0x3b43c7878b0f3e 0x16ec6c38319198a 0x9d400f807d01d2 0xf943f0407d80ea) (w 0x15ac68c87e5137e 0x1f403a87df04ea 0x37244f487e081d3 0x296c15140ed8632)) (q (w 0xc3c63986f30e76 0xa6c2328578859f 0x336427287a30747 0x69c19f86e3097a) (w 0x962232c7e50f12 0x130417b83cd0126 0x1d0439c86651266 0x1ef42b2824b0546))))))) (q (q (q (q (q (q (w 0x1e243f281a708ca 0x11ec13a856b1a32 0x1d40748de90fc2 0x1f82074c07d003e) (w 0x1f7c03a8de9062a 0x119603e80e90fd6 0x14e63f58bfb0f45 0x59c47482bb14a9)) (q (w 0x291c72d872702ea 0x1f6c1408cdd0ed6 0x1f8461d852708f6 0x361c3ec8319198a) (w 0x59e13a87e50fd6 0x15644aa87291d45 0x2aa0bac47b18fe 0xb0c6ac83ad0c06))) (q (q (w 0x24cc44c85fd14b2 0x5d43a087390cca 0x1564066811b015a 0x1052055c24b0766) (w 0x1c9c0bac6bb1bfa 0x1ef4055876b1492 0x11ec188853902ce 0x1f640d38cc50fc2)) (q (w 0x16ec6c387e50632 0x3a43f5855908ca 0x1f43ed87d70f12 0x1f603a8275003e) (w 0x1ec2055c54b0489 0x69c58487cb02c2 0x894428851d16ea 0x1f8c03a856b1a5e)))) (q (q (q (w 0x230a074c07d0f2e 0x196c27e84510756 0x221c4c18955177a 0x33743e5824b1752) (w 0x1fdc40f80cd0236 0x128a0b0c1a70ab2 0x13f434f865b1806 0xb0c64b87bf177a)) (q (w 0x21dc3768733097a 0x35dc3d881610ef2 0x7c2dd81a717f6 0x1fdc40f807504ea) (w 0x3a442b87e30ab2 0x27a4422807d0f2e 0x214400f880b0632 0x92c473407d80fa))) (q (q (w 0x7c520807c82c3 0x1d6074807504ea 0x1a041758063047d 0x369439982b50566) (w 0x8644ab84ff126e 0x19ec74b407d8ab2 0x221c32d88810cce 0x59e57887b281d3)) (q (w 0x204441f89290fa1 0x3fc05a814e8577 0x1ff442e88110efe 0x21e20a7c1b71056) (w 0x23843db805d0a12 0xa7443181ad1326 0xaec4ef8d771546 0x2174408884b107e))))) (q (q (q (q (w 0xc644f4860d04e2 0x212a15dc075003e 0xc644f482bb029e 0x218a0a7c075003e) (w 0xa741f289931c7e 0x2cdc58942bb84e2 0xaec3e885650496 0x2174425883f074a)) (q (w 0x53c00f8e450c1a 0x391403a42bb80ea 0x5dc47182e4882b 0xcce269833288cb) (w 0x1b8c3868cd90f6d 0x1741998863067e 0x6bc2e243339546 0x7d403882590be6))) (q (q (w 0xeb42568101023a 0x1b7417382851336 0x1a04332866d0bfa 0x244c3a087390e7e) (w 0x1594158824b1626 0x1ff441583330fa2 0x252c061817708f6 0xc6c42e884b0efe)) (q (w 0x53c01a82bb082a 0x40600f807504e2 0x4761ef8311100d 0x20420a7c51d1be1) (w 0x266412c42bb91aa 0x40608087e885cf 0x37741888e3f1021 0x226435689a907be)))) (q (q (q (w 0x1f4458987390e7e 0x9c40c6805d1546 0x252c06180b508f6 0x234c6ea433390d2) (w 0x2a2c18882ab07be 0xccc07d80351022 0x20fc056847b04e2 0x21a44a580b5062a)) (q (w 0xccc739877e8667 0x2174722884b08f6 0x40403a801f10d2 0x1f2a080c8550fd2) (w 0x6346f9805d1546 0x9c466580fb02c6 0x31d426886588667 0x9c4423826101e2))) (q (q (w 0x268408e433f8186 0x211c0788658823b 0x20ec356811c882b 0x11ec5898e790e7e) (w 0xac454184150947 0xb9a284caa30216 0x59c332873b035a 0x1b144688a830556)) (q (w 0x9c408e826101e2 0x216a08ec47b0126 0xc5454182db0492 0xcfc08e883b04c2) (w 0x142402e818d01f6 0x39144a580c3016a 0x7c03a810104e2 0x1d413881010c16)))))) (q (q (q (q (q (w 0x18342dd411d803e 0x40408e88fb09a2 0x47600f807504e2 0x59e2688237159d) (w 0xe4c5798add065d 0x20dc404884905fa 0xac40b384a3108e 0x30c02e8aa30216)) (q (w 0x9c4080894b016a 0x308a11bc0751c8a 0xd411b8035015a 0x7c08e8017005e) (w 0x32b42ab411d80ea 0x20ec72b877a846f 0x1d2173c47b15d6 0x5dc4b8433f9296))) (q (q (w 0x1ddc41b88091092 0x2a0c2ab82e70947 0x474713833f0186 0x1d41388101003e) (w 0xb9c26a836a85cf 0x40400f8e270636 0x9c420a42e780ea 0x1fec41380fe867f)) (q (w 0x349a07fc77d101e 0x3fe0db80ff01e2 0xaac3708d1f0dc9 0x5dc13084ad01e2) (w 0x207402d877b0726 0x30c19f847b01fe 0x3914268894b016a 0x6dc17388fb18de)))) (q (q (q (w 0x47403a82710202 0x2bac73c883a80b7 0xaac08585570946 0x1741308aa302ce) (w 0x9c44a580b50186 0xc644f4802f023a 0x40403a805b006a 0x38461140ff803e)) (q (w 0x16c01a80ff04ca 0x16e03a8271003e 0x3fe4a580c313e5 0x1de208ec4d112c1) (w 0x24c3408333014e 0x155c1b6893b0df2 0x389c422827110a2 0x59c305880a82cf))) (q (q (w 0x1f2a0b3c2711072 0x1bcc39d8af30e1e 0x202c429836d1a4e 0x59c47d8c6f09a2) (w 0x389c422827110a2 0x7c03a810100b6 0x52c04189ac82cf 0x221453083d9077e)) (q (w 0x6bc34786910d76 0xe9417e8d770656 0x1f2a173c311019a 0x1bcc39d8af300ae) (w 0x23ec268836d10a6 0xd440582e71072 0x21140b38017005e 0x16c3fb88511c4e))))) (q (q (q (q (w 0x7c03a810104e2 0x6b408e87a280b7 0x1f9407687d91aee 0x389c3f087df04e2) (w 0x3b20b3c2710c16 0x9c447d8c6f09a2 0x27a417387e081db 0x5c01a83190fb2)) (q (w 0x1f5c07687df02ce 0x7c080805b0fca 0x277202dc07504e2 0x2d8c60740758126) (w 0xe2c1a0881481db 0xf74257830f063e 0x3dc07d80b502c6 0x6b412d410185ee))) (q (q (w 0xcce02d886a82cf 0xbe618882f914c1 0x219c65e84e71585 0xd1435a84cf1112) (w 0x12bc080838b0776 0x3ec0b183a51002 0x2d44d0847508fa 0x13142a0410181ee)) (q (w 0x133c43382250436 0xbdc50083430716 0x191c44286ab0776 0x40437086d70db6) (w 0x2d442783a507ba 0x20a4257410181ee 0x1aec44286d50776 0x7cc40a81010d7a)))) (q (q (q (w 0x58c0c6805d05f2 0x3dc07d8ccb016a 0x1eea080c84f074a 0x22943ea889d1bea) (w 0x24c1de86b90cca 0x40642783a50202 0x1f542bc84e51305 0x336217cc987054a)) (q (w 0x1eec448833f9142 0xbe60b1818d05f2 0xaa1a2c89d0f75 0x2f0c4658b4b0bca) (w 0x1b1435e86471266 0x256c0bf849f1342 0x3ec07c8093016a 0x136c18e81a705f2))) (q (q (w 0x155c2d08867044a 0x10bc21f843110da 0x37a4427831b0202 0x21644198801019a) (w 0xae13a87a110c2 0x2d9c52683a70911 0x17ec4db86d30496 0x23ac1118213029a)) (q (w 0x19e436b82eb05ca 0x11040538177143a 0x7c01581018f06 0x1fb419988591066) (w 0xae02d88430f42 0x218440082e71029 0x261c3dd436d84ea 0x24cc4438cd90faa))))))))) (q (q (q (q (q (q (q (q (w 0x69c465864110fa 0x10562678867044a 0x155a251c55f02c1 0x5c1b68031082a) (w 0x1fb400f833304ea 0x213c080805b0f42 0x210c19988331bd2 0x16c3d088590fda)) (q (w 0x18f44d1402b8056 0x147c50883bb15f2 0x309c449888509ce 0xe4c3478691162a) (w 0x4742ab88671362 0x35dc17e81ad0f76 0x20cc40082e70622 0xe9442c886104ea))) (q (q (w 0xac1998e27109e 0x40602d8843003e 0x6dc0808e130aad 0x16c199802b04ea) (w 0x27a44274101803e 0xd440a831905ce 0x9d44008101002e 0x210c199802b10c2)) (q (w 0xf7a015c05b003e 0x2fec3dd41018292 0x94c3ea854b19ba 0x322a1b6c1a7110e) (w 0x13f427683df1b5e 0x198c44686bb0d2e 0x2d4400836d0cb6 0x332c02e81f301ee)))) (q (q (q (w 0x69c05680fb031a 0x183443685bb04ea 0x7c02d88590622 0x11a417c44158056) (w 0x20546c38a4110ce 0x1fb413a80fb082a 0xac056801f00b6 0x84c27e897c85f3)) (q (w 0x223452b84c7177a 0x224c2ed872d0386 0x198444081a70d76 0x16ec298836d0cb6) (w 0x2054188860d10da 0x21643f688331002 0x26fc42782f9002e 0x218400f82750056))) (q (q (w 0xdb602d87a10666 0xdb4520833d1939 0x7c4df884f05f2 0xac13a88fb0f42) (w 0xbe602d88610666 0x235443984dd1915 0x36bc62a854318e2 0x19fc34986ab0dba)) (q (w 0xe4c175867b0cfa 0xcf61888177044a 0x94c393854d173d 0x2f3c645436d8f7e) (w 0x176c27e84ed07be 0x198444686bb0dde 0x66c02f836d0cb6 0x3dc07d8ccb016a))))) (q (q (q (q (w 0xb0c606419b834e 0x18ac44484fd05ca 0x198c330888d0cf2 0x96c6d582230426) (w 0x10560d3895b163e 0x13f42768c8b07bd 0xdb432d888d0d76 0x3d41118213016a)) (q (w 0x66c00b815313f6 0x69c22384150126 0xcf443385a110da 0xc644f4884f0622) (w 0x7c4198801102a 0x21640bb886104ea 0x54e02d87ed0f06 0x12f426084f319a1))) (q (q (w 0x19e400280991266 0x69c17589fb12b6 0xc746c38867044a 0xbe43c1817702a6) (w 0x21643f687a10766 0x16c199802b04ea 0x66e65485f282a7 0x308a17cc0b5173d)) (q (w 0x54c199827118de 0x336219ec01f0056 0x3c43dd8d25113e 0x9946a882ab01c2) (w 0x1e0c0bb833d04c2 0x219c2dd856b0c1a 0x9c419988fb09a2 0x21643f6802b02a6)))) (q (q (q (w 0x82200fc01f00b6 0x228c53d402b80da 0x88c0b982e880b7 0x1ae03584ae82a7) (w 0x2932104c3b90981 0x2ae472643338752 0x1a045e386650b9e 0x156421f85710e66)) (q (w 0x217c2ac8bf2867b 0x10561c58a6c86db 0x2b4a0acc159022d 0xea405f44c58136) (w 0x2d1c17440bf874a 0x16142b18a768a13 0x2aec2c145278b0e 0x324c19345e594ee))) (q (q (w 0x147446e460385fa 0x5dc223805a8c17 0xa240ac828e8c1b 0xa3e23d8cda82b3) (w 0x13d4110898b158d 0x1b6e28e8b088cb3 0x1b7e1c0837f0b0d 0x1b9644387351625)) (q (w 0x26ca386c09b17a5 0x1c425747298152 0xcca39ac17f05d2 0x23241e143338136) (w 0xf0e05483050e52 0xb7e2b282df1be5 0x1c9627a83930e49 0x1dce3f08c010fb1)))))) (q (q (q (q (q (w 0xb7e340866d05bd 0x17123e3c4d10b75 0x774020481d8356 0x48409180a506ba) (w 0x17c431085e9021e 0x331c0388d7f0bee 0x33046bf41dd895e 0x301a1aec5f30b9e)) (q (w 0x57c24b834f08b2 0x8dc6008c0b07d2 0x11663e38cb4846f 0x95409e80a7047d) (w 0x1a04332866d05ca 0x2bdc3a08229042e 0xd723e3c56515e6 0x19a44cd482582ca))) (q (q (w 0x227e30f810e9053 0x1d32450c56b03dd 0xbd417887f3139e 0x158c23b8584916f) (w 0x234e23f89989193 0x17da46ec4dd0d3d 0x16142c1847f0a4a 0x115436585cd0ac2)) (q (w 0x93419945259192 0x181c2fbc0c10667 0x278c2548cc708f6 0x1b5c74188ad05d6) (w 0x5f450e86790c22 0x1d7c42a883f0146 0xa7473e48c9803e 0x19ec36c850891c3)))) (q (q (q (w 0x1426307861311d2 0x278c45680b5145d 0x198c44089c90cf6 0x239e42a80a304b6) (w 0x239c0d688e10f6d 0x232421784410efe 0x20fc0be8b290fa2 0x232600f875f10aa)) (q (w 0x21543af8d6b10d1 0x232641f88c9003e 0x245a470c87d1b29 0x21f412986f515da) (w 0x239e110886f0cf2 0x23a4129854b15c9 0x21bc33c887d0cee 0x1d1c2d0875d035a))) (q (q (w 0x244e50e867891ef 0x2322494c56b0491 0x1d7247bc01f11ee 0x228447b492f8b42) (w 0x14641b186a49143 0x160c1e085d308ee 0x152c2a6824d1332 0x49412d8255001a)) (q (w 0x23a4313887d110a 0x11045af86770cf2 0x22843a18ced02ee 0x1d4446485a10eba) (w 0xb7a2e9c01f0e9a 0x1d045bd42df8496 0x1d44054809b05be 0x23a45bd42df8e9a))))) (q (q (q (q (w 0xb7e16f88a50cb6 0x24ba450cced1c45 0x7c2e9874905be 0xa2408542df9192) (w 0x23de15582b10ba7 0x1d3a49bc2731801 0x1684600875d0c8a 0x2c7c3ab874504e6)) (q (w 0x33b40bb8e6d0882 0xa6c14e87470e86 0xb7c158810b11ee 0x29da16fc8c9003e) (w 0xe44257464588fe 0x10b45c3493b887a 0x21ee43d822c927b 0x278c23f801516b5))) (q (q (w 0x16144e789b9116e 0x21f4442861312f6 0x152c2a6824d11d2 0x185433b86790cf6) (w 0x25860be80a305ca 0x174a4b8c2df003e 0x25c4155817d1652 0x1d922e9c8c905be)) (q (w 0x278c56b80b513ca 0x39b422085f692fb 0x284c309897c8bef 0x1d9c6e881ab0cf6) (w 0x26e445b84410ee2 0x28c43e8885143a 0x25f630385f6916f 0x278c5b78b1d0ece)))) (q (q (q (w 0x184436b88351ba2 0x5f405188b70cf2 0x22de15982b50556 0x26e422081ad0ecd) (w 0x260e051887d143a 0x2c7430385f71ba5 0x278c06e8b6f00d2 0x19e430886d705d6)) (q (w 0xa6c14e88b71306 0x42c4b882b50ba6 0xb7c051817d1652 0x42a16fc8c9003e) (w 0x2d44bf45d3913a 0x22de26a895c8bef 0x245a4b8c89d0ef1 0x2b242a6899908a6))) (q (q (w 0x19e4474887d110a 0x28c110886f0cee 0x114c4b887b088a7 0x2142229c11b0ad6) (w 0x21f4564854b15c6 0xb9433b867911d2 0x23a45804971961e 0x114c3e58aaf0cb6)) (q (w 0x7c16f875912e2 0x2b246cf89b888a7 0x260e05a89e492ff 0x34b446488f708a5) (w 0x21ba229c2df1192 0x2abc15888810cf6 0x268e0d68db69317 0x262c085829d0ef2))))))) (q (q (q (q (q (q (w 0x25c24d6c7b10442 0xa6c15287cb0562 0x1d642298d2f135a 0x23242b5801f05be) (w 0x253428e883a85bf 0x73a229c7ad1a42 0x158c66f84fb0722 0x20ec28e8ae3135e)) (q (w 0x205c3f985c90b96 0x73e47487ad1a42 0x93c4cc847f11cd 0x205c3f98095039e) (w 0x374433b88e902fa 0x2b8c41d41cf8f5a 0x73c4e344fb8a96 0x9cc690817d0e42))) (q (q (w 0x9cc551891d00be 0x23244c984530f26 0x7c16f87551072 0x73c596810a839f) (w 0x23dc16f8d211192 0x13cc53c41cf9192 0x114e2b184c1097a 0x23a41ac85250951)) (q (w 0x149633f86dd0cee 0x20ea0e7c89d039d 0x37cc33b88e915e6 0x23240e788e78216) (w 0x20e400f875502fa 0x13ec12a41cf85be 0x19e443e867711d2 0x1dd404e877516be)))) (q (q (q (w 0x13ee41c87551bd6 0x1dd427d88a10215 0x20e400f88c9039e 0x268c3ba41cf85be) (w 0xa6c14e87ad1a42 0x5f446481cf11ce 0xb7c41c801f0eaa 0x23242b582df1a52)) (q (w 0x29ec5738726839f 0x1d643b08559087e 0x15645fe885089f7 0x7c27d896110ae) (w 0x69419e44fb839e 0x1d1441a833d9c9a 0x29ec39986811bde 0x1d343ac8761087e))) (q (q (w 0x284a450c01f0ea2 0x19ec43e861315ae 0x8945e587210cf2 0x37bc3cf48e782fa) (w 0x1ffc41788e711ef 0xacc45080a31ad6 0x73c27d82ab056a 0x312c65148e79192)) (q (w 0x5e43968a7b175a 0x28c4dc895b1102 0x10dc5c2491d8ab2 0x253643e8dab04aa) (w 0x220421b872d14f5 0x19e45db8a131212 0x28c27b84e9129a 0x19945db8a1292e3))))) (q (q (q (q (w 0x25c44d487330d02 0x306c4b8c91d034a 0x1fdc40f85310f2e 0x239c45088571bde) (w 0x13ec15582b50566 0xcf227dc1cf1192 0x1d443a28bc70e6a 0x1b7439986810e9a)) (q (w 0x23a452a847f0e62 0x228621f8a7b0e4e 0x17c4329881d0459 0x1cd40fd8e4d0be6) (w 0x22840db82e3098a 0x1d4452a858308fe 0x1c9c47485590e9a 0x1cb42ee87330d02))) (q (q (w 0x10fc53d87310dba 0x1d14647833c8ca7 0x1ccc340874d0ea2 0xacc6f7843f14f6) (w 0x1d8432982ab056a 0x174a19ec01f0eb2 0x2c7c3dc817d1652 0x194e6b580a302fa)) (q (w 0x18440aa897d1059 0x1e042208a1d0cf2 0x35ac41780a30ca6 0x258415588f7056a) (w 0x13ec19e801f1ad6 0x1b0a329c8c9039e 0x17cc1b284dd086e 0x2edc4d48a7b02d2)))) (q (q (q (w 0x1cb42c182e5178e 0x196c44088e90cf6 0x90c43c47358ab2 0x113402d4243930e) (w 0x20763bc8b0f00b7 0x1cd443cc1a71371 0x2ee2450c7f7103e 0x5a41b284dd086e)) (q (w 0x26a453d81fb02f2 0x1cb42c182e505c6 0x196c44088e90cf6 0x6b44dc48e78ab2) (w 0x6bc4a648f791ce 0x36ac2c184490a46 0x156433b867911d2 0x26a4272824292c3))) (q (q (w 0x21ec69a87391132 0xb94171817902d2 0x23dc3d8885112c2 0x239c55789b90216) (w 0x207c051881d1142 0x90e2ac88530fee 0xacc15a8bbd1771 0x29ec21b89a906ca)) (q (w 0x35240ec8810e5a 0x1e5c034827311be 0x20740bc8bb712b6 0x198c44089c90cf6) (w 0x207615580a31372 0xa644e68a9d06a5 0x3546d586109143 0x22843bc8b0f089a)))))) (q (q (q (q (q (w 0x2d4051811d002e 0x1e5c720827304c6 0xac4085881d034e 0x215c42982430556) (w 0x232427d833d0ca6 0x25430a4243839e 0x6bc19ec6750dea 0xd9434f8c7d0d3e)) (q (w 0x160c4d48a7b09ba 0x11dc474887d1132 0x13ee60a86770cf2 0x156440b87f3115a) (w 0x226463e8c948c2b 0x26ec33c84e910fa 0x1cb46c446539796 0x2c7463e881d9102))) (q (q (w 0x205c3f986530452 0x194e15982b50ab2 0x226464a88f31561 0x26ec33c84e910fa) (w 0x237e11281a51796 0x194c46f8def0f25 0xaac2ac88170fe6 0x1d5441c88410c2a)) (q (w 0x90c46481cf003e 0x160424e80728ca7 0x110c65784dd0086 0x23a444c8a7b192a) (w 0x19dc33c867d1376 0x2845db82230042 0x31f412d85ed163a 0x230a021c55902fa)))) (q (q (q (w 0x362c4204073849a 0x1b5465c80da91bf 0xf6c36286bb0bbe 0x17454b883708f6) (w 0x94c58e854d00be 0x5f440b87f318fa 0x239e15587551072 0x17c09b811100b9)) (q (w 0x205c3d6887b0532 0x23ce6578dce826f 0x10cc47980b1026d 0x29ec3ba842f0886) (w 0x19ec3968bcb148e 0x98c05a88e71102 0x237c3c982731546 0xad415588170fe6))) (q (q (w 0x1854158810b0566 0x2c63aa88391082 0xa644e68a9d1711 0x27406b8a46826f) (w 0x47400b81370eea 0x35e1398263016a 0x1e4c06b81ad0f59 0x194c41e80b111be)) (q (w 0x185415582b10216 0x1d5441c884102fa 0x7c46481cf0486 0x35e57187e48163) (w 0x1f9209bc3bd0a92 0x73e32d88e915fe 0x90e2c186450b09 0x1ef21dec3050de9))))) (q (q (q (q (w 0x15ac06b85650492 0x4dc220876b11d2 0x196c33188e9114e 0x1ef414e87228c2b) (w 0x1f5c56b82430aca 0x2d0433088891392 0x11043b5843d085e 0x196c47488a7026e)) (q (w 0x1d2c05189b90cc6 0x26e2121c7e3003e 0x1d2c05187e90c2a 0x90c3c487e3003e) (w 0x35e2a580d68487 0x1fa42b582431a31 0x1fa2121c0b10fbe 0x24a43b546158162))) (q (q (w 0x35c56446458882 0x1ce409b86b90cca 0x1e2432280a3143a 0x1ef40e78aae81af) (w 0x1f7c30a81a701ae 0x2c43f182430e96 0x15ac68c40d7803e 0x2c406b81378c2a)) (q (w 0x29740b585f281af 0x1f8444483fb1696 0x287c53986630cc2 0x28c3eb87db1682) (w 0x14cc34f41cf8fd2 0x95c5a186f5097a 0x1ae435a86651112 0xc141818b71039e)))) (q (q (q (w 0x1f6c5748c330fb2 0x1c2436b86410fae 0x23843088ad70e72 0x1f7c3a587e30146) (w 0x90e49487e8839f 0x14ce53989db0ee5 0x95c3318273114e 0x28c12187bd0496)) (q (w 0x1f82121c74b0fd2 0xe4c23d87d9126e 0x5c4322c4af0952 0x73c3c482430ed6) (w 0x1fa405188e10dae 0x7c3f187df0e96 0x15e20e7c0b101ae 0x12f427284f51a96))) (q (q (w 0x1dac4dc86611112 0x1d2c0e7842f0882 0x7c05887e30fbe 0x2c468c8614839f) (w 0x2caa0e7c1cf0ad6 0x14c42de42438a1a 0x92612487888c2b 0x1912329c56b034e)) (q (w 0x2874322c7890dae 0x1dac0b88441034e 0x1d2c3ef80a30ca6 0x5ec5a746538fc6) (w 0x14cc35788850c8a 0x159405187d70fb6 0x9cc15c82b70496 0x1602299c1af0f12)))))))) (q (q (q (q (q (w 0x310c0bd849f14ee 0x28c3eb86110e72 0x14cc61a8431087a 0x1594155874b0fbe) (w 0x69c3c482730496 0x185432987bd0572 0x35c00f80b10fc6 0x80c26440d7839e)) (q (w 0x80e0d38788839f 0x35e05880d7026d 0x17ec56c86a90739 0x5ec035865c826f) (w 0x28c21f88e10dae 0x1d2c6b587ea80d7 0x1f7c06b801f0fc6 0x1446040b18162))) (q (q (w 0xdde1bb8be881af 0xfa1cec2890fa1 0xe243b240038006 0xe261c98926807f) (w 0x1f4424fc89d0efd 0x185644e87808a67 0x3632322c6dd16dd 0x9cc4714653964e)) (q (w 0xb741d980b08cbb 0x5e42f946a98af6 0x1dce10c8da48e47 0x23264ab84ff1451) (w 0x237e0d184f513fd 0x1fc2473c4370ae1 0xbcc26348f3874a 0xd426980fe91ef)))) (q (q (q (w 0x2486269892081ff 0x231a2bec57d098d 0x1df417e844d17ae 0x136e2d684da924f) (w 0x3d407d80c31c5d 0x155a494c40f118a 0x121473f44db89b6 0x1aec0ba88c314c2)) (q (w 0x15f40ba497d874a 0x18e40d941759126 0x25f42658d350c12 0x15f6188889311d2) (w 0x2482304c22118a1 0xbe413246398636 0x21dc39988c685f3 0x3a5c08549218ab2))) (q (q (w 0x220444e86670cf6 0x209c049825b0cb6 0x128c2e9497d8efa 0x31c6e545d3874a) (w 0x6444be80f50ba6 0x24845fd877d0f6a 0x209c3fd8ddf0822 0x126c2bd82cd0eba)) (q (w 0x96a166c5590d52 0x13c4515888d0772 0x216c0d38c6306da 0x19ec58842cd859a) (w 0xdb60d3825b1102 0x2a8c49443b98126 0x372c6bb88130ba7 0x39ac08583b9137e))))) (q (q (q (w 0x219442f8411034e 0x15ec35482cd0ec2 0x24a662081b2859b 0x224c4748ab715c6) (w 0x26a411482170e4e 0x1e642ac86d11b8a 0xb343c7879f0f36 0x21c64718870859b)) (q (w 0x2e2c17582b5047d 0x1f1a4bec225178e 0xdb23e3c24b0562 0x16a1b6c2cd0146) (w 0x10dc5dd405b82de 0xacc15a8bb70ae2 0x19ec39684ed09fa 0x96c440888d0e6a))) (q (q (w 0x15643fd88271bbe 0xdb443289998146 0x312c4a642cd859a 0x1b445d9436d9132) (w 0x2b8a4d6c79b0ab2 0x1ccc4748665190e 0x6bc11482170e4e 0x1b446ec8bff1352)) (q (w 0x15643c7878b0af6 0x1e643cd851d0f3e 0x185e30b80d89363 0x28c58282ff06d9) (w 0x17fc7c10892 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,222655533957124),(1,193141617416327579002919297033),(15,139653010686105),(21,1585320401456996369),(30,8117522257817988202537),(31,842265492248133660),(33,3434487644787266821545400537344974377244131353),(36,846773498580009104),(40,1824000733125787664),(43,12550865040),(45,38388006841624610300207129),(46,11678236816),(51,402910274752487364963871791188223075778584),(53,4612122914322903146513),(57,227057339088915),(58,1531305792761405513),(60,571992890763673632),(61,3925075450783760361638786427114228350368063504),(62,21104029971994059935705842645777743896),(64,72845197015620544632070284),(67,25703178260),(72,129660319644891343849947155),(85,8255275044),(88,1144037464883069055),(95,10256772556582583205911),(100,4169459615996702228553),(107,193140408490553001469865492489),(113,1139540462392418461),(114,1531277205459083293),(116,2576103727727756761803853113032728),(117,1878069770600030228),(118,53170702022773452153584752933015273488),(119,12987079838376621940768),(120,828757450534666376),(121,136351992487980),(127,1085478023464296601),(128,12617996332615760076831),(133,16711630906),(137,999920078253449373),(142,9187564017384233967752),(155,32154452271064085514196671703074592149764732862480),(158,96725650673923516201844767),(167,572019281995767853),(169,11806208975237504278545),(170,119695462630055500400893981),(171,117658147291287),(172,119859385426076),(173,1788098381286285341),(176,67075712704548),(179,20669898772),(186,124828379849054366957494342),(192,193137990638882247014594314256),(196,106114550341785),(202,68727664902180),(205,2535563673064669874981210394181648),(208,10920688689159931633669),(212,76171514163677233965932569),(230,8032705744873831707122461506551840),(231,1612349146650894383),(233,27404360062709763976092039114932252269254893764612),(238,17678206733878131266680124374205208095802883797174337753292818),(242,792374717116578014163299016733),(244,1062955627482316973),(246,8892253984817520418956),(247,102815948316796),(257,105564391079973),(260,1603332600339136533),(261,1878070871991263261),(269,162730942472230),(277,193137990749621265949394190352),(280,869297544299389085),(281,132503030833310),(282,106114751733918),(283,5152358512251300075353120095797417),(287,237708063293524588113074257936),(289,9335119974268373672000),(290,7248166948),(292,616552174903250295986323980328),(296,2176900465876313210888),(302,1008901434823671866),(307,104465953972377),(327,106390158108042179981795401),(328,1391659019605188633),(331,42208019498031710403140963465357033632),(337,14093884496544566927454),(349,106394622611929981703143456),(352,106115691405456),(353,23891353605),(355,12953575568),(358,5111783786802123401583044776697897),(359,534855084076568316182245810279),(361,140200350539951),(363,17114194070),(367,628950012780160018648576729153),(371,4381456082568430852912420980539400),(380,1860087807012913222),(383,1032479775865217115940117299225),(387,11953868503918762827780),(390,72543444955345734209069097),(393,179226167279687),(394,572025878663061589),(395,1441214007527866385),(396,1638599),(397,1753287),(409,6174711827),(412,21542281236),(413,4021768550024430632964),(414,4426868081204670781001608940098176547245203460),(415,21542871085),(418,1144017120226426924),(419,76167012568136852900749341),(421,14942340130748496445506),(422,139103053717532),(424,1135028610454421532),(425,1786060),(428,1585320401457225760),(430,93090166099664811329822736),(437,8560262144282467025032),(438,8458074323887858613783090182651908),(439,68726725050409),(443,626472622171549089711965823133),(444,37783433377468488107073609),(449,12953567401),(450,1117014211944939548),(451,9371954918369281933499),(452,4169401056556356968473),(455,2576175538828947977813032880816176),(461,7464758664006427611754161473191952),(462,12752224314),(465,76473265913200372505485376),(472,14647120165776485146642),(476,828744252636274729),(478,1787975785941319731),(481,50583239540741),(496,68627034106740649407997228771019259922),(498,55615273684231053514563669),(522,8560262138227098968133),(526,21104030014091276007129770010742374425),(530,124826092304153396034289690),(533,9408911454712460968123),(534,999920078253678749),(552,2150173130585465956269840052797468),(553,484583194484865645248995371119973111201796),(556,5152356036371221500087869749264553),(558,139104865722396),(562,1441253042338406429),(565,1139523418284466333),(566,208922041376893),(567,1135030266232471708),(568,13577312604388260913200),(577,465523891983550745289209698727642060161028),(579,14462814860124271362078),(580,12913288357382577635358),(581,1013430327178879174),(586,1144037465621479638),(587,1144037465621479582),(588,1144037465621446814),(591,136351992619036),(593,68724980146212),(604,6896781870461943915561599875039257),(609,1603350194404491300),(610,186923151433747),(621,9187491977384194146472),(625,15237560104519016996906),(629,34155733365229987962232852),(637,53337849506411298800272081868105957401),(643,1139547061341757658),(644,695760689642557540473227427872),(645,1117025214645616684),(649,866596112463541223880080810014),(653,563003285574426653),(658,3579442488411562412111790124953515732490223632),(659,7748194939520539322846665674833936),(660,13503521126143666995246),(661,13503584177088541573166),(662,16108085422),(663,17047609518),(665,136351052152860),(668,9298023798844256944169),(671,1535780805556273184),(679,4501397412237386596374),(681,563017031214391337),(702,562177044973461502872969387059675406860312),(732,314474552489369214344921161757),(736,213859440934916),(737,14352044320389790793794),(738,216058464190468),(739,155585324662788),(740,218257487446020),(741,220456510701572),(742,14794766178158820032578),(743,1783468336479453200),(744,3318039),(745,8301940159511086178452),(746,4685896368825487884320),(747,27985281060),(748,4612122914325050720276),(749,3481897),(750,3449173),(751,3547417),(752,15237708729900702588978),(754,519972560441762195708086559304481128038416),(755,3252489),(757,3219725),(759,3350797),(760,1751943139087859728),(761,1765453937969971216),(762,14757800630218742456338),(763,16711491607),(764,15938536379319979958314),(765,1842015131635269648),(766,229256362344498),(767,209465153044530),(768,25389877308238927444983812),(769,3394583760616230035526),(771,3252503),(772,1657386792661819437),(773,1860056472676524070),(774,4686035998006323953693),(777,3449113),(778,1135009922045411356),(779,1715889051892105236),(780,208915598884977),(781,3186971),(782,3219739),(785,28683330126454147512456834814838538996538088325138),(787,3416349),(788,19126321172),(789,3514653),(790,3547421),(791,237502699552818),(795,3252519),(796,72846082639509757820739720),(798,3350823),(801,3449129),(802,235851754364960),(803,3547433),(804,1769972930760245291),(807,3481901),(808,3547437),(809,1582191371073769806079466642997252),(812,34155733455309678701813796),(814,16711491647),(815,572025878327214116),(818,3547445),(819,3383611),(820,3137851),(822,3547451),(826,309517956961044677848062902276),(832,3547457),(833,3219821),(835,3252549),(837,3252551),(841,3449161),(842,3481929),(843,3514697),(845,2292174757820739162940198795452420),(846,172882053839387668386208027966777283911716),(847,14610298737421724516418),(848,64986884103286065670234272),(849,3481959),(850,15053020595190753755202),(852,123153825833025),(853,3481969),(854,3514711),(856,195720318197833),(857,37783433354953238615048212),(859,725165861937872960),(861,3383639),(863,2892119),(864,9371648620262064889941),(865,14499618272979467206722),(867,92369446019100),(870,2535581007851886648684505523953694),(872,1080956277935153192),(877,572019281995628589),(878,3514721),(879,210015244378174),(882,4685909891719199416356),(883,3449189),(884,3121509),(887,227056533954630),(889,3449191),(890,218257487716356),(893,120409476784285),(894,17114292378),(895,58337681405925716353327257),(897,869297544030847129),(902,186922681532435),(903,102815948415129),(906,563017029805293618),(907,97318390276254),(908,1580806353247780880),(909,1724931987959431193),(910,50776581704429685593735172),(911,85838345315541998721253396),(912,292760366205837317),(913,118477608307068424572616729),(914,13577312598339336282157),(916,169330495340549),(917,13577312604387119833129),(922,51344007512722741726054617411370688537),(923,195720317870121),(937,9187469421996084478036),(953,4686035980413936443433),(968,15237839337042702377063),(981,1135026411431264342),(991,114859316620732015485157405),(992,68725651447833),(993,4612194984565083340848),(994,20771479616323562120388180224109690907),(995,2576145825246022652571135240527896),(1000,1523770),(1006,120960776314921),(1016,12618036868861838114889),(1026,7969952776390533595172),(1036,136903493492905),(1038,6267579042080855530214044293382160),(1040,139104865722581),(1042,762594640688539711603189456912),(1044,14130777951703012884522),(1046,10330613577174810304534),(1048,940872212810547541005572390916),(1050,1441214009675620369),(1079,1441214007528112173),(1080,828698068584308756),(1081,12987016787980898795549),(1082,1531274456545771593),(1083,130870905797595389569081373),(1084,169330495266841),(1085,277322144661395775844646109200),(1086,3416373),(1087,208915598770235),(1088,3449141),(1089,32039854985043497655091204),(1090,3416405),(1091,20670013476),(1092,3481957),(1093,2924853),(1094,20737523748),(1095,1121506819946389657),(1096,1441187617906696224),(1097,3383655),(1098,2941285),(1099,828759099802067089),(1100,3416445),(1101,3121473),(1102,12550774941),(1103,14610226662232278917138),(1104,8892186430273152688285),(1105,209461327675424),(1106,20670013460),(1107,3514709),(1108,3121461),(1109,4612235516961729503252),(1110,1441205211435089945),(1111,9187455939787927240776),(1112,20669939753),(1113,20670013481),(1114,20669939757),(1115,136903694819497),(1116,169328146489385),(1117,3579091732649453535257),(1118,71333744629234673265148061),(1119,7140254960792178717257078313394245),(1120,193140408490553001469529890820),(1121,227057339088946),(1122,123706736386201),(1123,1711436586065502237),(1124,69827377340452),(1125,162730942472200),(1126,1328309702240535478280),(1127,1724948480633823264),(1128,3449175),(1129,14093884482797248602143),(1130,12987016787982039982112),(1131,4169428079254438486036),(1132,12987079838376689066016),(1133,37783433354953238614671385),(1134,119687751809974494458118210),(1135,4685981958108189401129),(1136,1878051627852922900),(1137,1507391),(1138,3137895),(1139,1711436586065551445),(1140,3383679),(1141,12986944728738130567197),(1142,38388006967750139079802921),(1143,38387896287285699708436560),(1144,563012079049842696),(1145,12618036868861838139465),(1146,4686036006804967137321),(1147,196819964190787),(1148,4612235510914550038560),(1149,1121523864859771033),(1150,34155733495842075348115481),(1151,4612172457769041264672),(1152,1139534415213011092),(1153,1013428677709635732),(1154,118761551200325),(1155,14362804376),(1156,262470492037476332792386404368),(1157,7464206541237490807727533867794462),(1158,1121515618522562712),(1159,1616854396015837232),(1160,111225861386506744732852297),(1161,176477790969876),(1162,38387896273767753061204048),(1163,4685968426419525935152),(1164,119310501748822),(1165,116556689047636),(1166,1416267480067224677136092697205089003739791385),(1167,119310501748820),(1168,314474552046647356575891922973),(1169,3219755),(1170,2629941),(1171,594258371576183021649676353609),(1172,314460346430329556743502487568),(1173,1531271707766587412),(1174,85838345315523856779345932),(1175,1139547605123858456),(1176,1121506820483260569),(1177,3416421),(1178,3023205),(1179,136903627710633),(1180,3023189),(1181,12987016787981436035104),(1182,626469296924559849338568941680),(1183,1607853794636169308),(1184,486439342995816516),(1185,120960776314916),(1186,37386751082516),(1187,4612235510914080219156),(1188,1044931332428603528),(1189,11342651542),(1190,8458074321772238429457489126916100),(1191,12986944727638283100185),(1192,1873550777608962080),(1193,23958347812),(1194,208915598639163),(1195,208915733127213),(1196,292766414593589268),(1197,292760366474330132),(1198,136904768684201),(1199,1121523864859910313),(1200,53337849506405555959907054610295332884),(1201,21542240276),(1202,187470088273940),(1203,140200283406486),(1204,3136315815190006538245),(1205,106115422945430),(1206,12987070831176964505632),(1207,210565000568940),(1208,1416267480067224677136092697205089004075335705),(1209,1139529467276009620),(1210,12986944727088527310875),(1211,115154870142605210297901085),(1212,1121519460839850048),(1213,14093884496543493054526),(1214,53171695977219764654447648955858878480),(1215,14648101949944287830041),(1216,120409141239965),(1217,136901949726743),(1218,12617998511),(1219,102815948316816),(1220,28714423321188556356075524),(1221,38387564119766841069772825),(1222,13577375657532561612880),(1223,12544348970109400285204),(1224,12101528030949210136584),(1225,103366643671197),(1226,208915598639155),(1227,8254947364),(1228,4868194291117607752752501971296281),(1229,11585127269531094761514),(1230,1531393203801456665),(1231,1477220814650114065),(1232,1540282755446382614),(1233,292760367078285337),(1234,563017029335269405),(1235,169882936098924),(1236,208915733127276),(1237,13577312604388260847633),(1238,72542338335371440373424168),(1239,115457101755155197662519358),(1240,76171181829551579340275737),(1241,169328146284549),(1242,63478101039937523131317251726358560809),(1243,38084041293694983142096912),(1244,169330495225881),(1245,37783433354953237272592409),(1246,209461327675440),(1247,14429913241),(1248,99136086609449551411879961),(1249,169328750469161),(1250,2629913),(1252,3514649),(1253,119859250946199),(1255,1531270608053633049),(1256,118210252054681),(1257,84628386370172851560062996),(1258,7261375016048953841811329164492816),(1259,118210252177561),(1260,16711663769),(1263,4685981958111478079561),(1264,12617996332616565383199),(1267,1603340846676647972),(1268,118761685827737),(1269,571992890763640852),(1270,3578961118364252184596),(1271,7969822190145161461783),(1272,1441187619047448601),(1274,12987016787981905764384),(1275,19647332181198188591710216),(1276,136897654390880),(1277,2398292924906760044552),(1278,237708971168674597677295714320),(1281,1144009421564100636),(1282,13208440776058034905161),(1283,162147180449267720),(1284,24181209923199609956630536),(1285,228702781161504),(1286,563017030879117380),(1287,106114751766686),(1288,1612345297286537254),(1289,762594640688454134413639417860),(1290,563017031214563376),(1291,76775977073509290317160557),(1292,4612235508165166907412),(1293,37783433354950489835978772),(1294,229254349103124),(1296,1531291499445788692),(1297,69827377668125),(1298,487303126865525482171872520840531027705860),(1299,12544168821173281562629),(1300,25569361956),(1301,563009333223645220),(1302,37783433282889047305764884),(1304,1788098381286285332),(1305,12101501001654192971784),(1306,1139532766214004890),(1307,139102986403949),(1308,225197575232471060),(1309,225197575232454664),(1310,2398292919958219440136),(1313,3579051192005463056392),(1314,1844818536304402923528),(1315,1711437685778554909),(1317,292760366809874440),(1318,414377900465602580),(1319,136903560339608),(1320,911231472499369449473763582060),(1321,8117409660680814141588),(1322,1720444885033271358),(1323,1540284404982276166),(1324,169328750395412),(1327,140200685936793),(1328,1540278907021344790),(1329,1441187619047579689),(1330,23891640365),(1331,7969961814928219381896),(1332,17114325136),(1333,68726725247012),(1335,995415928669397190),(1336,208915598639149),(1337,1531274456680013844),(1338,1603328202158407701),(1339,314470926228473253214418092048),(1341,208915733127260),(1342,4685981953162534723631),(1343,314468810017979606455774724112),(1344,17114300603),(1346,92369177583640),(1347,1121518367435964569),(1348,103365905588333),(1349,12752068761),(1350,14429962393),(1351,1148548761964437694),(1352,25568772116),(1353,563017029804916756),(1354,106115624018070),(1356,124829560836994051875938407),(1357,27203266046670269887692804),(1358,986392784616775837),(1359,104466155413661),(1360,1950177400203018276),(1361,12550865071),(1362,169882734444594),(1363,549484238475771924),(1364,15975429841075831193626),(1365,46850487745575044143079474),(1366,7121289991998519247008),(1367,169330495414297),(1368,1787965338701570066),(1369,119997251173943606306480153),(1370,14021056788618216644628),(1371,1612358493171146790),(1373,314473947325474125028840947728),(1374,210565000568945),(1375,1819512526661320747),(1376,32038969397195177791209476),(1378,2695449),(1380,169330495340569),(1381,16711688250),(1382,2695465),(1384,139104932053056),(1386,10920801280799883427865),(1387,10330613552982870097937),(1388,314468810091802611547631894544),(1389,968380035307602073),(1391,195718774595620),(1392,3763460089245669244944),(1393,14093884496544566927422),(1396,46734143463449),(1401,14093884491596093202491),(1402,314468810091802614296880889902),(1403,4685981958109330366512),(1404,123314344747336099095494722),(1405,38387896273766103323918406),(1406,23892369444),(1407,14093884491596093177915),(1410,229253879201817),(1411,6862760805904782204960),(1412,62129789337645),(1413,28412966863725374375903252),(1414,14610330273065281896514),(1415,1008892082800304153),(1417,14093884482798926438459),(1418,486432745120645188),(1419,25703252004),(1420,19931889700),(1421,2271892346101135253292025345753104),(1422,14610393306415957008400),(1423,292758717542432788),(1424,2398355970353002627080),(1425,169333045362708),(1426,23891640361),(1427,215425143324316050159313223684),(1428,4685855836428640190489),(1429,119860459208768),(1431,1556503),(1432,56826376431345803499569292),(1434,968380035106193552),(1435,210564664672306),(1436,115462746521867953882996756),(1437,62125762781204),(1438,11806488226453558517792),(1439,1657394489444884528),(1440,1531277205727518740),(1441,195720653922340),(1442,208915733127281),(1444,119860459012136),(1445,973128469445624129426561712164),(1446,1860053722017972243),(1448,1720444884227678255),(1449,1720444883153936415),(1450,227057338966066),(1451,210015244730447),(1452,1720444884831445023),(1453,3173137234747667398660),(1455,1441205211435089949),(1456,169328146456596),(1457,1441187618846269481),(1458,1441187618846138393),(1460,1328599827654942738),(1461,1531270608053706772),(1462,95668317429913),(1463,193520556695584),(1465,63140865380785613009205485411976486942),(1470,10330469437794794242065),(1472,20669866004),(1473,29058547748),(1477,1441214007528112169),(1478,11806488226453558616105),(1480,56494482003042269768621744773675556868),(1481,990910679572783257),(1482,1342133714939117611),(1483,1010261835289819438783794733076),(1484,1333091880732401669),(1485,119686534126683053747322905),(1486,1441187619047464985),(1488,145689720012804),(1489,1612350796187099206),(1490,6936768500367501779093),(1491,56494339979131811298546373183506907152),(1493,193520556802127),(1494,14020088513050473832525),(1495,3501383072076922303766703468608220092350824471),(1496,14093884496544566960190),(1498,1441187618107891729),(1499,1441187617638129681),(1501,594245072691046850945888796688),(1502,25502392427),(1503,762594640688512690005223874576),(1504,17614096554156082120668578286475223070),(1506,309519165112046991588771307545),(1507,1441221704109383721),(1508,20937633061322780924492008588056928279),(1509,1441205211434975257),(1510,11806353092075116109849),(1512,1720497661725876286),(1514,309521886043776919736875819033),(1516,37783433354953238614933524),(1517,34155954825249611298766895),(1518,99136086636484344456749124),(1519,1531274456545771545),(1520,37783433354953238749290521),(1521,29319956398876568391630864),(1522,68725584339012),(1523,215510050996295),(1525,195721458720809),(1526,169882935853115),(1527,563003285439995929),(1528,309521885637894514068442071081),(1530,4612235519711716933712),(1531,14093884496544365551703),(1532,68727664943140),(1533,68727664386089),(1535,4686036006805437251632),(1536,1121514518205628585),(1537,3911101602428973842436),(1538,169328146358297),(1539,990910679573168328),(1540,196268530106393),(1541,1121518367436087494),(1542,3166831055063889969479783024677033544958214148),(1544,3136239260595223003161),(1545,2941249),(1546,38388006895683748948852761),(1547,176480005865580),(1548,34155733486834876093431840),(1549,8855446054062535483441),(1550,792346913925993517147199242249),(1551,1441205211435089951),(1552,959377234703098004),(1553,118761551626388),(1554,89464679944441726964629529),(1556,314473646385435442063679873072),(1557,10330613546385800347668),(1558,1148541614467752134),(1559,3579091735399373479965),(1560,27984691220),(1561,46733807919129),(1562,229253879054361),(1563,176477320921113),(1565,4685968447312595968073),(1566,119695462630055500400820240),(1567,12654930345463244161065),(1570,4169459615997910188102),(1571,11806353092076257017881),(1572,120960776314901),(1573,208915598811243),(1574,169327206834201),(1575,3578997151557035933713),(1576,1657386792661680173),(1577,9408960992110882373816),(1578,13577312605487772540976),(1579,195721459277865),(1580,1720444884026638427),(1581,1139531116745236628),(1582,101166412267569),(1583,11806425167262682259481),(1586,8855446078255549882480),(1587,4612172460518827106333),(1588,519972560441794387891579454375608294162448),(1589,118761551593565),(1591,1121513418694000809),(1593,1612358493171146822),(1595,2576128490155799620174094575067152),(1597,1032479776197312552461947666457),(1598,1788098381286244377),(1599,118761551200349),(1600,114859317030633802570874930),(1601,292753768934744072),(1602,1121518367436087496),(1604,37783101313557162728202281),(1605,262472608284899501994368417808),(1606,4612122918174885339206),(1607,1441205211434917905),(1608,37782510914156315542044713),(1610,980563363679120083354257047618),(1611,208915598630941),(1612,208915598680155),(1613,65289853441461269392728214),(1615,139654620651631),(1616,10330847735215691055112),(1618,25703579716),(1619,120960776314949),(1621,69827377856553),(1622,136904835653801),(1623,208915598762029),(1624,1121517267924459668),(1625,1072079650509799203138420473860),(1626,1121523864994226360),(1627,2435177405305369804804),(1628,1585320401456734217),(1629,1657386792527208457),(1630,195720318058537),(1633,196819493986351),(1634,118211795796121),(1635,119696643086575925438324768),(1636,1139534415280119844),(1638,7969754636151153696904),(1639,11342651455),(1640,3099395317541934088196),(1641,1603402428120211492),(1642,195721459277892),(1643,208927879831597),(1644,23891681325),(1648,12987079838376621506589),(1649,169327542345747),(1650,114860497212369227316109332),(1651,9335065929424987324616),(1652,13245334262555582586950),(1653,4612235510914549817373),(1654,116558433329173),(1655,127555698237585),(1656,4612100396325705908244),(1657,28253716516),(1658,139100973129901),(1660,1261048029985841157),(1661,1715941284600668198),(1662,1121512868400726100),(1663,1121512862964678720),(1664,136896714637376),(1665,136902150701168),(1666,38388006967742994066366513),(1667,14093884496543492849695),(1668,195721459277860),(1669,238048227131412),(1670,4685896368825487958057),(1671,123315045777661242748026946),(1672,1121512863769985088),(1673,1121513962476322880),(1674,136904298070080),(1675,136897654292544),(1676,136897520074816),(1677,1121528261563613296),(1678,69827377897508),(1679,864785694039261233),(1680,7822284272946888998961),(1681,1121490873671974956),(1685,1121528257067319408),(1687,1121519460839981152),(1688,17114292408),(1689,572025879736991792),(1690,14093884496543895527471),(1691,314473646385412920766337007666),(1693,16711688379),(1694,1711437685778685997),(1695,66497856833787026402918545),(1696,37783101291036415141134358),(1697,1148535565274251415),(1698,196271215050844),(1699,972894627433521260),(1700,1121523864859771032),(1702,139104127500461),(1704,1507487),(1705,7248166957),(1707,3911115110478741282834),(1708,119697676230361337695944770),(1710,12986944727637813633041),(1711,67402300466009932905021520),(1712,628948803854358431068067528902),(1713,9372067508911399936200),(1714,4237604392511310442481519437218821960135507984),(1715,14362804249),(1716,572019281995890733),(1717,68725986992153),(1718,9372080965826292391961),(1721,118761550553109),(1722,1135044007711178792),(1723,534845713204154156849660764196),(1725,980545228758610014862758510622),(1726,16644784332),(1727,1788098381286244381),(1728,12953542825),(1730,7248240676),(1731,1121528812662235320),(1734,25994783020972103023345680),(1735,208915598680141),(1736,76473302838226913200767149),(1737,563000534915981332),(1739,11611119674),(1740,1652863947285708816),(1741,1720444884831944751),(1742,980486294067751773994257760301),(1744,10330460425648139870228),(1745,2576145826152753955805151369764905),(1746,4686035980413936468013),(1747,7121298999746992775321),(1749,229256563752980),(1752,136347898478688),(1753,136897654161472),(1754,123706601881644),(1755,292760366474305561),(1756,968391031631978653),(1757,517282369415833395092158159492293052317712),(1758,5152148033124517443714205163487252),(1760,37782916796572980434305056),(1761,11544100901),(1762,572025879736934448),(1763,58033125323457012657889344),(1765,9372081028506306920484),(1768,11806425167262682292249),(1769,1139547605392293916),(1770,14093884498192760496190),(1771,68010268680586249578479773),(1773,4685981960860659482665),(1774,138555110064237),(1775,131952670539813),(1776,16644374565),(1777,136905372311721),(1778,136349643087893),(1779,8892235968219517796488),(1781,12617998399),(1782,1139540462862295213),(1783,16711663785),(1785,1441221704109482016),(1787,13208440770559939756095),(1788,1711436586065731629),(1789,118761550749732),(1791,139100973129885),(1792,12953551035),(1793,1711436585461579853),(1794,51177569943143069548394864584169750532),(1796,27985322029),(1797,1121512863904530516),(1798,20771662128294900128022951273590685721),(1799,9408960992110882259113),(1800,169882936098929),(1801,9372067513853228417064),(1802,9150503899350143819933),(1803,140204713115760),(1804,940872213290194412119412326404),(1805,14020660539480905588858),(1806,11401222881014149259386),(1807,17114292374),(1812,1121520016703168665),(1813,111225344864155832655814697),(1814,65289410679056260041703569),(1815,905319193217540233),(1816,136903627686041),(1817,140199075192976),(1818,972894625889878037),(1819,136349978411052),(1820,140204443566176),(1822,9298028311789867204636),(1825,812168457568843949980946464772),(1826,14429790361),(1831,103915459944506),(1837,4686035998008269864989),(1839,76473708635055938283110444),(1842,28683330110119763132729663893048109453856804610066),(1844,21542428708),(1845,4685981937218206638116),(1853,229253879242793),(1854,628950013665657792779689361581),(1856,15237974445029845393470),(1857,1441221706257014815),(1864,628950013665657792779689238685),(1869,227057674633275),(1871,1135009920971669548),(1872,1540348728828502083)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2296215 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb343cf89ad0f31 0x150401089fc859b 0x19043848ad50386 0xacc15a8970935b) (w 0x2eb44a64971844a 0x146433c81a51132 0x1cd44768b8b1372 0x1fe43ad80a312e2)) (q (w 0xb3413a88f51046 0xea455248ed8ab2 0x23d655886f51426 0x23b413a89990eb9) (w 0x9d43a248ed859a 0x25c600a86f4929b 0x19942ee8ac9131e 0x10dc2b887330e5a))) (q (q (w 0x13a45ff498f8146 0x156458e898f18ee 0xad4159891d0a3a 0x19e4390836c923b) (w 0x24740bc899985d6 0x11243e0491d8146 0x2a4a48ec91d138f 0x263e0518437131e)) (q (w 0x1b0c39381d509c5 0x17cc491822116e6 0x271c0eac6cd0452 0x24741148b1d131e) (w 0x156415882b3056a 0x5a40ea44e38a3a 0x2abc5d68437042e 0x22646d582e305ca)))) (q (q (q (w 0x1d0439c86810cca 0x253405184e315c6 0x1e3c3cd87990a3a 0xb342ac88ed0f16) (w 0x96c43e89ac83ab 0x69447a8b1c89c7 0x28c15982b509c6 0x1aa424d82250a3a)) (q (w 0x184c59780d489c7 0x5e45db80210cf6 0x23d65598ac891db 0x15041ad8abb09c5) (w 0x23d433086ab0a7a 0xacc15a88ed163a 0x28c28e82250556 0xb8c48b8c3689c7))) (q (q (w 0x1d8428e822509c6 0x20bc432885f04ea 0xb340ea879f0ffe 0x504114823e83ab) (w 0x295417182e50a42 0x1ccc47486810b06 0x12ea166c5590e4e 0x22743be44e385e2)) (q (w 0x23d658c8c2491db 0x245e5c589251371 0x8fa48ec1691735 0x6ec260494d8282) (w 0x19e444989330996 0xf5c52a41bb8cee 0xf5e34c87410656 0xdf41c0837f15f5))))) (q (q (q (q (w 0x1cb437384c08d33 0x271e2ac89ad8ae2 0x7544e6c5ad0d51 0x13b45be8ba683ab) (w 0x272445382b3056a 0x26e43318735111a 0x10dc22480a3034e 0x12142e747358f82)) (q (w 0x1a0452a8bb7178e 0x276e393873311d2 0x19d203ac07501f5 0x26a45de824d035e) (w 0x19943968ac91372 0x232a4eec6b90bba 0x191c43b897d004a 0x7524bec2250d02))) (q (q (w 0xf6a0eac6a90b46 0x239450249e3964e 0x103445b48e595c6 0x27ce31b81b293cb) (w 0x23a455b89290b05 0x8a410b837b1126 0x26a46e28bf50e4e 0x24a628e84f10ab2)) (q (w 0x22dc40649fd836e 0x29c2a683c105fa 0xb324d2c44d134a 0x1d6c20889a5199e) (w 0x17740ea86a90936 0x1c9c4748b570e5a 0x27f42ac84f11352 0x85c41249a583aa)))) (q (q (q (w 0x199417182e50452 0x112c1e048258d02 0x85c0b289090606 0x19ec17182e50452) (w 0x15842b182551102 0x1d04571854b0a92 0xf0605388250d72 0x1ee4471889d0f02)) (q (w 0x1ffc417885f029e 0x26960ea8273134a 0xc5a4fec9fd03a9 0x6bc37a8a13123a) (w 0xc5e3fc89b91592 0xc5a4ffc2b3056a 0x295417285210282 0x19945ab89ff0b06))) (q (q (w 0x1c9c39988e90d02 0x27f427885591352 0x1c8a4fec9a5062f 0x6a430a472382d2) (w 0x204c46b87ab12ba 0x1ee4051849b13ca 0x217c0ea86a9029e 0x18c20d4c9a513fa)) (q (w 0x60c210810d0c36 0x92c04d80a7050a 0xb940a08229114a 0x1a043328a5505c6) (w 0x1c9c399866711d2 0x1aa424d84f10ade 0x217a30ac2b10aca 0x126c30a882f0f8e)))))) (q (q (q (q (q (w 0x2bcc42f46158d52 0xc5c557865b11d2 0x6a60d4810b0c2a 0x15f400b86af00e9) (w 0x2314424880f05ce 0x6dc5518e2913ca 0x104413e885b0ff6 0x1d60ea86a90eba)) (q (w 0x153c00b819113dd 0xc44173824b124e 0x2124407810b074a 0x216c71489e500ea) (w 0x1aa43ae841104fa 0x1d62ac87fb03aa 0x1cb435882c31061 0x1c3433088811112))) (q (q (w 0xbf45f289dd133a 0x75435489e5101e 0x219403a87fb104e 0xc4417c40758352) (w 0x1d64e680748353 0x7564ab81ad1521 0x1d635485a300e9 0x147469982251251)) (q (w 0xbe64df884c85cf 0x15ec03a82dd0b6d 0x8844de8d3c862f 0x16de6528ae28a9f) (w 0xba60bc822905d1 0x13240d98b69077d 0xe9412a825b049a 0x1ccc41282cc8c2b)))) (q (q (q (w 0x172166c82b0ffa 0x37744d4422f845e 0x26fc42442cd859a 0x18c65b58aba8c37) (w 0x1aa424d8a050735 0xe6e38986f9044a 0xe6c570831f0a81 0xf6c5b583bf0afe)) (q (w 0x1ae411283a514c2 0x17c435387130d8a 0x1d441582b50566 0xc7c546884a863f) (w 0x1ff443b80a70556 0x20ac11282eb02e6 0x1524318431f80ea 0x2f405f80728737))) (q (q (w 0x181c0b9839b063e 0x7940aa82eb0cb6 0x29c11282b50566 0x1d7c3fe88770d72) (w 0x29c19c80751056 0x2f66ff877e80e7 0xac43e882ab00e6 0x33d43db407380ea)) (q (w 0x9520aac221017f 0x230a0f2cd7f12e2 0xefc0f2865b077a 0xd720f2c0a70ffa) (w 0x1ff40f286b90cca 0x29320f2c82b074a 0x7942a58abb0896 0xe943fe82b50566))))) (q (q (q (q (w 0x1d44158b1d014e 0xc7e0a787b683cb 0x8a41cdc17305d5 0xaac4e8884b03ca) (w 0x221430a41e580ea 0x19dc33c889310fa 0x1ff415980a703ca 0x217428e89d11096)) (q (w 0x79603a879d0556 0x7943bf889d063d 0x1d7c3e8807310ba 0x1ce158831700ea) (w 0x9820f2c00f0081 0x93412a431f84fe 0x2e021dfc09b077b 0x21f40b3444b814e))) (q (q (w 0x21720b3c86f0cf2 0x1d43fe882b0782 0x152c12a43c180e6 0xdce1b9830a8aff) (w 0x11aa30ac26d15b5 0x184001446b854a 0x8de1f882368007 0xdda318c4331919)) (q (w 0x1b7c2f24377853a 0x1ee5b7807a8bcb 0x77209bcbab026d 0x87446f41dd83f2) (w 0x1eae1d28a248d4f 0xb94171806d1299 0xf0629883c08f8f 0x4f2418c1471311)))) (q (q (q (w 0x159412585850cd2 0x21ba11fc23f0f8e 0x1dfc0f787b7067e 0xa6c3b341ef8ad6) (w 0x1d40f74669853a 0xf042988073062e 0x1f44415823e83df 0xb8c114821705ca)) (q (w 0x1aa424d83c103de 0x8fe03a853100e6 0x161414280a91061 0x1ff42b2824b114a) (w 0x21f41df80750fa2 0x19dc33c866711d2 0x1cc1e081ef047e 0x13cc25d40738a62))) (q (q (w 0x14c418b41ef8606 0xc5e0d38916847f 0x1d411f82ab02a9 0xb94039816f05d6) (w 0x43a0aac07302de 0xe408f81250872 0x5bc4bf861f163a 0x2fc15a83bf013e)) (q (w 0x1ff411f82810556 0x21f431380751056 0xe603981550cf2 0x152c01c8ae310b9) (w 0x19e4474887d04aa 0x27c03a81550cee 0x22c6c6403980e6 0x88407940bf8286))))))) (q (q (q (q (q (q (w 0x8fc03a80bc8287 0x1eda0aac2ab0072 0x1dfc051889d02ce 0x55401c807300ea) (w 0xe415887d08073 0x1c8c28c864882ab 0x23a44cd8b510b06 0x262c125865b0cce)) (q (w 0x20ac5578b290aca 0x55401c80730fa2 0x31c3b0403980ea 0x13f425d4073909a) (w 0x59e1b2862282ab 0x101c3ab89df0e9d 0x24a43ad423f87e2 0x1d5a1e0c4d10eba))) (q (q (w 0x1d6411b875b13be 0x24a441e44398eba 0x35342bc461f8b5a 0x1d6411f875a8c47) (w 0x8fe03a87550806 0x11c09a81510195 0x98c0ab835308ce 0x36ea324c299153a)) (q (w 0x5fc0b686811132 0x29542ea87410e72 0x2fec3a386490556 0x1d342dc85590e86) (w 0x1b943a4847b0ea2 0xfc43ab84030eb2 0x6dc54280750eaa 0x19242d087608c93)))) (q (q (q (w 0x8fe2aa823f0eba 0x11842b889770e85 0x15643a8874d085e 0x6dc54289428c93) (w 0x1d43aa86490d53 0x1d2622d83528c93 0x2a144a187c788ce 0x1d642dc8743036e)) (q (w 0x1d43aa874d0ea2 0x1aa2324c23f0c92 0x20c603a875508be 0x1aa603a86a90ea9) (w 0x38ac04c80a519a1 0x5dc112851d12b6 0x2c942608361125e 0x1d0c43b86ed0e26))) (q (q (w 0x1d343ad86a908d2 0x1d6403a87550ea2 0x1d840db8a851062 0x1d1211fc23f0c92) (w 0x1d541f8823f149e 0xf044ae464980ea 0xf06324823f0e8a 0x168c3a784d10871)) (q (w 0x15ec45b895d04e6 0x1d1432483c10ec2 0x8fe03a8755047e 0x20f21e0c411003d) (w 0x10e60d38d1d0b5a 0x7c2d188410f26 0x192603a857b05ba 0x20ec32481b70c3d))))) (q (q (q (q (w 0x15ec00f85a31082 0x347230fc07505ba 0x187c11f4649834e 0x29fc33d81528c3f) (w 0x295469a84fd1102 0x1d045928bbd0f7e 0x156443b86ed0e66 0x15c44bb877c82a7)) (q (w 0x250c354c42f08c2 0x209c3fd879b1bbe 0xb7400f83c105ce 0x7c2d685590af6) (w 0x8fc30f857b05ba 0x13f45de869c8ea3 0x1d044d48c970b06 0x34742ac88770e66))) (q (q (w 0x347442d469d834e 0xa41974831834e 0xbec2f384c3035e 0x14dc11485e50b9e) (w 0xe3c24284810a42 0xe3e2ac8a550b06 0x1d442d688310f31 0x8fc2bd82dd003e)) (q (w 0x2eec17d81548987 0x1214240805700be 0x131c69a8a550a46 0x1cb444988e90dce) (w 0x15e18885590e4e 0x15c4ab870f0f69 0x15e0db892911c6 0x34d41d682c3196d)))) (q (q (q (w 0x23a446186e71422 0x92c393872d1126 0x284469a81b28a6f 0x18ba2f3c89311d2) (w 0x19d460181031552 0x18dc2f386e30586 0x2ef41258c970d3e 0x156429b89a909fa)) (q (w 0x272c1b981308bcf 0x2b44a584170792 0x179c3be84510322 0x29ec5de84fd085e) (w 0x15c3e885371352 0x38a4407884911c6 0x156424d83b313ca 0x24a43fd882704fa))) (q (q (w 0xb7400f85ad036e 0x15ec16e83c10af6 0x211c471838e80af 0x6dc4f28e29101a) (w 0x23a43fc882304fa 0x1cb437386930e4e 0x16b442d84f11352 0x8fc2bd82dd003e)) (q (w 0x8fc30f84c300ae 0x1f4c1dc85d280af 0x1e7c43281a71cd6 0x9d42d185ad09b6) (w 0x15ec16e801f0782 0x1f42098c057047e 0x1ee439d8af30e1e 0x2194502814f0de6)))))) (q (q (q (q (q (w 0x168c409884d10be 0x7c2d689e51c52 0x8fc098857b05ba 0x1564354405780ae) (w 0x38da098c7fb104e 0x24845fd877f01d2 0x126c41587fd0ab2 0x15ec16e875f003e)) (q (w 0x64602b81a7107e 0x218c0c885a710d1 0x7c41f879d0072 0x15c3af857b05ba) (w 0xc440ba857c8323 0xb0c5d0802882eb 0x1b8c195899f0e1a 0xc440ba868f0d5e))) (q (q (w 0xfe4408884b05fa 0xb7400f87fd081e 0x9c40db883f0af6 0xa602b875f0322) (w 0x1abc721870d1741 0xc440ba81af0d1e 0xbf44f4884b1aee 0x20fc3fe88110632)) (q (w 0x1d7c0c88271036e 0x9c407f802900ae 0xe4431875f0322 0x15c42e8057107e) (w 0xd44e886388053 0x9c407f4175881e 0x21dc03382ea81ff 0xacc15a86810c8e)))) (q (q (q (w 0x940b989fa80cf 0x96a0b9cc971212 0x93433288770c02 0x271c32f87330602) (w 0x2f040b9419194f6 0x10ec2278733177a 0x127c15982b510ee 0x1ff45fd87b70322)) (q (w 0x156401483b31056 0x15c3ce881110d2 0x212a0b9c2b10fa2 0x1a740a98319198a) (w 0xa4415875f0ffa 0x3a46cb415380ae 0x2fec3db81530efe 0x1d7c00f849b1056))) (q (q (w 0x21a42ac857b05ba 0x54e0b980570f3a 0x13b434f860507c1 0x93451586f50b8a) (w 0x197c39382fb0602 0x12f20b9ca7b138e 0x1b9c2638d7f11ba 0x1ccc39688930cca)) (q (w 0x2a2c3af41918e4e 0x54e02b82ab02a6 0x8fe02b8ccf0ebd 0x29fa161c3191989) (w 0x34d417182e500da 0x2204474867b14aa 0x6445de87bf0cb6 0xc440b9843b089e))))) (q (q (q (q (w 0xb34431406d8ab2 0x212c036885c82e7 0xa441587fd0586 0x54c40888690ebe) (w 0x10145c9406d80ae 0x1dfc0a9c01f08c2 0x15ec16e875f00da 0xe6a036c0570052)) (q (w 0x50417241918446 0x64463b890914aa 0x1efc440867b178e 0x15c464b8365177a) (w 0x21dc39987411352 0x21a42ac882b0ffa 0x3ca0a0c0570f3a 0x1dfc07487d100fa))) (q (q (w 0x126c415879d0282 0x15ec16e875f003e 0x217203ec05710d2 0x5d443180e99252) (w 0x15ec16e801f0556 0x50602b875f036e 0x1d7c00f849b02e5 0x15c434857b05ba)) (q (w 0x1d7c434814101fe 0x1b6036807d00ae 0x1ff44be86ed19a5 0x117c202849b1056) (w 0xb743af801f00da 0x15c3ce80290af6 0x1d7c00f85a710c6 0x15c408857b05ba)))) (q (q (q (w 0x1054260407d80da 0x327c26c8c730a82 0x1bb4298857b10ba 0x19c07fc7130df2) (w 0x126c41587fd044a 0xb743af801f080a 0x1f43ce80290af6 0x169c431406780ae)) (q (w 0x7c03680670283 0x15c2bd82dd0ebe 0x2e2c34080fe80cf 0x15ec16e801f080a) (w 0x1e74112875f0052 0x504033807d00ae 0xb743af801f00da 0x1eda033c0570af6))) (q (q (w 0x1f642e814f0e1e 0x1edc07fc14f10b9 0x19c03e875e82e7 0x239442e407d80ae) (w 0x1f43e8856502eb 0xa4161884b1022 0x19c11f80570ebe 0x6462d3801e80fb)) (q (w 0xb740c8807d10c5 0x1b402b875f0af6 0x1f60c58ccc80db 0x9c403e80f102e5) (w 0x15ec16e801f080a 0x15c3af80350052 0x1f46f3886302e7 0x19c138806d006a)))))))) (q (q (q (q (q (q (q (w 0x15ec16e801f080a 0x19e02b875f0052 0x19c0d380e910d1 0x5d4425406d80ae) (w 0x1f442b288110586 0x36446f687d10562 0x6b43db806d08be 0xb7400f8029080a)) (q (w 0x19c02b875f0af6 0x69c0b9879c80db 0x1b6033805700da 0x1f602b8de100cd) (w 0x6b43db870f0ebd 0xdc40f540e980ce 0x1f20b9c3730616 0x1dfa074c05701d2))) (q (q (w 0x54c42e884b0bce 0xa441587fd0586 0x21a43af857b05ba 0x15c03e81b71022) (w 0xa607487d10562 0xd4269823d0391 0x69c0d6879d0f6e 0x1b443180670ebe)) (q (w 0x218c2d3802900ae 0x15c3af801f00da 0x2f52014c57b05ba 0x13f41b7406789fe) (w 0x106c228406d85f6 0x1534122865f09da 0x1aec24083d880fb 0x29ec12687271aae)))) (q (q (q (w 0x3a60d389c70cbe 0x2edc63e8b1d14a9 0x234434086650e76 0x114420c83d90d8a) (w 0x32ac276831101d2 0x1b40138c8300fa 0x1c8c61e40e9834e 0x23a43408d35176e)) (q (w 0x1c9c39985c50b92 0x271c53d824d0602 0x54e0d385590cbe 0x5d663e86f51549) (w 0x15ec16e84390161 0x13f403e419180ea 0xb742d680b08393 0x1d4494883d0af6))) (q (q (w 0x1d442081911076 0x10641d583d88323 0xf342ef8ca083d7 0x26b453d82f70e66) (w 0x30ec40f423f8ab2 0x3052161c3811036 0x30fc75042cd88f6 0xdbe1f88d608657)) (q (w 0xe3e2ac847b19d5 0x320a1cdc21913f5 0xf0601383b9834e 0x1ddc1f0c4611285) (w 0x1dc4074877a87f3 0xf041fc83e10eda 0x100c24d81a70766 0x258c17243f98052))))) (q (q (q (q (w 0x642202c16f013a 0x325c63b43f987f2 0x36dc43b82230e66 0x10561f0876e881f) (w 0x200c0d38029081e 0x32ac27684fd0fde 0x10e420284148873 0xa40c8840307f2)) (q (w 0x3a442843f9834e 0x3a63fb881f108a 0x1fd4261c81d0085 0xacc15a81a71036) (w 0x10c276888c89b3 0xad403689090087 0x5f44fd82230566 0x1fe226dc1a7004e))) (q (q (w 0xcae17982f10656 0xcac26d82c31045 0x136423d88f90866 0x3a40be89fb0446) (w 0x9c0d38c830ab2 0x69c0218c768587 0xa41d982c28087 0xa41d980e88587)) (q (w 0xdfc7408c7a81d3 0x22b460a86770cf2 0x156401482c301d2 0x3a0c26140e9834e) (w 0x19e460a8bb7178e 0x202c63d847b0b72 0x3a440187ef1012 0xa40c881a707f2)))) (q (q (q (w 0x13dc22840e98ab2 0xcae2d68dca8587 0x31f40ba81c91119 0x8c43d8b1d1b6e) (w 0xacc15a8559003a 0x1ed20bac8c91252 0xfe62d681c991da 0x24a446481751906)) (q (w 0x1602261c49b0766 0x2ef427e852914fe 0x2204474872d1352 0x14463e87050cb6) (w 0xacc15a8559163a 0x14a62d6885a89b7 0xe041bf8ce9098d 0x14a418884c306ff))) (q (q (w 0xcae2bd832b1a3a 0x211c2d689291091 0x15f62d687fa8987 0x15f4158832b0fa1) (w 0x2012195c0291a3a 0x10141fc87d10496 0xa468e88c90656 0xe5c50a432b8806)) (q (w 0x138c50983978452 0x23a433286e716ae 0x26a439387330e5a 0xacc15a855909e2) (w 0x179e6f7879a8ba7 0x2c9c58e86f51471 0x37dc1ec46058566 0x183c2a686bb1126)))))) (q (q (q (q (q (w 0x179a307c0dd1476 0xa415585d30b5a 0x121450945e7835e 0x160c2c284e30a42) (w 0x23a433286e70dbe 0x26a439387330e5a 0xe5e2ac84f1072e 0x2ef464b824d0ce9)) (q (w 0x21f444c82551352 0x27417286790c3f 0x7aa317c1af02de 0x300c22885fd0d7a) (w 0x26a42b88bbd09fa 0xfe43e8824b0a6e 0x126c2ac83b30c5e 0x14a4188857d035a))) (q (q (w 0xdfc01481af072e 0x179c1cb85290622 0x130c014832b035e 0x16b4494880e8657) (w 0x644195837f901a 0x232443d432b81d2 0x2d45e580db0046 0x31ec13186790c22)) (q (w 0x1e54422827302fa 0x31da228cd1d0ab2 0xd642568523072a 0x11ec61d86310dae) (w 0xc442ac817d18f6 0x130c6f787968987 0xaac15a82b308a2 0x11ec1ca89508987)))) (q (q (q (w 0x136c0bc855918f6 0x347422884c310a2 0xe5615982b50556 0x1a643a0854d1705) (w 0x1e2a228cb571036 0xaac1ca84c39bde 0xe56014855908a2 0x136e63d86791159)) (q (w 0x1e5a29bc559108a 0x33429b82cd149e 0x1fda228c55908a2 0xe5422887f5059a) (w 0x37bc3ca43958052 0x27430744518556 0x228400b8b0f0ef2 0x214c3d88273023a))) (q (q (w 0x28ea08ec2ab0f2e 0x1bd42e48023012a 0x110c2f3c69f18ee 0x18c461d88f90a46) (w 0xc4408e817d08f6 0x284a08ec5591252 0x26ec33286dd0056 0x2ef427687330e62)) (q (w 0x23e422184330bce 0x474428817d08f6 0x47615982b50ab2 0x207c39f817d0c89) (w 0x4722f3c55916ae 0xac43e884510986 0x47601485e70556 0x26a46ac8bbd0679))))) (q (q (q (q (w 0x305433c84771132 0x15643fa8845115a 0x378c3d8433d835e 0xb341cb879710a6) (w 0x6bc2f3811d067a 0x4760148395035a 0x36c06c802b01ad 0x19e430886d71796)) (q (w 0x300c2fe40d782fa 0x35645de81af0dea 0x2d406b889918f6 0xad4159844304c6) (w 0x11ec16688f90556 0x2024405827302fa 0x4743c688030fde 0x3a42ac80290656))) (q (q (w 0x1814011860e81af 0x359c01440e98622 0x37ec0a9411d84e6 0x54e0d383e10ef6) (w 0x96c44684ed081d 0x1b40d38153013a 0xbc46fd89c68657 0x19946268770867b)) (q (w 0x2d5c3d48741113a 0x15645fd833d0656 0x1f440148439034e 0xfc42bd8d630562) (w 0xcf420281528657 0x329a0a9c029034e 0x2d5c3b88b1708c2 0x10141f8855902a6)))) (q (q (q (w 0xfc420a8029034e 0x358c01481a7080a 0x1cca0a9c57b0656 0x271c53d82f71542) (w 0x187a195c943085e 0x8c43d4395835e 0x19e430882eb01aa 0xfa405a8397872a)) (q (w 0xacc15a89290632 0x5bc1f8832b035a 0x174c29443e1813a 0xfc419581af07c2) (w 0xf842e983f887c3 0xfc419581af035a 0x10562e9857c87c3 0x10541f08def0f1d))) (q (q (w 0xaac1f8832b035e 0x199463e437f86fe 0x255c10f87330b9e 0x1f441bf8d6287c3) (w 0x54c014857b0562 0x13c41fc87d082a7 0x32044d4816f0496 0x1a04332889905ca)) (q (w 0x156401487410e72 0x11cc642437f835a 0xfc42ac837f0b0a 0xcac0c880d702a6) (w 0x358c0c880d707e2 0x35e0c880d70af6 0x54e15a82b31425 0x1f72195c2b11b2d))))))) (q (q (q (q (q (q (w 0x320c3c084610806 0xdfe0148027034e 0x1e044fd82191d3d 0x1e464187d1034e) (w 0x9c1bf885702fa 0x204c0148191034e 0x238c202437f81ae 0x53c3dc889d0f02)) (q (w 0x9cc2d6885f10ca 0x217c571886487f3 0x196c47484158b5a 0x1f441588565110e) (w 0x15fa1fcc02907f2 0x1d0433c841510fa 0x5bc04e882505ca 0x22742d6878110ca))) (q (q (w 0xa432e87ff105e 0x1e7c1fc81ad0f72 0x381221cc0d706fe 0x199457b82e916ca) (w 0x217c3a088650d02 0x1ffc41784150b5a 0x10e43e885650562 0x1e7c01483f9035e)) (q (w 0x241a1fcc0d706fe 0x15ec16e827308b2 0xdfc3cf83f9019a 0x35e014819101ae) (w 0x31f455880951461 0x19945db8b1d0323 0x2540b3437f8d02 0x26a44aa81470842)))) (q (q (q (w 0x22641428a55114a 0x19e433388e910fa 0x92c15885590cee 0x5bc04e89ea82cf) (w 0x19dc5aa816687f3 0x59e1fc824b0ab2 0x105604e8617148d 0x1a0405c8d5707ad)) (q (w 0xf5e01382e51642 0xe6a21cc373079d 0xaac18f439b8346 0xa418fc0cd05ba) (w 0x101424f445181ae 0x11443b987b7034e 0xa406b879d10d2 0xbac63e891c88a3))) (q (q (w 0x1ccc1f086810cca 0xacc15a8957035a 0x183c00e80e888b3 0x127c188816f013a) (w 0x1ff441584590f6e 0x3a6425885d0052 0x1012261c1ad1191 0xa6470a45298c5e)) (q (w 0x1dfc26180f28afb 0x20ac074857f8a52 0x21a440880290ffa 0x288c24f40e981ae) (w 0x1ff441584590f6e 0x5d446645d38052 0x2741cb809d02de 0x116415982b502de))))) (q (q (q (q (w 0xfa405a849f05ce 0xc642e9883f07da 0x3a40db849b1022 0x21a422884590f6e) (w 0x35c01487fd1056 0x15fa074c0d710ba 0x5d601487fd1056 0x83c1f086811739)) (q (w 0x255c0d68da50e66 0x21a4074817485cf 0x10641eb40e981ae 0x226452a8bbd14f6) (w 0xb9433b867911d2 0x20ac014884b0562 0xfe403e816082eb 0x1ff40d38ae900da))) (q (q (w 0x1e7401485591056 0x126c06b88691022 0x160a036c0e90fa2 0x21ec0fd81f51052) (w 0x6bc659873282c3 0x13c468e82171352 0x2d94171817902c2 0x59c12582e71be6)) (q (w 0x6dc0fac2b10ab2 0x21a407487d100da 0x35c01487fd1056 0x2ebc46980c080db) (w 0x181c27e84330106 0x35644d48a7b13a6 0x199c47488990c26 0xf4433b86790cf6)))) (q (q (q (w 0x5d430688ad1642 0x1ff422887d10562 0x5f443485591056 0x1e74013806d10aa) (w 0x20e06b88110052 0xe3c3bf845901e5 0x21a441587fd1096 0xa406b806d10aa)) (q (w 0x2d418c83ea81d3 0x127c72d841508e6 0x1ff407484590f6e 0x21540be88691056) (w 0x3a601480d700da 0x1ff407484fb05c9 0x5f443485591056 0xa406b806d10aa))) (q (q (w 0x1b40fa87d080db 0x21a441587fd0052 0x1b604181b701ae 0x20e5718d3510f5) (w 0x15ec16e85a30161 0xa2c0ab826881af 0x5d62d1877881d3 0x5d20fac5a30f2d)) (q (w 0x1dda0bac1f50782 0x374a0fac7950782 0xd721c7c3c111fa 0x1b843408665106a) (w 0x1d942d0879b11aa 0x11ec1c7878f0f16 0x37fc0ba817d03ea 0x203c1128db682eb)))))) (q (q (q (q (q (w 0x69c6ff85a10ede 0xad415581750f1a 0x2c3c52541758566 0x1df20fac225004e) (w 0xe3e2d08ddf1906 0x35c2bd85a31ac5 0x5d632e8175072f 0x222425683250981)) (q (w 0x96c33186610dba 0xc9623d809d140e 0x8da1e0c2211345 0x27458f423784e6) (w 0xac40ba87d087af 0x23520bac06d0052 0xc943cb43e18d7e 0x7d46e187950eca))) (q (q (w 0x105614e829b161e 0x9c11281a713ed 0x148453f852688a3 0x32f45a1853d05f6) (w 0x190c47489330e16 0x69c465863f0c82 0x5e40be88450fee 0x15e4272845102d2)) (q (w 0x89401381f508d2 0xba42a489e283eb 0x1aec474868112f6 0x29f467c86d50dc2) (w 0x5f41c9850911aa 0x1e2c3ca879708f6 0x10540fa84518f1e 0x15e424c893c83eb)))) (q (q (q (w 0x11a414e89930f6a 0x9c23d838f1a1a 0x7d43cd884910a6 0x8429241f58af6) (w 0x5f46238db713ee 0x202c11281a708f6 0x200c3f78809101e 0xecc2b581f50f1a)) (q (w 0x281a0fac0d70b46 0x16840fa438f813a 0x105603a883c83eb 0x2e3433d86431195) (w 0x1e224cc027044a 0x13ee4298ddf02fa 0x168c27d849908a1 0x15ec05844518b42))) (q (q (w 0x19e443e88b28933 0x148638d8b128a13 0x1b9440584031991 0x1e344048807034e) (w 0x7d43e8807508a2 0x5d60ba806d0052 0x1b20fac2dd0931 0x1b20bac175072e)) (q (w 0x4740ba40d781ae 0x11461c988ba872f 0x35c1cb85a3046d 0x35e036857b02ea) (w 0x5d6502851d121d 0x1b41cbc0390281 0xf040a0449981ae 0xa6c14e87b70efe))))) (q (q (q (q (w 0x1496036802901ae 0x8a4332835d0efd 0x28140ba86f90286 0x1ff415a82b310ba) (w 0x117c2bc84e51056 0x20fc29285a710c6 0x2044036884b0932 0x281442e414381ae)) (q (w 0x4543bf88250df2 0x14342598d7d146a 0x50c07f87b71b22 0x117c2bc882b0ffa) (w 0x20fc29285a710c6 0x2044036884b0932 0x39a4437414381ae 0xa445574175835a))) (q (q (w 0x76c25e4291874a 0x222433d828305c6 0x196c33088810cce 0xa943db81ad110e) (w 0x35c03683f90efe 0x92c2b282b10052 0x5d6158817483b7 0x120435282fb097d)) (q (w 0x160c2c28b430a6a 0x196c33088e91112 0x12062b282b1110e 0x171432d83ad1185) (w 0x17ec24081af1426 0x2d9417182170be6 0x92c2b282b105d2 0x2540508ac08903)))) (q (q (q (w 0x2d442c188a50a32 0x199c474887d0506 0x5d424086770cf2 0x159412585a710c6) (w 0x1b40a187d10562 0x212c408882b0ffa 0xc920a1c0d70052 0xa743db877f035a)) (q (w 0xc9405e41758536 0x50c42a817d035a 0xaac014806d1096 0x277c72f80d71022) (w 0xb74058856b10ba 0x21540be81750af6 0x35c408884b0286 0x215205ec02900da))) (q (q (w 0x6b42ea432588a2 0x2f41928e5f08a3 0x2044036856b02ea 0x5f42bd82dd0162) (w 0x50c42a847b0052 0x5f458380d71096 0x212c014814310aa 0xac429040bd81ae)) (q (w 0x339c1b885788287 0x5d61f6845f078e 0x39f2192c3770b79 0x12f21b8c7b71042) (w 0x87c05f811f03be 0x22b46db80d90566 0x222433d85a710aa 0x198444089c90c56))))))))) (q (q (q (q (q (q (q (q (w 0xf0412d88630cc6 0x2f41e8882b035a 0x2740b7829b0f6e 0xa4036829d0efe) (w 0x76c3e840bf81ae 0x22c06c40bf817e 0xe5c05841db812a 0x1b42bd82dd107e)) (q (w 0xe1419241df81ae 0x114420284730efe 0xb740d682890556 0x5f41d9856b0af6) (w 0x2fc0ef817510aa 0x35c014806d017a 0x15ec16e817506e2 0x77c05f80d7017a))) (q (q (w 0x178409a417580da 0x27ac3bf865b02c6 0xa41b983f904aa 0x1f4412585650562) (w 0x117c1f683c702ea 0x2fc05e89010126 0x1b606b806d03be 0x2a6c2e484450d3d)) (q (w 0x80423b8af5095e 0x161467c81db09c2 0xa144cd8b530b06 0x199c47486130dba) (w 0x22b433b867b0cfe 0x92c036885502fa 0x5d43e882b10aca 0x35c3fe882b1022)))) (q (q (q (w 0xdfc5c5406d8052 0x24a441d40bd8d02 0x186439980bd017f 0x156403a87f3102e) (w 0x35e27e840e817b 0xad409ac22906b9 0x5bc29482eb167a 0x186439986650d02)) (q (w 0x11642a741758ab2 0x5d43b282990f0a 0x76e324878f0f16 0x77e4cd8b950b05) (w 0x17cc33388e91246 0xb8c1748727042e 0x1e3c0b3861916ca 0xac412581d90c92))) (q (q (w 0x15640ed87d1054e 0x217a0edc02905ba 0x1e0414c87b90d4e 0x8947358db70fa2) (w 0xa40ed879f034e 0x26a45de80d683b7 0x116439981c905d3 0xc963fd882706fe)) (q (w 0xc9420282e70391 0x343a0e4c7fb104e 0xa144d48bbd083e 0x22042fd86670e5a) (w 0x2edc5e38b650cb6 0x92c0b388b30cbe 0x15640e487d10562 0x1fec413879b1bbe))))) (q (q (q (q (w 0xa42d681db10ca 0xc960c889da8393 0x1c9c33388e903bd 0x77e12585590c32) (w 0x72603689e50391 0x36dc334814f0ef5 0x168c0e44371844a 0xe405f88408393)) (q (w 0x76c26a895f036e 0x1d442040bf80da 0xdce0e481f483b7 0x26a45de80d70ef1) (w 0x1f443d887330532 0xa4158845906fe 0x35e0d3881f0fee 0x1e921bbc679191d))) (q (q (w 0x22421cbc76d0532 0x128c3e843f9924a 0x1ec43bc807d0532 0x32ac5fd840509fa) (w 0x1fdc40f80d7034e 0x1f62ac80290f2e 0x35e523809d1521 0x103e4a1873308d9)) (q (w 0xe5c222c1a706fe 0x156403381a701ae 0x1ea414c877088db 0x120423684da8903) (w 0x1e43e880d7072e 0x5f42ac8067034e 0x19e03684070052 0x284c5e580651259)))) (q (q (q (w 0x6bc34086650c5a 0x291c04e80d70e66 0x1e1414c8765072f 0xad415984590fa2) (w 0x1e3c014817d0562 0x393c3c2446d8f16 0x14a417381670eca 0x1e3c3c5846d115a)) (q (w 0xdcc1d9807d00ce 0xd0a033c1c90052 0x5c499807d95fa 0x69c448839b0cf2) (w 0x5c376807c8687 0xa643c083b910ee 0xa418d83430f72 0x1f443ff882f00da))) (q (q (w 0xa40be81a700f2 0xf3417b81ba80fb 0xd0c1cd8093061e 0x14120ddcb1f1122) (w 0x275434183610a46 0x88c2f98b250982 0xad415986ed0df2 0x1e0420288771b6e)) (q (w 0x217c0dd87b90532 0x1e43e8807d07a2 0x21940be81a7099e 0x20bc3ff88570f3e) (w 0xa41b9840700ce 0x2fc0e4806d063a 0x1fdc1bf832480cf 0x1ccc3328797108a)))))) (q (q (q (q (q (w 0x156439388e916ae 0x13544af837280fb 0x19e0368067017f 0x1f420ddc2210f35) (w 0x39ac6db86db0cd2 0x16846978c1b10a2 0x7240148797034e 0x1df2192c0670ad6)) (q (w 0x370c1b887b507ae 0xc321a1c29b053a 0x5f41a187d10286 0xa6c3c2430d8052) (w 0x1e6c0a1814f0fa2 0x168418687950f32 0x2fc0338029064a 0x43c08f40bf80da))) (q (q (w 0x1d941e0879a821f 0xa6c14e83430f0a 0x1e62186c02902fa 0x23a443e8af31166) (w 0x13ec45686770cf2 0xa418687d10562 0x19c0e485a1064a 0x72614e80ae80cf)) (q (w 0x2fc1fd88b700cd 0x2f420a406780da 0x2f60ed80290b5a 0x19246ef81311285) (w 0x2f42d6840d1362 0x217a05ec06d0052 0x1e0444e87b9029e 0x69c7358db70fa2)))) (q (q (q (w 0x16b443282250052 0x136205fc0bd0f3e 0x21142dc8c7b06ee 0x69c2ac881b0fea) (w 0x1f46fd8a7a8263 0x10a0edc1a700fb 0x24c6de8223067a 0x10bc22184330796)) (q (w 0x11ec06b85e711f2 0x15ec09881db02fa 0x69c2ac8029019a 0x69c03e80288087) (w 0x206c3fa853680fb 0x69c021807d059a 0x2fc0fa84070052 0x116401f404380da))) (q (q (w 0x11ec16687d11cb6 0x1e5c3ca817d0286 0xa4021878f0f16 0x148c03d403f817e) (w 0x6f437086f90992 0x320c6db88770042 0xacc15a847b02fa 0x1ee1a889428087)) (q (w 0x1ffc417885f0086 0xa423d817d0baa 0x1d43cf81a7109a 0x215c03681f5080e) (w 0x302a01fc0bf007e 0x69c2074043870e 0x1f63fb881f10ee 0x6f413480b5047d))))) (q (q (q (q (w 0x2f2c1a384cb0372 0x1c9c39988930d02 0xc3c03e8a47088e 0xaac15887d10086) (w 0xa42bd807d0c1a 0x7d403683fb00ce 0x1b1c2228e0c8087 0x10c3bc876d0ee2)) (q (w 0xfc0fa855907f6 0xa405e8b0f00da 0x1f603281248087 0x199431681531796) (w 0x36ac39981af0cf2 0x291c223809d01ae 0x1e2c3cb87650a52 0x2f458780430f1e))) (q (q (w 0x1d244a140438052 0x1b46dc83fb034e 0x1f4454e8b488263 0x1e120a1c2ab0562) (w 0x22b417381671b2e 0x1e3c3c587970286 0x19c0218db90262 0x1b401f80bd03ea)) (q (w 0x17ac0f240438052 0x13042f9812506c2 0x88c15a862b164a 0x198c376842f0426) (w 0x21dc4a18db7080a 0x27458f81a71702 0x1ffc41783fb0f02 0xa442b817d0f3e)))) (q (q (q (w 0xfc05f80751082 0x1ea05ec04300da 0xfec05e811b034e 0xfc03a88410f3e) (w 0xd4a01fc04300da 0x168c01f40438612 0x1f4203dc1f500eb 0x33415582b101d2)) (q (w 0x11a46f640bd8052 0x39ac6db87d10ef2 0x376c0d387b109ca 0x214c60d8851029e) (w 0x2cfc22940bf8052 0x211c57181a71732 0x114a074c6df0fea 0x3a840d385611732))) (q (q (w 0x1aac36f80e912f6 0x1aec47489330c86 0x19dc33c867b0cfa 0xc740148225188e) (w 0x11ec2ea40e980da 0x5f407488491bbe 0x3a601483b3017e 0x1e643cd871b135d)) (q (w 0x2f407487970f2a 0x1ec2d0802900ce 0xe7205ec075007e 0x562074c2ab0562) (w 0x1442098c0af18b6 0x11a46dc8579113a 0x142462341318262 0x4c43e884fb044a))))))) (q (q (q (q (q (q (w 0x19c06680e9017e 0x2f42d0807b080e 0xa403a806d007e 0x1f444678afe817f) (w 0xa406680e90262 0x1e643cd817d00da 0x19c01480bf0f2e 0xfc2d0840700ea)) (q (w 0xfe03d80bd00da 0x5f41cb4067823a 0x19a03ac2b3056a 0xfe036803f126e) (w 0xaac158857d0fa1 0x1f41ae4067807e 0x1a04332862d05d6 0x5bc463844d0e66))) (q (q (w 0x11c0f6407b8146 0x1ec3bf80670532 0xac415a82b30fa2 0x7543db823d0ab2) (w 0x1e7401c88630146 0x1ff441580290e6a 0xfc0794067807e 0x19e44b08c3080f7)) (q (w 0x28c01f882b0ffa 0x21c041407d8052 0x1ec0b481790fa2 0x1dfc03e82e505c6) (w 0x156442e806700b6 0xa439a80a303aa 0x21a401f87fd1056 0xb9a02dc03f107e)))) (q (q (q (w 0x1ccc174406788b2 0x1ff401481a706fe 0x227a03dc03f1056 0x6bc126843b0dea) (w 0x96c12a8125023e 0x14ba03ec6650c5a 0x11cc25b819900b2 0x13942a385150b02)) (q (w 0x1d0453d89a9085e 0x17c032807d0e66 0x3342bd82dd10f6 0xe8404e816f0ab2) (w 0x218c11e806d09a6 0x19c3db877f02ea 0x1e7401487fd1056 0xe5433c407d807e))) (q (q (w 0x1ec03e82eb1b6e 0x22743bf816f013a 0xac415a82b30fa2 0x1edc036805b0802) (w 0x1ff4415886900ce 0x12da03dc03f0052 0x196c0b188e917a2 0x22743e888b300f2)) (q (w 0x218c3bf83a108c2 0x10040d38649080a 0x19c3db806d00b6 0xa43fe882b10d2) (w 0x77a02dc07b007e 0x19c10b87231246 0x59c17182e50ffa 0x584014803f1056))))) (q (q (q (q (w 0xb941718b6502f2 0x22743e881670496 0x1ec02d85290efe 0x21a403387b70ab2) (w 0xfc01487fd1056 0xac403a853280b7 0x19c3db805b10aa 0xa43fe882b10d2)) (q (w 0x59c2994075807e 0x1edc03a82e50c1a 0x21a441587fd00ce 0xfc02d885502fa) (w 0x169c16f405b8052 0x218c02d857b05ba 0xe601f883f0072 0x35f4033c0af18b5))) (q (q (w 0x1edc3e88ded0a1a 0x33404e83c113d6 0x117c014816f0236 0xfc02d80390802) (w 0xfc02d814100da 0x15ec16e85bc80eb 0xec087407b807e 0x36442588c10172)) (q (w 0xc741f78c8319c2 0x2c7c4f5803900da 0x198c36e862b1392 0xad42f9861d04b6) (w 0xfc107882b080a 0x5bc04e895b043e 0x7241e5403b8052 0x1edc0d6803b1042)))) (q (q (q (w 0xe402d80cd0536 0x5bc04e89eb0fa2 0xfc03a88550052 0x6b46f584048077) (w 0x5bc04e89eb0fa2 0xec72f803b0052 0x15ac03a807b0a62 0xee01f803900b6)) (q (w 0xfc2d380ff10c5 0x11cc51a407580b6 0x23a4142858501fa 0x24c452865b0cce) (w 0x35f42b2824b18b6 0xcac44e846b0fa2 0x1b420080750f6e 0xe401f803b0efe))) (q (q (w 0x6b403c406d80b6 0x5f402d829d0fa2 0x1d601f88550052 0x2a7423982ab08a1) (w 0x15e42de8507085a 0x1d40d680790fa2 0xe143bf857b05ba 0x15ac01c83b30076)) (q (w 0x2154014817d00b6 0x1eda014c03f00da 0xe1403680291d22 0x15ec16e803b0efe) (w 0xe41d9856b007e 0x6ac12d402980b6 0xee2e480398152 0x26e201fc24b154d)))))) (q (q (q (q (q (w 0x1574473405b92e2 0x3042e8867280db 0x1e62248e0280eb 0x1ee5be89c5176d) (w 0x26da03ecdb50f61 0x28f2041c14500ca 0x8415e809700ea 0x1d6014804b00f6)) (q (w 0x212a03dc5030ae9 0x2002043c855151e 0x25e3fe87f70b2e 0x14f205ec1f9136d) (w 0x112403d40bf840e 0x24245b98bb480f7 0x2662060cc4b00f2 0x112405181790452))) (q (q (w 0x52458540e98f82 0x35ac42a40f3827e 0x47605a8e1e81ff 0x4c62cd859710c5) (w 0x229c39681691ac9 0x2d4331888101b2 0x28c2a683eb1592 0x5063e08449086e)) (q (w 0x36820a1c55b007d 0x50c484414f827e 0x3a40148141136e 0x53c3e08449086e) (w 0x50605182ff0c22 0xc640a081f30a59 0x1234415831d0a62 0x50e3968b728283)))) (q (q (q (w 0x2abc4ac898f1102 0xa42e789b70abe 0x25fc3db41538146 0xaf443e89870cde) (w 0xbac4ac86790fa2 0x12dc0b181530452 0x20ac051802908c6 0x8a44ac415986aa)) (q (w 0x5bc37e81530fa2 0x28c0ac877f022e 0xd541a7882b0262 0x4b409484b682a7) (w 0x1f4414486fd022e 0x15402c8153055e 0xd3c1cf852d03e6 0x45e09885310556))) (q (q (w 0x30633d872d0181 0xaf426689f30cdd 0x30444086f3155e 0xcdc4a441298052) (w 0x66415484b7066a 0xa2437e81150852 0xc3c09482af0fa2 0x122c0f9805500b2)) (q (w 0x3346be852d082e 0x14c42b582ab05ba 0x21740db85151056 0x50440883f5022e) (w 0x30208bc48d0262 0x36ac33c412980da 0xa404b8116825b 0xaac24d80871096))))) (q (q (q (q (w 0x2aba043c597063e 0xa44db80c11102 0xbfc35e88f2812f 0x24ac49c853c822f) (w 0xcc1a082f71bba 0x7e402e81171022 0x3cc04b81f3040e 0x11cc24784b50966)) (q (w 0x28c2b582ab0b16 0x1f0421b83a50a62 0x1ff4098882b01d2 0x217404383d10636) (w 0x3ce0a680f2822f 0x21c414482991b69 0x33408b879d04fe 0x1dfc155802905ba))) (q (q (w 0x25c15687d1089a 0x3a405183a501e6 0x1f0421b87fd1056 0x14c42968131010e) (w 0x20ac074809703e6 0x10dc05180f30ffa 0x4c404383a50f82 0x20ac06040878b2e)) (q (w 0xfa04bc72d00da 0x35ac71c403f8abe 0x1e5a060c08701fe 0x207c1558def178a) (w 0x35ac06080ff0fee 0x1e41b64087810e 0x30633c81a51132 0x4a2074c4f111fd)))) (q (q (q (w 0x2f143d041178e5a 0x20cc2d688670cba 0x35ac42c886b1002 0x21a2043c029010e) (w 0x4c642b81298b2e 0x9a20a0c1a30381 0x1c6424440cb8196 0x5661cc84ae82a7)) (q (w 0x98a0b0c08710d1 0x2d411480751aea 0xaac0a780d9136e 0x21c014882f0146) (w 0x374454f87b880eb 0xa0403a86130cf6 0x59e0be80870556 0x27243cf898301b1))) (q (q (w 0x2abc4ac8663044a 0x5d605180870556 0x184c1df8b5b01b1 0xbac33c867b10fa) (w 0x28c02781f90e42 0x2872027c0870ffe 0x1e0430881998882 0x1f4c027816700ea)) (q (w 0x28c2ca886502ea 0x21c0b0813102fa 0x1d601489f8809f 0x30d2098c161010e) (w 0x19e439081678dea 0xaf441a82290cde 0x1ffc4178029136e 0x2e442fc41a5810e)))))))) (q (q (q (q (q (w 0x2d045b5854b1106 0x21f444283bf1592 0x1c8417586790d02 0x81c0fc81ff12b6) (w 0x21940ba8131034a 0x3cc3ff882f0b2a 0x13c0438161074a 0x2e043cf404f8146)) (q (w 0x13c0be80748263 0x54a027c08702c2 0x36203ac8d50046 0x164442a4153965e) (w 0x59c33c4161809e 0xaf441a80190cde 0x2d3200cc029136e 0x229c2fd8d8d172e))) (q (q (w 0x256432d866300d2 0x53c00c8aaf0496 0x6605180dd01b2 0x19e443e83bf16b5) (w 0x230a0b3c72105d6 0xccc32d8af90ace 0x26dc1df824d0752 0x7e403485fb1b1a)) (q (w 0x53c06c80dd02ce 0x1ff441580a30052 0x5d614e8a8082cf 0x2abc22087d10efe) (w 0x59c308887d143a 0x59e0b0804f0146 0x21520d2c11d01b1 0x13c2c8816702fa)))) (q (q (q (w 0x69605181a482cf 0x25644b48069164d 0x6943e882ad0496 0x59c1d280d901ba) (w 0x6963fe882b0146 0x16c0fc866f0579 0x2b24557892b05d6 0x184c43e88850cf6)) (q (w 0x3cc01481a50c22 0x1ff40b380a3074a 0x59c0be816082cf 0x47608e882c82c3) (w 0x387a0b3c1ad03c5 0x16340b041a59a86 0x8844ac404f809e 0xa7415287d50f76))) (q (q (w 0x2f2c0fc801882c3 0x200441986790c22 0x660be8029009e 0x6e6027802910d5) (w 0x1b0444e81ad0f75 0x287455789b90faa 0x34ac051801910fa 0x27e4027886d0b42)) (q (w 0x6601480870372 0x92c41a80bd1795 0x10bc50e8a4d0cf2 0x28c07981610af2) (w 0x27e42d08d2b02fa 0x21c027886d1066 0x6e400c83a50052 0x32e4c980ca817b))))) (q (w 0x1a411282911181 0x92c4ac8a4312d2 0x3cc06587d5055a 0x1684695817d0146) (w 0x33405e857713f2 0x21c43688330556 0x6e400c83a507a2 0x2f602780290f06)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,222655533957124),(1,23576857594766550171230217),(12,387356301560635417),(15,139653010686105),(20,1040449),(21,1585320401456996369),(28,169330495299589),(29,14648101949944287830034),(30,8117522257817988202537),(31,68724980146196),(33,119861063262405),(36,846773498580009104),(39,1148464638586249241),(40,1824000733125787664),(43,136897721016344),(45,119997251173945256580636697),(46,11678236816),(51,9335038908376978522264),(53,4612122914322903146513),(54,208915598630997),(57,1134990127547465752),(58,32154441122051120193081874252568022364713348440073),(60,1711436585461522509),(61,1711436583582408749),(62,94566456492076),(64,72845197015620544632070284),(65,311984466277949303550399176717),(67,562996687028084761),(72,129660319644891343849947155),(75,69789500125808954053707957425248911385),(85,8255275044),(88,1144037464883069055),(94,382841706682482713),(95,13577312604385979007023),(96,6510963001937298253078654823473172),(100,4169459615996702228553),(107,4686035998004377526297),(113,1139540462392418461),(114,1531277205459083293),(116,4612194975767178117152),(117,1878069770600030228),(118,53170702022773452153584752933015273488),(119,12987079838376621940768),(120,828757450534666376),(121,3210102798631603216404),(127,1117015861279498265),(128,12617996332615760076831),(133,16711630906),(135,47193313712719480935624310020183834636),(137,999920078253449373),(139,69787005359708681216404965879605084185),(142,84634216054728096437772313),(148,140204645818492),(150,176480005619732),(152,1387247234970517524),(154,6247261955950081731981796066967581),(155,3925104036995127626244710827449228681306947600),(158,96725650673923516201844767),(160,1333091881000968230),(161,69787005359710192373724520713378209822),(167,1261042532360593428),(169,1261112351416066068),(170,195721458982980),(171,117658147291287),(172,12987016787981905428497),(173,1788098381286285341),(179,1351139265060642828),(185,109964384665773),(186,140204712616093),(192,193137990638882247014594314256),(196,106114550341785),(200,1788098381286285337),(202,68727664902180),(204,1878054376631934996),(205,2535563673064669874981210394181648),(208,10920688689159931633669),(210,140202095370392),(212,15237839323846213779529),(220,1116939441194655769),(221,8855193795855399624744),(230,8032705744873831707122461506551840),(231,1612349146650894383),(233,27404360062709763976092039114932252269254893764612),(238,2157984220444107820639663619898096691382187955825542406162),(244,1062955627482316973),(245,1540282205959020614),(247,195720653742157),(257,105564391079973),(260,1603332600339136533),(261,1878070871991263261),(269,162730942472230),(277,193137990749621265949394190352),(279,797232253143072912),(280,869297544299389085),(281,132503030833310),(282,106114751733918),(283,76776124719549716574675113),(289,9335119974268373672000),(290,7248166948),(292,616552174903250295986323980328),(296,2176900465876313210888),(302,1008901434823671866),(307,104465953972377),(327,106390158108042179981795401),(331,42208019498031710403140963465357033632),(337,14093884496544566927454),(349,106394622611929981703143456),(352,106115691405456),(353,170159961016954812772403817338100926398492),(355,12953575568),(359,534855084076568316182245810279),(361,140200350539951),(363,17114194070),(380,1135008271435792470),(387,11953868503918762827780),(393,179226167279687),(394,572025878663061589),(395,4169347002364974145561),(396,1638599),(397,1753287),(409,6174711827),(412,21542281236),(413,4021768550024430632964),(415,21542871085),(418,1144017120226426924),(421,14942340130748496445506),(422,139103053717532),(428,1585320401457225760),(430,93090166099664811329822736),(437,8560262144282467025032),(438,8458074323887858613783090182651908),(439,76775977033002188277350598),(444,37783433377468488107073609),(449,12953567401),(450,1117014211944939548),(452,4169401056556356968473),(455,162147180717744136),(465,76473265913200372505485376),(472,14647120165776485146642),(478,20669693971),(479,20670226451),(480,508942495040905241),(481,50583239540741),(496,12654975394655268053024),(498,55615273684231053514563669),(508,1391648022005620768),(526,21104030014091276007129770010742374425),(530,124826092304153396034289690),(533,9408911454712460968123),(540,990909029432852621),(549,169330495266845),(558,139104865722396),(562,1441253042338406429),(565,139101979648157),(567,1135030266232471708),(568,13577312604388260913200),(577,465523891983550745289209698727642060161028),(579,14462814860124271362078),(580,12913288357382577635358),(586,1144037465621479638),(587,1144037465621479582),(591,136351992619036),(593,68724980146212),(604,6896781870461943915561599875039257),(609,8523849773),(610,186923151433747),(625,23891640387),(629,34155733365229987962232852),(645,1117025214645616684),(649,866596112463541223880080810014),(653,563003285574426653),(661,13503584177088541573166),(662,16108085422),(668,9298023798844256944169),(671,1535780805556273184),(681,563017031214391337),(731,38387896287284599861051454),(736,213859440934916),(737,14352044320389790793794),(738,216058464190468),(739,155585324662788),(740,218257487446020),(741,220456510701572),(742,14794766178158820032578),(743,1783468336479453200),(747,27985281060),(748,4612122914325050720276),(749,3481897),(750,3449173),(751,3547417),(754,63473212944551049206940270580138754064),(759,3350797),(760,1751943139087859728),(761,1765453937969971216),(762,14757800630218742456338),(763,16711491607),(765,1842015131635269648),(766,229256362344498),(767,209465153044530),(768,25389877308238927444983812),(769,3394583760616230035526),(772,1657386792661819437),(773,1860056472676524070),(777,3449113),(778,118210453528729),(780,208915598884977),(781,1080965075907248214),(785,1139531666635063469),(787,3416349),(788,19126321172),(789,3514653),(790,3547421),(792,563003285842878534),(798,3350823),(801,3449129),(803,3547433),(804,69827377897513),(807,3481901),(808,3547437),(809,1582191371073769806079466642997252),(812,34155733455309678701813796),(818,3547445),(819,3383611),(822,3547451),(826,309517956961044677848062902276),(832,3547457),(835,3252549),(837,3252551),(841,3449161),(842,3481929),(843,3514697),(845,2292174757820739162940198795452420),(847,14610298737421724516418),(848,64986884103286065670234272),(849,3481959),(850,15053020595190753755202),(851,572019281995604009),(853,3481969),(854,3514711),(856,195720318197833),(857,37783433354953238615048212),(859,725165861937872960),(861,3383639),(865,14499618272979467206722),(870,2535581007851886648684505523953694),(872,1080956277935153192),(877,572019281995628589),(878,3514721),(883,3449189),(884,3121509),(887,227056533954630),(890,218257487716356),(893,120409476784285),(895,58337681405925716353327257),(897,869297544030847129),(903,102815948415129),(906,563017029805293618),(907,97318390276254),(910,50776581704429685593735172),(911,85838345315541998721253396),(912,292760366205837317),(914,13577312598339336282157),(916,169330495340549),(917,13577312604387119833129),(923,195720317870121),(937,9187469421996084478036),(968,15237839337042702377063),(981,59485244978701538780169258279117537284),(991,114859316620732015485157405),(993,4612194984565083340848),(994,20771479616323562120388180224109690907),(995,14832803997),(1000,1523770),(1016,12618036868861838114889),(1036,136903493492905),(1040,139104865722581),(1046,10330613577174810304534),(1050,1441214009675620369),(1079,1441214007528112173),(1081,12987016787980898795549),(1082,1531274456545771593),(1084,169330495266841),(1085,277322144661395775844646109200),(1086,3416373),(1087,208915598770235),(1088,3449141),(1089,32039854985043497655091204),(1090,3416405),(1091,20670013476),(1092,3481957),(1093,2924853),(1094,20737523748),(1095,1121506819946389657),(1097,3383655),(1098,2941285),(1099,828759099802067089),(1100,3416445),(1101,3121473),(1102,12550774941),(1105,209461327675424),(1106,20670013460),(1107,3514709),(1108,3121461),(1109,4612235516961729503252),(1110,1441205211435089945),(1111,9187455939787927240776),(1112,20669939753),(1113,20670013481),(1114,20669939757),(1115,136903694819497),(1116,169328146489385),(1118,71333744629234673265148061),(1119,7140254960792178717257078313394245),(1121,227057339088946),(1125,162730942472200),(1130,12987016787982039982112),(1131,4169428079254438486036),(1132,12987079838376689066016),(1133,37783433354953238614671385),(1136,1878051627852922900),(1137,1507391),(1140,3383679),(1141,12986944728738130567197),(1143,38387896287285699708436560),(1144,563012079049842696),(1145,12618036868861838139465),(1146,34154847935028547320840217),(1147,196819964190787),(1149,1121523864859771033),(1151,4612172457769041264672),(1153,1013428677709635732),(1154,118761551200325),(1155,14362804376),(1156,262470492037476332792386404368),(1157,7464206541237490807727533867794462),(1158,1121515618522562712),(1160,111225861386506744732852297),(1161,176477790969876),(1162,38387896273767753061204048),(1163,34155290643373868200525849),(1164,119310501748822),(1165,116556689047636),(1166,14610172622886114959385),(1167,119310501748820),(1170,2629941),(1174,85838345315523856779345932),(1176,1121506820483260569),(1177,3416421),(1178,3023205),(1181,12987016787981436035104),(1183,1607853794636169308),(1184,486439342995816516),(1185,120960776314916),(1186,37386751082516),(1187,4612235510914080219156),(1191,12986944727638283100185),(1193,23958347812),(1194,208915598639163),(1196,292766414593589268),(1197,292760366474330132),(1198,136904768684201),(1202,187470088273940),(1203,140200283406486),(1205,106115422945430),(1206,12987070831176964505632),(1207,210565000568940),(1209,1139529467276009620),(1210,12986944727088527310875),(1212,1121519460839850048),(1216,120409141239965),(1218,12617998511),(1222,13577375657532561612880),(1224,12101528030949210136584),(1226,208915598639155),(1227,8254947364),(1229,11585127269531094761514),(1231,1477220814650114065),(1232,1540282755446382614),(1235,169882936098924),(1237,13577312604388260847633),(1238,563017029805178916),(1241,169328146284549),(1242,63478101039937523131317251726358560809),(1243,38084041293694983142096912),(1244,169330495225881),(1245,37783433354953237272592409),(1247,14429913241),(1248,99136086609449551411879961),(1249,169328750469161),(1252,3514649),(1255,1531270608053633049),(1258,7261375016048953841811329164492816),(1259,118210252177561),(1260,16711663769),(1263,4685981958111478079561),(1264,12617996332616565383199),(1266,136904298799273),(1267,1603340846676647972),(1270,3578961118364252184596),(1272,1441187619047448601),(1273,218256145448999),(1274,12987016787981905764384),(1276,136897654390880),(1277,2398292924906760044552),(1281,1144009421564100636),(1284,24181209923199609956630536),(1285,228702781161504),(1286,563017030879117380),(1287,106114751766686),(1289,762594640688454134413639417860),(1291,76775977073509290317160557),(1292,4612235508165166907412),(1293,37783433354950489835978772),(1294,229254349103124),(1296,1531291499445788692),(1299,12544168821173281562629),(1300,25569361956),(1301,563009333223645220),(1302,37783433282889047305764884),(1305,12101501001654192971784),(1306,1139532766214004890),(1307,139102986403949),(1308,225197575232471060),(1309,225197575232454664),(1314,1844818536304402923528),(1315,1711437685778554909),(1318,414377900465602580),(1320,911231472499369449473763582060),(1321,8117409660680814141588),(1323,1540284404982276166),(1324,169328750395412),(1327,140200685936793),(1329,1441187619047579689),(1330,23891640365),(1331,7969961814928219381896),(1332,17114325136),(1333,68726725247012),(1335,995415928669397190),(1336,208915598639149),(1337,1531274456680013844),(1338,1603328202158407701),(1339,314470926228473253214418092048),(1341,208915733127260),(1344,17114300603),(1347,1121518367435964569),(1348,103365905588333),(1349,12752068761),(1352,25568772116),(1354,106115624018070),(1356,124829560836994051875938407),(1361,12550865071),(1365,46850487745575044143079474),(1366,7121289991998519247008),(1367,169330495414297),(1370,14021056788618216644628),(1371,1612358493171146790),(1373,314473947325474125028840947728),(1374,210565000568945),(1375,1819512526661320747),(1376,32038969397195177791209476),(1378,2695449),(1380,169330495340569),(1381,16711688250),(1382,2695465),(1384,139104932053056),(1386,10920801280799883427865),(1387,10330613552982870097937),(1388,314468810091802611547631894544),(1391,195718774595620),(1393,14093884496544566927422),(1396,46734143463449),(1407,14093884491596093177915),(1410,229253879201817),(1412,62129789337645),(1414,14610330273065281896514),(1418,486432745120645188),(1421,2271892346101135253292025345753104),(1423,292758717542432788),(1425,169333045362708),(1426,23891640361),(1427,215425143324316050159313223684),(1429,119860459208768),(1432,56826376431345803499569292),(1434,968380035106193552),(1435,210564664672306),(1436,115462746521867953882996756),(1437,62125762781204),(1439,1657394489444884528),(1440,1531277205727518740),(1441,195720653922340),(1442,208915733127281),(1445,973128469445624129426561712164),(1448,1720444884227678255),(1449,1720444883153936415),(1450,227057338966066),(1452,1720444884831445023),(1455,1441205211435089949),(1456,169328146456596),(1457,1441187618846269481),(1458,1441187618846138393),(1462,95668317429913),(1465,63140865380785613009205485411976486942),(1472,20669866004),(1477,1441214007528112169),(1481,990910679572783257),(1484,1333091880732401669),(1489,1612350796187099206),(1490,6936768500367501779093),(1491,56494339979131811298546373183506907152),(1496,14093884496544566960190),(1499,1441187617638129681),(1502,25502392427),(1503,762594640688512690005223874576),(1508,20937633061322780924492008588056928279),(1509,1441205211434975257),(1510,11806353092075116109849),(1516,37783433354953238614933524),(1517,34155954825249611298766895),(1518,99136086636484344456749124),(1519,1531274456545771545),(1520,37783433354953238749290521),(1521,29319956398876568391630864),(1523,215510050996295),(1525,195721458720809),(1526,169882935853115),(1527,563003285439995929),(1528,309521885637894514068442071081),(1530,4612235519711716933712),(1531,14093884496544365551703),(1532,68727664943140),(1536,1121514518205628585),(1537,3911101602428973842436),(1538,169328146358297),(1539,990910679573168328),(1540,196268530106393),(1541,1121518367436087494),(1542,3166831055063889969479783024677033544958214148),(1544,3136239260595223003161),(1545,2941249),(1547,176480005865580),(1548,34155733486834876093431840),(1549,8855446054062535483441),(1550,792346913925993517147199242249),(1551,1441205211435089951),(1552,959377234703098004),(1553,118761551626388),(1554,89464679944441726964629529),(1556,314473646385435442063679873072),(1557,10330613546385800347668),(1558,1148541614467752134),(1559,3579091735399373479965),(1561,46733807919129),(1570,4169459615997910188102),(1572,120960776314901),(1573,208915598811243),(1575,3578997151557035933713),(1576,1657386792661680173),(1577,9408960992110882373816),(1578,13577312605487772540976),(1579,195721459277865),(1580,1720444884026638427),(1581,1139531116745236628),(1582,101166412267569),(1583,11806425167262682259481),(1586,8855446078255549882480),(1587,4612172460518827106333),(1588,519972560441794387891579454375608294162448),(1589,118761551593565),(1591,1121513418694000809),(1593,1612358493171146822),(1597,1032479776197312552461947666457),(1598,1788098381286244377),(1599,118761551200349),(1604,37783101313557162728202281),(1605,262472608284899501994368417808),(1607,1441205211434917905),(1608,37782510914156315542044713),(1610,980563363679120083354257047618),(1611,208915598630941),(1612,208915598680155),(1613,65289853441461269392728214),(1622,136904835653801),(1623,208915598762029),(1624,1121517267924459668),(1626,1121523864994226360),(1627,2435177405305369804804),(1628,1585320401456734217),(1629,1657386792527208457),(1630,195720318058537),(1633,196819493986351),(1634,118211795796121),(1635,119696643086575925438324768),(1640,3099395317541934088196),(1642,195721459277892),(1643,208927879831597),(1644,23891681325),(1648,12987079838376621506589),(1649,169327542345747),(1650,114860497212369227316109332),(1654,116558433329173),(1655,127555698237585),(1656,4612100396325705908244),(1657,28253716516),(1661,1715941284600668198),(1662,1121512868400726100),(1663,1121512862964678720),(1664,136896714637376),(1665,136902150701168),(1666,38388006967742994066366513),(1667,14093884496543492849695),(1668,195721459277860),(1669,238048227131412),(1672,1121512863769985088),(1673,1121513962476322880),(1674,136904298070080),(1675,136897654292544),(1676,136897520074816),(1677,1121528261563613296),(1678,69827377897508),(1679,864785694039261233),(1680,7822284272946888998961),(1681,1121490873671974956),(1685,1121528257067319408),(1688,17114292408),(1691,314473646385412920766337007666),(1693,16711688379),(1695,66497856833787026402918545),(1696,37783101291036415141134358),(1698,196271215050844),(1699,972894627433521260),(1700,1121523864859771032),(1704,1507487),(1705,7248166957),(1707,3911115110478741282834),(1708,119697676230361337695944770),(1710,12986944727637813633041),(1711,67402300466009932905021520),(1716,572019281995890733),(1717,68725986992153),(1718,9372080965826292391961),(1721,118761550553109),(1725,980545228758610014862758510622),(1726,16644784332),(1728,12953542825),(1730,7248240676),(1731,1121528812662235320),(1735,208915598680141),(1737,563000534915981332),(1739,11611119674),(1740,1652863947285708816),(1741,1720444884831944751),(1742,980486294067751773994257760301),(1745,2576145826152753955805151369764905),(1747,7121298999746992775321),(1749,229256563752980),(1752,136347898478688),(1753,136897654161472),(1755,292760366474305561),(1760,37782916796572980434305056),(1761,11544100901),(1762,572025879736934448),(1763,58033125323457012657889344),(1768,11806425167262682292249),(1770,14093884498192760496190),(1771,68010268680586249578479773),(1773,4685981960860659482665),(1775,131952670539813),(1778,136349643087893),(1782,1139540462862295213),(1783,16711663785),(1788,1711436586065731629),(1789,118761550749732),(1792,12953551035),(1794,51177569943143069548394864584169750532),(1796,27985322029),(1797,1121512863904530516),(1799,9408960992110882259113),(1800,169882936098929),(1801,9372067513853228417064),(1803,140204713115760),(1804,940872213290194412119412326404),(1805,14020660539480905588858),(1806,11401222881014149259386),(1813,111225344864155832655814697),(1814,65289410679056260041703569),(1815,905319193217540233),(1816,136903627686041),(1817,140199075192976),(1818,972894625889878037),(1820,140204443566176),(1822,9298028311789867204636),(1826,14429790361),(1842,28683330110119763132729663893048109453856804610066),(1853,229253879242793),(1869,227057674633275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2296215 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199431681dd05d5 0x19e436b824b08ea 0x293461780f30d72 0x20cc5ef8333143a) (w 0xe94014804f1002 0x110404f816f0032 0x6e4014808713f2 0x1b45b94019817a)) (q (w 0xb94171816900f2 0x21e44c8e1a809f 0x365a05ec8a30add 0x1edc04b8881155e) (w 0xb8c4378169042e 0x25e3fe801905ca 0xdb40d5889d00f9 0x26e455780790fa2))) (q (q (w 0x25c33c887d1132 0x20ac051849b0052 0x166c3bf88630ffa 0x165407f407d8b2e) (w 0x153402d89ce812f 0x247444085dd1592 0xb8c0b48217022e 0x207c3fb801905ca)) (q (w 0x289c1b6405b9ad6 0x26e456480790a9a 0x19e443e88851132 0x207c04b8c6500b6) (w 0x1f46b580a30fee 0x4c202dc3b3019a 0x20b405a896704e6 0x19ec085887d0c26)))) (q (q (q (w 0x21a41728c110cf2 0x28c094885702fa 0x1f4202dc01900b6 0x279a03ec0191822) (w 0x5f403e4097835a 0x22b442a40cb8f96 0x32c55788810cf6 0x184c08e40cb8032)) (q (w 0x32c42a88ad0cf6 0x6402d858d0b22 0x4941b4857280b7 0x3ce2268daa8197) (w 0xb9433c859110d2 0x3fe04f801902de 0x19e407f819910a9 0x27c0b7801905ca))) (q (q (w 0x2c1450540ff80b6 0x165c07f411785fa 0x49609682e4823b 0x202a094c59501fd) (w 0x641398c01022e 0x47407f805b02de 0x306c19c82e081ff 0x5bc00c80ff0f2e)) (q (w 0x4a408e805b013e 0x6448982e481ff 0x3fc220809f02de 0x5bc03e40ff80b6) (w 0x16c06680ff034a 0x1a04396804e80b7 0x13e00c86ed0dce 0x16b442c85a11ad9))))) (q (q (q (q (w 0x1f6014805b10d6 0x6dc50b86b11c25 0x20cc4ae89f9009e 0x126c03e88671002) (w 0x16c014886b07ee 0x2e2c0608916809f 0x219c40088330032 0x306051805b0052)) (q (w 0x6402783170f41 0x16c014807d10ce 0x218446b8814809f 0x1f4433886b13ca) (w 0x16c027884f0146 0x3044fc404f8052 0x21ac24d804f0f42 0x13e02d802900fa))) (q (q (w 0x184c43585f71059 0x5f400c82e50cf6 0xa402d804f10b2 0x1f443c87a080fb) (w 0x5f4172867910fa 0xa400c804f10b2 0x124c089401980b6 0x16e0d785c8809f)) (q (w 0x134443284ff1aa5 0x30604a85c880fb 0x44e34f80ff84aa 0x110c219854b0ab6) (w 0x23fc4dd872110fa 0x152c45a41178cf2 0x88433c89bb10fa 0x44a08ec4ff1ba2)))) (q (q (q (w 0x15bc2ba854b0886 0x4a62ae8113995e 0x226412a80a10225 0x19e42a5855d10fa) (w 0x13e41108dd11376 0x199409e8bbe825b 0x87c10786670d02 0x15bc4dd87270e66)) (q (w 0xb2098c24b0abe 0xf7c06d84ad0646 0x1cc435d85df0dba 0x15ba016c7270e66) (w 0x11f42f1802d0252 0x2545938a130b82 0x26da016c2550142 0x1a041728be313c2))) (q (q (w 0x15bc39387330d76 0x4a60be854b0a9a 0x2f8c4db854913c1 0x19ec39682e50ade) (w 0xb432d88810d76 0x5f410f820f0252 0xb408b8bca805b 0x1bd407f402d82fa)) (q (w 0x1a7c2ae8c9481ff 0x7840ff891c822f 0x1a0432882eb05c6 0x13fc66b8c7d0e66) (w 0x269c4434129835a 0x335a0b0c7d10abe 0x22340d684ff1452 0x21a40ccc1ad09fe)))))) (q (q (q (q (q (w 0x1f420dcc7b7034b 0x5d60d681751b0a 0x6e40ba84f51c2d 0x2ac5fc41758f6e) (w 0x165400c883d035a 0x6e60ba80191082 0x1fec41381310059 0x204a016c8651092)) (q (w 0x2234094413188e2 0x1fdc40f8221035a 0x5d42cb88571c72 0x1f46fd8a2a8253) (w 0xb40d683f1196a 0x4c2016c27310ca 0x19f43558221023a 0x15ec094802d1ba2))) (q (q (w 0x6e4139859518de 0x13d4432402d82ea 0x5d4016859509fe 0x11842018942805b) (w 0x1e6a03ec0190f26 0x1f43cb812d0b2a 0x1e7c3c7878b1b86 0x314a016c175005a)) (q (w 0x350203eccad04e6 0x18f444181b30172 0x145c18082fb0d4a 0x18c46228b150a3e) (w 0x1ecc03e87af0622 0x1ec41c987a90f4a 0x1ed463787a70b2e 0x35243c282730b2a)))) (q (q (q (w 0x5d43c287ad04e6 0xb43dc80cd0032 0x1ee42ca87b509e2 0x3362016c175005a) (w 0x374203ec1ad12a6 0x1634016411d867e 0x226c2ba402d82ea 0x2292094c4f91ba2)) (q (w 0x218a098c9551152 0x96a0bac58f0782 0x27427f81ad111a 0x21a401687b70efe) (w 0xb43db877f02ea 0x4a6223812882eb 0x21042ca891b107a 0x1dd43d681750af6))) (q (q (w 0x5d42c6802d0032 0x241c1398e0e8373 0x9cc06681b9037b 0x36ac36b41b982ea) (w 0x1e5c094879a8383 0x6e43b287850f3e 0x5d42c685970b2a 0x8bc0e3402d805a)) (q (w 0x10841ed412999de 0x157c142810d0846 0x5d63bf889d0fa2 0x256443d80691475) (w 0x20ac01681d90373 0xabc156824b0a62 0xab412581b88393 0x28433a41b9855e))))) (q (q (q (q (w 0x15bc26f8085083e 0xa0c14288a512aa 0x19e4333887d1132 0x92c2af82e50cee) (w 0x110c219814283ab 0x229409889591102 0x1b341d5803e83b7 0x2564440872d0ade)) (q (w 0x43a0eec55f114a 0x17344418621001a 0x77615781dc821f 0x77e2af8e111149) (w 0x492060c0a10181 0x15ba0f2c09d088e 0x1cb414282e30f8a 0x196c44086670cf6))) (q (q (w 0x92c2af88a50262 0x19dc70282e283db 0x28433586671102 0x77c3e841f383da) (w 0x8a450941f5913a 0x1ccc340866505d6 0xab41578e1b045f 0x28444e87d10abe)) (q (w 0x1ff4415877f03ea 0x113c02041f590d2 0x5142f48121023e 0x93400389b70b82) (w 0x95406a82170452 0x177c31682eb04b6 0x1e04e86810cca 0x27430c854b1471)))) (q (q (q (w 0x20ac3fe80070e66 0x47e0ec828110d2 0x2204227843b0285 0x2294157813112b2) (w 0xf9c05a811e8287 0x20fc2bd83ed091a 0x2740a187d10032 0x20ac3fe886903ea)) (q (w 0x85c11489b6823f 0x1c5e482ea847b 0x1e04e81430d02 0x189c6d5844f021d) (w 0x8f41758db70cf2 0x2740a180b90176 0x50e2a58e1a821f 0x27451c423d90d2))) (q (q (w 0x312c64b810f047a 0x21a40ec80070e66 0x47c425882b0ffa 0x126c2cd8db103ea) (w 0xec2003c02d0af6 0x3546ac803f011a 0x21ec4e4872d00d2 0x256433188810866)) (q (w 0x20ac0ec88a50262 0x215401680190ffa 0x157c16e85bf0a62 0xf4415782ad10d2) (w 0x172c2fa88c2811b 0x25d45608286821f 0x21ec038810f0692 0x199c34086dd05d6))))))) (q (q (q (q (q (q (w 0x76439387330e62 0x14c400c87fd1056 0x386404a80a10496 0xf4404680a1012a) (w 0x157c42a87fd1056 0x1f4415782ad10d2 0x1c2df877f113a 0x230a046c02d05ba)) (q (w 0x1a401580db07aa 0x177c36e82eb10f6 0x1c9c39987310d02 0x14c4016882b03b2) (w 0x1ff44158e1880d3 0x28404a806910aa 0xabc046884b0392 0x1f442af824b055a))) (q (q (w 0x21a4016877f113a 0xb7400385bf10aa 0x1940a28a1280d3 0x96c496871f001a) (w 0x7e404e86650c5a 0x24b4041871e801b 0x265412a86630c56 0xbac0fc800d0e66)) (q (w 0x111c6d581310cf2 0x1c42a8069013a 0x21a43fe882b0af6 0x157c70e88a4800f) (w 0xab448e80c110d2 0x215444e859b0fa2 0x1c0b7817d0efe 0x1e01687fd1056)))) (q (q (q (w 0x196434814304a9 0x2264032809d093d 0xb943e8867910fa 0xb43fe882b03aa) (w 0x1962cd800710d2 0x204439686930651 0xbdc1c583310c32 0x123418783c91bae)) (q (w 0x1a62308c2d07da 0x1c9c35d85c702e9 0x22743e8824b0ffa 0x107c16140838efe) (w 0x20c4aa8c4b0ade 0x157c24d81f3050a 0x7b404a80a10496 0x643bf889d0fa2))) (q (q (w 0x212a041c82b0ffa 0x33c069808300d2 0x1f442af81ed0126 0x5a40bc877f113a) (w 0x36c4032816302de 0x1ff4415857b0936 0x21a40168019107e 0x7943bf4065800e)) (q (w 0x5f40ea87d1113a 0x21a4003806510aa 0x1e3fe882b005a 0x35f2032c4911469) (w 0xa6c54040698a1a 0xf2c1f782ba8107 0x1b743698489174a 0x83411486630bf6))))) (q (q (q (q (w 0x105c0328959114a 0xe14152857900d2 0x15ac415857b0efe 0xab441f83d110c6) (w 0x10d403a4065855e 0x28ec33186dd13ea 0x1d6125817d114a 0x19408d80cd015d)) (q (w 0x21540be80830fa2 0x1d4408408d8032 0x15ec04683cb07de 0xab41e888631056) (w 0x20c3e88065055e 0x6442a817d107e 0x20fc410858f0b22 0x164442a89ed0032))) (q (q (w 0xc2a032c0830fa2 0x11ac4b983cf07de 0x24c04e877f070a 0x6441f856b00ca) (w 0x1a4296842a80cb 0xa6c4c288211bda 0x198c4e4815280eb 0x1f4442a817d114a)) (q (w 0x6441f82ab00ea 0xb400385910b1e 0x1d616880748107 0x20c03a89ed0fa1) (w 0xb42c78019107e 0x1d6003859110aa 0x174099815705ad 0x8ec0f34083833a)))) (q (q (q (w 0x1a40278083008a 0x1dfc1c282a50af2 0x19403a8093013a 0x1e74003856b0b22) (w 0xb400c82dd019a 0x9cc69887d0800f 0x75415781da809f 0x5f42ca883d009e)) (q (w 0x1fcc40b85971072 0x13e00380190f26 0x1960ea81dd0371 0x13e00c804f1081) (w 0x20e40be88e303a9 0x9cc3f988170b2e 0x1f4400380190f26 0x640168775113a))) (q (q (w 0x334420804f19da 0x111c4fa404f8032 0x11cc6568c0a80eb 0x9cc0de4083996a) (w 0x236003804f019a 0x15d447f800d0e65 0x1d9404e8447024a 0x5f42ca86d1113a)) (q (w 0x1c01685970f2e 0x2343cf878b0f1e 0x3062ca8006801b 0x1e5c6bd88351c09) (w 0x28404a89030b92 0x1e2c3c788a50126 0x1ccc3408b650cca 0x4d2067c55f0c32)))))) (q (q (q (q (q (w 0x5bc4f882eb055a 0x19945b280cf0eca 0x1e6c30c87330d02 0x1c02783f10182) (w 0x1f442af878b0f1e 0x13e046879f001a 0x1862060c597000d 0x1e3c2ca879b045e)) (q (w 0xabc0be855f0f16 0x19405081d5055a 0x7643c7878b02fa 0x1e540608797005a) (w 0x2343cf800d0fa2 0x1c2c6804f000e 0xbcc17a83dc800f 0x3fc0d58c7c801b))) (q (q (w 0x13e04488c2805b 0x1961c08d990a55 0xafc43680290fd5 0x157c5fc408985a2) (w 0x33e10c81ba8183 0xa43db85a50f45 0x3fe1f8895c81a7 0x1b740b888d90fc2)) (q (w 0x7c05887310e96 0x340468a8447148e 0x43e3f6853109a2 0x1f6208fccaf1929) (w 0x7e455d41359b8e 0x5020a1c5810b0e 0xfc41e34141843a 0x2fe44468b2282a7)))) (q (q (q (w 0xa0c100858282af 0x22c5224169856e 0xa1c010817b021a 0x188432581d70bf6) (w 0x10cc2e6834b0d4a 0x1564125816916a6 0x210c00c87628117 0x13c300410d8052)) (q (w 0x5be0bb82ea809f 0xae414281470b09 0x221444c8ab4828f 0x156c276856c82eb) (w 0x67627c857482f3 0x6ae68083151a2d 0x345c3d184c31a31 0x116c2338b2a8373))) (q (q (w 0x13444ae41bb8796 0x1cb45de808b0f12 0x196c440866711d2 0x24c09882550886) (w 0x7643ed87d70376 0x22e3de824b0236 0x1d2c04585551219 0x227400f8d011a32)) (q (w 0x34542ca8d170162 0x35a045c1b90fce 0x22c3b5810f0406 0x1d2c68b8d011a32) (w 0x34543f38595003e 0x2c605887ec8117 0x2362087c58d003d 0x127419641b98db2))))) (q (q (q (q (w 0x6ee35e869107b2 0x6f61f883f70161 0x7262d1858d0161 0x76e13a80c712cd) (w 0x1f820cac0ab0329 0x22c0de81dd9b8e 0x15ec05884070fb2 0xd8c25f41bd8936)) (q (w 0x1e8a0f2c50103c6 0x21456041ed8486 0x266c142858309c2 0x552042c1690022) (w 0xeb41d58c031aae 0x7ce20588b682ab 0x7d66ea820b0e71 0x8065f584ff127d))) (q (q (w 0x80e06182c91529 0x1a7a0cec4470339 0x1ee657807b00da 0xef2105c08b0fd1) (w 0x67c122422f812a 0x1b6c0da423d89ea 0x13d40f08ad103fa 0x152c2e286350a72)) (q (w 0x5040d087e9047a 0x1994328864719c6 0x7643eb87370dda 0x13d410e874b033e) (w 0x7c13a8d308283 0x506045849b0282 0x1d6a0d0c05b18f9 0x9f42ab41b5800e)))) (q (q (q (w 0x1e6426a81b50826 0x1c43041fd90c2 0x168c087423d8052 0x1c3c3cc423f8b4a) (w 0x9c444b8e32848b 0x9fe534826084d3 0x8ee13882690476 0xa0643080290fc9)) (q (w 0x6e2148c379108d 0x11044a741b98bba 0x1574219856c8537 0x4f45b186528563) (w 0x272433d80db191e 0x196c33188810cce 0x28ec04a80a10abe 0x3b206dc24b02fa))) (q (q (w 0x9c1c740ed991e 0xa42ca88608567 0xb408f42b590ba 0xa1e1258286823f) (w 0xad43f285af10b9 0x96c0d38244856b 0x13c42ba87330cca 0x111c04982b510b6)) (q (w 0x1dec057823f10be 0xa5a122c85d113a 0x97c06180df046a 0x34c400f8d3b057e) (w 0x1f9469d885c81bf 0x16940b787e4852f 0x1cb40ce885f10ba 0x67c12d88810cf6)))))))) (q (q (q (q (q (q (q (w 0xae615a885b043a 0xae43cc827101bd 0x1dec04982b50936 0x37e12287b3015a) (w 0x1f940be8b1f0479 0x1d6c049885d0b4a 0xae612287b301be 0x208c3fc812d052d)) (q (w 0xad442d80df0eb6 0x9143d982b910be 0x91616382ee81bf 0xad442d8c5f0479) (w 0x16940ef885e852f 0x1f3404982b510b6 0x6d20efc85d01be 0xad442d875b09d6))) (q (q (w 0x1dec2238130836b 0x6d604981b5015a 0x21840da858d10bd 0x1f340ef87e50052) (w 0x43a06fc85d01be 0x9e4600410f8b4a 0x69c4238799036b 0x216c27888db17c2)) (q (w 0x156400c87e5056a 0x169442f859910c2 0x20ec3ad80190fca 0x107440641df81be) (w 0x217c430843f03be 0x643f285a50b32 0x216c41187f90eb6 0x77e06f883b056a)))) (q (q (q (w 0x1dea15cc4f91911 0x2a1c42342bb913a 0x11cc18c89470587 0xe4c0ba86d7094a) (w 0x10fc40682b510b6 0x152c2a48a4c82eb 0x10fc0498175059b 0x5d624d810f10be)) (q (w 0x33c2166c43f0599 0xb3450c854d034e 0x2a442ba42cd887e 0x22743d984f9033e) (w 0x24c15a885b0166 0x43c42f883b087e 0x2d82059c7990936 0x92c4aa87330cca))) (q (q (w 0x24c3cc80b30f9a 0x126c087885f087e 0x9f460040b39076 0x67c18d836a833f) (w 0x104c05984d5006a 0x37c41d81df02ea 0x37e1fe8a668167 0x1a7a059c0b310b9)) (q (w 0x16c5a1417580b6 0x9c4017827e833f 0x9fe112816e83bf 0xabc156819b12a9) (w 0x1d60bb80748337 0x67e2e7819f1211 0x6520fec1a703f9 0xb7e3cc82d7834e))))) (q (q (q (q (w 0xefc12982af01d9 0x92c34086651716 0xb8621f895481db 0x217a173ca530f65) (w 0x1e64112858d11e2 0xad442d801703be 0x21743f2849b003e 0x3ec0b180e885d3)) (q (w 0x1ccc17040e98826 0x1dec52987cd01da 0xae43d98c1902ee 0x894074880d0726) (w 0x216c05988230ff2 0xba442e8275056a 0xb9a076c7e5087e 0xb842ba87cd09f2))) (q (q (w 0x10fc15a885b0166 0x1cb42ee88748573 0xffc42383a50572 0x58c0bb80fb0ef6) (w 0x217413a80b31832 0x216c3f2843f05d2 0x39944b642e7856a 0x1b74125855f0262)) (q (w 0x1c9c39887cd0cce 0x208c3fc82b914a6 0x1f9421f83330166 0x216c1738d1f0726) (w 0x70403a42b9856a 0x216c15c877b014e 0x1d63f2843f056a 0x2034074820d111d)))) (q (q (q (w 0x10fc076879900ea 0x1f9415a885b0166 0x1d6174885d04ea 0x217403a810f10bd) (w 0x297c43040758936 0x9ec4df8847062a 0xb0a074c07510ba 0x16642398861062a)) (q (w 0xb8439886dd094a 0x20341c98d3b0f9a 0x10fc15a885b0632 0x982076c07510ba) (w 0xb320e0ce2d058e 0x104c0e0877b014e 0x2cc074879901da 0x1d642e807504f6))) (q (q (w 0x217c074c49b021d 0xf2a03ac85d00ea 0x2cc03a883b0816 0x1634140407590ba) (w 0xaea076c85d0b4a 0x157c12a87cd013a 0x6446258c950a96 0x1ecc33c887d1132)) (q (w 0x1f9411e812d052e 0x1d43ad88230ff2 0xad442d80ed10be 0x216c27882de825b) (w 0x5ec0b58a768383 0xa3c46a84430866 0x2fdc39886dd08f6 0xae62ac872711d2)))))) (q (q (q (q (q (w 0x15bc15c8c6f1019 0x15643fc827909e2 0x216c6b587531076 0x166443080b3056a) (w 0x1d43ad885d025a 0xad40e080ed10be 0xa2203ac0ed10be 0x229c51040b38582)) (q (w 0x4b637584bc81db 0x1f9442f85a510b9 0xa2215cc0191ad6 0x3640b8877b052a) (w 0x9bc15f896b016a 0x36ac09886110f9a 0x10bc42e85a510be 0x1f1c3bd40d980ea))) (q (q (w 0x20ec03a80d9013a 0x157434f40d98572 0x64427b84e90ae2 0x21f444c885f0aea) (w 0xa5c43086790b1a 0x208c3fc8029047a 0x1d421782b510b6 0x36606c87e510ba)) (q (w 0x1d415a83750a1d 0x8e40f4423d8ad6 0x13c40ca41e9847a 0x1f0a11ec2b510b6) (w 0x7f4406839318ba 0x10bc278885d047a 0x1f9415a885b00ea 0x1d6c24d801f0af6)))) (q (q (q (w 0x7a0fec1e901b2 0x1d6c24d81e903be 0x9c43ad41df81b2 0x77e0ef81fd01b2) (w 0x216c3f28d1f02dd 0xa3c42341e9856a 0x7cc18c880d1816 0xad442d859910c2)) (q (w 0x12520fec075085e 0x109c24b815f07d2 0x102c0f981fd0632 0x11bc0f4885d0b32) (w 0x3643ad849b0ef6 0x1b7439986810ad6 0x1ecc27c85750e62 0x1d421782b510b6))) (q (q (w 0x326c0af849683d3 0x9f424d859903fa 0x7ce205807508b6 0x216c0f987250fc9) (w 0x20ea0f9c85d056a 0x3643ad81f3012e 0x1cbc355872d0dce 0x13e42ba87310dba)) (q (w 0x7a403a842f0f66 0x203415a885b03be 0x2a8c5b680fa812f 0x104c0d6825b0126) (w 0x25c01a885d04fa 0x15d4399866503d2 0x216c0ef87b309f2 0x1d6c03a842f056a))))) (q (q (q (q (w 0xf3441d409781b2 0x1c5466a83b705ee 0xad442d8075085e 0x1b9c098855f0126) (w 0x1f344aa872d0496 0x77e03a842f012e 0xffc41d82911019 0x21740ef840b0826)) (q (w 0x1f342af80d90eb6 0x10bc15a885b012e 0x3a43ad407580ea 0x217403a885f01b2) (w 0x1c0c4c2818880eb 0x43c3ad40978542 0x36624d885d01b2 0x1d406c81c110bd))) (q (q (w 0x165c1404075856a 0x217403a88510b62 0x3662af8df880eb 0x19944528085110d) (w 0x1862042c66711d2 0x2844d940e98dd2 0xbf421f8940821f 0x6242a48a0c8313)) (q (w 0x62621f82fd09e2 0x7062a5854d1435 0x2204453872d19c9 0x29c0e082590cc6) (w 0x157433a41c1889a 0x26542b88575021e 0x30aa0efcbbd045e 0x101c1e641e9813a)))) (q (q (q (w 0x11fc5ac84a883e7 0x8f66ab84ba83fb 0xa063e78e010fcd 0xfa2148c23903cd) (w 0xa561f88cb5195a 0x219a14bc0231465 0x1f9c3ae8029000e 0xad60db827904fa)) (q (w 0x219c1b780291a29 0xae615a8cb5195a 0x15ec2c6808d1a2d 0x6dc662875d0572) (w 0x23615a8cb5195a 0x25e215cca9900e9 0x17215dc9f90052 0x99c11a42c38186))) (q (q (w 0x2152133c27705da 0x59417242778576 0x6dc0034165855e 0xb3601488590577) (w 0x340471c802910b1 0xb9e226857485bf 0xba63d8819904ed 0xbb613b861910a5)) (q (w 0x312c03680791105 0xe942ff80a90136 0x155c41c83ff108a 0x1d6440f87f711f6) (w 0x26e12582770abe 0x230c3738ba302a9 0x1cb400883111126 0xbb45fc88450e4e))))))) (q (q (q (q (q (q (w 0x1354656880b1c62 0x9f42af881f0136 0x214c3e5824b04ee 0x1d402b88590b2a) (w 0x4642a82cd0eb2 0x2294440872d05d9 0x165413b87cb0abe 0xb3442a805710b2)) (q (w 0x1d6400f8d310022 0x1d6413882dd059a 0x10bc5554011859a 0x92c2af8139025e) (w 0x15c02282c680af 0x9dc15582e9053e 0x1cb4544887e80af 0x15c04988a51102))) (q (q (w 0x1adc37f82bf0f96 0x1f8c14f823904ee 0xbba02bc2e90022 0x8e4544409b84d6) (w 0xba400887e3053e 0xbb655b8074859b 0xb7c6d98b510366 0x18ec42a8011036e)) (q (w 0x8bc45280a10002 0x1ccc44988e90cca 0x1fdc166887f0e4e 0x97413b80570eb2) (w 0x9e4556400185d2 0x1f8c17482930472 0x8e402480770022 0x1f8c14982910002)))) (q (q (q (w 0x12642a82e90022 0x157c39380850e65 0x2d1413b40578496 0x26465b82ec80ef) (w 0x199415b88a5014a 0x1c9c39980571126 0x7643fb885300ee 0x1243e582e9036e)) (q (w 0x2164000877904ee 0x12616f88548003 0x36ca000c0010a62 0x215400080110af6) (w 0x1a7c10289f28003 0x465d184cb098e 0x154a02bc5451179 0x13c416b40778abe))) (q (q (w 0x43cb8277010b 0x2be08d80ae8003 0x341a000c0010091 0xe8c0584049829e) (w 0x19e0de80668367 0x11a42bc89810485 0x90e0a08248837b 0x92604588b70269)) (q (w 0x1e2412482370fc1 0x1fb43f480b10282 0x7743ec41418002 0x5040eec40707e2) (w 0x40d987a30283 0x2c43f4808b0fda 0x2c40a087ec8367 0x50600087e90116))))) (q (q (q (q (w 0x40a0806703d9 0x2c43f487ed003e 0x90c3d140678366 0x2c4033829d037a) (w 0x15ac3f4808b0002 0x159415c808a80cf 0x32e453b41418fda 0x2fdc51d8ce106b2)) (q (w 0x1b740b8856508f6 0x196c4748b530cc6 0x6ce04e824b04aa 0x196c0d981410fc1) (w 0x1f5c04587ed04aa 0x7743a5809d0496 0x50604587ed0ed6 0x1f8404584070269))) (q (q (w 0x23a41518074826b 0x159412582550cb6 0x31243f0847b0116 0x196a09ac469026a) (w 0x25cc04982550572 0x15940a0813507e2 0x2c403387d10496 0x1fb43f4808b003e)) (q (w 0x6b468e40678002 0x22c29885ba8163 0x26d2033c0670fd2 0x1b8c37388e90e16) (w 0x21443641358a3a 0x36e06d88868283 0x26da0d9c4ff0689 0x32bc0cd8be30202)))) (q (q (q (w 0x1aec33d872d115a 0x87c107865b1102 0x1b5465781cc8203 0xf7c35e86bb1132) (w 0xb42e780bb08fa 0x5f418886310202 0x213a080c21f041e 0x1e84268810101fe)) (q (w 0x1d8c41980010432 0x367408940ff9002 0xb4657811f0aba 0x1c8433c887d1132) (w 0x200441980ff1796 0xb63b1800102fa 0x3fe1c68443095d 0x20cc00081a1022d))) (q (q (w 0xa43b1822f1002 0x2ef4080c01f00ce 0x21f444c86dd01fe 0x5f45e586790cfe) (w 0xa400f87630002 0x13b40ca411380ce 0xac2898296823f 0x195c367822d0096)) (q (w 0x1b740fc822f0342 0x1cc405e86650d26 0x69c27687330e5a 0x156c1a4817d177a) (w 0x14c40008801023e 0x21ac2b585bb005a 0xa400f810d0ec6 0x21ea025c11300ce)))))) (q (q (q (q (q (w 0x1b5c0fc814f1aba 0x2746d581250c22 0x6ea05ec17d088e 0x8bc1d6831110fa) (w 0x10cc6058883109e 0x8c0158d5d08e6 0xc7418c88011066 0x22b208fc17d01fe)) (q (w 0x4960fc8cc31826 0x41c1d780910cc5 0x1b0c11780b7012a 0x195c32a86f50b92) (w 0x3fc08f822d10f6 0x3fe0be88011066 0x22640ef84430201 0x3fc37086d70cca))) (q (q (w 0x40d381af024a 0xb429888011066 0x1d8c435856b0b76 0x19c014801f021a) (w 0x213a025c04b0226 0xdbc015829707a6 0x31ec43d86910dae 0x157c25181d5055e)) (q (w 0x2f43c181b30fa2 0x21ac4008833021a 0x654000831d02fa 0x7c03380290ec6) (w 0xacc06d8a02817b 0x200441980bd004e 0xc7418c800102fa 0x16ec01687bb0a62)))) (q (q (q (w 0x4343b1886b0ad6 0x44c0338029003e 0x408981250096 0x19c014801f0ec6) (w 0xd7c1b28b14805b 0xe4c46a89f51916 0x139c28b8c448097 0x14d4117823c817b)) (q (w 0x1bbc332893314ae 0x1b5437086d70d76 0x213c18880bd0096 0x5f4400883306de) (w 0xe4c18e83190ec6 0x43410b82290002 0x1152025c02910d6 0x1f443658959013a))) (q (q (w 0x145c20c8ded0b9a 0x150446a84e506ca 0x19fc35586dd0a86 0x3064175842f0cfa) (w 0x20044198d230096 0x1d8c086817d0766 0x168443380010726 0x474014886b10da)) (q (w 0xb443685a110ce 0x7c014876310d6 0x3342016c00100ce 0x12ec25e8391002a) (w 0x22dc3d0404b8a86 0x1e0c04e8b81017b 0x348c02584e501c6 0x24cc3558cd9045e))))) (q (q (q (q (w 0xbac33c867d10fa 0x101c2b5817d0766 0x89405e404b902a 0x1d8c29885bb0096) (w 0xb440a84070002 0xa4435801f021a 0xb5c05e404b80ce 0x219c2d0886d080e)) (q (w 0x205400f810d0096 0x19c014886b005a 0x28400d80d4817b 0x1a1c4db83070292) (w 0x22b408b819b0426 0x1cb42608c8f1796 0x22044e488890cf6 0x69c0be86630cc2))) (q (q (w 0x334421989ac8037 0x2e042a5869f0142 0x6c11782530322 0x13b413987a1034e) (w 0x20cc00080bd09fa 0x361c1d988010ec6 0x12c43385a110da 0xb440a801f021a)) (q (w 0x1d4033802910d6 0x7e690883c8037 0xb63e988b30f3d 0x126c2d2858d0035) (w 0x2025c82b105e 0x20bc02580678b46 0x13c4622404b9056 0x165400d40bd904e)))) (q (q (q (w 0x20ac06dc5ad0b5e 0xe041be837b017a 0x6a025c0750096 0x2f62c685a50b46) (w 0x6a071c40d0001 0x200dc58f0b4e 0x165c00040ff8b56 0x44e20180008203)) (q (w 0x208ec59f0001 0x1644000411f8b62 0x53e2088000824b 0x20d0c5b30001) (w 0x115c00041b38962 0x62e0c580008377 0x125a000c1970001 0x126c2da41978936))) (q (q (w 0x73624d85ba837b 0x51a00dc5a90035 0x15940b441478aca 0x4b6278812c82d3) (w 0x324205fc1f9017d 0x109c1e341d58096 0xce01981c483bb 0x2a520e4c5a50391)) (q (w 0x379441f41df858e 0x83e02589b683db 0x1a7a10fc04b0b9d 0x12c2f8422d8096) (w 0x1460258050845f 0x17ea11bc04b0be5 0x12c352423d8096 0x92602586c28487))))))))) (q (q (q (q (q (q (q (q (w 0x170a12ec04b0b99 0x12c1a542778096 0xa760258ba68523 0x2d2a0e9c04b03a5) (w 0x12c48442b38096 0xae60258bf0856f 0x3032166c04b13a9 0x12c24142d78096)) (q (w 0xba60258c0285bf 0x1efa176c04b18d1 0x12c6bd42f58096 0x8ae025822a85ff) (w 0x1eaa184c04b0971 0x12c0c0430b8096 0xc360258aba8303 0xd72001c04b0005))) (q (q (w 0x12c44143178096 0xc8e0258b1a863f 0x2c320a1c04b0285 0x12c03d43258096) (w 0x556025815480f7 0x67a0cdc04b0335 0x12c008419f8096 0x5d602581748023)) (q (w 0x87a025c04b022d 0xeb423e81178b92 0x26441ee83df003a 0xc441c986970d5a) (w 0xc1c343822c803b 0x2b5456689c08653 0x74c08482848657 0x7440018061055e)))) (q (q (q (w 0x78c65e81e50012 0x193c44488cb03c2 0x196c33086670bb6 0x69c05588b30496) (w 0x1862af88aa8013 0x2ae22a82770d91 0xada084c79100e9 0xabc60f41d1977a)) (q (w 0x40c082831e83cb 0x9de103820e8207 0xea157c6a700e9 0x4c12d403b877e) (w 0x3b446d4015802a 0x28c0d384f1025a 0x259451040ed887e 0x10fc05188db0a96))) (q (q (w 0xe941888602825b 0xcc60d68658865b 0x13d4384893314c9 0x85c5ed43338e4a) (w 0x464498010866b 0x232a19bc0bd10d9 0x1292012c0250446 0x102407d406f80de)) (q (w 0x1bc2544035806a 0x1bc0c084a880df 0x1ed411887ce8673 0xec03d42318efa) (w 0x62c02e403b9132 0x16c66340018002 0x62e223857480f7 0x2a2a19ec1a110c5))))) (q (q (q (q (w 0x99c0e2802f058e 0x22bc408426784e2 0x92c59d433f9232 0x9a41238e328687) (w 0x72e26b81ca848f 0x99c3f08029109d 0x1f221a3c23b068b 0xd1c3d78d3100fa)) (q (w 0xd121a3c271068a 0xd161a38849048e 0x13c42af80e90975 0xd16722834481d3) (w 0x13d425e89350c11 0xa411d886a868f 0x8ee3ce82670fd2 0x38cc01785310395))) (q (q (w 0x1fa4014886b04e2 0x24c1a141cb84ce 0x1fc3e881cb006a 0x1edc41f81c51a62) (w 0x21ac719802f04e2 0xd613387e90052 0x74c18183670775 0x230c05480a70ad2)) (q (w 0x17c3fe824b0686 0x78c37588a70dc6 0x6b466c86ed0ca2 0x9c4698407f89ea) (w 0x99c3f4802910d6 0x38cc110807e8153 0xd41d2802910d6 0x99c3f480a90fa2)))) (q (q (q (w 0x8ec3ce83450f6e 0xa4123886a806b 0xd443182670fd2 0x1c43540358f3a) (w 0x1fa401a875f0052 0x1e741358d5080ff 0x2a63ce807f046a 0x16743e880c110c5)) (q (w 0x9ac261886b1a62 0x2bfc43541c5835a 0x2afa0e5c2ab0596 0x5a42c184e100a2) (w 0x199c47481470506 0x21ac2ac89550e4e 0x74e02f87d10496 0x64c0de8057038d))) (q (q (w 0x9ac0e984470efe 0x1ce202bc7b70ad6 0x68443181cb010e 0x156415f87d10ad6) (w 0xafc02b82cb10d6 0xe0c15582c70596 0x1fc0548075038a 0x64c69f40578f3a)) (q (w 0x1dfa043c2a108d2 0xa1407e8087180a 0x24cc66c87b70496 0x1d0439c86650cda) (w 0xaac43488630396 0xb2c4358565058e 0x21a400d82bf0fa2 0xd43af80570706)))))) (q (q (q (q (q (w 0x15e3ce807f00ea 0xea427684fd02e9 0x28b45068945074e 0x157c40887fd05fa) (w 0x21c21f81a0810f 0x21e26b85a910d2 0xce163826b0065 0x9ac0198087038d)) (q (w 0xe0c15f87d10496 0x1e7402b883f03da 0xce03f80a9006a 0x1f4201accfb1689) (w 0xa43d1405794b2 0x16542d7807f8f76 0xa415d87ba810f 0x40408f807e8153))) (q (q (w 0x1aac528407f8f6e 0x15d4396872f0dce 0x624278843f0f4e 0x165447d87b50f5a) (w 0x9f403f80290f76 0x1e8a0bac7b90f6e 0x5d60ba81c584ce 0x5d42c680d30f75)) (q (w 0xa40e241758f6e 0x2b46338766838b 0x13c46a341c78f46 0x1eb40e381890f5a) (w 0x15441c984f10312 0x1eec2cc81011a46 0x13543da87a7038a 0x5d63db817509a2)))) (q (q (q (w 0x348a043c0870f6d 0x34e3db87b901a6 0x5d40e2c0850f09 0x1d1c06980870f6a) (w 0x92405d848682eb 0xc440f583dd0fe2 0x72e04287b8838f 0x72c069c56b01a5)) (q (w 0x15646828c288397 0x15c4084872683a7 0x21c3da807f087e 0x16643dd855904de) (w 0x7ae06987b90f6e 0x2fd411ac51d00e9 0x15643d3839309e2 0x1ed43db85990f76))) (q (q (w 0x34c3dc807f010e 0x1fc63781c480ff 0x1ee413781eb0f5a 0x1edc04387b501a6) (w 0x21c0e587b480ff 0x1e8c0ba80a90f0a 0x7f40c0407f80fe 0x158c0778d9b00de)) (q (w 0xab418b406f88ee 0x93400a833a810f 0x5612984c1097a 0x7e4038c0710455) (w 0x2a64da853d0a76 0x37a069c9330029 0x1c429d40df9c5e 0x5fc0ac40718a7a))))) (q (q (q (q (w 0x56624e853a81df 0x5d61c98d6900e9 0xa46958595066d 0x11e412441c59a32) (w 0x2b6429580650e02 0x19626584c7040a 0x8da0e5c207039d 0x31620bfc16d02fe)) (q (w 0x2ec15b41cf88ee 0xc443f883df0756 0xc4c34583248177 0x31cc0e78bf700e2) (w 0x2d4c2b2851d16a2 0x2d4411a807083d7 0x6642cc8783028e 0x199c12582dd036e))) (q (q (w 0x1cbc355872711d2 0xc2a0a3c4f110fe 0x1fa11ac2fd0606 0x16943c0423b8542) (w 0x2fe20a3c77f028e 0x7aa123c55f035a 0x7740cb41eb9222 0xa5460583f102be)) (q (w 0x2fd428b8155109e 0x31bc18c88150726 0xbdc11a81eb1086 0x230c37386ab0976) (w 0x6bc44988e916aa 0x304393872d0e5e 0xb7408f824b10fe 0x9e412384f10abe)))) (q (q (q (w 0x5dc47f40c1836e 0x17bc1214155888e 0xa4c03f41dd8082 0x8d6120807e83d7) (w 0x2ea120c4f108e1 0xc445d18cc31916 0x91e21f856c8487 0x1d12129c47d13c1)) (q (w 0x32b465a426b800e 0x306060807484e3 0x1d3c60083150ead 0x1d72141c2790312) (w 0x74a141c2830b5e 0x99c48341d389e2 0xa4e59b82a2850b 0x66a072c53f01c9))) (q (q (w 0x83a0cdc55f16aa 0x323c17186651386 0x86434082eb02da 0xa865f68886852b) (w 0xab643380290115 0xe6423d847f0599 0x2f9a192c51d0726 0xc34263824904a6)) (q (w 0x16040d885490ac2 0x73c192860b0b0e 0xe4435d889311d2 0xc3628e83930732) (w 0x7ee2a181fb0a75 0x199c0ebc1d7050d 0x4142b481210c4a 0x14415b864b086a))))))) (q (q (q (q (q (q (w 0x894139874480a3 0x319a082c4f111fe 0x1fa143c39309e2 0x594043433b913a) (w 0x596078807e810f 0x31421a4c4f50e55 0xa43a5421d843a 0xd2e2c685a50ec6)) (q (w 0x1d7a004c4f50011 0x60449d434b8696 0xd462b08bb08303 0x3920f3c1e700fd) (w 0x218a072c44108f6 0x185402b4353823e 0xc5439988490cca 0x69c68c8d03148e))) (q (q (w 0x1e6c1a980a710c6 0x1d7202bc7e704ce 0x3004046435384ce 0xad4142408d856a) (w 0x1f445f78cfd011a 0xd4c08f8d1b1b02 0x1f9c0148d2a811b 0xd6c0324285811a)) (q (w 0x267c19386b102f2 0x1a54444872d11e6 0x1ad42ee86bb1126 0x10fc17e83bb0d5e) (w 0x1fec4078311074a 0xab40808849050a 0x24c418c8e31011a 0xad43f382bb0eba)))) (q (q (q (w 0x19603a808d055a 0x19441e840b1845 0xab415d875d1262 0x5e604687e7056a) (w 0x1f440788d9300fd 0x9946a88d3101c2 0x2b43be84470126 0x19441e810102f2)) (q (w 0xab415d875d056a 0x196142808d0fce 0x218a046cd9700fd 0x76415340f180ca) (w 0xa160ec82a882f3 0x1fa14cc29900fd 0x7c403f429f853e 0x11e023807e83e3))) (q (q (w 0x1fa11cc23900fd 0x11403f42a5854a 0x8ce119807e808b 0x1fa153c70300fd) (w 0x283c03f42a98e1e 0xad6350807e855b 0x1fa0b9c17300fd 0x1a403f41298252)) (q (w 0xc9e311807e80d3 0x1fa04bc09700fd 0x76400f407f8e2e 0x4160bb8104803f) (w 0x7663ec85a51025 0x1e6a0dcc1b914e5 0x1374174435381e2 0x21021aac311098e))))) (q (q (q (q (w 0x3aa1acc7610032 0x172402540eb813a 0x157c21f87148097 0xb5c5af435b8496) (w 0xb8445488b285af 0x1c7c0df862885c3 0x3560a4814501aa 0x1da20a4c0db10d5)) (q (w 0x36c3be81471b02 0xa40808782828f 0x1e020dfc1470ed6 0x36c3be81890b1a) (w 0xd74498876e86bb 0x1e0c15d87430eea 0x51c3b581bf0052 0x83463587c286bb))) (q (q (w 0xe4c3c084f104d2 0x31aa134c76f05ee 0x15d4238820d02e6 0x12ec373872d0e16) (w 0x13c4205833304d2 0xaec3a1858d0f02 0xd74637876f0f06 0x1df40a3876b0052)) (q (w 0x1e0a0a3c1bf01b6 0x1d0c3b582bb0052 0x51e0a3827d04f2 0x36c3be80850f01) (w 0x34a0a3c1470eca 0x27ec33c802710fa 0x5f400c822518be 0x10fc6a240d3834e)))) (q (q (q (w 0x15ac0a3417398ae 0x1e0c014876a828f 0x51c3c085a50b1a 0x6fe03f8896828f) (w 0x1dfa106c1eb0519 0x22cc3e84147828e 0x21ac2b5833684d3 0xd760bb8b1e866f)) (q (w 0x36c43383370281 0x69c5fc414190d6 0x369c02282c686bf 0x3d406182ad1662) (w 0x63c13780ad0816 0x269c12a40c3853e 0x54a1b0c54d0a92 0x12ec60582f70366))) (q (q (w 0x1cb40d486e7109e 0x213a0d4c56f0e4e 0xbec21781c702a6 0x1cb425d857505ee) (w 0x198444086bb1112 0x152c2ad82550cb6 0x54e40083610352 0x9cc2ab8a171c69)) (q (w 0x43408981410f42 0x334436811f0fda 0x205418c8a1702a6 0x44c63780750aae) (w 0x33408f87ed021a 0x5043d0827310da 0xfc15487d4821b 0x1e8427883610332)))))) (q (q (q (q (q (w 0xfe0a080db06a6 0xba20a9c4f102ad 0xbec44988c31746 0x21fc2af80e90e4e) (w 0xb0a0abc31109e2 0x407d80f5005e 0x4a40ab8e128003 0xd4c3d081af049e)) (q (w 0x157c5fc81ad01b6 0x402c8aa30faa 0xd1403a803f0126 0xd4c0868763029e) (w 0x5043d080db04e6 0xcec0a3400190da 0x19c000886a805f 0x5240de400190d6))) (q (q (w 0x1f5201fc3370002 0xcdc4368d810182 0x1e840a48353007e 0x36c0e6403f8282) (w 0x401f81410066 0x32ec06e4001866e 0xa7c0a3403f82f6 0x19e056814680b3)) (q (w 0x2b621784470792 0x226466a856d05ee 0x156448887091266 0x1a2c66340c189e2) (w 0x14ec48583130942 0x131c2c08ae3039e 0x1aac36e81d303fa 0x1cbc398889311d2)))) (q (q (q (w 0xbc4056856d0e4e 0x13c428e855905ee 0x5642b640ad8182 0x23a4396870b0b02) (w 0x2b425d86e30dce 0x2b628e855909e2 0x51a060c2711815 0x3ee21784471726)) (q (w 0x2b600080ad00e9 0x199452c8d731359 0x1f4453d87331bbe 0x99c07d80ad1a76) (w 0x36c0e680010ab2 0x192467f40ad8ad6 0x1e4c0008029015a 0x36c0e68267015a))) (q (q (w 0xa468040ad8ad6 0x72c0a6807081f7 0x14741518ae319b2 0x1aac592802900ea) (w 0x1cbc44988e90dce 0x13c45a287270e5a 0x2b407d80010ab2 0x347400040ad8002)) (q (w 0x102c06d883d034e 0x99c3c940fb815a 0x102c3ef80fb021b 0x2b60008029015a) (w 0x204a07dc2670f3d 0x3ea094c84d1802 0x1faa07dc5a5015a 0xa407d8141847e))))) (q (q (q (q (w 0x344207dc0ad0002 0x52605680010052 0x2d0c05284f3063d 0x19944998a59164a) (w 0x1d0439c83ab075a 0x92c0a38bf70526 0x34ec3e880c30aca 0x47c42686a708f6)) (q (w 0x9ec2d287ff137e 0x69c0a480ad0002 0xa4056814101f6 0xa468c851d0002) (w 0x2b603a80ad0002 0x30e40989df1099 0x1f4207dc3151091 0x47c3f54141805e))) (q (q (w 0x2c400080290293 0x121405440b18002 0xa8c57183a51d36 0xa403a83450a3a) (w 0x13c40008559015a 0xd7c3c440a991d2 0x1c9c39786ab0152 0x2c42ac8029168a)) (q (w 0xa40a4811f0002 0xe9469b40a98002 0x1594125807505f2 0x2a401487eb04f6) (w 0x1fac5658001015a 0xce2058c0010052 0xe6411541499b36 0x14f423f814f8396)))) (q (q (q (w 0x315c1518ae3131a 0x1aac03a851d19b2 0x1cbc44988e90dce 0x13c412387270e5a) (w 0xa405480b10ab2 0x14f2054c0ad0002 0xa40e440b183f2 0x2a405683b302af)) (q (w 0x37c40740a98002 0xd4c0d582b91a26 0x15640c7827b0ff6 0x15c0a385a510ca) (w 0xa468080db0fce 0x2b4054805300aa 0x342c3e840538002 0x24c53d833b0e66))) (q (q (w 0x1f9c0c7827b01ea 0x3ea06fc02901b6 0x340421f80df018a 0x15c0a385a510ca) (w 0x31606d80290fce 0x11ec36b87390291 0xffc40788491cf6 0x33409d80c50826)) (q (w 0x340421f855906a6 0x1f9c02b85a510ca 0x912062c0db0052 0x9ec14f80c5055a) (w 0x1f9c02b8147031e 0x14c100802901b6 0x21942ac8d01087e 0x3c43f38ddf0b4a)))))))) (q (q (q (q (q (q (w 0xa405680a906a6 0x15d2029c00101b6 0x36c1a94057887e 0x1fa2056c79d0153) (w 0xfe445c40c58052 0xbac2a58c1681bf 0x21f401d40df81be 0x60c02682bc8077)) (q (w 0x97421f86330ce2 0x36403c806d05ce 0x13e40148c4b0aea 0x19e417182eb027e) (w 0x136110874d0076 0xbac27c806302cd 0x1944110803b0cf2 0x18e02687330e9a))) (q (q (w 0x13e403180bf043d 0xb8c175813f0e12 0x1724110803b0cf2 0x199401c874d077e) (w 0xe63b0804d0e66 0x1363ae80db0ebd 0x3146d840398072 0x18e06d85310342)) (q (w 0x1faa036c1bb0795 0x116c0a3407986b2 0x31605380f2817f 0x35c0a386fb02c1) (w 0x7a43af40d9834e 0x3ce09c814681e3 0x2ef4647819b05c9 0x1cb433d865b0496)))) (q (q (q (w 0x2207dc8b31102 0x17fc2b74009844a 0x157c1258b548273 0x4fe16880008277) (w 0x9ac04280d313f1 0x20fc06d82bb107a 0x5260148001019a 0x9820acc27d1261)) (q (w 0x382c042879304fa 0x20fc01480db107a 0xb640df41618eaa 0x1e4c13e81611c66) (w 0x5243aa8e0b010a 0x36c41e80290002 0xa47054149907e 0x2ef46c781dc82c3))) (q (q (w 0x175c3844167992e 0x246a0c1c4f50e4a 0x2c34d419b8052 0x54c64c819d0017) (w 0x2c242a1851702c2 0x1cb438581e30336 0x336437686e70ca2 0xb7400f87f3035a)) (q (w 0x20f403a814909ea 0x51a00fc83f01b6 0xb4c00041498532 0x66e092800082c3) (w 0x6763fe80db0ff5 0x163409280d310c5 0xa400080070b1e 0x69c1e28942824b))))) (q (q (q (q (w 0x34c00c801f0226 0x36c4328001000e 0x7a0d0c8690052 0x204a021c0190086) (w 0x684036804311ea 0x7c08981a705ee 0x400380d30032 0x21a401480db10ca)) (q (w 0x641e6801e8087 0x2dc083809080db 0x1a1412683af045e 0x13cc1838cd10652) (w 0x1d425e81b10982 0x70c5cc8b430042 0x176c444821b184a 0x24c12d86630cc2))) (q (q (w 0x69c089804300da 0x36c432822501a6 0x6400f88690ffe 0x660148001000e) (w 0xa400080d5000d 0x22b45e5861102fa 0x84c10780eb0cf2 0x19e45e588ad176e)) (q (w 0xa4000800701d6 0x1b622780ca8087 0x4003808510c5 0x6408080630052) (w 0x1a048c0290002 0x64014800101f6 0x203a05bc09102fa 0x2dc04640cb81b6)))) (q (q (q (w 0x22640ce804a811b 0x25428184ef09f2 0x2c7c06f86790142 0x40038219179a) (w 0x2440be80190052 0x111c0988042800f 0x1c0468147013a 0x2042003c0190122)) (q (w 0x49400340198196 0x10e00f87de800f 0x14a025c0db00c9 0x33f402140658b32) (w 0x7e00f8d10811b 0x14a048c23b1c79 0x404029409583b6 0x28606d850a80a7))) (q (q (w 0xbfa05bc2350461 0x3416f40cb83ca 0x34e2cc8000801b 0x206ac58d0001) (w 0x163c00040df8b26 0x3ee2ce800081d7 0x2083c5890001 0xb1400041258596)) (q (w 0x5f616a80008263 0x2080c1010001 0x15ec0cb4001823a 0x65e2bd82da823b) (w 0x51a0d0c57b0379 0x4440a34127824e 0x4ae09581468223 0x51a08ac115028d)))))) (q (q (q (q (w 0x11c0a341a988ce 0x63e0c78146808f 0x51a0c6c18d028d 0x1140a341938326) (w 0x61e0c38146808b 0x51a0c2c185028d 0x4cc0a341ab854a 0x4be09781468267)) (q (w 0x22da08dc11b0509 0x35ac3a540e381c6 0x6c609f8288828f 0x2f43f58159028d) (w 0x7243f540e381c6 0x22c6d98189028f 0x62607187d90766 0x13c42ac85b700e9))) (q (q (w 0xaac0e482fd0fd6 0xecc04581891bde 0x3022071c0e30fb2 0x12f40718789034e) (w 0x6260718789034e 0xecc0c484f1028d 0x14c3a541478116 0xecc0e44147828e)) (q (w 0x1fac27881728313 0x38c3c4808b0312 0x57c08e40e3828e 0x2143c4411d87d2) (w 0x10c0458819028f 0x28220afc7eb01c6 0x32c41e3809305ee 0x1b5446a417387e2)))) (q (q (q (w 0x322c15b86bb02d6 0x335415882fb0486 0x1bac5d184f10482 0x1f5c37b87310e22) (w 0x2f43f5840b0e96 0x22c20387d90622 0x10c08983f10fc2 0x313c3eb801d01c6)) (q (w 0x1f641f887e10622 0x102c3a5808b080e 0x7607180430226 0x1bbc38384f103f5) (w 0x1fac00e816b8a3e 0x22c0898393017a 0x1f8420387d90622 0x76071804307e2))) (q (q (w 0xe4c05e816b0fd5 0x1f64188808b0226 0x10c1f887e1080e 0xf8405d416b81c6) (w 0xa5c4c88c8b01a2 0xc7a05dc3110726 0x2ec34786bb14ae 0x311417d83010a2e)) (q (w 0xc441c984f1162a 0x1f5c00e816b0172 0x2f43f5840b0e96 0x101c3ec808b0226) (w 0x38c02183f10fc2 0x1d80ea 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,12953043040),(1,2804112281281264459785),(3,532505),(4,34154589667097418238599196),(5,2292174757820739162940198795517965),(6,6936846554034140582602891115757572),(8,1022572628404562865277633052712),(10,1603450797772308516),(12,13422690376),(13,2072817),(14,136903761854528),(15,136903425753172),(18,1333105626238492689),(20,1040449),(21,1585320401456996369),(22,1387247236178837628),(23,12549718044),(25,2031656),(26,572025879736934438),(28,9297843607026580955160),(29,1878069769795026989),(30,8117522257817988202537),(31,911208497890863509114091372561),(33,14228652116),(34,79724055724060),(35,112709404557340),(36,945870819507426041270320177172),(37,16711491696),(38,10201464856),(39,8376937249067602925197608639176708),(40,1182071537709493095706587566690245119874072592),(41,16711360608),(43,1711436585126076501),(44,106115556016156),(45,218257487601682),(46,11678236816),(48,563009333223710740),(49,1974368),(50,16711688345),(51,117108257234972),(52,1139547061073166380),(53,4612122914322903146513),(54,940920268202317147510011043860),(55,63477776521376308143369045004890898456),(56,7464206541842138036332607115165726),(57,1134990127547465752),(58,102),(59,68727060521001),(60,1135023667216056444),(61,7139648368660738458110680604344338),(62,7583785005),(63,97318121750572),(64,72845197015620544632070284),(65,9187446939737579135071),(66,8389533737),(67,792374714866016688725907709968),(68,138551284424828),(69,136902083477568),(70,136903425654868),(72,869298640253190172),(74,136903627595929),(75,1139516821147426860),(77,7121298999746992873632),(80,132507057733676),(84,16711024680),(85,307041169708493863709141647388),(86,11275206696),(87,10201767965),(88,13577312605488510656559),(89,106115490078864),(91,7121240411162475331612),(94,2072825),(95,121510733455388),(96,9187478466036428636329),(97,623986464710450696023807156321),(98,229256563695645),(100,4169459615996702228553),(101,14611262511589399945264),(103,1080956273908129837),(105,16711688318),(106,16980582526),(107,4686035998004377526297),(108,542276072563828970319281201177),(109,2040049),(111,16980123774),(113,136902083256384),(114,4685909891720541372445),(116,68727060594747),(117,16980516990),(118,4612194978517299306521),(119,12987016787981905698833),(120,10331293657554330296342),(121,8117414157133011845148),(125,16174817406),(127,16980123744),(128,16711139424),(129,32039338422156889927409668),(130,41375973990953737147179046127867764760),(131,14966841470),(132,1860087809697595505),(133,16711630906),(134,954869234142969896),(135,169328146325509),(136,102815008776220),(138,120409073868828),(139,2435177399806402363396),(141,1135012671897575453),(142,67405658196827444154982497),(143,16711688288),(146,12953575550),(147,88521089064988),(148,76171513943025593854115912),(149,85222151528476),(150,4612172460519162413081),(151,6936696432327499284508),(152,106115691405438),(153,8117414157133414563868),(154,7241134702150031776791230174150697),(155,3925104036995127626244710827449228681306947600),(156,563017030879035442),(157,227057540292667),(158,96725650673923516201844767),(159,12819325054),(160,3892674588),(161,7748194938613844958135692921389072),(163,864783495821402176),(164,103916398542876),(167,487303126865552715643109935748308973977630),(169,68727060332564),(170,4612172460517820334109),(171,139104932757631),(172,136902687924377),(173,1788098381286285341),(175,1135044008785477696),(176,103366643802238),(178,828755250773033004),(179,7707625163716342400215495013933060),(180,14094726672420039966767),(183,1441205211434975261),(185,5050864749914172980473645314113544),(186,572019281593180205),(188,1135012671898730541),(190,105015911112830),(191,1765464384605634593),(192,479136349937726023128210177313396175863824),(193,4169401049958750461988),(194,88521357598748),(195,106113677910044),(197,1711436585126076445),(198,88520954880028),(199,106113677860892),(200,1788098381286285337),(201,106113677795356),(202,8389492772),(203,7084410014099555205247),(204,1024045),(205,16979574880),(206,917571),(207,7220817620552508310558575129935888),(208,1135043461646377057),(210,16913465389),(212,121510330736668),(213,139100904849436),(216,12617998462),(218,1121514518205702313),(220,38386973855493776128344084),(224,563009332753760285),(226,16711123056),(231,1720444884026663003),(232,940872212109508209211414396944),(234,4612122914325386510377),(235,777516414146263070494477877274),(236,1121506266700120128),(239,106113140965520),(242,1441205211435065375),(243,103365905317932),(245,106115557187628),(246,136353670168597),(247,195720653742157),(248,1062952877964754988),(249,1121513418694099092),(250,4686035998007800348701),(254,115465402853049207104438303),(257,12953313433),(260,1603332600339136533),(261,12885819456),(262,869299194237763628),(263,4648863265240255807504),(269,162730942472230),(270,1657386792661655593),(271,217706389553168),(278,1783483732595408962),(281,132503030710316),(282,132504104607788),(283,215507366297616),(284,106114751733804),(285,139101174472748),(286,224853215133712),(287,16980582553),(291,14020088513050138386517),(292,1769972933713297474),(296,2176900465876313210888),(297,12618009843415447494687),(302,1806001730732261442),(307,12953395353),(308,20671053865),(315,4649079440771953967120),(319,11806425167262682259485),(320,1080967272178647098),(321,5050797887247154353291345630240792),(323,4612194978516494196765),(327,106390158108042179981795401),(328,1824016129241743426),(329,38387896287281850478116914),(330,130870868989675084039168041),(333,12986944723789992402969),(334,6896281735733863674880893567270928),(336,68725651234852),(337,14093884496544566927454),(339,869297543158374444),(342,106114751643692),(343,69826572034089),(345,118790096367874039236542500),(346,64986884103286065670127660),(347,32039854976030799500132368),(348,37783433305407044838768681),(352,106115691405456),(355,12953575568),(358,886398317388788307467369168912),(359,534855084076568316182245810279),(363,29233199584481095741459521069552552758754060402692),(368,563003285439995945),(372,477429394827739140),(374,63473212944554978990662307417128550416),(378,14020912673428395556893),(388,841892318171624013129272672281),(389,7261382443689152683125030380912644),(390,1022576860013924956294701662249),(393,179226167279687),(394,572025878663061589),(395,11363491612271271190544),(396,1638599),(397,1753287),(399,3911115109378759475204),(401,277330608654923735874344075280),(402,886403455692533126056737644585),(403,1139531666635063340),(405,279803768023161510011229995033),(406,3800443658184346435657),(408,4169401056556357263405),(409,508960089106292781),(410,34155954825249611298906159),(412,7139648369266160603111777978515480),(414,136352394772576),(415,119307279974472),(417,62126366760980),(418,11342651478),(419,508967235394838564),(420,1657386790648389673),(421,16979787800),(422,139103053717532),(424,1720444884228071486),(426,886398015157337913459365978116),(429,563003285440184379),(430,3578961109017195421716),(432,68726725173268),(452,4169401056556356968473),(479,20670226451),(481,50583239540741),(498,55615273684231053514563669),(530,124826092304153396034289690),(540,990909029432852621),(549,169330495266845),(558,139104865722396),(562,1441253042338406429),(568,13577312604388260913200),(610,186923151433747),(625,23891640387),(653,563003285574426653),(748,4612122914325050720276),(749,3481897),(750,3449173),(751,3547417),(754,63473212944551049206940270580138754064),(762,14757800630218742456338),(766,229256362344498),(778,118210453528729),(781,1080965075907248214),(789,3514653),(790,3547421),(801,3449129),(803,3547433),(808,3547437),(818,3547445),(819,3383611),(832,3547457),(841,3449161),(849,3481959),(853,3481969),(857,37783433354953238615048212),(861,3383639),(872,1080956277935153192),(877,572019281995628589),(878,3514721),(883,3449189),(890,218257487716356),(910,50776581704429685593735172),(911,85838345315541998721253396),(916,169330495340549),(968,15237839337042702377063),(1000,1523770),(1036,136903493492905),(1050,1441214009675620369),(1081,12987016787980898795549),(1086,3416373),(1087,208915598770235),(1088,3449141),(1090,3416405),(1091,20670013476),(1092,3481957),(1093,2924853),(1097,3383655),(1098,2941285),(1107,3514709),(1112,20669939753),(1113,20670013481),(1119,7140254960792178717257078313394245),(1125,162730942472200),(1130,12987016787982039982112),(1136,1878051627852922900),(1140,3383679),(1141,12986944728738130567197),(1143,38387896287285699708436560),(1147,196819964190787),(1151,4612172457769041264672),(1154,118761551200325),(1155,14362804376),(1160,111225861386506744732852297),(1162,38387896273767753061204048),(1167,119310501748820),(1170,2629941),(1174,85838345315523856779345932),(1177,3416421),(1183,1607853794636169308),(1197,292760366474330132),(1205,106115422945430),(1207,210565000568940),(1222,13577375657532561612880),(1227,8254947364),(1232,1540282755446382614),(1237,13577312604388260847633),(1238,563017029805178916),(1252,3514649),(1259,118210252177561),(1260,16711663769),(1277,2398292924906760044552),(1300,25569361956),(1307,139102986403949),(1315,1711437685778554909),(1324,169328750395412),(1329,1441187619047579689),(1333,68726725247012),(1335,995415928669397190),(1336,208915598639149),(1338,1603328202158407701),(1339,314470926228473253214418092048),(1349,12752068761),(1361,12550865071),(1374,210565000568945),(1378,2695449),(1381,16711688250),(1387,10330613552982870097937),(1391,195718774595620),(1393,14093884496544566927422),(1396,46734143463449),(1418,486432745120645188),(1426,23891640361),(1434,968380035106193552),(1436,115462746521867953882996756),(1439,1657394489444884528),(1440,1531277205727518740),(1441,195720653922340),(1448,1720444884227678255),(1449,1720444883153936415),(1455,1441205211435089949),(1457,1441187618846269481),(1477,1441214007528112169),(1516,37783433354953238614933524),(1518,99136086636484344456749124),(1521,29319956398876568391630864),(1527,563003285439995929),(1530,4612235519711716933712),(1531,14093884496544365551703),(1532,68727664943140),(1536,1121514518205628585),(1539,990910679573168328),(1541,1121518367436087494),(1550,792346913925993517147199242249),(1552,959377234703098004),(1561,46733807919129),(1570,4169459615997910188102),(1578,13577312605487772540976),(1579,195721459277865),(1581,1139531116745236628),(1591,1121513418694000809),(1593,1612358493171146822),(1599,118761551200349),(1605,262472608284899501994368417808),(1607,1441205211434917905),(1612,208915598680155),(1634,118211795796121),(1640,3099395317541934088196),(1644,23891681325),(1648,12987079838376621506589),(1649,169327542345747),(1657,28253716516),(1668,195721459277860),(1676,136897520074816),(1678,69827377897508),(1693,16711688379),(1699,972894627433521260),(1711,67402300466009932905021520),(1716,572019281995890733),(1717,68725986992153),(1726,16644784332),(1741,1720444884831944751),(1745,2576145826152753955805151369764905),(1760,37782916796572980434305056),(1762,572025879736934448),(1773,4685981960860659482665),(1792,12953551035),(1796,27985322029),(1813,111225344864155832655814697),(1869,227057674633275)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2296215 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x41c0cb814903cd 0xdc6058055008a 0x59407080af120e 0x994130815d00fe) (w 0x38c021803784e6 0x22c0498153035a 0x351c18c80bd0fd6 0x22c05e87eb09e2)) (q (w 0x7600e80e30086 0xa3202ac13f04c1 0x740a3407f8222 0x57c04580bd0fd6) (w 0x316c193401d817a 0x2ca045c0670356 0x1fa048c091008a 0x2be0be807f8292))) (q (q (w 0x172059c13f1515 0x11c07940b98326 0xe4c25340bb8352 0x17c0c085e481a3) (w 0x38616e82ab058e 0x26a071c07f0559 0x5240b0409b8472 0x41e0c6818500ba)) (q (w 0x3a409c83b706c1 0x3a62af824b09e2 0x1760b080af00b9 0x132057c01d0fd1) (w 0x44e0038111810a 0x214031810110c5 0x4040cd886880c7 0x14c3a2406380c6)))) (q (q (q (w 0x1e740318789000e 0x52402e406380c6 0x6dc029803280bb 0x406080875e80a7) (w 0xca029c05300c5 0x1c0804063836e 0xab2029c0af00a6 0x402941018406)) (q (w 0x212428d802e8003 0x202029c0db012a 0x1fc02e8233008a 0x88c31582d680bb) (w 0x19e418183050426 0x3142ec895b0cc6 0x5dc03fc0a70896 0x44c029886300ba))) (q (q (w 0x10fc15087d1027e 0x6740ea8019034e 0x7fc0f04019810a 0x19e4328829505c6) (w 0x13fc538803b0e66 0x2140ce80190432 0x98200cc1a7087e 0xee43482750112)) (q (w 0x2d403984751341 0xaac11b825f0566 0x2e2c41a8b6303ca 0x220435d88890cf6) (w 0x42c016865b0cc2 0x36c13a88650076 0x6403c87ff10d2 0x2bc0218001034e))))) (q (q (q (q (w 0x1c7410b80ca8033 0x221c0f2872900b6 0xefc41a878b0496 0x14c02a878680a7) (w 0x15d439986810cca 0x36c13a80a90da2 0xcc000879f087e 0x2bc02180190e8a)) (q (w 0x86427f8dc08033 0x1f4403f810680ab 0x10fc08981a705c2 0x156021816300aa) (w 0xec17589250059 0x21a406d8865044a 0x58c000805500f2 0x41a01dc0af0032))) (q (q (w 0x1e1c107814d11d6 0x20d417280cf042e 0x10fc0b188ff00a6 0x1ccc332868101b6) (w 0x2a402b87310dba 0x401980db0da2 0xec3c487450f3e 0x276200cc0430032)) (q (w 0x4546be403b827e 0x41c14580bb00a7 0x156033813f0292 0x1c7c091801302cd) (w 0x5bc10982b7028a 0x18ac33d8c8f16be 0x15c43318881132e 0x5dc2238c9905ea)))) (q (q (q (w 0x69c0ca84fd09da 0x5140a684248027 0x152c2a6821f045a 0x5bc458815b0426) (w 0x1a043328c8f16be 0x13f400987270e66 0x111c0d3819509da 0x401d819900aa)) (q (w 0x742009c085033a 0x1cb409e8c8f16c6 0x110c21986670cf6 0x22cc150865b1102) (w 0x4c3e8824b0abe 0x40d38085033a 0x4e05780190226 0x176c33d8c1d0385))) (q (q (w 0xbc01686611102 0x9d420581a700ce 0x21a406d8865044a 0x3154102800c805b) (w 0x2d40398321004a 0x545a1821b09e6 0x33cc35580f70982 0x1aec43e89330c86)) (q (w 0x19f40498005002e 0x27ec33b86790cf6 0x1d840bb816f12b6 0x9da002c225034e) (w 0x2e2c175821d02da 0x33cc33d870b191e 0x1401684f50012 0x102c13a8865044a)))))) (q (q (q (q (q (w 0x1ffc1d9886901b6 0x2bc00081a70ec2 0x952002c0130032 0x1c9c3998665009e) (w 0x26125855f10fe 0x1e7c06d86d11a8d 0x1e743a2840b00ce 0x1192006c019000a)) (q (w 0x111c2ba87330d02 0x36c368800d04ea 0x43cf87450f3a 0x2ba002c005015e) (w 0x16002800d800e 0x4e06a80eb10c5 0x83c159888b1165 0x14f4103816d02fe))) (q (q (w 0x1c2c41a8b8b05d6 0x1a467984170cf6 0x1ff411281a709ca 0x5c22e8578802f) (w 0x4c00081ab01aa 0x4a00bc0af000a 0x112c440867b04fe 0x2bc0028001002e)) (q (w 0x247c2388810802f 0x19c67983cb0e16 0x4c3af81a7044a 0x139406a834d0002) (w 0x660d5834d0af2 0x23541028479043d 0x1bd418f80251c56 0x5410d84f305e2)))) (q (q (q (w 0x1b7426088b11686 0x24cc3218cf30d56 0x19fc04c80a510fa 0x256c33c867b0cfa) (w 0x69c0bb822504fe 0x1400080158026 0x5c02180af0032 0x38243204017800a)) (q (w 0xe4410380031196 0xd2410e81e302da 0x1c2c3268a6305d6 0x86427a8cf30cf6) (w 0x1400080130346 0xd72001c0af002e 0xc0008015014e 0x340578017000a))) (q (q (w 0x1406a879c8007 0x3a43e840038006 0x16a002c043005e 0x6bc02085ed077e) (w 0x29c0e081ef125a 0x138c4d5800502ee 0x199431686e70d56 0x15c399872d0e5e)) (q (w 0x22002c4f10086 0x1f4443f87270276 0x6540d783b3005e 0x2bc000800509e2) (w 0x1c7c04c8cd08013 0x12ec0a284ab06ae 0xd14043831717c6 0x6540d783b3050e))))) (q (q (q (q (w 0x554114821702ee 0x1cc436e862d0cca 0x138c399868116be 0x111c2ba872d0dce) (w 0x3443a7400d89e2 0x41418b8c6f029a 0x2d7c271800d0ebe 0x1a0433286e70dba)) (q (w 0x8a4399872d0e62 0x5dc0aa8575042e 0x142788009088e 0x160008003015e) (w 0x14004c04b00c5 0x56440940058006 0x4e4828bdc801b 0x10c421e80110d1d))) (q (q (w 0xe4c188832d17ba 0x403a800d05fa 0xd1402587ff036e 0xc002876110d2) (w 0x3bc64540118086 0xf242178015894a 0x311417b82fb0a2e 0xe4c19a8311162a)) (q (w 0x13cc63f8014802f 0xe4c19a801709ce 0x1b643498012802b 0xc6c01b4013802a) (w 0x204c009834507a2 0x4403a8c6f0816 0x21a4025827d068a 0x1ffc05780030002)))) (q (q (q (w 0x2bc00380050ec2 0x4606a8032800b 0x160028003036e 0xd141d2835b0019) (w 0xe419881b10fa2 0xcc05780070086 0xc0db8001000a 0x10c0598038801b)) (q (w 0x5e400180af000e 0x150a006c005001a 0x1c2c2ae81e30016 0x145c5fc81530ca2) (w 0x204c3f786ed0dce 0x5641998cd9068e 0x6b411084f500ea 0x60c40c874e8017))) (q (q (w 0x6b4019800d0016 0xc0db8001000e 0xca005c0af000a 0xc0db800b0096) (w 0x2e00181b70022 0x360db823f0065 0x29c1a181b10fa1 0x2c00680090236)) (q (w 0x62a008c0050006 0xccc40986e70e5a 0xcc13e8c6f19b2 0x2427a80110086) (w 0xc0db8001001a 0x1d3a004c00b000a 0xe4021818318de 0x1d7c026834b04e6))))))) (q (q (q (q (q (q (w 0x400381ad0012 0xe05780050006 0x218a002c19910c9 0x16943cf400781f6) (w 0x37c43440098f3a 0x37c001400b81a6 0x460328868801b 0xca003c065000d)) (q (w 0x12009c00301a6 0x1f4565400581b6 0xc00681a5000a 0x21a406d8864800b) (w 0x2e0058002801b 0xca00ac0d30ebd 0x1dc0a040178152 0x6606980fb10c6))) (q (q (w 0x9600580050006 0x29aa003c0070005 0x94223800709e2 0x540d3800b0002) (w 0xca003c0130006 0x64009401584de 0x4e00280030016 0x83200cc1270519)) (q (w 0x9603087d10262 0x92016c20d0fa1 0x1ccc316812101fa 0x111c00b84f10aea) (w 0x40a00bc09d02e2 0x1b427684c1001e 0x1984444855f00c2 0x111c09088810e5a)))) (q (q (q (w 0x96c331862b125a 0x674000800b034e 0x48407e8125005a 0x69c12d86630c56) (w 0x5c40018005002e 0x2740058001088e 0x5c04280070026 0x1400180010026)) (q (w 0x20fa000c0070016 0x16a44314003811a 0xa4105800d000b 0x1e0cc81c50002) (w 0xa8a005c267015d 0x92411e856108fe 0x94a007c6890d1a 0x11ec5fb81430a92))) (q (q (w 0x73c176800f0626 0x224c4748c7311ee 0xe4437182110d76 0x147425e86db0732) (w 0x400384f51ad2 0xca007c075035a 0x47c0008007055e 0x4e0008029015e)) (q (w 0x40038175001d 0x14745fa40078026 0x4e0ec8810801f 0x2e00080290015) (w 0x401480af0012 0x1284262807a802f 0x2b8c1518d090a7a 0x1aac36e898d0a3a))))) (q (q (q (q (w 0x1d447485dd0dce 0x1c9c396872f0e62 0x1e4c278843f048e 0x156400580ad0f16) (w 0xada005c001002e 0xc2425d4017839e 0x1ce433288851266 0x2b1419740258e82)) (q (w 0x55c000402d81ba 0x2fdc600884c806f 0xe6000856504f2 0xc0c1da83c30615) (w 0x1cf401285fd0d46 0x159412580390e72 0x204c00087ff0a3a 0x26c0a880b88073))) (q (q (w 0x1f440448aa312d6 0x1c02c82790072 0x8c0bd802c8073 0x2d4c5a880168047) (w 0x5e000824b004a 0x2a8c04d81931669 0x8c00b87d10112 0x32406184f309ce)) (q (w 0xe418e82fd0726 0x1474057827900b2 0x1d8405180010ffe 0xe240944017800e) (w 0x1d8400b817101ca 0x9e400580371082 0x40548029015e 0x2bc00480750066)))) (q (q (q (w 0x4da004c0010052 0x184436b87390092 0x10fc2ac806b11c2 0x67c0588582802f) (w 0xea4024803f14ee 0x1aac1788303074e 0x1acc47485df0dce 0x1ccc396872f17b2)) (q (w 0xa0c12380a30e4e 0x8e27880010ab2 0x6d441b896f17ed 0x13c400085590a3a) (w 0x8e03a8023100e 0x13c40008559001d 0x2a401180750726 0x401480af0066))) (q (q (w 0x2cfa007c0090016 0xc7c38e835103f2 0xe9c1d48049007e 0x177c35581af0606) (w 0x4b45ec86b311d2 0x28c39387330e5e 0x1e4c3a284f1048e 0x156400780ad0f16)) (q (w 0x2e000800b0012 0x29bc007c11d07c5 0x2bc08f80328047 0x21a2012c0010052) (w 0xa4057402d81fe 0x21408f802c806f 0x47c19e4025804a 0x960008037004a)))))) (q (q (q (q (q (w 0xb612b8a750bf9 0x3cc099804700a5 0x20fc042808c8073 0x29c0c780f48077) (w 0x31c3e88a590126 0x1ccc332826d0c2a 0xae42b8884b067e 0x10fc0008559062a)) (q (w 0xfe0d387fd004a 0x1061d9800b0049 0x4014803f0fd1 0x35ac3af403f8082) (w 0x2f6201fc025007e 0x42ac84fd0606 0x2140204043804a 0x36c01283150c36))) (q (q (w 0xa401f801d04f6 0x28a412340478002 0x1564023804d09e2 0x1040d380250002) (w 0x9bc15f82b4808f 0x212419184af02c6 0x5c6cd847b08ee 0x13b40f586d70e72)) (q (w 0x1f44470819d0086 0x28c574806b025a 0x69c0238bef01da 0x10401f80db003a) (w 0x940038559087e 0x212a00bc0010052 0xce4070847b13ae 0x1b5c13687fd00de)))) (q (q (q (w 0x2d4c2d4886316a2 0x25c3e880250e72 0x1c0008029015e 0x7600b88690ebe) (w 0x7443e89330059 0x1f441258565034e 0x2bc4348007012e 0x243af80010052)) (q (w 0x7601283b3002e 0x1792016c0070201 0xbbc15582c700be 0x1ce45a88b53005a) (w 0xb613680250002 0x21f4499820904ad 0x74218843d005a 0x16a43e888630496))) (q (q (w 0x21a411d87fd012e 0x5c0048007034e 0xa4057818f004a 0x763af80010766) (w 0x296443181090cb5 0x25c3e8801b0aca 0x401480af04da 0x240d3875f10d2)) (q (w 0x29c01283b3002e 0xa7200dc007003a 0x229c4448b411686 0x2d4412b86630cc2) (w 0xbc3e8824b1672 0xc0c308873915ae 0x69c0f68c3311c2 0x6c0668001000e))))) (q (q (q (q (w 0x941d980170012 0x74217803c803b 0x2400380cd005e 0x6c01283b3002e) (w 0x2bc00b8869000a 0x1d200ec0010052 0x1b5c14d84a9064a 0x40d388e10de2)) (q (w 0x240b8809f0882 0x6c00e83b3002e 0x148c166402d804a 0x3384254814b0646) (w 0x1b5c0788ad70536 0x238418186f10c22 0x1d40d38ae91866 0x2400081b9005a))) (q (q (w 0x3343fe80170766 0x27c01281710882 0xada00dc01b003a 0x2d4c56b8b411686) (w 0xf94039401d96a2 0xb600b80250002 0xb407c803103bd 0x1d840c7826f0826)) (q (w 0x2bc00d85a5002e 0x1b8a016c0010052 0xb40098adf0f22 0x9bc0128009034e) (w 0x63c15387d10aca 0x6c2d280170ec2 0x1c1d98029015e 0x2ba009c0750002)))) (q (q (q (w 0x6c00080291596 0x229c444801c805b 0x198c33088e91392 0xb412582570cb6) (w 0x4c0518c330606 0xa405785a50ffe 0x24000801b034e 0x4e01283b3002e)) (q (w 0x1f442b2826f0211 0x296432d80011a76 0xa40578d3b0fa2 0x5c00481a70002) (w 0x4c05380250766 0xa400d8d190036 0x1d82004c0170002 0x191c46540118022))) (q (q (w 0x2400f883e8027 0x102404540178ad6 0x19c0798439069a 0xd340038059031e) (w 0x4bc05f81188037 0xb1c164804501e6 0x760d0823505de 0x434004803b1081)) (q (w 0x19c00e402d8012 0x9b4153802d00ca 0x1640128001031e 0x1e44383401d800e) (w 0x1d14637874f1222 0x13413784f10222 0x156400487550ebe 0x75a016c0250002)))))))) (q (q (q (q (q (q (w 0xb43b0402f811e 0x5a00ec075003a 0x6e00e834b0036 0xab4160801903e1) (w 0x6602c81870326 0xe405d80bf1af9 0x16404881e6803b 0x7c2016c0070472)) (q (w 0xc602c809101c6 0x13c42ac849d17e9 0x401280330152 0xe455e82a28073) (w 0xcc054851d0ab2 0x53a01cc0750002 0x2b8c4c6853d03fa 0x1aac36e80750a3a))) (q (q (w 0x1cbc398889311d2 0x13c401c856d0e4e 0xb7400380330152 0xe601280010ab2) (w 0x8d4146812b03e1 0x6402c8863003a 0xf615f8d3b003b 0x70a00ec2bf0039)) (q (w 0x17d4010847b0056 0x5a474d82b7005e 0x1c0008b530496 0x9740d38009004a) (w 0x23a433382910c96 0x176c33186dd0cb6 0xae11681910cc2 0x6400e826f05dd)))) (q (q (q (w 0xac3e880b7057e 0x6c02c84e509da 0x10cc01c80010ab2 0x6600380250886) (w 0x218c06c80a10039 0x7600380250002 0x7600e80db0501 0xe40d380190329)) (q (w 0x315c03b81348033 0xb7400c802b89e2 0xe403a80010ab2 0x2401580028033) (w 0x72001c0010ab2 0x1c02c803d09ca 0x763e882dd0006 0x74278893f18ad))) (q (q (w 0xc00c81a70542 0x42ac803900ea 0x1d2001c01b05ba 0x66085824b0526) (w 0x6400ec0890061 0x2ac2b184770836 0x34272836509ce 0xc4348001004a)) (q (w 0x23ba00cc0070012 0x1d428e80c30106 0x42c40985650726 0x24420802d18de) (w 0xae000802504de 0x1b9c385830d1319 0x1d4017c4bd0dc6 0x64015879f034e))))) (q (q (q (q (w 0x21a400680250002 0x357c06040198006 0x30c28e85650726 0x31bc03a810b1026) (w 0x9bc0048841005a 0x4a015c001004a 0xa3c48a86e10a6a 0x941c9800108f6)) (q (w 0x14d46d189148027 0x5cc011830f0656 0x92c009884d07e2 0x139c00e810b0aca) (w 0x69c00084e509e6 0x64015879f004e 0x21a400380091082 0xc00683930036))) (q (q (w 0xbdc0f94013804a 0x1b8c12b84c10126 0x159412587910cb6 0x4c00e88130216) (w 0x69c000826f09ca 0x3400c802b0f3e 0x24001884110d2 0x1d40178075000e)) (q (w 0x64015879f034e 0x40018869001a 0x16940024003804a 0x43c67181168027) (w 0x89c474866516a6 0x376c37186ed042a 0x69c03a8a37097a 0x50412585a50066)))) (q (q (q (w 0xc00b8013069a 0x16401280010036 0x22542714003800e 0x1ffc278807518e6) (w 0xbcc3fe819d0b4a 0x401b80010006 0x31c1678cc48007 0x301a009c00107e6)) (q (w 0xfc4011800f069e 0x1e7c63783190186 0x3e05480250002 0x1aac36e81fd00e1) (w 0x1cbc39881f711d2 0x371401a84f10e4e 0x3c2ac8447148e 0x2a403a851d017a))) (q (q (w 0xc0128033002a 0x1c00080370052 0x21cc5a18050801f 0x2224010816916a6) (w 0x94433388e90dba 0x196c33186610496 0x5c40d382690fa2 0x940038003013a)) (q (w 0x200ac00f0002 0x69c001802501ae 0x1f440498a58802f 0x69c30a80199842) (w 0x6e0008037001e 0xe2c1a080e704c5 0x9b401281630956 0x2448f8001006e)))))) (q (q (q (q (w 0x741538018803b 0xc6c23d81f50556 0x26b417b801b1096 0x19940d384470ab2) (w 0x291c39886dd0e66 0x5c3af80250006 0x1c0008037001e 0x11ec1aa88be8033)) (q (w 0xc641808cc51096 0x5c3af80191022 0x1b9c36e8b2509fa 0x1cb439886bb1126) (w 0x111c52389ad0e4e 0x69c00180250ab2 0x6603a8001001e 0x8ec0028e010029))) (q (q (w 0x401b801910d2 0x13cc1744015800e 0x9645928b43014a 0x1d0439c86651266) (w 0x212c23d8bf70526 0x1f442b2824b0026 0x3c0d38003012e 0xdc002851d004a)) (q (w 0x1d7a001c001000e 0x644348003002a 0x34ec01b400380ea 0x1e4432d40058002) (w 0x143e882690aca 0x34000803704de 0xc03a800f002e 0x13468e8010800b)))) (q (q (w 0x69c0028001006e 0xdc0018065001e 0xe00180bd0002 0xc012803b0015) (w 0xc41f801f0012 0x5c00740038012 0x1ff4032874d0ffe 0x243f98001006e)) (q (w 0xc3fe85a50006 0x1006e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h3 h26 h28 h30 h44 h50 h52 h58 h59 h64 h81 h91 h105 h122 h123 h125 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17),Z4101,(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17),(R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17)⟩,(R u7 Z1145 7),Z2260,Z3412⟩,⟨Z386,Z1447,Z2394,Z3619⟩,⟨Z602,(R u50 Z1728 50),(R u50 Z2772 50),Z3820⟩,⟨Z779,(R u37 (R u7 Z1974 7) 37),(R (R Z3232 u59 59) u64 64),Z3978⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,Z1197,(R u37 Z2291 37),Z3446⟩,⟨(R u26 Z454 26),Z1541,Z2444,Z3666⟩,⟨(R Z675 u30 30),Z1822,Z2815,Z3861⟩,⟨Z876,Z2054,(R u128 Z3301 128),Z3998⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4138,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1223,Z2342,Z3509⟩,⟨(R (R Z519 u3 3) u27 27),Z1581,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨(R u7 Z714 7),Z1866,(R (R Z2884 u52 52) u64 64),Z3886⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2142 u58 58),Z3317,Z4053⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4161 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2368,Z3568⟩,⟨Z574,(R (R Z1627 u28 28) u30 30),(R u37 Z2716 37),Z3764⟩,⟨(R u71 Z751 71),(R u37 Z1911 37),(R u57 Z3116 57),Z3958⟩,⟨(R Z1098 u30 30),(R Z2196 u59 59),Z3341,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4106,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1163 71),Z2264,Z3427⟩,⟨(R u1 Z396 1),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2408,Z3644⟩,⟨Z615,Z1749,Z2794,Z3827⟩,⟨Z790,(R u101 (R u71 Z2000 71) 101),(R u128 Z3247 128),Z3984⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4125,(R Z162 u3 3),(R Z162 u3 3)⟩,Z1202,(R u101 Z2311 101),Z3454⟩,⟨(R u26 Z460 26),(R Z1552 u90 90),(R (R Z2458 u44 44) u64 64),Z3696⟩,⟨Z681,(R Z1840 u44 44),Z2829,Z3874⟩,⟨(R u50 Z880 50),(R u57 Z2074 57),(R u128 Z3305 128),Z4006⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4143,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1232,Z2346,Z3519⟩,⟨(R u91 Z538 91),(R u91 Z1585 91),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3742⟩,⟨(R u7 Z722 7),(R u37 Z1885 37),(R u57 Z2924 57),Z3944⟩,⟨(R (R Z1019 u82 82) u83 83),(R Z2165 u105 105),Z3322,Z4057⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4165 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2374,Z3591⟩,⟨Z579,(R (R Z1631 u28 28) u64 64),Z2755,Z3780⟩,⟨Z764,(R u37 Z1915 37),(R u57 Z3124 57),Z3964⟩,⟨(R (R Z1124 u82 82) u85 85),(R (R Z2220 u105 105) u123 123),Z3372,(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4111 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1186,Z2268,Z3433⟩,⟨Z410,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2420,Z3653⟩,⟨Z628,Z1773,(R (R Z2802 u114 114) u117 117),Z3831⟩,⟨Z797,Z2025,(R u128 Z3293 128),Z3989⟩⟩,⟨⟨⟨Z185,Z4129,Z185,Z185⟩,Z1210,Z2330,Z3469⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),Z1557,(R u128 Z2464 128),Z3708⟩,⟨Z700,Z1845,Z2859,Z3878⟩,⟨Z924,Z2086,(R u128 Z3309 128),Z4010⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4148 u115 115),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R u26 Z1309 26) u28 28) u30 30),Z2351,Z3534⟩,⟨Z551,(R u91 Z1592 91),Z2691,Z3756⟩,⟨(R u71 Z736 71),(R u101 Z1895 101),(R u128 Z3095 128),Z3949⟩,⟨Z1025,Z2170,Z3326,(R Z4062 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1428 91),Z2381,Z3610⟩,⟨Z593,(R u37 (R u1 Z1666 1) 37),(R u50 Z2764 50),Z3786⟩,⟨Z771,(R u101 Z1937 101),(R (R (R Z3181 u30 30) u58 58) u64 64),Z3969⟩,⟨(R Z1128 u82 82),Z2252,Z3382,Z4082⟩⟩⟩,⟨⟨⟨⟨Z152,Z4115,Z152,Z152⟩,Z1193,(R u37 Z2278 37),Z3439⟩,⟨(R u26 Z446 26),Z1534,Z2433,Z3660⟩,⟨(R (R Z651 u69 69) u73 73),(R (R (R Z1814 u67 67) u97 97) u115 115),Z2808,Z3837⟩,⟨Z805,Z2031,(R u128 Z3297 128),(R Z3994 u115 115)⟩⟩,⟨⟨⟨Z261,Z4133,Z261,Z261⟩,Z1219,Z2336,Z3503⟩,⟨Z497,Z1569,(R u50 Z2560 50),Z3715⟩,⟨Z704,Z1853,Z2875,Z3882⟩,⟨Z971,Z2135,(R u128 Z3313 128),Z4015⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4152,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R (R u26 Z1313 26) u30 30) u58 58),Z2361,Z3550⟩,⟨(R (R Z569 u28 28) u44 44),(R u91 Z1598 91),(R (R Z2695 u114 114) u115 115),Z3760⟩,⟨(R u71 Z745 71),(R u37 Z1907 37),(R u57 Z3106 57),Z3953⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),Z3333,Z4067⟩⟩,⟨⟨(R u71 Z363 71),Z1438,Z2386,Z3615⟩,⟨Z597,Z1723,Z2768,Z3792⟩,⟨Z775,Z1958,(R (R Z3209 u122 122) u125 125),Z3973⟩,⟨(R u7 Z1137 7),Z2256,Z3388,(R Z4093 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z4103,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1146 7),Z2261,Z3415⟩,⟨(R u1 Z389 1),(R Z1469 u30 30),Z2395,Z3620⟩,⟨Z605,(R u50 Z1729 50),Z2773,Z3823⟩,⟨Z780,(R u101 (R u71 Z1988 71) 101),(R (R Z3233 u59 59) u64 64),Z3979⟩⟩,⟨⟨⟨Z159,(R Z4122 u115 115),Z159,Z159⟩,Z1199,(R u37 Z2294 37),Z3449⟩,⟨(R u26 Z456 26),Z1542,Z2450,Z3668⟩,⟨(R Z676 u30 30),Z1825,Z2817,Z3866⟩,⟨(R u50 Z877 50),Z2056,(R u128 Z3302 128),Z4002⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4139,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1224,Z2343,Z3510⟩,⟨(R u91 Z525 91),Z1582,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3722⟩,⟨(R u7 Z716 7),Z1868,(R (R Z2885 u52 52) u64 64),Z3939⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z2143 u44 44) u58 58),Z3318,Z4054⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z4162 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2370,Z3569⟩,⟨Z575,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2722 u49 49),Z3775⟩,⟨Z758,(R u37 Z1912 37),(R u57 Z3117 57),Z3959⟩,⟨(R Z1102 u30 30),(R (R Z2217 u105 105) u123 123),Z3351,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4107,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1175 71),Z2265,Z3428⟩,⟨(R u1 Z398 1),(R (R Z1496 u89 89) u125 125),Z2409,Z3645⟩,⟨(R Z620 u5 5),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2795,Z3828⟩,⟨Z791,Z2011,(R (R Z3263 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨(R Z163 u3 3),(R Z4126 u60 60),(R Z163 u3 3),(R Z163 u3 3)⟩,Z1203,(R u101 Z2317 101),Z3456⟩,⟨Z462,Z1553,(R Z2459 u64 64),Z3701⟩,⟨Z683,(R (R Z1842 u44 44) u52 52),Z2830,Z3875⟩,⟨(R u26 Z881 26),(R u57 Z2076 57),(R u128 Z3306 128),Z4007⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4144 u60 60),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2347,Z3524⟩,⟨(R (R Z541 u67 67) u73 73),(R u91 Z1586 91),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3746⟩,⟨(R u7 Z723 7),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3945⟩,⟨(R (R Z1020 u82 82) u83 83),(R (R Z2166 u105 105) u122 122),Z3323,Z4058⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4166 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 Z1425 91),Z2375,Z3593⟩,⟨Z581,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2757,Z3782⟩,⟨Z765,(R u101 Z1932 101),Z3158,Z3965⟩,⟨(R (R Z1125 u82 82) u85 85),(R (R Z2222 u105 105) u123 123),Z3373,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4112,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1187,Z2269,Z3434⟩,⟨Z440,Z1528,Z2424,Z3654⟩,⟨Z629,(R Z1787 u3 3),(R (R Z2804 u114 114) u117 117),Z3832⟩,⟨Z798,Z2028,(R u128 Z3294 128),Z3990⟩⟩,⟨⟨⟨Z186,Z4130,Z186,Z186⟩,Z1212,Z2332,Z3472⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),Z1562,(R u128 Z2467 128),Z3710⟩,⟨Z701,Z1848,Z2862,Z3879⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2117,(R u128 Z3310 128),(R Z4012 u115 115)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4149,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2353,Z3545⟩,⟨Z557,Z1594,Z2692,Z3757⟩,⟨(R u71 Z739 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u128 Z3096 128),Z3950⟩,⟨Z1032,Z2181,Z3327,Z4063⟩⟩,⟨⟨Z360,(R u91 Z1429 91),Z2382,Z3611⟩,⟨Z594,(R u37 (R u1 Z1672 1) 37),(R u50 Z2765 50),Z3787⟩,⟨Z772,(R u101 Z1938 101),(R (R Z3183 u30 30) u58 58),Z3970⟩,⟨Z1129,Z2253,Z3384,Z4085⟩⟩⟩,⟨⟨⟨⟨Z155,Z4116,Z155,Z155⟩,Z1194,(R u37 Z2281 37),Z3441⟩,⟨(R u26 Z450 26),Z1535,Z2435,Z3661⟩,⟨Z652,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2810,Z3840⟩,⟨Z808,Z2033,(R u128 Z3298 128),Z3995⟩⟩,⟨⟨⟨Z264,(R Z4135 u115 115),Z264,Z264⟩,Z1220,Z2339,Z3505⟩,⟨Z500,(R Z1574 u27 27),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3716⟩,⟨Z705,Z1854,(R (R Z2880 u52 52) u64 64),Z3883⟩,⟨Z973,(R (R Z2138 u44 44) u58 58),(R u128 Z3314 128),Z4016⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4158 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2362,Z3563⟩,⟨(R (R Z571 u28 28) u44 44),Z1603,(R (R Z2696 u114 114) u115 115),Z3761⟩,⟨(R u71 Z746 71),(R u37 Z1908 37),(R u57 Z3110 57),(R Z3955 u115 115)⟩,⟨Z1080,(R (R Z2193 u44 44) u59 59),Z3335,Z4068⟩⟩,⟨⟨(R u71 Z365 71),Z1439,Z2388,Z3616⟩,⟨Z598,(R u50 Z1724 50),Z2769,Z3801⟩,⟨Z776,(R u37 (R u7 Z1962 7) 37),Z3211,(R Z3975 u115 115)⟩,⟨(R u7 Z1139 7),Z2257,Z3390,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z4104,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1148 7),Z2262,Z3424⟩,⟨(R u1 Z392 1),(R Z1470 u30 30),Z2401,Z3632⟩,⟨Z609,(R u50 Z1732 50),Z2777,Z3824⟩,⟨Z785,(R u101 (R u71 Z1997 71) 101),(R (R Z3234 u59 59) u64 64),Z3980⟩⟩,⟨⟨⟨Z160,(R Z4123 u115 115),Z160,Z160⟩,Z1200,Z2299,Z3451⟩,⟨(R u26 Z457 26),Z1546,(R (R Z2456 u44 44) u64 64),Z3670⟩,⟨(R Z678 u30 30),Z1831,Z2821,Z3868⟩,⟨(R u26 Z878 26),(R u57 Z2067 57),(R u128 Z3303 128),Z4003⟩⟩,⟨⟨⟨Z287,Z4140,Z287,Z287⟩,Z1225,Z2344,Z3512⟩,⟨Z526,Z1583,Z2613,Z3724⟩,⟨(R u7 Z719 7),Z1869,(R u128 Z2896 128),Z3940⟩,⟨(R (R Z1017 u82 82) u83 83),Z2161,Z3319,Z4055⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4163,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2372,Z3570⟩,⟨Z576,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2753,Z3776⟩,⟨Z761,(R u37 Z1913 37),(R u57 Z3118 57),Z3960⟩,⟨Z1122,(R Z2218 u105 105),Z3352,(R Z4074 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4109 u115 115),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,Z2266,Z3430⟩,⟨(R u1 Z402 1),(R (R Z1497 u85 85) u125 125),Z2414,Z3651⟩,⟨(R Z621 u5 5),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2799,Z3829⟩,⟨Z795,Z2022,(R u128 Z3291 128),Z3987⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z4127 u60 60),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1205,(R (R Z2325 u105 105) u125 125),Z3458⟩,⟨Z479,Z1555,(R (R Z2460 u44 44) u64 64),Z3703⟩,⟨Z688,(R (R Z1843 u44 44) u52 52),(R (R Z2855 u115 115) u117 117),Z3876⟩,⟨(R u50 (R u26 Z882 26) 50),(R u57 Z2080 57),(R u128 Z3307 128),Z4008⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4145,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2348,Z3530⟩,⟨Z546,(R u91 Z1590 91),(R (R Z2620 u49 49) u59 59),Z3752⟩,⟨(R u7 Z725 7),(R u101 Z1889 101),(R u57 Z2928 57),Z3946⟩,⟨(R Z1021 u83 83),(R (R Z2167 u105 105) u122 122),Z3324,(R Z4060 u115 115)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4167,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 Z1426 91),Z2377,Z3596⟩,⟨Z582,(R u128 Z1641 128),(R u50 Z2758 50),Z3783⟩,⟨Z768,(R u101 Z1934 101),(R (R Z3179 u58 58) u64 64),Z3966⟩,⟨(R Z1126 u85 85),Z2250,Z3375,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1189,Z2270,Z3436⟩,⟨(R u26 Z443 26),Z1529,Z2429,Z3656⟩,⟨Z635,(R Z1788 u3 3),Z2806,Z3833⟩,⟨Z801,Z2029,(R u128 Z3295 128),Z3991⟩⟩,⟨⟨⟨Z187,Z4131,Z187,Z187⟩,Z1213,Z2333,Z3500⟩,⟨Z493,Z1563,(R u128 Z2469 128),Z3712⟩,⟨Z702,Z1850,Z2863,Z3880⟩,⟨(R (R (R Z943 u3 3) u17 17) u27 27),Z2122,(R u128 Z3311 128),Z4013⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4150 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2354,Z3546⟩,⟨(R Z567 u28 28),Z1595,Z2693,Z3758⟩,⟨(R u71 Z740 71),Z1905,(R u128 Z3097 128),Z3951⟩,⟨(R (R Z1044 u5 5) u17 17),Z2183,Z3328,Z4064⟩⟩,⟨⟨(R u71 Z361 71),(R u91 Z1430 91),Z2383,Z3613⟩,⟨Z595,(R u37 (R u1 Z1677 1) 37),(R u50 Z2766 50),Z3789⟩,⟨Z773,(R u101 Z1939 101),(R (R (R Z3184 u30 30) u58 58) u64 64),Z3971⟩,⟨(R u7 Z1132 7),Z2254,Z3385,Z4087⟩⟩⟩,⟨⟨⟨⟨Z156,Z4117,Z156,Z156⟩,Z1195,(R u37 Z2284 37),Z3443⟩,⟨(R u26 Z452 26),Z1536,Z2437,Z3663⟩,⟨Z659,Z1818,Z2811,Z3841⟩,⟨Z809,Z2034,(R u128 Z3299 128),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z267,Z4136,Z267,Z267⟩,Z1221,Z2340,Z3506⟩,⟨(R (R Z514 u3 3) u27 27),(R Z1579 u27 27),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨(R u7 Z707 7),Z1860,(R (R Z2881 u52 52) u64 64),Z3884⟩,⟨Z976,(R (R Z2140 u44 44) u58 58),(R u128 Z3315 128),Z4050⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z4159 u60 60) u115 115),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u91 Z1373 91),Z2365,Z3564⟩,⟨(R (R Z572 u28 28) u44 44),Z1606,(R u37 Z2703 37),Z3762⟩,⟨(R u71 Z748 71),(R u37 Z1909 37),(R u57 Z3111 57),Z3956⟩,⟨Z1088,(R (R Z2194 u44 44) u59 59),Z3337,Z4069⟩⟩,⟨⟨(R u71 Z366 71),Z1440,Z2389,Z3617⟩,⟨Z599,(R u50 Z1726 50),(R u50 Z2770 50),Z3809⟩,⟨Z777,(R u37 (R u7 Z1971 7) 37),Z3225,Z3976⟩,⟨(R u7 Z1141 7),Z2258,Z3395,(R Z4097 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1149 7),Z2263,Z3425⟩,⟨(R u1 Z395 1),(R Z1472 u30 30),Z2406,Z3635⟩,⟨Z612,Z1734,Z2793,Z3826⟩,⟨Z787,(R u101 (R u71 Z1999 71) 101),(R (R Z3236 u59 59) u64 64),Z3983⟩⟩,⟨⟨⟨Z161,Z4124,Z161,Z161⟩,Z1201,(R u101 Z2304 101),Z3452⟩,⟨(R u26 Z459 26),(R Z1548 u90 90),(R Z2457 u44 44),Z3689⟩,⟨Z680,(R (R Z1839 u44 44) u52 52),Z2824,Z3873⟩,⟨(R u50 (R u26 Z879 26) 50),(R u57 Z2070 57),(R u128 Z3304 128),Z4005⟩⟩,⟨⟨⟨Z293,(R Z4142 u115 115),Z293,Z293⟩,Z1227,Z2345,Z3515⟩,⟨(R u91 Z529 91),(R u91 Z1584 91),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3733⟩,⟨(R u7 Z720 7),Z1870,Z2908,Z3941⟩,⟨(R (R Z1018 u82 82) u83 83),(R (R Z2164 u105 105) u122 122),Z3321,Z4056⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4164,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2373,Z3589⟩,⟨Z577,(R (R Z1630 u30 30) u64 64),(R u50 Z2754 50),Z3778⟩,⟨Z762,(R u37 Z1914 37),(R u57 Z3123 57),Z3961⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R Z2219 u105 105) u123 123),Z3353,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4110,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1184,Z2267,Z3432⟩,⟨(R u1 Z405 1),(R (R (R Z1498 u85 85) u89 89) u125 125),Z2418,Z3652⟩,⟨(R Z625 u5 5),Z1765,(R (R Z2800 u114 114) u117 117),Z3830⟩,⟨Z796,Z2023,(R u128 Z3292 128),Z3988⟩⟩,⟨⟨⟨Z184,Z4128,Z184,Z184⟩,Z1209,Z2329,Z3467⟩,⟨(R (R (R Z487 u66 66) u73 73) u90 90),Z1556,(R (R Z2461 u44 44) u64 64),Z3707⟩,⟨Z699,(R (R Z1844 u44 44) u52 52),(R (R Z2858 u115 115) u117 117),Z3877⟩,⟨(R u50 (R u26 Z884 26) 50),(R u57 Z2083 57),(R u128 Z3308 128),Z4009⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4146,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u26 Z1296 26),Z2349,Z3531⟩,⟨Z547,(R u91 Z1591 91),Z2690,Z3753⟩,⟨Z728,(R u101 Z1891 101),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3948⟩,⟨(R Z1022 u82 82),(R (R Z2168 u105 105) u122 122),Z3325,Z4061⟩⟩,⟨⟨(R u7 Z343 7),(R u91 Z1427 91),Z2378,Z3609⟩,⟨Z589,Z1653,Z2762,Z3784⟩,⟨Z770,(R u101 Z1936 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z3968⟩,⟨(R (R Z1127 u82 82) u85 85),Z2251,Z3380,Z4079⟩⟩⟩,⟨⟨⟨⟨Z141,Z4114,Z141,Z141⟩,Z1191,Z2276,Z3437⟩,⟨Z444,Z1530,Z2432,Z3658⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1791 u3 3),Z2807,Z3835⟩,⟨Z802,Z2030,(R u128 Z3296 128),Z3992⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4132,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1215,Z2335,Z3501⟩,⟨Z494,Z1568,Z2483,Z3713⟩,⟨Z703,Z1851,Z2869,Z3881⟩,⟨Z970,Z2126,(R u128 Z3312 128),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4151,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2356,Z3547⟩,⟨(R Z568 u44 44),(R u91 Z1597 91),(R (R Z2694 u114 114) u115 115),Z3759⟩,⟨(R u71 Z742 71),(R u37 Z1906 37),(R (R Z3102 u122 122) u123 123),Z3952⟩,⟨(R (R Z1046 u5 5) u17 17),Z2188,Z3331,Z4065⟩⟩,⟨⟨(R u71 Z362 71),Z1437,Z2385,Z3614⟩,⟨Z596,Z1712,Z2767,Z3791⟩,⟨Z774,(R u101 Z1941 101),(R u128 Z3199 128),Z3972⟩,⟨(R u7 Z1135 7),Z2255,Z3386,Z4089⟩⟩⟩,⟨⟨⟨⟨Z157,Z4118,Z157,Z157⟩,Z1196,(R u37 Z2285 37),Z3445⟩,⟨Z453,Z1540,Z2439,Z3665⟩,⟨(R Z673 u30 30),Z1819,Z2813,Z3854⟩,⟨(R u26 Z875 26),Z2048,(R u128 Z3300 128),Z3997⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4137 u60 60),(R Z269 u5 5),(R Z269 u5 5)⟩,Z1222,Z2341,Z3508⟩,⟨(R Z515 u3 3),(R u91 Z1580 91),(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3719⟩,⟨(R u7 Z713 7),Z1865,(R Z2883 u64 64),Z3885⟩,⟨Z982,(R (R Z2141 u44 44) u58 58),(R u128 Z3316 128),Z4051⟩⟩,⟨⟨⟨Z334,(R Z4160 u115 115),Z334,Z334⟩,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2367,Z3566⟩,⟨Z573,Z1614,(R u37 Z2710 37),Z3763⟩,⟨(R u71 Z749 71),(R u37 Z1910 37),(R u57 Z3112 57),(R Z3957 u60 60)⟩,⟨Z1092,(R (R Z2195 u44 44) u59 59),Z3339,Z4070⟩⟩,⟨⟨(R u71 Z368 71),(R Z1446 u90 90),Z2392,Z3618⟩,⟨Z600,Z1727,(R u50 Z2771 50),Z3811⟩,⟨Z778,(R u37 (R u7 Z1973 7) 37),Z3231,(R Z3977 u60 60)⟩,⟨(R u7 Z1143 7),Z2259,Z3408,Z4099⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
