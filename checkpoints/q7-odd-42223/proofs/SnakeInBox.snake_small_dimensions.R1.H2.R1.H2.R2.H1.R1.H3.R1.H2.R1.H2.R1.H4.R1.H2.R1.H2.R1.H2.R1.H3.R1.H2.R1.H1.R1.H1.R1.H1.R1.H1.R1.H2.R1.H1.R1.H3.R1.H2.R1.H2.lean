import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2373421 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033172040) (lf 286725) (lf 286725)) (lf 11476983971) (lf 43985364631560) (lf 1148553160883421374)) (node (lf 95118293049477) (lf 1062946280693858444) (lf 1744981) (lf 3342661)) (node (lf 46732801187861) (lf 101167217918116) (lf 53332690001951) (lf 15033171975)) (node (lf 10537361549) (lf 12953575583) (lf 69826438324271) (lf 116559775957036))) (node (node (node (lf 1409359877) (lf 117661971955796) (lf 1409359877) (lf 1409359877)) (lf 12148121765) (lf 1925339) (lf 3178761)) (node (lf 1302663) (lf 12819226791) (lf 531472590289027094) (lf 3342675)) (node (lf 87421443301523) (lf 7010591510958326464662) (lf 1843297) (lf 10201137176)) (node (lf 14966579355) (lf 35738356260913) (lf 1007735) (lf 12080578612))) (node (node (lf 73735) (lf 216195324652584968) (lf 909391) (lf 3326229)) (node (lf 2951695242168969035784) (lf 4362477609) (lf 119311441764505) (lf 3342703)) (node (lf 18143619751945) (lf 12013887643) (lf 15839297700) (lf 10469572636)) (node (lf 53328528777233) (lf 1153027620231119008) (lf 8121147447) (lf 13087801408))) (node (node (lf 40134926082057) (lf 33538393350181) (lf 114912791199888) (lf 3227943)) (node (lf 14161240211) (lf 12282405043) (lf 15101288661) (lf 12885426183)) (node (lf 1270064574955216914) (lf 68723570745373) (lf 130857723322538) (lf 647208)) (node (lf 106113677893785) (lf 11953868503918561476612) (lf 8389607532) (lf 14227767363)))) (node (node (node (node (lf 9518817198302440767492) (lf 14227767375) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902627) (lf 745551) (lf 17248813248)) (node (lf 385041) (lf 7449485359) (lf 46734747664404) (lf 3293511)) (node (lf 83418980840616371454885892) (lf 12349513892) (lf 69825364418591) (lf 1015815)) (node (lf 4228128799) (lf 140200686117047) (lf 140203773485231) (lf 11543740460))) (node (node (node (lf 2483200005) (lf 139652204838996) (lf 2483200005) (lf 2483200005)) (lf 1368103) (lf 7315529805) (lf 3244301)) (node (lf 1695919) (lf 26941189365801) (lf 119311441649815) (lf 3277151)) (node (lf 118208171548823) (lf 9076653869361651826838) (lf 53332622835744) (lf 117657945423896)) (node (lf 8191210140627843104918) (lf 35738289143856) (lf 1007715) (lf 12214362166))) (node (node (lf 1122439) (lf 26391030824968) (lf 1958095) (lf 3244315)) (node (lf 11879456905) (lf 106114751783085) (lf 123159866687640) (lf 10200743943)) (node (lf 17593863929864) (lf 12752076954) (lf 1630375) (lf 117658213859356)) (node (lf 53330676293657) (lf 1597507) (lf 2089207) (lf 116561118134336))) (node (node (lf 84122371432581) (lf 2213825486369090469900) (lf 5704933395) (lf 3195197)) (node (lf 46730922074131) (lf 1499315) (lf 15101239453) (lf 1105987)) (node (lf 10671579283) (lf 35738356211759) (lf 68726792478765) (lf 15033172008)) (node (lf 123708011454621) (lf 954875284410613892) (lf 2089087) (lf 15033172035)))) (node (node (node (node (lf 1597573) (lf 15033172047) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 1695949) (lf 3219847)) (node (lf 385055) (lf 7449600047) (lf 14564368581) (lf 3244363)) (node (lf 30238650343447) (lf 34638307581975) (lf 140202833862875) (lf 85772107743256)) (node (lf 4228112407) (lf 12819292319) (lf 7449976881) (lf 12080144436))) (node (node (node (lf 9463472261) (lf 139652339056726) (lf 9463472261) (lf 9463472261)) (lf 10846928735012479320070) (lf 13758931085) (lf 3244303)) (node (lf 2214731789) (lf 4362477615) (lf 122609976533143) (lf 3228003)) (node (lf 118209782210711) (lf 106115288719513) (lf 17248821465) (lf 139648178307096)) (node (lf 53328528793629) (lf 106115691389089) (lf 549504032302579762) (lf 13893025846))) (node (node (lf 1122313) (lf 11611234467) (lf 6510223437) (lf 3244321)) (node (lf 1204243) (lf 105564995960976) (lf 8255168603) (lf 327687)) (node (lf 119309428072601) (lf 35738221977629) (lf 7449976939) (lf 139648446742556)) (node (lf 87046201075363972919820312) (lf 811075) (lf 2023607) (lf 12885917760))) (node (node (lf 1155085) (lf 97318390292621) (lf 102157552558725185994768402) (lf 3326269)) (node (lf 15944596496389) (lf 1466515) (lf 123159933780124) (lf 647175)) (node (lf 33537051025429) (lf 69823350956063) (lf 68726792233005) (lf 98967589650476)) (node (lf 8265006124671624773776) (lf 963883583311200390) (lf 572024230805094462) (lf 1015875)))) (node (node (node (node (lf 1597587) (lf 1015887) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 1794255) (lf 3285391)) (node (lf 1187975) (lf 16040468655) (lf 52232641470487) (lf 3178833)) (node (lf 47832447049751) (lf 531454995955236886) (lf 140202699579551) (lf 100065759117336)) (node (lf 12819112095) (lf 140200551833775) (lf 7382859824) (lf 13893009460))) (node (node (node (lf 13221601413) (lf 1015928) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 1695823) (lf 3178773)) (node (lf 5435957257) (lf 35737416605713) (lf 9076770979996205891734) (lf 3211631)) (node (lf 1253401) (lf 105565532897432) (lf 1941701) (lf 100066027552796)) (node (lf 18143888220177) (lf 141300197695649) (lf 16510501042) (lf 12214796342))) (node (node (lf 40134925950981) (lf 15772016811) (lf 6510223377) (lf 3195173)) (node (lf 3422740499) (lf 3557187619) (lf 1794259) (lf 12080021511)) (node (lf 972878685320454294) (lf 68723839311901) (lf 8255299691) (lf 12885426216)) (node (lf 123705863954589) (lf 1613893) (lf 8389615707) (lf 647235))) (node (node (lf 86321394720901) (lf 792728653582860428) (lf 14698602707) (lf 3350935)) (node (lf 46730922074117) (lf 32988906012692) (lf 1826911) (lf 14227767303)) (node (lf 270233571774644244) (lf 11732696719620923834398) (lf 130307833036972) (lf 13087637548)) (node (lf 6644097059) (lf 44535120437257) (lf 1153061708850118878) (lf 647240))))) (node (node (node (node (node (lf 548869) (lf 983112) (lf 548869) (lf 548869)) (lf 801734203301724323) (lf 43985364615176) (lf 141304358772929)) (node (lf 112711552966797) (lf 1433647) (lf 46734814781461) (lf 3211591)) (node (lf 46732801122309) (lf 12349513906) (lf 69825498701855) (lf 15033491552)) (node (lf 10805813389) (lf 17114341567) (lf 13503584176538449985582) (lf 117659287601196))) (node (node (node (lf 2483101701) (lf 123159530176596) (lf 2483101701) (lf 2483101701)) (lf 11611185285) (lf 1053962173398220994) (lf 3211529)) (node (lf 1433735) (lf 16040583343) (lf 531476438915268630) (lf 3162463)) (node (lf 100615582834835) (lf 9076653869361651925158) (lf 53332689952801) (lf 10201194520)) (node (lf 12819095703) (lf 35738356260897) (lf 974947) (lf 12080611380))) (node (node (lf 188423) (lf 26391030841380) (lf 1712335) (lf 3211543)) (node (lf 9731940489) (lf 3288670225) (lf 123709622509721) (lf 3252619)) (node (lf 17593863946260) (lf 104465551409306) (lf 2023663) (lf 10469629980)) (node (lf 53330676293661) (lf 1153027620231053472) (lf 8523800663) (lf 12885491776))) (node (node (lf 79790579942186610048679940) (lf 59926672416805) (lf 1728595) (lf 3309863)) (node (lf 945853788618670227) (lf 1482931) (lf 15101288605) (lf 12886007872)) (node (lf 10671595675) (lf 11658630518499183001628) (lf 1941613) (lf 1695784)) (node (lf 123705863938201) (lf 14295867589) (lf 68727664902204) (lf 14228676692)))) (node (node (node (node (lf 1106053) (lf 14228774996) (lf 1106053) (lf 1106053)) (lf 29140078338083) (lf 876623) (lf 3162371)) (node (lf 647185) (lf 4228243499) (lf 5704810516) (lf 3342663)) (node (lf 1237015) (lf 1499191) (lf 105784551419033653416149022) (lf 1106044)) (node (lf 6375612447) (lf 140200686117039) (lf 17114718383) (lf 139649520484396))) (node (node (node (lf 4630683653) (lf 123159664394326) (lf 4630683653) (lf 4630683653)) (lf 25841275035683) (lf 7315497029) (lf 3326221)) (node (lf 927837191354318982) (lf 35737416622125) (lf 135804250415255) (lf 3318163)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 6510215200) (lf 123155503644696)) (node (lf 1318945) (lf 35738289143840) (lf 1007699) (lf 13087719478))) (node (node (lf 1237127) (lf 1400875) (lf 1712209) (lf 3326235)) (node (lf 11879587985) (lf 106114751766673) (lf 123159866671256) (lf 10201653272)) (node (lf 119307817394327) (lf 11946770586) (lf 16040648871) (lf 123155772080156)) (node (lf 53330676293649) (lf 565315) (lf 17114783959) (lf 117660629778496))) (node (node (lf 79174032212100) (lf 3984766962290204688420) (lf 6107619411) (lf 3244349)) (node (lf 29139004465171) (lf 12282388643) (lf 15101173917) (lf 1597575)) (node (lf 981871590655615122) (lf 35738356211743) (lf 8389501005) (lf 983080)) (node (lf 106113677861009) (lf 1630279) (lf 69827243663423) (lf 15033983072)))) (node (node (node (node (lf 1204359) (lf 15034081376) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 1679555) (lf 3227907)) (node (lf 647199) (lf 11879702699) (lf 118761551708356) (lf 3260747)) (node (lf 47830836387863) (lf 279253416822489110) (lf 140202833862871) (lf 10200875032)) (node (lf 6375596055) (lf 17114325175) (lf 7449747505) (lf 13087703092))) (node (node (node (lf 11074084997) (lf 15033368672) (lf 11074084997) (lf 11074084997)) (lf 12282290339) (lf 1941709) (lf 3260687)) (node (lf 5435957261) (lf 35737416605737) (lf 9076798002144061571270) (lf 3309923)) (node (lf 6715326495144419672198) (lf 106115288703129) (lf 17248821457) (lf 10469310492)) (node (lf 35736342749209) (lf 141300197744825) (lf 2023635) (lf 116560447045686))) (node (node (lf 22541129293829) (lf 129204227498147) (lf 6510223433) (lf 3277089)) (node (lf 1543675923) (lf 105564995944592) (lf 6107586587) (lf 1105960)) (node (lf 119309428007049) (lf 68723839311925) (lf 7315742819) (lf 11543085096)) (node (lf 87046201075363972919820304) (lf 1614019) (lf 16577650871) (lf 139650862661696))) (node (node (lf 24740957888517) (lf 95119232770189) (lf 14430150867) (lf 3211583)) (node (lf 29139004497941) (lf 1482805) (lf 123159933714588) (lf 1695751)) (node (lf 33537319477269) (lf 69823216672815) (lf 13429788191944845393964) (lf 100067101294636)) (node (lf 1335331) (lf 44535120453701) (lf 572024230804963390) (lf 1597564)))) (node (node (node (node (lf 1597603) (lf 1695868) (lf 1597603) (lf 1597603)) (lf 11611185315) (lf 1925327) (lf 3293443)) (node (lf 1302673) (lf 11745452199) (lf 52232641372183) (lf 3211601)) (node (lf 84022336846697872777953286) (lf 531458844581478422) (lf 8265145767599913156766) (lf 105563317338136)) (node (lf 14966595743) (lf 140200551833759) (lf 60480387940400) (lf 116560312827956))) (node (node (node (lf 13221798021) (lf 17046683768) (lf 13221798021) (lf 13221798021)) (lf 22542605918217) (lf 663631) (lf 3195157)) (node (lf 3288604689) (lf 4362477613) (lf 9076798002144061472918) (lf 3244399)) (node (lf 18143619768341) (lf 105565532881048) (lf 1941669) (lf 105563585773596)) (node (lf 35736342732825) (lf 141300197630113) (lf 2023543) (lf 12214829110))) (node (node (lf 22541666230281) (lf 15771984035) (lf 101553310987325458780586000) (lf 3227941)) (node (lf 3025491222364862709779) (lf 3557187603) (lf 1794203) (lf 12080701492)) (node (lf 972878684850667656) (lf 33538661785629) (lf 16040960235) (lf 548904)) (node (lf 106113677910169) (lf 46734412161093) (lf 8523833451) (lf 1695811))) (node (node (lf 95117487743109) (lf 1062946280693907620) (lf 14430134419) (lf 3178821)) (node (lf 46732801155093) (lf 29140413874196) (lf 53332690034775) (lf 14228185172)) (node (lf 270233571774644236) (lf 11732696719070564040734) (lf 1957999) (lf 11543314476)) (node (lf 3615787041520735256611) (lf 43985364631620) (lf 1153061708850118846) (lf 1695816))))) (node (node (node (node (node (lf 286739) (lf 1015880) (lf 286739) (lf 286739)) (lf 1351717) (lf 647245) (lf 17249059040)) (node (lf 918820095555379332) (lf 3288719399) (lf 5704925252) (lf 3227975)) (node (lf 83417800140907063963435012) (lf 101167217918116) (lf 69825364451415) (lf 983047)) (node (lf 87971467575436) (lf 106115691372719) (lf 17114718443) (lf 123156845821996))) (node (node (node (lf 4630585349) (lf 14228062292) (lf 4630585349) (lf 4630585349)) (lf 12148056197) (lf 1679437) (lf 3227913)) (node (lf 1433759) (lf 8781505959783715651750) (lf 119311441748167) (lf 3211615)) (node (lf 118207768879251) (lf 9076653869361651925142) (lf 6510329936) (lf 13892780056)) (node (lf 14966579351) (lf 35738356162593) (lf 974931) (lf 139650057355316))) (node (node (lf 319495) (lf 22542538801160) (lf 1695943) (lf 3227927)) (node (lf 11879456909) (lf 4362477585) (lf 123709622493337) (lf 3187075)) (node (lf 13745371906056) (lf 12752142506) (lf 1958087) (lf 13892812828)) (node (lf 35736342700049) (lf 9445602264933327044768) (lf 8523800631) (lf 12885549120))) (node (node (lf 79791760533807327459983364) (lf 59927477755949) (lf 5839167571) (lf 3178801)) (node (lf 15944596496403) (lf 12148170915) (lf 14698586269) (lf 548871)) (node (lf 10537361555) (lf 11658900734476825231388) (lf 8389501035) (lf 14227767336)) (node (lf 106113677893777) (lf 13758931077) (lf 8389607484) (lf 14362001475)))) (node (node (node (node (lf 1204357) (lf 14362001487) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 876635) (lf 3187075)) (node (lf 253959) (lf 4228243495) (lf 14564368595) (lf 3162443)) (node (lf 30238247673875) (lf 34638307680295) (lf 105785658228184424664121374) (lf 17046683655)) (node (lf 2080595991) (lf 140200686117023) (lf 1144045712696787118) (lf 100067638165556))) (node (node (node (lf 4630814725) (lf 14362280022) (lf 4630814725) (lf 4630814725)) (lf 30239321546787) (lf 1712333) (lf 3162383)) (node (lf 1187857) (lf 35737416622121) (lf 122609976631495) (lf 3342687)) (node (lf 118208171532435) (lf 106115288719541) (lf 15101321433) (lf 10201530392)) (node (lf 18144022470681) (lf 35738289045536) (lf 1007667) (lf 12214403126))) (node (node (lf 1368199) (lf 96218878664867) (lf 53331750395977) (lf 3178785)) (node (lf 14027202705) (lf 105564995961004) (lf 1794139) (lf 10469212167)) (node (lf 101715094462601) (lf 104465551409306) (lf 135255903748262) (lf 10469965852)) (node (lf 87045020344130017658339344) (lf 581699) (lf 17114783927) (lf 123158187999296))) (node (node (lf 83572078723204) (lf 3984766962290204688396) (lf 5839151123) (lf 3277117)) (node (lf 46731190509587) (lf 12282388627) (lf 14295867549) (lf 589831)) (node (lf 1286173) (lf 69823350956087) (lf 8389500973) (lf 1015848)) (node (lf 123708011454617) (lf 12027628456416746422278) (lf 69826438225983) (lf 983107)))) (node (node (node (node (lf 1335431) (lf 983119) (lf 1335431) (lf 1335431)) (lf 10773096719422698307588) (lf 1794253) (lf 3252619)) (node (lf 647215) (lf 11879702695) (lf 1761367) (lf 3293515)) (node (lf 47832447000599) (lf 531458844581576742) (lf 140202833862815) (lf 94568200896536)) (node (lf 6375858207) (lf 17114325167) (lf 7315529777) (lf 12080185396))) (node (node (node (lf 13221568645) (lf 15033401440) (lf 13221568645) (lf 13221568645)) (lf 12282355879) (lf 1679501) (lf 3293455)) (node (lf 2214731785) (lf 26941055115281) (lf 8191327264458147414166) (lf 3342691)) (node (lf 7895918115861830975622) (lf 105565532897460) (lf 9445746397715736690848) (lf 94568469331996)) (node (lf 53328528793625) (lf 106115288670369) (lf 2023603) (lf 117659958689846))) (node (node (lf 22541666164741) (lf 15772000427) (lf 53331750363153) (lf 3326241)) (node (lf 3422724115) (lf 1466419) (lf 549490837693284378) (lf 11543085063)) (node (lf 828750302635278472) (lf 35738221912093) (lf 8255283307) (lf 12080021544)) (node (lf 88521357631641) (lf 1630403) (lf 8523849851) (lf 589891))) (node (node (lf 9887797112474236461060) (lf 130303739125901) (lf 14698586323) (lf 3277119)) (node (lf 46731190542357) (lf 33538661720085) (lf 119860996178076) (lf 1105999)) (node (lf 33537050976269) (lf 69823216672799) (lf 15906726061) (lf 105564659515436)) (node (lf 2617548835) (lf 40136939708425) (lf 572024230268092478) (lf 17046683715)))) (node (node (node (node (lf 873787397950718084) (lf 17046683727) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056227) (lf 1794243) (lf 3326211)) (node (lf 1433745) (lf 12819226795) (lf 531476438915366982) (lf 3244369)) (node (lf 84023517438318590189256710) (lf 105015777091735) (lf 9371954918371161129118) (lf 10201096216)) (node (lf 10671579287) (lf 9371810785588483047582) (lf 7382630448) (lf 117659824472116))) (node (node (node (lf 882795696314450053) (lf 17046683772) (lf 882795696314450053) (lf 882795696314450053)) (lf 26940786663433) (lf 647239) (lf 3227925)) (node (lf 5436088337) (lf 3288702993) (lf 9076798001593970114710) (lf 3285391)) (node (lf 13745439023113) (lf 12819259547) (lf 1613989) (lf 10469531676)) (node (lf 53328528777241) (lf 869299194036617376) (lf 8523817079) (lf 139650191573046))) (node (node (lf 40133852274697) (lf 1053937981860438178) (lf 123709085556881) (lf 3162407)) (node (lf 10403111059) (lf 3691405347) (lf 14967070875) (lf 12214255623)) (node (lf 972878685320454280) (lf 68723570810925) (lf 15906726059) (lf 1597480)) (node (lf 123708011454623) (lf 46734143692805) (lf 8523833435) (lf 1597519))) (node (node (lf 95118293082253) (lf 1062946280693907596) (lf 14698569875) (lf 3195205)) (node (lf 29139004465157) (lf 32988905898004) (lf 69825498701915) (lf 14362001415)) (node (lf 88521223397517) (lf 12953575607) (lf 8523735147) (lf 11543371820)) (node (lf 11208532131) (lf 360328107062231048) (lf 1153061708849987774) (lf 14227767368))))) (node (node (node (node (node (lf 548899) (lf 17046683720) (lf 548899) (lf 548899)) (lf 24741763391523) (lf 745549) (lf 17249059008)) (node (lf 918828891648401540) (lf 4228259887) (lf 5704925204) (lf 3260743)) (node (lf 83418980732527781374738436) (lf 12148162724) (lf 69825364451359) (lf 1106040)) (node (lf 2214846487) (lf 106115691372703) (lf 16040943791) (lf 11543707692))) (node (node (node (lf 2483134469) (lf 14228095060) (lf 2483134469) (lf 2483134469)) (lf 810742502000967812) (lf 5436448837) (lf 3326217)) (node (lf 1695903) (lf 1450033) (lf 122610110881943) (lf 3244383)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 6510329888) (lf 116558433779736)) (node (lf 14966841503) (lf 35738221944865) (lf 974899) (lf 105565330604086))) (node (node (lf 581639) (lf 26391030841352) (lf 1827023) (lf 3277079)) (node (lf 10805715081) (lf 91880723694654925561987088) (lf 123159866687700) (lf 3219847)) (node (lf 17593863946248) (lf 12752142490) (lf 1958055) (lf 116558702215196)) (node (lf 53328528744465) (lf 1153027619828400288) (lf 7986667575) (lf 13893107776))) (node (node (lf 79791760605864921497911300) (lf 59927477723173) (lf 6107603027) (lf 3178813)) (node (lf 29138736029715) (lf 12148170899) (lf 15101239501) (lf 1597447)) (node (lf 14698127515) (lf 1564735) (lf 7315742765) (lf 14362001448)) (node (lf 123705863938193) (lf 14295801989) (lf 8389492796) (lf 14362894422)))) (node (node (node (node (lf 1335429) (lf 14362992726) (lf 1335429) (lf 1335429)) (lf 24741763391493) (lf 12175328519692063703106) (lf 3195139)) (node (lf 385031) (lf 7449468967) (lf 14295916741) (lf 3195211)) (node (lf 47830433718291) (lf 34638307680279) (lf 105785658223678075989245982) (lf 17046757502)) (node (lf 6375596059) (lf 12819292335) (lf 7449976913) (lf 105565196386356))) (node (node (node (lf 2508919334607006007301) (lf 14362312790) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 30239724216359) (lf 1679557) (lf 3211535)) (node (lf 1140957193) (lf 3288719401) (lf 122609976631447) (lf 3195235)) (node (lf 118209782145171) (lf 101717107974297) (lf 17248821471) (lf 10201563160)) (node (lf 35736342749213) (lf 35738154827808) (lf 679987) (lf 12214460470))) (node (node (lf 1630343) (lf 11745468587) (lf 5436448841) (lf 3211553)) (node (lf 7674638256168252833928) (lf 97318457409680) (lf 6376087635) (lf 10470088732)) (node (lf 119309428007063) (lf 35738221977645) (lf 1925227) (lf 10469998620)) (node (lf 87046200935750735069642768) (lf 680003) (lf 2023639) (lf 12885884992))) (node (node (lf 83572548509830) (lf 97318390292645) (lf 6107586579) (lf 3309885)) (node (lf 46732801122323) (lf 1466531) (lf 123159933780172) (lf 1105992)) (node (lf 33537319477275) (lf 69823350956079) (lf 7315497005) (lf 17046683688)) (node (lf 123708011454609) (lf 12027664488512300269574) (lf 572024230805094494) (lf 1597560)))) (node (node (node (node (lf 1335443) (lf 1695864) (lf 1335443) (lf 1335443)) (lf 10773132750418740527108) (lf 1925325) (lf 3260675)) (node (lf 9961593105864873607174) (lf 12819243183) (lf 52232641470535) (lf 3342667)) (node (lf 47832446984211) (lf 531458844581576726) (lf 140202699612375) (lf 98966247473176)) (node (lf 3468267126628559306774) (lf 17114325151) (lf 7382859856) (lf 12080242740))) (node (node (node (lf 11074117765) (lf 139653010145376) (lf 11074117765) (lf 11074117765)) (lf 819750800901554310) (lf 15906480269) (lf 3326223)) (node (lf 3288473609) (lf 3288703017) (lf 9076798002144061571222) (lf 3178861)) (node (lf 7896026205551422750854) (lf 101717040857240) (lf 1594332548849745954) (lf 98966515908636)) (node (lf 53330676293663) (lf 141300197695665) (lf 1728691) (lf 123157516910646))) (node (node (lf 40133852209157) (lf 11745452195) (lf 5436416017) (lf 3178789)) (node (lf 5570207763) (lf 3691421747) (lf 1827035) (lf 11543830572)) (node (lf 972865490711134344) (lf 68723839311917) (lf 7449960547) (lf 12214255656)) (node (lf 106113677910173) (lf 1728707) (lf 8389615723) (lf 1597512))) (node (node (lf 9887797121271134789636) (lf 130303739076749) (lf 14295916691) (lf 3326271)) (node (lf 29138736029701) (lf 32988906012708) (lf 123159531061404) (lf 1695879)) (node (lf 144131132739452940) (lf 11732417495893667069982) (lf 15906480301) (lf 11543273516)) (node (lf 3422855203) (lf 44535120453641) (lf 572022031244836926) (lf 17047249022)))) (node (node (node (node (lf 1089541) (lf 17047347326) (lf 1089541) (lf 1089541)) (lf 99517413499013) (lf 1925315) (lf 3350935)) (node (lf 1695889) (lf 16040452267) (lf 531476438915366934) (lf 3342673)) (node (lf 84023517546408279781031942) (lf 100617327796375) (lf 9371950412022486253726) (lf 13087473688)) (node (lf 12819095707) (lf 1581121) (lf 7248412720) (lf 123157382692916))) (node (node (lf 1105927) (lf 26940786647049) (lf 778319) (lf 3277077)) (node (lf 5436219409) (lf 35737416572945) (lf 123709622509781) (lf 3309935)) (node (lf 18143619768329) (lf 12819194011) (lf 15906414757) (lf 13087506460)) (node (lf 35736342732817) (lf 1153027620231119024) (lf 8121147479) (lf 12885450816))) (node (node (lf 40134926016521) (lf 1417261) (lf 123159329751244) (lf 3211559)) (node (lf 12013723795) (lf 3691405331) (lf 14698569883) (lf 12214919222)) (node (lf 1269787) (lf 68723570810909) (lf 16040943787) (lf 589864)) (node (lf 88521223381137) (lf 11953832472922519257092) (lf 68727732019261) (lf 1695939))) (node (node (lf 112710479126669) (lf 1062944631225090188) (lf 8043744303020015894674) (lf 3227973)) (node (lf 46731190509573) (lf 101716973740197) (lf 69825498701911) (lf 14362402902)) (node (lf 10805813403) (lf 12953575599) (lf 8523735087) (lf 13892943916)) (node (lf 11476967587) (lf 40136872591368) (lf 1153061708313116862) (lf 14362001480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149a41fc2bb0751 0x16bc18b484189f6 0x14041b58843893e 0x45425048458232) (w 0x8b408d48478b8e 0x185430786450012 0x212631786310c22 0x97420fc41f0039)) (q (w 0x7a41e1484b83fe 0x79c0ec80aa909b 0x213e19f827c83b3 0x199631686c50cc9) (w 0x1a42428c42109e9 0x214e20786130d86 0x42c18b48558012 0x216616b82f890af))) (q (q (w 0x185600486150c25 0x25c30786c70c5d 0x11f42dc485b8012 0x217e0e483aa90bb) (w 0x21860ee81ef0155 0xbda431c12101c5 0x1f40554865841a 0x187c31b4867872e)) (q (w 0x21ae3458869812e 0x1882436c07d0501 0x25c033862d0d8a 0x21be23984b280cf) (w 0x21c627584e30845 0x149a439c1bb075d 0x173c2dc487589fe 0x21e61f3854090ef)))) (q (q (q (w 0xa0243dc1c30a4d 0xb9c181407180e2 0x21fe23984b890fb 0x103c31786c70d1d) (w 0x6840b54881812e 0x221623b80e29107 0x221e37d880b0155 0x12da3f1c7e30039)) (q (w 0x119424448898b96 0x22360f681569117 0xd1a447c2e50601 0xe1419048918706) (w 0x6660cc80aa9127 0xe14194c5b50651 0xe0405548939126 0x225e2e685fa912b))) (q (q (w 0xb5c17d48998712 0x152e2a586009137 0xc02343c6bd0d0d 0x864183489d8432) (w 0xbc4177801c913f 0x1e22451c3471143 0x1cba452c34f06a6 0xdf419248a786a6)) (q (w 0xe2c1c680aa9153 0x22b61c983249157 0x2252457c4ff0be5 0x187c34b489586fe) (w 0xd1a458c40f0c3f 0x9441a548b386ce 0x22de0b180aa916b 0x22e628985cb0bf9))))) (q (q (q (q (w 0x22ee1ca83970155 0x1e1245ec1630351 0x17f245fc83506ae 0xe3c1a248c18a2a) (w 0x2316347840e9187 0x2aa463c1651109 0x93c45b48c9849e 0x230e12788c29197)) (q (w 0x23360b18391068d 0x1792467c8c30156 0x118c25b48d18b5a 0x169c2d685f291a7) (w 0x17dc2d085f491ab 0xbe42d784888beb 0x235e232849e8bef 0x23660d084dd0a39))) (q (q (w 0x236e05b80b50759 0x178a46ec3d30a81 0x1b1c30748df8baa 0x1834346840e91c3) (w 0x32c14c80aa8c1b 0x1a361b683a88197 0x72471c1270155 0x18e2472c2230436)) (q (w 0x24083860b0d8a 0x18cc35e86748c73 0x23a604b837b11cf 0x7de16b81f7042d) (w 0xccc475c2e30601 0x23be26d816a91db 0x23c6219855d0845 0xd1a479c35d05ed)))) (q (q (q (w 0xbf247ac2e906fa 0x11418c48f781f6 0x114c20048f98086 0x23f61f5854c91f7) (w 0x23fe2ce83fb0af6 0xa02480c0610289 0x186434949038106 0x83c1244619881e)) (q (w 0x24161f185408d27 0xef2483c4310a81 0x3ec17d4909854e 0x243608082f89217) (w 0x522487c0fb0911 0xf64245491180c2 0x24560de89109227 0x92248bc1c90285))) (q (q (w 0x8a4121491980a2 0x2476348840e9237 0x14aa48fc5c10f79 0x3d448a492188a6) (w 0x249615983ae9247 0xc1a493c2b30491 0x119424349298442 0x24b60e183ae9257)) (q (w 0x18b2497c12501c5 0x1a6604b86990d8a 0x1844498c62f012d 0x24ce15d83ae8c23) (w 0x25a49ac1bd0a55 0x2aa163c2c70cca 0xd0a332c2cb0592 0xc5a49bc38102c6)))))) (q (q (q (q (q (w 0x12f249cc1150b8e 0x16bc243493b89f2 0x150249fc2fb127b 0x17841ec89418ac6) (w 0x114c20149438916 0x216a4a3c061128b 0x23ca4a4c111021a 0x16ac243494b85ae)) (q (w 0x5224a1c943129b 0x16dc249494f81f6 0x6624a9c30512a3 0x66619383250542) (w 0xc624aac4550801 0x8a4195495785ae 0x256e171830692b3 0x1f4a4aec697081d))) (q (q (w 0x24f417c495f86a6 0x2124b0c101127b 0x11e428e4963886a 0x13ba4b2c4b90976) (w 0x259e0c284d9086a 0x18924b4c5c90b71 0x4340a246258d86 0x25b608a814492d7)) (q (w 0x25be07d81010399 0x19fa4b8c2850b31 0x182c004467f8d86 0x175c207460b8d8a) (w 0x17542f949738bb2 0x11ac27d849c92eb 0x25e62af825c92ef 0x25ee08584f9096d)))) (q (q (q (w 0x12da4bec8d105f1 0x17542f2497f8216 0x260e2d382f89303 0x13c627b841509e1) (w 0x219227bc5a10bc9 0x167a4c2c35d11a2 0x1084277498788a6 0x104c20e84ee9313)) (q (w 0x263623284a09317 0x17944c7c5ab0909 0x264e2b685e69323 0xba41a3499586ba) (w 0x214620b8850932f 0xe661cc839b0155 0xe6e22484470bfd 0x26663ae88710e65))) (q (q (w 0x2aa4cdc2d710c9 0x12ca1c2c387070a 0x2aa4cec4d909ae 0x7b4278499f8346) (w 0x42c46b49a183c2 0x269609284b69347 0x2040c088a10695 0x26a62328484934f)) (q (w 0xd1c071836710ad 0x170437187c11142 0xb241e1485785ae 0x22da455c8ab0156) (w 0x21341a482c90596 0xf0a45bc38304aa 0xd7c4b049ab8706 0x10d403e84f4935b))))) (q (q (q (q (w 0x1c3c44a49af819e 0x6124d8c36712ea 0x17043da49b380fa 0x106427749b58b7e) (w 0x136c1a349b78822 0x61404088a09373 0x9f24ddc4db1372 0x13bc21a81851196)) (q (w 0x26dc4c584f11376 0x26f621984ee9197 0x262c27889bb1196 0x247e2de891e9197) (w 0xd224dfc5630bc1 0x5fc0eb80ab049e 0x270627889b71196 0x25224e1c205127d))) (q (q (w 0x16724e2c1f5005a 0x18ca4e3c4590586 0x239c04b46338d7a 0xb0c4e4c37911cf) (w 0x9c40c249cb855e 0x273e0b189cd8692 0x1440ab49d18156 0x13bc219884e93a7)) (q (w 0xb2c03e818509b6 0x275624084f103ca 0x15fc29581c71291 0xb40fa85e10b1e) (w 0x24fc24585d50be2 0xb5c18a831701f6 0x1c0c36f86cb0e1e 0xe0c01f86f50dd2)))) (q (q (q (w 0x26dc1b389d5112a 0x42c0ac49d78902 0x14d416b83170766 0xd9c22384430f62) (w 0x104420c84f493b3 0x1966363865893b7 0x12d625a85b30975 0x12ee30185c91181)) (q (w 0x26aa2d9c35f1219 0x16142fd48c18c06 0x9ec2d589be921b 0x24fc12a8487040a) (w 0x2ac44a89ce93bb 0xb2c16481e9139f 0x1f4427818493bf 0x754464827c93c3))) (q (q (w 0x2392464c18303be 0x61414089e382ca 0x7443180aa93cb 0x93c12884d91142) (w 0x13bc03e81810102 0x262c481828104f6 0x219a431c4f1136e 0x26ec3e98185072a)) (q (w 0x178427785d509b6 0x26dc4c585630866 0x215a433c4f10dc6 0x88c472816512ce) (w 0x1b8c4c5886710c6 0x193242bc48109e2 0x734433c62d0d8a 0x8bc05689e7812e))))))) (q (q (q (q (q (q (w 0xd9c14b831505a2 0x27a63ac87c50dc2 0x14dc23485d50b61 0x184c35883dd0012) (w 0x8a411686c311fe 0x1f2c18a86910b9e 0x13f427f85ed081e 0x1d644f485ff0fa6)) (q (w 0x16742b2856b0af6 0x13e442b82a70b3e 0x248429281ab0316 0x5b409c860908a6) (w 0x1efc370848109e2 0x1f342e082d70f8a 0x2ac09680e290af 0x93c12888a1003a))) (q (q (w 0x9ec03e81810102 0x13c44db898b0502 0x8bc4a4412d8902 0x8244a78247038e) (w 0xa9c3ac80611202 0x17843e58563025a 0x118c2d5846507ba 0x226c243848b040a)) (q (w 0x1f3442b871b01f6 0x1f1437187a70f86 0x2252096c6e10f7e 0x215e24089b713aa) (w 0x10cc00e825104f9 0x10b40b289af00d2 0x26ec03e84ef030a 0x26844c588571196)))) (q (q (q (w 0x12f2465c48109e2 0x136426b89b90b6a 0x23fe2bd854c89b3 0xe0c38785f10b9e) (w 0x2756027804d06ce 0xb0c04b886712dd 0x15ec49f859d055e 0x172c4818601040a)) (q (w 0xf0c26c860509de 0x14940c584f913aa 0x17842b184531242 0x13c37a82d711f2) (w 0x55c26386d30dde 0x2684278804b0092 0x275646587030902 0x24125822d03f5))) (q (q (w 0x240c309827d040a 0x13bc3618433086a 0xe0c4b984d90d22 0x1c3c08180ef07b6) (w 0x16ac2ea8487090a 0x55c26389d50b52 0x12402786ef0da6 0x232c02586f50dd2)) (q (w 0x12044d084f111f2 0x4b446586df05ae 0x79419b83bc83f7 0x13c417988571382) (w 0x172c28e44d98902 0x1bfc25a84b909ae 0x3ec243846308ca 0x12c02780a10d96))))) (q (q (q (q (w 0x26dc0fd84cb09b2 0x27420fdc12d0902 0xb2427889b710ae 0x136624089a10596) (w 0x12c24084c702ad 0x173c2a648578092 0x16742bd88571197 0x13c38186ef08a6)) (q (w 0x12044d084d9009a 0x75c4e844d9854e 0x215e16582c90156 0x274637f84f90969) (w 0x3ec229892b0a4a 0x13c38186ef0d96 0x132c4eb88570096 0x26dc27881fb09b2))) (q (q (w 0x12720fdc12d0902 0x9121f9c52507e6 0x244b7822d00be 0x1b0c36386130c9e) (w 0xbd420786910d1e 0x3bc2f085e50aca 0x187433c86ac89b3 0x11a423380090a1e)) (q (w 0x24fc24382110412 0x175c1ed88b08c27 0x17944c8861d0bb2 0x40c10482f50012) (w 0x219c04b469181de 0x219e2bd859690af 0x218a458c42f0a81 0x58c0b288e50cca)))) (q (q (q (w 0x13bc2198435030a 0x26dc4c589a11376 0xe0c36f848109e2 0x4b424380fb0e32) (w 0x7ec2e0891f0b4a 0x7ee0f289c0825b 0x11944d484ff07e5 0x103c30f865490c7)) (q (w 0x62c05684fd039a 0x15ac2b288950a4a 0x18141e184531242 0x1df43bb816d136e) (w 0x4e4278877b0dae 0x178424087751342 0x26543c2878b0baa 0x100402f87528c3f))) (q (q (w 0x153431783eb012e 0x1a3c2e782290d8e 0x17b42bf840f062a 0x16740c584fd0af6) (w 0x24842b585650a4a 0x1e0c30f82a708a6 0x1e2c2ea85e110c6 0x17043be87770daa)) (q (w 0x26543c2877b05ae 0x184e49586128c3f 0xb0c363864f0399 0x177c4b9859f0d1e) (w 0x26a427d83db09b2 0x1366081818b08a6 0x167415782c313cd 0x1e0c2e586010af6)))))) (q (q (q (q (q (w 0x184c34882f709b2 0x2484292818b09f2 0x1ddc36a875308a6 0x17a409c82d70efa) (w 0x187c4ca87750706 0x26543c2877b02da 0x259226cc48109e2 0x23ec2e7838107d6)) (q (w 0x42c30281ab0782 0xcdc0308901129e 0x120426582f30ea6 0x1dec24384650f06) (w 0x184e3c2871501f6 0x12e430fc3eb11f5 0x1d4c03089010216 0x11943c186130b96))) (q (q (w 0x1c5407d848708c6 0x1e143bd84d90996 0x26dc09687750ee6 0x612096c9950902) (w 0x136637187c113c6 0x1364309c57504fd 0x21c40f18255134e 0x1f1c37189ad0e76)) (q (w 0x21c2431c12d0f82 0x17842ea87f70aea 0x278444a49658ac6 0x9544d3827c92df) (w 0x1414429497390e2 0x16443f380090bde 0x91412484b5045a 0x40c0778051029a)))) (q (q (q (w 0x814055893f135e 0x9f41408163049e 0xf541e48481030a 0x15ac2b285d50fba) (w 0xd2413988dc90a7 0x17542f088530302 0x14bc4b9875d0fee 0x21341de85330a62)) (q (w 0x12044d0896512de 0x170427182d711f2 0x212402f809690a7 0x45c24d83dd0802) (w 0x163c0c9880f1352 0x17c44ba84c3045e 0xd9c4ec8317062a 0x10e416b88f90272))) (q (q (w 0x17042ea85e10fb6 0x60404088a28937 0x158c3b1849b13ca 0x1f7c40f85d50bc2) (w 0x230424089a110a6 0x273a24dc4811342 0xb2c16484811342 0x464424809690a7)) (q (w 0x17c1fa822f0942 0x3bc17a82490486 0x11944d4892b07ba 0x21262e082d711f2) (w 0xc64451c2291195 0x203c26184b50216 0x207c3b189811092 0x111c21c84450fb6))))) (q (q (q (q (w 0xb5c09c88530892 0x214e24d82a70b82 0xe0c30184bb1155 0x180c1c1839b0977) (w 0x268424d82cb10a6 0x3bc08e439b8902 0x103c2338505090e 0x19e436186970c8a)) (q (w 0x64c04b86370c62 0x17c44ba80ad0afe 0x23e41b38895062e 0x220224dc5d505ae) (w 0x17bc31bc5090a0a 0x212415782c30b22 0x214e2e082d711f2 0x824234846710a9))) (q (q (w 0x22ae49f84870422 0x11ec460c5cf096d 0xa0406788e5029a 0x22844dc496f8e7e) (w 0x25bc21a807b09ea 0x4940d448a18e7e 0x93c47280ab02d2 0x15020d4c27d0502)) (q (w 0x6a44b182230072 0x1ccc42987491142 0xef429985310a5e 0x260439f89a10786) (w 0x15942b5849b0ac6 0x1cf43a185d50bc2 0x170424089db135a 0x274c12441a98272)))) (q (q (q (w 0xbd426181291143 0x2ac42988ab0e92 0xa9c16482cb0e66 0x17842b2856b0352) (w 0x268409c85d51302 0x12044ed82d711f2 0x17044d687430e7a 0xf0c16584ba8353)) (q (w 0x6a43a886030706 0x12044d0839b13b6 0x214c2f041a9935a 0x1c3c1ed85d51302) (w 0x213437f83831352 0x55c29884c30da6 0x12c24089a10272 0x153c02486e90dea))) (q (q (w 0x26b436786eb10e2 0x130c0ab439b8dee 0x4e44c088490dfe 0x12437486f50096) (w 0x55c29685fc92c7 0x180c1c183450b6a 0xa9c36989630e1e 0x1b3c43882550736)) (q (w 0x12c37586f70092 0x26b424089a10352 0x42c2c888a08353 0x10021cdc3170be2) (w 0x1441f582490b2a 0x17f2450c157096a 0x6a409649638b92 0x15d44b941a990c6)))))))) (q (q (q (q (q (q (q (w 0x1f5c43886ef12df 0xb2c4e749c18ff6 0x1d044e089cf8592 0x26b40d487fb0dde) (w 0x120443189a1025a 0x21c436f896e8353 0x273c4b7c7b10f56 0x1ce24e0c7b10dbe)) (q (w 0x12044d089c1135a 0x6a609688630352 0x269c2d589bf04fd 0x24fc12a8487040a) (w 0x3ec4d6873b10e2 0x1f043e386e30e36 0x22da431c1a9025a 0x21c44b989650c06))) (q (q (w 0x17842b188dc916f 0x226c24382050b56 0x22de45b871f01f6 0x1b2c43880fb13b9) (w 0x22aa45bc8b70dd6 0x3ec2a7848b07b6 0x1bd437486cb10e2 0x22dc4ef86d30dd6)) (q (w 0x22de2e082d711f2 0x259649f82051285 0x22de45b872501f6 0x9544d389c304f1) (w 0x1f5c07d89df10e2 0x22dc3fd87210dde 0x15944558998916f 0x1b3424089db10a2)))) (q (q (q (w 0x122c1ed87430e7a 0x121c2d585e101f6 0x26b4388874101f6 0x6a40968863116e) (w 0x1ce44ef896e916f 0x1c6407d897d06be 0x218c45b86df0f62 0xbda0d4c12d0352)) (q (w 0x3ec3a986911092 0xa9c45c87831256 0x1ddc36a83830786 0x122a348c2d70efa) (w 0x3ec147893f138a 0xc5c18a85f1015a 0xb5c1b388950936 0x22ac3a9449b8baa))) (q (q (w 0x218e3be87770daa 0xe6c30783750c21 0x8bc02f84c30012 0x90c1248783045a) (w 0xbd438a87531092 0x218c08180ef01f6 0x15ac24d83c3054e 0x1e2c2ea89810bc2)) (q (w 0x1df43bb86d50d22 0x153c16b877f0dae 0x119c2d8439b8b82 0x1a5c35a840f0a6e) (w 0x8b4004861d0cf2 0x1e0c450810b0632 0xbd438a875310a6 0x218c08180ef01f6))))) (q (q (q (q (w 0xb5c3be87770daa 0x26042f0856b0b82 0x14c4297878b0baa 0x21c42a7839b0c06) (w 0x1de43ba812d03d2 0x6a43bd87730efe 0x40442c412d932a 0x1cd424dc35f0737)) (q (w 0x26540d48773025a 0x6a601989ae825b 0x24fc46480fb0e35 0x6a60d482808c23) (w 0x6a413780c90079 0x13bc00e842f085a 0x23c40bf818102ca 0xd1c46789b904a2))) (q (q (w 0x26dc4c58393068a 0x6ac4f241a985d2 0x2ac2c7807d0a56 0xd9c1c783910be2) (w 0x1842348c5630baa 0x10d448189e5040a 0x262c34889b909de 0x17842b182e9136e)) (q (w 0x6a43e985d50b7a 0x1f34240812d0dc6 0x15fc05688808c23 0x17c4055850309fa) (w 0xd9c1c7839112ea 0x2b404b46918baa 0x1a3c36382d10c5e 0x13f42bf824f081e)))) (q (q (q (w 0x14942ce827f0a06 0x1efc370845309b2 0x158c3e182a70f8a 0x17542f085650ad6) (w 0xd0c137854089b3 0x10bc21a84d902fe 0x184434889b909de 0x17842b1856b0aca)) (q (w 0x1f143df86e1136e 0x16f42ea82e90f9a 0x4b437181a90fa6 0x262c4f241a98902) (w 0x7ec27784350866 0x12041be82e91372 0xd0e07d893e83f7 0x15ac26cc5651155))) (q (q (w 0x18be07d82f88c23 0x7ee0d481fb0259 0x265c302817f0785 0xba41be832b0b9a) (w 0x4b40fd804d0096 0x22c427741fb8352 0x26e4478826f0d1f 0xe144c582e9126e)) (q (w 0xb2c24089b70156 0x3ec49546918592 0x174c36586ff0d2f 0xdf4190832b0662) (w 0x1a44025804d05d2 0x6a609681a903f6 0x1b8c3e387c112e5 0x1a462ea85e083f7)))))) (q (q (q (q (q (w 0x1f04438857503f5 0xd120fdc1a90f8e 0x214e174884984aa 0x2aa431c5850c01) (w 0x1b8c3e3812d0722 0x158c472827e9143 0xd2c3e981650d22 0x1f0417482550726)) (q (w 0x4ac0ab48b18dc6 0x228403e88b0916f 0xa5c3e08871025a 0x214c3e381a903f6) (w 0x6a43e387c110e2 0x214c43841fb825a 0x1fda458c71f1143 0x9e42b188f10d22))) (q (q (w 0x9d446e48c98502 0x814429834910e2 0x15ac45542758302 0x9d446448dd8d22) (w 0x22c407d893f040a 0x1844348427589c6 0x207c392876301f6 0x184621c86f30fb6)) (q (w 0xef4301833104ea 0x9d60f4837d109a 0xc82426c12702b1 0x22c6174804b009a) (w 0x277c13a48c98156 0x239437588a091cb 0x24640ae48a186fa 0x4ac25a48e585ea)))) (q (q (q (w 0x179447288aa9207 0x1a442b5856511cb 0x180c298881f0baa 0x1bcc21c83310782) (w 0x180c44b49378fb6 0x11243b189370c22 0x9d41be82a71142 0x4b40d481fb03d2)) (q (w 0x6a44d6873a8353 0x12c024815483f7 0xcc41be83bc84eb 0xcaa308c4811342) (w 0x12c026870f0b9a 0x22861af897c912f 0x24de398875101f6 0x225c43083c30c06))) (q (q (w 0x10cc21a827d049e 0x13c417489b909ea 0x18441be848113b6 0x25be1af85e490c3) (w 0xa0410283430e22 0x26e427a8433086a 0x18441be848105d2 0x9f2430c8610baa)) (q (w 0xc924b9c433086a 0xcc44c5c2e90ba2 0x9d41be80ab024e 0x12044ed89a10662) (w 0x9d643082cb0592 0x1c4407d84d90d21 0x1b3439e87431332 0x12044ed885109e2))))) (q (q (q (q (w 0x12ec49b44d9935a 0x13d421284d9112e 0x9d41be82e91372 0x13c44ed88610596) (w 0x4c419242758902 0xed446441318ba6 0xdf44ed827503ba 0x120427882c90596)) (q (w 0x4b40d481fb10c2 0x268419883c08353 0x1a3a0fdc37d0902 0xba41a489b911e2) (w 0x7a40bf8343040a 0x1dfc3bc84810786 0x9d61be81fb0e2a 0x12ee2eb85650bc1))) (q (q (w 0x120427784251156 0x3ec3be87770daa 0x244c01e44d98e2a 0x96c055801d0192) (w 0x58c0b283450526 0xa4e43888f50302 0x81417489b909b2 0x1dfc36b87790686)) (q (w 0xdf40fd871501f6 0x1e2a0fdc75304ea 0x21c4301854f11ba 0xba44dc875309b2) (w 0x1b54308871501f6 0x1dfc3bc877d0eee 0x97213ac1fb06fa 0x13bc14a8201082e)))) (q (q (q (w 0xba44dc8323068a 0xedc24086050b9a 0x13661be827503f6 0x1754348856b11c9) (w 0x180c298854f0f16 0x1b543a984d910e2 0x1dfc3bc877d0eee 0x9d41db83bb054e)) (q (w 0xa4c26c41fb83f6 0x3ec1a1820505d2 0xdf413a81fb0e2a 0x7ee3bf86d70ef2) (w 0x1dd40fd89ad0e69 0x4b64ca812d0352 0x6a62bb85750845 0xd120fdc2530405))) (q (q (w 0x19e435a427584a2 0xa4e00485370c3a 0x6a21ddc165068d 0xbe20d4c7c70f82) (w 0x184616b84d986be 0x233a2a5c54b0655 0xb5c18a468f85d2 0x218627c860090a3)) (q (w 0x16e2438c3d10b61 0x183c00448ab8ba2 0x23264a085e08c1f 0x18521bbc8e706ed) (w 0x233e16d82d90422 0x180246ec5cd0c01 0x238432148e58af6 0x18cc04b48e18012))))))) (q (q (q (q (q (q (w 0x119408a849e8c67 0x23c64a685e491cf 0x25e246cc44711b1 0x1240364913853e) (w 0xfc61ea83f080db 0x147a28dc4470a35 0x11242c6451f888e 0x11fe1eb847e8b1b)) (q (w 0x8da28ec4470a39 0x12c0994237809a 0x4de02581368267 0x117a09ac04b0269) (w 0x110c230445f8886 0x1be024806e8887 0xfa2035c04900d5 0xb9444e43e987a6))) (q (q (w 0x32e22480ca88c3 0x47244ec39311b9 0x10c08f411d8086 0x116e21d845a823f) (w 0xfba1f6c04707d9 0x10403143ef808e 0x196020806480c7 0x14321f0c3cb07c1)) (q (w 0x10fc285450d887e 0x143e21f850e8a17 0xf7a2c1c4410b05 0xf4429b43df8796) (w 0x11c61e7847087a3 0x8c208dc0430235 0xb9444f4231808a 0x227e17488c28a6f)))) (q (q (q (w 0x2112033c04100cd 0x10c4a448458b8e 0x237616089ca9187 0x2249bc41d1375) (w 0x185c004461d8c3a 0x2630d80088c2f 0x25a30dc631012d 0x18d404b462d8c5a)) (q (w 0x103e34a840e812f 0xf42238c6a108e1 0x1ad41e846318d5e 0x1a5635883d08c6b) (w 0x1a8a1e8c6b307a1 0x1b1432e46a18d8a 0x18b6362862c8cbb 0x19a231dc6c70c75))) (q (q (w 0x1b1c33e46698d8e 0x183e363860e8cfb 0x18c2351c6c71189 0x1b0c34246318d8e) (w 0x18f6361863c8d0b 0x196a322c6c30c89 0x1b0c330465b8d86 0x1a5636186948cc3)) (q (w 0x1a2230bc6bd0c2d 0x1aac00446898d56 0x25e35580968013 0x189a207c6ab081d) (w 0x19e431546278cf2 0x190633c86408c57 0x1952325c6790c95 0x19e433846558cf2))))) (q (q (q (q (w 0x19de33c86768ce3 0x7230ec6790c39 0x104c00e43d387a6 0xf5e1eb801c8827) (w 0x721e4c3c90039 0x107400e43d587aa 0x19e6373801c883b 0x72355c7dd0039)) (q (w 0x1f5c00e46af8fbe 0x1ace3bc801c8d63 0x7235ac75d0039 0x1cfc00e46bd8fee) (w 0x1b163f3801c8d87 0x72363c7930039 0x1eac00e46e78f82 0x1d763f7801c8e7f))) (q (q (w 0x7238fc71f0039 0x1fac00e47798fe6 0x6600c8422803b 0x108a008c0110845) (w 0x1bac211401b8036 0xfb61e683ec8847 0xfb21f7c3cd07dd 0x10f41f743ed887a)) (q (w 0x1abe37b86ae87df 0xf221f8c44507e1 0x13c1ea43c98dd2 0x19e601f867887ab) (w 0x108a355c6f50d55 0x1bbc35844238dee 0x1ace36b86b28d63 0x1af235ac6d30d69)))) (q (q (q (w 0x1b3c36146bd8e1e 0x1b1637f86c48d87 0x1b1a367c6fb0fc5 0x1b8c37346c78db6) (w 0x1bae36f873e8dcf 0x1c7a37dc7070eb9 0x1c2c3bc471f8d96 0x76381801c8e7f)) (q (w 0x1b9a3aec5c711cd 0x1f1c12882550032 0x1de63e382550022 0x2aa042c0390109) (w 0x1e4e12782510d5e 0xe0c40f84ff12e9 0x6436747ab86ce 0x94412a80110f83))) (q (q (w 0xb5c18b47d79016 0x55426081368fbb 0xbbc1a547df82ba 0x2ac0b183488fc7) (w 0x5a407147e7912a 0x48617884770242 0xd1a3f5c2f11109 0xb2c3f347ef8b6a)) (q (w 0xe4c1a247f38592 0xb6c30a47f785d2 0x59c47a48c585b2 0xbc4177841c91cf) (w 0xeee17883ba9283 0x252617888490031 0xef433281271315 0x216a4bcc37d0662)))))) (q (q (q (q (q (w 0x15824c5c3c90d56 0x159444049978b0a 0x37409b49998562 0x171418a49a7833a) (w 0x26de04d82ce935f 0x21ae21e886b07dd 0x122a4dcc2b70b3d 0x8b446149bb87ba)) (q (w 0x6c00c86fa9383 0x271627c85269387 0xba4e0c22f1381 0x1cc1ee8059041e) (w 0x6c3e0402f81fe 0x83e03088fa80e7 0x1b0a3e0c4f911a5 0xc1a469c01b0032))) (q (q (w 0x6c35949cb840a 0x114444049cf8032 0x275e172873e93ab 0x1b9a4ecc2c10751) (w 0x276e00d80190022 0x6c00c80110d8d 0x277e234848693bb 0x36a4e7c011139d)) (q (w 0x92206dc469021a 0x71c0a449e180c2 0x140c44049e380b6 0x444e149e589fa) (w 0x27a611482449387 0x27ae30d868507d9 0xfea457c5c3115d 0x1a8a4f6c3d907d6)))) (q (q (q (w 0x11344f249ef8afa 0x15ec2cc49f188aa 0x27d6170830093e7 0xeb24fbc0f5090d) (w 0x1baa4fcc2c10392 0x1ec400d80110032 0x924102830493f7 0x1e644ee49fd85c2)) (q (w 0xdbc1b8861a93bb 0x10c020814493ff 0x234e00888d29403 0xcaa4edc7c713b5) (w 0x1992501c2290216 0x28161e383c1070e 0x281e1b3857b0bf5 0x20b2039c01100e5))) (q (q (w 0x8841804a098b86 0x283616083ae9417 0x17d2507c467090d 0xeba508c5290b26) (w 0x28561608a138392 0x1ad2433c56310cd 0x285e008801b0032 0x285a50cc21f0611)) (q (w 0x14842654a178ec6 0x28762bf85f09437 0x167c2cc845113dd 0x21c61e7887093df) (w 0x287e220843f0bdd 0x74a510c231048d 0x62c2f94a2390ae 0x277c3074a258312))))) (q (q (q (q (w 0x238408f4a279262 0x28a6232846911c3 0x28ae15f81c50759 0x1222516c2c10759) (w 0x142a517c3cf0796 0x24ac2854a31941e 0x28ce50786330d52 0x28d62ce845307bd)) (q (w 0x28de02a802d0491 0x114c123828f0b39 0x14a251cc2af00c2 0x16e251dc43b087e) (w 0x72451d4a3d87ae 0x290633f83de947f 0x122a521c0550291 0x11042ce4a45884e))) (q (q (w 0x7140a44a478876 0xc2417083389493 0xcb41814a4b860e 0x1b042c14a4d85c2) (w 0x10c0208146949f 0x294e030824494a3 0x29561218023048d 0x167c4f784591261)) (q (w 0x295e0e0852a93df 0x27fa524c05b1491 0xd9c4ac4a598c2a 0xb6c1088a5892b3) (w 0x6440a14a5985b2 0xb84196830094b7 0xc6409e824694bb 0x24c252fc22d05ba)))) (q (q (q (w 0x1dd2530c37506e6 0x1e32531c2b70582 0xa9c1e14a658b82 0x29a62df88d694cf) (w 0x29ae02d81b90291 0x1cfa039c80b00e5 0x206c00d80110032 0x1a6634c845a94db)) (q (w 0x91a537c6b90b05 0xacc3c44a039406 0x9240fa824694e3 0x29d6040803c94e7) (w 0x186a501ca03028d 0x195c10b4a77838a 0x29ee030880494f3 0x29f618a89c1062d))) (q (q (w 0x81e103822d0485 0x1854349c0550d25 0x87435a4a7f840e 0x2a0e1c488b89503) (w 0x1df436a87771101 0x122c02a83de950b 0x1b72543c9110292 0x28dc1ef4a8991f2)) (q (w 0xf3c1e584849517 0x4f609e8244951b 0x10ec547c43f0a49 0x2a4e2b585e09523) (w 0x91a54ac57d0be1 0xffa54bc2af045e 0x4440a34a9980c2 0x7141d74a9b836a))))))))) (q (q (q (q (q (q (q (q (w 0x220254fc2bf153b 0x2202550c7010fd2 0x17c2551c70d0fea 0x119c2424aa58b02) (w 0x2aa6104860e954f 0xc22555c2330645 0x282c38a4aad844a 0x2ac61488880955f)) (q (w 0x2ace156836f0751 0x2ad623482df0b61 0x1a8c5308a1d1101 0x1b3439e8880943b) (w 0x25c3318230956f 0xc8a55dc0451573 0x29e255ec2430452 0x244253cc2490c16))) (q (q (w 0x8c255fc901030e 0x85e10b86570cba 0x90a32ec5830b39 0x149a560c28f0512) (w 0xc22561c1870326 0xb2c4364ac58672 0x2a864088aa0958f 0x11f623e82e70b71)) (q (w 0x2b2646289ff0751 0x121c24f813b0a4d 0x2b2e23285c309fe 0x14aa2abc5570b61) (w 0x2b3e22c8acd838e 0x1aca568c2c110e5 0xb941108ad3844a 0x2b56181830905ce)))) (q (q (q (w 0x220256bc56d0bc5 0x2b662458a0f07b6 0x2b6e2e184ff0bdd 0x183a56ec5890bf5) (w 0x216a56fc2dd05be 0xc9a087c113021e 0x238a089c2e1065e 0xe141918325046a)) (q (w 0x16b42f848e38662 0x2b8e06f813695c3 0x22a2572c6851239 0xfdc2ce48a985d2) (w 0xb5c1b6831695cf 0x2bae100825c95d3 0x1cfc13ac2ef04e9 0xa6c5754aed8776))) (q (q (w 0x2bbe0db83aa95d7 0xf9c1e94af186d6 0xc144a982e705ca 0x86c111841e95e7) (w 0x2bde16089e095eb 0x14aa57cc1bd0285 0x278257dc4530386 0x16ac56d4afd856e)) (q (w 0x2c06229859c95ff 0x2452581c61d0d01 0x16bc24f4b0581e6 0x2c2608a8939160f) (w 0x56a4eac45913a9 0x2202585c493006a 0xac41d64b0d8bba 0x119424e4b0f86de))))) (q (q (q (q (w 0x2c362ed8b0c9623 0x1492589c20d0491 0x15fc2be85dd13aa 0xeb42fa88af036e) (w 0x27542ed85f0962b 0x114c2944b178b26 0x2c6e119832a9633 0xea258ec2eb0ba2)) (q (w 0x34c08d4b1f86ae 0x2bde1028af69643 0x149a591c0fb1305 0x233c17c4b25837a) (w 0x15f444048cf85fa 0x175c2f14b278afe 0xac44cc88811653 0x2ca62b28b289657))) (q (q (w 0x2cb61b783711101 0xea414681b311d1 0x2cbe1238a9f075e 0xbe2598c8d10c5d) (w 0x186c30788c501ce 0x3dc4624b339262 0x220259ac2fd05ee 0x57259bc50109f6)) (q (w 0x69409b4b3980a2 0xafc0e583ae9677 0x2cfe0e58880967b 0xea41d78af106d2) (w 0xc5411c82f69683 0x2d162ec85e49687 0x2d0e16b8b430751 0xc625a3c4271101)))) (q (q (q (w 0x3e43074b4995be 0x2d360a28b4b81d2 0x24c25a7c5af0941 0x7242934b5195be) (w 0x2d5611d814496a7 0x2d5e117822d10b5 0x4540a381891271 0xb142b5899896b3)) (q (w 0x2d6e16b89389333 0x2d762eb85690bc5 0x14a605c80b50a51 0x2d7e05b80b90b3d) (w 0x2d860c28435010d 0x2d8e0f281d70155 0x25825b2c0eb05f1 0xe2c2fd4b6786a2))) (q (q (w 0x17444714b698b16 0x2dae27d83f291c7 0x178a5b6c1730a55 0x17245b44b6f8b5a) (w 0xd7c079897c96d3 0x174c260887e96e3 0x114c2924b738256 0x2dde27e852696eb)) (q (w 0xc625bcc94d0bc1 0x4044954b5596aa 0x2df616b82f696f7 0x12f425984c30265) (w 0xf5436285130b96 0x108c00c801b07ae 0x2e06199830296ff 0x8744474b8385ce)))))) (q (q (q (q (q (w 0x10de21b8906911f 0xa8614e82a10405 0x241e2de836d0be5 0x2762190c3290641) (w 0x1d14469432986a6 0x234e17183468e8b 0x2e161af83510fa1 0x2e1e08080f30e4d)) (q (w 0xc9a5c4c2eb07a9 0x17f25c5c2eb0466 0x67409a4b8d8a22 0x2e3e0e48910833b) (w 0x2e4622484470bf1 0x298449885030be5 0x163c56d4b938b8a 0x13fc2ea85e10a4a))) (q (q (w 0x37606e819c972b 0x676025804d064d 0x17ec2fc81a70a35 0x2e5e03c8184834f) (w 0x16e25ccc4531269 0x17542f74b9b88fe 0x2e7e46c84bc973b 0x1cbc38b83530e35)) (q (w 0x22bc2d5849c9743 0x72c2954ba389fe 0x4bc25e4ba588aa 0x16dc2594ba788f6) (w 0xfc602783f09753 0x2eae1be82e90645 0xd1a5d6c2ed0df5 0x7fc12e4baf91de)))) (q (q (q (w 0x5aa5d8c37f0696 0x9bc1a380cf02fe 0x2ece03d800d0066 0x2ed641284731059) (w 0x1af25dbc3531661 0x2ee640f801b0032 0x5640ad80c700d5 0x2ef608a8af89777)) (q (w 0x2d425dfc2550695 0x2ee25e0c05b00aa 0x1af25dcc81f0022 0xdc2a04bc382ca) (w 0x10c404240378072 0x10c640b89c2810b 0x2e9a4e1c77f139d 0x11ec49749cf8ba6))) (q (q (w 0x21ae023886a974f 0x36a5e2c2e7060d 0x6740cc40db85be 0x2ade3a18ab68333) (w 0x28a2551c81d1545 0x10fc4f24a298086 0x262e33c898a93cb 0x43a31bc43f0c6d)) (q (w 0x171c584410f8086 0x2d5e0228b569613 0x2cda421c5c71085 0x10ec4ea4b37887e) (w 0x2c9e2208b2693ab 0x27c25d1c5c31745 0x1045e049f1887e 0x2f1e1a8892c9783))))) (q (q (q (q (w 0x242a5b5c46b16d5 0x10fc5194bc985ae 0x2b665178ad89467 0x289a50eca1f1439) (w 0xb145954a27945e 0x2c5627f8b14945f 0xb36166809d05a5 0x28a206dc0e901b5)) (q (w 0x171450e42d3879e 0x28a621d8b16943b 0x2ba258bc55d0699 0x215c0e74ae98b8a) (w 0x2cae0c3822f10af 0x18525e5c3310649 0x2cd25e6c2110412 0x11ec4d24b3586a6))) (q (q (w 0xa5c064899e934b 0x267e02483c70782 0x21f4019888f083d 0xd125e7c0490612) (w 0x59c1a34bd18aba 0x2f56127827897a7 0x2f5e27684e513f5 0x2f661bf82590689)) (q (w 0x71c5edc05b028d 0x17cc14885ee97bb 0x2f8610e830697bf 0xd225f1c25b0fc5) (w 0xe0c1a24be586fe 0x2fa6068861c97cf 0x183c5f5c65f0461 0x17bc2c7852497db)))) (q (q (q (w 0x27925f7c5dd09fa 0x15fc2958525038e 0xabc4f24bf18b1e 0x3a44ef4bf38586) (w 0x2fde07d848697eb 0x22d60b389411169 0xc0a5fcc0fd1189 0x105c4c44bfb85c6)) (q (w 0x255602f89549313 0x15825fec5770035 0xe7415082a304ee 0x22ec3f1819f0d1e) (w 0x20c03e801b112a 0x5400788b505de 0x229c38b427784a2 0x2ff2150c1c90752))) (q (q (w 0xa841d642a38aea 0x1f8e2ea88ae8543 0x24125fec2c10ed1 0x1d52482c21b0aee) (w 0xa8c13f4bff8582 0xd4c46f4c018436 0x9de13b82749807 0x3002602c3530f4d)) (q (w 0x3c45a825104ee 0x3ec3964277802a 0x2a34077860e916b 0x25ee4bd85f29803) (w 0xc4a603c12d0f91 0x2d82189c31b0b4e 0x5400780ab02c6 0x22743d8431b84ee))))))) (q (q (q (q (q (q (w 0x30261b3860096c3 0x26be16b836d135d 0xc62605c2b91101 0x87c3574c0d81a6) (w 0x228c18a4c0f8432 0x2602608c4450892 0x9cc1a54c1386be 0x305e0e58868982b)) (q (w 0x38a60cc2b31425 0xc760b283bb063a 0x12d408588a30625 0x111422384490986) (w 0x306e110895a9147 0x1e4a4e7c9cf101d 0x307613d82810102 0x307e111821b0d5d))) (q (q (w 0xd2a610c0f305f9 0xcbc18147938f26 0xbf2612c2e11847 0x11246044c27841a) (w 0xcbc1824c09888e 0xd844c04c2985c2 0x304449c880e9857 0x8061008236985b)) (q (w 0x112417782370a99 0x2472617c4450152 0x17246044c31979a 0x2bde57b83009813) (w 0xbe2619c1c31459 0x5cc2434c3581de 0x2fe65fc82fc986f 0x219261ccc0f060d)))) (q (q (q (w 0x18840324c3b86b6 0x924305845308b2 0x2e02310c2070b3e 0x11244654c3d85c6) (w 0x2ec41a34c3f888a 0x8dc0fe83069883 0x9220fec0a9187e 0x1a4418382050b22)) (q (w 0x7f440785091782 0x1ec461687db0872 0x17542f8857f12ea 0x207c17183671036) (w 0x205c1be8383123e 0x303c13d41fd8e4a 0x59461c4c3f8efe 0xeb43bf81bb0e8a))) (q (q (w 0x106420d8411163e 0x1f1c16082e31036 0x7f6392836703fa 0x97261cc35915a1) (w 0x2a420d81ff181e 0xd141dd83071887 0x306c12e4c4585c6 0xd14622816b002e)) (q (w 0x106405480a70836 0x2b5a0fec1fd05c6 0x252c3d84ad786ba 0xd7446f881f113a) (w 0x206c2238449041a 0x311e2e48600988b 0x170416b8c2d06ce 0x111c224889d0f62))))) (q (q (q (q (w 0x1a4440f4c49902e 0x1e6440d87251892 0x18dc4354c4b83fa 0x17c42f78401032a) (w 0xb0c15785910b2a 0x8a43fd8061048e 0x1bcc22284490a9a 0x207c2ea85bd0fb6)) (q (w 0x206c2b2856b102e 0xdd45ab8318989b 0x39c05e82d7185a 0x5140a3840301ee) (w 0x203c3fd811500c2 0x15042e787b107b2 0x1f6c21c8c4d0ba2 0x205c392881f0b7a))) (q (q (w 0x17a40fe87990ac6 0x1d141af8c208ff7 0x10441028c1f02ca 0x15b43bf84190836) (w 0x1fec624881e9843 0x1e6440d87251842 0xd120fecc4b03fa 0xb8c0b283071886)) (q (w 0xb0458f8c3e8ff7 0x2a404f87c705a2 0x30f460785791036 0xb8c0b2833f060e) (w 0x1fec0fe841b0822 0x303c1b387fa981f 0x17045b0881e8ff7 0x2d8622384490b7a)))) (q (q (q (w 0xd9c1c188a30c11 0x269c2e58b910c02 0x111c224889d0f62 0x14c40ae48a383fa) (w 0xc8c114824700a2 0xef430282a70ba2 0x7f40f083310782 0x1124223889d05d2)) (q (w 0x1dfc60f8c1c9723 0xb4460185630ada 0x2a4053809f0f8e 0x2e42607c81b0dee) (w 0x227440f8c0f06fa 0x1e640b284470892 0x21e44054b918ff6 0xe7c40d8817025a))) (q (q (w 0x21e413a86ae90f3 0x1e640b28563183e 0x206c2ea85e10ff6 0x15b462246af903e) (w 0x311c35748799036 0x21e43bf84470892 0x1822357c7fb0f32 0x228c2ff81590a62)) (q (w 0xd4c1d7881f0356 0x1f1c60783350582 0x7f422384490d5e 0x1e645c8881b02ca) (w 0x4b440541fd8ff6 0x1eac40984e90bff 0xca460887c7101e 0x1ec416b81fd06ce)))))) (q (q (q (q (q (w 0x206c3fd87991722 0x206a0fec81716c2 0x15ac48e46af9302 0xbdc5e687ab8bce) (w 0x207c44e87b105ae 0xd7c5948b450d5e 0x1bcc21c84470892 0x106c3a2881b0fb6)) (q (w 0x10640b580d10822 0xd842f346af814e 0x24a43bf87fb8ada 0x5ac17886af0f32) (w 0x206c05381fd0e8a 0x7f620d84190822 0x17043d885bf139d 0x90a223c445088e))) (q (q (w 0x24744408bcd051a 0x10e63ed86f30872 0xd1a357c56b0bcd 0xea41b381fd05e2) (w 0x260440f480b8582 0x1f1c0fe82f11122 0x1f1a405c81b1016 0xd5c1a481850762)) (q (w 0xc0c3bf825d010e 0x27c20d84111252 0x340fe881b0152 0x1e6440582e7002e) (w 0xec660d877e8153 0x1044054874506c2 0x202c40d84190836 0x2fcc21c40a98f32)))) (q (q (q (w 0x2fc42f885ef032a 0x13a44098bdd17de 0x3443ed86f30e4a 0x17541af8745088e) (w 0x207c34885650ad6 0x205c1a987c71122 0xbc40fe88850216 0x104440d880b0152)) (q (w 0x1f72208c41b0832 0x104409187b11166 0x111c0fe88850216 0x17fc05482f1102e) (w 0x202c0548353102e 0x7f447a40a99036 0x106610488548823 0x10e630083670651))) (q (q (w 0x7f417488b30651 0x111e20887c71036 0x7f41d4836711a5 0x1e6420887c70582) (w 0x306c3cc4447888e 0xd5c1a9877f0bff 0x206c20887c7088e 0xd1c3f78c2e8823)) (q (w 0xa4a223c41103fa 0x1ec411687db0de6 0x16d43c942938822 0xa4c114854d003e) (w 0x45c24c857d0b62 0x203c2ea85f30be2 0xc5460887dd103e 0x1dfc22383670706))))) (q (q (q (q (w 0x29c04f844910f2 0x2a40fe86f7088a 0xb5c40d88170b82 0x16c204fc4110f62) (w 0x27c2ff40a787a2 0x27c4ad87988527 0x310c5d88348888b 0x1e641718293088a)) (q (w 0x2a40fe841b013e 0x15b41ab85e6813f 0x27c3e3881b0153 0x302440f41fd8762) (w 0x1e641a983290d1a 0x27c3e382c103fa 0x27e40d84110f62 0x1d8a0fec1f510b5))) (q (q (w 0x1304579409f813e 0x39c07b861c8527 0x104609984bc8763 0x295a20dc61d0d15) (w 0xb141d7444588b2 0x1672224c1cb088f 0xd3c41f45ff8172 0x1c6038817a8de7)) (q (w 0x29b20bdc2e9064d 0x1bde3a784ed09ca 0xd445684725904e 0x1dfe1a98b228ec7) (w 0x10c23c9c35309ed 0x1694243479989d6 0x2c33247b181f6 0x1f1e04f82770df6)))) (q (q (q (w 0x1f6e2de87b11049 0xfa2405c20d05f5 0x23ca01cc039086e 0xba42dc43e9841a) (w 0x1ee4407c5bb086f 0x1f6c2408bb50b8a 0x1d323edc5bd0b86 0x20f2409c0f309d2)) (q (w 0xd4c39d481792be 0x1dd240dcb850e9e 0x207e45287d106ba 0x12da42dc4730925) (w 0xd7441e487991b2 0xbbc4b448858f16 0x22ce60287ba9147 0x76220dc41b07dd))) (q (q (w 0x27c05541d9813e 0x225604f88948157 0x662347c09f0d1d 0x27c4d84199813e) (w 0x22ee04f88ba91b3 0xe121ccc09f0731 0x27c4bc4385813e 0x6e04f801a92bf)) (q (w 0x1fca3f3c09f0fcd 0x27c33247f3813e 0x252604f89488ccb 0x4200cc09f0031) (w 0x27c5024011813e 0x238e04f88e292f3 0x2dfa4d8c09f16c5 0x27c13b49cf813e)))))))) (q (q (q (q (q (q (q (w 0xa8e04f82a284ef 0xc6a4cfc09f133d 0x2edc3b2409f813e 0x281650a831b8eda) (w 0x150252bc8470a1d 0xf9c361448f891e 0x249e10689269647 0x12e25b0c1951631)) (q (w 0x13da5b1c04b009e 0x1f6c5bfc83d102e 0xebc17a8b8e9723 0x7243ff82c113c2) (w 0x2ec62398436971f 0x1d5a5f9c7cb0f4e 0x1d9c23985c1101e 0x30163b5880f8b7e))) (q (q (w 0x30262b182050a81 0x2eb2607c3531429 0x303c3e74bad85d6 0x22ca607c8331072) (w 0x21ac1ff4c11886e 0x307e00d86b0983b 0x2e3c2398c111419 0x7242e085bf0b76)) (q (w 0x17042df85bb17e6 0x1edc5d8882a971f 0x16fc2dd8b8f17e7 0x51a5c7cc0f0b82) (w 0xba41c983250216 0xd4c459880500c2 0x3012607c5c10b76 0x2edc41c4b8f971e)))) (q (q (q (w 0x30865c787cf104a 0x4e4179833b181d 0x2e3c5028c211722 0xc6e5c7831b0392) (w 0x169418d8bf70f91 0xd4c17c431b971e 0x1f3407d8835140b 0x169c5c7831b1046)) (q (w 0x260e1a989828637 0xc6c4c188131049 0x20e43bf87cf1072 0x13a43a7477f8f9e) (w 0x1d8e18d8763104e 0x91c022828d1571 0x6240a082091027 0xebc17c8a9f05ee))) (q (q (w 0x291c3b183530652 0x1dfc2e085a70582 0x13a439d47638f62 0x42c3e1890101e6) (w 0x144c23984bf1112 0x22b24c1c5bf0f96 0x240408588ad85d2 0x1f0c2e087a70b76)) (q (w 0x1d8c4c187c901f6 0x2e4409c82f30676 0x203c18dc77f0636 0xc6c3b647638efe) (w 0x1d8c3b280fb140a 0xc6e2d3831b0eb2 0x2b1a3b1c48f0b71 0x139403784310aea))))) (q (q (q (q (w 0x88c040803d09da 0x9dc1dd86fb07ce 0xd743a687870706 0x13dc41c406f86be) (w 0x1f6c41d813900de 0x2fdc18d88251072 0x2ec4418406f8b4a 0x1bc2dd891f0b7e)) (q (w 0x6d4435477f8fb6 0x1782407c9e31222 0x3dc4c1c3e10856 0xfbc341867d101e) (w 0x114c51c820f0806 0x1842df85a1140b 0x1eec5d8882e9573 0x1bc2e085bf0b76))) (q (q (w 0x28e4407820e971f 0x203c5d887fe901f 0x1a0c33e8982901f 0x114c107840307de) (w 0x2ec42d087ff00c2 0x16fc2dd880f01ee 0x203c55c87ac901f 0x203e0378b8f0b82)) (q (w 0x108c00c801b07a5 0x2fca1f1c3e707c6 0x17042df85bb101e 0x184502480f80de) (w 0x16fc2d088270ffa 0x1be037880f1046 0x2bf2113c011044d 0x1ec4037480f841a)))) (q (q (q (w 0x4400d801c80df 0x1f6c41e49838032 0x6400d86c4940b 0x2a0c4174a398022) (w 0x161451c4a838f76 0x26d41c48899171a 0x2ae630185bf0b76 0x180c2e085bf1505)) (q (w 0x1bc18d8839140a 0x1dfc0968828940b 0xc6c3ed883b073e 0x169c26c477f940a) (w 0x1614273843089b3 0xe245c688251132 0x180c2dd85c70f72 0x4cc06f85b88fb7))) (q (q (w 0x180c45c8389071a 0x37e25f85131112 0x20943ed882d176a 0x1d32099c1390b76) (w 0x17ec26c85850f32 0x3ec30185bb171a 0x1bc3bf83830266 0x37a099ca050636)) (q (w 0x208206fc7b308e6 0x13662df8ab909ce 0x136445c838901bd 0xe7c09c85bb025a) (w 0x1bc3bf8603140a 0x1be09985c10636 0x1bc3d88765180a 0x37e30188b880df)))))) (q (q (q (q (q (w 0x16e2099c2ed1711 0xba4195431b88f6 0xd4c41344d98726 0x16142a6477f8f92) (w 0x1f6e0ef868e8f63 0x2602453c8a70e35 0x1e4c41c48b986a6 0xea44ac8240940b)) (q (w 0x1f4c2e287a68483 0x2a0e1608b0092b3 0xc9411a81270155 0xe660ce83990646) (w 0x2aa255cc06902b9 0xbe417b802901de 0x23942cd4aa98b4e 0x2e3629086089713))) (q (q (w 0x1f3a5c7c3530bc9 0x15ec5414a05940a 0x1afe00486be9723 0x444e74bf38b06) (w 0x30160ef80aa939f 0x303e1b482b10751 0x10c2610c0190e3d 0x10e2616c5770aea)) (q (w 0x4ac45444398a8a 0x7ac0ed80aa985f 0xc8411a8159187f 0x30ba621c3310e0e) (w 0x1ee44168c458662 0x16ec41d85c50b86 0x311e037872d140a 0xa02624c5a115ad)))) (q (q (q (w 0x124c035853d0186 0x88c2a0406b82ae 0x30b40358c4b87ce 0x1ae26084b70a2e) (w 0x124c1f388a307a5 0x16ec0358517824a 0x2ed41dc83b70e0e 0x171c41688250982)) (q (w 0x31243c383310f72 0x311c41c806f0e5a 0x136c616406b940a 0x88c0408281030a) (w 0x59c21784ee976b 0x31360408185007a 0x169c2d983bb0e99 0x9dc5da86fa989f))) (q (q (w 0xedc6248787189e 0x16cc3a683b90766 0x169c502883900d6 0x1e1c33283bc80d7) (w 0x310c09387071892 0x171c3dc8a050712 0x124a1d9c06f0e5a 0x16dc5d683b987ce)) (q (w 0x16ec1d981eb0732 0x1ac41c806f0e5a 0x311c50285c70f72 0x2eb455586fa8767) (w 0x1c1c4af8a049557 0x171c3dc806f0e5a 0xc825d6cc490f0e 0x76c0a580ab046a))))) (q (q (q (q (w 0xe241d98bad03d6 0x1c1c41685c70f72 0x311c41c806f0e5a 0x76e412806b140a) (w 0x1304383851702b1 0x1ac037872d08e6 0xf8c24943b3988e 0x7844b7874c8a2f)) (q (w 0x16840ed83b312df 0x281441c806f0e5a 0x12c430041db904a 0xc7c2c5854c8767) (w 0x1a41f883990156 0x48c555815d024e 0x1cb438385bb1886 0x171c3dc838900de))) (q (q (w 0x1d3218fca05105a 0xd7c1de87870f8e 0x131c18f439986ba 0xe0c1cc431f8902) (w 0xe6428c88bc8f8f 0xd7c3a683830776 0xe6650285a10bca 0x4a409287c70bc9)) (q (w 0x1cb42d0831f0732 0x20e40ed806b00de 0x25bc5028c470c06 0x20e4037872d0b42) (w 0x31143dc406b940a 0x20b42dd8a050b8a 0x76e037872d0b86 0x1c1c33289950f0d)))) (q (q (q (w 0x16ec2fe8519063f 0x76c41d883900d6 0xcc43dc85c7105a 0xf0c502806f0e5a) (w 0x20ec1c1806b140a 0xf022e1ca0503b6 0x171c3dc806b0712 0x76c41d85c3105a)) (q (w 0x4a418f47c7940a 0x20e4037872d0732 0xf143e381db1076 0xe0c2e18a0500d6) (w 0xc7e0ed883b140a 0x20ec18f8b69187d 0x1cb43838a0503b6 0x2dfa035c06b00de))) (q (q (w 0x22a20edc06b0b7a 0x4ac2dd81db0662 0x1cc42df8831123e 0x76e03585bd00de) (w 0xcc461f82351125 0xe661f2803c863f 0x214c1a381670022 0x83402880790e2a)) (q (w 0x91c055871f040a 0x8a411a82330486 0x225c1918131025e 0x1c441c982e9115a) (w 0x16f42dd82c1178e 0x1c642df872903b6 0x1cac035806f0b82 0x13dc397413180de))))))) (q (q (q (q (q (q (w 0x1c9c2398c1100de 0x16fc39485c10b76 0x10021e2c06f00d6 0xfbc0e780bd00be) (w 0x170e0c486830c9e 0x28344ec8aa9170e 0x1c742d3872105f2 0x1bc03585bf0d92)) (q (w 0x229c24081310a42 0xbcc19d871b078a 0xd4c417413180de 0xca45038b00878b) (w 0xb0441786090ffe 0x1ac2df81db1056 0xba43dd47c78b76 0x224e23983530b72))) (q (q (w 0xee45b981330b71 0xb04496413388e6 0x247e27b87ba917b 0x1ac2e085bb0266) (w 0x1ac2e085bb1126 0x21ac47d48938262 0x2c040ab829100a2 0x6ac0db81cb13b2)) (q (w 0x16fc3fe82c1075e 0x1ac2e087b30256 0x1f1c44988230efe 0x4cc3e447c78262) (w 0x16ec3e387cb0f4e 0x4c403585c10b7e 0x1f1e1e287ca8267 0x23a41488a830ffd)))) (q (q (q (w 0x28340db81cb13b2 0x203437e85c10b7a 0x20ac3e3806b0b7e 0x1f1e03585bf0f96) (w 0xbd4121822909b1 0x16ec449c2c1090e 0x25be09581db0b4a 0x281603481df02ad)) (q (w 0xe4c5768a078d1e 0x2aae40d881f0e16 0x4c4099896f0f8d 0x291c539881292df) (w 0x72c0ab805113b2 0xb0450681ab036e 0x204e095806b0b82 0x29cc123828d17d5))) (q (q (w 0x55c02889d91552 0x17041608a0d0356 0x204c3f4870100d6 0x1f1c098812b12de) (w 0x22cc48f41338266 0x4ce03585c10266 0x55c25a80510c3d 0x248429281ab09f2)) (q (w 0x17043d3812b08a6 0x204e09687d08c3f 0x1ac098861f0f85 0x4ce3e381330f9a) (w 0x20ba30fc3531555 0x247e03585bf0f26 0x187e459812b0c3d 0x12d42db83930a95))))) (q (q (q (q (w 0x152e289812b1112 0x22262dd81db123e 0x168444485e50f75 0x4c4099891f0c3e) (w 0x187e03585c103b6 0x187c3e5854b0f4d 0x16fc2dd81310266 0x4ce03581db0b82)) (q (w 0xf1603585bf0789 0x4044ec8aa90b85 0x1ffc1e28a0d05f2 0x1f1c29084c51042) (w 0x1f2c39486fd0fca 0x1ac2df806f0b4e 0x4ac44943c58266 0x76c2d288b30efe))) (q (q (w 0x13042dd806b0b82 0x4c61e281330262 0x2a0c59481b71561 0x112650689d90892) (w 0x2014541829111d1 0x276427b8a470e12 0xb0450681b70396 0x4c403585c10b7a)) (q (w 0x152c2f288348a97 0x1f22098c1310b42 0x1c6c260854b9026 0x4cc035806f0262) (w 0x17943974131878a 0xf1409884c3114e 0x4c603785a10266 0x4ce008801b1841)))) (q (q (q (w 0x4cc09684ed0e4d 0x1c4438a88e710a6 0xe241cf835f06ba 0x170438c872f09ee) (w 0x1bc03581db0262 0x1e0c0f0895e878b 0x20bc1af835d0e92 0x169c2dd8c2e8b4f)) (q (w 0x16fc1c483311162 0x4c40ed806b078a 0x16fc41785a10bca 0x242412345a180d6) (w 0xc7c114815500a2 0x22c42d0812b0642 0x4c40ed83890662 0x11cc1dc431f878a))) (q (q (w 0x1bac09687b30982 0x1dcc1c182770776 0x17041af835d0e72 0x26d4098839f03b6) (w 0xc7c3dd84f700d6 0x4c603585c1078a 0x4c403585bf0ecd 0x2dcc58583d483b7)) (q (w 0x1d6218fc12b0982 0x1c4c3b68793188a 0x76c098806f0b76 0x76e0b280e280df) (w 0x12a4200805102a9 0x1bc3ab43c587d6 0x1ae098806b0b82 0x38a037ca091075)))))) (q (q (q (q (w 0xbb423d812f10f2 0xd3c15983a88263 0x16860ef81988953 0xe3c19545a782a2) (w 0x2aa2e1c5d1046a 0x20e230fc5c3119a 0x48c46347939172 0x12342dc47c785d2)) (q (w 0x20ee0b28184891b 0x259a43cc3511179 0x48c0b280e30b4e 0x52c2d045a785d2) (w 0x30c41d8a3c8297 0x8cc1c880ab00d2 0xc9c1928155046a 0xba42e8819d0296))) (q (q (w 0x52e24084c70256 0xf20cec1b70a4d 0x13bc11ac42f0446 0x1cfc040818509b6) (w 0xc9e240881f06a6 0x262426d823513b9 0x187c3b88079030a 0x1b1c3d1800b06ae)) (q (w 0x8d61748481064e 0xc9e3aa83530ed9 0x169c263812b0469 0xbda11ac5d10902) (w 0x33c10282a71592 0x13bc217842d007a 0x2b403c818509b6 0x1c2c39f861f003e)))) (q (q (q (w 0x1e8c3f887091032 0x4ac17482351302 0x174424085a7098e 0x1e8c1ab8770846b) (w 0x29c43b645a1914a 0xd9c2d089810752 0x4ac11a8277163a 0x5440a98481098e)) (q (w 0x17445c5414b8296 0x17641ed844882a7 0x205c41e85e51322 0x1fd440e876f100e) (w 0x52e0a587a50e1a 0x20bc11ac4ff16e9 0x1dfc1a984c1100a 0x169e4c088268893))) (w 0xba42e88449091a 0x72c14688e88893 0x24941d48243036e 0x61f841a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(23,3136275280045185146885),(27,15838847109),(28,116561454334093),(49,9740061028098951421956),(50,9740205143287027277828),(51,193140408490553001469529890820),(53,974901),(54,10201669764),(55,139652339007607),(56,584360897662074606265963880474),(57,1053962173800874068),(66,108312365498509),(75,14942214005766452543494),(79,783715956098834576),(83,122106009318114567425245218),(84,8389140525),(85,95668115996806),(101,1076457628526428294),(109,382836206641291283),(110,117658147291287),(111,1148541614467588286),(135,1764762774112797123438590556241924),(137,9076622342513851834518),(141,10256632915856673923090),(142,10256777031044749778962),(143,10256777044239291965458),(144,117108659921043),(150,563016479579570229),(152,76775866352538295909933203),(153,1053962173263577112),(154,963857191877664914),(155,963870386419851410),(158,1512804170622910521365),(165,345764107577313764805725758155559973593153),(169,101167352012950),(189,1107986675685179542),(204,74355727132375418508853392),(206,53332622712863),(211,77380661402830224303538390),(212,1067472971340554304),(236,1013405584475791494),(237,945853788819996819),(251,10773146265066383122436),(253,8670771450496058425507),(254,12961311711839042777250506621497425924),(256,100067236470951),(259,247724370804678691),(263,436889300727308313),(267,133713241975774694476219695108),(275,70730204146705235658973346),(280,1324087980348203042),(282,69825498636361),(283,100067236438178),(288,40877472992095622449657547859660406792),(314,12752101539),(315,11611168925),(329,64987621946023566655037574),(336,6641512467009475428400),(337,130306759041187),(355,1582186420220897410657437207363590),(358,12886352044),(361,25692736069540179337207812),(393,34088551759894),(397,135254360080531),(398,7748465777506335826067),(399,532378599941069271115811201170),(400,855785096552431766),(403,98960409075752),(404,562985691710398505),(417,46732801245209),(443,193137991266166129909121024006),(450,869299743725060230),(460,923328092960784517),(461,382838957366747165),(472,123615100264523036400721926),(473,77078097870491797157298327),(476,118761551708293),(477,12751970451),(482,537330964155292217263396618313),(484,89070240825411),(488,222108463161378),(489,887298196832829572),(490,109412279795844),(491,950348591616016516),(495,1459208065542299652),(496,1459212463857246212),(497,128657491927237),(500,562979093835259945),(502,21878079559),(503,21878194247),(504,1753287),(505,35666890770368059539005509),(519,14942340130748496445506),(520,4990022472863264961743147561582738),(521,923326993851793540),(524,144294678971646624732074235431289633161220),(525,25994524856629262324645892),(526,986377388634980484),(527,1058434982672908420),(529,128657491853447),(536,128657491853432),(539,16510501047),(540,631423777164700893669524676649),(545,14027423888),(546,6509797393),(547,35738154696721),(548,4401758308281499591088439286046773),(557,12396644407632368042000),(559,15034097868),(560,101167217877155),(568,15052948535398095282194),(574,135254628540563),(575,981902380739747986),(582,135254494585010),(583,129756667994276),(589,562996686356914205),(596,292768064196681769),(602,999917878962077846),(605,1024107),(620,1148553157191975062),(632,15034122396),(635,8389582908),(645,12913153249393756520478),(646,12913288357932669026334),(647,12913288357382577635358),(651,1053962174069383378),(653,1008928926708973726),(654,1144037465621479582),(655,1144036915530088606),(660,53332622319625),(667,12148121763),(677,954868682239508533),(683,4501537039771236974642),(705,1648386740300103726),(710,139654017663150),(720,98967589756989),(723,116556756058172),(729,562996686222671901),(737,100617260753046),(762,69826371108926),(763,382843355748802580),(767,60476360892425),(773,14351864145614343290884),(774,14352044320389790793794),(775,14499438098204019703812),(776,562980193548083220),(777,1058441031597719692),(778,14647012050793696116740),(779,14794586003383372529668),(780,14794766178158820032578),(781,14610172612439680614406),(782,15089733908562725355524),(783,171518431399790777116316934606409366315014),(784,1204372281246265590376355069062748188170043396),(786,3252489),(787,3350793),(789,3350797),(790,14351918195407746891782),(791,382838957232504857),(792,216061149208610),(793,14794640053176776130566),(794,224307486416930),(795,2576128491667288936085706539925510),(796,1703885825068828578298268649308164),(797,3219733),(798,3252501),(800,3350805),(802,3252503),(805,3350811),(810,3350817),(812,3219749),(813,3252517),(814,13503584173787925839918),(816,3252519),(818,869292046472691846),(820,3219773),(824,3350845),(827,3350847),(828,89070240825351),(830,3219781),(831,3252549),(834,3252551),(835,3285319),(836,3318087),(838,571992890830938160),(839,824253850101874822),(840,8523849836),(841,216197523877076997),(842,218260172464162),(843,47834460495897),(844,1947311891813782304172406491709446),(848,3187039),(849,14499618272979467206722),(853,89070240825423),(855,8389238844),(856,89070240825416),(857,774708206148550700),(858,89070240825384),(862,1144003375592931454),(863,13540207406371123019780),(865,729668911339962396),(866,963859390498111574),(867,810737003167514676),(871,954852191243370580),(883,864780198695960640),(885,819744202422255670),(889,35738289086509),(891,128657155653660),(893,89070240825464),(911,729666712316706840),(914,128651182637084),(927,89070240825468),(930,1053962173263609884),(942,423386199433338905),(945,1108015265000865956),(956,8043699256026075586624),(959,954868679756455989),(969,69827041959989),(972,1053966022493839480),(981,119688268305297759443370044),(984,1148553160681898150),(992,9076770979992178516051),(995,959367336481202323),(1003,8043735291420164317268),(1005,6752287542234454368390),(1006,531458844581601302),(1007,527418074038609775691406917768),(1009,572025878663061566),(1011,7121226932256075022470),(1013,117108324352147),(1015,16577446042),(1017,7121240444705097097350),(1019,17114259626),(1021,8388976669),(1029,238718271061565460),(1031,328791912876417049),(1033,864757654613393461),(1035,1144019866924589109),(1037,105563585749045),(1039,105564659490869),(1055,35738289143853),(1056,53332421566496),(1057,423386197889835030),(1058,436896996973273119),(1059,391858252256043033),(1060,129205368406189),(1061,52594619603403980974112900),(1062,7969822202790015131801),(1063,8707723487088370475148),(1064,531458844581601318),(1065,129205368447149),(1066,2150158270771006118228631549427716),(1067,1947304454500553425822304321011718),(1068,32989040254996),(1069,118761685950660),(1070,135254628515987),(1071,436884902144081945),(1072,1148553160883159135),(1073,1148553160682094782),(1074,270245118056177705),(1075,16040960080),(1076,15089787958356128956422),(1077,387348603703902224),(1078,8707655931444088512657),(1079,9076798002144061595846),(1080,67078128689202),(1081,292766964349378585),(1082,69825498636320),(1083,14430126258),(1084,436884901539946525),(1085,53332622712861),(1086,12349513875),(1087,9076770979996407218326),(1088,2150158270771006118235229424582662),(1089,1004422574141300882),(1090,1144008871808311349),(1091,954858789118541908),(1093,47834460618772),(1094,8302007716801951219848),(1095,12349513891),(1096,140200686010522),(1098,106115691053190),(1099,855784546460819582),(1100,1153061708312879287),(1101,30240126828564),(1102,140203706269879),(1103,12282355885),(1104,68723033743380),(1105,17114480803),(1107,864774695432921112),(1108,1107991623554752662),(1109,14094360754),(1110,1148553157259223190),(1111,572024229395619902),(1113,864791188107345973),(1114,684613119762669589),(1115,7969961814378463568008),(1116,69827377504309),(1117,140200551514246),(1118,436884902009708573),(1119,1008900880973963325),(1120,999917878962176150),(1121,1582191373794443236556237485244420),(1122,14647012061241271173124),(1124,107763146399866),(1125,130856313733286),(1127,119988322837214792702394374),(1128,8389099571),(1129,12752167066),(1130,69825297104947),(1131,531476438915391510),(1132,76773910849008106535305310),(1133,35738288791561),(1134,38084041293690035004227590),(1135,69827377856572),(1136,1744450650320982405170890815881220),(1137,7121267469050499432582),(1138,1148553159809417327),(1139,120409476751517),(1140,311984466277931287501548421126),(1141,12349513892),(1142,106115020128409),(1143,86871888846994),(1144,68725181480980),(1145,562979093835259940),(1146,12953510042),(1147,382838957232390169),(1148,64874877435911),(1149,53331213467656),(1150,135255903486023),(1151,135253219131503),(1152,328785314464317460),(1153,8191327264457341984921),(1154,117111747092643),(1155,4686022500403527557175),(1157,382835108740366361),(1158,1153061708850094270),(1159,382851052867067929),(1160,328785314934104084),(1161,131403183644834),(1162,3578997135614385790996),(1163,436884899660742676),(1164,75319768064036),(1165,91812442480676),(1166,14610298737421724516418),(1168,6510157856),(1169,3579051196402905620505),(1170,292766964148150304),(1171,292763115857453064),(1172,12148162733),(1173,5839167508),(1174,436884902009765917),(1175,7933045805483725889683),(1176,14462598659850004201478),(1177,35738154803232),(1178,53331682893849),(1179,8080529683332478509190),(1180,391847256133091353),(1181,9076766473646993752159),(1182,46733271146516),(1183,46732801245204),(1184,120408536825988),(1185,90168342781972),(1186,53331213451272),(1187,436889300593090585),(1188,981896881704902803),(1189,562980193548214308),(1190,8255086612),(1191,382835107532316680),(1192,118761551593651),(1193,7969952814327645249700),(1194,436889300727308305),(1195,531454996156563478),(1196,1144019870683160640),(1197,1482916),(1198,15053020595190753755202),(1199,7121267466302190198918),(1200,46733271146525),(1201,140754602934462),(1202,68725181423636),(1203,8265096224152097104026),(1204,17114480818),(1205,247711724743057416),(1206,391843405828882440),(1208,60480387670055),(1209,112711754424490),(1210,572025880072405054),(1211,531478088451285062),(1212,77378373727311667429376134),(1213,4990007617582793217391287194861591),(1214,68723503702036),(1215,9076798002144061571095),(1216,8523849788),(1217,1053965472738410592),(1218,68723033874473),(1219,59380138057776),(1220,15772418260),(1221,3286111874179291240596150509764612),(1222,531472590490353686),(1223,8255086660),(1224,68725181546556),(1225,8389099565),(1226,8389042221),(1227,140203572158634),(1228,2535571098588731946571302363709446),(1229,270246217769132073),(1230,1108005919353659590),(1231,9445602261633181343881),(1232,116561185874073),(1233,680108421227929685),(1234,9076798002144061104275),(1235,117659959255191),(1236,5839167556),(1237,1153061705292841120),(1238,68725181423645),(1239,571992890495377446),(1240,869290396399935622),(1241,779210707002671249),(1243,97318457409695),(1244,59378996977705),(1245,46734143291397),(1246,130307162063060),(1247,15905824890),(1248,1582191373794258791633498526580740),(1249,1053962173263740972),(1250,14966071328),(1251,60479649423377),(1252,311984466314865308045613858822),(1253,12148162597),(1254,7010559980262168699034),(1255,631420150498008126055739801686),(1256,7969885235041178214486),(1257,972865490711134217),(1258,262472608100405034160608231430),(1259,815249948643721340),(1260,35738289143849),(1261,1053962173263904832),(1262,1053962173263806516),(1263,5704417299),(1264,328789163828871193),(1265,436871705521192977),(1266,2576128492272046993798200480104454),(1267,1582186419313723367543556622385158),(1268,91811972677640),(1269,23576710133412747406344198),(1270,109414628065353),(1271,21103685173510305193048165337413173254),(1272,2576128492272047016320048250077190),(1273,16039903280),(1274,101167352160420),(1275,46734747344921),(1276,436884902143926297),(1277,1053962173263822902),(1278,6789226077365947670536),(1279,119688341966159519812812806),(1280,1677885447),(1281,4989943235028162873250335076589576),(1282,7969700589106730508421),(1283,534845411710812246808873451653),(1285,101167217918125),(1286,35738154770464),(1287,6107602964),(1288,4685909895567288705056),(1289,436884902009765913),(1290,436884902009708569),(1291,128657491853352),(1292,101167217877125),(1293,119311239938145),(1294,21103969149527676949783973099494047750),(1295,69827176611919),(1296,88858040206233278605443080),(1297,1947304459941199242945950717706246),(1298,572024230804463647),(1299,1724197948860421944642633392504836),(1300,172883050476391152192986127965931071324166),(1301,292768063391211537),(1302,35738288988192),(1303,20771013044145257318815126102156230662),(1304,105784551419031454325391380),(1305,237713202667162534831030665222),(1306,97927050109372129180254212),(1307,310774765319299077),(1308,1053962173935091798),(1309,6510207008),(1310,9076599814069012185220),(1311,53331616079897),(1312,1787970838340345860),(1313,184665178586120197),(1314,46734680629268),(1315,647216),(1316,292756517445337105),(1317,105565264314520),(1318,12953510069),(1319,1837537924649664558),(1320,2147688455),(1321,328785315336847385),(1322,26391030841349),(1323,7099155350883293563325179190558745),(1324,172876403707595627457809703618777637322758),(1325,283744370790965268),(1326,106115154485412),(1327,35665341036674993155678229),(1328,118479416146543790589607942),(1329,105564659392553),(1330,819754096349077556),(1331,1153027620230922289),(1332,544987237797502998),(1333,184663529318678545),(1334,128657491853436),(1335,1765480330611736622),(1337,26391030816776),(1338,7231902889800170012805),(1339,980472087565787576298069237766),(1340,10967185769380489306516867143272808452),(1341,68172472590345),(1342,19607695129203419520865495694713159684),(1343,8052280037359399938320097612021766),(1344,815242252062326824),(1345,495449290224181289),(1346,425883413369146834369548369936),(1347,97926127677573607591190548),(1348,100063477383175),(1349,97925795618181276546441241),(1350,696387),(1351,6510215247),(1352,794703),(1353,8389607501),(1354,572024230805069886),(1355,30239724216328),(1356,328801260268757017),(1357,436879402505281544),(1358,292766964349345809),(1359,292766963879583761),(1360,554629177676250378731163729936),(1361,628911625031406149845175746576),(1362,4686022498755132506159),(1363,6107603012),(1366,12349513861),(1367,6789217068524404834328),(1369,571992890830872617),(1370,4501537032622934777875),(1371,386269332112014665571836854288),(1372,7969822190145161535621),(1373,23576045938032255156076560),(1374,609123930094064865852847890468),(1375,328785314866995220),(1376,61026049794084),(1377,6509813783),(1378,864791196161310872),(1379,8707732492637753811089),(1381,572010484829167641),(1382,53331682861073),(1383,6509764625),(1384,292766963879616537),(1385,6678496064539347533868),(1386,12349513772),(1387,68727664451629),(1388,2150145891370502493887248864509958),(1389,572024230268117079),(1390,9445881518899972260015),(1391,14499438109751106387972),(1392,572022031244574771),(1393,963870387829194903),(1394,12064648055249806393410),(1395,495436095950290953),(1396,571992890495377430),(1397,128654404575399),(1399,436884902144081951),(1400,436884902009823263),(1401,7969952807730374017158),(1402,1058441031262027910),(1403,55617266225308495102943257),(1404,436865108451442708),(1405,53331213426717),(1406,328787514561429529),(1407,572017632325853267),(1408,60479649685552),(1409,11990680904179520684036),(1410,3578997142212260896793),(1411,531476438915112982),(1412,423386197889835033),(1414,2576170576490284032236265043787782),(1415,69823350824992),(1416,531476438915391558),(1417,238717171549937672),(1418,2576106206328398073581628278833158),(1419,1067482317055213722),(1420,53332622778400),(1421,9076653868811560444054),(1422,104465886896278),(1423,562985691710357549),(1424,10256632915856673923093),(1425,7859200273597773004828),(1426,53332622417945),(1427,314470320990737138909272211462),(1428,8389484604),(1429,130681389986233323972004288337761808809990),(1430,21103644591356310488466182758950109190),(1431,20936923122511850815386239543933992966),(1432,562996686692458521),(1433,106179065827373837923690248959914928029700),(1434,982962172559717876276528357382),(1435,2150175607069896720337866078683142),(1436,972878685320454153),(1437,1004420376862843026),(1438,436884902009708561),(1439,144295842289536806560234485344763241545734),(1440,144295842289536806560234485352461299482630),(1441,35665710034617308832768041),(1442,8389353532),(1443,17614096561584326929975633642000613382),(1444,973056536625205464232729034756),(1445,118780098020886115820675078),(1446,973046562987099060803037364230),(1447,531472589483565078),(1448,1582191373794627758042918418432004),(1449,53332622712857),(1450,292170473846228521325665894420),(1451,1582191373794258791636246970105860),(1452,3209981194294838632456),(1453,391847256133115929),(1454,68726657876013),(1455,7247896585),(1456,436889300257472543),(1457,1108004270019068039),(1458,270245118056046611),(1459,46733606690845),(1460,140754602696879),(1461,4353868500592927252549),(1462,436893148413927445),(1463,68726724984883),(1464,68723033743385),(1466,6510329929),(1467,69825498669088),(1468,68726725189652),(1469,47834460495901),(1470,32989040255012),(1472,106115020243097),(1473,106115020038291),(1474,105557210341405),(1475,954846687443263509),(1476,77078097798420453116215344),(1478,17248551009),(1479,68727664549941),(1480,1076413642154975273),(1481,7951019038277249810684646955024390),(1482,69827377766487),(1483,720662262378012805),(1484,53331213131801),(1485,9076779986645838872722),(1486,572025880072536158),(1487,628947897159989213746773057686),(1488,864790094702682136),(1489,572010484829044798),(1490,53331213426705),(1491,968371786755547283),(1492,9076798002144061472947),(1493,1107991623554752678),(1495,855781796339744914),(1496,135254360367287),(1497,36225682096807535594837934640947404933),(1499,562996687028002841),(1500,1144042962843959422),(1501,972878684850667652),(1502,3579060193705750372372),(1503,129204563058842),(1504,1582191373794627758048966672064521),(1505,9371675658906151977086),(1506,12148048019),(1508,382836208453320729),(1509,74356059205296692592320662),(1510,119988322805682997972582406),(1511,129204965777545),(1512,130307900031154),(1513,120409275383965),(1514,792729753295814796),(1515,1053959423008153654),(1516,129205569732783),(1517,184665178586136593),(1518,436871705521209361),(1519,572024230804963375),(1520,12148162723),(1521,15771918490),(1522,106114617524378),(1523,140200686010538),(1524,15090098717725802151940),(1526,163424407381511107640194809860),(1527,572022031177752667),(1528,2576140875299623229395549680771078),(1529,2555858464787801225028059822866436),(1530,5704458259),(1531,46734747541529),(1532,982944340682463587316646780934),(1533,1507509),(1534,123151745294385),(1535,98960409002033),(1536,118780097962339320396300292),(1537,572025879401078837),(1538,6420192104062886551686),(1539,7822284247108902453301),(1540,13154230309),(1541,144294678971646624732516993322805295824902),(1542,4353679326865300561939),(1543,35738154885167),(1545,69827377405981),(1546,801735852501975181),(1547,1012664271464551554390421651462),(1548,3578961117263801163801),(1549,1482925),(1550,25994598652619354292748296),(1551,8634058123374821933128),(1553,100617462104217),(1554,12282405017),(1555,270245117720600596),(1556,100617461989529),(1557,69827377340445),(1558,130306759041144),(1560,17614096554156082120614530692296097798),(1561,436884902143926301),(1562,382838957232504851),(1563,382851052397142045),(1564,562985690300915737),(1565,238718271061565469),(1566,12953493657),(1567,869290396399902854),(1568,8633945519092231610522),(1570,1108003718786637977),(1573,129756667682949),(1574,554661217051602066314928128133)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2373421,get4 s2373421 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2373421 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1744224848d1051 0x149a224c14b05d2 0x1f8c4c0883b8746 0x1e6c260879d09fe) (w 0x52c22487a50f46 0x27fc15683ac8297 0x2bec3ca44498c36 0x224e0e189249113)) (q (w 0x1d3a452cbf905ed 0x22f645e88b19302 0x22f4463c9810ed9 0x2e9415688e8917b) (w 0x149c49683ab032a 0x1dbc40387510386 0x206c45e870d103a 0x23361ac8980917b))) (q (q (w 0x22f43d287a30e6e 0x2b920a5c30b0296 0x176c2ee83ed084e 0x22bc5d189a90a4a) (w 0x263437e48bd89fe 0x1f92484c043008e 0x27aa48fc3cd1746 0x13fc588492d887a)) (q (w 0x46c06c82f892df 0xdc457740d99642 0x1e7c1a98834936b 0x28261b889d893d7) (w 0x8c41f786890cc5 0x29cc12384010463 0x215c15f805f017a 0x20045068ab31412)))) (q (q (q (w 0x20441858139092a 0x131c0b687690e02 0x25843a546898902 0x20dc3cf89eb0d12) (w 0x1744174848c8d13 0x258616d8b64891b 0x186a452cbcd1149 0x27fa4f5c1af037e)) (q (w 0x27ac1d783ab057e 0x1a2424688229413 0x2f34121414b8296 0x16c4143828d08d2) (w 0x25742c085530be2 0xfec02c83db118a 0x2f7c27e85230802 0xfbc3e885d50bc2))) (q (q (w 0x194c32a86850c66 0x1f1424a81cd0ca2 0x1f42246c7bf0dc2 0x1234281818912ea) (w 0x1f0c3e98481098e 0x8c4123448d8f9a 0x2ec02f895514e6 0x1f0c24a848d0112)) (q (w 0x12043e6830b098e 0x1f0c0b689210272 0x52c3ac878f0f9a 0x1f4c11a87ca8463) (w 0x1f243e184c10f9a 0x1e3c40d814b0462 0x26043e842318296 0x52e0a582310fa6))))) (q (q (q (q (w 0x18e2118c57b1601 0xbe417b82110412 0x149a246c5af08da 0x34c31c45538362) (w 0x1a2611286e68ca7 0x29a20a5cc250295 0xd642f24a7189fe 0x6bc0df88689553)) (q (w 0x2d145ae892512ba 0x8743444aab86b2 0x2ac632289fe8d13 0x4c0b289b30155) (w 0x2b261608b149367 0x2b9602180470945 0x215a449c3551125 0xdc41248aed816a))) (q (q (w 0x12a410689251566 0x1e0a577c34f0566 0x7540c24a7194e2 0x2d7459f89249617) (w 0x1f9427f849c962b 0x25d2590c3cd079e 0x2f44f34b3f9076 0x149c2928a2516cb)) (q (w 0x9542b04b7397be 0x2cfe59f898096ff 0x20ba0eac1d51809 0x2e8e3ce8b8b9172) (w 0x249259fc4ff167d 0xd441d54bad869e 0x274e0d589d2976b 0xacc1068bad0482)))) (q (q (q (w 0x2eb44e982488483 0x24924e9c2b3041a 0x13fc24f4bc786aa 0x564063819897d7) (w 0x174c095815b018f 0x2fe61a78c268333 0x2292504cab31411 0xd4450488a592c2)) (q (w 0x2c2e0b18b0a9413 0x30160408a050156 0x9dc3858c118e7e 0xba42e185a106a6) (w 0x1e2413b8c109843 0x260417485c30e16 0x4c461082411823 0xba40a585d30256))) (q (q (w 0x2c6024b8b9716 0x170c2d082770d8e 0x4c43d1898105d2 0x2e2c3ce85d10256) (w 0x11cc2dc4b8b8296 0x9061a78240980b 0x22c639b881b1161 0x26043c44b8b9716)) (q (w 0x21940858b06985f 0x13fc2d08c2f0482 0x38c3ed89668483 0xd4c610870b02ca) (w 0x2b434747db85d2 0x1c2c06c86470c66 0x25bc45c88d7087a 0x13fc572830b0272)))))) (q (q (q (q (q (w 0x1f6c4da8ab30b4e 0x1f1c6108c1081b3 0x22ba06cc25f01b2 0x127c2d5848d1076) (w 0x90406c810b14d2 0x2c8427f8ae505d2 0x36609c85d1092a 0x52c06c8b3f0f45)) (q (w 0x282206cc8b11716 0x90640486f90fc2 0x2822246c5d11761 0x123440686fd0fca) (w 0x21d44448b670482 0x36661280d90386 0x9063b683271301 0xfce23283f31351))) (q (q (w 0x36661280d90481 0x364246c7930f41 0x137e26f847e81b3 0x66619782e10331) (w 0xf5a06ccc2501b1 0x4ac25b847b140e 0x13e427f82770f96 0x304c5b9881b103e)) (q (w 0x4e43e885d51302 0x1b8c37087c50296 0x309406c878f0ba2 0x1e7c45c883481b3) (w 0x36661280d90f9a 0x201225bc04902b5 0x1f0429347939172 0x56e091815a8f83)))) (q (q (q (w 0x12123e3c22314e9 0x55c1ec81ab0f82 0x9dc35e47c18f8e 0x17443c587c10fb7) (w 0x1a434747c18256 0x1e2c3e087db0e1e 0x4ac3e9876f13a6 0x4c62e888370262)) (q (w 0x153412682530b19 0xbac119821b0406 0x6ac490424d8ba2 0x93435e812302ae) (w 0x1e2c4d483d90f8e 0xacc1a7861e84a7 0xc2c40383f104a6 0x2d9c3a8881d0e1a))) (q (q (w 0x1c3c34742539062 0x1a44d986bc8c3f 0x187c04e809b03be 0x2d9c3a8878b049a) (w 0x1f4c1f889270fa6 0x1d44098825300a2 0x20dc3b7814b16ce 0x1e9204ec0d90fa6)) (q (w 0x20a406c809d184a 0x135c28e409d81b2 0x81417487628263 0x23442f382f70ac6) (w 0x2742e88817107a 0x309406c87a501b2 0x8741dd86ea813b 0x52e18380d9844a))))) (q (q (q (q (w 0x9361b3836d05c6 0x38a129c47b03b5 0x1baa071c47b173e 0x1a2418341db83b6) (w 0x1a2611286ea8c3f 0x1eea3b1c2251501 0x11ec37547c19302 0xc1c112821d03b6)) (q (w 0x232a0edc14f0f6a 0x15ec2dc8229094a 0x173c46a85f5062a 0x232c02683d6894b) (w 0x38e2e780e3097a 0x17542dc847b0e7d 0x38c12983d48fb7 0x13e43ed85f10af6))) (q (q (w 0x38e0a785cf094a 0x12963c18357105d 0xc1c112821d01c6 0xacc61740e39252) (w 0x76c07189290752 0xb8c04e8335013a 0x28f20edc09d066a 0x1b7c1838225043a)) (q (w 0x94c2e782e306da 0x76c1b687b505c6 0x76e04e8335029e 0x247c4b7843d1179) (w 0x45c5ab47db892a 0x612418c315062e 0x131a444c165182a 0x76e0ed88b1892a)))) (q (q (q (w 0xdb419a80e3118d 0xb8c0ed809d0eae 0x38e458809d066a 0x53c17182530c3d) (w 0x27419a80e3098e 0x76e17185b881c7 0x2c7a458c0bd10ad 0x222400e48bd8566)) (q (w 0x231e45c87ba9113 0x18fc08249278f1a 0xf1447f49678c2e 0x28b42298a830356) (w 0xbc412943c58b9e 0x214411483c492df 0x2a4c59343c58f26 0x13f428187938baa))) (q (q (w 0x17544ba85f1174a 0x1b643c887950f46 0x131c07183c5136b 0x17ca1e2c09d124e) (w 0x11341d68b0d0a46 0x21ac1ff83fb047a 0x2d0a11ecba51586 0x25544f349d386a6)) (q (w 0x27c4465852b07d6 0x17c456185510af6 0x1f442ea85e112ea 0x1f140b684c70f86) (w 0x8a43ee86e10f7e 0x1e9c3c78851045e 0xf1604e8139078a 0x241a4f8c35715a9))))))) (q (q (q (q (q (q (w 0x4941294a078baa 0x38c5fd83c484a7 0x2741b688c6878b 0x29d65fd878c918f) (w 0x2741e2836d118e 0xbc412943c581c6 0x231e2a587ce84a7 0x2a062938b650a49)) (q (w 0xf144638bfb0f1d 0x87c35a43c581c6 0x1d4c184825304ee 0x22e44c0875506ae) (w 0xf143ac84c70eda 0x2b543cf43c581c6 0x38c41a88bd13a6 0x2743db876906da))) (q (q (w 0x72071c3c50f9a 0xc2418182e5044a 0x22cc4c043c590fa 0x2c1e3c688c78f76) (w 0x130441789d30f39 0x20645644b3f86da 0x241c2ea891f1687 0xdb416b88f909fe)) (q (w 0x241c3f18838920f 0x241e59f836d0982 0x241c3d08a070f45 0x241e5838b3f09fe) (w 0x52a344c21d0d11 0x1eec3f182e306ce 0x1e0a0a5c4c10f6a 0x130441788bd1836)))) (q (q (q (w 0x1f8c5a14b0786da 0x13fc1b6891f15ca 0x241c0a58b07123f 0x13fc503414b8982) (w 0x1dac3b3876d120f 0x2740a58a078eae 0x2dca0a5c0e30982 0x13fc0b686e10baa)) (q (w 0x1f2c3e881390f8a 0x38c260814b160f 0xb8c10f888881c7 0xf140a8895b04ee) (w 0x22f44e987850f3e 0x1da43e6836d106a 0x38e04e80e30f6e 0xc4a0a5c36d1865))) (q (q (w 0x1e4a0a8c043008a 0x13f42818741174a 0xf162ea89750be2 0x1b3439e874f06da) (w 0xd643e048898e72 0x30cc1b687c18f76 0x2226071809d1112 0x1d4a59fc1b7182d)) (q (w 0xeac1aa8b439836 0x1d5c1b68b670eaa 0x222439981c30eca 0x2f325b2c0e3013a) (w 0x40449f848708d2 0x2e2e60d878e96e7 0x1f446158c130eea 0x2d960718b650e76))))) (q (q (q (q (w 0x2e7e15983550751 0x2ec615f81bf0759 0x30463a588cd1069 0x2d965b287cd01c6) (w 0x1cf43a4836d1591 0x1ce439986cd0e86 0x1d9c27f887a982b 0x38c04e8c151112)) (q (w 0x1f0a444cb650982 0x130444487cb046a 0x30443e6488996ca 0x249a071c0e31112) (w 0x16d45d44889813a 0x94c3448306924f 0x222404e87b505c6 0x2b22344c09d0e72))) (q (q (w 0x2d963d787a90dba 0xc1c5b2836701b1 0x1ce4344888905c6 0x28b206cc09d0eae) (w 0x2ba408581590356 0xcd41b689b506da 0x90406c809d01c6 0x222610f83068d13)) (q (w 0x89439f88bd0d65 0xb8c60d8307043a 0x1924dac36d04a6 0xc5a5b2c24714aa) (w 0x25fe16a85b712fe 0x2ea634489b501b1 0x304610e82250df5 0x256c13b821f0df5)))) (q (q (q (w 0x257260ac3570f0e 0x149c2428427167e 0x177418a828f0a4a 0x23542fa85ab0bb6) (w 0x25fa60bc36d0be6 0x1d8c183897f8b6a 0x38c60b84f904a6 0x1b443ad876106da)) (q (w 0x26041ab8b42982f 0x2ea460b87649687 0x1f6a5d4c68901b2 0x25d441783f387e6) (w 0x22f43c147db86da 0x306c3ed84ff105e 0x1f8c41347db86da 0x3641b687db1042))) (q (q (w 0xfca344cba90d12 0x1a243b2876709fe 0xfce06c836d1752 0x1b3439e83c50e9d) (w 0x36606c836d07e6 0x3640a5809d0f81 0xf1657083148297 0x140c51482850512)) (q (w 0xeb443d8b770a56 0x1d6c368875706da 0x27406c81c30296 0x8bc5618a8081b3) (w 0x1f1446a8315062e 0x494460414b8dc2 0x187c3c7412588f6 0x25fc092881307e7)))))) (q (q (q (q (q (w 0x52c27c84ff0f96 0x1f2404e87a70272 0xb8c30f414b8f9e 0x494409878f0d13) (w 0x2a0427c84ff0f96 0x1f2437087c50272 0x52c1b983750f9e 0x2743d380e30eb2)) (q (w 0x8bc5a3414b81b2 0xc540e081b1090a 0x14942d585db0bba 0x1f062f988d50a4e) (w 0x26943e88c1307e5 0x13fc3e5897f0b9e 0x1efc3e287c109f2 0x1f2404e87a70dc2))) (q (q (w 0x17842c78b9c87e7 0x1f0629287d10baa 0x58429580b302ed 0x192430d84690382) (w 0x2ce0808b73090e 0x1e3c2e789a50d11 0x13f427f87cb0166 0xdd41b987c109f2)) (q (w 0x1d643e4814b07e6 0x1f143df86e10f4e 0x366071809d01b2 0x620a5c9d50b39) (w 0xfce1788165177e 0x274a329c22d0ca5 0xbc442e468986da 0x1f6e2d085e48f83)))) (q (q (q (w 0x277a0cfc19f02d5 0x2c342f8481381de 0x8bc11e49a5964e 0x20644028ae9135e) (w 0x274c1b687f10e12 0x231c1b6849307b2 0x38c1208473092a 0x8f604e82f301b2)) (q (w 0x1c2440c8ac9105d 0x231c1b688b90fe2 0x8f604e823d140e 0xb8c183821f083d) (w 0x1dcc5eb827704a6 0x1b7c1ac83570e72 0x9063dd878d1302 0x1f6c12982770d8d))) (q (q (w 0x1e8c2ea84730772 0x306c39a47db8e6e 0x1d3c4c088c786ae 0x20123edc7db136a) (w 0x1f6c0e188cd1242 0x8f4071809d0482 0x2d0c3aa424181b2 0x8f4120876d0fb7)) (q (w 0x1ce412687e28483 0x1ed43c685d51552 0x241c3ce424d8f76 0xd5c4c049078f46) (w 0x20bc60d8783135f 0x9361268907123e 0x70c483c3590755 0x20b41b687e2923f))))) (q (q (q (q (w 0x281c12687b91072 0x8f604e823d0482 0xd2a120c2ef0b71 0x21c20cfc345033e) (w 0x9fa126c7f10baa 0x1b9a438c0810076 0x21c24dac25304ee 0x17843bc89b50ac6)) (q (w 0x179427684e5103e 0x175423987d10926 0x25fc30f48718fa2 0x4964ba84f9024a) (w 0xec12a82591095 0x94c1718307068a 0x13944ed812506ce 0x21c43c7849309da))) (q (q (w 0x1f4437187a708e6 0x8f406c80e3160e 0x2754292403b813a 0x14f629e8492824b) (w 0xd2c0ff821f0839 0x1dd4171895b174e 0x13cc4c084db06c2 0x1b8c2398493085e)) (q (w 0x1cec3e88c130f1e 0x220423584d489e7 0x15440e0816f0852 0x2f7c293852506ea) (w 0x260434887e315b6 0x175427987cb09fe 0x38c01d873b0fa2 0x1b843df87c501b2)))) (q (q (q (w 0xee11e809d0f4e 0x1e1206cc97b0fb9 0x1e7c1b688bd1836 0x1edc3b488350d12) (w 0xee01d87cd013a 0x17d2071c34f10c9 0x14aa0b7c441087e 0x72c1d681c1817e)) (q (w 0x14ac1448a28847b 0x140c0ce44f3875a 0x2ec14281fc833b 0x7f61d483ab10a2) (w 0x24c40e582b9075d 0x2d5a15cc20b0c1e 0x2ab435e468980be 0x704498484b911e))) (q (q (w 0x1a8c5a08369074a 0x175c2ec842b03fa 0x264457885e70206 0x30d449e8b7d0bca) (w 0x1fd4386881705ae 0x21c63e9883d103a 0xda42ec842b1629 0x17944c88af10bce)) (q (w 0x1e924bdc357117a 0x1dbc4bd878b1836 0x21c440e87f50e1a 0x1ef441b883d1052) (w 0x21c601d87d3013a 0x175c2ec856b0d45 0xda42f285e71262 0x1c3459e89d315e2)))))))) (q (q (q (q (q (q (q (w 0x25ee41b881d0fea 0xa43ee80d303f9 0x2d746058b4083fb 0x25ec3b7497f95e2) (w 0x2743de883d102e 0xfca4bdc03b0fa6 0x124c21789b589ca 0x11dc0b287eb029e)) (q (w 0x256c13b821f0d7a 0xd5c4f887510f16 0xaac4bf4a0786b2 0x306c3c585711682) (w 0x17942f385d70bb2 0x20dc40e87f50e1a 0x1e94503809d0f7a 0x1f4c41e887112f6))) (q (q (w 0x824169409d8076 0x25ee5fb821110e3 0x25fe1b383a11579 0x177427e883b0be5) (w 0x1f84487871c9077 0x17ca503c3cf0796 0xd0a514c5dd09fa 0xbda540cbf5179a)) (q (w 0x13cc2f84abd918a 0x2b2616d8c3489e7 0xbcc150823f064d 0x8fe07d81c90292) (w 0x3ec02d8209144d 0xdbc19380238046 0xd0c179823f06e2 0x5241a987091032)))) (q (q (q (w 0xd4c41a81c901f6 0x1cba11fc09d114e 0x3ec49e4a279172 0x27411f8a27127b) (w 0x8fc3bf85a6847f 0x26942818a10847f 0x51a2d3cb0f075a 0x2b643e145298a52)) (q (w 0x15f44ea852b038e 0x17cc2f885030afe 0x1efc3e284870b56 0x1dfe07d8a0f0dc2) (w 0x149a508c3430e35 0x2842513c5030312 0xa1c51a4a11813a 0x247401688810cfe))) (q (q (w 0x2fbc2458acf144e 0x17842b2856b17e2 0x175437087bf0f8a 0x28443bf87d101f6) (w 0x27438d87cd0f92 0xb142d3423f847e 0x8403345a7875a 0x191408f81470286)) (q (w 0x248427f845913fe 0x2c3c293852b17ea 0x1dfe1b8836d0392 0x17741b2867112b9) (w 0x28343bf4a118bb6 0x18cc33683650392 0x72451d836f06e2 0xd9433486428eff))))) (q (q (q (q (w 0x2fc0a383af023e 0xdc41b6877f0172 0x149c27f852b17ea 0x2e4558477f8392) (w 0x3d40a18149023e 0x149c29584ff0efe 0xdb40e48bf51476 0xb8c1a2477f86e2)) (q (w 0x28d656f8a7c944f 0x17cc12481411299 0x2b8611283069563 0x25fa583c33917f5) (w 0xdb43c682e90ba6 0x7243aa833b145a 0x6742794b0f8e2e 0x2b2c5878ba289e7))) (q (q (w 0x2c3e38b87a31302 0xb8c58ac9290e29 0x26045a1c357164f 0x13f42d34b478e5e) (w 0x17542f085f30ad6 0x27e43b6875b0ec2 0x2c3c5a381c914a2 0x2c522d3c09d047e)) (q (w 0x1c644c082e106ae 0x1dfa4fcc36d0e5e 0x27523bfc1c914a2 0x2ddc2958b478aca) (w 0xdbc1b885e1151a 0x29443bf85d50392 0xeec39f477f8392 0xd9c5258225043a)))) (q (q (q (w 0x7241d783550e9e 0x1db25cec9af0566 0x27e43bf8b9d135e 0x27411f8b0f0b4e) (w 0x13f454684f28b4f 0x3e452144f38be6 0xe7c24085a68eff 0x8144ad45a78bd2)) (q (w 0x2d1a2d3c5a713f3 0x13cc3c886d906de 0x1a440ce883b0a56 0x72436c85d51302) (w 0x120411f85a70e2e 0x13ce1cf85e9013a 0x1e8a41dc02d0915 0x120411f84f30b4e))) (q (q (w 0x2602279c5e9073e 0x1e7c60d8835117e 0x17a41cf8481047e 0x714498423f89e6) (w 0x87c10c86b489e7 0x11a40b042198ea6 0xfac25044d389a6 0x13ac00845a78a9a)) (q (w 0x2c3e0c381fc9487 0x2d1e27184eb07e5 0x1a6602d80610d31 0x2a7c3178a5911ed) (w 0x2e765e98a6c94b3 0x91a5d1c061048d 0x1a625d3c041008a 0x29160208141148a)))))) (q (q (q (q (q (w 0x2cae4288b2b0fb9 0x29da510ca731441 0x2d1c3754a778366 0x1dcc13b895b043e) (w 0x87c4ad4ba98e72 0x256c5a3821897af 0x33a10cc7330ea6 0x4460f4bf180d2)) (q (w 0x29dc2234c0b8032 0x18ba60bc8c51666 0x6cc2794c1f85ae 0x15dc2ba89dc89e7) (w 0x1b1c4a0885c9843 0xcbc58a485d8db6 0x277258ac2e113e2 0x306c3c34c3389d6))) (q (q (w 0x25fa621c7a1186b 0x174419789f5040a 0x104576497f85c2 0x2bb658a8ba893eb) (w 0x214c1748bd31865 0x1dc439b878d162b 0xd9c1b6898115da 0x2bb64d785d51552)) (q (w 0x138c2758b7f13b9 0x8144ad87710e6e 0x27d434882490ac6 0xeb42bd857f144a) (w 0x2aa44d78aed0be2 0x8fc29082c1143e 0x30943ab4aa98baa 0x23344d7821895db)))) (q (q (q (w 0x2aa611f8aa90eaa 0x310a5bfc9af1885 0x119c3c94ba9917a 0x19fc5458a8d090a) (w 0x18434c84490b3a 0x175454982c100b6 0x92453982168893 0x29443bf8449048e)) (q (w 0xdbc1b889810746 0x85e4d782c106da 0x283c0a08a731695 0x6cc16084f30f26) (w 0x2a345d3857f038a 0x287c10b8a2d0be2 0x175411f85210582 0x24b210bc7db1552))) (q (q (w 0x263405a85ed15ce 0x8a4417824714d2 0xc8c1d7810b0256 0xcbc2e8897f064a) (w 0xdbc1b887bb05c6 0xb04384836706da 0x10b427a44499072 0x130c2858535099a)) (q (w 0x24ac434882f0d5a 0x12040b681731762 0x6ac40c87090a42 0x100c40244f589f2) (w 0x158c102854107b2 0x22c44fa859f0492 0x17cc512857f09ea 0x1c2411f85210be2))))) (q (q (q (q (w 0xeb41d4872f1032 0x61c4fa44f58582 0xc5418b8249045e 0x309418387bb040a) (w 0x16b42d582e3186e 0x11241d483ad09ea 0x181c11f85210e5e 0x1e8c40c85e9073e)) (q (w 0x112610b876d0582 0x288234cc4eb1739 0x2a7c4ff866114f6 0xdbc16088190e12) (w 0x29ec501479386da 0x17443c983a30fb7 0xd9c1b687bb05c6 0x2ac23c9c2c10f46))) (q (q (w 0x5042cf8a3304ce 0x1a4c51a8a21148a 0x29dc334866106ca 0xea411f852109e6) (w 0xeb40e281b30376 0x1fc440c87930582 0x9221b2c76d0e12 0x2534508814104ce)) (q (w 0x16642f8859d0852 0xeb40dd83650afe 0xb0422487930752 0x85c3b687f11032) (w 0x1a62133c8b9042f 0x1484577878910a6 0xd9c3a788190e12 0xd961b687bb05d2)))) (q (q (q (w 0x253c462802305f5 0x29241d189ff0efe 0xdc41b280fb14b2 0x20643f88a0906de) (w 0x8fc27a83658e12 0x8ac30a865086e3 0x22da115c9f5039e 0x61c46b882f0986)) (q (w 0x2cac3dd822b0316 0x90c124805111b6 0x253408180ef05ea 0xeb40d5852106e2) (w 0xd944ec872f0582 0x20643f88a09047e 0x28ca115c76d0e12 0x25342f885f30afe))) (q (q (w 0x8ac07d81b3038a 0x1c241608365075a 0x148410b82670eda 0x17a41cf8607047e) (w 0x8ae2e88322842f 0x1ddc5428a2f1539 0x305a11fcb290daa 0x2c3c5be426785b2)) (q (w 0xd9657483ab10b2 0x12221b8cadf062d 0x23dc2d78267005a 0x2ed2133c0fb05f2) (w 0x6fc1d744498376 0x277a162c2c509eb 0x198630a80ed81da 0x16642ce842908b5))))))) (q (q (q (q (q (q (w 0x1b44160824688b7 0xbe234cc041008a 0x3044475477f85b6 0x22de61287708f27) (w 0x1ec2100c29b0401 0x1724486429b8b92 0x22b62e688ac8f63 0x170a26cc5cd09b1)) (q (w 0x1ac42845c385d2 0x1f7603587dc90a3 0x13da486c5cd086d 0xcbc0ad497f86b2) (w 0x11e023892c82b7 0xc7a496c32f10f9 0xbac58d431f88e6 0x22c621d88b093bf))) (q (q (w 0x274a176c2ed0639 0x26c5d9431d80d6 0x20c62e388309423 0x362519ca8d16e5) (w 0x10401140d980d6 0x1062df85a68047 0xae20b7c16f1349 0x174c62242b9869e)) (q (w 0x174e1718a0a8b4f 0x28424d2c1031801 0xbd40fe4a11882a 0xae610982b883fb) (w 0xc5a51ac8b10b39 0x6360c7818d11aa 0x63e2bf822f0789 0xf16080835110b1)))) (q (q (q (w 0x61c51285ad062d 0x2966458859e948b 0x2dfa097c12f12dd 0x25be2de883900d6) (w 0x6c51e4217842e 0x38426f4a8b8022 0x2aa61f8854c89bf 0x1e4a558c5f10af6)) (q (w 0x137c0ed479390fa 0x2bbe07a892a95cf 0x56a587c2250609 0xc146088123018e) (w 0xb8410b8825098a 0x13040cc40c78e5a 0x31c01d882500de 0x1cb410b85e9073e))) (q (q (w 0x11dc29e403b8ba2 0x1c1c5798c1100df 0x1ee42e2809d098a 0x20942f4839f0076) (w 0x26d201dc72d042e 0xbcc5d440c789da 0x1dac3dc883906da 0xec396832f02b7)) (q (w 0x66602c86888077 0x13d2344c2171049 0xec24642bf857e 0x12365a789388077) (w 0x233a4dac35310bd 0x2c6e59a8bcd01ce 0x2a7e1a98a9f13fe 0x1232595c3570ee5))))) (q (q (q (q (w 0xd4c58d448d822a 0x1e665e987989637 0xd643c3874d10a6 0x1d3259ac2e906ae) (w 0x21cc01d47998f32 0xeec60848738566 0x21cc3a64b4f860e 0xba441c8b35169e)) (q (w 0x21ce1b38c1b0f0e 0x21cc1ab8a131065 0x20e460d87870566 0x2a7c3d048738076) (w 0x205438287ed10e6 0x21ce01d876b1072 0x15a62b8856912b9 0xbcc62188bd1071))) (q (q (w 0x2cd61ab8c42953f 0xec4da84e91065 0x2a7c3d08a090e9a 0x1c143f688730d12) (w 0xee3b58839102a 0x174a344c3531669 0xec0ad48738672 0x56c18e87a082b7)) (q (w 0x1ee41b688390ed6 0xbc41ea403b8076 0xc7617488aa82b7 0x241a4dac4ff1611) (w 0x19412449078376 0x4c005871e953f 0x2cd61a887a29613 0x23ca5a7c1230d9d)))) (q (q (q (w 0x2dce30a88c50416 0x40c109c21305f9 0x2d0c5d04b7f96e6 0x2cd25a1c39f0e5e) (w 0x20413f4b3586b2 0x287c2ea88189743 0xb044948752943f 0xebc15d83af05c6)) (q (w 0x168c0fc8318974f 0x2ea62b885e68b47 0x263435283cd0d45 0xdac3ae81150a1a) (w 0x157c5754bb1842e 0x9ac01380749767 0xeec5cd402784da 0x1e64419407597a6))) (q (q (w 0x1e1c136c25505c6 0x2ee23ccc2e3068a 0x1d4412a8bd309d6 0x1e625cdc8370f16) (w 0x2e9c0dd89930392 0x13ac4e7479986ce 0x144c300855f139f 0x1bf44404bb58b96)) (q (w 0x58c5da46fd8fca 0x1bf45e98347068a 0x2ea45508ab71546 0xc2c1b48b4516ba) (w 0x6ec1718367042e 0x2e9c0e481c50366 0x1f96275801a8dfb 0x144c300855f1226)))))) (q (q (q (q (q (w 0xb8c5e9834504be 0x262412e4aa18b96 0x18ac2b680269547 0x2d745d4802792ba) (w 0x2a843f4862b968a 0xb8c1b383450496 0x227429785fa9543 0x2ade2e689df1226)) (q (w 0x2a843da882b01ba 0xd141a3825f0272 0x18aa415c2e306ce 0x7140dd882b0e7a) (w 0x1bf45d383a50392 0xb8c1b383450496 0x1bf43fa862a8dfb 0xd9c10b83450496))) (q (q (w 0xe940e281bb05c6 0x1ea4013462b974e 0x2adc5d48b5d168a 0x125406e834504be) (w 0x1bf617183470272 0x1edc2e689df1545 0xd1412f84810dfa 0x1254171834701ba)) (q (w 0x7240e281bb0272 0x1bf43fa80268dfb 0x2d140e281bb042e 0xa0c1458ba916ba) (w 0x2d745d48bb111d2 0x12542df8909168a 0x6cc1b382170c56 0x2e9c1d281c9038a)))) (q (q (q (w 0x1abc11f40278f32 0x6cc1718929168a 0x8fe0138ba706d2 0x2f4c1dd8a430cf1) (w 0x1b34380827504aa 0xa2e17183450daa 0x1fc166806d019d 0x244c4e1800f08ba)) (q (w 0x225c30080ab0abe 0x1e0c3b985cb0a26 0x3e0b182e30f0a 0x26f462680c910d9) (w 0x306c007406d843e 0xb8c1a2834717a6 0x2cbc030845a80ff 0x1a8c399869b059b))) (q (q (w 0x1cf45a28b290d5e 0x7141cf813900fe 0x6ec0e482170516 0x2adc3b9407f8356) (w 0x117617183450f0a 0x125406e82e31252 0x23a4141829100fe 0x6cc09c823f0516)) (q (w 0x9c1a383a5038a 0x85c5d381bb0392 0xd145cd82e306ce 0x2e9c0dd81c9004e) (w 0x9e1718367042e 0x2d2c0a480570ef5 0x2b430d89310c2a 0x244c00a81f30156))))) (q (q (q (q (w 0x172c2898601053e 0x294445f87770f06 0x7410f8ac480ff 0x1fc13a8255139e) (w 0xd141ab839f01b6 0x2f4c09c830b02be 0xb8c1a381630776 0xd5c57086b280ff)) (q (w 0x1854056861a847f 0x8fc0f98257013e 0x1ddc06d814301f2 0x57c1a283570daa) (w 0x4541dd82e3068e 0xd9c1368344813f 0x17642d8426d85c6 0x185456f850d0b46))) (q (q (w 0x18cc30d89310d52 0x2ac27584228517 0xf3407c828b015a 0x36c48484a10286) (w 0xd6410b826d14d2 0xd1c0b18bd302be 0x171c08a8465092a 0x1fc04f824f04aa)) (q (w 0xd141d1836906d6 0x36e1718367004e 0x1c0c00e806d0155 0x27c13a824f01b6) (w 0xd141d1848100fe 0xeec5e9836b06d2 0xd9c013834702c6 0x540ec406d85c6)))) (q (q (q (w 0x144c300829f1226 0x1fe45f87830b96 0x8fc00a82570155 0xeec1a288bf03ce) (w 0x24a4171834702c6 0x9c171836700da 0x1b60138359118e 0x3c289829f1139)) (q (w 0xd1c1cf807f0f06 0x1dcc1718bd3068a 0x125406e845c801f 0x24a41718347001e) (w 0xb8c1ab82170272 0x3c4948784801f 0x1d02007c2e306ae 0xb8c3998a0300c2))) (q (q (w 0x1b400787390b9a 0x9c1ac83a30742 0x85c1a28b9b06ce 0xd5c1ac82e306ce) (w 0x18242fd400f804e 0x18242fe406d9226 0x149c04fc4f900ff 0xd9c29083a3073e)) (q (w 0x36e2e48027001e 0x85c06d8921100d 0x3e00780270746 0xc0a013c25b0fc9) (w 0x137444140db8672 0x79e2df8b1083b3 0x8fe15d856d0b35 0x157c13a8a430d55))))))))) (q (q (q (q (q (q (q (q (w 0xb8c5e983bb068a 0xd6407a817884af 0x234c3a1815f0376 0x180411f8a8504ae) (w 0x22c220843b0a26 0x102420280950126 0x79c40685cb0816 0x85c40e843d087e)) (q (w 0x24e51f88108117 0x205400783670116 0x2a74440400f801e 0x1abc5a28b29145e) (w 0x25604f8b528117 0x27e21e8b111019 0x1e820afcc2d0f0d 0x307c3d0417986a6))) (q (q (w 0x3c0bc87b9001e 0x1b643c8808a83cf 0xda41b58c1f0f2e 0x2cc43c6408b801e) (w 0xa02045c00f0116 0x88c13f824f05a2 0x297c543423f8102 0x24c419386810c1e)) (q (w 0x2fd411f80ad10d2 0x18042bd85990ac6 0x1b643cb839f0a26 0x1b1c2e0801f0f22) (w 0x1cdc2d082770776 0x17fa11fc35306b2 0x3a4300828b0af6 0x29a40a1814709f2)))) (q (q (q (w 0x8fc3ce8465022a 0x1b643cb82171526 0x14842e0801f0f22 0x168413b83bb0d8e) (w 0x8fe1a983590e6e 0x95e28988e50b31 0x2ec427c84271711 0x95c3ce811514d2)) (q (w 0x175c2ec85df090a 0xe8c1d0823f0b56 0x17041b583690f2e 0xd9c0f3878d0a42) (w 0x79e0458353001e 0x2f4c1a282551485 0xeec36381e70b6a 0x1cdc2d0827706ce))) (q (q (w 0x3c045835306b2 0x13e42e4807e83cf 0xd4c0f3879f0a4e 0xd9c1cf808b0746) (w 0x3c3d0407f801e 0x79e0078bfe8117 0x85c04482cd0ea9 0x1a8c34d86d90616)) (q (w 0x1e5c3c886af1652 0x1a8c279800f168a 0xebc5a28b290d5e 0x144c300857b03ce) (w 0x1fc2e683670f3a 0x1e4436c87970a42 0x65453441e7801e 0xcec456423f8322))))) (q (q (q (q (w 0x143453482578216 0x1abc35186a5047e 0x4e40f38b451652 0x148403f8217073e) (w 0x22c00787910f2e 0x168458a87368117 0xd9c04581e786b2 0x296a045c07f001e)) (q (w 0x10fc04f423f8312 0x22e5db808a813f 0x17341b3839f0129 0x3c045879f00fe) (w 0x205c4be407f976e 0x1e9410b80fb073e 0x3e10b807f001e 0xe7c03fc139160d))) (q (q (w 0xce457b876c8117 0x4e41718805073e 0x29ec5974095801e 0x1c24185876d0582) (w 0x3c10b80951032 0x20d204ac00f0f46 0x2a2a136c74f09d6 0x714223428b8032)) (q (w 0xa2e211828a838b 0x234a166c11514d1 0x173424a848115ce 0x1db2168c08b06ce) (w 0xd9c04582e10fb6 0x172c1d183a1001e 0x3c41787a3012a 0xd1c26f890c8117)))) (q (q (q (w 0xb443d1409585c2 0x1dea045c08b001e 0x17240ed42d180c2 0xd1c26f896883b7) (w 0x253c011876c8743 0x3ec17c83a31136 0xb5c1b583691032 0x8e00787bb0116)) (q (w 0x50a204c93d0115 0xe7c09c83a304ae 0x22c07d840905e6 0x3c41e40238046) (w 0x2baa007c023042e 0x28ba011c34517a2 0x217a045c6af168a 0x158c2f34257801e))) (q (q (w 0x102e00783aa8813 0xeac1d481b30115 0x3c41f82188117 0x1da210cc00f13b2) (w 0x95c007821913b2 0x95e1dd8a3c8433 0x1b643c8800f0115 0xb0410a408b8f2e)) (q (w 0xaec016860b0cae 0x23dc50085f7140e 0x18bc1d482d905b6 0x120409c808b01f6) (w 0x99a045c219001e 0xea415883ab0366 0x1fc440c8709001e 0x22e10c808b0f46)))))) (q (q (q (q (q (w 0x102a0d9c5c70919 0xce2045c08b0376 0x27c410cc3bb0726 0xd641cf874d182a) (w 0x5e441c808b0272 0x1aca0bcc8390116 0x2c00a870b06ae 0x144c04a42678026)) (q (w 0x2f4c01389130c02 0xc0c19c83930fee 0x120409c82e3073e 0x136443940278b92) (w 0xe7c09c804b009a 0x2542e48a3c812b 0x9c13b8889168e 0x2cac3dd402785c6))) (q (q (w 0x1fdc0ff806c812b 0x292c18183390726 0x1b6171839f0272 0x3e446d828516a1) (w 0x21141898317075a 0x24c48b8147079a 0x129404a81150366 0x16ec2e585cd14a2)) (q (w 0x3c45f81c900da 0x225c12b406d8116 0x4e418183390726 0x222413b8217073e) (w 0x36a036c2e300da 0xb8c013806d0b9a 0x79a013c39f0272 0x954619406d8726)))) (q (q (q (w 0xa2c2b189968127 0x29f427585ad0bc2 0x3c1a288bb015a 0x170400f87910f2e) (w 0x1b1c03680930f1a 0x5e413b86db168e 0xb542e4808b09c6 0x1e342e08a2b14fa)) (q (w 0x1b1c00f832700da 0x1e443cb800f168e 0x1e8c04585a104ee 0xc9a036c179004e) (w 0x1b43cf81c9145a 0x9e045800f004e 0x1b635983570e7d 0x24e27584e30845))) (q (q (w 0x2560078a2b14f9 0x2540bcc2111135 0x22cc16b80fb00d6 0xd4c3f88819073e) (w 0x9c179808b064e 0x42c4808804812b 0x3ec04a88ad0367 0xcec045832706a6)) (q (w 0x9c179839f0272 0x2561518540804f 0x231a0f3ca2d0ed9 0xd6439b808b06b2) (w 0x6ec0f341ff8116 0x206c00781ff0e9e 0x3e045839f004e 0x9e1aa834f0e6d))))) (q (q (q (q (w 0x22c1ab8c1b0f15 0x3c41e8217001e 0x205c3d241e7842e 0x22c1cf81e703ff) (w 0xd2a007c217001e 0x2472045c39504ba 0x13944c141e7968a 0x24ec58c425789da)) (q (w 0xac61f185408547 0x102e2db84750515 0xaae1b482ab163d 0xf3e1e683cf0941) (w 0x279a220c1930fb9 0x130442d44478746 0x1236262815c88bb 0x225c252c21d07ad))) (q (q (w 0x256c1dd890d15c2 0x13ce17085e90726 0x12da252c2250949 0x59404544b78096) (w 0x1aa452b408b8776 0x220431988e9079a 0x16ac2eb8195017e 0x2c942958a3b0852)) (q (w 0x29445a285e70bca 0xd644c08a13050e 0x4541e740bf8392 0x10a42eb888106f6) (w 0x18cc33a85e70bca 0x211c1fb83ec879f 0x51c010810908da 0xd4c1bd81150286)))) (q (q (q (w 0x3c28785bf079e 0x18f4342852b017e 0x18cc33a86a90c36 0x149c0ca8a3b14a2) (w 0xa1c58641098392 0x11a1e7c5ef0bea 0x166e24f849d0232 0x2f922d1c0f51779)) (q (w 0x9f22efc9b1049e 0x28ba2ffc2550fe6 0x2d141d483ab035e 0x18be0c489f48c57) (w 0x2202115c2e90455 0x27232bc2c3055e 0x223c373467592b2 0x3e44dd46fd90fa))) (q (q (w 0x16c5a686828e07 0x8bc0ca804707da 0x1d7418c8939045a 0x1d0e08a84650942) (w 0x128a3cccae10df9 0x71c0a347db90c2 0x834121405d80ba 0x205616182468fcb)) (q (w 0x16d458b482b80be 0x1e722adc55b0bf6 0x1c2a41fc06b0b7e 0x211e37186db06a6) (w 0x13d2145c5b70515 0x2d143578881145e 0xdac31544f59652 0x216e60786af09ea))))))) (q (q (q (q (q (q (w 0xc6418a81910239 0xf9c1128540823b 0xe240918bca8323 0xabc161863290c3) (w 0x2d745d481e68c67 0x1de45d086e683cf 0x23ca3bcc27707e6 0x1dfa436c56d16de)) (q (w 0x26143ba477f81ce 0x6a43bc48738fa2 0x1b9a0d4c4ed09ca 0x9dc0d48223018e) (w 0x6a643987d1180e 0xb9c17283e70dcd 0x13042e784930b72 0x69a3bcc1a90f1e))) (q (q (w 0x17244ed85850c12 0x16fc04e84ed09ca 0x69e29087790f96 0x1e3c23b85b70c3d) (w 0x69e0d386098352 0x1b9c37e82ed0671 0x1824525821d044a 0x69e0d4878f034e)) (q (w 0x22a176c1a91715 0xb8c33a861f1312 0xac1ef408b984a 0xbb42b687748c13) (w 0x8643cc42ed8fa2 0x1a443e982e30c3e 0xbb43e881a90f1e 0xc1c10e808a8433)))) (q (q (q (w 0x69c10c82e31836 0x22e0d4878f0a42 0x27d20d3c36d06c9 0x90c1248189051a) (w 0x2bc40fe41a98752 0x2fe05f891e8433 0x183428783731549 0xf7c33d86a10c5a)) (q (w 0x2e40888025084e 0x2534293893507f2 0x5240a1848b141e 0x21aa012c5c101ea) (w 0xe0c06f42ed850a 0x4440d6814281bf 0xd960dc8bda835b 0x50c11f818b1085))) (q (q (w 0x17b453744278222 0x167c2ce8b4b0aca 0xb0c02d80bd028a 0xa3411685ed9446) (w 0x295456f864e8c3f 0x17b404482af03a6 0x1d7430f831905ba 0x17b601980ce83a7)) (q (w 0x26e20c7c373031d 0x17642f0461f8ada 0x1bf61ac885a8ceb 0x84a3bcc2ab1555) (w 0x5f413e421381ee 0x1e664d885df049e 0xf1c1e082cb1129 0x216e148859c8f97))))) (q (q (q (q (w 0x83a439cb7303cd 0xb0c2cf488390d6 0xba41a2445988b2 0x227c61f488986fa) (w 0x229448e489792be 0xbbc0ec8346913f 0xbc40ec48db802e 0x236c48983450692)) (q (w 0x227a46dc5fb0bfa 0x227e5a28b290d5e 0x167c0c482911161 0x6a41d748e58b32) (w 0x40c077887291ef 0x85c367487385f2 0x242600a800b0026 0x17c248bc5d10dbd))) (q (q (w 0x16f41b3804f11fe 0xdf4373803b0baa 0x4c00582e90656 0x13426c870f002a) (w 0x1b7c48b870b0096 0x245e14d84228dbf 0x13c02585cf10fd 0x24ee0f08334923f)) (q (w 0x12c0ab84b70616 0x1c249ec6df0092 0x179c28081610ac6 0x1acc324870b0a4e) (w 0xed43698865114a 0x1b0c0f889611082 0xfc17b8205127a 0x7405080990dd2)))) (q (q (q (w 0x1bfc00a800b0026 0x1b7c36d82d7123e 0x12c0ab81ab096e 0xd7c38540718092) (w 0x1b0c0f0884682c3 0x4c0ab807102c2 0x12400a800b0096 0x139448b40718db6)) (q (w 0x2740f883b589da 0x1c425b81570666 0x13c02680490096 0x1b7c2e080a10132) (w 0xd9c0bf88d280e3 0x306c36b82b3075a 0x2640d581f10da6 0x2c00986e70142))) (q (q (w 0x1240258157002a 0x24ac4e8852683e3 0x12da324c04f0096 0x1b0a0f8c1f10666) (w 0x12dc32481011276 0x1b6c00e830b0356 0x2c03886cf03e2 0x55c36f80150026)) (q (w 0xd8a038c0490096 0x18742b481f18cd6 0xb7446885e10c2a 0x1ba437a803f0b5a) (w 0x2b3c4e446498dbe 0x192418b8319051a 0x3e436f86f5007e 0x1c2c07d800f01d2)))))) (q (q (q (q (q (w 0x1d7427f850109f6 0x4c00e85a31256 0x1b7c08a85c10016 0x168e00a80711612) (w 0x5b41718383175d 0x1b0a36bc0a10026 0x13c02686d7076a 0x221c00a800b0026)) (q (w 0x26405180a10b46 0x108c2a789d48daf 0xd1c36184db09da 0xb8c1b381bd08d6) (w 0xdcc43a8525093e 0x1c3c27f89b506ea 0x74374803f0dae 0x4542e0800b0026))) (q (q (w 0x540388b090dbe 0x28c05085a3110e 0x15f44ea46d78132 0x127c2d5846b15b6) (w 0xfc27f83750a4a 0xb5c18c828d0dd2 0x1b7c2e08b5b022a 0x2dc427286c288d7)) (q (w 0x5400580130e16 0x2dc427686c29083 0xa6c42084230e16 0x168c443804f009a) (w 0x1af404c80a30142 0x2c2436b86db08d6 0x2c009801d00e2 0x1c2a235c6e3002a)))) (q (q (q (w 0x168e36f83690212 0xdc41d682851261 0x13ec05c85a30626 0x51c293852b0042) (w 0x72442288750286 0x1bd401f811508d6 0x2c009801d0dd2 0x170400a80711612)) (q (w 0x2d5c12240b98dbe 0x81401581410da6 0x2fd41838485090e 0x12e436785b708c6) (w 0x1bd409885cb10fe 0x6d40e380a10dd2 0x12c25a84f90a4e 0x1c458486df009e))) (q (q (w 0x2c0098015003a 0x1b3c2318bf688d7 0x12c009887f0972 0x168e02780150016) (w 0x1b6c2d185cb0261 0x2e437f84b508d6 0x2c24050804f0096 0x14a2038c01500e2)) (q (w 0x125426440b9838e 0x220c369446b80e2 0x5400e81b5038e 0x14a6377800b0026) (w 0x1bd401f85e91391 0xc6414685288b47 0x11ac36f85c1062e 0x4c236bc0151612))))) (q (q (q (q (w 0x1b4a098c0a10b46 0xc440988287048e 0x8444e041318dbe 0x1b4c36f86e90dea) (w 0x6d40e3813110a2 0x2c009801d0392 0x1b5c09d889b027e 0x4c636f80151612)) (q (w 0x4c42d1c5cf0979 0x1bfc027804b08e6 0x4c603884cb08d6 0x278412282850a51) (w 0x1b4c377895b040a 0x1b6c00a8b0908d6 0x2c2436b813f0262 0xbb41224131802a))) (q (q (w 0xa8a09fc06113c2 0x74027804b0b9e 0x11cc00a800b0026 0x11ac37f86ef0262) (w 0x132a098c0710996 0x168a176c0710902 0x13e4176888708e6 0x11ac37f804f0096)) (q (w 0xbb605080990146 0x15e0a280570ddd 0x840158c1d0ddd 0xc3c05c898b00ae) (w 0xbb45ef85f306ea 0x2c240058013003a 0x16b423585c1002a 0x1b7c09882df05ba)))) (q (q (q (w 0x1c460284ca80af 0x11ac37f85cb05aa 0x2c00980570d7a 0x30f402bc131002a) (w 0x139427684228173 0xbb660d86b28263 0x1b0c0e1830f978e 0x134369829b0262)) (q (w 0x1b9c02b809d009e 0x540058013003a 0x2e636f85c10172 0x12c0aa81ab1419) (w 0xd4c37b44238092 0xcd414d842306a2 0xc2c027804d0da6 0x2c37380b90db6))) (q (q (w 0x170404e80150026 0x2152211c0570dbe 0x1ba437a803f0d5e 0x2d144b085e50bae) (w 0xb5c17b82f90052 0x824369446b8dbe 0x1b6c16b82f708d6 0x102235c6df0172)) (q (w 0x13fc35e85c90462 0x34c18c849f0472 0x1b4c104863901ae 0xbe417b802908d6) (w 0x7402686e9007e 0x4e400a800b0026 0x130437f86ef0902 0x1b6c16b807100ae)))))))) (q (q (q (q (q (q (w 0x8c636f85c10172 0x4c27f83b50d79 0x13c02680150016 0x17bc2da88fe876b) (w 0x1c3c46c83450baa 0xed4098829b04aa 0xd7c1ae86c30d66 0x264027804d0462)) (q (w 0x540058013003a 0x1c402b84c10dfe 0x1b7c2e080b90db6 0x114c5b640b98846) (w 0x2e605c870a8263 0x1b6c118c33302a9 0xed60f080490096 0xbda211c17f0691))) (q (q (w 0xb5c1a982f90432 0x1b9c37486f5007e 0x170400a80130016 0xac4b342198dbe) (w 0xb7416f8487090a 0x1b7c374803f0b5e 0x132e5ab86d288d7 0x1b7c37486f501a6)) (q (w 0x121c23484ca8a53 0x1b7c37486f50a52 0x99e60d82668997 0x2642294c70b11e2) (w 0x2e436786e704ce 0x7438582190db6 0x168e00a800b0026 0x2b0c265802b0a51)))) (q (q (q (w 0x11ac18b83150b46 0x4e411e82190db6 0x1c2c05c86cf00ae 0x2c009801d0dce) (w 0x86636f85c1002a 0xe8c2e589c50979 0x12144c886ff08c6 0x1b3c027804b1352)) (q (w 0x2c009801d0172 0x99c423446b802a 0x54009800b0dce 0x22041d281c084cf) (w 0x179c2eb842b1682 0x11ac13385e5168a 0x27410c836906d6 0x1ba437a803f0dce))) (q (q (w 0x1c2c02b86df0b82 0x540058013003a 0x8661cf812c8383 0x1c2c05c82678d9e) (w 0x15c36181c1076a 0x70600980150016 0x172c25e85b71251 0x1acc263804f0096)) (q (w 0x21ec27c86d3178e 0x2745b381c30db6 0x1c436f85c10dce 0x1b3c00e81c100ae) (w 0x54009800b0172 0x1c45c0805680e3 0x2284385405785c6 0x70402b86db0202))))) (q (q (q (q (w 0x4c00580b90d9e 0x12c1184057802a 0x1b2c02b81ed0092 0x18540f8407195de) (w 0x141432489388173 0x62c369870f03a6 0x1bbc1fa81470536 0x13437486f5007e)) (q (w 0x12843ae8521009e 0x24ac07c8465022a 0x24c5fa89a90e16 0x4c36183b51612) (w 0xe7c03880150016 0x1b7c2e0805705e6 0x1bd401f86fc80e3 0x1af20e0c6df0dd2))) (q (q (w 0x54009800b03b6 0x74c271847e83a7 0x15c0e086c3042e 0x1c437384950902) (w 0x1c2c00a80130016 0x13c02688ca80e3 0x4c06f86bc8383 0x74e37f80150016)) (q (w 0x244c2f883670689 0x17540e08c1b0af6 0x1bfc0e982e30e16 0x1b7c2e0805700e2) (w 0x1c3a0e0c6e3002a 0x130c25a85131212 0x1bfc0e0800f0d96 0x13c025848100e2)))) (q (q (q (w 0xe74469407180ae 0x76436f830b073e 0x13a4027804b096a 0x11cc5b185cb0026) (w 0x2840388887097e 0x70602b80990146 0x1b8c38588d90fdd 0x172c27c81d90382)) (q (w 0x11cc25f8b63096a 0x13c025801309d2 0x221c02b86df0b82 0x26405180a100e2) (w 0x1343f7854c8383 0x13a447741d3809e 0x23642f7857b03a6 0x1704009870f0baa))) (q (q (w 0x1c444380570dbe 0x74e04c80a30142 0xe0c44881d912c5 0x4c02b860305c6) (w 0x7b4199848c83b3 0x13a40ec81d283b7 0x28c0508071110e 0xbb20e9c0570132)) (q (w 0x2c00985e30ada 0xd8417641d9802a 0x4c00a86c303b2 0x19dc35641d98016) (w 0x654146850d06f2 0x175426889390632 0x14842e081d90b5a 0x221c0ed8b09022a)))))) (q (q (q (q (w 0x26405180a100e2 0x1b7c00a804900ae 0x1b8c0e981c10dfe 0x284038888709d2) (w 0x1c2c02b80990146 0xe7c18580da8383 0x70436f82e30272 0x78c18786c281b7)) (q (w 0x12402581570356 0x15c26286d30382 0x1b2c00980150016 0x284038888701b6) (w 0xeaa038c0990146 0x131444640db830e 0x40407988870d96 0x28404c80490096))) (q (q (w 0x13a436140498146 0x1b7c16b82f90092 0x5402b80710db6 0x126371800b0026) (w 0x1c2c5a28b290f55 0x1b4c5e686e90dea 0xbdc02486cf1592 0xfc00a800b0026)) (q (w 0x1c436d82d70dd2 0x115c2ce40498dbe 0x1b6c096870a8097 0x13a444341c180e2) (w 0x26405180a10382 0x58436141c180ae 0x2c00980490382 0x12603886db002a)))) (q (q (q (w 0xc2c1cf8335096d 0x221c07986cb098a 0x26405180a10736 0x54361835105f2) (w 0xb5c024800b0026 0x15c36f80710db6 0x13c026829a8017 0x1c3c42381a68027)) (q (w 0x1ba437a803f0026 0x1b7c2e080710db6 0x2c0498049073e 0xb8c448400b80ae) (w 0x2e00587068027 0x184200ac5d515ad 0xadc2cc403f81e6 0x13620f86f68093))) (q (w 0x1cfc4c08c1b00d9 0x13c45c86c6809f 0x1724545404f8e7e 0x107c209841d05c6) (w 0x578016 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(5,135),(7,5704785945),(8,128657491853445),(9,140200686035098),(10,69827377405997),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(17,1067457577238233255),(18,164712784223680807718443140182350380605446),(19,810733699196231725),(23,3136275280045185146885),(27,15838847109),(28,116561454334093),(29,8523808833),(31,562980193548083225),(32,74357719304142844427124758),(35,324298208920715280),(36,60480387653673),(37,60478038867985),(38,64381277297158107182366748),(39,729663412842258497),(43,1148517421654622340),(46,436889297707253777),(49,9740061028098951421956),(50,9740205143287027277828),(51,193140408490553001469529890820),(53,974901),(55,118761551339667),(57,1053962173800874068),(58,9076761971146341367965),(63,105565331562521),(66,108312365498509),(69,7084256855972928553001),(74,981892482517467299),(75,14942214005766452543494),(78,1144037463540572278),(79,117655663714383),(83,122106009318114567425245218),(84,8389140525),(85,95668115996806),(89,132044513904474659033111606572674298650630),(92,10967429190484592110301540856501420036),(95,563003284097572889),(99,117109599477907),(101,1076457628526428294),(108,4990007617582793217391283436707893),(109,292768064666329111),(110,117658147291287),(111,140202833797313),(113,292763116193030185),(118,5704491027),(132,20937876534423690735932337770102726672),(135,1764762774112797123438590556241924),(137,9076622342513851834518),(141,10256632915856673923090),(142,688330328327437770552456183826),(143,10256777044239291965458),(144,117108659921043),(146,262472608248019519146930978822),(150,563016479579570229),(151,118209782194323),(152,436889300123230229),(153,1053962173263577112),(154,963857191877664914),(155,963870386419851410),(158,1512804170622910521365),(159,212947752272915700109789044752),(165,2231327529009784084104468234485766),(168,4161200135),(169,101167352012950),(173,109413420777604),(175,130306758606892),(183,21103887980270949476648556491102617606),(188,247727119315140613),(189,1107986675685179542),(198,4686004453566807531547),(199,572022027553464361),(200,129756667748485),(204,1582208708279871308746537518120969),(206,69825498456095),(207,981882586711425170),(212,15952318138318416070604506237734453272),(214,247715023881969684),(217,680111716205535252),(226,35738154639377),(234,783714856385847430),(243,14610384299216769351725),(251,10773146265066383122436),(253,8670771450496058425507),(254,160626238498441842470970558828871288004614),(255,1144019870549000253),(256,12215214247),(259,247724370804678691),(263,436889300727308313),(265,270245117720469509),(267,8523522113),(268,869263455680110645),(275,70730204146705235658973346),(277,104465954168998),(282,69825498636361),(283,100067236438178),(286,53330676531217),(287,34636696854548),(288,16510501027),(294,69826907758642),(297,118208037331091),(299,1053965472402481248),(307,524944913305200320418556092469),(310,112708264132636),(314,12752101539),(315,11611168925),(325,1108014165825052876),(329,64987621946023566655037574),(333,140203504746662),(336,6641512467009475428400),(337,609131486839735687722622853152),(341,562985691240587309),(344,1062978169551364260),(348,132042519677083008819631920249563324235782),(351,292766963879616529),(354,35738154672145),(355,1582186420220897410657437207363590),(358,4464535452037144829977),(360,774643327915204617),(361,25692736069540179337207812),(393,34088551759894),(397,135254360080531),(398,1720503),(399,64987621946024666032447634),(400,855785096552431766),(403,98960409075752),(404,562985691710398505),(417,46732801245209),(434,184663529318694929),(440,973056536625236998775969464324),(443,193137991266166129909121024006),(450,869299743725060230),(460,923328092960784517),(461,382838957366747165),(464,1148535566952284338),(472,123615100264523036400721926),(473,77078097870491797157298327),(476,118761551708293),(477,12751970451),(482,382841706145816605),(484,89070240825411),(487,172883050740072379654446714704344276664326),(488,222108463161378),(489,887298196832829572),(490,109412279795844),(491,950348591616016516),(495,1459208065542299652),(496,1459212463857246212),(497,128657491927237),(500,562979093835259945),(502,21878079559),(503,21878194247),(504,1753287),(505,981896880563921043),(516,15905824828),(517,1108014165489508556),(519,14942340130748496445506),(520,4990022472863264961743147561582738),(521,923326993851793540),(524,144294678971646624732074235431289633161220),(525,25994524856629262324645892),(526,986377388634980484),(529,104465014464669),(531,391843406231576596),(536,128657491853432),(539,16510501047),(540,631423777164700893669524676649),(544,427876053152079903),(545,14027423888),(546,6509797393),(547,12961250901750548473411021536191709190),(548,292768064196550681),(556,59380137795601),(557,12396707466273219805200),(558,118211795779737),(559,15034097868),(560,101167217877155),(568,15052948535398095282194),(574,135254628540563),(583,129756667994276),(589,562996686356914205),(594,950359038251647110),(596,292768064196681769),(605,1024107),(617,1270061829732941851),(620,140200014823574),(623,117661972979867),(632,15034122396),(633,140200014946461),(634,2535494339052261692928522721665030),(635,8389582908),(645,12913153249393756520478),(647,12913288357382577635358),(651,1053962174069383378),(653,1008928926708973726),(654,1144037465621479582),(655,1144036915530088606),(667,12148121763),(670,118761551708325),(677,954868682239508533),(681,53332622434333),(683,4501537039771236974642),(685,9445881513952169935002),(692,123315045777652445849600045),(705,1648386740300103726),(710,139654017663150),(717,292182262238213492242815238160),(720,98967589756989),(723,118210453495961),(729,562996686222671901),(737,12282355862),(745,12349513901),(751,7121222423708645408902),(758,62870636617056572025176197),(762,69826371108926),(763,382843355748802580),(767,71335294196267611172470918),(772,1459208065542299669),(773,14351864145614343290884),(774,14352044320389790793794),(775,14499438098204019703812),(777,1058441031597719692),(778,14647012050793696116740),(779,14794586003383372529668),(780,14794766178158820032578),(781,14610172612439680614406),(782,15089733908562725355524),(783,68724845813801),(784,1204372281246265590376355069062748188170043396),(786,3252489),(787,3350793),(789,2535494342074613157980039320674310),(790,14351918195407746891782),(791,237708063920772435063622270985),(792,216061149208610),(793,14794640054826781884422),(794,224307486416930),(795,2576128491667288936085706539925510),(796,1703885825068828578298268649308164),(797,3219733),(798,3252501),(800,3350805),(802,3252503),(805,3350811),(809,114345842532034600351768466014761019031556),(810,3350817),(811,2150158270771006118236879430336518),(812,3219749),(813,3252517),(814,13503584173787925839918),(816,119989023840500745263693828),(818,869292046472691846),(820,3219773),(824,3350845),(826,8389492827),(828,89070240825351),(830,3219781),(831,3252549),(834,3252551),(835,3285319),(836,68727530332221),(838,571992890830938160),(839,824253850101874822),(840,8523849836),(841,216197523877076997),(842,218260172464162),(843,47834460495897),(844,532487),(848,3187039),(849,14499618272979467206722),(853,89070240825423),(855,8389238844),(856,89070240825416),(857,774708206148550700),(858,89070240825384),(862,1144003375592931454),(863,13540207406371123019780),(865,729668911339962396),(866,963859390498111574),(867,810737003167514676),(871,954852191243370580),(883,864780198695960640),(885,819744202422255670),(889,35738289086509),(891,128657155653660),(893,89070240825464),(894,37781809852305973625200646),(897,46734143332357),(911,729666712316706840),(914,128651182637084),(927,89070240825468),(929,19607877717934596599143690807701348358),(930,1053962173263609884),(945,99516876472360),(956,20770769650275230990140948672040640518),(959,32988905807891),(969,12349513848),(972,71333744593204226173411462),(984,140754603040958),(992,16510574739),(995,882800645257625733),(997,9445602261634053832838),(1003,8043735291420164317268),(1005,631423777754956167784769830934),(1006,34088551882774),(1007,527418074038609775691406917768),(1009,572025878663061566),(1010,238717171549937702),(1011,7121226932256075022470),(1013,117108324352147),(1017,7121240444705097097350),(1019,17114259626),(1021,8388976669),(1029,238718271061565460),(1031,328791912876417049),(1033,5704687635),(1034,22542538645512),(1035,1144019866924589109),(1037,105563585749045),(1039,105564659490869),(1045,40134926188561),(1048,14456936645536870513363243336462368772),(1053,46731727372293),(1055,117659824758903),(1057,423386197889835030),(1060,129205368406189),(1061,1144015472569761918),(1062,7969822202790015131801),(1063,8707723487088370475148),(1064,34088551882790),(1065,129205368447149),(1066,2150158270771006118228631549427716),(1067,1947304454500553425822304321011718),(1068,32989040254996),(1069,43984693362735),(1070,9076784471550412750900),(1071,436884902144081945),(1072,77078097667812220329992339),(1073,1148553160682094782),(1074,270245118056177705),(1075,16040960080),(1076,15089787958356128956422),(1077,387348603703902224),(1078,562982942327283748),(1079,9076798002144061595846),(1080,1724210330679367463498384385695748),(1081,2535511673839626040588255885631494),(1083,14430126258),(1084,436884901539946525),(1086,12349513875),(1088,2150158270771006118235229424582662),(1090,1144008871808311349),(1092,12953510058),(1093,47834460618772),(1094,8302007716801951219848),(1095,12349513891),(1097,436884901003075613),(1098,106115691053190),(1099,869295345007534214),(1100,1153061708312879287),(1101,30240126828564),(1102,140203706269879),(1103,309508586310068016840800706566),(1105,17114480803),(1106,119988322837214792702468102),(1107,864774695432921112),(1108,1107991623554752662),(1109,14094360754),(1110,140200082071702),(1111,572024229395619902),(1112,237708969987889299084955287558),(1113,864791188107345973),(1114,684613119762669589),(1115,824253300076871724),(1116,69827377504309),(1117,140200551514246),(1118,562985691710332969),(1119,1008900880973963325),(1120,999917878962176150),(1121,1582191373794443236556237485244420),(1122,14647012061241271173124),(1123,6678423984948566794268),(1124,107763146399866),(1126,69827377504285),(1127,119988322837214792702394374),(1128,8389099571),(1130,69825297104947),(1131,531476438915391510),(1133,9445881518896952213660),(1134,38084041293690035004227590),(1135,69827377856572),(1136,1744450650320982405170890815881220),(1137,7121267469050499432582),(1138,267424065029818834691742171142),(1139,120409476751517),(1140,311984466277931287501548421126),(1141,12349513892),(1142,106115020128409),(1144,68725181480980),(1145,562979093835259940),(1146,12953510042),(1147,1947304460243947274243714140307480),(1148,64874877435911),(1149,53331213467656),(1150,135255903486023),(1152,328785314464317460),(1153,8191327264457341984921),(1154,117111747092643),(1155,562985691710201881),(1157,382835108740366361),(1158,17114480823),(1159,382851052867067929),(1160,328785314934104084),(1161,131403183644834),(1162,3578997135614385790996),(1164,75319768064036),(1165,91812442480676),(1166,14610298737421724516418),(1168,6510157856),(1169,3579051196402905620505),(1170,292766964148150304),(1171,999917878962077875),(1172,12148162733),(1173,5839167508),(1174,100617461899411),(1175,7933045805483725889683),(1176,14462598659850004201478),(1177,35738154803232),(1178,53331682893849),(1179,8080529683332478509190),(1180,391847256133091353),(1183,46732801245204),(1184,120408536825988),(1185,90168342781972),(1186,53331213451272),(1187,436889300593090585),(1188,981896881704902803),(1189,562980193548214308),(1190,8255086612),(1191,382835107532316680),(1192,118761551593651),(1193,7969952814327645249700),(1194,436889300727308305),(1195,531454996156563478),(1197,1482916),(1198,15053020595190753755202),(1200,32988905840659),(1201,140754602934462),(1202,68725181423636),(1205,247711724743057416),(1206,391843405828882440),(1207,8523800641),(1208,60480387670055),(1209,112711754424490),(1210,572025880072405054),(1211,531478088451285062),(1212,77378373727311667429376134),(1213,210466129132618983967622897687),(1214,68723503702036),(1215,68727463223325),(1216,8523849788),(1218,68723033874473),(1219,59380138057776),(1222,531472590490353686),(1223,8255086660),(1224,68725181546556),(1225,8389099565),(1226,8389042221),(1228,2535571098588731946571302363709446),(1229,270246217769132073),(1230,1108005919353659590),(1231,9445602261633181343881),(1232,116561185874073),(1233,680108421227929685),(1234,14499523677043374071814),(1235,117659959255191),(1236,5839167556),(1237,1153061705292841120),(1238,68725181423645),(1239,69827377504301),(1240,869290396399935622),(1241,6420246148357993767059),(1243,97318457409695),(1246,130307162063060),(1247,15905824890),(1248,1582191373794258791633498526580740),(1249,1053962173263740972),(1251,60479649423377),(1252,311984466314865308045613858822),(1253,12148162597),(1254,7010559980262168699034),(1257,37783285587326621494714409),(1258,262472608100405034160608231430),(1259,815249948643721340),(1260,35738289143849),(1261,1053962173263904832),(1262,1053962173263806516),(1264,328789163828871193),(1265,436871705521192977),(1266,2576128492272046993798200480104454),(1267,1582186419313723367543556622385158),(1268,91811972677640),(1269,119686534126683053747314694),(1270,109414628065353),(1271,21103685173510305193048165337413173254),(1273,16039903280),(1275,46734747344921),(1276,1482789),(1277,1053962173263822902),(1278,6789226077365947670536),(1279,119688341966159519812812806),(1282,7969700589106730508421),(1283,116558433640501),(1284,314460346467232055938534055942),(1285,101167217918125),(1286,35738154770464),(1287,6107602964),(1288,4219248810406198705895618160763013),(1289,436884902009765913),(1290,436884902009708569),(1291,128657491853352),(1292,101167217877125),(1293,119311239938145),(1294,21103969149527676949783973099494047750),(1295,8523792463),(1296,10846928736112460767240),(1297,1947304459941199242945950717706246),(1298,572024230804463647),(1299,12752167082),(1300,572022030372397118),(1302,35738288988192),(1303,20771013044145257318815126102156230662),(1304,105784551419031454325391380),(1305,14647097629633520312326),(1306,2231302755398033624112591905423366),(1307,310774765319299077),(1308,1053962173935091798),(1310,9076599814069012185220),(1312,1787970838340345860),(1314,4686004453566807547935),(1315,647216),(1316,292756517445337105),(1317,105565264314520),(1318,12953510069),(1319,1837537924649664558),(1320,2147688455),(1321,328785315336847385),(1322,26391030841349),(1324,2190737936190730283264697402851334),(1326,106115154485412),(1328,118479416146543790589607942),(1329,105564659392553),(1330,819754096349077556),(1331,1153027620230922289),(1333,184663529318678545),(1334,128657491853436),(1336,529890325310404170320494034966),(1337,26391030816776),(1338,101167284011060),(1339,119686534126683053747281926),(1340,10967185769380489306516867143272808452),(1342,19607695129203419520865495694713159684),(1343,8052280037359399938320097612021766),(1344,119989023840511191429619718),(1345,495449290224181289),(1348,100063477383175),(1350,696387),(1351,6510215247),(1352,794703),(1353,8389607501),(1354,572024230805069886),(1355,30239724216328),(1356,328801260268757017),(1357,436879402505281544),(1359,653654103178505946925541490692),(1363,6107603012),(1364,135255903879334),(1366,12349513861),(1367,6789217068524404834328),(1368,74356833860430607252635710),(1369,571992890830872617),(1370,4501537032622934777875),(1372,7969822190145161535621),(1373,23576045938032255156076560),(1374,119988322837214792366735364),(1375,328785314866995220),(1376,61026049794084),(1377,6509813783),(1379,8707732492637753811089),(1380,46733271146515),(1381,572010484829167641),(1382,53331682861073),(1384,292766963879616537),(1385,6678496064539347533868),(1386,12349513772),(1387,68727664451629),(1388,2150145891370502493887248864509958),(1390,9445881518899972260015),(1391,14499438109751106387972),(1392,12148162693),(1393,963870387829194903),(1394,64877494984711),(1396,571992890495377430),(1398,99516070412328),(1399,47834460299289),(1400,436884902009823263),(1401,7969952807730374017158),(1402,1058441031262027910),(1404,436865108451442708),(1405,53331213426717),(1406,328787514561429529),(1407,572017632325853267),(1408,60479649685552),(1409,11990680904179520684036),(1410,3578997142212260896793),(1413,87421711753356),(1415,101167217918085),(1417,238717171549937672),(1420,53332622778400),(1421,982962172559717876276863901702),(1422,104465886896278),(1424,963840147165290563),(1425,7859200273597773004828),(1427,99516003221528),(1428,8389484604),(1430,21103644591356310488466182758950109190),(1432,562996686692458521),(1433,106179065827373837923690248959914928029700),(1434,98960409075741),(1435,2150175607069896720337866078683142),(1436,972878685320454153),(1437,1004420376862843026),(1438,436884902009708561),(1439,123616244075262640916799494),(1440,144295842289536806560234485352461299482630),(1441,83567246286872),(1442,8389353532),(1444,973056536625205464232729034756),(1447,64079820677573586363383892),(1450,292170473846228521325665894420),(1451,1582191373794258791636246970105860),(1452,3209981194294838632456),(1455,7247896585),(1456,436889300257472543),(1458,79791760641907464358526992),(1459,46733606690845),(1460,140754602696879),(1461,4353868500592927252549),(1462,436893148413927445),(1464,68723033743385),(1465,982962172559663828681745285124),(1466,6510329929),(1467,69825498669088),(1468,68726725189652),(1469,47834460495901),(1470,32989040255012),(1471,8052426123351643410649500885336070),(1472,106115020243097),(1473,106115020038291),(1474,105557210341405),(1475,954846687443263509),(1478,17248551009),(1479,68727664549941),(1480,1076413642154975273),(1481,7951019038277249810684646955024390),(1482,69827377766487),(1483,720662262378012805),(1484,53331213131801),(1486,8633995065285605040252),(1487,292768063659778077),(1489,328789163828887577),(1490,53331213426705),(1492,68724644610093),(1493,1107991623554752678),(1494,292763115857453088),(1497,131403183644839),(1500,1144042962843959422),(1501,972878684850667652),(1503,129204563058842),(1504,1582191373794627758048966672064521),(1505,9371675658906151977086),(1506,12148048019),(1507,292758717542432797),(1508,382836208453320729),(1510,119988322805682997972582406),(1511,129204965777545),(1513,120409275383965),(1514,792729753295814796),(1515,12148121733),(1516,129205569732783),(1518,436871705521209361),(1519,572024230804963375),(1520,12148162723),(1521,15771918490),(1523,140200686010538),(1524,15090098717725802151940),(1525,4686004472810408919062),(1526,163424407381511107640194809860),(1527,572022031177752667),(1528,62870636594534725597626501),(1529,2555858464787801225028059822866436),(1530,5704458259),(1532,292763115857453076),(1533,1507509),(1534,123151745294385),(1535,98960409002033),(1537,572025879401078837),(1540,13154230309),(1541,128657491853384),(1542,4353679326865300561939),(1543,35738154885167),(1545,69827377405981),(1548,3578961117263801163801),(1549,1482925),(1552,1067472970535247924),(1553,100617462104217),(1554,12282405017),(1555,270245117720600596),(1556,100617461989529),(1557,69827377340445),(1559,94566523306028),(1560,17614096554156082120614530692296097798),(1562,12147687468),(1563,382851052397142045),(1564,562985690300915737),(1565,238718271061565469),(1566,12953493657),(1567,869290396399902854),(1568,8633945519092231610522),(1573,129756667682949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2373421 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c5be8c090bcd 0x243437580570d8e 0x1cfc35e83d707a6 0x132027c04f0016) (w 0x3cc57c404d8016 0x140c512852680af 0x1c602188e080db 0x93c1a08a110155)) (q (w 0x19944b98281109e 0x10b4219808102c6 0xd6c61340938016 0x28614a82368133) (w 0x179a051c4c10771 0x2c055416186be 0x69e00588948157 0x32a0e0c00b0d1d))) (q (q (w 0x2c49b40cb8016 0x76600588ba83a7 0x1f9a0edc00b0709 0x2c20941f18016) (w 0xbb600587f28463 0x1072187c00b07ad 0x2c1e943798016 0xe760058664870b)) (q (w 0x25e21dac00b1281 0x2c51e43d38016 0x104e0058af287af 0x2bd220ec00b11c5) (w 0x2c4d8441f8016 0xa4e005829288d7 0x75223fc00b187d 0x2c2ef41d58016)))) (q (q (q (w 0x129600584a4891b 0x1e6225ac00b0bfd 0x2c3e544b78016 0x2e0058896897b) (w 0x21da265c35f11bd 0x9dc0cf44d188e6 0x91a0cfc01704a2 0x7f2130c24504c2)) (q (w 0x8340d440db81b6 0xc820fec34f075e 0xadc3f24321824e 0x14a634d845a8a1b) (w 0xac22d1c1a7068d 0x6e446145df840a 0x21422ffc149028a 0x18461b9857f12e2))) (q (q (w 0x1926114837d0455 0x2c3a332c9e11001 0x1e7a33bc32f05c2 0x26143b4468f984a) (w 0xfc234dc8350f0a 0xd7443944ad895a 0x1a3e34d868e8d97 0x1edc2e08c3d0139)) (q (w 0x1a6c3cf88330d1e 0x1b4e61e87cc813b 0x1b5e34d879f117e 0x9ac171824b17cd) (w 0x23b4102856d056e 0x1b5c04e8785106a 0x9a204ec69b0f3e 0xd14058824b1396))))) (q (q (q (q (w 0xaac1b3836b10ae 0xacc17188bd124a 0x1c040b6809d0f9a 0x4e43c288351022) (w 0x1a3c3db87690dae 0x1de204ec69b0f3e 0x20443f487011752 0x1da436b8785106a)) (q (w 0x1d2c369868f0f6e 0x27634d879f013a 0x2782058c3670775 0x1e7a125c2b71396) (w 0x1e7c171869b060e 0x81433242698d36 0x1cac3c282b704d2 0x184a04ec769013a))) (q (q (w 0x31c00e426984aa 0xc5a135c09d04ee 0x1ac5be82f901b6 0x26b441a40db85ae) (w 0x199660d809c8c27 0x20d4332812d0f3d 0x1a3e4198823042e 0x7234dc26f05d9)) (q (w 0xe0c13a83bb0446 0x1b4e3478837013a 0x75c235839d17a9 0xbb617682788daf) (w 0x1b4c36b81d31379 0x9d41dd801d0102 0x27434788370706 0x2ac0b181848db7)))) (q (q (q (w 0xbb412786db158e 0x7404086d30dae 0x2741c182750776 0x1d2a00ec68f106e) (w 0x20d4411801d135a 0x7604e8c1b0f3e 0x184c3cf832f0ba5 0x1fa438086fd0f6e)) (q (w 0x1cac41a809d1022 0x208c00e87cd001e 0x23dc081841885db 0x2b243578b29168a) (w 0x306c3cf835312fa 0x20d440887e90e02 0x274176876917fa 0x208c00e87cd001e))) (q (q (w 0x2f340818abc803b 0x2ca461842ed919e 0x2b245be8b450d5e 0x9a412b441986a6) (w 0x7404e826b0102 0x184e161804a84af 0x274135822304ad 0x227c3a5401d803a)) (q (w 0x20443f48701003a 0x1d2a04ec769106a 0x20d404e835f003a 0x74332879e803b) (w 0x2761f388c8803b 0xf8212bc44d0a55 0x184200426b9606 0x7b430183c2889b)))))) (q (q (q (q (q (w 0x291c15382c10f8a 0x4ac3d787dd06ce 0x11cc28988c10216 0x1ac50f4665901a) (w 0xd4c44687c48d1f 0x82413546d385ee 0x16bc236810b0da6 0x199424e84a31032)) (q (w 0x2074548801d098a 0x10fc21e84810d1e 0x1ac3ec84050de2 0x1f141608a4684d7) (w 0x1ac50f881d01be 0x37c547801c81bf 0x1641358809013e 0x1c8c20083fb00a2))) (q (q (w 0x1ac21d843d089a 0x26c0f8409f8ec2 0x7a400e40df814a 0x9ae301801c83d3) (w 0x72202c4c50039 0x14b400e443f8a62 0x78e0f1801c893b 0x72251c4e90039)) (q (w 0x139c00e44c589d6 0x13a6297801c89cf 0x72275c5130039 0x145400e45118a22) (w 0x1456299801c8a27 0x72261c4c30039 0x7b400e44bf897e 0x1386270801c83db)))) (q (q (q (w 0x72271c4e30039 0x7bc00e41dd83ba 0x7629a801c83df 0x146a278c52109e1) (w 0x148428e451b8a42 0x117e290845e8a3b 0x13ba264c5210991 0x148426344ef8a42)) (q (w 0x14862908604898f 0x632296c3571831 0x17140c7418d8b8a 0x14be0c48a44831f) (w 0x166a223c189088d 0x1d446d45318b8e 0x960de802480eb 0x240a299c3590c55))) (q (q (w 0xb043b0453589d6 0x2784391459b948e 0x89415b86ab1706 0x174c475877d040a) (w 0x27c3cb8761111e 0x113439145d38ff2 0x10f421d85d30666 0x1fe404f87970ec2)) (q (w 0x56204fc59b0f8a 0x3c3ba443b83da 0x1f40d3443d8e2a 0x89e00d82268b37) (w 0x1f3a2e9c0a5136d 0x22d4412403b8076 0x19e04f80668c07 0x230a302c09f11d1))))) (q (q (q (q (w 0x27c46e462b813e 0x1a3e04f89988ccb 0x247230dc09f0c35 0x27c4e046ab813e) (w 0x18b604f862c8da7 0x24c204bc09f012d 0x27c43446d7813e 0x1b7e04f895c8db7)) (q (w 0x1862351c09f0d45 0x27c3064619813e 0x103e04f840e8c1b 0x2982371c09f1101) (w 0x27c4ff46e9813e 0x1bc604f8a7c8ddf 0x27ba37ac09f1445 0x27c08746ff813e))) (q (q (w 0x1c0604f8ad8821f 0x2d02383c09f1391 0x27c599470b813e 0x1c8e04f8b568e1f) (w 0x2e4a395c09f145d 0x27c163474b813e 0x1d7604f8bc0858f 0x2ca3b0c09f13d5)) (q (w 0x27c4f340b3813e 0xdde04f83768ed3 0x20c23bcc09f167d 0x27c504477d813e) (w 0xae604f82b88f0b 0x6623cbc09f14ed 0x27c5964199813e 0x1e7e04f88548f33)))) (q (q (q (w 0x14ca2b4c09f0ad1 0x27c27a4533813e 0x18be04f862e89eb 0x111a1e7c09f079d) (w 0x27c32b4447813e 0x79e04f81e68caf 0x2aea319c09f0c65 0x27c47b47ab813e)) (q (w 0x9604f80248f5f 0x1bf20d4c09f0351 0x27c0fe46fd813e 0x17fe04f85fe83fb) (w 0x36a365c09f0d95 0x27c20c40db813e 0x44e0918112813f 0x1e0220cc0b50de9))) (q (q (w 0x15b434847b79836 0x19fe33f86aa8f8b 0x1f2e3b98afd0ead 0x1f363ba8afd0eb1) (w 0x1a443b781650025 0x6f4399876d0ada 0x89410e86b51242 0x5120dec20515fa)) (q (w 0x4fc39181150056 0x2a6c12284030586 0x34403089e1041e 0x6f435987770ea6) (w 0x24a4102832d0f96 0x114c112821d05fe 0x6f60e48920827f 0x24a4102813f0f9a))))))) (q (q (q (q (q (q (w 0x1a1c354413f85fe 0x1a1e17088aa85ff 0x14723e5c0f30131 0x15bc35147cd89ba) (w 0x1f961af82f68fb3 0x1f9e2e584eb0bf9 0x1b3a3f4c1e90785 0xccc43e8ae1111e)) (q (w 0x174408947ef85c6 0xf041be81368227 0x5540ae843f0986 0x7740f780aa887f) (w 0x7be4b7897483bb 0x23f201cc0390a81 0x69c1a247f38452 0x15a62b485e68ff3))) (q (q (w 0x223c43e8aad0d9d 0x15b415b89869003 0x1d9441387fd1013 0x1d2406cc1b0f02) (w 0x306c17183830fce 0x1f2203ac5c9101a 0x306c3c080750152 0x15b42cc4075904e)) (q (w 0x1fbc1258726901b 0xd5c46f424b85c6 0x1e042b6824b0f92 0x1ff43b28c1b104e) (w 0x92203ac0751052 0x1eda029c2c300a6 0x2b245bf424b86ae 0xb401582fc8f6f)))) (q (q (q (w 0x167413285969023 0x59c4b98bb884cb 0xe041ce8185067e 0x69c03e837f08d6) (w 0x15d425a433f8fa6 0xe0602d881486ff 0x2cc2235c06b12ad 0xeec35e44b586ba)) (q (w 0x9dc1408081102b 0x59404986bc9033 0x12dc0c2409384ee 0x24c5dc44b78d36) (w 0x9cc25b409382ce 0xe7c19f80930692 0x69c4e6881884e7 0x24c2468273158e))) (q (q (w 0x74c2cd818484e7 0x123413984331772 0x2041bf40938126 0x105c21083f30d7a) (w 0x212049c2770126 0x9a413d85410596 0xa02042c2550aea 0x2aa0e9c2cb00f6)) (q (w 0x5a617885a302d2 0x9ce10880f71135 0x1d4218dc2e70635 0xcfe1af88850126) (w 0xdfe43e8a190d85 0x10660a184190289 0x4921bfc46106fd 0x17742ed8315051e))))) (q (q (q (q (w 0x22bc2fa88d50232 0x17040a88b211086 0x149a230c4ff092a 0x2f4293448d8ed2) (w 0x15f409244b78a4a 0x11c298897715fe 0x2b9424a8b21046a 0xdd427f84b709fe)) (q (w 0x11e2e0846106e6 0x1aaa092cc3d0e5d 0x22c39d44618d0a 0x14c610687648117) (w 0x12dc246459b9296 0x11b408b849e891b 0x17c02c86370c72 0x16441218249045a))) (q (q (w 0x15f4366873d0ad6 0x4e42e0889b0d22 0x206a24fc18f0902 0x13842f28745010a) (w 0x1cd424f820509ce 0x1d3c2ea8047130a 0x2f3430d449f8e82 0x1d1c10b812c8beb)) (q (w 0x155a24fc49f0e9e 0x164083469b8bb6 0x18ec5e6889b048a 0x45c41586e90c36) (w 0xc54235837506e6 0x4e4366873d0b82 0x1a4240cc74105ae 0x208e318881d8aca)))) (q (q (q (w 0x17c441186130dd1 0x127c3a086cd0b82 0x16a640c822d0b52 0x6641ff83d90925) (w 0x11b424b849908d6 0x17bc1ba85b108c6 0x1d3c2ea85f10b52 0x17043a384050e82)) (q (w 0x127c16b873d008e 0x17c41b6812c892f 0x125c24f85c10baa 0x1cda24bc7330e9e) (w 0x127e24b8499987a 0x260424f88c70e75 0x125e3a784970e6e 0xaa415a86f5028d))) (q (q (w 0x14bc4e589e100c2 0x1ccc3a08061028e 0x11c2e08c1b0e6a 0x1c4408a82e30d9a) (w 0xce41bf42a9892e 0xe7c4c083570e6a 0x1d3c24b830b0552 0xfd405a80668553)) (q (w 0x5140a1802d16aa 0x243c07d898d1136 0xb5c08a85c108ca 0x178c21583e0805b) (w 0x1d043a784030baa 0x1ccc02d8147017a 0xec417a86810e1e 0xb4235873d03ea)))))) (q (q (q (q (q (w 0xdd41b9841901ee 0x1b3408a8ae90fba 0x1cdc24b8711008e 0x2ec124402d8552) (w 0x1cf4391805b028e 0x1ccc39b871108d6 0x106407380f7005a 0x2ba43ee837506e6)) (q (w 0x1c4408a82a90e6e 0xb602386cd092e 0xe541cb81df1365 0x42033c3bb03b2) (w 0x204272826909da 0x2f63db81e68177 0xfea07bc477061d 0x36a0a1c42b0852))) (q (q (w 0x135c28d41e786da 0x7b4202815c83eb 0xad61c383208553 0x44a190c4c30a69) (w 0xacc089c2430452 0x88410e878b0d7a 0x1dbc6148677040a 0x88410e86b286e7)) (q (w 0x101421d437f8cee 0xfee0738722870f 0x874112806f0d65 0x132425585b880df) (w 0x5943f5814f0946 0x87411286b308ee 0x1be5fd82e300de 0xe7c3c3812d0f11)))) (q (q (q (w 0x12dc0368768829f 0x13f42ee8b7717be 0x53e0a787708877 0x21f41bf44978f02) (w 0xc0619782e10602 0x2b4a1bfc771087a 0x8144f4449f843a 0xd9c0858a4b0656)) (q (w 0x1d4c0308907028e 0x17343bd878905c2 0x1dc427987350376 0x1e2c45b87150eea) (w 0x1be037895a8957 0x16a648385358e6a 0x1cd44ad83bb093d 0x16a41b388cd0ee2))) (q (q (w 0x12ac1bf87810ee2 0x22dc38a87890eea 0xa4414483a886ff 0x189c3bf80648957) (w 0xf7c33d86810c16 0x1674104842b07f2 0xa3414882430b32 0x27640c486051022)) (q (w 0x1e022d4ca0d016a 0x1cd456486138946 0x1ddc36a88a5179a 0x118c25087828c4f) (w 0x19ee174890d09a2 0x19ec3c081010bed 0x258430786430236 0xfdc3138651039e))))) (q (q (q (q (w 0x1ddc2d4878b1506 0x824148859d14aa 0x1b54302828d0486 0x283405a81890616) (w 0x1dd40358a6313b2 0x46e3bd837f0ea6 0x2854030860f0a51 0x2954104811b0efe)) (q (w 0x181414682910486 0x298c18587770daa 0x283405a89d90312 0x46e3a9837f0eea) (w 0x261c2a885eb014d 0x19400280d71506 0x5040e788c5020e 0x18f4467864d0042))) (q (q (w 0x1bbc31680970c4a 0x46c3c282171566 0x298c3bb86d5016a 0x1d4c4ec8a0d0312) (w 0x1963ba837f00d6 0x1cd43d581cb0945 0x2b2417c878101d6 0x28340c4830b05b6)) (q (w 0x194123828d14e6 0xdfc3a989d914c6 0x1ddc36a8bed0eea 0x91c1468a730616) (w 0x194124821113b2 0xdfc3a9877514c6 0x1aaa032c37f103e 0xd7c5a288a51652)))) (q (q (q (w 0x25c2768734812f 0x10943bb86d50ea6 0x2f9a053c7810f12 0x6842d140d785d2) (w 0x1804135851b0136 0x11cc06b855f1132 0x108417485cd0712 0xba42e680650b72)) (q (w 0x1abc04b409b8f02 0x239c39a809786be 0x1d4c3c4809b1386 0x29c03287770daa) (w 0x1e0c13587e68137 0x1dec0308714814f 0x81401982450552 0xf9c5f580230a82))) (q (q (w 0x8cc08587530d66 0x1ac19183250452 0x16e423b846300ca 0x91206bc4d10f06) (w 0xf9c2a0820505a2 0x8a411980230d66 0x157c1a6402388ee 0x4d402080a50b1a)) (q (w 0x8c195810b01ba 0x35c19887530e2a 0x134423184770f06 0x1e2c03287870b72) (w 0x26c3c082e90ba2 0x10ac21484028047 0x8c1be80648083 0x297443e849e8047)))))))) (q (q (q (q (q (q (q (w 0x8c3b88065065a 0x26e52e80648047 0x1e1c085812b14e1 0x53c01140d78046) (w 0x26e04d811b80ca 0xb462e888a900c9 0x1dec1028a530ea5 0x17445d582290136)) (q (w 0x35c38a437f80ca 0x127a06bc2d106fe 0x173403282e110c2 0x1940118481092e) (w 0x35e06b878b0136 0x26c10283430045 0x1dc206bc0d70e2a 0x1d4a06bc0d715aa))) (q (q (w 0x1d4a168c2a713c2 0x7a439a80f51222 0x1dec06b80650356 0xb441de40d78046) (w 0x26c102806501ae 0x24b424f40d78ef6 0x35c38a811b0136 0x53a04dc06506fa)) (q (w 0x19404d8023065a 0x17c41ba850a8047 0xd8c47840658bde 0x94053409b801e) (w 0x2a041c1809b15de 0x8c3b987870daa 0x19bc3558139087a 0x1e2c3bb856b081e)))) (q (q (q (w 0x1ba4378409b8ea6 0x106206bc2dd014f 0x11c5778115084e 0x11343bd411b801e) (w 0x1ba20a7c58f07de 0x53c2f8806513c6 0x170436a818f0236 0x1aa435586850d46)) (q (w 0x17543bb856b0c32 0x1e1c01187730136 0x26e2b28a0f0ea6 0x8b43bd83dd0f3d) (w 0x122c2d78469023a 0x170436a892b090e 0x19143c380230ee6 0x1d4c50787770d56))) (q (q (w 0x2de404d85650ad6 0x46e1028a528137 0x1ddc36a82dd0171 0x1bf205cc0230ee6) (w 0x8c3b987770daa 0x8b40588314829f 0x41431f861705ba 0x94c3c189a90056)) (q (w 0xb8c183849f01a2 0xbcc2e087770daa 0x1cd43c380230ee6 0x1d4c0a7800f087a) (w 0x30320a7c09b0eea 0xa412242d185be 0x176435542458042 0x3d438a437f8bae))))) (q (q (q (q (w 0xf442d88b830172 0x127c2f085650bca 0x1ddc36a80091192 0x8c3b982f30b82) (w 0xf640a7839f0f0e 0x2604d84830056 0x1dec5298b830e29 0x8b40a7849f040a)) (q (w 0x2401187730ea6 0x127c06883d91192 0x1292004c3d91192 0x4c2dc830701c2) (w 0x17543c585c905c6 0x8b420d83fe8027 0x26a43bd8a5300c2 0x3445c1871501f2))) (q (q (w 0x1ddc36a8205093e 0x2401187730ea6 0x256c04d814f0026 0x4e33f83de8013) (w 0x1d4c3c3809f0259 0x1ddc36a80230ee6 0x270a004c0090ee2 0x2f9a04dc4e709c2)) (q (w 0x15e42a040b984b6 0x53e0d087cc81c3 0x1f72043c031010d 0x146a12dc1550216) (w 0x1614100860101be 0x1e2c1c185c90536 0x8c3b98787008e 0x13b44e183df8f06)))) (q (q (q (w 0x101426083f109ca 0x13b4062808687ef 0x1f741b38185077a 0x1dc2043c0230ee6) (w 0x270c04380c5979e 0x8c4d384e509da 0xfdc0ac810b02ba 0xecc14d408783c2)) (q (w 0x148416785cb0b16 0xd9c11483bd0192 0x3143ee846b133e 0x128c27284ed1386) (w 0x42c0ae80230ee6 0x21c0f083f702b2 0x124c01a86b2810f 0x58c0558bd905de))) (q (q (w 0x53c17780b8818b 0x31403488c10d66 0x13944e184a307ee 0x11cc043814d09da) (w 0x61401886b28173 0x78412980b917c6 0x2e627684e51386 0x128c05c83f107bd)) (q (w 0x2e627684e51386 0x16142e483eb0fb5 0x11ac1b382290536 0x1704023878b0fba) (w 0x3163c380230ee6 0xdd40a189e50919 0x2554431878b0d22 0x1b541f584b10ef6)))))) (q (q (q (q (q (w 0x8c3b9854f0eee 0x1472064c5cf06ce 0x173c064886f0536 0x1f742358229045e) (w 0x3143c180230ee6 0x3143c181290216 0x270c05c81570216 0x128c27284ed0f12)) (q (w 0x78409c839f02da 0xccc3b8875307ee 0x11dc2524087810e 0x31600487808173) (w 0x65a064c3e70d65 0x4a6088818d0a06 0xc5a0a6c6db149d 0x226a0a7cac306d6))) (q (q (w 0x204c30789a51076 0xece2ac85568537 0x1e241ac85350b41 0x1a3c2b5870a87ef) (w 0x179c2f285550bb2 0x1b541fb841995e2 0x1e2400487810eee 0x1cd21fbc0230ee6)) (q (w 0x1ddc36a84a30dfa 0xfdc3c480230ee6 0x1dc2062c789018a 0x183c053406f80de) (w 0x228c17880c8814f 0x158c24785b90a82 0xb5c17b82050bce 0x17243c480230ee6)))) (q (q (q (w 0x146a064cc2f0f16 0x1ec20d0c4dd0342 0xe0c062877504d6 0x26c3c489810f16) (w 0x1dd204dc0c50eea 0x1cd21fbc0c5187a 0xfdc38a893500de 0x26c22980c90ee2)) (q (w 0xdd4094406f8ef6 0x243c4409b836a 0x1be03780c98f02 0x46a094c7230631) (w 0x3c422a83070e46 0x245454d893501ca 0x1b4c52940e580c2 0x5cc1838147040a))) (q (q (w 0x91a078c06101e2 0x17cc2f783110b22 0x13ac3c585d50d22 0x11cc25f88c109f2) (w 0x51408581150f06 0x3942e0806101e2 0x3143ba8b810e2a 0x1dec1af877105c6)) (q (w 0x1e1c011877300de 0x13443c140e58eee 0x1dcc0728365022a 0xb8c5c087150046) (w 0x1dd4037835f0ee2 0x1cd43c48753018a 0x4fc4ad406f8192 0x1bc043871515aa))))) (q (q (q (q (w 0x243c080c50eea 0x1e0425187710ef6 0x184a064c06f0012 0x39603787890012) (w 0x174c23985cb0821 0xf041de83df0a42 0xbcc107833707d6 0x13944e180c90776)) (q (w 0x1c5449081ab09da 0x1bc0628775010e 0x8c229852509f2 0x1e24004878101ca) (w 0x18d2078c7530ef6 0x11c42d8869b03f2 0x17c427e828f0db6 0x43408885d512ea))) (q (q (w 0x214418b878b015a 0xd9c1c181a71272 0x32416b80e501e2 0x243c080870e2a) (w 0x1dcc2e086d50f12 0x3143ba87870046 0x115c2cf400980de 0x153426883f08047)) (q (w 0x21e1028afc80df 0x3163c680470f39 0x32641080470f65 0x3960db81cb0dad) (w 0x3c61e5867f07c1 0x1c5a086c3950689 0x15ac3714111801e 0x4fe1c185fa8237)))) (q (q (q (w 0x2d220dac4c513b9 0x17141ba86e90e46 0xc461e9800883f3 0xd965ef84b70dad) (w 0xfbc20080b50a55 0x114c35186e30d06 0xf7e5f7867487a7 0x24ac4d4802b0209)) (q (w 0x2f4c42489dc820b 0xfde4c38a5887c3 0x210a208c0a90f1d 0x29b220dc18b030e) (w 0xde4277426d84da 0x17642b444278462 0x1e4a214c3570bca 0x641ea443d8666))) (q (q (w 0x221eac01b0022 0xb5c3f2421b8436 0x9b6271826c88ab 0x11a628189550db5) (w 0x52e2b286570295 0x2b0c0c6852f032d 0x1e32238c50306ea 0x13844ee4483862e)) (q (w 0x10ac0158012891b 0x179c4c888f10bae 0x165a009cb450bca 0x2602144c59f0512) (w 0x22247c72f1686 0x136439844979836 0x24a4004449f8b7a 0x1c6c160880d096f))))))) (q (q (q (q (q (q (w 0x16ec2fe826b0e5e 0x1ac38b82e10e26 0x12fe2de87310af6 0xcb4397861f155d) (w 0x12fc2298a830e36 0xb8438987210af6 0x1cc444e806b0e2e 0x16f439883930b7a)) (q (w 0x8cc570871e897f 0xc6c34384af093e 0x1ac38b82e10b76 0x127e2df8729097e) (w 0x1504110c2210011 0x12fe2b1856d095f 0xefa15ec2bd0045 0xa3430241db83b6))) (q (q (w 0x1376161876889b3 0x1c6a281c101127d 0xb945f04529891e 0x91416886388a6b) (w 0x254c2528492848b 0x25400442d18666 0x1d603a879a812b 0x14dc2aacb830e7d)) (q (w 0xe122abc3331432 0x2e0c44782d107ce 0x205a168c3331002 0x176c54a433f867e) (w 0x183435b85728ab3 0x2dd433e86088abf 0x1b41b28a0f090a 0x13f42ee84070b7a)))) (q (q (q (w 0x9e4004440788ce 0x11060ca844084f3 0xa3e147829110a1 0x15a2127c24f0011) (w 0x2d1417c820b0762 0x82e1ae82d705ee 0x9205ec35d0179 0x2dcc1bf43b1808e)) (q (w 0xf6425745698ae2 0x12be24583610ac6 0x178a074c0e912d5 0x294c123826104c6) (w 0x282c004426180c2 0xb2e165800884c7 0x22111c2230011 0xa04004421f843e))) (q (q (w 0x9ee13d80088503 0x222b8c5770011 0x9f400440838106 0x9fe13f800884fb) (w 0xb3a12ec25f04b9 0x94400442cf84be 0x206040800884a3 0x15e22bac5750011)) (q (w 0x954004457784be 0xb26164800884ab 0x22138c2710011 0x1ec004426f84de) (w 0x1f603e800880f7 0x220e0c1c10011 0x214c00445378a6e 0x164612f89128af3))))) (q (q (q (q (w 0x222d4c9730011 0x2524004439d873a 0x17663eb80088b77 0x222edc25f14c5) (w 0x2414004441f883e 0x17ae12f8c408bbb 0x222f9ca110011 0x9dc004427584ea)) (q (w 0x17de12f881e84ef 0x22304c7c70011 0x26cc00443f387e6 0x168612f85a08c27) (w 0x22313c25f1765 0x31c004462d977e 0x7ee0fd8008818f 0x2231ac25f11b5))) (q (q (w 0x2c00444bd897a 0x18fe42480088017 0x22113c25f044d 0x2f5c004419f833e) (w 0x9a613480088c87 0x222e9c25f0ba5 0x74c00440bb8176 0x19be625800883a7)) (q (w 0x22042c0850011 0x24c004406780ce 0x38612f80e08127 0x2212fcc210011) (w 0x155c00443e187c2 0xa7414b82788013 0x87e10f80f684f3 0x13e00c8011009d)))) (q (q (q (w 0x87e29b821f060d 0x1ff2027c01b009d 0x209a14bc721001e 0x10a214ec72f001e) (w 0x15a42f244298ef2 0xd5c49245578bce 0x8745e185ea8ad3 0x153c171830715c2)) (q (w 0x12de17384b68bd7 0xdda04ac21b0129 0x11c27f87e317be 0x91442c43778baa) (w 0xb045e687ae8cf7 0xa3c2a8814c8cfb 0x5361608a83130e 0x19fe435820f0ed1))) (q (q (w 0x173c3a8802d0e91 0x1c8a340c74d0b92 0x72c3d546839586 0xa343bc41cb836e) (w 0x28345e6867d0486 0x1b7c39983290582 0x2d143578b290d56 0x1cf436683531592)) (q (w 0x1aaa33ec1390e9e 0x2d143578b2905da 0x144c1ce42ed9592 0x19f4096874e8d37) (w 0x3c096467d8e9a 0x1d3433e87110e9e 0x2a439d84990cfb 0x1cda24cc74f0e22)))))) (q (q (q (q (q (w 0x1e7a359c67d0606 0xadc30f820708a2 0x1acc19687330e72 0x2de45fa85d701f2) (w 0x1cf436685e10cea 0x3c39d82e30ada 0x1d3c33e87370932 0xe0c13586348d67)) (q (w 0x1b563e2874e8c6b 0x1b543a885c90c69 0x1264007873b0d66 0x17f434d89aa8933) (w 0x1a6e1c1826b03ba 0x126433e84970e6d 0x19f622b84028933 0x1a1c340c6810e71))) (q (q (w 0x1d1c11280f70b72 0x14d417183070932 0xb6c0a086388d67 0x38c5d681418042) (w 0x814124821b17f2 0x1cdc24c873d0d9a 0x1ccc16081f30d66 0x50412446d58e76)) (q (w 0x8345fc80e3175a 0x206c030867a81c7 0x8cc12387390e82 0x38c12882030452) (w 0x1ccc17782c10daa 0x126439e86cd03e6 0x1cec359873700d6 0x28344c388e481c7)))) (q (q (q (w 0x19bc2b182c113b2 0xbd431c80d10d86 0x12643a3873d0d9a 0x28820a0c2110412) (w 0x25f20f9c08900be 0x1acc39b874f1036 0x1cdc3a080e30282 0x5ea0a0c73b0d66)) (q (w 0x42c36987390ba2 0x8a439e89011492 0x2f34146879682f7 0xbd407389d9141a) (w 0x18419d824702f6 0x1cf436681410272 0x1cdc16087410422 0x1a02073c73b0d66))) (q (q (w 0x39c39941418ba2 0x16e433780f681cf 0xb542d685e30ac6 0x1d1c3a7881b05ee) (w 0x39c0a080e30932 0x1d3a071c6b30e6e 0x9e39b802710da 0x38c013820d0e65)) (q (w 0x9e39d86b30e6e 0x155a071c6db0d59 0x1d02073c77f0426 0x1ccc2b682b7130e) (w 0x15c42ba874482f7 0x11dc04a86c30cde 0x80e24c874708ea 0x3dc109c1410b71))))) (q (q (q (q (w 0x1b0c17884990e8e 0xbd60bd821b0446 0xbbc3fc82cb04f5 0x19bc3a3455784a2) (w 0xbc410946398932 0x1d1c31c86c301ee 0x5ec01385570932 0x106c3b4421385ea)) (q (w 0x13043a48921088e 0xe7c36681390772 0x18e624c8747004e 0x2a6c43583770cc9) (w 0x1c44030820f0de2 0xed439c801f0c72 0x179c2dc82d505d2 0xe7c39e86cd0282))) (q (q (w 0x2142b8874508ea 0xbd424c8747004e 0x261c16184530512 0x5ec3a685630e82) (w 0x1ce2042c7330426 0x1ac2e08737149a 0x1a6a0bdc74d004e 0x9c135863516d2)) (q (w 0x2160a0817b010a 0xbc436189bf0cdd 0x12643a382410b72 0x2143a885d50282) (w 0x80c0cf8b2282f7 0x5ec2db847508ee 0x1cdc00a84990e8e 0x2720bdc0850ea2)))) (q (q (q (w 0xb9417386c3044a 0x1ce204ec4990e8e 0x11dc252802d14ba 0x27426885b90e92) (w 0x1d1c013874d02f6 0x1d442ea81410932 0x167a013c74f010a 0x2142016c611058e)) (q (w 0xa3c2cc8285050e 0x2760f48026810b 0x5061998b831095 0x125c2b482ab0851) (w 0x1fd438683730f7a 0x292a0bdc76f107a 0x1cc429681e98442 0x1dbc41e839f02f6))) (q (q (w 0x1af41038be882f7 0x87411287bd0dbe 0x11444ad8a4d0bd6 0x187c3498675004e) (w 0x1c342b687fb056e 0x1f4c41e876f0fea 0x1f4a101c49702f6 0x5ee0bd81418282)) (q (w 0x5ee0bd82030e61 0x256c1028afd0441 0x80e398876f100e 0xd5c15982050351) (w 0x20f424b895b0ad2 0x1dbc101813902f6 0x8820a0c2030282 0x256c41e81410ff6))))))))) (q (q (q (q (q (q (q (q (w 0x1fd438680968283 0x283a0bdc1410f4a 0x2c1440342038202 0x5ee0bd883c8427) (w 0x24a142c56d130d 0x9c0a087a5130a 0x5ec049c7d3107a 0x90c0db84d88557)) (q (w 0xebc0d489d9167a 0xd3c10681390e1a 0xaac15981410f4a 0x49c58e42c782f6) (w 0xd9c13b881485cb 0x7fa17ac02713b2 0x20a20ffc39f0282 0x2ec41e837385da))) (q (q (w 0x5043d287f50e1a 0x9c0ff82f50446 0xb1e155817b058e 0x20a425181bd100d) (w 0x7fc2f341bd801e 0xdfc2f242f5907a 0x7fc3fa870d1636 0xbd42b581410f4a)) (q (w 0x6f401341ff907a 0x5ec15582c70e62 0x6f6079802682f7 0x1dba155c4a3004d) (w 0x394490417b82f6 0x2bc460782b8858f 0xae616b834f05ee 0x261c4a2856b01e1)))) (q (q (q (w 0x8e411d84a3168a 0x25c5948027048a 0x4e403587f50e1a 0xb5c17b82090422) (w 0x1e940bd833f10b2 0x201c3b784810282 0xcfc3fa870d06e6 0x8e60a087a50ede)) (q (w 0x1aec30d8583138d 0x8e611c883c8477 0x8e439881ff0125 0x7fe19f883c8127) (w 0x5043d282130125 0x11aa049c2390e62 0x824116889b027a 0x24e049876e827b))) (q (q (w 0x84e0e38b5f129d 0x5ec42c80f30555 0x20a404982390e62 0x20f40a087a5067e) (w 0x3ec0ff82f88127 0x5043d282d70126 0x24e11c873102f6 0x1abc27a836b0a65)) (q (w 0x128c40d4141981e 0xd240d18ae282f7 0x52a0d1c9a70696 0x14bc58c414b8ad6) (w 0x24a0ffc06b0882 0x48c5dd4239915a 0xbd62e48092848b 0x2fc19c84f3004d))))) (q (q (q (q (w 0x1d8a19cc713073e 0x9c1c1895b0776 0x1d6424b876d0ff6 0x1f8a19cc76d0672) (w 0x173c3b340b18162 0x1d8c61580270162 0x2c62da83070442 0x1dac023831b0ecd)) (q (w 0x26bc3ac832d0eae 0x2c44ad82210ec6 0x2c63b683390126 0xce610b88b9104d) (w 0x1d6219fc58703a9 0x76456e43738116 0xdcc2d0893286ef 0x15d41bb80930076))) (q (q (w 0x6ac2da816d171a 0xcfc2b081df03c6 0xb8c0f081d504b2 0xdde0358a64867f) (w 0x1e8a214c3730f9d 0x15c400844118822 0xa7c5c685fa8933 0x7542da81d90846)) (q (w 0xa7e0f181df03c2 0x108a279c5a11325 0x13cc127822304f2 0x85c0b681830e4a) (w 0xcfc0ea829f0126 0xdb4254418385c6 0x10a214fc7b30eca 0x7840f1816d0306)))) (q (q (q (w 0x10cc2ba80108307 0x61426d834104fe 0x1e3219fc0810306 0xcfa211c06b0b8a) (w 0xcf45cb433f8446 0x2192254c1d9067b 0x13ce3ac82d50bee 0x5560aa84a71675)) (q (w 0xb8c3c784f3067d 0x5560aa815c894f 0x2012279c5b70771 0x265427c84f596ea) (w 0xfa441c452d867e 0x20243ca45338ed6 0x14b43aa87a30ad3 0x252a296c33f05c6))) (q (q (w 0x20e43dc8599841a 0x20122f5c2e90ed6 0x1274502461188a6 0x1fa409f82990156) (w 0x13ac289826b026e 0xbc417485b50952 0x4de29684a70306 0x694585803102ad)) (q (w 0x1e8c589876c8063 0x18e604986910c6b 0x18e2299c5330f41 0xa6415385610ac6) (w 0x69c05587e904b2 0x60c0ab8a0500a2 0x131400882e3067e 0xcf40d3425989c6)))))) (q (q (q (q (q (w 0x7e4077889a867b 0x1db44138317041a 0x2a243e287bb0f46 0x24c21180ad049a) (w 0xa6414a854c83f3 0x12c43f481f90156 0xc428f82590216 0xb54271849d09d2)) (q (w 0xba419f801f0b6a 0x4dc171852d0946 0xc60c184a7067a 0x1a3209bc33502a9) (w 0x26bc3dd41f98576 0xe7c2fb81f904b3 0xcfc208809303f3 0xba41718031073e))) (q (q (w 0x108e2c580aa852b 0xe7c19a815500d2 0xb8c01885b50bf6 0xa5428981830952) (w 0x55627482e905e2 0x1504019c033026d 0x135c27783e50866 0xc41cf82f102aa)) (q (w 0x4de0c182e905c6 0x15040d08b8d0ab5 0xee41f380330982 0xbc417182e90b6e) (w 0xe7c26b84ed0022 0x60c14a84a90062 0x17f2018c1370946 0x16d4019c4a9171a)))) (q (q (q (w 0x24c4d7882e826f 0xec12c80470146 0x60c2db81370126 0xba41cf833f0062) (w 0x55610b829e8147 0x28c0aa80330125 0xb8c17485b50822 0xe7c018833f0306)) (q (w 0x28e25488628067 0x28c04941558b6a 0xc40c185b503f2 0xba4171833f0822) (w 0x138c2628011073e 0x161c0f840338066 0x10fc1db80ce8147 0x1a403c84ef0a2a))) (q (q (w 0x28c03cc421082e 0x554178860701be 0xcfc2c881830062 0xfe44d440a385de) (w 0x16744138805105e 0x7426187c50c6a 0xa6416780cd09de 0x105c19e83c3054e)) (q (w 0xc40aa80930842 0xcfc2bd82e30306 0x1b2c3e440a38146 0x1efc370878f0fa2) (w 0xb8c16a80a303f3 0x2aa2051c33f0066 0x110a12cc5b50986 0x105c12c801d019a))))) (q (q (q (q (w 0xcf41e180a10146 0xcfc018803303f2 0xbbc0c182d505c6 0x108420b84ef05d2) (w 0xc40aa8520803b 0x246a066c01d0306 0x1db415282b7041a 0x2ce431a4295876e)) (q (w 0xef415380a104b2 0x37c03c80ab052a 0x28c19f82f105de 0xcf417482e30f46) (w 0x33401987d10306 0xdc0c2401d803a 0x60c00e83410aba 0x5543e28092803b))) (q (q (w 0x740c1833f0062 0xde2b18690803b 0xb5403cc3e90ed5 0xcfc41c82e30f42) (w 0x28e2f587a08143 0x3360b687c504d9 0x5563ad86d10d95 0x24c00e80cd067d)) (q (w 0xcf42da80310bfa 0x7fc0cc40cd8306 0xa9c2868635100a 0xbec07780930eda) (w 0x1b2c3dd876d041a 0xcfc5448093049a 0xb5417482e306ee 0xa563e287a284b3)))) (q (q (q (w 0x28419f80cd04b2 0x17f404983c305c6 0x16d40188183067a 0x9664c28764819b) (w 0xcd4066879b104e 0xf0419f82e305d2 0xb8c16a81f9067a 0x336019833f0306)) (q (w 0xd74096853105ed 0x9b60b6826c83f3 0xcfc16a81f90a42 0x7e600e80cd0066) (w 0x6d629084e30369 0x28214fc54b0f1d 0x33417181b503f2 0x203430841b5803a))) (q (q (w 0xef415381f98b3a 0x1804066826b0af6 0x16d40da829f067e 0xb8c01981830062) (w 0xedc5f88422854b 0x604008842d054a 0xa7c06f834902ce 0x7406682e30066)) (q (w 0x6d430085910306 0xbbc19f85b50062 0x7619f82e30146 0x7419e829f0141) (w 0x76019818305c6 0x1f4409b89810125 0x286171878f0bee 0x20bc3ce89850ecd))))))) (q (q (q (q (q (q (w 0x1e344ca87ba8147 0x28e22e80a3008e 0x24c051849109e5 0x7425182e905c6) (w 0xedc3ef40a3867e 0x7c40c08069019e 0x162422f80df0692 0x16d42fe86010b22)) (q (w 0x4419e82f105d2 0xbbc25180a109da 0xc4272833f0066 0x14ca008c183003a) (w 0xb8c16a80110146 0xabc0a54011867e 0x18042bd859d0b2e 0x149427c844109f6))) (q (q (w 0x11c049838308a6 0x124c35884c10d8a 0x16d40b686cf009a 0x19e41e483850b6e) (w 0xb8c36382e90dd6 0xbbc00882f10d6a 0xc653389f2803b 0x1b1c00e82190e7d)) (q (w 0xbbc00882f105c6 0x2e940a7814c803b 0x17a403586790d62 0x7437382e90dd6) (w 0x1ad416a82e30d8e 0xce177801105e2 0x24c45c804d0671 0x5b400e86e70066)))) (q (q (q (w 0xbc417780110d8e 0xbbc00886fb05c6 0x261434d401d85e2 0xf0c09f82990e7e) (w 0x1cfa019c26b0706 0xf2401986e7013e 0x1bac0f185b50cf2 0x1b3c17186c705d2)) (q (w 0xbc4008801d0946 0x4417886b505de 0x128c133403385de 0x7439f82e30d8e) (w 0xbc417780110df6 0x13410b86e6809b 0x128c36780330126 0xbbc1788011003a))) (q (q (w 0x7625186ce8023 0x1d92019c2970f85 0x1352026c759001e 0x3cc3cd40a18a0a) (w 0x4543d940a381ea 0x4d458e40cd9042 0xa743e84017802e 0x107401a8950819f)) (q (w 0x37e1988ab902ba 0x9a09ac4e5004d 0x128c4c0813786b2 0x52e1368026827f) (w 0x53641780470f75 0x53e20283330825 0x19ba0aec2010ac1 0x2f4c01341818aea))))) (q (q (q (q (w 0x6d62be880c8307 0x24a0f1c02b1481 0x2e8c22d41f189d6 0x1a743cb84ab051a) (w 0x276450686991636 0x99e1a981c50582 0xd4c0e48a0d0eb5 0xa5e00787e10946)) (q (w 0xa1c10a86590dad 0xebc49982fd047e 0x6ec0798c390892 0xd4c0e28297004e) (w 0xe00380030dca 0x1582003c479086d 0x2e3c03a41bb84aa 0x17542f4839f0c0e))) (q (q (w 0x92c3cd4215904e 0xe4c2bc423f86a6 0x436127810c8497 0xc8c1928233169d) (w 0x209a14bc32f0cee 0x1d42fd83670652 0xa6610a80930b92 0xa62152c4970f35)) (q (w 0xe7c3fe8b91171a 0x2a441342998eca 0x5042bd8a34859f 0x13ac3d98601181e) (w 0x17243f086f90642 0x1c9c11f82150126 0x9dc570801c8643 0x5040138011178a)))) (q (q (q (w 0x88411f87e10df2 0xa5a00ec299059e 0x172400e87b305c2 0x1d9411f89d906ce) (w 0xd1a00ec2150126 0xe820a0c5b909be 0x27641b381890642 0xa64160823f141a)) (q (w 0x443b282150126 0x743cd8097004e 0x1d943f086f90e4e 0x1f8413382a4803b) (w 0xa643b2801d059e 0x172421c401d904e 0x209c00e83f109d6 0xa6410a80930eca))) (q (q (w 0x7641380a9054a 0x1e6a0fec2b303f9 0x1a3a10ac72716e2 0xeac1d48699036e) (w 0x2d142f389910796 0xe9442d80e4847f 0xdea133c92108a6 0x99c046808f11f2)) (q (w 0x8fc35186730026 0x264446885d70856 0x85c2f28b450bce 0xf2009c01d151a) (w 0x10bc0348bf104de 0x24c3c682310fee 0xda40ea86130156 0x2c2c4ea828306de)))))) (q (q (q (q (q (w 0x277422581950106 0x2f4c31f852b0a4e 0x4436c83670746 0x74007871704ee) (w 0xeb41568326811b 0xd4c1ac8027011a 0x74546801306ae 0x114c1028a9e811f)) (q (w 0x13bc2178327007a 0x614055816700d2 0x1b1c00f80811616 0x148c0f7809300ce) (w 0xd5c13b81d5047a 0x7400783530e2e 0x4c1d38359004e 0x3540698482832b))) (q (q (w 0x258c49581050726 0x85c5c680930a1e 0x34e27c800f073e 0x34412981050f39) (w 0x149206ac717004e 0xa0c047819501a6 0x1a8c35286230122 0x2a3436f8641011a)) (q (w 0xd640138353003a 0x2aa047c01306ae 0x24c08681d517e2 0xeb40ce844b054e) (w 0x443bc86db0a56 0x2c2c0478081047a 0x23406a86c70102 0x1b6454686df0c82)))) (q (q (q (w 0xd4c38b835704ee 0xd64013801d001e 0x15ac4c3408d8026 0xd4c3ca8257074e) (w 0x13fc1b2408f8026 0x24c31d85d500da 0x94c03380d50f3a 0x24638b86d9004e)) (q (w 0x182408680690155 0x2a9c1ec82170126 0x23c58584bb011a 0x4404886c70102) (w 0xd4c013871704ee 0x3c009835906ae 0x10b42f94013803a 0x1f403483e1007a))) (q (q (w 0x7041c982770d8e 0x9c09787f705d2 0x13dc4bf83d906ae 0x20fc24f8093090a) (w 0x169403585bd06ee 0x4e00e800f0026 0xcd412d403d8f46 0x75403487bb011b)) (q (w 0x1cfc1b381d90726 0x9dc0338963021a 0x17343dd40678022 0x2b241b382b90bfa) (w 0x24c033834f0de6 0x1c243f88217171a 0x3c1cf84f90e5e 0xf45b380270026))))) (q (q (q (q (w 0xf600984f5003a 0xe3c1c881d50c25 0x11ac36e40678776 0xd32021c043008a) (w 0x146c0d080a504ba 0x3f4075879e811f 0x29611180ba8123 0x9dc14e80c70e7e)) (q (w 0xd44013834f06a6 0x2ac11182788177 0x18b40b180810c7e 0xfcc39f80bb0022) (w 0x9dc1a984170842 0x31e1a88027069e 0x1eec179839f0119 0x1a431f83670616))) (q (q (w 0x2ec00880c703be 0x105c21083f30e7e 0xd44013827706a6 0x294413408d869e) (w 0x1eec1258093042e 0x10841f9873f011a 0xd4c1a78277082e 0x1c92046c351004e)) (q (w 0x17cc1cc40a5842e 0xe4c0348b9d085a 0x4404981c10fee 0x9dc033873f0102) (w 0x20e2008c027014a 0x9c37b826d007a 0xbcc1a98351011a 0x15c42ba804e80cf)))) (q (q (q (w 0x2362708a6c80d3 0x29625181bd12f9 0x7205dc5110125 0x296033800f014a) (w 0x2ca435787990211 0x284c5288287038a 0x2940e4885f168a 0xe3b680670006)) (q (w 0xaaa063c067142a 0x74033800315a2 0x20e4001c0c7001e 0x1dac0338a14818f) (w 0x1a433740038006 0x31a069c00f003a 0x2df2001c003014a 0x4dc2f340a580ce))) (q (q (w 0x743e440c78946 0x3ae10b801c81ab 0x87a07ec3310569 0x1fbc06a410585c6) (w 0x436177819e8213 0x632097c06713b1 0x17542f8413786ea 0x6562df8bea831b)) (q (w 0x14ba0cec21b0aad 0x62420d419f8b8a 0x360068244837b 0x7f20a8c15106e1) (w 0x171403241c18006 0x7162e3874280cb 0x1bd20e4c5c508e1 0x173404941d58cfe)))))))) (q (q (q (q (q (q (q (w 0x77e2e5809283b3 0x24a0f7c3930125 0xe0c04941fd8712 0x8c62c58092843f) (w 0x24a11ec5190125 0xe34049423f8716 0x92e1cb8092848b 0x24a129c3950125)) (q (w 0x9ac04942578b0a 0x976289809284b7 0x24a133c5fb0125 0x17e4049426b8bfa) (w 0x24e300809284db 0x1472137c5e90b19 0x17a429042778bd2 0x5960b2802684f3))) (q (q (w 0x9a0bec17d004d 0x5fc013416382c6 0x59e0b3802682ff 0x9a141c4ed004d) (w 0x78401340838106 0x7960f2802683c3 0x9a040c081004d 0x75c013407d80fa)) (q (w 0xa1e271802683af 0x9a14bc4c5004d 0x5b40b54027830a 0x5b60b684f082d7) (w 0x6162a681f107e1 0x18b214cc25704da 0x15ec133429d82ca 0x12e40d28276854b)))) (q (q (q (w 0x9de0f78092834b 0x94408681670695 0xad60f78266855b 0x8da15cc2ef0559) (w 0xaaa11bc25303de 0x1efc37087d1012e 0x1f4404b808a859f 0x22e3e787bf0dc2)) (q (w 0x844a242cf859e 0xbb43e843218056 0x1efc37082cf01aa 0xcd64d687d0859f) (w 0x276a19cc0f70b71 0x8fc055404f809e 0x1014209423f848a 0x3c34887d0848b))) (q (q (w 0xbd4133433d8a52 0x7660ec82b4867f 0x7203ac48d00e9 0x1d6200ec48f001e) (w 0x1e140d442b5859e 0xbc40b285a28353 0x2040d382750e7e 0x93c1a242cf80fa)) (q (w 0x19dc44785548683 0x1924121434b8662 0xadc1a587a3041a 0x10721a5c76d0662) (w 0xb2c1de434d85d2 0x7f4198834d03d6 0x88c2b881d2869f 0x59c39f8a6d03a7))))) (q (q (q (q (w 0x15e415688f502ca 0xa02156c1fd05d2 0x1ec219842d0bda 0x95c0ae854c80f7) (w 0x4d4069415d85ea 0x104400780d5017e 0x2fe00187a3073e 0x3c06a84e101a5)) (q (w 0x2fc1cf80030822 0xbc417786c6817f 0xb8c00180bf05df 0x7c60f8826a817f) (w 0x20ba173c2e713ad 0x13f423043518986 0xd4e226852507de 0xd021b2c163068d))) (q (q (w 0x92c1b2425384a6 0xf0416481dc8683 0x7940554365877e 0x7941ce81da86df) (w 0xc620edc31103ae 0x5da188c5c1022a 0x192c0a484d3015e 0x121c50e86df0372)) (q (w 0x15942b581ad141e 0x2be2ea80f50d22 0xe04161822d14f1 0x141c116879e8293) (w 0x4dc0cb83130ab2 0x4a20bbc375144a 0x9aa02dc05b0eba 0x2cdc0ea412985ea)))) (q (q (q (w 0x24841ed8525038e 0x25b20dcc94708a6 0x3ec16b81c500c2 0x2cc2208552838b) (w 0x71e15b86208167 0x752189c21f04cd 0x278c4808911021e 0x25340368870821f)) (q (w 0x1ac1d889f7127e 0x296202bc05701e6 0x36c1d7836906d6 0xe7218cc0670006) (w 0xdc613583c304ba 0x2afc5e480e90be9 0x944213437b80c2 0xd2413880268703))) (q (q (w 0x7841de839d02c6 0x16a403d838084e3 0x9c0b3816509de 0x5fc1a4407b80fa) (w 0x93c2d4417f849e 0x59c0b184ef0156 0x2041da84ee8703 0xe0e0138347086a)) (q (w 0xf021c2c1ef0af1 0xe2604e825b043e 0x143a115c1ef0455 0x6c629286a70362) (w 0x1b1a152c3670549 0xa621c5c2b902ca 0xb043d7429985ea 0x5fe0bf80aa871b)))))) (q (q (q (q (q (w 0x2aa1c8c1ef04e9 0x36a129c34104a6 0x15ec049434180ce 0x76e19881da8727) (w 0x7b419881fd0781 0x11dc0b5439584b6 0x16e41a3825d0176 0x2ee12d82e304d6)) (q (w 0x5ae17a825704cd 0x20920efc1df03e1 0x7c641687a10d2e 0x1d6219fc231067d) (w 0xcd4214408b8116 0x15e400843358f1e 0x95e12b81ba8023 0xc5a1cbc1ef0305))) (q (q (w 0x2143b48189030e 0x20437d418785ae 0x2b0c28088d68103 0xa76178829c8733) (w 0xe8638c80030f19 0xf041df819b0195 0x32e10f831304d6 0x54638381510dad)) (q (w 0xefc1e381e5047d 0x8fc0eb83c08337 0x146c31382768747 0xf0c0eb836e874b) (w 0xcfc2bd880d054e 0xdbe10f82f50626 0xef404985d303e9 0x1f74056868283eb)))) (q (q (q (w 0x8fe1b3823f10a2 0xe9e42886530fb9 0x4ee085813b0545 0xa8e16a82ad04a5) (w 0x87c0eb81e502fd 0x9a0bfc21f077a 0xb240b181690102 0xc2040c2cb073a)) (q (w 0x87c19f831308fe 0x135c1c9403185ea 0xe8c1ce41698b2e 0x5420cdc19b0596) (w 0x5f41a442ad8c56 0x4f413980a682fb 0x2fea053c5bd05ae 0x2bb438942c98162))) (q (q (w 0x171437489748747 0x6960d284b28757 0x15ec0c643ad933a 0xe3c06e83488763) (w 0xe1a06ec24f0b86 0x63c2ff41238246 0x1fc440287bb00c2 0x8e1618022870f)) (q (w 0x16ec0dd83670761 0xec614e86fa871f 0xeee374822f10a1 0xbea0b7c0ad02dd) (w 0x47216dc2db01de 0x191430a822d05ba 0x1f603e81a6823b 0x2ac127817d04f9))))) (q (q (q (q (w 0x75c0f2839d034e 0xa0c09a84308157 0x6362c0818c82fb 0x1e8a0ebc05907fd) (w 0x54c18f424f8012 0xcc4260812b001a 0x4e41648754801b 0xdc0ce41538556)) (q (w 0x30ac25b86430d6a 0x1fec56a42c98eaa 0xc7e09c87550162 0x1d5405dc21f0175) (w 0x54c16482f5063e 0xb26566886a82a7 0x97c23b866f0d8d 0x4d42498095063f))) (q (q (w 0x2a5c16484950992 0x83c2298a9b07b2 0x1e544048061128e 0x134204ac78d0272) (w 0x25415543bf85de 0xf0e5cc8794812b 0x27742dc818105dd 0x11cc2e784e709c2)) (q (w 0x51c0b98980878f 0xf1a1f0c11512da 0x1841f0879d0ff6 0x97c12b43c78f2a) (w 0x120427384e100ea 0xf0c1e3825b0ff6 0x125a03ac78d012a 0x2e42dc40958f8a)))) (q (q (q (w 0xf0e17a82e3060e 0x11b425043c7812a 0x5141f6805500b6 0x1d202ac1151202) (w 0x200a02dc153078e 0x1d62b682b7130e 0x54e15b89f913c1 0xaac1b68bff0541)) (q (w 0x1e3c3c6898106b2 0x177402742a18272 0x34c03486c704ae 0xbd42dc847708ea) (w 0x1e3c20880bf0542 0x1c92027c05b00fe 0x120429b873f0302 0x15c4046405b896e))) (q (q (w 0x14dc39f81810cde 0x16c5cc8069896e 0x91a03fc7a3100a 0x184107857b0fe6) (w 0x23615b880503f2 0x1db405fc1531009 0x13e02787a300fe 0x11cc26083b9077d)) (q (w 0x1fe3d080470f3a 0x6ec07b85430b71 0xf8c069c66f033a 0x54e270825f0a82) (w 0x139c12f838f0031 0x86c11186c709c2 0x16dc1dc82ee833b 0x10140ce81530543))))))) (q (q (q (q (w 0x1e841bb878d00fe 0x9d423a831e82a7 0x67617a821f0b72 0x13e433788670125) (w 0x67429282ef043e 0x6763ca82f508a6 0xf8c0ae85490531 0x86c19c43598a82)) (q (w 0x138412f866f06b2 0x101412d82a105ea 0xaaa0a9c153033a 0x1e3403f819d9856) (w 0x15a43aa42a182a6 0x96c2b680308673 0xc60a982a10672 0x1fe3c7807f027d))) (q (q (w 0xae442e84d10a35 0x92c1778afb05ea 0x158c133826d0cde 0x2ffc54189870af6) (w 0xbd43c78755171a 0xaaa0a9c4110f2a 0x1e3c03f81530dfa 0x1b6438b878d0062)) (q (w 0x15941e94031809e 0x4142dc407f831e 0x2024390410585c6 0x1b120a9c19d0e26) (w 0x14d418484c1044a 0xccc240887d05a2 0x1e4c1998a75008e 0x13c24b81530666)))) (q (q (q (w 0x3dc29e424b8062 0x9142028225043a 0x125c0a983330496 0xb420a9c031009e) (w 0x54c1e14225880a 0x125c01841538062 0x26bc6158372848b 0x54c122819d0076)) (q (w 0x6762b680c682a7 0xc601881530785 0x11cc260853d0525 0x24620a9c047105e) (w 0x54c0a782a9040a 0x1afa0a7c3330eda 0x1cfc02c858301a2 0x81410e82491582))) (q (q (w 0x159c0c882e7060a 0x81c580859f0ac6 0x89415b870908a6 0x93c19982b7029e) (w 0x20143b687bb0902 0x1f6402d414f8f46 0x6dc1fb80e51452 0x28b42bf857d0386)) (w 0x16e16087091506 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,4362510361),(3,135254628819127),(4,869294244153491500),(5,106115154255916),(6,968391030826524825),(7,5704785945),(8,57430728629144780565479452),(9,7822230203913374277697),(10,69827377405997),(11,7896062248093142466712),(12,128657491853459),(13,128657491853475),(14,116558434132033),(17,59378527182865),(18,2454411748404514850545819638243334),(19,87971266134044),(22,172881388596531077045526237314959441788934),(23,3136275280045185146885),(24,959366784577191988),(25,116561118691400),(27,15905841277),(28,129756600500365),(29,12885942392),(30,954862085170012225),(31,562980193548083225),(32,59928551694344),(33,12214247431),(35,572023679639806007),(36,60480387653673),(37,60478038867985),(38,116561117773849),(39,117110202597401),(41,22542404427781),(42,54168434367990068858969008928817618964),(43,172883548936877187602094079603465131180036),(45,2375275749181171868080662184730645350651863064),(46,436889297707253777),(49,9740061028098951421956),(50,866596415396039959632423862327),(51,4362575925),(52,959366234754514988),(53,974901),(54,572024230804987935),(55,1108016364512493734),(56,212945636025510547506212257796),(57,1053962173800874068),(58,563015930628907049),(60,563015927676157997),(61,64079562414144953503809564),(62,869299740905668636),(63,11602063191268180769795969504759342635035834695686),(64,58337201673479059478511644),(65,112709404557340),(66,59377319321647),(67,743134073710780441),(69,105559626350645),(70,9076356583948227518489),(71,4746636034406365390048896127606829),(72,2150158270166174214993048353546246),(73,1108016365116571774),(74,12147744893),(75,4611983285142604193798),(76,238715522013962260),(77,572010482681241625),(78,106113677393948),(79,309510701930274861540310327302),(80,4686022483910383517722),(81,954862078995406869),(82,35737819324452),(83,21103948768072291205698665280230785030),(84,8389140525),(85,1062955625736405020),(87,314474552046593307330633474054),(88,833265447067197480),(89,16118715076226189593215668152569143302),(92,117112149811365),(93,74356797088569336854741021),(94,4612068860683155251206),(95,815219705295216665),(98,64684246774943251159588916),(99,959335447355195457),(100,64685353588594872987426900),(101,1153056757490581630),(102,7896161326729886113815),(103,116561118691452),(105,8707921665814282256428),(106,14228652116),(107,533583855219952354190379322967084104728580),(108,4990007617582793217391283436707893),(109,19949674379627129561587718),(110,963870937316524076),(111,65289853441460719838240901),(112,1053954476145410093),(113,1580788759987879942),(115,37781367103420009090850822),(116,382836206574133256),(117,14228119617),(118,5704491027),(120,3911115113777477492740),(123,117112149655684),(126,869295344537821337),(130,135254225887276),(132,116560380502100),(134,14631067692),(135,8861167743363524933540902161548182457748759298052),(136,810731501515186228),(137,55315034657855527914381348),(141,2535571103424877946877141456125958),(142,65965332828105317152397008694216278020),(143,10256777044239291965458),(144,117108659921043),(145,64382421166454402459000928),(146,106115019800600),(148,140752388079742),(150,563016479579570229),(151,35738289086505),(152,436889300123230229),(153,1053962173263577112),(154,14698586140),(155,69822679605275),(157,4990005140191114515119748801552405),(158,247727119315263513),(159,959336548007673921),(160,1108003170305949874),(161,59928551694406),(164,89843684364393026156713154872748621742084),(165,128651182735388),(166,7896026188507180376161),(167,527420794121672364715812601908),(168,171521920379888319885132165231472940204036),(170,4612068853536128344104),(173,109413420777604),(174,1062978717964746878),(175,130306758606892),(176,68726724927517),(177,10671579164),(178,10403078172),(179,14698111004),(180,9076784477045554774096),(181,140753260494974),(182,14227873821),(183,24094833581802316865018789168324788230),(187,1416263397509406551839784317867506955054006276),(188,247727119315140613),(189,959372280189132853),(190,128657155620892),(191,7121271971548802416668),(192,129206911541292),(193,120409275383836),(194,9076870063583101173856),(195,19608303596537653219788822776203313158),(198,4686036009554014617647),(199,69822679736361),(202,4686017983609291030550),(204,180759195041015678651917811721),(205,9445602261630898765852),(206,959335446549635117),(207,69822679621663),(208,122609909063777),(209,117659959378071),(210,609132393755537921764811071585),(211,12953575568),(212,1416227999503041680276106108624014851992387590),(214,247715023881969684),(216,980486595856412760089594961949),(217,680111716205535252),(218,572025879333830701),(220,1182071539205016585168444275411094064739852294),(221,130857723322412),(222,47832447066143),(224,3542067625268091363356),(226,215427258944540923551386116102),(227,147018100738069529168396694703291586625540),(228,69825498374175),(229,29318849445604010991304737),(233,923344036214906924),(234,14290681729059141393892766796394659846),(235,328801260268756997),(236,140753461764222),(237,9445602261082954891292),(238,106114550341728),(239,1153039714858549344),(240,106113677860892),(241,1787970838340345877),(242,106113677795356),(243,38385830035749170777071622),(244,105565264216108),(246,106113677860960),(247,12819292286),(248,963886880570408985),(249,10847014307804049907729),(250,40878588613768506684883628374383927341),(251,10773146265066383122436),(252,60479649480749),(253,8670771446647633502252),(254,106115691372670),(255,4685909884021946884127),(256,12215214247),(257,50033483751453),(259,247724370804678691),(261,37781367080902010953998342),(263,436889300727308313),(265,3984933615817919242257),(266,7822230218757049581597),(267,8523522113),(268,869263455680110645),(269,11074297900),(271,12953575550),(272,12148056108),(273,11074052140),(275,8634058123377103904813),(277,101167352037502),(280,16040452222),(282,69825498636361),(283,105014568960126),(284,101167351906430),(285,980486596188485656620908658694),(286,122609976205438),(287,32071499650535601689114748135300808708),(288,16510501027),(294,69826907758642),(296,11476951084),(297,801719906965225500),(298,15771983916),(299,129758143692844),(300,954831846116859949),(301,141300197212256),(302,122606217838688),(303,1067472970534256684),(304,37783433197298661401608217),(305,101167217917996),(306,60478508736557),(308,129203623264300),(309,1153056759436787838),(310,1153056760510791806),(311,131407344418943),(312,7121298997546425090076),(313,247727119315181573),(314,12752019500),(315,1108016365116514430),(316,17248018529),(317,1062946280492531756),(318,1062946280492335148),(319,1062942981554798636),(320,1062946280089681964),(321,14295867420),(322,563003284634599469),(323,14697627676),(324,7248412719),(325,1108014165825052876),(327,61026586763311),(330,98964569751597),(331,13758103580),(332,1153050708364214368),(333,118780098020897662571921414),(334,129202481627164),(335,954868686199398464),(337,58337422872258561567981596),(338,1153056752993689663),(341,14294974492),(342,1405107571752045116499002845186212661320269828),(344,1062978169551364260),(346,105557411725365),(348,10939105308),(350,59378527215633),(351,292766963879616529),(354,35738154672145),(355,14462684243088680271878),(356,29319624325962441469181977),(357,106114751537196),(358,4464535452037144829977),(359,869272251974123548),(361,25692736069540179337207812),(365,46732801245203),(370,855784545454383257),(374,37782068106720256645734406),(378,2023550),(383,2875719),(384,100617461899308),(391,116009349562500),(392,4464503909245218242585),(393,1153056760510554238),(396,2190737941631597546897167180070918),(397,135254360105107),(398,1720503),(399,65894316432331178584211500),(400,53331213066245),(403,98960409075752),(404,562985691710398505),(410,864790091011891264),(412,810716658913411117),(414,864774699862556757),(415,140750240473214),(416,2435262985793991778310),(417,46732801245209),(421,869295343665119277),(422,106115154256016),(423,869295343665135660),(424,977365240101208150),(425,21103644608689889037719728850085421081),(434,9445602264933326389292),(439,9445602229744994459676),(440,633899656173319984793070075948),(443,100067638714487),(444,120407396073604),(445,115708135297355838200183648586931542032390),(447,1783494180170465346),(448,64079562391626405611143196),(449,64080078922983965173579804),(450,129204898218028),(451,3691713022112795697954104637816836),(452,869295891608764444),(453,6641525997048938463260),(454,29016618017719202481405976),(456,100616253718572),(457,1108007566875541615),(458,869295343665135712),(459,986388935654490140),(460,531478088182833183),(461,382838957366747165),(462,106114751643692),(464,819754098429009974),(465,99509426520088),(466,40878182965573410635873275762281553965),(467,114345842674046134130150151642155778621444),(469,118479416358230015506251782),(470,74356907868128918664896609),(472,8670699370358944137244),(473,531485786106380338),(474,14698307716),(476,118761551708293),(477,970583376223891464726786473990),(481,14295670910),(482,382841706145816605),(484,89070240825411),(487,21103888029793991583204930840321720326),(488,222108463161378),(489,17614238560736891308730628704808714246),(490,128657491853511),(491,1107983375740846212),(495,572025880072429659),(497,128657491927237),(500,562979093835259945),(503,21878194247),(504,1753287),(509,10967246628987793886212243917952385028),(514,119311307055200),(515,4686017983609559490566),(516,15905824828),(517,1108014165489508556),(519,1824016129241743426),(520,105565196288045),(524,37782510828580774923919366),(527,129203690422316),(532,105559626350620),(536,128657491853432),(539,16510501047),(541,314472436869243434437026447366),(542,106115020038264),(544,52230493741087),(546,6509797393),(547,155998882765956126695959429126),(550,360328107062009881),(554,562980193548140573),(556,59380137795601),(557,12396707466273219805200),(564,8295819993983468025814271247327238),(574,135254628540563),(587,1482796),(588,1067481769178079276),(589,562996686356914205),(594,116010624786578),(598,14967005383),(599,54708505514519490264801300),(602,562996686222630937),(605,1024107),(606,1153027619828269100),(607,107764287250541),(609,119311441272928),(611,119311374647393),(613,572025879400980509),(616,14430150834),(620,38083487850829928774893574),(622,1298195546661716581617126145720326),(624,14698586208),(627,14295867488),(631,119860996178017),(641,46732801245213),(645,12913153249393756520478),(646,29140078370854),(647,12913288357382577635358),(651,1053962174069383378),(653,1004422578033639521),(660,105563317854232),(666,1482915),(684,69826908086334),(687,37480722275692616723480620),(696,15906480172),(698,15906725932),(699,130307833036845),(700,129205368447020),(705,1648386740300103726),(712,131403116462125),(716,562980193548214313),(717,7821982483389450985517),(720,98960409075757),(723,118210453495961),(729,562996686222671901),(733,981896881704689708),(748,8043735291420029386796),(749,105556404969513),(750,117111747010604),(751,1062978169551364133),(763,105557210341421),(769,954846691939754005),(770,38083487850833777065590790),(773,14351864145614343290884),(774,1751958535203815490),(775,14499438098204019703812),(778,14647012050793696116740),(779,14794586003383372529668),(780,1806001730732261442),(781,1783450743219552262),(782,15089733908562725355524),(783,68724845813801),(786,3252489),(789,163424709612943488351884935172),(791,29016544167688114276597769),(792,216061149208610),(793,1805970391362158598),(794,810716105869205512),(795,2576128491667288936085706539925510),(798,3252501),(810,3350817),(811,262470491963644311155090112518),(813,3252517),(814,13503584173787925839918),(816,119989023840500745263693828),(818,4648863260292117938182),(820,3219773),(823,129756667355180),(824,3350845),(826,8389492827),(827,100617461899397),(830,40136737955848),(834,3252551),(835,14094360757),(836,68727530332221),(840,8523849836),(842,218260172464162),(844,532487),(848,3187039),(849,1769972933713297474),(853,1783483732595408962),(855,8389238844),(856,89070240825416),(858,89070240825384),(867,810737003167514676),(875,1765436344710070278),(877,1841997538375368710),(879,1837526928123854914),(881,262470491963644309505084358662),(884,14462819345579271913478),(885,819744202422255670),(889,35738289086509),(890,237703832053155936910962720774),(893,89070240825464),(894,4611983291740613484550),(895,2576133444032019622832671102844934),(896,262468980695599245987047145478),(897,46734143332357),(899,38083524784854321131028486),(903,10967348041037323117371441203246055428),(911,729666712316706840),(917,2535524052635556007105536649838598),(927,89070240825468),(933,970583378695953333385852747782),(944,14610114065644726231046),(958,1764733062343260568157081175195652),(962,38385830035745321546653702),(975,262470491963644302907209203716),(992,16510574739),(994,8523849773),(997,238715522013962265),(1006,34088551882774),(1021,8388976669),(1028,563003284634574889),(1029,238718271061565460),(1030,68726859104301),(1031,328791912876417049),(1033,5704687635),(1038,8523849835),(1045,40134926188561),(1055,117659824758903),(1062,7969822202790015131801),(1064,34088551882790),(1068,32989040254996),(1074,270245118056177705),(1077,387348603703902224),(1084,436884901539946525),(1092,12953510058),(1093,47834460618772),(1095,12349513891),(1097,436884901003075613),(1101,30240126828564),(1106,119988322837214792702468102),(1107,864774695432921112),(1108,1107991623554752662),(1112,237708969987889299084955287558),(1113,864791188107345973),(1116,69827377504309),(1118,562985691710332969),(1124,107763146399866),(1145,562979093835259940),(1146,12953510042),(1149,53331213467656),(1152,328785314464317460),(1157,382835108740366361),(1160,328785314934104084),(1168,6510157856),(1169,3579051196402905620505),(1171,999917878962077875),(1173,5839167508),(1174,100617461899411),(1175,7933045805483725889683),(1178,53331682893849),(1185,90168342781972),(1186,53331213451272),(1187,436889300593090585),(1189,562980193548214308),(1190,8255086612),(1194,436889300727308305),(1202,68725181423636),(1206,391843405828882440),(1213,210466129132618983967622897687),(1216,8523849788),(1218,68723033874473),(1219,59380138057776),(1223,8255086660),(1224,68725181546556),(1225,8389099565),(1226,8389042221),(1229,270246217769132073),(1232,116561185874073),(1233,680108421227929685),(1236,5839167556),(1238,68725181423645),(1257,37783285587326621494714409),(1260,35738289143849),(1262,1053962173263806516),(1264,328789163828871193),(1265,436871705521192977),(1270,109414628065353),(1277,1053962173263822902),(1278,6789226077365947670536),(1283,116558433640501),(1286,35738154770464),(1287,6107602964),(1291,128657491853352),(1293,119311239938145),(1296,10846928736112460767240),(1299,12752167082),(1304,105784551419031454325391380),(1305,14647097629633520312326),(1307,310774765319299077),(1308,1053962173935091798),(1317,105565264314520),(1318,12953510069),(1321,328785315336847385),(1331,1153027620230922289),(1333,184663529318678545),(1334,128657491853436),(1337,26391030816776),(1343,8052280037359399938320097612021766),(1345,495449290224181289),(1348,100063477383175),(1350,696387),(1353,8389607501),(1355,30239724216328),(1356,328801260268757017),(1357,436879402505281544),(1363,6107603012),(1368,74356833860430607252635710),(1369,571992890830872617),(1370,4501537032622934777875),(1372,7969822190145161535621),(1375,328785314866995220),(1376,61026049794084),(1380,46733271146515),(1381,572010484829167641),(1387,68727664451629),(1391,14499438109751106387972),(1392,12148162693),(1399,47834460299289),(1408,60479649685552),(1420,53332622778400),(1427,99516003221528),(1428,8389484604),(1432,562996686692458521),(1434,98960409075741),(1441,83567246286872),(1442,8389353532),(1452,3209981194294838632456),(1456,436889300257472543),(1458,79791760641907464358526992),(1461,4353868500592927252549),(1462,436893148413927445),(1464,68723033743385),(1468,68726725189652),(1469,47834460495901),(1470,32989040255012),(1472,106115020243097),(1474,105557210341405),(1475,954846687443263509),(1478,17248551009),(1479,68727664549941),(1482,69827377766487),(1487,292768063659778077),(1493,1107991623554752678),(1507,292758717542432797),(1510,119988322805682997972582406),(1518,436871705521209361),(1529,2555858464787801225028059822866436),(1535,98960409002033),(1537,572025879401078837),(1541,128657491853384),(1543,35738154885167),(1545,69827377405981),(1553,100617462104217),(1554,12282405017),(1556,100617461989529),(1557,69827377340445),(1562,12147687468),(1563,382851052397142045),(1565,238718271061565469),(1566,12953493657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2373421 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x16c1558b9f00d1 0x1db440285c106da 0xf8a02dc8390fa2 0xf0a034c54102ba) (w 0x20e4397814f00b6 0x13c01887bb0f46 0x1c14189dc8063 0x13c11a879c809f)) (q (w 0x17441be85790f2a 0x15f42b28596809f 0x114c49a804e80b7 0x2772027c7170f2a) (w 0x10da003c00709ce 0x97c15840e588ea 0x8a4529820501ca 0xfc406e826f0a9a))) (q (q (w 0x17441be8579000e 0x13c3ca87170eaa 0x984114806e800f 0x20342bd82e90f2a) (w 0x17442ea8007056e 0x16e2003c7170eaa 0xba40728391063e 0x1be003804f8ba2)) (q (w 0x134412d81a111e9 0x15ec17481d904ee 0x1c03782b7101a 0x2c02003c7550ba2) (w 0xd9c558406f8726 0x1b1c17582330646 0x10140f6812301be 0xcc42e885d50672)))) (q (q (q (w 0x3763d0800d107e 0x2c06e83390729 0x1e3d18031000e 0xf7c2bf86a3058d) (w 0x2a4c4c38a830aca 0x1e5409f85bd0baa 0x1d543d086d917fe 0x1c3d1804f0f1e)) (q (w 0x1c3c780a90062 0xc452680078f46 0x1a1c05c8a4a809f 0x15c42a040b99846) (w 0xb8402780b881bb 0x2322003c031000e 0x2ac25e40318baa 0xcdc05cc279009f))) (q (q (w 0x14e415582f301bf 0x1c60980070062 0x13c13c82aa8063 0x1c1798337006e) (w 0x2d1416c8090809f 0x159402182f705fa 0x13c1af84cb0ad6 0xc60038031040a)) (q (w 0x11cc2e7813b17b9 0x43c41783eb10d6 0xaac023809b041e 0x1db40c7813d04e6) (w 0x1c38487bb073e 0xe1a027c72f100a 0x3cc3b6813d04e6 0x1eec003872f009e))))) (q (q (q (q (w 0x54018c0311072 0x2343b6404f800e 0x246023882f0b9e 0x2014087c80f0ed9) (w 0xc4027872f0277 0x14e40dd4031800e 0x694249854507aa 0x13e23984c10b9e)) (q (w 0x153c1ef81ff07a5 0x1d9c51c8a93031e 0x4d4021804f0ffe 0x11c2ea806b0506) (w 0x1c56b80071826 0xaaa09fc0310baa 0x4fe003813f1826 0x1ed2027c135009d))) (q (q (w 0x304c141804f046a 0xc400380150f5a 0x25c3ab404f827e 0x13c36e82ab029f) (w 0x9ea027c007027e 0x9542ba82b90102 0x1e460981e102fa 0x5f203cc00705ae)) (q (w 0x23cc10d82230762 0xb5c03c820508aa 0x13c3dc8031000e 0x124c4f683ac809f) (w 0x201422984c108e6 0x11e023882f0b9e 0x1cfc2ba82f101a5 0x37203cc181021a)))) (q (q (q (w 0x1e603c8a6d07c6 0x55a069c04709c2 0x69c0d1827d0186 0x6429f85bb04aa) (w 0x124c27084d1073a 0x3dc178812109ce 0x34c10d82230e7e 0x1eec02381ed080a)) (q (w 0x266c1ad82aa8187 0x11c06187bb0eda 0xc402787bb1072 0x2dc42144031800e) (w 0x11e00380030fa2 0xc3d3803f0555 0x11c29480030fa2 0xfe00380310a52))) (q (q (w 0x304c00388b90851 0x2602023c031000e 0x1c018804702f6 0x1f4403381e6808f) (w 0xc402387bb0e12 0x95c1f14031800e 0x4d42f385630a82 0x13e04b8712808f)) (q (w 0x11e021804716e2 0x4f40118a9b0559 0x302c099806104e6 0x158c2ba8085142e) (w 0x10c14184910a82 0x15d414540c380d6 0x95a069c5410926 0xa0c06983e30a72)))))) (q (q (q (q (q (w 0xe7c17a81350186 0x1c4a023c04706be 0x10c02385990416 0x2782023c0070062) (w 0x1ad4358817f054e 0x88c10d82050e3e 0x30c12b80188187 0xcdc09a853b0506)) (q (w 0x8144a582f706be 0xb5c01882f3008e 0x19c20c4047800e 0x11c02180070116) (w 0xa9c0bf4047800e 0xf642a08563130e 0x2dc419b8757128e 0xbcc1d087a70e32))) (q (q (w 0xd7407340c38f5a 0xbc410f834681a7 0x86c11186eb02ca 0x2dc43d380d30186) (w 0x11c36e87190742 0x11e003803105e6 0x30e12d83370335 0x216407986c9009d)) (q (w 0x13e17980c306be 0x1bf206ec0470555 0x2e1415a80030d92 0x1c018804f01ba) (w 0x15b40b0404f808e 0xc417983370712 0x3760278047000e 0x1c4c073c20d0149)))) (q (q (q (w 0xd7406e82b50006 0x30a027c007009e 0xe843d386dd029e 0x1c027899505e6) (w 0x1d6a023c0470062 0xf343ea83ff00c2 0x11c027c71d0796 0x1c5c4a38794808f)) (q (w 0x1741fd40c38eaa 0xb2408a831112da 0x83c0308a9b152e 0xb5c229876d04e6) (w 0x1cbc40280070f76 0x87c1b2405d808e 0x1f4412d82f3066e 0x43c023872f0006))) (q (q (w 0x1cbc003805d100a 0x11c41c803f008e 0xc02387f08007 0x15ac2b283528007) (w 0x4ca01fc4530d22 0x11e2b8857501ca 0x8cc10d81fb0035 0x6e23a80f70bba)) (q (w 0x174402ec2e90b72 0xc7400140dd8cde 0x15d400185d10816 0x3ce00180dd0ae2) (w 0x1b441068a530dd9 0x1c09d80d3008a 0x89c070404581e6 0x176337805c81c3))))) (q (q (q (q (w 0x174402380dd0005 0x1c4a001c0450006 0x1143978003130a 0x1e42001c04f000e) (w 0x93416a82d71702 0x1162de80030f52 0x1ea41b688bd092d 0x11c4e98790808f)) (q (w 0x1143df836d0eb6 0x1fb43d487f10b7a 0x29343c840318062 0x2c0014045800e) (w 0x2eaa027c031008f 0x5402740dd8466 0x1160188045009f 0x42c0ca84630639))) (q (q (w 0x20bc19885d11152 0x1cfa079c003001a 0x10140918ab901ba 0x1141a681eb01e6) (w 0xc01883310ba2 0x20e40278006808b 0x1a022c0450fda 0x2e3c045404f8f22)) (q (w 0xc0188301009e 0x17206ec5d5008a 0x5ec15a8c030ac6 0x13c02285d101ba) (w 0x17600180310602 0x21e409783670021 0x1743e8804f0eda 0x11400180310602)))) (q (q (q (w 0x1db43c282aa8023 0x1c243f887d10022 0xc180804f00ba 0xf22008c0450062) (w 0x30a4102821d0226 0x1efc1d186770566 0xc09c8007009e 0x15b4601405d8616)) (q (w 0x37602e85f7056a 0x2acc12181cb0351 0xacc43283af05b2 0x1db438487f1041a) (w 0x1742fb82b501ba 0xc418580450022 0x13a008c0030272 0xc600882f5020a))) (q (q (w 0x18c04480b70cb9 0x3c431186b9128a 0x2ca435780290d46 0x12045be8859168a) (w 0x11622980030272 0x95a02ec135142d 0xd7c141805d0aea 0x1d5c3ad875f008a)) (q (w 0x1a43e0837880bb 0xbda031c2f50cde 0x3dc10285b905aa 0x9d4204866f00c6) (w 0x1342034c2f5043e 0x10241f8866f02b6 0x1a610f827500d2 0xe9c27c866500dd))))))) (q (q (q (q (q (q (w 0x24841908525037a 0x28e417d83c908a6 0xb5417889fb1816 0x3dc10285b9026a) (w 0x1204337825700c6 0xae402182f50272 0x18e00184c107e2 0x27ec60581871241)) (q (w 0x158c2ba8459026a 0x1ae021806b0272 0x18c07b81350a2d 0xae4035866f04ae) (w 0xc141839f043e 0x174034835f00c7 0x96c10f837080bb 0x174035c1ed00d3))) (q (q (w 0xbda02ec2f50006 0x16e416a83b50bbe 0x1024337825701ee 0x1d7a037c2f50572) (w 0x1163ab875b008a 0x22c033806f10f2 0x1be018801100ba 0x1f0412083b906f1)) (q (w 0x139c4fd40b788ea 0xf8c2a08205014a 0xbd420280b704ae 0x158c06340dd8006) (w 0x1bc0bd82b501ba 0x176018801100ba 0xde4337856302d1 0x1e410f82750f82)))) (q (q (q (w 0xbd417b806f840a 0x1bc17d407985ae 0xb5c031807916da 0x2014229876d0f76) (w 0xa94541406385ea 0x1f445c6806701b6 0xbd43b6880500c6 0x1eec3f887090062)) (q (w 0x29b2031c05d0022 0x374037c5710aea 0xbd405b806b0fa2 0x1740318003080a) (w 0x13a018c0310022 0x11202ec003187a 0x4402e835d130a 0x111c5b040458062))) (q (q (w 0xe9c402805f0e0e 0xd6c11782490042 0x219428682b71136 0x4e4240876d041a) (w 0xb5c384839f0006 0x1143dd87f1000e 0x1f52010c0310022 0x1fc43df82bb050a)) (q (w 0x2a40454045800e 0x39c3b6405d808a 0x1743dd87d100c7 0x860188021008a) (w 0xaac05d819d0f7d 0xbd4003804f0fe2 0x1e01080310022 0x5ac1f184e701c1))))) (q (q (q (q (w 0x101405b825b043e 0x1eea022c00305ea 0xad4054805d80c6 0x116179804502f6) (w 0x112031c0e70ed5 0x1c01080310022 0xc612804e800f 0x11c0034021800e)) (q (w 0x49c1d283448063 0xba4072822b1152 0xc006833105ea 0x44003803103fa) (w 0x1c0088003072a 0x60424c866e801b 0xba407285b90036 0x6e003801105ea))) (q (q (w 0x9ac28d82e5011d 0x7bc2688b8d02d6 0xbd400182e901ca 0x6c00680070022) (w 0xafc26c850c8007 0x624054876d0382 0xc2c1d786f30d32 0xc2fb82b50576)) (q (w 0x1c006801b0042 0x248c3aa40038022 0x1e3cd87170f2a 0x1c5c3ca820f0ea9) (w 0x2f40698726801b 0x3ec16b880a8023 0x209c39787bb0eda 0x6e0218a070022)))) (q (q (q (w 0x37a010c6910f45 0xa52018c00302da 0x6e00180310036 0x84c229837b0059) (w 0x3ec2b18805010a 0x7242bb8003104e 0x10c503872f0f76 0x6c2b180210d22)) (q (w 0x108420a8003073e 0xb6549807e8037 0x1ba43a5818d0dbd 0x1a141f789550286) (w 0xd8c33586690ce2 0x1d544c085d50042 0x1e343c886d90f2a 0xb2010c5bd0f46))) (q (q (w 0x1d943fe86910392 0x17543f086f90f66 0xc0b68021025a 0x9a016c39f099a) (w 0x5b426d802d059e 0x6c00184951342 0x32410c814c8037 0xc00d802d818a)) (q (w 0x14340cc86348037 0x204c0e4876d056e 0x209c3f887bb100a 0xc60018295002a) (w 0xfc3aa401b8036 0x11638b87910f2a 0xcdc0228c130171 0x278c07480a6808b)))))) (q (q (q (q (q (w 0x20143b680fb00c2 0x1cbc3f887bb0f46 0x125402288270e12 0x1a4403740458006) (w 0x11600d80450ac6 0x1b642de843b0041 0x63c222811a8043 0x1b401084070aca)) (q (w 0x1e4436c87550bc2 0x16f4001879b0f1a 0xf4a010c5d5073e 0x7fc229818f00b6) (w 0x1ff43b283df1526 0x8643f086f90f66 0x16f400185d50042 0x5bc0d340218272))) (q (q (w 0x15442af404786ce 0x11c5338b010dfe 0x7fc0c784ef084a 0x16f40f08279080e) (w 0xc41387f10e12 0xeea023c8050eda 0x824059829b0112 0x1db402385030406)) (q (w 0x1c243f887bb0f46 0x6c0018021104e 0xc0168045092a 0x1be4008879a8037) (w 0xc400d40218fc2 0x17842b684968037 0x251a016c5d50036 0x20142a0876d07b2)))) (q (q (q (w 0xc63dd80910442 0x11a436b819f1631 0x1a8c34283ef12aa 0x15f42b786ab0dbe) (w 0x63c203859d0b3e 0x20143b68453056e 0x1eec018872f0012 0xb441387090fe2)) (q (w 0xb624a801b0006 0x6e43b64031806e 0x114c14485970afa 0xe7c012809b100a) (w 0x1fc43848563092a 0x1db2012c003104e 0x2014229859f056e 0x1eec012872f0012))) (q (q (w 0x6c01685630062 0x2404a814c8013 0xf419a40098036 0x1f0a00dc00301aa) (w 0x85c4a184290262 0xc06a89810442 0xd5c21440258036 0x964c080251856)) (q (w 0x94016c2170fa1 0x26001800901aa 0x1c5c1fa8a970371 0x1e6c0618007001a) (w 0x1d5436c87910006 0xa4418a400d8f2a 0xabc3278b0115be 0x1640ea81cd045e))))) (q (q (q (q (w 0x732012c8fb12aa 0x1a1432a823b0112 0xc601283ef0d16 0xf4c38081731689) (w 0x2c042cb82af0ad6 0x111410f80930af6 0x62c00681390062 0x114c25d852509f2)) (q (w 0xbd424a87951242 0x1b643c88377073e 0x36001879b0eaa 0x2b0414881f70ef9) (w 0x196c58085830112 0x1a8c35586570d72 0xac3ca8b6b07b6 0x1e7449589a90732))) (q (q (w 0x1e441bb800d0976 0xc3cd87550db2 0x78c242400d8f46 0x19d422885ab0d56) (w 0x12ec30f85e116f2 0x1d54006856d1012 0xc3cd87a30f22 0x2a6c54b82c8801b)) (q (w 0xde2298061041e 0x14940c584bb0061 0x25c1cf80371242 0xc22986f90fc2) (w 0x25b45ee83fa808b 0x184066831116b2 0x12543f082d704e6 0x2c0415784dc808f)))) (q (q (q (w 0x13e410f80930af6 0x11c4908525037a 0x25c3fe8453008a 0xbd43f086f90eca) (w 0xc0068377073e 0x341cf812d0012 0xbfc28740458012 0xc4012840d07de)) (q (w 0x1ec1c04025806e 0x9ac01383b70063 0x40c11f82cf04e2 0x940e2892b0e5e) (w 0x14940d584f90882 0xe7c17a88131242 0xc41387f10e12 0x6c4490402588a6))) (q (q (w 0x945bd8a330406 0xc413870908a6 0x8bc2b38bf2804b 0x14340e38265040e) (w 0x242c0818453056e 0x83443282db1136 0x1fc43b68805004a 0xb5c02288270e12)) (q (w 0xc1bb8009001a 0x1eec096878c801b 0xe7c001800d0f66 0x961068502801b) (w 0xdfa022c98f0bc1 0x187c0e38a7f08a2 0xccc05880d1056e 0xc1c18184a5040a)))))))) (q (q (q (q (q (q (q (w 0x16b40158a890b72 0x2de4546804505c6 0x1162e0856d0bc2 0x45422c832102a1) (w 0xf6401b84bf12da 0x1844a38a9b152e 0x1d943fe81090e4e 0xc3f086f9104e)) (q (w 0x49201bc5c1073e 0x125c022876d011a 0x125a01bc2f5006e 0x1eec3ab87ad1012) (w 0x360068009006e 0x11624b80378036 0x8045138535046d 0x9b425685b8808f))) (q (q (w 0x7e42bd82e30a9a 0xbd40238b8d0576 0x3421480370012 0x224c3e84009808a) (w 0x3402287fb0eda 0x1ba42ac40098012 0x24840d584bc801b 0xcdc25a880304f2)) (q (w 0x20e400188250e5a 0x9a01bc0090f42 0x9e0b3838300fa 0x9fc14082510101) (w 0x9c0af84ef0106 0x24ba013c1e10006 0x1bec23d816505e2 0x20b4013821b0446)))) (q (q (q (w 0xc412849b172a 0xfa400487b91072 0x1e8416b8839006e 0x9e004876b0f72) (w 0x8f449385450125 0xef4165839d04a6 0x200c50d89210356 0xbd4598835f043e)) (q (w 0x2400188250e5a 0x1cb419b81f10b32 0x1dac3dc87a10006 0xc41c140378012) (w 0x78410f82b90102 0xc412849b0006 0x9c01b87b90f42 0x1e842cc80091072))) (q (q (w 0x243b588390f72 0x9c03a8496804f 0x9e00488390ed6 0x1fb4382809f0ed5) (w 0x20e401387cf0f72 0xc00488250f42 0xc44c984968063 0x20e401387cf0d12)) (q (w 0x15f403240098012 0x2b4147862a804f 0xd9c0d387dd0be2 0xde088878e8063) (w 0x1cac37185830095 0xd04351836b0d72 0x17641a440459652 0xe740b18287052e))))) (q (q (q (q (w 0xa1c0394047877a 0x2772025c5710aea 0x16e143804f852e 0xfbc032858f0899) (w 0x1aac30c86850d52 0x2a4c2f18b29168a 0x35c30a406d8baa 0x2a6422683dd08ae)) (q (w 0x19ac334868507de 0x184074806d06c6 0x3e40a486f480db 0xb344b681470a12) (w 0xddc0c7806d022a 0x3a436c8791073e 0x1c5c001879b00c2 0x243e2878d0eaa))) (q (q (w 0x75a036c7a30f2a 0xb7c30b407587ba 0xb7c0bb407985ba 0xeac36d8193062e) (w 0x163c200805f0dd2 0x1a941f7806500ea 0x1aac35186df0d0a 0x63c2f18b29168a)) (q (w 0x9a03ec5d51526 0x1455a8695081a 0x1a841f78075023a 0xd8c33586670d0a) (w 0x92203ec5d500fa 0x222c20180290b2a 0xc52014c3dd00b2 0xb74116882b0dd2)))) (q (q (q (w 0x18741e88ab480ff 0x103c36f802900fe 0x178c5948b450d46 0x1862041c5d51526) (w 0xa45538023001a 0x362ea8a9307ba 0xc5c2b280230dd1 0x185c2d881170d2a)) (q (w 0x19a403f800d00f2 0x20c1b1866b0cda 0xe7c2ea807d08ca 0xc3cd86d90f22) (w 0x1d5403681390f8a 0x243c687a30f2a 0xc4023400d86ee 0xcdc3938273027a))) (q (q (w 0x1ecc3f0809d06ee 0x15ac34840298eca 0x1941ba80e28063 0x15942be85590046) (w 0xc3a023c5d5081a 0x142a032c47b0572 0x16c42c985ef099e 0x1b6c31883fd0d5a)) (q (w 0x3641ba86e910d6 0x226c029802b00ca 0x402c82110492 0x173c0c782d7003e) (w 0x55c01a85408003 0x226c032810b040a 0x4e41d380d90fba 0x3042b58076803f)))))) (q (q (q (q (q (w 0x17c22b82c30046 0x18a4328861b03a2 0x1b8c02f867c8047 0x16c4237803101e2) (w 0x1be43f086950c2a 0x472018c5d50006 0xdd40118031000a 0x173c0238001003e)) (q (w 0x1be43f088210986 0x63c2ea82d70006 0x165434840018272 0x92444d802b0806) (w 0x8a00fc0590422 0x1f7411681190062 0x4e40c782d710a2 0xae00186f9003e))) (q (q (w 0x1410481071135 0xdd4011863d0062 0x4e40c782d70056 0x207400186f9003e) (w 0x175402580290002 0x1ecc41387650ffa 0x2741cf800306ee 0x107a000c00d0012)) (q (w 0x52c1348005853a 0x340008219059e 0x166c41340018012 0x21940aa401f8f66) (w 0x2f2011c35d05ae 0x8e01186dd0f52 0x42c08c835102ad 0xdd40cf8137032e)))) (q (q (q (w 0x18d40cc80510882 0x1fc404e82b70a1a 0x83416d872f100a 0xb5c106890b0eda) (w 0x7c01187bb0eda 0xc004800d0002 0x3608181788003 0x400fc0eb053d)) (q (w 0xbd403440018006 0xae0048029813a 0xc6004825b06de 0xa5c12f825713b9) (w 0x1e8c0188411050e 0x1ca018c0010012 0xa1c14b814b025a 0x8e0118258806b))) (q (q (w 0x90c11482990295 0x8c3b6820d056e 0xc004825b0056 0xbb2011c0310002) (w 0x112015c7a91166 0xc9c60786af168a 0x1d643ad87570ebe 0x11e001829e808b)) (q (w 0x1f5431788b107f9 0x303c1b583cd0796 0x19c194809f141a 0xc06a8047001e) (w 0x35402180450056 0x15442b9402b8006 0x182c2ce80410d6e 0xdac077862f1162))))) (q (q (q (q (w 0xebc18c820906d2 0x2941a082f9001a 0xb5c00780670582 0x1eec3e888050eda) (w 0x35401587090fe2 0xac02e400d8006 0x8c00685f7056a 0x600480010062)) (q (w 0x122c35583dd0239 0x115c060400d941e 0x141c30d805f0586 0x474355846709aa) (w 0x3fc0b9817502e2 0x1e7a006c5d5001a 0x284011c6a300fe 0x26a449583dd02e2))) (q (q (w 0x15ac057800d08ca 0x1a44076818f0aca 0x17543aa87951302 0x1b643c8878d06ee) (w 0x4001879b0f46 0xae0ee8068801b 0xbd410f87fb067e 0x1bf43c7403184b6)) (q (w 0x1b643d1800d0062 0x4004878d0f22 0x1be404b8764801b 0xc4d680318fc2) (w 0xf6c01380228083 0x28cc24580ed0d4e 0x84424a8a0f129a 0x8e16b810105f6)))) (q (q (q (w 0x2014011892b105d 0x1fc43dd876d0202 0x2402088270e12 0x34000800306ee) (w 0x9e00180308047 0x1d5a021c35f0736 0x10c36e87a905da 0xc4a013c35f004e)) (q (w 0x2e1412d802b0462 0xc413839b05ea 0xb5c61d80270f76 0x8c01387bb0eda) (w 0x60048001001a 0x2006c297142d 0x9e3e28023892e 0x9a2021c0f5164d))) (q (q (w 0xa1c0a5806f0072 0x1db405f80030442 0x164c1e740398e5e 0x1d4315844f14e6) (w 0x20140308901089a 0x1ab402a83ef1462 0x29ac0d686db0d16 0x1cbc01c80f5031e)) (q (w 0x209c3f887090b7a 0x30f43dd876d0006 0xc0138827005a 0x62013c0010012) (w 0x11f41f8829702ba 0xc1c1eb853b0636 0x14d417a82e315c2 0x2400080270033))))))) (q (q (q (q (q (q (w 0xb43fd8022805b 0x87c0ef8140805b 0x96c17a800305c6 0xc341d985828073) (w 0x1162e08b6508b6 0x1b04022802f0cc1 0x1d8436d86250d3e 0x2e7c1628c0f035e)) (q (w 0x118c00c8355178e 0x3c10382e30b72 0x1db415b80390fa2 0x1c243f887bb0046) (w 0x9c17a802d104e 0x600480030002 0x209400485b3050d 0x1e843dc82d70006))) (q (q (w 0x1413d40238002 0x10c412a810d0102 0x16cc0af809d052e 0xc412800907d2) (w 0x1ee43b582d70076 0x20e401180010f42 0x21c61a40058002 0x200c00282e3060e)) (q (w 0x10f4000876b0e5a 0x16000803b000a 0xbd412d83370195 0x1aa011c0050012) (w 0x1664004800505ea 0x8c3dc87a10ed6 0x8e00088390002 0x8c00480050071)))) (q (q (q (w 0x9e00482868047 0x125a016c3c50f41 0x9c016c02d0ff6 0x1f3c00188250f72) (w 0x9e00088390046 0x14000815f04ad 0x1ee43d0802700c6 0xbe00080230f9e)) (q (w 0x9c01782970861 0x1400c80090002 0xb43dc40058012 0x1f3c0018825000a) (w 0x600088390046 0x16174837d0305 0x15a004c215104d 0x1cbc3b683430422))) (q (q (w 0xfa00cc7090f46 0x1c5c3aa87951596 0x140004023951a 0x159407840278036) (w 0xf7c4a38987146e 0x15c4055827914ce 0x442bc8073084a 0x1e6c3fe87270eca)) (q (w 0xc3f086f9104e 0x41be80270b7a 0x864011402d8036 0x1bc16782808047) (w 0x91c102820d054e 0x42c195822914a6 0x1db407d80611202 0x1e8c017c72f100a))))) (q (q (q (q (w 0xba41be802d0046 0x9c00d80010ba2 0x1c60980188037 0xc00d8009151a) (w 0xdf42bc80348013 0x209c3cd82590f36 0x15e40274019803a 0x1e8c3e2800506fa)) (q (w 0xc00e812c8037 0x1400c801b005e 0x174400182e906fa 0x7414f80090002) (w 0xc43cd40098006 0x18cc32340198006 0x3b4038811f14e6 0x1844808abf15de))) (q (q (w 0x1e543aa80a30e06 0x304c3c886d90e2e 0x6618580190006 0xabc1698c370e1d) (w 0x294c12382110412 0x514085832b0452 0xdf45358911157e 0x1db45c3806105d2)) (q (w 0x1fc43d1872f100a 0xc2c00c88270e12 0x2400180010ba2 0x1f44609878e8033) (w 0xc00e80090032 0x96c1b780688013 0x5c2c84019813a 0x4a444481df04ba)))) (q (q (q (w 0x5e12d81fd03b2 0x23d44ee81d30715 0xba4002838504a6 0x1e543aa80191012) (w 0xb2c03d40058ba2 0xc174825303ca 0x8425a86c88033 0xc50380190022)) (q (w 0x5c0144005800a 0x160008009000a 0x1e72003c003000d 0x1c12d892b03be) (w 0xc3cd87170146 0x14020800103fa 0x25ec17d40058012 0x1cbc07d830b0546))) (q (q (w 0x2afc2e8808d104e 0x3ec4028061028a 0x1e8c3b68003104e 0x203c01440078e5e) (w 0x24003876d100a 0x1439787a30002 0x1f2c118802a800f 0x1db4491825b03b2)) (q (w 0x1e8c3978007100a 0x42e88005104e 0x1c4a002c0090006 0xf42144007809a) (w 0x240408582388023 0x5e06a803701f6 0x5c45386c905d9 0xcc503833b000e)))))) (q (q (q (q (q (w 0xdc06780090002 0x16001800501aa 0x1242bd85a703e9 0x1d540fe81e10662) (w 0x20240ed40098ada 0x14000875504f2 0x56200bc7950f46 0x22a200cc12b0986)) (q (w 0x6d42bf86371346 0xadc406856d057a 0x2a4c00c879d0016 0x1d543ca85d5002e) (w 0x1e6c3c886d90f46 0x419880030ba2 0x5e2de800503c2 0x2a00ac0150015))) (q (q (w 0x400b80150696 0x151c0494015800a 0x3f442684c7047a 0x174400183bd073a) (w 0x40fe81e10662 0x17443d18009002f 0x260008005002a 0x2400b89950695)) (q (w 0x260028001002a 0x7f4004825b0781 0x1419881e1002a 0xd8400540098002) (w 0x304c00ac7a31302 0x40404c800a802f 0x5400b88270eda 0x2400280010006)))) (q (q (q (w 0x1e8c3fd800a802b 0xd3a00cc041002f 0x64413876d004a 0x40048015002e) (w 0x7a004c0050006 0x73a00ac0090006 0x103c326866303e6 0x2d1435781890c1a)) (q (w 0x5e1d48a0d1652 0xc009838500b5 0x168400b87948033 0x1d540098bff0032) (w 0xc2c3c887a30f1e 0x32009c0030272 0x361748385072e 0x19c0068a8d05d9))) (q (q (w 0x7043ad80bc801b 0x2882006c699001a 0x197c0e78089016a 0x6245e6860f0ca2) (w 0x844104812f1592 0x1db4160838d075e 0x19c00687090fe2 0xc2c0098011008e)) (q (w 0xc00480d50272 0x1600a8001000a 0xa342ce83f9048d 0x6fc0d786050522) (w 0x1e541d789d91322 0x1e3c3aa8b3517fe 0x35418586d90f46 0xfe4244400d8006))))) (q (q (q (q (w 0xa342ce845b048e 0x2294302869d0522 0x16bc0df81af025e 0x1db416082f9075e) (w 0xf44d687090fe2 0x340808b85056a 0x2406a8015000a 0x16000830b0006)) (q (w 0x293406787c503d1 0x309400280010006 0x12fa004c001000a 0x2d0c2f3899107b2) (w 0x33c06a8429001e 0x40028a4d0006 0x8a40c28276801b 0x176c40682470af6))) (q (q (w 0x174438d81e900c2 0x400180070066 0xb0438e80168023 0xcc008800f1686) (w 0x3540678007001a 0x41858003149a 0x146128009000a 0x30ac13140078002)) (q (w 0x27f2004c32d05c2 0x1db44028061056e 0xcb413180090e5e 0x12bc4c0400985c2) (w 0x33c29480f5067a 0x26001800901aa 0x1fec11080431285 0x1c0018a4d01aa)))) (q (q (q (w 0xc92006c001000a 0xcb40fe80f50366 0x209c067872f0eda 0x17440018009001a) (w 0x1c000800505c2 0x363fd83008013 0xcbc496888f0e7d 0x1c004800d0cee)) (q (w 0x2092002c001000a 0x20e4001860312ca 0x2003c0050f42 0xbb2003c0070016) (w 0x1c1400387cf0d12 0x1dac00188250fda 0x2f400288390f42 0x20943f687051072))) (q (w 0x1e00287a10006 0x260038a4d0001 0x1f3c0078c230e59 0xc00288250012) (w 0x800705c2 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h64 h74 h84 h93 h94 h100 h110 h116 h120 h122 h124 h125 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2373421 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4107 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z849 65),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z3263 u125 125)⟩,⟨Z290,(R Z1128 u94 94),Z2117,Z3641⟩,⟨Z459,(R (R Z1336 u94 94) u122 122),Z2389,Z3925⟩,⟨(R u110 Z687 110),(R u93 Z1582 93),Z2821,Z4008⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4132,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u114 Z908 114),(R u101 Z1901 101),Z3351⟩,⟨(R u71 Z327 71),(R u71 Z1172 71),(R (R Z2194 u44 44) u171 171),Z3706⟩,⟨Z520,Z1388,Z2435,(R Z3948 u100 100)⟩,⟨(R u71 Z746 71),Z1608,(R u57 Z2919 57),(R Z4031 u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z991 u28 28) u148 148),(R u37 (R u7 Z1974 7) 37),Z3420⟩,⟨(R Z360 u136 136),(R u56 Z1200 56),Z2253,Z3825⟩,⟨Z557,(R u93 Z1490 93),(R (R u114 (R Z2592 u113 113) 114) u122 122),(R Z3968 u100 100)⟩,⟨Z773,(R Z1655 u94 94),(R u57 Z3003 57),Z4066⟩⟩,⟨⟨Z161,Z1087,(R (R Z2060 u100 100) u120 120),Z3501⟩,⟨(R u65 Z431 65),(R u121 Z1265 121),(R u110 Z2356 110),Z3909⟩,⟨(R (R Z625 u5 5) u29 29),Z1520,(R (R Z2748 u113 113) u125 125),(R Z3988 u84 84)⟩,⟨Z796,(R Z1737 u50 50),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z866,(R u37 Z1879 37),(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨(R u7 Z305 7),(R u7 Z1139 7),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3649⟩,⟨Z465,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2401,(R Z3935 u126 126)⟩,⟨(R u7 Z713 7),Z1586,Z2847,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4139,(R u1 Z43 1),(R u1 Z43 1)⟩,Z917,(R u37 Z1908 37),Z3375⟩,⟨(R u71 Z332 71),Z1183,Z2205,Z3754⟩,⟨Z526,Z1392,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3952⟩,⟨Z754,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z2923 57),Z4036⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z3445⟩,⟨(R u71 Z366 71),Z1210,(R (R Z2274 u100 100) u124 124),Z3895⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u116 (R u115 Z2630 115) 116),Z3972⟩,⟨Z777,Z1659,(R u121 (R u115 Z3036 115) 121),Z4070⟩⟩,⟨⟨Z178,(R Z1097 u150 150),(R u57 Z2074 57),Z3599⟩,⟨Z444,(R u121 (R u93 Z1274 93) 121),(R u110 Z2368 110),Z3913⟩,⟨(R u93 Z637 93),Z1558,Z2762,(R Z3992 u84 84)⟩,⟨Z800,(R Z1760 u100 100),Z3211,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4118,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R u101 Z1889 101),Z3320⟩,⟨(R u7 Z314 7),(R u7 Z1149 7),(R u110 Z2154 110),Z3665⟩,⟨Z499,Z1358,Z2411,Z3939⟩,⟨(R u7 Z722 7),(R u93 Z1591 93),(R u56 Z2863 56),Z4020⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z943 u51 51),(R u101 Z1938 101),Z3385⟩,⟨(R u7 Z336 7),(R u56 Z1191 56),Z2214,Z3769⟩,⟨Z538,Z1426,(R u110 Z2473 110),Z3959⟩,⟨Z762,Z1638,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4040⟩⟩,⟨⟨Z141,(R u93 Z1054 93),(R u56 Z2025 56),Z3471⟩,⟨Z387,(R (R Z1233 u84 84) u120 120),(R u37 Z2290 37),(R Z3899 u84 84)⟩,⟨Z591,Z1512,(R u37 Z2703 37),Z3979⟩,⟨Z781,(R u37 (R u1 Z1678 1) 37),(R u121 (R u115 Z3040 115) 121),(R Z4077 u126 126)⟩⟩,⟨⟨Z247,Z1105,Z2086,Z3604⟩,⟨Z451,(R u121 (R u93 Z1280 93) 121),(R (R u110 Z2378 110) u126 126),Z3917⟩,⟨Z658,Z1563,Z2773,Z3999⟩,⟨Z808,(R Z1813 u100 100),(R (R Z3233 u64 64) u191 191),(R Z4099 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4128 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,(R u101 Z1895 101),Z3324⟩,⟨(R u71 Z319 71),(R u71 Z1165 71),Z2183,Z3689⟩,⟨Z512,(R (R Z1365 u28 28) u155 155),Z2427,Z3943⟩,⟨(R u71 Z739 71),Z1597,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4024⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4165 u124 124) u126 126),(R u65 Z68 65),(R u65 Z68 65)⟩,Z971,Z1958,Z3412⟩,⟨(R u7 Z341 7),Z1196,Z2220,Z3820⟩,⟨Z546,(R (R Z1445 u84 84) u124 124),(R u116 (R u114 Z2579 114) 116),Z3963⟩,⟨Z769,Z1651,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),(R Z4047 u124 124)⟩⟩,⟨⟨Z157,(R u93 Z1064 93),(R u56 Z2031 56),Z3489⟩,⟨(R u1 Z401 1),(R u57 Z1244 57),(R u110 (R u101 Z2307 101) 110),Z3903⟩,⟨(R Z595 u74 74),Z1516,(R u37 Z2714 37),(R Z3984 u84 84)⟩,⟨Z788,Z1712,(R u57 Z3111 57),Z4081⟩⟩,⟨⟨Z284,(R Z1123 u94 94),(R u121 Z2102 121),Z3613⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2382,Z3921⟩,⟨(R (R Z675 u46 46) u142 142),(R Z1577 u29 29),(R (R Z2803 u120 120) u126 126),Z4004⟩,⟨(R u1 Z827 1),Z1831,(R Z3258 u125 125),(R Z4103 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4111 u100 100) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z859 u113 113),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3300⟩,⟨Z293,Z1129,Z2126,Z3644⟩,⟨Z460,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2392,Z3926⟩,⟨(R u110 Z693 110),(R u93 Z1583 93),(R Z2832 u51 51),Z4009⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4133,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u114 Z909 114),(R u101 (R Z1904 u69 69) 101),Z3352⟩,⟨(R u71 Z328 71),(R u71 Z1175 71),(R (R Z2195 u44 44) u171 171),Z3750⟩,⟨Z522,Z1389,Z2444,Z3949⟩,⟨(R u71 Z748 71),Z1609,(R u57 Z2920 57),(R Z4032 u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z1988 71) 101),Z3424⟩,⟨(R u71 Z361 71),(R u56 Z1201 56),Z2256,Z3854⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R u93 Z1494 93) u94 94),(R u116 (R u115 Z2625 115) 116),Z3969⟩,⟨Z774,(R Z1656 u94 94),(R u57 Z3011 57),(R Z4067 u100 100)⟩⟩,⟨⟨Z162,Z1089,Z2064,Z3505⟩,⟨(R Z436 u74 74),(R u121 (R u93 Z1268 93) 121),(R u110 Z2359 110),Z3910⟩,⟨(R u93 Z628 93),(R Z1521 u29 29),Z2753,(R Z3989 u84 84)⟩,⟨Z797,(R u114 Z1755 114),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,Z869,(R u37 Z1880 37),Z3317⟩,⟨(R u7 Z306 7),(R u7 Z1143 7),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3651⟩,⟨Z493,Z1341,Z2404,(R Z3936 u126 126)⟩,⟨(R u7 Z714 7),Z1588,(R u115 Z2850 115),Z4016⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4140,(R u1 Z44 1),(R u1 Z44 1)⟩,Z918,(R u37 Z1911 37),Z3380⟩,⟨(R u71 (R Z333 u69 69) 71),Z1184,Z2206,Z3756⟩,⟨Z529,Z1393,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3953⟩,⟨Z758,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z2924 57),Z4037⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1023,Z2011,Z3449⟩,⟨(R u71 Z368 71),Z1222,(R (R Z2275 u100 100) u124 124),Z3896⟩,⟨Z579,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u115 Z2639 115),Z3973⟩,⟨Z778,(R u37 (R u1 Z1666 1) 37),(R u121 Z3037 121),Z4071⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z1098 u150 150),(R u57 Z2076 57),Z3601⟩,⟨Z446,(R u121 Z1276 121),(R u110 Z2370 110),Z3914⟩,⟨(R Z647 u69 69),Z1559,(R u56 Z2767 56),(R (R Z3996 u84 84) u124 124)⟩,⟨Z801,Z1765,Z3226,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4119,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,(R u101 Z1890 101),Z3321⟩,⟨(R u7 Z315 7),(R u71 Z1158 71),(R (R Z2167 u74 74) u122 122),Z3666⟩,⟨Z500,(R (R Z1362 u28 28) u155 155),Z2414,(R Z3940 u84 84)⟩,⟨(R u7 Z723 7),(R u93 Z1592 93),(R u56 Z2869 56),Z4021⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4150 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u115 Z958 115),(R u110 (R u101 Z1939 101) 110),Z3386⟩,⟨(R u7 Z338 7),Z1193,Z2217,Z3773⟩,⟨Z540,Z1432,(R u110 Z2475 110),(R Z3960 u84 84)⟩,⟨Z764,Z1639,(R u121 Z2937 121),Z4041⟩⟩,⟨⟨Z153,Z1056,(R u56 Z2028 56),Z3472⟩,⟨(R u1 Z389 1),(R (R Z1234 u84 84) u120 120),(R u37 Z2294 37),(R Z3900 u84 84)⟩,⟨Z592,Z1513,(R u37 Z2706 37),(R Z3980 u84 84)⟩,⟨Z782,(R u101 (R u65 Z1692 65) 101),(R u121 Z3041 121),Z4078⟩⟩,⟨⟨Z264,Z1108,(R u121 Z2093 121),Z3608⟩,⟨Z452,Z1288,(R (R u110 Z2379 110) u126 126),Z3918⟩,⟨Z664,Z1571,(R Z2778 u50 50),Z4000⟩,⟨Z811,Z1819,(R (R Z3234 u64 64) u191 191),(R Z4100 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4129 u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u114 Z897 114),(R u101 Z1896 101),Z3325⟩,⟨(R u71 Z320 71),(R u71 Z1167 71),Z2188,Z3690⟩,⟨Z514,(R (R Z1366 u28 28) u155 155),Z2430,Z3945⟩,⟨(R u71 Z740 71),Z1598,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4025⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4166 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,Z973,(R u37 (R u7 Z1962 7) 37),Z3413⟩,⟨(R u7 Z342 7),(R u56 Z1197 56),Z2221,Z3821⟩,⟨Z547,(R (R Z1446 u84 84) u124 124),(R u116 (R u114 Z2580 114) 116),Z3965⟩,⟨Z770,Z1652,Z2999,(R Z4048 u126 126)⟩⟩,⟨⟨Z158,(R u93 Z1067 93),Z2033,Z3491⟩,⟨(R Z410 u137 137),(R u57 Z1245 57),(R u110 (R u101 Z2311 101) 110),Z3904⟩,⟨(R Z596 u74 74),Z1517,(R u101 Z2729 101),(R Z3985 u84 84)⟩,⟨Z790,Z1723,(R u57 Z3116 57),Z4082⟩⟩,⟨⟨Z285,(R Z1124 u94 94),(R u121 Z2106 121),Z3632⟩,⟨Z456,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2383,Z3922⟩,⟨(R (R Z676 u46 46) u142 142),(R Z1579 u29 29),Z2806,(R Z4005 u100 100)⟩,⟨(R Z833 u145 145),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z3259 u125 125),(R Z4104 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4112 u100 100) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,(R u37 Z1873 37),(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨(R Z295 u69 69),(R u7 Z1135 7),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3645⟩,⟨Z461,(R (R Z1338 u74 74) u122 122),Z2394,(R Z3933 u124 124)⟩,⟨(R (R Z699 u74 74) u94 94),Z1584,(R u115 Z2843 115),Z4010⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4137 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u114 Z910 114),Z1905,Z3353⟩,⟨(R u71 Z330 71),Z1177,Z2198,Z3752⟩,⟨Z523,Z1390,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3950⟩,⟨(R u71 Z749 71),Z1614,(R u57 Z2921 57),Z4033⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 (R u71 Z1997 71) 101),Z3425⟩,⟨(R u71 Z363 71),(R u56 Z1202 56),Z2262,Z3866⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R u93 Z1495 93) u94 94) u125 125),(R u116 (R u115 Z2626 115) 116),Z3970⟩,⟨Z775,Z1657,(R u57 Z3012 57),Z4068⟩⟩,⟨⟨Z163,Z1091,(R u57 Z2067 57),Z3545⟩,⟨Z441,(R u121 Z1270 121),(R u110 Z2362 110),Z3911⟩,⟨(R u93 Z631 93),(R Z1525 u29 29),(R u56 Z2755 56),(R Z3990 u84 84)⟩,⟨Z798,(R u114 Z1757 114),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,(R u37 Z1885 37),Z3318⟩,⟨(R u7 Z311 7),(R u7 Z1146 7),(R u110 Z2144 110),Z3661⟩,⟨Z496,Z1352,Z2406,Z3937⟩,⟨(R u7 Z716 7),Z1589,(R Z2856 u120 120),Z4017⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4144 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z919,(R u110 (R u101 Z1933 101) 110),Z3382⟩,⟨Z334,Z1187,Z2207,Z3757⟩,⟨Z532,Z1421,(R u110 Z2462 110),(R Z3957 u124 124)⟩,⟨Z759,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2925 57),(R Z4038 u100 100)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1050,Z2022,Z3469⟩,⟨(R u71 Z370 71),(R (R Z1230 u84 84) u120 120),Z2276,Z3897⟩,⟨Z580,(R (R u93 Z1499 93) u125 125),(R u115 (R Z2646 u113 113) 115),(R Z3977 u124 124)⟩,⟨Z779,(R u37 (R u1 Z1672 1) 37),(R u121 Z3038 121),Z4072⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z1100 u150 150),(R u57 Z2080 57),Z3602⟩,⟨Z447,(R u121 Z1277 121),(R u110 Z2373 110),(R Z3915 u100 100)⟩,⟨Z652,Z1560,(R u56 Z2768 56),(R (R Z3997 u84 84) u126 126)⟩,⟨Z803,(R Z1788 u51 51),Z3231,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4126 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z887 u50 50),(R u101 Z1891 101),Z3322⟩,⟨(R u7 Z316 7),(R u71 Z1161 71),Z2170,Z3668⟩,⟨Z503,(R (R Z1363 u28 28) u155 155),Z2418,Z3941⟩,⟨(R u7 Z725 7),(R u93 Z1594 93),(R u56 Z2875 56),(R Z4022 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4151 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u115 Z961 115),(R u110 (R u101 Z1940 101) 110),Z3388⟩,⟨(R u7 Z339 7),Z1194,Z2218,Z3774⟩,⟨Z541,(R (R Z1442 u84 84) u124 124),Z2486,Z3961⟩,⟨Z765,Z1649,(R u121 Z2938 121),Z4042⟩⟩,⟨⟨Z155,(R u93 Z1058 93),Z2029,Z3475⟩,⟨(R u1 Z395 1),Z1235,(R (R Z2299 u46 46) u173 173),Z3901⟩,⟨(R Z593 u74 74),Z1514,(R u37 Z2708 37),(R Z3981 u84 84)⟩,⟨Z785,(R u101 (R u65 Z1698 65) 101),(R u57 Z3106 57),(R Z4079 u100 100)⟩⟩,⟨⟨(R Z269 u5 5),Z1112,(R u121 Z2096 121),Z3610⟩,⟨Z453,Z1305,(R (R u110 Z2380 110) u126 126),Z3919⟩,⟨Z669,Z1572,(R u114 Z2786 114),Z4002⟩,⟨(R u1 Z814 1),Z1822,(R (R Z3235 u64 64) u191 191),Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4130,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u114 Z899 114),(R u101 Z1898 101),Z3327⟩,⟨(R u71 Z321 71),(R u71 Z1169 71),(R (R Z2191 u44 44) u171 171),Z3691⟩,⟨Z515,Z1373,Z2432,Z3946⟩,⟨(R u71 Z742 71),Z1604,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4026⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4167 u126 126),(R Z87 u74 74),(R Z87 u74 74)⟩,Z976,(R u37 (R u7 Z1971 7) 37),Z3415⟩,⟨(R u7 Z343 7),(R u56 Z1198 56),Z2222,Z3823⟩,⟨Z548,(R u93 Z1485 93),(R u116 (R u114 Z2583 114) 116),Z3966⟩,⟨Z771,(R Z1653 u94 94),(R u57 Z3000 57),Z4049⟩⟩,⟨⟨Z159,(R Z1072 u69 69),Z2052,Z3498⟩,⟨(R u65 Z424 65),(R u57 Z1250 57),(R u101 Z2317 101),Z3905⟩,⟨(R Z598 u74 74),Z1518,(R u101 Z2736 101),(R Z3986 u84 84)⟩,⟨Z794,Z1727,(R u57 Z3117 57),Z4083⟩⟩,⟨⟨Z287,(R Z1126 u94 94),(R u121 Z2109 121),Z3633⟩,⟨Z457,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2385,Z3923⟩,⟨Z680,(R u93 Z1580 93),(R u56 Z2808 56),Z4006⟩,⟨(R u65 Z840 65),(R (R Z1841 u52 52) u164 164),(R Z3260 u125 125),(R Z4105 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4113 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,Z865,(R u37 Z1875 37),(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨(R Z296 u69 69),(R u7 Z1137 7),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3647⟩,⟨Z462,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2398,(R Z3934 u124 124)⟩,⟨(R u7 Z710 7),Z1585,(R u115 Z2845 115),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4138 u126 126),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z911 u84 84),(R u37 Z1906 37),Z3359⟩,⟨(R u71 Z331 71),Z1182,Z2203,Z3753⟩,⟨Z525,Z1391,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3951⟩,⟨(R u71 Z751 71),Z1620,(R u57 Z2922 57),Z4035⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 (R u71 Z1999 71) 101),Z3427⟩,⟨(R u71 Z365 71),Z1203,(R (R Z2270 u100 100) u124 124),Z3868⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R u93 Z1496 93) u94 94) u125 125),(R u116 (R u115 Z2627 115) 116),Z3971⟩,⟨Z776,(R Z1658 u94 94),(R u57 Z3015 57),Z4069⟩⟩,⟨⟨Z164,Z1094,(R u57 Z2070 57),Z3598⟩,⟨Z443,(R u121 Z1271 121),(R u110 Z2366 110),Z3912⟩,⟨(R u93 Z635 93),Z1553,(R u56 Z2757 56),(R Z3991 u84 84)⟩,⟨Z799,(R u114 Z1758 114),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4117,(R u65 Z22 65),(R u65 Z22 65)⟩,Z876,(R u37 (R Z1888 u5 5) 37),Z3319⟩,⟨(R u7 Z312 7),(R u7 Z1148 7),(R u110 Z2148 110),Z3663⟩,⟨Z497,Z1353,Z2408,Z3938⟩,⟨(R u7 Z720 7),(R u93 Z1590 93),(R u56 Z2862 56),Z4019⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4145 u126 126),(R Z61 u130 130),(R Z61 u130 130)⟩,Z922,(R u110 (R u101 Z1936 101) 110),Z3384⟩,⟨(R u7 Z335 7),(R u56 Z1189 56),Z2209,Z3767⟩,⟨Z535,Z1423,(R u110 Z2464 110),(R Z3958 u126 126)⟩,⟨Z761,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2928 57),Z4039⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u93 Z1051 93),(R u56 Z2023 56),Z3470⟩,⟨Z386,(R (R Z1231 u84 84) u120 120),(R u37 Z2287 37),Z3898⟩,⟨Z582,Z1511,Z2700,(R Z3978 u126 126)⟩,⟨Z780,(R u37 (R u1 Z1677 1) 37),(R u121 (R u115 Z3039 115) 121),(R Z4076 u124 124)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z1103,(R u57 Z2083 57),Z3603⟩,⟨Z450,(R u121 (R u93 Z1279 93) 121),(R (R u110 Z2376 110) u126 126),(R Z3916 u100 100)⟩,⟨Z655,Z1562,(R u56 Z2769 56),(R Z3998 u84 84)⟩,⟨Z804,(R Z1791 u51 51),(R (R Z3232 u64 64) u191 191),(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4127 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z889 u50 50),(R u101 Z1892 101),Z3323⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1163 71),Z2181,Z3670⟩,⟨Z509,(R (R Z1364 u28 28) u155 155),Z2420,Z3942⟩,⟨(R Z728 u143 143),(R u93 Z1595 93),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4023⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4152,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z964 u84 84),(R u101 Z1941 101),Z3390⟩,⟨(R u7 Z340 7),(R u56 Z1195 56),Z2219,Z3810⟩,⟨Z545,(R (R Z1444 u84 84) u124 124),(R (R Z2511 u50 50) u51 51),Z3962⟩,⟨Z768,Z1650,(R u121 Z2944 121),Z4043⟩⟩,⟨⟨Z156,(R u93 Z1060 93),(R u56 Z2030 56),Z3488⟩,⟨(R u1 Z396 1),(R u57 Z1239 57),(R u110 (R u101 Z2304 101) 110),Z3902⟩,⟨(R Z594 u74 74),Z1515,(R u37 Z2712 37),(R Z3982 u84 84)⟩,⟨Z787,(R u101 (R u65 Z1703 65) 101),(R u57 Z3110 57),(R Z4080 u100 100)⟩⟩,⟨⟨(R Z272 u5 5),Z1121,(R u121 Z2100 121),Z3612⟩,⟨Z454,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R u110 Z2381 110) u126 126),Z3920⟩,⟨(R (R Z674 u46 46) u142 142),(R Z1574 u29 29),(R u114 Z2798 114),Z4003⟩,⟨(R u1 Z819 1),Z1825,(R (R Z3236 u64 64) u191 191),Z4102⟩⟩⟩,⟨⟨⟨⟨Z35,Z4131,Z35,Z35⟩,Z907,(R u101 Z1899 101),Z3328⟩,⟨(R u71 Z322 71),(R u71 Z1171 71),(R (R Z2193 u44 44) u171 171),Z3696⟩,⟨Z519,Z1381,Z2434,Z3947⟩,⟨(R u71 Z745 71),Z1606,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4027⟩⟩,⟨⟨Z88,Z982,(R u37 (R u7 Z1973 7) 37),Z3417⟩,⟨(R u7 Z344 7),Z1199,Z2250,Z3824⟩,⟨Z551,(R u93 Z1487 93),(R u114 Z2586 114),Z3967⟩,⟨Z772,(R Z1654 u94 94),(R u57 Z3002 57),Z4065⟩⟩,⟨⟨Z160,Z1076,(R (R Z2058 u100 100) u120 120),Z3500⟩,⟨(R u65 Z427 65),(R u57 Z1251 57),(R u101 Z2320 101),Z3906⟩,⟨Z599,Z1519,(R u101 Z2742 101),(R (R Z3987 u84 84) u100 100)⟩,⟨Z795,(R Z1735 u50 50),Z3167,Z4084⟩⟩,⟨⟨Z288,(R Z1127 u94 94),Z2112,Z3635⟩,⟨Z458,Z1316,Z2388,Z3924⟩,⟨(R u110 Z682 110),(R u93 Z1581 93),(R u56 Z2815 56),Z4007⟩,⟨(R u65 Z843 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z3261 u125 125),(R Z4106 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
