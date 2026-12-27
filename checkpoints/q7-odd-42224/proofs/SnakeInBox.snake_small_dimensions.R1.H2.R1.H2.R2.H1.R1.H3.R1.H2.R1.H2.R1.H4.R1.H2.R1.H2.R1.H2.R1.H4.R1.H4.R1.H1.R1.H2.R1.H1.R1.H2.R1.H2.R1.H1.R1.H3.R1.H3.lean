import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2295019 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 368677) (lf 16174948557) (lf 110621361574202983892762670)) (node (node (lf 112710479093893) (lf 1572999) (lf 112710479093893) (lf 112710479093893)) (lf 1062946280693858444) (lf 14564384921) (lf 974935)) (node (node (lf 954848893111279748) (lf 12886310956) (lf 954848893111279748) (lf 954848893111279748)) (lf 1531963) (lf 105784551419033653416149022) (lf 70927023743073)) (node (node (lf 6375596059) (lf 126458065109076) (lf 6375596059) (lf 6375596059)) (lf 13758931077) (lf 1908841) (lf 3211569))) (node (node (node (lf 4630618117) (lf 3457387) (lf 4630618117) (lf 4630618117)) (lf 127005338427555) (lf 14698569875) (lf 1974385)) (node (node (lf 2214731785) (lf 16912449543) (lf 2214731785) (lf 2214731785)) (lf 16040452267) (lf 14832853203) (lf 8523833451)) (node (node (lf 48929945346057) (lf 116560715481146) (lf 48929945346057) (lf 48929945346057)) (lf 9224227823600260169882) (lf 53332555800657) (lf 3514795)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (lf 1044949476048404616) (lf 7315742763) (lf 3391803))) (node (node (node (lf 73735) (lf 3473779) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 121510599237781) (lf 132507192107185)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 132503030849709) (lf 68725987057741) (lf 68727731888189)) (node (node (lf 50031738724379) (lf 16913006716) (lf 50031738724379) (lf 50031738724379)) (lf 69823216705567) (lf 1013431976446263456) (lf 3326223)) (node (lf 123705863938193) (lf 6241787981) (lf 7584194637) (lf 3342663))) (node (node (node (lf 11342520453) (lf 3408255) (lf 11342520453) (lf 11342520453)) (lf 1417261) (lf 8191327264458147414166) (lf 2023651)) (node (node (lf 46730922074117) (lf 139648446742556) (lf 46730922074117) (lf 46730922074117)) (lf 169328817504276) (lf 123709890928797) (lf 69827243663423)) (node (node (lf 85837127663781805736280084) (lf 14227767375) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115624206496) (lf 1603340847951921188) (lf 3440927)) (node (lf 12013838499) (lf 1695823) (lf 1135039063399416012) (lf 3539285)))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 1597573) (lf 1597573)) (lf 94569275629730) (lf 16174948497) (lf 140203907735783)) (node (node (lf 9961593105864873607174) (lf 1105999) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449485359) (lf 1777877) (lf 17114783975)) (node (node (lf 2080579607) (lf 116559775957036) (lf 2080579607) (lf 2080579607)) (lf 11585104750433446215706) (lf 140202833862815) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 123159664394326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1630279) (lf 7584161833) (lf 3391797))) (node (node (node (lf 78582687194285503361908741) (lf 3285391) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1384489) (lf 46734814781461) (lf 62129856913457)) (node (node (lf 5436219409) (lf 85772107743256) (lf 5436219409) (lf 5436219409)) (lf 8781505959783715651750) (lf 16846151899) (lf 8255135803)) (node (node (lf 10330573015638421454856) (lf 131953878499386) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 33539064438813) (lf 70925010280481) (lf 3211529)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 15906726115) (lf 3277117))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 972894631594852500) (lf 8892402629997261095088)) (node (node (lf 10403111059) (lf 92369446043676) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 68725718556701) (lf 14020102025499227422780)) (node (node (lf 10404369013426501156891) (lf 14362001475) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115691405487) (lf 876643) (lf 3375385)) (node (lf 123708011454617) (lf 7315628109) (lf 62129722466349) (lf 3260747))) (node (node (node (lf 6198790635083801870468) (lf 3539327) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 90673421238057828838834188) (lf 9076798001593970114710) (lf 2056403)) (node (node (lf 5704491029) (lf 11274838056) (lf 5704491029) (lf 5704491029)) (lf 169328817504276) (lf 139103053717709) (lf 115457138711704186634747966)) (node (node (lf 121506840682651) (lf 15033172047) (lf 121506840682651) (lf 121506840682651)) (lf 680003) (lf 1892455) (lf 3309863)) (node (lf 8338730055520019054755) (lf 909391) (lf 1135037413930401964) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3359079) (lf 1597587) (lf 1597587)) (lf 2751782947) (lf 6107603027) (lf 131407411994799)) (node (node (lf 1302663) (lf 14362001415) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 15101272217) (lf 2023641)) (node (node (lf 5838725143) (lf 131952938975276) (lf 5838725143) (lf 5838725143)) (lf 138001528610971) (lf 8265145767599913156766) (lf 3285391)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 8486466157489704943750) (lf 15638257833) (lf 3522869))) (node (node (node (lf 10000375941) (lf 3408241) (lf 10000375941) (lf 10000375941)) (lf 57727112224777) (lf 12544200349672429731908) (lf 62129722499121)) (node (node (lf 14026940553) (lf 12886147096) (lf 14026940553) (lf 14026940553)) (lf 26941055115281) (lf 53332555817045) (lf 16980598971)) (node (node (lf 10268893321) (lf 1597632) (lf 10268893321) (lf 10268893321)) (lf 8389107741) (lf 106390194929471083827036192) (lf 3195149)) (node (lf 123705863954589) (lf 1925325) (lf 16040943787) (lf 3350935))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 47834326425623) (lf 1007735)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 132504104607913) (lf 123709890978005) (lf 16980590828)) (node (node (lf 102814874558611) (lf 15435874371) (lf 102814874558611) (lf 102814874558611)) (lf 140200686117023) (lf 15504007331) (lf 3490073)) (node (lf 8265006124671624741008) (lf 15906513101) (lf 110016824881924623630434348) (lf 3178833))) (node (node (node (lf 42334217805837) (lf 10470088732) (lf 42334217805837) (lf 42334217805837)) (lf 130304007577771) (lf 53332287348761) (lf 1728691)) (node (node (lf 117108525670547) (lf 116559507521576) (lf 117108525670547) (lf 117108525670547)) (lf 170428463366166) (lf 9298167940976811344076) (lf 115457101795695841518534718)) (node (node (lf 720662262378037388) (lf 16107044943) (lf 720662262378037388) (lf 720662262378037388)) (lf 1728707) (lf 108203214755541699262988326) (lf 3506473)) (node (lf 2751766563) (lf 1958095) (lf 69826572574827) (lf 3277149)))) (node (node (node (node (lf 872488965) (lf 3506535) (lf 872488965) (lf 872488965)) (lf 6912598055) (lf 14698586323) (lf 8855513644349823500462)) (node (node (lf 1695919) (lf 15435874311) (lf 1695919) (lf 1695919)) (lf 12819243183) (lf 6241869851) (lf 8523849851)) (node (node (lf 963857191877664902) (lf 12482797626) (lf 963857191877664902) (lf 963857191877664902)) (lf 1126004372998078634) (lf 1843297) (lf 3416479)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 14564253833) (lf 16175145129) (lf 3473719))) (node (node (node (lf 13221666949) (lf 3539313) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331913224) (lf 12544200349672429617172) (lf 111225344864161882050265136)) (node (node (lf 1204243) (lf 13892780056) (lf 1204243) (lf 1204243)) (lf 11215841098488869093392) (lf 68725718605853) (lf 16846250171)) (node (node (lf 7969714099905612644488) (lf 14362869846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341807) (lf 123710025212065) (lf 3211535)) (node (lf 88521223381137) (lf 1925339) (lf 68727060930667) (lf 3227973))) (node (node (node (lf 9739988966106397196292) (lf 3506557) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 129205167055019) (lf 103367511432038939215052822) (lf 1007699)) (node (node (lf 5704425491) (lf 123155772080156) (lf 5704425491) (lf 5704425491)) (lf 12550824099) (lf 121510733455517) (lf 2089087)) (node (node (lf 120409073868947) (lf 16912449603) (lf 120409073868947) (lf 120409073868947)) (lf 1144019871287591070) (lf 7315726405) (lf 3277083)) (node (lf 6644097059) (lf 15906611405) (lf 139104396091597) (lf 3391829))) (node (node (node (lf 86321394720901) (lf 11543830572) (lf 86321394720901) (lf 86321394720901)) (lf 792728653582860428) (lf 14564384981) (lf 8523800663)) (node (node (lf 117108525670533) (lf 131952670539816) (lf 117108525670533) (lf 117108525670533)) (lf 1581225) (lf 69825498701915) (lf 1148555359906676926)) (node (node (lf 990879889489035404) (lf 17046683727) (lf 990879889489035404) (lf 990879889489035404)) (lf 5167947781) (lf 8781695141208057757862) (lf 3309867)) (node (lf 3020234789) (lf 62128917192721) (lf 61030076833839) (lf 3375457))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 1106053) (lf 1106053)) (lf 303109) (lf 132505178579089) (lf 132507192090855)) (node (node (lf 112711552966797) (lf 1105987) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 15101272277) (lf 2089207)) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (lf 67624193466427) (lf 105785658228184424664121374) (lf 70926889525345)) (node (node (lf 4228112407) (lf 131955623329876) (lf 4228112407) (lf 4228112407)) (lf 14295801989) (lf 7584161895) (lf 3244337))) (node (node (node (lf 2483200005) (lf 3195245) (lf 2483200005) (lf 2483200005)) (lf 783718705347707014) (lf 8043744303020015894674) (lf 62129856946257)) (node (node (lf 3288473609) (lf 16912539772) (lf 3288473609) (lf 3288473609)) (lf 12819226791) (lf 16846135515) (lf 8523833435)) (node (node (lf 10330320810210796666888) (lf 117660227125306) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 4094124077) (lf 70925010313305) (lf 3547567)) (node (node (lf 53328528793625) (lf 139654083887216) (lf 53328528793625) (lf 53328528793625)) (lf 1044953874094915720) (lf 7449960491) (lf 3440955))) (node (node (node (lf 188423) (lf 3506547) (lf 188423) (lf 188423)) (lf 32438747504683) (lf 121510330671253) (lf 132507057856689)) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (lf 132504104607919) (lf 53332555702301) (lf 70926889492541)) (node (node (lf 50029859659795) (lf 17047224446) (lf 50029859659795) (lf 50029859659795)) (lf 8523341871) (lf 1013430876934635680) (lf 3358995)) (node (lf 123708011454621) (lf 6241755205) (lf 7584194605) (lf 3162443))) (node (node (node (lf 10268844169) (lf 3441023) (lf 10268844169) (lf 10268844169)) (lf 59926672416811) (lf 9076798002144061571222) (lf 2023635)) (node (node (lf 5704458261) (lf 94569274638376) (lf 5704458261) (lf 5704458261)) (lf 20670021668) (lf 139103322218701) (lf 69827243532351)) (node (node (lf 85837127663781805736230924) (lf 14228774996) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1597507) (lf 1603338648525766692) (lf 3178785)) (node (lf 15235063971) (lf 663631) (lf 1135039063399415980) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (lf 92370051022980) (lf 8855446076609906966672) (lf 132507192058031)) (node (node (lf 1187975) (lf 1695879) (lf 1187975) (lf 1187975)) (lf 3154468903) (lf 14564368537) (lf 17114783959)) (node (node (lf 5838675991) (lf 117659287601196) (lf 5838675991) (lf 5838675991)) (lf 11585104751532957843482) (lf 140202699612375) (lf 3195139)) (node (node (lf 10805829787) (lf 126458199326806) (lf 10805829787) (lf 10805829787)) (lf 12027664488512300269574) (lf 16175145191) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3309935) (lf 10000343173) (lf 10000343173)) (lf 22542605918217) (lf 51133264076869) (lf 70926084202545)) (node (node (lf 10805715085) (lf 92369177608216) (lf 10805715085) (lf 10805715085)) (lf 1450033) (lf 14967070875) (lf 17114833147)) (node (node (lf 10330573015638421438472) (lf 138550948364346) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723570860061) (lf 106390194929471084095537232) (lf 3227913)) (node (lf 10625473221738958618640) (lf 1695949) (lf 16846266603) (lf 3309885))) (node (node (node (lf 1237127) (lf 3187075) (lf 1237127) (lf 1237127)) (lf 10994520702001000833058) (lf 990909030104334484) (lf 1085498367919390896)) (node (node (lf 12013723795) (lf 94568469331996) (lf 12013723795) (lf 12013723795)) (lf 106114751766673) (lf 68725718491165) (lf 14020088513050138345532)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691405471) (lf 811043) (lf 3408153)) (node (lf 123708011454609) (lf 100344827939109294114897932) (lf 8389501005) (lf 3293515))) (node (node (node (lf 1155085) (lf 3211649) (lf 1155085) (lf 1155085)) (lf 90673421238059478307602444) (lf 1777753) (lf 2056371)) (node (node (lf 5704425477) (lf 13087604776) (lf 5704425477) (lf 5704425477)) (lf 169328817504276) (lf 121510330736797) (lf 115457138711704186634616894)) (node (node (lf 86322065875085) (lf 15034081376) (lf 86322065875085) (lf 86322065875085)) (lf 811075) (lf 61029808365639) (lf 3375401)) (node (lf 1351717) (lf 1712335) (lf 1135039063399170220) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3408231) (lf 1597603) (lf 1597603)) (lf 3154452519) (lf 5704933395) (lf 140203773485231)) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 1777817) (lf 1908953)) (node (node (lf 87421443301523) (lf 138550008840236) (lf 87421443301523) (lf 87421443301523)) (lf 102816351084699) (lf 9371954918371161129118) (lf 3293443)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (lf 15637995717) (lf 15638257833) (lf 3359031))) (node (node (node (lf 11074117765) (lf 3441009) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331929636) (lf 12544200349672429731860) (lf 62129454063665)) (node (node (lf 11879587985) (lf 10201096216) (lf 11879587985) (lf 11879587985)) (lf 62125695672361) (lf 68725987057755) (lf 17114816747)) (node (node (lf 10268876937) (lf 1572943) (lf 10268876937) (lf 10268876937)) (lf 68723570745373) (lf 106390194929469984315408416) (lf 3260685)) (node (lf 106113677910169) (lf 1794255) (lf 9224444023324234498218) (lf 3547567))) (node (node (node (lf 22541129293829) (lf 3416479) (lf 22541129293829) (lf 22541129293829)) (lf 102815948431523) (lf 103367511432038939215151174) (lf 974947)) (node (node (lf 1677893651) (lf 13892812828) (lf 1677893651) (lf 1677893651)) (lf 132504104607889) (lf 139103322218715) (lf 16980590812)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866543) (lf 15772442787) (lf 3522841)) (node (lf 1335331) (lf 14832738501) (lf 139104396091627) (lf 3244369))) (node (node (node (lf 9887652997286160605188) (lf 11274616839) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 130303739125925) (lf 53332287332377) (lf 1126035161941164210)) (node (node (lf 86321931657349) (lf 117659019165736) (lf 86321931657349) (lf 86321931657349)) (lf 170432221659174) (lf 8265136760400524181660) (lf 1148555360443678942)) (node (node (lf 990879889489084564) (lf 16107823216) (lf 990879889489084564) (lf 990879889489084564)) (lf 1859779) (lf 108203214782563847118569510) (lf 3522857)) (node (lf 303139) (lf 1712209) (lf 69826572574823) (lf 3211615)))) (node (node (node (node (lf 1409359877) (lf 3539303) (lf 1409359877) (lf 1409359877)) (lf 88859811084653856798556166) (lf 14295916691) (lf 9372026984762365821102)) (node (node (lf 927837191354318982) (lf 15436144742) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040468655) (lf 6376087579) (lf 8389615723)) (node (node (lf 963857191810515078) (lf 13087752250) (lf 963857191810515078) (lf 963857191810515078)) (lf 1126004372998078618) (lf 53332690051161) (lf 3449251)) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (lf 15638077637) (lf 1908905) (lf 3506487))) (node (node (node (lf 13221798021) (lf 3359091) (lf 13221798021) (lf 13221798021)) (lf 11879653543) (lf 119311307530389) (lf 111225898279995991998988336)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 11216124826914795126800) (lf 53332555767885) (lf 16846119099)) (node (node (lf 1269787) (lf 15033958496) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 1013431976714764496) (lf 3244303)) (node (lf 106113677893785) (lf 1053962173398220994) (lf 8389501035) (lf 3211591))) (node (node (node (lf 9740061023700435124228) (lf 3539325) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 129205167022243) (lf 103367511432038389123694614) (lf 811091)) (node (node (lf 1946361877) (lf 126454307012636) (lf 1946361877) (lf 1946361877)) (lf 12550824083) (lf 139103053766813) (lf 70927023825007)) (node (node (lf 981871590655615122) (lf 16913031292) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953575601) (lf 7046996005) (lf 3326235)) (node (lf 10699552938607316860963) (lf 14832738445) (lf 139104396091565) (lf 3424597))) (node (node (node (lf 95117487743109) (lf 12482723847) (lf 95117487743109) (lf 95117487743109)) (lf 1062946280693907620) (lf 15101272279) (lf 1040503)) (node (node (lf 702645114753925252) (lf 138549740404776) (lf 702645114753925252) (lf 702645114753925252)) (lf 1581209) (lf 69825498701911) (lf 1148553160883421374)) (node (node (lf 4228128799) (lf 17047347326) (lf 4228128799) (lf 4228128799)) (lf 5704818693) (lf 9076843046387410583718) (lf 3440941)) (node (lf 2751766533) (lf 12396644407632502292496) (lf 69826438291503) (lf 3408225))))) (node (node (node (node (node (lf 1204357) (lf 3375461) (lf 1204357) (lf 1204357)) (lf 95119098552483) (lf 16175079633) (lf 140203907735787)) (node (node (lf 918828891648401540) (lf 1597575) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288719399) (lf 15101272277) (lf 2023655)) (node (node (lf 1677910035) (lf 13087637548) (lf 1677910035) (lf 1677910035)) (lf 11585104751533025091626) (lf 140202833862875) (lf 1729453183866896480)) (node (node (lf 6375596055) (lf 138552693194836) (lf 6375596055) (lf 6375596055)) (lf 117111747289221) (lf 7047274537) (lf 3309873))) (node (node (node (lf 4630683653) (lf 3211631) (lf 4630683653) (lf 4630683653)) (lf 1035920284480454790) (lf 1744981) (lf 62129856946225)) (node (node (lf 5435957257) (lf 17046683655) (lf 5435957257) (lf 5435957257)) (lf 16040452263) (lf 14832853147) (lf 8523833403)) (node (node (lf 10330573015638421454868) (lf 123157785346106) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 4094124061) (lf 53332555735073) (lf 3383707)) (node (node (lf 18143888220177) (lf 139654889193596) (lf 18143888220177) (lf 18143888220177)) (lf 1044953874766020744) (lf 109412288176133265261609002) (lf 3195197))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (lf 32438613270563) (lf 990910679573217476) (lf 1085498367919587536)) (node (node (lf 12013707411) (lf 138548666662936) (lf 12013707411) (lf 12013707411)) (lf 106114751766697) (lf 68725987057693) (lf 14020102025499227553884)) (node (node (lf 50031738707987) (lf 14227767363) (lf 50031738707987) (lf 50031738707987)) (lf 8523341855) (lf 1859683) (lf 3391763)) (node (lf 106113677861009) (lf 7315497029) (lf 68727060930637) (lf 3195211))) (node (node (node (lf 11342585993) (lf 3473791) (lf 11342585993) (lf 11342585993)) (lf 59927477755949) (lf 9076770979996205891734) (lf 2023603)) (node (node (lf 1946329093) (lf 102265856147496) (lf 1946329093) (lf 1946329093)) (lf 20670021652) (lf 123709890863261) (lf 69826438225983)) (node (node (lf 88521223397525) (lf 14362001487) (lf 88521223397525) (lf 88521223397525)) (lf 565315) (lf 1603340847549022244) (lf 3359011)) (node (lf 11476983971) (lf 647239) (lf 1080994218401956012) (lf 3408215)))) (node (node (node (node (lf 1335431) (lf 3506533) (lf 1335431) (lf 1335431)) (lf 94569275629700) (lf 1728595) (lf 140203907735727)) (node (node (lf 1302673) (lf 14227767303) (lf 1302673) (lf 1302673)) (lf 4228243499) (lf 14564368537) (lf 16577781975)) (node (node (lf 2080563219) (lf 123156845821996) (lf 2080563219) (lf 2080563219)) (lf 105015911276699) (lf 140202699612319) (lf 3227907)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 12027736546106338197510) (lf 16175145191) (lf 3473717))) (node (node (node (lf 11074084997) (lf 3342703) (lf 11074084997) (lf 11074084997)) (lf 57727112241189) (lf 48933972254741) (lf 62129856716849)) (node (node (lf 10805715081) (lf 94568200896536) (lf 10805715081) (lf 10805715081)) (lf 62125695688749) (lf 9224371956933029675162) (lf 16980599019)) (node (node (lf 88520954929301) (lf 139650460008506) (lf 88520954929301) (lf 88520954929301)) (lf 4094009373) (lf 106390194929471084095537184) (lf 3326217)) (node (lf 10625756950164884652048) (lf 1679555) (lf 15906726059) (lf 3326269))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (lf 10994736874783114616866) (lf 990910679573102740) (lf 1085498367650955440)) (node (node (lf 14161240211) (lf 102265050841116) (lf 14161240211) (lf 14161240211)) (lf 132504104607917) (lf 105180088500219139439820828) (lf 14020102025498287898684)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117051) (lf 6913024035) (lf 3424537)) (node (lf 7084274890716363292816) (lf 14027432133) (lf 8389500973) (lf 3342667))) (node (node (node (lf 24740957921293) (lf 10200743943) (lf 24740957921293) (lf 24740957921293)) (lf 97318390292645) (lf 53332287348821) (lf 1859795)) (node (node (lf 86321931657363) (lf 11274936360) (lf 86321931657363) (lf 86321931657363)) (lf 4228177943) (lf 139103053717661) (lf 115457138711704186097745982)) (node (node (lf 121506572230805) (lf 15435874383) (lf 121506572230805) (lf 121506572230805)) (lf 1614019) (lf 108203214782563847118798918) (lf 3408169)) (node (lf 24741763391523) (lf 1695943) (lf 1957999) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3424615) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912548903) (lf 5839151123) (lf 140203773452463)) (node (node (lf 1433759) (lf 15033171975) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 1794139) (lf 16510681304)) (node (node (lf 118207768879251) (lf 139649520484396) (lf 118207768879251) (lf 118207768879251)) (lf 138001260044443) (lf 9371954918370892693662) (lf 3326211)) (node (node (lf 12819095707) (lf 131956428636256) (lf 12819095707) (lf 12819095707)) (lf 14564335815) (lf 1974505) (lf 3408183))) (node (node (node (lf 13221601413) (lf 3457393) (lf 13221601413) (lf 13221601413)) (lf 10920940888539839889416) (lf 12544182333624451366932) (lf 111225898279995991999184976)) (node (node (lf 14027202705) (lf 13087473688) (lf 14027202705) (lf 14027202705)) (lf 62125695672337) (lf 53332555816989) (lf 17114816731)) (node (node (lf 14563877013) (lf 1695936) (lf 14563877013) (lf 14563877013)) (lf 11658900734477227884572) (lf 123710025212121) (lf 3326221)) (node (lf 123705863954585) (lf 1925327) (lf 1941613) (lf 3178821))) (node (node (node (lf 22541666164741) (lf 3441021) (lf 22541666164741) (lf 22541666164741)) (lf 129205167038635) (lf 103367511432038939215151126) (lf 974931)) (node (node (lf 46730922074131) (lf 116558702215196) (lf 46730922074131) (lf 46730922074131)) (lf 8855234388183685070992) (lf 123709890977949) (lf 139105000063196)) (node (node (lf 102815008776339) (lf 16107044931) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 7315677253) (lf 3195163)) (node (lf 2617548835) (lf 15906480325) (lf 132507057873069) (lf 3342673))) (node (node (node (lf 9887797112474236461060) (lf 11275395112) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304007577765) (lf 123709622509781) (lf 2023543)) (node (node (lf 117108525703317) (lf 123156577386536) (lf 117108525703317) (lf 117108525703317)) (lf 170432221659158) (lf 9298167940976811278492) (lf 1148555360443678910)) (node (node (lf 990879889489084556) (lf 16912449615) (lf 990879889489084556) (lf 990879889489084556)) (lf 1613893) (lf 9076870068535266394310) (lf 3195179)) (node (lf 3020234789) (lf 62128917192781) (lf 62129856897071) (lf 3277151)))) (node (node (node (node (lf 2483101701) (lf 3359083) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 14698602707) (lf 9372026984762097385646)) (node (node (lf 1187857) (lf 16107044871) (lf 1187857) (lf 1187857)) (lf 11745452199) (lf 104576584825608357357961242) (lf 8389615707)) (node (node (lf 1253401) (lf 12482895930) (lf 1253401) (lf 1253401)) (lf 1126004372998013082) (lf 70925010329693) (lf 3457285)) (node (node (lf 14966841503) (lf 138553901154406) (lf 14966841503) (lf 14966841503)) (lf 1044953874766020804) (lf 1925227) (lf 3522871))) (node (node (node (lf 7231862348606289805445) (lf 3391859) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11342749833) (lf 121510330785989) (lf 111225898279995991730552880)) (node (node (lf 1812127763) (lf 117657945423896) (lf 1812127763) (lf 1812127763)) (lf 97318524526761) (lf 68725987057749) (lf 2072701)) (node (node (lf 32437673631771) (lf 15436611686) (lf 32437673631771) (lf 32437673631771)) (lf 8523341883) (lf 8302034753247350751392) (lf 3260687)) (node (lf 123705863938201) (lf 1679437) (lf 7315742765) (lf 3227975))) (node (node (node (lf 9731907717) (lf 3359103) (lf 9731907717) (lf 9731907717)) (lf 1053937981860438178) (lf 122610110882003) (lf 1666398940256026706)) (node (node (lf 46731190542357) (lf 131951865233436) (lf 46731190542357) (lf 46731190542357)) (lf 102266595197074) (lf 123709890928845) (lf 70927023726655)) (node (node (lf 981886983952621714) (lf 17046683715) (lf 981886983952621714) (lf 981886983952621714)) (lf 12953575585) (lf 7315431461) (lf 3440925)) (node (lf 11208532131) (lf 15906480269) (lf 132507057627309) (lf 3473749))) (node (node (node (lf 95118293082253) (lf 12483354682) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693907596) (lf 15101272279) (lf 7986798679)) (node (node (lf 954848893111279762) (lf 139649252048936) (lf 954848893111279762) (lf 954848893111279762)) (lf 1384601) (lf 69825498701855) (lf 70927023841393)) (node (node (lf 2080595991) (lf 117661971955796) (lf 2080595991) (lf 2080595991)) (lf 11953868503918561476612) (lf 9076870068535266164902) (lf 3457325)) (node (lf 335909) (lf 12396716465226540220432) (lf 110620845065368920025317422) (lf 3440993))))) (node (node (node (node (node (lf 1335429) (lf 3391845) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 15101206673) (lf 132507192090799)) (node (node (lf 385041) (lf 1695751) (lf 385041) (lf 385041)) (lf 4228259887) (lf 123709622493337) (lf 2023639)) (node (node (lf 47830433718291) (lf 13892943916) (lf 47830433718291) (lf 47830433718291)) (lf 11585104751533025091610) (lf 140202833862871) (lf 3162371)) (node (node (lf 6375858207) (lf 139652204838996) (lf 6375858207) (lf 6375858207)) (lf 954875284410613892) (lf 62129454243881) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3260783) (lf 4630814725) (lf 4630814725)) (lf 1035923583082487942) (lf 51132995625029) (lf 62129856913489)) (node (node (lf 5436088337) (lf 17046757502) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 14967070931) (lf 8255266875)) (node (node (lf 10330573011789929414664) (lf 126456320278586) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 8389107771) (lf 70925010313249) (lf 3178761)) (node (lf 53328528777241) (lf 1044953874766004360) (lf 16040960235) (lf 3244349))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 990910679573217428) (lf 1085498367919587504)) (node (node (lf 14161191059) (lf 139648178307096) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 68725718556749) (lf 14020102025499227553852)) (node (node (lf 10404368998033204142098) (lf 14228676692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11732696719070832476190) (lf 843875) (lf 3490067)) (node (lf 123705863905425) (lf 5167947789) (lf 68727060930605) (lf 3244363))) (node (node (node (lf 11342651529) (lf 3506559) (lf 11342651529) (lf 11342651529)) (lf 90673421238059478307651620) (lf 9076798002144061472918) (lf 2056419)) (node (node (lf 46731190509573) (lf 12886278184) (lf 46731190509573) (lf 46731190509573)) (lf 20669825044) (lf 139103322218653) (lf 115457138711704186634747998)) (node (node (lf 88521223397517) (lf 14362992726) (lf 88521223397517) (lf 88521223397517)) (lf 581699) (lf 1603340847951675428) (lf 3211559)) (node (lf 15235113123) (lf 778319) (lf 9298240007368015970476) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 5839167571) (lf 140203773485287)) (node (node (lf 1433745) (lf 14228185172) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 1843417) (lf 2023657)) (node (node (lf 5838659603) (lf 126455380754476) (lf 5838659603) (lf 5838659603)) (lf 105015911211163) (lf 140202699579551) (lf 3252619)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 15503909063) (lf 1908967) (lf 3506485))) (node (node (node (lf 13221568645) (lf 3375473) (lf 13221568645) (lf 13221568645)) (lf 57727112241161) (lf 51132995510293) (lf 70926084186161)) (node (node (lf 11879456905) (lf 102264782405656) (lf 11879456905) (lf 11879456905)) (lf 62125695688745) (lf 1810525) (lf 16980599003)) (node (node (lf 10805780631) (lf 1572931) (lf 10805780631) (lf 10805780631)) (lf 8389107757) (lf 106390194929471084095471648) (lf 3178765)) (node (lf 106113677910173) (lf 1794253) (lf 16040943843) (lf 3277119))) (node (node (node (lf 1630343) (lf 3375485) (lf 1630343) (lf 1630343)) (lf 10994736881380318601250) (lf 1761367) (lf 1085497268139327664)) (node (node (lf 7748434236364146507923) (lf 12886179868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 105181121531399715726917660) (lf 139105000063196)) (node (node (lf 120407194837147) (lf 15033983072) (lf 120407194837147) (lf 120407194837147)) (lf 140200686117039) (lf 15772475619) (lf 3473689)) (node (lf 8264866511433774596240) (lf 14832771277) (lf 7315497005) (lf 3457357))) (node (node (node (lf 24740957888517) (lf 10201653272) (lf 24740957888517) (lf 24740957888517)) (lf 97318390292621) (lf 48934106603545) (lf 1859763)) (node (node (lf 117108257235091) (lf 13892911144) (lf 117108257235091) (lf 117108257235091)) (lf 7986470951) (lf 139103053652125) (lf 115457138711701987074490430)) (node (node (lf 121506572230797) (lf 15436734566) (lf 121506572230797) (lf 121506572230797)) (lf 1630403) (lf 108203214782563847118798886) (lf 3457321)) (node (lf 2751766563) (lf 1827023) (lf 62129856929895) (lf 3359067)))) (node (node (node (node (lf 1089541) (lf 3457383) (lf 1089541) (lf 1089541)) (lf 6912532515) (lf 14430150867) (lf 9372026984762366017742)) (node (node (lf 1695903) (lf 15033491552) (lf 1695903) (lf 1695903)) (lf 11879702695) (lf 6376104027) (lf 2056315)) (node (node (lf 711652314142883974) (lf 12886425658) (lf 711652314142883974) (lf 711652314142883974)) (lf 855786745484361882) (lf 9371950412022486253726) (lf 3350935)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 15638077639) (lf 16175145129) (lf 3424567))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (lf 10920940892388331929608) (lf 12544200348022960848916) (lf 111225898279995991999184944)) (node (node (lf 7674638256168252833928) (lf 10201194520) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695639569) (lf 68725718605909) (lf 17114816699)) (node (node (lf 10805780617) (lf 14228652116) (lf 10805780617) (lf 10805780617)) (lf 1564735) (lf 123710025212113) (lf 3162383)) (node (lf 123708011454623) (lf 1794243) (lf 7584194667) (lf 3195205))) (node (node (node (lf 22541666230281) (lf 3473789) (lf 22541666230281) (lf 22541666230281)) (lf 102816082649251) (lf 103367511405016791359471638) (lf 1007715)) (node (node (lf 46731190509587) (lf 117658213859356) (lf 46731190509587) (lf 46731190509587)) (lf 8855301943827497287824) (lf 139103053766869) (lf 16980476124)) (node (node (lf 120409073901723) (lf 16107724912) (lf 120409073901723) (lf 120409073901723)) (lf 864796144299262110) (lf 6644342821) (lf 3244315)) (node (lf 2886000675) (lf 13758931085) (lf 139104127639725) (lf 3375445))) (node (node (node (lf 9887797121271134814221) (lf 11543085063) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 130303739076749) (lf 14564384981) (lf 8523800679)) (node (node (lf 117108257235077) (lf 126455112319016) (lf 117108257235077) (lf 117108257235077)) (lf 170432221462550) (lf 1826911) (lf 1148555360443547838)) (node (node (lf 990878240020267148) (lf 16913129596) (lf 990878240020267148) (lf 990878240020267148)) (lf 5704884293) (lf 9076870068535266394278) (lf 3244331)) (node (lf 24741763391493) (lf 53331750395921) (lf 69826572574767) (lf 3318163)))) (node (node (node (node (lf 4630585349) (lf 3391851) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 14430134419) (lf 9372022478413690945710)) (node (node (lf 1140957193) (lf 16107233392) (lf 1140957193) (lf 1140957193)) (lf 12819226795) (lf 14967087323) (lf 8389615675)) (node (node (lf 13745439023113) (lf 13893058618) (lf 13745439023113) (lf 13745439023113)) (lf 1126002723126591642) (lf 53332690051105) (lf 3482023)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 972891882010476680) (lf 7449976939) (lf 3359035))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 117112149942421) (lf 111225898279994892218925104)) (node (node (lf 10109185061857406386195) (lf 123155503644696) (lf 10109185061857406386195) (lf 10109185061857406386195)) (lf 106114751783085) (lf 53332555767837) (lf 68727732019261)) (node (node (lf 32437539397651) (lf 16107700336) (lf 32437539397651) (lf 32437539397651)) (lf 69823216705583) (lf 1013431976714764448) (lf 3293455)) (node (lf 106113677893777) (lf 5436448837) (lf 8389533805) (lf 3260743))) (node (node (node (lf 10268778629) (lf 3383707) (lf 10268778629) (lf 10268778629)) (lf 1053944579064422562) (lf 9076798002144061571270) (lf 2056439)) (node (node (lf 1677893637) (lf 138548935098396) (lf 1677893637) (lf 1677893637)) (lf 4093943829) (lf 139103322218709) (lf 69827243663455)) (node (node (lf 1286173) (lf 17047249022) (lf 1286173) (lf 1286173)) (lf 12953460897) (lf 1603340847951921220) (lf 3490077)) (node (lf 11476967587) (lf 8707854109071898083468) (lf 139104127393965) (lf 3490133))) (node (node (node (lf 95118293049477) (lf 1572871) (lf 95118293049477) (lf 95118293049477)) (lf 1062944631225090188) (lf 1777879) (lf 974951)) (node (node (lf 954846693886673028) (lf 102266124582956) (lf 954846693886673028) (lf 954846693886673028)) (lf 12886278296) (lf 69825364451415) (lf 70927023841377)) (node (node (lf 4228112411) (lf 123159530176596) (lf 4228112411) (lf 4228112411)) (lf 14295867589) (lf 9076870067985174806694) (lf 3178801)) (node (lf 2751766533) (lf 15101206733) (lf 110621361578709332567638062) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p2295019 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f42314b0188f2118a57fc2e515fb27b42194afb898a1b223e6c7cd07512be617289f302452bde23980e315e927c60fe858904711e2623980e3025627c43c447218a8e161456087210ac12bd60958af393e60b92578c5b50da911a627684468733118c1cc846894bb0c9c52e4aef87f2028c31f40678926166c03383a295db12f42194aeb8cb210ca574c109020a270a573c1fd05cd292619382e48f131e24173476f94921dba572c47f08c52b8e3638a110c7d2b86085868105e929e61a5814d062d295e16582bf01351dfe15c877f0111202e52b880a8ea716fc363474d90921d32391c7230ea51ce639c808893771aac38c898712be25ec53c837f0d56257c4bd8719130e1ab44dd86690912111256fc9f302552b762a3856c95b326fc17449b185f2250a4d3c8c710230bec4a147e385aa0d82392c7250d02042c4d847df8b1e1a5238fc71f0edd1f4604487d110961cda3e3c7c707511f664f887d88e43201c3b647198d56257c4bd8a790cbe20442da85df15b224543c387890f1a1e3c10087250e321c7c39087e30e96202c3ef89a70d2a11ac23f848f092626444cc88c7081e1a04071810b0866115456ac51f0249269e2c0858f134e1582408c6ab1022250a566c0510471269e2a3899e90231aac35686b1125a257c4bd8a7915aa19a432f89a711c203a417287870f121e3c3928719100220443a587df05f6231c36b84af09c6266423981a70866049432a865b081e040c4c8847f0d2a298c23282f90b02267c1c48acd11f9269e4d386d695b70bec4634ad98d621aac496895f12f629e435685df15aa278448a4ad781c610d256ac97b12be0c9419188e1122a269c569c5df0dad07de0fb82388f931fc4388c3a90e221f22568c08305012b3e109833905e52b3610a85708ea320043a8471b8f161e3438d871f10aa202c36586570ac12b2e19189e4838f095413f41b5836a071a552c6850b1e2a92564c67f042a0bca563c5810abe159c2a3820103fa243c2c888e2958b010c02282f69587158432b86c69583161410a8232956f135c55b4abf81c60baa106c85f0fc50826104800704192af619782e295770f642d683ba95731adc332868906320c6c12a81970c321be23d7c73d10521eba55bc419089527be4f7879e956b27144274ab381ee1122558c6670de91f0e16982c301351c2638487c307512abe2f984fb0dd92ab62a3856095571a643634aa990922152553c5a70c360a9c1508318954b0e3c531866d0af52a8e0cb84ab0a251bbe20784548ddb1bbc32886ec95431a941824a9f8cae158c54ec9bf05c52a6e0dd81bd12752a6642a87db90921f6a54bc67b067a0bd254ac5f30c692a4e3e283a89523142437b475f8e421d7a547c35306aa026a546c5070d161bda545c66908c52a26129831e950f03d4542c4ed082e111a526c34914992a0e27d86ea94d3062c0c7c31b063e063c53442bd857a026a540c48b01ea04e253fc5950d2929f635586d294f70ffc2a14a798d5a1abc1dd4a77893612642974a75869e0d4404d4a738e0612f42994a7193da10d2537c6830d2929b64f682e894d70b6c16c801494d30a7c04d41cd8a76150c0c881cc94cf0f541e986ce94cb1aac36747bf90521efa531c38f0d1a1192530c6990b9a1b1a52fc1e50641297634f86c894b71a14343839094ab29541e64a598cbe0c6a52bc83710ad29561d283a306fe102a529c01514a30db41b783a2949f0b9c4df8562949b0d2c04d4a4b8532063c04d4a498e3e1e32523c3eb07da0e923bec8370ef92916418880790a6201a521c34d063529062ed86d0879b0e941d183cd070d28fe38d87fc947b0cc42628162947710143274a3985fa0be44584755909a1d5251bc78b10921dea50aca150fb128d651a82c5059224fa51ac90105a22442519c2fb11551dd64268774928f251c00a4a31880a0e92517c2fd05f6239a516c88f12c6026a404c8491011246e48d887d002928ae168864c94530bdc513c9c50ed528960cb815a944704943c9c79310be1d22510c08907521ce442687c489eb0ee427a4a1f86ea112250ec4e1088d286e27686d294331aac36847ff90021ffa50bc52d10a3214450ac8530ff5284e20b8464942327344184a0f90ba20ba40ac84910291e76391879c941b201442ec85f10b9282e40a884910c528263588672940f064c0648116940b13ec2964a03887a19ca500c41708c527fe431879790921e5a4fec86313f721243f349f9883219ca3c8c7230f2127de20b845e93eb049c4f9c78913e3214c3a549ef90be213a4f6c9d30f1d071e0e3809a907720ec32e49eb8112016c39b884b0e4d27a633f82f693cf01f414047418f821c5e04487170e8127960fa82e293c70cbc4f0c20105c5277e0db81cb013527762da86ca93b707f417149d98d96275e17289d5936a21524e9c7210fbd274602880b6939f0a0413e81df04bd27364298850939719fc2a381f9042a15842b789c9900a271e42f8810938b217c3c949c380020224385884d0e711c3e000870d8e1e1c324e0c561137f1e344dec837101526ee26b84e9077526e642987d8936f00041d4870d108e1f1a4dac71b0f1526ce34f86c693631e4c17a49af90a61e223bfc73710961dfa4d6c30f04f926ae0e1836093531a04085847108ad269e26d84ef077517d610c85f50add130e1fa84c30a65) (q (ReplayFast.packedGroup 6 0x270a5bcc21115d12dde2f985c313952dd60fc8aac96e716d436b4b718cbe1b4a5b7c6850d0e262a5b6c6850b161a525b0c103041e2a925a6c67b05e5064e47688e9138503260c980c902352d0603e8278952719a42234a698c1e153c2d94a5b807617841404a5984a62d640094a5585b62d340084a438596257e20380b692b70bd41728957935e1e524a9c6bb0959253e16d82d9076d252e1ec83d50895214e35d88530635251e35b831892631adc5214905857e0b2c44748eb8a9220ea468c66514b122d62a5883a912f16fc47c411385b6106c0898155019d223e526809b029a0c5a330c4a50d761984445c2d9063d2216334844890e319c4225485f83fa2322330c6bb076e214c16d831e8af315e4330857c90a705641db484d802220f2425c67105b20db422548498e1e172c3e3484784fa09e42ea80130012082a422c93504aa002449a825304aa210e008882290830244534483f8d022d8200ac89f002920d644b88349053228c414482790de209a411c881104520f644789469043224c410481f9136207a40ec8711039205e45388168fef21d43fb47b190f21ec21ddc88b07750dbe027836e86c7220c1b1483787da296a1c8c3ed07210e361f2838c87170f941c5438d86ce0e321c5c36707150eee44283ba8027004c1dd400980120eea008c011077500564ab8014906b253c00a482992b60052413c8b50029208e49880149043252c00a481f92a6005240ec8d10029205e4af80148fef23ac00a47b1920a00521dbc3b700290dbe1b7801486c70d8c00a437186e200521d6c3ad00290db61b6801486e70dcc00a47158f621c523d6c7b10f591d6e3d8875a8e6b1ec439a472d8f621cb21d4c7f7075102263fb808880031fdc00048019052209a399c8290e651ef642387bc8fdf2134549470b909a1c2a3dbc84d10451ece42687b68f4b21343d24731909a1cc238ec84b0e391dce3d987728e8f21243a3474590a61d1239fc8530e7d1cde42987368f43214c3d0473b90021cea3f5c8010fd51d0e41b8742879720dc1e54029906e00a23e7c83710691f2e41b88168b4b217c2d2449d90be12720edc85f03b502fe42f80be8cbb210432e4765908619723b0c8450cb91d1e41f865c8e8b20f432e45a5903a16923a1c8210b491cfe40f85a4893b1fbc24e43cb8f9e0f2a1d4c7cb0751076e3b281da83131d840c440bf8e8602fa39dc747017d1cde3a280be81131cfc044471d8e6e0222389c73b011100a638e802880031c4c00047158e2a0002528ca5114a929ae1db8a6a964b2db45a04b2396462c92574c04315d11f161f487c4954f0fc45534a69812e29a21e6ca510799272e2c289ca93d701044f54b6188de2d82557c701155d17d633f85f496db0b3459b4b038d0e2c0a552c47f1549071e2eb81c68437011410d45ff87d217fa1fec3e307f917f61f485fc8c030fa4300450187ce1402281c3e70a050df61b2837c80b7010402d4059808201621c6c04707190e2e023838a87f70f8c1fd4a5b86de296a034c04900d1102e1f5840a8237012c08d41178096045a08cc04b0231089e02682268c330fc430c4223809a088a289c3ef0a25108e1b884228c2f0fc430b461b87e2186a30ec3f10c39145e1f785168a230fbc288451587de14521c8c36f0721187e1f8861e844b01341124b1785422c5a551c3ef1545281e0258a0696d7101c04d4b698be62d9e2a3856e96cb141c29f4b638d1a0e3c2ba4b61881e042c22a466b8cd6022255cc4c915711c2e385800096bf02a43bf4b5d826602da3cfc85f0f3d292e0598a4a9077217c41d42c1859e0b0404d4b5b84a60c625acc6b906311d5e0a3870d80021c343ab47c5875217f43e2884d10492d5e231866d0aed2d56187827896a713dc22f44a38946127c37b4b5187b20f6c13e4aa9923e2aa25a7c5a70de52d3635c825506312d2e0fe88aa8c970f3c1ec864a96930e3c49e4b458d72169c2d68b450de92d065a08b36968f0cc419388cc9523277c5484b458cca0c625a1c34d0df12a461a68a9115152d0635b834d05861f0c0a683170636199416c8b170de92cfe59f8088835702240d58b3f8e6e212c3b14b1d81c6231a55cc33101d22c72548c6b715722a42233c3ef07d61502230c4610cc6119a558c20f05e51ebe346838f08cd1cf615782b7068f0d1c3d780888cd720a439e431d8c122ac45864317863a19ac18b4b3d87b213c2535c4a5167a05c403f8a6a967b128c252831a9677249449684fb12452ce634c8b1c96571a643754b25964a2caa1c3c36d070d2cde1a68360951729d404d82bf06c111ee345850708f62a2c37b4b35871e117a3b7c2e70ede08ca599cac10ede0b9a598c65b0852158a597c11508c52cb6207843296530e24594478b8d321e2a595c64d0c9e0f642d383ba96530dd41ce4b278e360b8a592c36d06de0e7237dc0d105c91be637d865f0df12c8e1f883eb0c992c8632a8432963f103c22b4b1d8f160b9258dc10308c52aa643e809a8f171e2c55486c89633040c27b8462962f16c412e4b15840a094c13c4b1384a607a2588c6990dfe1baa383c84b0e0e00023dcc8470f712c3e07180e903551cae423872a961b1a24304857496171a242a886729613042c0d38455147f14b43f3ca3f0fcd2aee33483710da61b442508aba960f17643674b0588ca119c20e85129607) (ReplayFast.packedGroup 6 0x31060d1810902511f262f886e8899b1f242664c3f82fa0c1a61ec5c50d8930ee1f183e70a5530e61f183e90c69306e2a58c1a986f2f7c6058a208bdf17bc2b641f780aa07da0f6c1ed042208ca5bcc2f316f20bd261ac05503fe08e2354c6590d4e1aa43f887cc986708e40ea823698630cec17a4c0397e6300c2e087ee985f17042db855d0f9a1c5420980d5086930b631b863f05261f463e883fa985725dc0098009002220a2426c96310992e3635786ad117200245c64c29856208e2613cbb30bb224fa612c5db0bbe308e4b980130012004400a4c2185560d82421c8431201307e19b86f4983b0d141a18738983707c42b04b8d91721ab43578b8c950718fc54183f90e71133e3f884ce8a9b15342b84c19844a0aa260bc3e307d218f260ac3c1077e10e2609c37106e619ca3d5c0010f5522d63e688b50e2930461e28438981f0fd425d852a8fe310cc1e18434899f1c443f884ce981b1c2c3b34c0b86d20d9421a4b3f8822125c21941ad967e06b2604c3e907ce1b9a603c36906d620ea5f6c6a509fa2fb2541c63f0c6e0fd45414c058d4a0cfc2fb86e898072fcc2b383770fdd30060b1843900d60dd401e4bf991de2fe25ffc4f715c92ff63a3886297f717043e34bf98012004c00887f697ef17cc33b86e697eb030c07f4bf38b6e15242b04bf1882212c42194bef8be216dc31b4bed86821baa5f5c56104661514107857697d3025404682d697cf283c31b484d801221325f2c79105cd2f864c98be113152ece49a8bb297c715fc4b74be1881e2f325c3c009170d2f7e0218041024d2f7656b8021078e01d25edc3890bda15d25ecc7bd07160b9c2b68bd78f961e325eac5470b0a15825e9c1f90ac12f461068748979f291431b4bcd88e6037425f843297970acc4804bc98d4a19025e3c6a509352f162ba857b054a186a5e1c3750ac52efe06c80eb136d27f64fe845296c312c425d87cc950717c43f746418cf22a0a24dc6770be61ba2170c2e1130a22844ba88c51256038c32089a516c2265c24d898f08de103c5738bbb82161a043c3878f138a08343a88ae105ee115c093833b0672085402b8bab8e261ef41c64b61918a2614071892b16c226840fe82e717562b544c74bab8d0616545d24b838cfe08542c28b8296c31a0c462898501c62d8419d83391756263c5dbcae715ab042c20784730f0e1e3c106875113a62b525d5c68303fa113c23980e312ea228417387870f1e271c3a88b8f0e261ef41c58589174e267433f8b93842a2e0e2a3857096c32d845708ac9131e2e9c4ce4b6181c62c8256ac83f15aa10ca320c0e30cf60cf43208b218f2a26bc573491b935e2b2a320cae115922a5c179898f16c22672170c2e1122e24844578b8911fe038c0fa82e70f0e1e3c3c689c50ea21c7c3e78b93170619ec32046438012246a320c3370dae1b4c1b085b50cce197c1558b2105ee083c10a8927176e2eac49486430c8215da5dbc46b0fbd2c8608582ed12462c841194bab85ee049c1078215045e249c31b85ed17592e4e5c488ff03ea038c1738787138a2e0c56489270cf62e4a3acc5db0dad19ae4ab82e68617022433587790eb209340a3830a972f13e427e8a20971f015c0d4812a970b04ac092805715d10b865c78bb705c12d9602a8234817f104c08280be964316045d242e185c22ed23d0c2b100da09aa24dc47d16c90b8633d849b100224240fa82e10f2a2b845648a9705e625f45b0898085c32004484832312c626bc3d082e11756036c46a480192c62e745c2449b8d4a19ec5cb8bbd0f0e1e3c4e2879f10ba1d444e987ff15c22b2454b82f30dd61ba4081820f17762efc33d82f304262a5c084810515922b8435286d906462a8418382470bfa200424d87f50eb2140459081469783241c48885d917312eee5cb86a50cf62ef43c3885d0dd60f9c4e282f3041e2a5c0818ac915c21e344de871f0dae16d45df81f517752c862398519034e2c825dfc90b154a243a5dec0e315cd2e660048b98972f038c352867b0dae1b4c2da85d70bbe176c333865f0d5e07f417387870f1a271442e871f137a2b2417986eb0dd2083c1f385ed1776266c4b9857f173a2e5a5ddc5890ace0d941bd8b9100ae0adc11c4bb9882610ca5dbc33d176b26ec3694bb380260044004882297632d8449e48438da61abc36b85df0bae24d45ce801310852ebe33d82130bee0bcc4ff86e8971f22ec5c7833d17052e3e5c788ad064627943c389c510ba2b2446086850da6199c34b89bb0cf61ba417985ed041e2eb62c7857697571b5c36986970d5a1abc183813b02e605d401883dd002203fa5c7c8b9171d2e2648f8b889753038c1724ba78b1e2e9623f869497132e745c44b8f973a2e3a5d1c3f514412e862d18b9f80021de41264b9d8da61b5c35686af0bbe00225cdc6850fbd2e6600880130f612e5e008801306dd2e56336845e97272b8417982f516c2248a5c8c33d0cf62a5c5bc82f2971f1b4c36b86ad0d5e177c5c6c0130022209a5c5c38f073d2e2636986d70d5a1abc2ef891b8026004448d4b878026004440e4b2181ba04ac092805500ae2e1c25f853308720f8c1b28b7916420bca5c3c94d12d226645bc8b4c970b1b4c36b86ad0d5e177c426c01310992de61098b7897071c643694b818d061bda5bfc9c5041a2df6570883f066e13dc37b4b7b8486))) (q (q (ReplayFast.packedGroup 6 0xb9467c86c8857732ac2fd892b0cfe085415d846b091e122423f89251242248c43dc10b19c6331c17b42bb8b0a32ac2fd892b10f6247415d892910fa345449084171a26034406d8447119a12bc27089250b7e2ab43818d01100a202415b82af138a215468786990d89344e15d89290bf6344c4954d15857624a465585fb1256038c689cae7137e2ab243ec2bb1252085433f8cab0bf624ac491810b05ee1e544038aac8577085433f8569195608a408e85fb125621f42ca8bd512460e440858b0d05ee24943ca84711372338c15d89209a2327144e382f70ae2040c1c484649a1f085433f82f7159204241a3431d8d06162c18e4d0d8a0e117c2308669083e045c0cc86f69a17332c62b4d0988e612f42964b0d891e10141ce83a5005e01a405680af18c2150424f8b22863b182418e8b0d0afa154415182229a0f105c23c86871942284c66e819b088e127c2894be797ce1ba2070c0d501c21c2a682c50708fa1182681c0f5089934060fe872099ff217424d4cfd896633ee34e86c899f30344257844699ef122453f4cf583fa27c43b689af05c52ab62df81fd155933ce32b86c499e3038c4eb80e30d922ea457ec65915f933be257843299db1bf45554ceb8b1207f41194ce984961692673c375089533962fb85f11441338e20780e315d9285e50b86c89417282c2b948518d8a21442954add8b0619dc2f98adc96d3160c5b44ce18b2a32da66fc3750abd17ee2fd89169447288c17a4cdd88ca117c0cd80c1022d2ede3cd87970fd6218c5db4a1583ea08e2397ca150a5901d638e872f00e933563508cd499b7103c2294bfb8b6e2fea66cc4170889335e2f9849b0dda1a845cb4cd58d462882664c54f0ce532ee26b8446994f1a8c3734ab387062aca5d1c3f91745325632d856498f3193c322829b0c3d2f562ca8b3a977b07f45ea4bb788aa19643204ba5871211625c4c0e315aa2ea247fc6af09ae1b4a3efc68509121f7a321cb8911fd17ee2fd8c790c86329c47f8ba512520be464288e48c872ef449082fb115e038c3214ba58b2a17ea54ac34f0c31246632c8c7282031c0454a40fd81fa001408046438bf616042c789270cfe08542ca89290a8e32522fdc919124e1a1434a85fb08fe248a2fdc919124e1a1417c88e505f622bc34a8cc90c8617ea48ccb3b124624645de4b3b8d0e2e9248cc2fb115e190c65d82bb124217ee0718bb712490aee10a867f124a21f443d8919123a122434a86830d0e20dc4968b3b124611c408582f70f2a1e643cd88070f961fac22a865b082a32d42b785fb057601441d1837519a707f42b142bb85ee1e6c3a887990e3e333c11a812901be07d40d181a90575334623c86948f571eac19a4ccf85ee1e4c0934ccd897e103c2198453199726e43f24cc98912248265dc643124a32ec49386850d2a0bec17c88af11ca2e9c2448923124233060718bb6997716145dec2f911c92dd63f5878e8c87245c65d892105f622bc17c88e5177a1e344de878f13a6038c660891f0da21b4c2da84af09c6134c62b86431246175c5ba8c669983245c48f865f0d5e1ab432184e3171223fc36b85d912520be44728c85124e123c3ef4cbb890a137c6578cc119752dc626f8b70998f274c3cd4cc5854e1862661c0e312b52dd647f85810b36163c4728b75124d330648f86690d5e1ab422283d50c85324e0718c92997f20ec3c34cbd886e196c2b14cbb923e1b4436b86af0d5a138c3214ca799762e242eb8ca699771b4436b86ad194d32e622a8bd1024932de2478694996b161c10a85f305ee046c2b74cb385f2245a653c91f09ae329a658c1a7024932be26f86d2995b2f9c6394cab915e0bec48b4ca98ce2111a653c4e90c85329623980e315da328e4f682e499431a1c23c89f6993f080c1734b5b85b22d6a64ec2db02a20c6a62ecae118ba20fa64ccc9911f6326e17c8940993332642c7899c992707f4649865b14e20b9a64cc595134203742c085470cfe085464acc990ade07f464a8ae70c4a270264cc81b192f1e445734c9583fa1dba649c1fd149d32463a887ff024a2c6429647418e820e2a647c18d022d323620283a6890f121c33884e101ea111a645c215159215cc08dc7cb0f31032e065811a96d714fc2a1850916d5322626885050a7d31262de8c48990f096c0f44c8583f20acc2e1872099070df43d987289903141c4fb4a3f88e628fc41f4c7f8d3217cc33b8c7d8dce283e507863498f7184c37a4c1f8cfe08542b785ed183e0bca3a6c74d0ff931e62c7892698ef0b341b04c7598d217344de88570d8d31ce33c84fb0dcd31c62df81fd0d8e31be4ea82e298db19e4106885d08a62f6c3734c6b864e2ea44ea8a5c98d317345e942a58d0a15ec2ba82a50445319e343847d0d29319621a8c638fb2049a630c405091e150a62fc307017a0c1418385a1028e1d6c3e64c5d8fd61e6a62dc40f08de12f436288550fb631660718432989b11cc25e8c4d0d89315e2378b2c94e711cc1fc81a914e5315609e81a102c1314e19e8bc913fe2b82628c47315d9313e19e8ac913fe2f1a19dc33b06721c4a626c8550fb610e24f3c2cb13cd312e2098434989315245e94a4380fa290a619c4130e8930c60848c308c0b181435986f28f0b1f1c2a5870e85771ce4044870b0f0a0aec6194c47867a1ba2622c7850575310e452895d1441) (ReplayFast.packedGroup 6 0xbec4a04d8782a605da301c2550baa180c2d94ce5897e03a4207846d15fd254e0a9895299af0c0c34a4c17808a305a3a7c0570e9d19f6380867c94b70e1452d4b098d022c2254ac6b51529246637e8918990f20dc53f40bf81aa02fa0acc00b02b130b62a98c868bd70fb41f885788bc7178c1d885ea916b0d9445a4a838e022a0a60bcc1718591d3e1fc874e94231c0466b48198e06284233ec67d103121ee238887a94b700d452d4cad8e0232b2584c47316112a561dc8a94996b0fa46724ba387c62e8a4e1c0451385322e33d8cb4972f19fc6454b6b88ce2daa528c3e7172d291e5238a50955b161c556470786ca1c1a621c9791885064e439819294b30b6452c4cf98bba33e2671c47319c52c362ca8b0c9487072c521484b85b6212a0acc6bb02b1321e16c8c86978330945e04841811a2102612c5d7184929a63598a689733241c5cc411381de044a697c6b91a5d20de02788368723013c1c84d8382f205cc03f8151102d0f7e4bd800907bd257e03e895e8bdf104420987150f821f341c585ee86071a0c4a18303091b0be447e43038d060c0c24689870d0e26446c1810b0d0a267c33a82150cd7038c33582f690a72b843ce876086071a0c18181fd0d83166c47e43039b061a0c246898701c61a1c4c8846f0216229c41b8685133e25e433a81fd1b120dd40138201122a0c0c66780511b150c0e3418685133e151c47e8d83091a261c0718687132211bc085840f114e20dc33a82191b16014403081270fe61d2441d87251b061a0c246898701c61a1c4c888a712f2197c33283371b0e315c25783030d820aec4d283190daa175c12985df10a60f7a6c5c6910745361e071846f02161f5c3f0820d0e4620fc0928d87024d3626071846f0216103c6328ad7003a1f5c3f089c5041a1c8c57082f7107e049410c8d87830e361605089ea9b071a0c4d34d738ee608ca50fc83b100912363418d730d0612343318489143e2acc4634a1f8d061a1450f899e9aef03445734d6f89121122246c6831ade23f46bb868713221a144cf8979114a19d43318d83118e123407a8449088e0dd427689a50b0a151c10a81fd0ac6201440789c5138e1e443b982f705e615bc1718233046a044414a832701460d1a6c1c6830d0a267c6b788fd143f16142a382150d0e264433a8663021612240fe82f70f2a26bc4038ae70ac6034450f4d8184aa0c7a68dc8fd03d622944ae820b03a60bdc3ca89af100e2b9c69285630ac2037c68d4d7f8bae1b426bec7030d9935ee0858471196135de6b7868311fa250c342899f0d0e264410a86751aee1e1c4e282f702162b6a6bcc5bf0e3535de34188e11aee250c17280db15b535de341865f06620cb44d289150da61b442eb84d709d20f7a66fccdf088935d64ea86cc9ae726c447e4d7189a213740094d6f8d0626c21efc97b0026004440b407b80f6001401d802d04da09cc18d80b707be05a40ad44a7833a129c2894d4d89f631720acc15905b6003c00283b910a6353418f4d6d941e1bb23a0c7010be6160c6b48a45100a20241fc89c710662b743a085c3055a18da400c801121115760f9855c948b170c6b48a45020135ae27786d69ad308042e188509acf05440bb4d658d321bfc373461f8c9e187c3264d63939215b26b0c7031275357e3f587649abb1e1441d4d5b8dea1bcc0ce85109ab3002c001800d10452ad655a86c4942316fc25e863714221b12656c5830be632b26abc3d108152c262078b089aab0cf45e44d53895e1b4a6a8c3d5070d353e2f68578999711cc27d8ce319961bba6a6c29f04b9352e1a7860d0de935262df88509a8f19ec60e87391a8b13f437548518a8e160c2b0462d8e061a6427d8d4518e618b431288509a8b218443389cd0ffe1b14318852a923316fc34c89189a8719dc5b449198d8a19dc48c4d4187e20fbc379461f8b4e187a584c4bf161124662f9884f138e34f240cc4fb0be634f440c88150fd6218c48c84549a7f1a145b78471132534f62a385830add34ee69d8d3d12fe11c44be4d3d88e611bc4c44d3b917622fc23688bc891703d4245844c9a73141435a86f69a6f132462b4d359332265c37e89949a670014007820a9a6303a406d88ba942f131450b4b878662250257dc69915f5234e4698b868b271964373457d8d1a164c1c7857c9a5f1ac435d8c2a85470a7c15181e89a5b0ca418342dd80260b72695c011001203ea16ec01100120eec16e8c12845708ac17b4d2995d61b12693cd2505ce00943834d2583fa034c1734d238d3616ec3634d21886a196c2af455d8aba30bc2088434896b12d427c852c8f0b15243c24d198d12346267dc4b919f5347e19882e29a3b111c06882e69a370f14383c7070f6a0df268cc615069e1bd268bc289050a15ba68ac1f30e1d344e0fe8566960f13bc5834cc7837e331a687c6030a9e15da67cc2c915a1331e0d7809a996f05cc0b883db010932ce05180a50c7d2a5624f84a3152a1bca655c6090d121bcc0ce86f493eb0294050853091cb1c8c09342bb857632cc472492b882e11e422347f388de042c07189f517510aee15d89270b1e24aa281c7f30a051d3e0d482b7025218fc3e7874e92570aec493892b0fbe24824e1c2130422270a115c22b024d24ae49582bb124e1a146558cc1196e24925d3c19b022d24ae49182bb124e21f63428ba68bf7)) (q (ReplayFast.packedGroup 6 0x94c0068905040a162c34a8a7989260bfa22bc0c9001a001c544825309160b640078d6d0b6a37344c28dd5162a09e447d81dd03c6377c4a38a79134a19ec22b865f0d0a0c644ce83371bc1115e2da82fb08ad37866e78bbc88af231408b80e315ce1e1c3c6820d137a2ef44ce858f154a15ec4c7838908de115a6efc00d000e2a246b68dcd1281376e2c48db717793756003800d1512094c6b68dcd120a25026e8c3d902e9115e207810b08ad371e32982f29adb0034129848b04fa2414589894096a7271c42e8add17ee0e245a94d1b93da2b9a5c5c6b90d6e186a58ccb190dd50a6e14d861a96271ac43684a2788fe2e2a50fcac1144e2b22506c0d102e1274613e82790b6a07ac31f823907e62742320c9af1be914f62758178891700340038a890106377c52c42c7843a2c4a15ec00d162a0b1c15e423b84fa09e42da81eb0ac106e60fe88f882df1ac450d40c985b2094c00680071512371c6ed8de1091205bc336866906320c7c6ee83371bbe065411d8deb03d637c413e85b50fbe03240b48165089a0dd434a835d03720e6c28b89390a7635b46ea88fc83732a3c0dc82fe8193032412982d9091205bc33483191bbe00346f08deb03d619b411d83371bba376c2458a8f069a018c68d88f311f623e447b88ab1a921c94402448b801a001c54482d91bb63784244816f0cd2094c18c8ddd063e06546ef866d047637ac0f58df104fa03246f983370a2e14f424588f511e623ec47c88fd11ee1bfc6f18a0d1a91122e244800d000e2a2416c8ddb1bc205bc33482530632377418f81951bbe19b411d8deb03d637c413e8ded019237cc28b853d1bae16d419b840d084a37e42458a4d095e13ac03180130c82287c2ce83e31ba20d941df8dfb0cf237a46f286991ba60094362837d109e1ed442e870909fe1baa6fdc98f131a262c10a89188917375c21281790916034450f8de51312263c4c6898b0dfe1a646fd849a9bcb19e46f486991ba637f44ca899b1bca151c5fe4dfd8d3237ec6f1849b132537ee64b88689bd337a44cb4df99bf224e229ec4e10a7937ce0588df29bf30cdc6b6cd6d132e26946f4c9a1133a2abc5068bbc9adb24fc6b0893b128624f46f48de2950331fc49e40c9891205bc16c82530cd20c646ef8ded001a378418f81951be209f42da8deb03ba371c336823b000e2a246ee840d1bb637bc1f983d10026169c1cb83a30afe16046f9895f066e10940648a810c820d344738d1b928224f449f8c7f9b9e2ab2320c1eb18fe287c32089971342263c4ce84fb0be61c046b64a1f9322231c4cf8681042a151c0858d1a8c831a646e98641131a262c6a4867b0a8e287a320c641117e26544c98df78a8e042c64546418d32190443488610f2237d64e686c5095e35dc0bc4c7f91ea23cc47d88f911fa23dc27d870318fd37ce2448a8f1aae145c270853e872f0e5c2bb83909be312245258299013602bc05a8ded1bdf0e9c1cf858f072137ae244816f0cda0b6412986690632377c11d831f032a378400682790546292c482809b015e37aa6f6c43f087a05e26f5c0c915020bfa11dc25305b2081458a823b03d137a65068aac9bcf06545258299013602bc06481389bbb0b641298319063e06546ef800d000e2a241608ddd108d37964d189a11bc71a643204de1882e11e40b74ddf84a600340038a8905b2020c03e8013149a2a3c2a9888b0d7206541ac82a3054e09dc2d94ddd84a600340038a8905b2081458a8b410106004c2a9888b0546065404d4ddb801a001c54486b109da1b546e6c5df0bae004a6e3c6630d2205ba423c27d0bba211a0b7c253001a001c54482d91b8e004c52c855311161ae419b81950ce61a0c34385171b9605bc6e6827d03d6175c2ea8b1502de05b41ba86870d0a1a0c1818ddb09c228740b2853e9bb7375c13e85b51bb612bc22380d11baa159c64b880e9bab375c6ea416f82de05ac2234dcb8532372a6edc27d108e16d46e8cdd11baf375c6ecc5850b12266a6ebc8f90b0623da6e8cdd11bab23d447988f911ee159c5068aae9ba3374434c8dd30d8a215440485669ba71bfc69a4dd1933a159c6e7cd8d1591373612982d9001a0a8c13c8dcb920a0d620b6c44502da11226e4c5bf0acd371e1bf84eb088908860ee81e504422d044474dc5870603e42244dc38d56370636883d90da502160b98177015602125a6c33d169913d61d884f49b7f27cc1754a8982a61aec4a78a88951705d403e8a8a8abb038c64f855d05cd035606a8bb89b7b0adc1578a508c471a8c27c86e70c4614aa4a3c34d128d36ee66381651b730d2418b4db78be62f3a6dac68319ed36ce08b846498d712f46354db18d6e352a6d7c64d07a2191a6d6c489089936ae0a981749b5301fc1404da78dd60a5437341298352015c094482b811220aa6d2c34904b20c626d1c2fb05f22c326d0c30319ed367e33785b29a5326e44e68d2891171ae44454d9d84a209e26cdc6bb02a60c6a5acc5ad16b136660df807902f1365e35784db0da536562e986d0965f107c5974d938b9613043664d918d32348c55586c90b9612cc51041ef83f607bc3874d8f8d1215e42ba86670aa234641114b1385b215441028b12959b16142a381fd0e3e26f45de85630b6a0dd432783a705562b326c5c5851b1536363ce880e9b17151c33f821515ce2f5c2b84d89918a) (ReplayFast.packedGroup 6 0x1c0436c892f126621fc35882d90c42154c12d888b0632053419b845d06b216cc14182a30b6a07ac428858305ae201452282b510ba08ea033c2f90db224f4012861d0d62184416c8621000e003c1c889390b36019c04283b90aa6096c44586730632053421183590912023c151823d148d019e2cd890109de1b541ea83d1073a019c1d08d6908d612244588051101e24dc071810b11c91876358861106061a1c320802505f224ec49e89011272187419b8aaf10c2201c6b446418d0e0c0c358861107560ed41d9893512d6259c27d816f0da6213425782fb1172038c685883e8c3b1ac416c88d10632054c12d8dc10025184627386d288bb0a9c30e4085804a1ac416c8007001e004c0a984db063e02140f389f905fa03fa22bc6b108ae0c0c16c800f1b8605bc36886d309b6004c2a985a70ce61bcc211845d0917166c34a445786060fc41f786f312f50b5e2e182d68623121466b42d79ad2160c5e7423b87ea284210ec6210aa21a1410e85910bd615dc17c89410d0a154416c800d000e1ac4339823b1b86183c3698abb0cc2004a11dc6b105b22a9c11d42bd804a0034003809b029a32da11dc55105b219a436a84a109de004c12d888b0b66184418c814d06b102ce2c78b62804b02cc012422183060492102cdb710a1078e16085dd04f9009601283b101920034003825309160b6400781e3120a251c13e8b510bba0f4430b8205149a06fc0bc8b5d01fd0816129848b001a241413c81dd004a09f41e88b510192001c00782a9111e331c05b8179026603fa0f1c025001a094c245822103c608ec52582d7040a0af413f814d1ba10b5e11088e684772c5447341e38442094c2458317029a078a110c253001a088411d82d7062e0534160893e847708840128253091608ec13e42d784420094129848b05ae08ec13f42d7801a292c15583370442122c0f582d71bba0c440b880d1166624f211dc5dd127d08860fe82530916115c110827d0b6a08a43108dd7127a2a044288547042a19fc19b880516b6271c35b856f0be6250a110c457055608845ad86b71baa24f44a185bf1bb5088619b8a80804b115c00680071512094c245801314b2222c19b814d004a09fc13e81eb05562414160822104762a0416bca1f133508ee0128253001a001c544801311160534534422184a600340038a890026222c0a6848b004a09f448281e3857a239a012c48b04a600340038a890026222c0a682bd14b20cdc22b82d905ae00944738905128e078c13c88fd11ee07ac34c86fd04423522012c2d70b1207f416b800d000e2a2452c833708ae00940598a80804b0b5c00680071512004c2da848b04a6296419b859d08ae032416c8905128e078c0128a4c844333fc4024025837e027401288510476159c4b6898112a222644cf86530cae0dec1bb86fd0c821e543b6883110c22de44e886eb118236f41108992804b203c3c88805074e267c573869900490e9e4e28ac885af00340038a89002617542da848b04a6222c0a682bd14b20cdc49f88f9120a078c13c8dd7133607ac2a38dcf0ac10a5e2c481ff06f63722059c95f03fa02ca09bc78d136a26f442a8ac28167257c129848b01660aac09b8278816700340038a8904a6122c0f1895f177e24fc2c4845701920b1c2a886bd05b204dc13c827f03d2354410782970ede0b5c06880b3015e02d40bc83d909e2123c2c783a6826f07740f18685026d2efe163848b04a600340038a891bba211c32f86b9002617746b6827e92bf078c16388e68443018c4af41e385b2094c245800d000e2a2406482c7120a211c5df81e304fa08844a38551001e26ac17d80ff02e20c445538bac963b0bec461402585f6009437e8b1d130d00962c480d102f212bc13c81eb04fa16d4362864110aa1e544188861101230e46e4823b06ca00943298dc716f20bd446380bb0dd606144e14bbf83c600340648007001e094c24589051512115c35e8bbf02f203fc13e8be907a22d761b08b5d14992fa6006800704a6122c4828a8904fa08842a880130b4e2eb63428bac97cb21843744bbf96a213c20f1c00d000e2a241298905058e122c13c884703d6032413e8d510b6a088416c894708ae1af40e9819f038606ec66381bf1aae01a4141834905522d6c52c85ed0d2e0ef413a8a2703c52c2e07184bd0c5b1b145f2885a84eb374c13a89a283c734ec58581e311e222ac62d88f283c7078c46188c7117a22ec2c484bd0c5a20620f1c1e3128a22344c1898712fa1624639886910c21e444038d271b91078e0718c5b0f12252402a81e2961734ec47a897f117e2624071810b15ce0a6e4f9812484eb1af43818d3483c712f462d8d2912ca1d2c5c24137891603240f18205001a001c5448253053609d46a8858f0aee15ec2d3838f00262d441e882ff092637bc09b813302f10a6e1028253091609f400689051ada2fa4534829b127d29a6129848b04fa00340038a89002629645348dca8537094c245827d1ada078c1d88b0b0d6e0a6a585c1d305b2094c064845703d600340038a89091609f448283bd177e16241028be9001e0c6452582991b960b5c05780b51bbe37241ba8a2708462c2a6efc5bf101e20243c8885515ce03440bc84af09ca35843624bbf8b1216fc32b869d0d3615844078791126e21fc499892f177e2b9a14dc29b1759375637e89429adb)))) (q (q (ReplayFast.packedGroup 6 0x27943c689bd0cea187467b89a2938319ec4d8850d0cf623f432889bb143d194633d8681132219fc4cf850d0ca626943288c670b02162c4d181fd13b616fc4e046518cf6269434089910cfe267c28686550ca22664652898708f2335c2c589a304ea31c215ecce11345025e04b82bc804b025c01241e3812e078a54cc0971b99211e04b88469523025c6f34a8f812e35c2064c09701912a2e04b8d2a85bb025c16e4a89812e331a004c0970011004604b80109503025c5ce4a55812e295252bc09714ad241604b8904911f025c4474013812e004a525c097149529d604b8a8e94d3025c53a4a59812e2c92160c0970581293e04b8a90949b025c58247c3812e1f0a0dac0970369277e04b89de831f025c0c74a47812e293204dc0970135287e32986d10b6a176c4d181fd0b1227464e082e293571aac35b897385760c9c4a0450d8a1a25ae17c867f127a164459d896292cf19fc49e49638d0224e2445c4db176514364b5850d148e0cbc4b94603922a0cbc4d2450d92d6143415d8327148d143633d850d0d6e258a286c11d05fe19ec301850d12d6259c52383311116287c33f887d11b5222e08e82ff16b63274445804b0006013433f8681103e2a94410488b812e020c64e86750dee1bd45ad89d1135609446638b25166e295c287814d02e2034434088f3111626324d5c09701060ebc3288317120a09e413e884716a228ac6dd814d135607ac2da8cc70a221854227867f1336264c24887031615291e4f9867f10fa2672515c08304f22d444bdc03702f1143608e82ff12d619ec2868603869a258a286c67516b6180c37b897b0956142c251850d062e0c6c12882db13e60cc450f8a2b00061a044104a2b812e331c5454a1f8d02235a4f9c681131d25ee04b86750dea2d6c52a897b0662287c4f98003077619fc307881e943f234c33f860f11b527ce04b8a550cea1bdc5ad89d1001201fc12a8b45120a09f24e8c0970cfe1a0440f88211a32143c6638a57166d25ee615867f0c1e2672301c09716b619ec32a88fd134a229c198867f0d0223844cf8991193a205c03f860307be054c18b8251198e05d40b884d909aa03444c389991a363142301c0970cf62d6c64e881700fe229c2a7860304aa268c18c8317120a09e4338803b1116038c4c3847902d925de4a0832f12010e1607c8385089925be5c388ce92d725bc4b582bb064625ce33f8681121e21f4485496b8cf6047417f89bb0da237043698967069a025c33a8b450946004c4b5496f812e19ec08e82ff13761b446e086d30cea176c2eb896712de0aec16e832509a6135c54a84db1192235446c8cc110fa235a4b7c0970cea0d342518b5b12d7004400483bb06e20dcc04b86750dee128c004867f0d02207c1b78821054a143c3498db292cf19ec4b1c67f0d02267c43e899092bf233c19282ba926b111401c8446923f0724628478b8f160b8a483c331065e233c48084d909d62ecc477c54f0d72180a472c479082e194c495844501a20dd452748b9864e31c2445c65303fa221e2c485bf13820b9a3d2c9ed05cd1876329861c8e8316242b0461d8b8616245e94491931624ac4c0445d8d621b521e0c52d078214c222bc98511be13ac26c8c2a87e313b426b84e911a50fbe27d8bb687db17c43a143eb8e2a1f021f0c34516bd025e49a82f9012d0ed625e8cf08767042c6614097812e23ba1d5c07f02ed0bc657482f6854708545b4423d865a279211dc65917ed072654c86c4812f24d415181c90476025c11e848f12d508f619e867b047a221c1f0870105e2015c60e87a508fe12244b38963021613ec0718b0915aa2e2466582e703ea0cd2178c67b04520bc41d5810b08d6122410a896301c6333a178c47f12cd025e11d823d012e1a14343896f1bee259a04bc23b012e08a41f683ef08be259c17883ab92de163c22b4099824e27cc5734097823a072419b823b04520fb404c83f10cda19c43318669067a0aec04b896705e225bc2bf81e506310bc6085823d0a8e322a0f2c1e50445025e1f6809707de12420e4c93507da025c1f781c90d0e0bec178849108bd0bc623f81c9839222e417d89348393259c0e4896b047613ec11e8ae118ba1e5c4b188630fbe2abc4b741c992ce24d41d983b507d60fbc1d581c911722b843ca89af091e15040e188d301b62b9a11dc23d07de0fc44bd83030df2350419b86690d5611744bb861d0e0625ac11d879505e60bc434081031606259a11dc97b060635043558977126a08ec48f83270c8326bc4ed461d926a25ec11d891f060635043558977064e1a5c638823c8923118420f8116847b08f44b983eb07e2165432241c989220722308c02f00d117ae0fa82ea8aeb0164395871288cf081c6d4445d8cbe199c1f683f1041e08545f143598d1634320e4c1c908cd08f611e897306b2165448381f9045216d41f583f10c9a0aac22b872112dd115e1f6809907e21a142ba85eb0aa2088a1acc35912e5108e0fe823486b30fac1f88935059a1654326423d91de08f44b942a385f622e211ec59707d60fc4515893484770fbc1f88b42843b041417b408583fa2a745de4067843a326c03382f91269019e17c806708ae250a033c2f9127a17cc358861112761c04497893310fe0094480861d00ce113c11d8085077a35a416b8805056a0ab442e8741068a284211dc93d0be6) (q (ReplayFast.packedGroup 6 0x24dc07488811a16083c573895705e50e0646788e709260e041d589390f2e24fc5b6893d042a071448b86b10da627f636884db155d1e5e49b846d1bda0444473887f125e379449e858f19961e1c3fc88050f2e15140fe858915ce158c217852b07f22ca23cbc58f0d0a103c23689fd041e0bcc3cd87970fd6218c6ab8bdb0dd927f62c78685175a15ec2f6838913fa1bb21d5c4930d0e37ac2498381126e220447386211bca24f42c7838f1a16083c0fe858905e607143ca87990f361e5c48b871f0ffe218c2118ceb1ba201445e583ab07990e0649b88e709ee13ec49c86871be21b7c49e858f070137c649f8b6d19ff33fc49e4ded87de0bd2665c46d138a083442e8cca9bd729fc49f4381871e0e043d74b29881e303c29583f31bd6218443389b90fd610c45948d569bd71bb437586a319692ee606c8bb89bd306540ad46df8dbe2b226edc52b0862355c1f98b28838b1a945a689ff0dd504be1c7805f08c2376c09781c49bc31b4c6e086d109b6174c42646df8f2e218c3cc87cb042a161c36f849a99ff07f410a8ac90b0a151c3ca8799135e201c3e58ae70dbe2cc43a2438188be04c433683cd000e0a92111c3cd074a0e8c003838119fe088a665c2f31aae332c3764d8185b605446c0801087571ac46f084af0daa0eac2ef85d702a600226f0c07f01e614b40cf817909de136c6f080089bcf26bc4038ddc9bcb2b242f9879710c61bb2685c6870b1e342a6e8c807135e1bac32b8dd105cd37862eb8b129bbf104c57f4b67842a2d9a6eec1fd15ce0364075842f0f0a158a58dc6651635376e1e6803b0745371e0ff8dc69bab27146ea4b1b8ce22c6c17a4dd58f5e374e08182f49ba310b42b144a78f5e298c5518671094d0eae07983aa9b9b0294299411581da045264dc4d7193507be07482e70866104c0f74d3581d20b920d5c52d035614aa08ac2db022a34d21f5c3eb0719372e3698dc10da2136c2e98bf89b8f0dec2b141c580fe05e40b8803d094a071269ac41f1a6936f610082ea98eb271c42e856f0cae2fda11dc23b08a92d7607b882288d303d423445998b322d724e8c65713a118c64a0890112ee31d2297c5b50c6214bc22e4d8f81ea36f25aec40907492936526844709ae2d72253c4a706350ac61588d8e98d3151c2c28c689b7b13b454986d49b77151c669c58519a536de1f888d4999b03a46664db381e603b441a46df8cae1b7c2b74be58e8a2f926d4c9af05c906ae05381aa9b1f27d411c4d7189de0f7a031c04900c535b625f80e91659355e27d8cda97570f945d54d538086011c58f88909aa3369c3e286e6999321a43c882e2942f1a6450b4c5f8832254a61fcc3f18bd29363568cc888c329342308197032205c269ac151019d17262e486f69a5713a4693c009002634aa2e4c50f013501c62e4807104d5258e35b8c9c838b0f4c27841b3838a06cc04d42bd92c60bec15e8d3505f621f415e8d269a9f269433c898e9a831ad428586f29a6b19fc4604d2b8022209a693c6811179331e25784c5125603d44674a6b94d6254a472c8c911ca238a4b3c90d0bae2eda4b1c967198e258c33a8d0d8b1e120434a4d038d561bd2322c4ed1a0502d632280b50c8d018e031809a9a1712041c78aa50af215ec08a81310a9e154452983a50746186c1c08cff811e102a668c67b118d332e10783891a9d331e15e88b096872d0c42d44d189a22c8a4fbc4d113ed248e4c783271245330e4c28327124132de0d388ce993713a45db4c5d82a62eda22bc42507e2115a613c17302ee063405581d0951f13a426b83de93ef137423a8a8f001200441b789f697d3070c2a14be389ba120c53d4bcf864a237a5dfc0090022004c4104bb7802200240098834974f0ff42954b9d87762d8e008801306d92d7e00880130012207a576c38f0b1b18242c68d8e870b13ac1c24137826e0b8a55dc6090b1a1912557c93f0ba6309a48fc4bd0e06247a4f9c9bb143525ae4cc84e711c1239626d85d717f11436068837516490af64b58aaf08d6143432a88e501c62ea43c789d313e62bb415e49f395762aba15ec8e501c62abc235850d0caa2bfc2578693057a2cec53e89f2957711fc2478aba91cb2abc34988e50d022cec4be41dd83ba088a5a1c79113c92c5635586f2960b18242bb4aaf8cf6335c557867f0b1e23da557c67b19ae160447282bd0a1a194c5a18aaf175207f43c689bd0b2a158458285b50b7e2d7a557c67f1301239633d88e505f21a0449c8479155d23962448b4311ca19fc47b48e59686239433d8cd70b2a2c12472cb43162a19ec66b85810a1a2d8c0fe85bf05c62394257871a96d316fc0424b63968619ec66b8581057a143432981fd05c61e344de85610b6a2d7e33f8a1913392d762748bb2962b19fc58a4b438cf6163c66b4b338b6a2862592c4af08992c56340898a96131a044c64b058cfe266a561c02102c52aee3408988955f166c66b4aa78d56286a50fc20103fa238a297c4af0a5d270616d88348ca32e9c22f42bd8cf619444cc89c1057a23f24e0c67f0d02267c4c8859118cd0af633d86511332270448a850d13ca1e344de867b0cea187415e46518a1a19ec32a8675143e269432888fd0cfe1a04652899f1322261c2c88cd08ca3194450fc67b136219ec4dd850d0caa287c4c380e308e6354c57f4a1f8a1a19ec4e0891511fa) (ReplayFast.packedGroup 6 0x3d411e84c5119d03260f78941127a1bfc663823d08920dd40fe85850a8e158c402880f10121e4442a82e3019225ba11ec0d101ea25bc59c41ef928224f437f84171272045419e8917066e10344a08699110207f42c28547047a18c43c3856b1a3e233a08ac6ff1bc627fc5644113822a044c02f849303de0cf448b83f70d0a0e0413f80ef16b909fe3428447149a135c274827f17650fde249805f022604540f7893911ce24f410a83f701a22b9c6c58787138a08f4231c45105ed0fde473893d042a124c02f8113022a07bc49c83ab88920dd40fe85850a8e158c40289c5138e08f417b8451172507be234893911ce07bc5b68685127e1c041d580ef01ee208c1c0891712be2f24434879113b50eae47381ef16da24fc380868508d224e42238a4d09ae13a45d981fd04fe245c4af8cc9179109fe13f82db1566208a0f7c93d15921e544d788071aee11241ba8dba822b124c33183f700be045447381ef074f1f7c49e41ef867a245c334840d047a1e1c40281ef15e22ef211ec5850a8e271c41d86e116cd0456089893909f6239c08a80d115ce1e1c0f383a712790456089893909f6239c02f849303fa045448b8bc9038a21a443082150f22201c49e89db16da257c49f86451b1e162411e4115883219a40fe8115127a2db449f858903ce1e1c40281ef089a117411ec3750b6a159a0f7c41b083219a433884ed09d2233c11e8901108a11820f3c66d138a217417986ed041e17b45d6411587562abc368411380be239c24984170d0e118c08a8337067a245c358811301a203bc07b882305b207bc1c081e7127a0c846c58aa307123282089c687082e24ac26b84e9176609fc55988230226144c59744638d0e0fde3808dea822b239c249805f150e1a1c20b811501a203bc07b882307ee105c1c08b28822b239c249805f150e1a1c20b811507ef245c4af86a5025e1e1c4ed412f938a217458c82f4822b24ac26b84e917662a1c4678687082e04543c3827f047a04bc480427f8aa607ba097c6ad0892290449f83ab127a293416d83f71045045620b8449138a0e9c17a893d020629341c0846305b6144c4118191005e04e2064c41712821a6408a833d122e105c4a080f5088e11242fd84af09d613644bb86c5108a03242da827e822b2714564812f1279032608a80c9104509fe03f803b04fd0e1606480f50ce219a420c841b0ad60dc41c2807f0012095418f8a91135a09e42da803b164a1b122b5c0c90ce219a420c841b06e20c641c28255001114be4ac8699180d118618c8de9063d107e1ea85e487ef00d401d81c6870315440f7c2d9141106ae5d185fd0f8a20b41fb8716825f374c531405f8926239c1c0833d122e017c38086ff0dba24fc4a08b6d0d6224f452086d1120216d44e5405f83de24fc49b805f128212f434c838106860d1443f8933023a2ae4097893909f611b420781ab0ff2083442e883b1aae35942a2856b127a1a142c58c6c825f24dc02f89410d322ae44678381067a245c47384bd044600940f7893f09261a1c08a882301e601fc20f893d0b1601fc0798687025d107e10a8585083e1e5440982f71726040c1c48460883f16142a381fd135e201c20f874484472504480897716861b220f7c05f12820e0449b811d11ce1a6455c84bd06860d1443f892f126607bc27c86e503fa16242df88190d8a0adc42a8c1d1012300a0f7c4bd0d3221fc49981fd0b1216fc362885b10aa21643c888090ffe2b9c2b3842d0355017e1c0833d122e239c24986b100be24fc5b6893d14821b4c36889010b6a2abc042813189b60cb4467405f926e017c49c846d0702239c08e813101d2346c6b641318b1207f41a28343067a245c098846d0d6221fc497893303de12bc25d84b10daa16d46f387e51062355c54182b7175507be23684fb06860d140f781ab041a200c3778d570ee60bb45d582b7046504c623684fb10fe24bc49982150b0e1b6c3c387f9100a07bc60784b11bb9017e49b8381066e0cf448b88e71102124c111862102621b8c02f893d0b0e07f415185471036204c3e5865d0f22201c20fcb3115cd088e3438dea8263113c49b8381066e0cf448b88e706860d1444084930c4214bc49e805f8d62163c685838f044604c402f87af14c62a8c338841f14be0dc2297c87f125e24cc10a85f30b0e1b6c3c387f9105e1e5c080863d056e1c743b18ae7161e14ba3cbc5f307f20fd43898cd50f7a2fdc1c58a0a83df1fe43eb87870a5606ac1fc81ef0e251b6e2f98c74870324dc249838112821bfc25e86db127e1e5c49c84fb08da103c6f1886110ce26e43f587ff0b2a376a3cbc6db127e24dc1c084930d0e250425e86990dfe239c43f892f12661e5c27b84f919fe162c5ab89af139a2b9c36280d901d6172c3c28745081a2cd25abc79510c20bd417986e90206083c2f68b568f2f1bfc59588690f3a0bd45648bb105e51b6e49b8381128212f434c86ff0db624e46f18861139a1b7e2df86c48db7239c34383ab1a1a24f21d5c6df1bc90e0649b849307021c0449f8b6d127a29fc3438939081e239c56487950f321f2c2c2854716ce1b6c3a24381926e0e04473849301d20eac27b84fb127237c436f893d11ce37543cb43ab870224dc07488e709260eac49f8b6d165324f41d387978f0e2b9a1d5c49307561e5c49c43ab91ce379449e86210702))) (q (q (ReplayFast.packedGroup 6 0x24cc0af8c9d03fa239c03381c7104607cc101820108ba24042eb85df00fe2ecc24a81530dc60d141a1831b033e19c44a9819103a2027439c8ae90eaa1c2c092814908261cdc3a541078bbe2eca030c05f127622c449b8061127e041c47381311015041e030893f00021af402f893b126e22c423980e310fe24bc499830b119e0b5c48b86a5067e0d0417387870f1e1d444e987ff171e2fc438b87d5141212bc25d82e10a4e0494095805517aa24e420781071ab90b86458893708e62e3c49f82e1033e0ff45ea853109f624e2185c93f01c612fc0988bd5157e24e43c789d318ad0b5e358806113fa241a030c001066e017c49d893705ae12bc25f88cf0616239c12486bd1162038c49d86b1193a019c22e88230b6a0b9c3c689bd10a224f42c8806115aa24e423f838f094e0e8c5038039184d0c2e49b82d70002017c458893b08e6162425880e310fe24bc49985530e962e3c173878d137a300c60e42d78002017c49d8701126e22c407184730aa61fec3a580bd11ce0b5c46781a7024a14b408184fb12721a1c3b1878f05cd0b5e19b82491162038c2a988130d7a1ac464e806710461e94239843918ae0dd449c859b00c211fc1d18389071e2b7449e4249867a245a05ec22905fd000602f893b116224dc05e800100e704c449f81fd13d9009e23985330256029460a83fd00b61cb43ea400180be24ec05e88b1126e1c0400081fd11ce009c48b8ba90f0e271442e857c804f239c01384bf119e12bc35e80e30d62019c36a85b503e6080c10089010c62175c5d98249194601ca124c2d710d2044e3c88ba880e70804480820303e612fc467870108e6038c43f892f1266196435082e515ae2d843c6855b0e5a1c543e780b9104601fc371819f15ea2bbc02d40278e02038c6d4886119461fe2000c93b00be02f449b88b1004e07f403989170d4a07cc10182d710c226e435281f304060b5c430880710d21e7443284b1097611cc43f892f126630bc089871500021e145b087690e8a17c43a184270492157c2c1821b05e5044e619855702250b5e380847301c621fc49789330dd21bac2f8851f16c2288c082871480e724ec01384bf096212ec38086bd10fe24bc499830103e6080c10083350f4e1ea4387871108261a842a485f117c9009e49d870100be22c4239887f125e24cc0fe8073122e1a941918325004e1f5c3ed89c50f3e21743fe8bed180a1ba437585f109f22e8c54b82f3020a14cc0ea81a90615009e352870108e6038c43f892f12662fc4219843901aa315c2d1840d0cb6009c49c886110ce219434387cf03e630bc1bb855b0e2a1c3c3e6878308fe17c439f8bef192209240d482b880e7017c458893b03fa239c380847301c621fc49789330f561f5c3f087db10ba1c8c3fe8073119e069c25a812b0a66130c00e83f90cba016c35087090e4d01ce4e986b1060224ec38086bd10fe24bc499805f1162057c03381c708ba16d40f982030402240419a86310bae1e9c3d487ad17661c3c3998073092a104c3e686a10a921d92039c7db0ffa1f7423983f506ee14cc1e581a900e5071e35881eb09de136c16b82011202071c6c0807f10451eae02f88b112761c0423980e3086610e406a8c57081a009c49c86870b46219c3d58819119d1eae18086bd10fe24bc0af81f304021eaa2d1c7010ff10b5e277888a817b24dc02f88b1127611cc071892f1266200c3808131157e1e1c3c7879f10ba1d444e98bf1141612bc29384bf0a3a049448389170d4a2a8418386f10b4605f405e82d69417017c4588131157e1e3c4e9893f1413038c62b89ff97aa24e2098c1310d621abc356895f155e35ac5d94131927e1b4c52086d1120204c455749ed91ce202e2cb8b891015241e35886d29033069c23f8c908afb2f2449c8ab10af9200e02f88b1127624dc3cb88e7100624fc2cb8d4d10172cec49c480391ce200c3c3878f0f1a271442e89d3137a017c45882f5020624ec07187f9095e35341798939041e15f448b845d0b6a2144552893c8afb1a945e386e9127a17b42be47f988e6315c49c86870ff1200e02f88b101c60b9a32ec6e90cba1baa3fcc43318ae103432c89390dd6126c23f84f7166a24f23cbc22900be0bfa3b1c7ff13a611cc2198c570a5a10345ff89388eb7083c02882408e3b1ac46f046ef821637b2372c4110826051a371c4db1b551b6e1bb84388cdb12ec1fa85328cbb13f465a464589de136c693463d960e1b4c36884db0ba6349a318c4ef0bf7177c36a4553935e0b9a234c36906ca251456b88b287930f0c1e4856680bf017c4a143f793c617346ba43ab9b2a26521c2c9e313aa29821c0c41919750b5e0a3875b16c109fe012882280bf0bf402f423d81d60dec5388114844703ac1bd811513da10e20f7c0d91bbd04560758c9e8227036462540f58be60b5a02fc05f127503263ca88070ac5017e249805f11ce044c4a086ff0d32032407a8115088e1124257837503fa079c49f878b120e25ca0f3c5bf0b121b144058d12822b25042b486990dfe2204497840d082e24e427d81fd022a21740f3883b066e0cf42a4891703de131426084b3119e35442b5897718e107be4a086991102088c2b5896f0f15045620b894111021e1c42789e313b624044b7838512e50326473893d042a044c4a0805f092607bc0648939022a0eac07ac9410dfe) (ReplayFast.packedGroup 6 0x13646c34a5b80fe00f452d825504f12cbe16d836c85370a6c1724b2981a2339a592ca5d13aa292258cc3d90bcd2c3e33f87ed0f3a0bda583c4d918452c0e27584d9176d29362428444940b11d464044bb949a0b92258c2031a2910be25d84b1085e281257dcc251782174c4884af199e61582577c6c50cae1d0228bc5ed0cb912a6254851694cb0fcc31a46db8e9626e4285c0dd1a6d107625d86da829f1a2c4838a6514e2174c16e85a5083a142c256860d0dee053c1ab461d8c3a2de24adc69f12b52b7e2478a6f0b360bfa569cac902362e0a559c4e30bbe2992558caff154712bc53e4a918a0e2c0a543c48f080e150a541cba90f0e08344e2830316f9297e52f86d294e317642778a648b6316c415086188e7f0eec39f4a61882210ca52fca8d0d16370425184f28e7f004439f47ad97e230da119c58903f208ca201c8df09ca265a167c19709561442110c403059e1eb20ecc46f089e354c5e88bde82f705ec11040e181c207643a2465392ca194a528c0e3175211bc526c10b053529163c38a25841a20fa511c47d06b1285e2c28c6903f235cc4074a0b89562892329c949112228820ecc65303b20bda21bcc95086d282627b883e940f302434c8974940b1c742b149fd848a2a824f6c6af0021206635c881892b732fc5244953804a207a3c1c7830dad0bd60058003104d086617982f50432085c57448e588e228121f7c10b08e20fba445c935088a0dfc5ce487b921e00941e5881e90a70144403884997860e8a22ec64b01b611720e6c6990ea50196202806503990fbe1f78ae0903316b418f480b81b62b7c17548038d0e284a3fcc2bd00011bbe15e86ee8fab036c35147a78f4e111a3e8c0f902f11eb62ee864e8f5315ac3d447ab81e203e441a47a9804a138450e87a7888a24d4078836c8f2f00ec1b6478993b6255c564478581e203e441347838bb22e323b4c6231179033e067876589d613641e54763808e01142b8474382a20c3c07f803716811cfe00480131825149e352852716991cde4e2821305e517be20785ee88431bfc6c8407b875e01ea1f1c3e30841081615982048e4f1bfc39341c58cf6071200cc04100311c5615e87148cbb19fc32e465588da35b2324c46d0c9101ce61d80728bdf19542f74733857a2f62097c2bd025d01ee046807a851b1a64146472d8d02214a0d5c3e9035510860208420840b161410247278662285a1fbc343175d071619e81c4813f0cbc1fb4019813e006238ec36b0f091c562368ccc8e2300946c146e38b06291236ac68110f51a8e15e895a8cd705bc38e465d8b0a2d9a325c6ff15f5192633c8d568c870f6447243b38d020eca151c677054518c615e866a8b33011c5d5406580ca1662311c6ff1bc517e615e82f48b8b0af417945b989be326a2d2c68b1a81168e3418d0284eb1af413a429d891e321a0f2c29d03c9164632d8436851b1a843518659051915f62ed8b128adf123c5cd456d89c62b4a2abc48f190e2c32293c30503ae086a267c36506d6157a261c15107fa05ca253c6bb193911764ea82ea8843015c3e843fd89aa13941e5cd810d72004219ac36706d615b2102c1f90b860812185c5470b0a2f4a067c151184e359c06780830cd210846c042e196a20f6c32582d78542273a146c4cf15d5052647c8dcb119101d646488e311f229042ed86d70d5e1ab42778bf88033006403a40b98da61ac432140b186d60d942b240618bb21b5a013c3cd070e01a4058839c8003017c4588933125e21fc49d8881126e038c239800112821bfc25e8cf112de25dc4b9832f029207ac05c833705ae24fc0fe81f30406239c51a8cf9004e16d413d8281108a01fc35d8153129e0c6a013c4bd0d321bfc2398c4d0d8a34a42ab8377109e21543a587fb10761f6c01380610822104c0d4870b0e2a1ce43e68295051a169216bc05f116224ec49b80010292250437f869903fa239c2df8c5b049724e40e3c59b167502e623989410dfe12f467881eb12de25cc4bb8025065e038c43f892f1266071c49f81fd11ce28d467c81f30406092c2da85bb04f60a04422807f092a208c05c8848849712f434c86ff08e621fc497893318b631343628d291272155c1bb884f10aa1d2c3fd88610d0e20ec3ed80270dd21bac23f840d0822104c0d481a309ee117c38a870b071e1f3439c85f91279071e07185bf097a1a6437f84730d8a34a442a88610fb61fe20a4c05f127622c423989410dfe12f4678832f0d32038c43f892f12662c2c2a987950ff621843cb88e7029224fc51a81c700c216ec2e5824906860742124c0e308e612f42a987fb035237343c441d194421e945f841c78b2e16d434c86ff10fe24bc37486eb0bda167c32483f30a6606a42e58a5105260bca0a4c05f1162038c49d8473128212f42a988610ff61a6437f8b0b10fe24bc49985b90b8a29cc311865d0fde3072039c71714a21f545d340618dfe13f40bd8d088003017c49d893711620184000807280cf0a442b7400180c2000402f8249127622c449b847301c621fc49789330602019c46781a7097e07f40f98203040205244d781c682931c04499874b0ff604940958533030605220e3c47301c626e45f88433087203542ae86590cb60ddc38787770f8e17c439f828d049505261fc834313d5019e358830112760cdc35e88b1126e11cc071887f125e)) (q (ReplayFast.packedGroup 6 0x121e241837f089a221422484dd0ce21cfa1bfc38306fe2d8a228c6b318f5057622884830d061f7c24382bb0952070c270817302ba065c29f44878d6e309437a86f70ce20b6c2d88a1d14160c5a228c9730d6e1a0c3ef8adf1a721bdc37a8c250a1216c424382db02b60c5a098c3c708a2110c2b78451066e239c098893c89a31a2c5028417090611241c98a6e88a30cdc241834d06a20aec17c856f14de0bec1ae815d0952114420b8a2307261122254cb47179d114622884a882bb13840b9815d1439114625688f308a22322256c78913b6262c3928786895322ac3c488c088a3042c3ea444385fa2b7a21fc9bf17791086083890087fb0eec009800900220db41b88444878f26ec65743858702111c164c6630e7d0a6e2e7826b078e159a11dc679041a217411d424b910225dc4b9896f0496009427087a90f4e106c21f88230f2e01fc0178a5b149605e2125c88112ee25bc01284e10f4e113420d8bd0846f0adc11b418f8d4a311a098c21503fa0af4000878905e631fc4d5879512821b4440385b510a102be4e98438813f17b431c4001813e24fc17f84930b2a000204fc93f05fa165c458809f0d221b6c6708489127224ec49b80e317122b540c7813105ce0b244a081eb015e1d6c36a42418dfe0e1211fc32f070906f606d8d7a820f175c08340e18dfe03820c7c2411711031649f85950189053e2078bcb0e9626e45e64135880231e2062c229018904ce4838916818b29e4000c09f018a00045378943057a0bf4473893f13b61e1c4e289c718ce2db449c893d042a2b242a38b830cba0bdc22886e110750006000893f110204c44b9896f048200940de84c3104601fc0bc817109ca13540a68bb3108a0b042ea827c818b027c5378b42813f000449f809f080a031467b829d0aae198c1d28447047e1342067c2bd0a8e16146b18bbc818b24fc49b88b1018a11bc4ff40c5927e027c49b88b101c6101414e8c67074a0e7449c805106ea042c2078c64813f24ec4588001127e031467b8bd519ae198c49c844705fe11c4257809f128204c42768bb1196e12ea04fc8b1127611c427d893f0dfe1c9c629809f119e245c4808a35019d031653787f8815f11cc071810b18c6338a032c0af011e102430f4001927e16540008065116204cc0628683106e28c45a140c5927e1654000869480cb24fc5ea893f01a221fc499892f1272053c4a1806512761fe423884250496042c14d86a305ca068c0d381a9067a0d0c4da88cf122e21543358421128101960a7811d000204d449f8881080a110c03280ff01fa031406184ad04820ff42a1853b038206c4254818e895b24e40328937127e10142ca800119c220dc1d280510fe5019649f8405127204742ca8001026a03441258065053a03ec1d284e100a2042c2a1819f15f1110e0a789431272034448b844302160cf43514443826225ca032c4050b2a03c414e8557073a110c032414f927e16545378001826a034423584890926123c23f8937116224e407f80fd018e030c25684f7000228943eb40018ff224dc207893b19c631644a084af0002053a256c7f90d0624dc207893b127e181432c8ce318b22504257800114e212b45d946598d061f5c3f089c50f22196448b8a49175204c44a046598d6e1bdc19b8ae084ff2d5c467424b826a04c44b9896f048203c413f4241826225da09ac135127600e4015893f091e165464641358a3224fc15e82410b2a04d2120c2411282146412580f90cb21fe455784db14f9053e36c8941026224fc0a78a83127104d602f813514dd092e09880d115e6092a32cc0f900021b42125c93f116203444678d7b13fd0906068893f0d7a090449b80f9119e25bc17289b510aa192c6d0424181a2090448086bd12ee092c2e6820105d612f43c789b513a62154365865905fa3144458424b927e165447380390056034461d8ae701e61e3c46789d3147d090635e802b006e24fc5ec85951162098461d8a350482083c36a824a9877146421287f90d0622c44738695198211fc49c4bd9927e00e401580d101e6233c4b78595147e1f843c88d34947f195449c849305fa0e8c4738389071e362c49e47f98ff2250a36dcbd5127d119e36d8bca819f00940678bd908ce208a070c4bd0cf61a6427d840f07de042c51f883f068a0d0c0d487ed0fca1ce43ce89b901c23142393c1a70e4d30ce15b82af14410cce2e383330d99309e34d85bb0d891f4e3dc87d2984b1adc18c85b10de93056204864c94ab009445646eb981e1b4a1a0cd9b14a906061a0830703021baa58acb15198a34e2607c4d71a553026100832305c52ffe5238b5897cb0954482827c97b72a241288db8962b141458a43b588e60ed25ecc025019e2f4607c882280030af44dd86ab00012f2e06e8d7a9793096c18c4bb181c6036c49b84ed119d0cfe19f8305051e1ba2582c68916092ebe32e8bab8c4a2b025d3c6d70da61abc54c4ba39ac21bf41884b9d875e0ee42f24b9388f233625bec6b908c12d9e23a8cd888a70ebc1dc85e88223115422981110b3108ce159823296c327144f4c21513d12d7637386ed050e33525abc0f110452d0e15e805e9683216c3c88abc819f03c4067415d883610640ae4185830a17e2019c037006605c2415c3e9105617fa59cc10b131d119e103807f08ce33e459a85d50011033e16d80ce966b) (ReplayFast.packedGroup 6 0x97449380d1000e266c17d88c107da267434f8a49136a21543a943ed98a6267c55388db0587069c25d425d84ba243c483899d065e001c4cd85c70e06034417282c3136a24f446d885501f203c467686c7103e267c181844305b23092161c32d13ae04c212ec00713360b0c4ce870304ba236c161899d098a0cc40688007133616fc4eb86cc8587098418080b884bb03e4078895284b3009444d876509d6136440f8b5f00fe2f92030c32705c5001e39b88f703fa001c493806111b60c94171878f0ea224f417d8bd5118206f44c5406180c2267404b848709861b4a030c0611302001c493873711ee07f449e82bd12da0c9c34f84bd05c61e1c3c789b5138a1d444e988550d96172c2dd82fb159e230423980e318622e3c3d6406180c209644ce406189da018450d4259800e249c39b88f703fa24f419382e30f0e271417d8cf711822dbc181833d15c1001e49e83ed0e6e226c30f8a47000e0b0c12e86b91b4a181c12c82d91831097649e889b07da187c523800705860d842ca860504ba193c323840105422d7c0a9831684bb26741f6893d113609742f48b5f02a62f6a12ec93d058636bc2ee860d121e267c120c32f0481025e2ec8d6a800f24f444d83ed0c3a187c5238a890136223c63b814d11a21cfc12e800f000e025c67b80fe8e7f24f41f6889b0e6e187430f8a47013605344688a8918ee243c52c899f111e230447b81fd0b5a2c4c67b899d13021bfc34c85cd1615187e44d808f05a606fc2048a590b2a187a1f6c8db0e7e0fb44cf473f8c3a230439b88f703fa11744ce86b10da6370436885d316be135c4c08bd508791176198845c87db36d436c88db0e6e23dc0fe8519130203a439f899d06620bac3c7859519ae274c1f6473f91b6260407486b7127a0d345208a5f121e262c196846d081e2ac2302c6b10c0a241a261c6d109b6130a39bc2f912791c9623f8489131629444c045c98d1629a42e447098eca05ca370c07d00fe020c52386db903e1b561258c9c8d232a245ed825102ce09f232cc47f1315187617d893c8c0b136c27784c30da117f633483188b5f1a7425986c483ef0acc0fb459786861cda0d5c5fd105a13e427e81ab0f8a130429981a90e2d161e0cb85108ae3271456787130e1e02fe09f80be80c30184243456f8b32084c17b45378212068409244dd8d2e1a642218a8d133d13462698b5e8987174c5af44a98e020fba24ec2b303ee1872243c6af0d5a2d7a221c69f0d32249c1a6899e887b14644c58be10fb22f2a122c68b0de9076e108824503b50ff658a8b5e87db124c23f8be111810d6618389ef0d8d0cce4ce832f06620c9c49e890f11b6249c0e184e1004a0c8440f80f109850c8603f87d086230c0c37b428997b605d2125c6bb0d722d7a0a2c30319c223dc4cf81f9118225b44a888991336375c15985c300ba0af44c080e305ce1dbc3c3878f0f1a084410989c50ea21c7c4de89f103ee1d045f98d1300ae2de432b865b06ee089c4e18a21068e051405f422782fe05ec0c380bf085612744db41e983ea2af20f0c1a71015075606982e4836b1a9412383ec803b042c07182bd0fae1f844e287910e462b8417b82e7024e04940bd8291045600746c2419983ea0acc1748a3704d504e610a85870ae104c62628703066504b63528307154204f409f8b7a81770cfc011833d152e2d3455086e9017607545d040cb93be2daa02ec3c7090601740688db50d060c443ef859b025a0bec09c813109c2070c6448be3150e150c1fe815d0196227c451887511362b9c4df8aac82bb0cdc534834d001a228c43a82f505760c9c25641398906105c5118a910726030408b819902b904c61e3805d01a236d43ef83110b3604b417d8483057a04c446288fb133a2b9c10a8d8b0f0e0e244e2835916720bda098c2bd05f60c442cd85810fbe1a0c0688483026221d447c88f7112e2324455854706620b943c689b5137a21546b4855f11c60dd409c86a3066e06d42228671081a19a420d895b0dee1bd450582bb0b620c820dacd39095e13743658a8b0d3e114415d89df149e0b2c59b415d8d06141c5468cd90d6627da09cc103021623cc20b8a9082630af4068848303fa2b9c09887870f1a22744cd88c3138a271c38f89bd042a0bdc32e8ac108462ef4084859f0512028c415413181a210942df81fd15ce1e344da89bd10aa2ab468984cf0ac22fcc4b688db06ea195c19886cb095e12e41e484450e12106c3da80fb002e0df2096c7df0906250449f893d04962da447340cb8d661bdc228853716d5018e09680c1191d01766da83c7026201740ae86830fbe2b7c22184d10722078469c8483090e1acc22886f50dee06d42d7850916d6018c29b8139073e032c501405d878e04c40ae82f90fbe01740f0c89f114621d45b4889a80bb1a0c69c82fb0fbe0be40ae8483090e1acc2288a8d0dea1bdc4ef82270bda16bc2848b6b013612bc270853700ba0dd41c1843d0ce607840f48c2d165d07a617c82bb03d206e442f8b4b01b60b943c389b5138e21542b7869f0b7e1b2a0f4cdd705c61e1c3c689c7137a15bc6e485630a8e266a0f0cd3303c21e5a02ec7df0d061bd42d885ed089237bc338841b00a2017418c8c13057607a40f582e30f0e1e344da89c70e3e2154254856f91f619744ce44a99bae1a7c52e86cb112e08e4317865d1335))))) (q (q (q (ReplayFast.packedGroup 6 0x12b20a2c00713262604242898b09222d9c20b839281ff001c4c982f911ee155c4cd8145133e08944c58b6f18ce05fc2c081fd090e15b407f422585f223dc46080e312da2264237840f003a315c25789070bd2249c5dd82e482ff05144cf800713260be42ab899b091e23dc34a8dd703fa370407f8d7f09a21b4a07fc8c101c62b9c3c689bd17e61f3c38f878f0ea21e1c4e28007057a25b44a88899121e03fc2e1823305660ddc1bd8bd31836084c11c86570cb6015c5bc822707c6305c36e8638828b001c4c982f90aae1b6434186ab028a243c5598d7f07f903fe48785c3158d01b635280ba800f097407f8007133601b43818701127a26744cf830313762a540bf8a191b862d7c6bf85a7121e168c191834d124d05fe003899b00da1c0c4ce80ff048e12bc4b68951113208940bf898103de36a43b6873711ee092c3c7878d13a626f45f88c590872196c0fe8dd706f60ddc5f98741136e18bc1088cea84972ea44c0417f800e266c036893d0e020c0c07f899f152a1c0c4ce89bb048e13a45af8d7f121e36f4036800713361c04381899d137624f418180ff133e2a542748b5f1afe243c27688db034e091c25787870f1e1e344e2875f0e3e0584181893d12da254444c84890d2a0be42c088f7056605fa112c007133601b449e8701060603fc4cf8a950e0626744dd8247095e25b44a8889908d611cc294869513020be42c084ed09d223dc46d8b5f13b635fc3c3878f0f1a243c4e2875f0e3e0acc0bf816080db01b407f84af000e266c4a888990496236c11284ed09d613644ce893d16be0c9c19782f9124e243c47b82590d7221ec2da85a7002e375c1c086c5109e216c42a8857138a1e4440487cf1a4a306c385837f070b0fe415b863e86ff0af44b6895111322de460e833706fd0e0634c844306ff267c18186f4855321644068aee844b260449e82f911ee08944ce80e308e603fc2578007133609a60fe85bf15ce2bf45854225930224f417c88f701c611cc12588db01fe12bc003899b12da2544112890f03ea0b9c2a98dd70f1e1e343ca874b0eda088c11989d3137a2e3c24e8bb902f6270a125c06d01fe12bc003899b12da2264198832d064a036c0d3899d121e249c49e8b1305f216d41ec85d711ee2d7c0fe8ae7092a135c3c7878d1302274c3ff89bd08e62ee433682230e3a1d02036c06d133a001c49e82f9036901b607f806d048f036c071824680db24f417c88f701fe12bc003899b00da236c27684ef1302121c368847317522bfc2da878d0cb607f44de874080db069c07f84af0e4a01b44c08473087a2ea457f86870f1e1034648406d834e24f417c88f701fe12bc003899b12da254444c84e909ae121c5af81fd1bae16744ed87870f1e1e344e2885d0ebe1c7c3be816102c635fc48782b303da170c119806d00de099c0bf89d104262e4412787751a8d05fe15e89f119d630d402b821316f205fc1a3813f1385091e4c084ed11b5089607f84ef09b62d7c2438d7e81ff24f42618269133a03fc493869f000e266c38188b881ff24f407f861d1182001c4cd8269133a1c0c11283b50922091c12588db04af036c161424b86fe18744608007133609a44ce8703044a0ed44c082570552092c1c183d70db50dfe07f861d1182001c4cd8269133a1c0c11283b50922091c19b834d0dde267a125c2d90552366c1eb824b17922d7a12bc269133a001c4cd80ff0c3a1c0c11288c1076a260444d817702f22cd40a881bf1512291c15483831096207c12b83190d720dfa154c61d1182001c4cd8269133a1c0c11283b5130203fc6d64225800e266c134899d0e061874460824701fe226c49e8331064e0cbc46d8927121e009419f8d67051205e40c5819f037e2a2452b8a4704a21a4413c85b505f21e5c11282a90b4e185c36c89470d6e0c4443884f71302342407184bd1a521fea19fc02511361b820dac99b0b7e06d2134c269067e12244c0433f8bd2187446080e317522b5432c82698c3a2304123800713360af44b68951113209a44c080e3127a241c2f4892717522e243c3878f0f1a2dbc4e2875113a626f434a8c3117e20be42c088f7171e2b3c39c81fd180509a607f8519084a24ac1c0844d1526111c24886710cc60cfc4cf8d5b14ce09a4367433f8c3a2304003899b0e02241c629892684d3169c1c24247848e097630e88c0848f03fc2398471092106d647b8dd7030307f409b416b996a2d7431b40ff84ba2604068800713360af44b6861d118203f4239815f01fe267448385e9124e1b4c36b8bb517521a9424385b50e021e1c3c7878d077a177c3cf885d0ea2274c3be890f067e06045f8820102d6006457b81a9186e15240da416b84d609a415a8247186d03fe12e89810c3a230449e80fd000e266c44d8703076a0c9c1978927121e030c144807d00fe020c52386d501fd030e07e8605018605340b580ff14ae00dc5aa83608c0b05945ed45e98da6241c36b8487124e177c191890e87db0bec02f425d8c3a09742358519118211c469f898b0d2a105c1c98b9284bb097449385e9000e266c1f687030e0224f44ce899f06060bec55388c111b6069c3028479082e2e4c1c98cd68c0b230406884bb131517a619283270646236c4ce890f01f203c45d3881e87db0fb44c58b93082e11e45b7861d0d2a0e4e1c98cdc89870be447b43ed927a) (q (ReplayFast.packedGroup 6 0x2d1436c830301c2032433882d905b60054244893481930d345a286d90606038435b812d062224c44a384ab18460f545c985e30192161a0f2c003127e0d3435b86d906060c4437a8b45025a091c1d783d107aa079449889470b16065c150809b0bc609c406483610b0e02b426e41e5927e0d345a2812d0bc6000c16d86d90d6e0d3418889830b6a079418b81971416295c1b082fb05f22a2446188f909a2038c21f8ae683cb091c16d83af069a1adc36c83030dea0c442c6827101920d8417d82f90322045c0f283d30a21091e1a68b45025a1782070c3d901c104b636c830314fa370c070c4a31845032613882510006277c59b40c5865204b2049c38b0a99024619685ea80f7000c1e783d900fe05340b48a5714560a044d68251062a0c4c03d809a811711dc22f404f81b632c2026c4790091012e06d833105c901263288464807f18341a786f8804f1324074833105d200363c789b513a62154005caeb0d95000e0058003001a0974026848700060034005882305f6000c006800b0fee085401f804d0912012c4108681004e20d40278049104e042c23882f70a8e161433e81fd0f2a00544038595109100fe026800d0006002c244804b10421a043fb8027007e022c0278049102e0384413810b090e36d410a85470b0a102c1cf837503fa017606482f68097013c025847910050136006800300160174026882680bb00340058003012220840458027007e013c024838708fe01741e64091801a002c001808b012602445168027106a33043fb405d873e16542054027891e097c027800d0006002c6ac80271b460052013cd5905f6000c006800b0fee00fc027805d102e031419f8487004d031606282a30b6a204c4038bbc80bb003400580030092356417d88270fee024c048808b009e1b64123882100ba042c0fe8a2d079a18c410a833e80cb15a4032458d8ad216c22c5c5691849001e2c680068aff2c14003457b9736001a2bccabb000d15de5768006816702cc003456d8f5e001a2abcbad000d15462b48dd88a9f15a46eb452991de001a26eca27000d0b1e163800689a3346400344c38ad231e2256c569152912765e280068923343c00344878fbe001a221ccab000d0c7618e8006887b31b400342a5854a001a1fecbeb000d0f8e5b6800687af21f400343d3954a001a1deca63000d087e10f8006871f0e3c00343bb8c16001a1d0c615000d0e6e30780068727154400343918d12001a1c0c68d000d0dfe3428006867f163c00343338ad2186217ac57f000d09662bc8006849715dc00342458af6001a112c609000d05762a78006829f15a41c841358b16001a01fc135007e0f441ea804f0092123c1cf4135807e0f441ea804f00920034001800b106a04d41cf83a1091211fc2cd883d1126330443a413590de038600680030016013617d8822807f00fc12f8874807f0034001800b1046053c08e80e10d061b64114803f07620ebc04980910116013c025804d145a1f7c2448a130c3201742888d5b0df21aac0ae404d807e227c2c480e1076201240268893026a11bc24783ff1bde0dd46494135876200fc070804d11260034001800b198220d2026c6830452227c049804f009a0034001804b001611fc5528465000e1864334820b190a051409a86f4828b0d3435b8244826b0d6c0a287b081c300fc44f80e1026a163c44d414f85f621ba09ac0c5114d0386049803f0762186c027804d0af2001c453889f018b08546a18813100e206c3ce80930122022c5a68aa916262ab4451403f8762013c0248883111200fc00680030016188409a858104be21d4200825908fe124c1d08489091e224c17a83d3107a20d4062814f114e038411288a2826b092c09a808b0126024419987df14590cce44082f910ea003402780490666226c2c58b6d08d60bec17a8c9306ea10041d04333849615a409ac3b10b2a04d2125c00d0006002c12588351ab2053e12f8875009e0c7400382150d060034001800b0b2a0bec67b840104b20bd441e864f08fe0aac166889310f2053c50b881d14e2228a12fc00d0006002c12ec2f91045092e1258d5884b3013c02485950749092e0278da2848f013c0258d04844f27844df8d68844b1b4c35786d70bb20eea0dac3251a6905fe06f8c9e828b097c13d4007927a0bec00340ff8b9a1c6c4f2402d8d6e1bd437b802d162e0c64065c31705b6282a016c00f05b2282c18d4007800e1cdc47b400781fe267400389931136032c1998331064e0cbc49e88db124e243c0e1833f0186139426a8b5f10f60954482836104f2291c0168a42818705e406182888197089c49e814501fe2674003899305ca26d442a817f1302032c4cd85951b4631841c881c306be137446d8a3b09922772065c17f130203fc4ce82290c42032c4cf86fd0369032e0038993091e089c49e80ff133a226c34180cb044a0d3c2648d3908a2236c5af81c314f505fe07f899d028a0b944da8855000e264c0bf899b0b7e33b402e899e844f12bc0a2822901fe26740bf899b05ca375c0fe8d78844b266c11488c11bae07f42df871b157d05fe11480070aae264a0a2c93d1182038c4c080d1000e264c06d88db09c2121422386630d2a11340e1839b0a8503fe49e8007132603fc4c08b7101fe001c4c9898109be121434a8145089e0be447b8907124e17a446083c7067a) (ReplayFast.packedGroup 6 0x151c15e821515ce362c3c389c508c620ea242c3271365120638d82e888c311ac2408b2d1311072626481c90a1510ee1bf839313f2055a1eec2250de50ef623b83bc858316e444541a58256049c0d28ae884372d3454b821b020a30320cec32505c502d637a86f30c8e02d40ce82c105320d5a1eac12d06350f161968dbc87572b04315865c870f0a8437b42d585b227020f2c4930af5026649d82fb132e079404c89bb0606266449d897f117e0b5450c8a7d1b860b0c1c3890d12ce290425683d6870f23d40fa889512d20e0a16ac99703ca02644cc88bf12fe25a44c48d3b01c600745518c5681330b54100897f12760bec45f80e3057a22544b482f9022e23d43c389c5041a0e0c4c48d3b02162b843188099163e0d1410a80570add0b564bf893b05f622fc071889512d20be447a81fd022e0b541c1cbd507ae154403c42d58f1e274c45f897f112a25a44c48d3b081e2eec62b84af017109d619282e883cb265c49d81e504ea16e448382bb05aa24341918487010a16d42e186cf132a197c67b42d5974e2a0436b86d3106a177c4f642c385f224ea13ac93b0d5a35fc486848703ca1ab464283aa84cb0bec45f41e585f223d20ccc65d090d065617d893a82db0c0c67b899482b722fc100832f0b7e25344b480e302b624ec3c7878d13a61c7c3be82f911ea16243a082b301fe06642b38c490cb627c414d84b7099210ac3e680570e6a2f720adcabf117d045e49d82f915ce23d2077c2f9127d03ae198864a81870c9c08b8928814706e447c8971113a154403c88f90aa2151c0dc8971113a028c17387870f1a271438f89bd1b8e0322051c8f90146276c3c380c30f19028e07588f9042a15442a381b9057a25c444e80ef0e3e26f43e58ac1084603245de85631662197413280a30f2a167c1e2874500b21afc39487b70ba103be07588f90aa2151c0dc82bd12e222743cc80c90ed61db44038bbd166216d441d86970d7e1b444d040c9842a0af417b8ac903062b042118287014615d2061c8f9138a2b244e3865d052a085415e82f7030615442a381b912e222744aa871f137a2b042118bbd0ac62cc4051859f078a20ec66a882a80f308542a382bd01c618c41738d8b0ede042c08487870f1a0e2c4e3871f0f82345c21180570e2d00c60618929019224fc01880ef134201e44d1811705f605b4244815a82db003c2da80d101f60b9401289b51632179c42a83d107aa2aac0f2827508762fa20adc15b0832308c1ec83d50899056e4a584471846179c129838681df268403c80150bc2106c1ec83d51296111406880f101de11ac46e88c306622e4c242898d058626520abc00f04a60094230411786620cbc46e8025122103de27d8726819324a449f80c300620f7403cc035077216ac2d48b59066e01e457d8b1d01920cb40b788dc819b105c1c08672819327843c389c515c203da03cc03516b20cdc40c85ad0b5616a41dc89a1163a01e400a8461004a178a03cc151019a237433980db06621a1c35180398216263201ac2d905b60052018c5b5127e032401883b90b5601e418f83170cca19c41a58157134200e44d08337000a24fc58e811d022e056c4ca848508920d6c01d803504f2178a0adc9a30cf6146437f851307de2c044c64157806216ac0648079063e24fc18b834b066e268c33d83b915f60b5428c8513163a05bc46e832d01b60b943518787021627144c68479163501e649f80c900620ee400280790bae0e0c0ab815b012a02340c5819502d90b564ca84df120d05b649f836105f20b520abc4ed01f2038203cc3830b6a268401c89a30d32001403c80e1095e13844ca82750d8a213c42e81570ce212240b64157934216a42d58b59066e188c07bc98d082e1a1c33940e190e236642a6407987722df433888710892121427a4039877200144d180f9007223745be83310ce21bec4da885503c900c6064893f07ba01e418b80e1006200dc07b83af02ae168c2f340f7819224fc1ee8079062e16c407080f9000a282c61183d1134203e446e83310b3a16d407b45b187b216c2070c3170b3a03843388871129616c62528c2281c30c6433480e080f30cdc09685b111ba03e403c8d99166a0f6461145b18b3a26844d185b506622c7406d82e50d4626d40858855131a105c0f245a3876e09e2064c5ad01920f7648384e909ae308a064c5ad127e03241ee83d9160d0f7607c85ad0b3a3664438812d1b36308c1ee8179081609442f1459d87aa1782064c8dd019224fa07bc0f711862e4c4c689a30df61e3c4da875110aa06f40f28995087614ea0f2c69915561b2c13a84af149903264d085ad134616d42f185e104a20f641e88331019226d442a8aab04ea12140f285428193276c17c88f88187032449440038006030a2c7c0030c09161e00185c88ad7000c348428980060a222b4c00317c915360018bfe89bb000c5ed44a380061e5a232c0030f4d117e001856a887f000c53541b3800606ca0f1c00303c5102e0018a88879b000c4a743b78006295a1b6c00306d90dce0018372875b000c1db439f8006294a1b8c00306e10e1e0018660862b000c482431380060eb2160c00314e90a860018a6884bf000c52c425d80060b02123c0030f85079600189de825b000c523409b8006026a070c94b0bc100be00180f9007600bc2f18a5714b5032649f81e5069a))) (q (q (ReplayFast.packedGroup 6 0x2bc04c8420815f0af402f88b1000a036c05580010ff208042e180af05d624e43c689bd10a22d2468340af88e2095a055c7f901560c8c19682bb02de233a055c7f9015602bc3578a1a820f00043808687015902be3fc84ed08421b5a056cc53127102ae48087f9119e257c1928b13020e026626b80b880bb05ec6a24005800a02aa019c4010af100162a382c311ea161404c8033132a001467b816d17aa198c33a8699131207f449d846305f6085406888bf1ade042c1ba805c8067026401982c311ea07f40558aad100a203c4e38773075502ae2438004807b021424340339276188400282c302b6026435e803306620c9c46c8925004a1eac01e849309ea00bc16a820b106a02bc02483fa805f124c19081af081615ac017825110e217f4225403d82b602640198327124a0cc446c802512760014581876504aa20d418a807f04fa00f44cc834d168900f60ad809900660c9c492833111b200940028765106a24ec5818255062a01fc13e85a90b4e005c25782c311ea07f42df82bd0d320fdc362884f10b621544e289c70ee62024151833f06fe02642df82c311ea162460d8969129a0bec12583fd117e083c15b82f080670b0c47a8099004f16fc2c48180800b24ec0ad8195124a045c4cc86b7069a2d6c002883505aa24c40aa83b70276251c128809912fe00cc46c84c9066203a459b819f0366058445f875d136a2ea2002c033032a249408b8999069a1adc0028027062e282c1884027813200cc46c833104ca0654492815b04a225fc264811713320d340138995058623d459b81b3117e03f40c881cf015a02ac01e81eb157e16fc2c4871a807b0264132815b032a249412a80270d7a00f42ce828083231adc0c84265832a24940ad825105960654492811713321adc2c3897f1312103c04c803311b20cc417d8d3b0b4500ce0ca8925022e266435b815b069a2d6c0138995013225fc16188f512c620d403f8033009209cc128827113ce099404d82ab029a23440b880d11b6622fc2df81fd0e422b9c1eb878716fe2622138c195124a056c08b89990d6e0d345ad8963106a01fc0198273009209c459b4273862a09e2024c1af08160edc6ce4033832a249408b89990d6e056c1a68b5b12c620d4013899512fe0b0c47a8969112a07ac2c4803304e62a6c20588bf00f21342019c15b006e09b403f856b02f200cc03d804884db09b418a40af82b6020c057427382b60654492802501321af41398277062e05440a98835167a25ea132c15b05022b4403f82d5015d045e4bf8027132a24ec04c86fd0d322ae446c8195124a056c1328493095e045c4da88550dbd045e4bf893b05f622fc071811684cb09944bf8027132a24ec17d88bf01c6026437e86991572236415e8195124a056c16188f512d225341b08337025a13d404e84af06820b9c0f581fb13ce2de42da8ab4868325fc013899512760654492812d013a0cdc17d88bf057a0b0c47a809912d225343c3878d138a26f414b8b7884cb056c0ca8925004e265404c86fd0d3225fc55c88d9004a24ec17d88bf01c60b0c47a83f712d2253444a819f06be102c26e856b04a205440b385b5106a09e400b81eb05ce1e3c3c6858900f21d444de83d7183634ec5c24195804e26544bf82c311ea02641938195117e2ea43c689bd04ca2ab41eb4265813225fc0ca88bf01c60c9c5d482c311ea25a444a89891a76103c5dd41958132009c4ca855101321a7c0138995058622e447a4027832a25fc04c88bf0682009c49283ed033e0c9c528859e804f056c49d82cd004e236413283ed8682056c4bf88bf12760b3416188f506c2038c19b8b210a990d060ad802712fe22fc49d82cd11b20b0c47a80e30b2a0d04492826506c20cdc5648795135e045a1a0c2c311ea085415e815b059a02645248787138a2b245a682f7066e2664181810b18ee2624228840a815f056c012807f00fa20d409683408093056c0b8856918b9009e4bf83ed0b2a009c59d8d3a801f1a1c1c782a5001e0122013c0af004e25fc1f688bf12fe0b0c47a8969112a07f403c40af92fe03a404c833107da22fc16188f503fa0bac3c783d713a6142c4c4402792fe03a404c84c906620b0c47a81fd05d6009c3c78559015d0fb604c83311a6a03a415e84c907da1e3c4e984610db216ac2c08cd68b570b0c47a878f13a607f43c689bd0e3e1e1c4e28cbd058623d40fe811d12d222541bd80c903c916966a585868323064442086650ded15be1c0838f19b90fee0a8870884cb056c2b584dd0bba175462e40bb864e1a7c15e8a5d164a1e2c42789c50f3e217405d402d9b62099401643bf877e0df43e983fa84cb102c12f415b921a09940ad893b05f615ba2d1c0e909922bfa2b7c09913c61e344de82c311ea31a424388bf0132278c3c689bd065e0b0c47a8c690f1e1d443c3820d138a25fc1f180e3057a11ac23f817b1312042c58f84bb0fe602842b7415b813224344ca85c7032a08044f1878d137a056c428848712fd154617d8d6088a318342d284510c1a36bc5db426592760be4132454d8b4622fa132c90d0aa215343c689bd013223d463482650b472b842cfc3d71311153604c832f0a9915d61c882250de9154604c890d065e1e544d7854d93ca0b0c47a44f591b204b403e8025037e05e41448db30f561d0a249c315076e09bc0a6828888c7) (ReplayFast.packedGroup 6 0x22ec003898713b62b9c06d88d502b606ac19b833d06c231dc49082ab1212340419785b5162626120d5cac90f32165414e8acc826b0f8c0678007130e06ac18082f911e204d44c28cc30dfe12ec11f890889771bfc19e86a5111a251413080bb098a12cc26089db0f0e26d44e2879f10aa2a5c2888484826b04d425d8909059a29042ed87590d5a1abc32783cf109912ee003898703560cf417c88f105f622ec1eb897d15c2246c3ca41ab85f622ec490852307c611ac0d589850d622904335890911aa0cb469881a7097614a61eb897c8357148c00389870dfe248417c88f105f622ec0fe823f08ba242446a82cd035631dc2b584dd02a615e20d5c9210a46001c4c386ff047e242429482fb11760be447881fd08ba235434c83e308d604d415e8621111a251419b812d06ba01f41108003109a12bc252817101a22b9c3c3878f136a271442e87ff10aa171458886e9184e084c0d54523826a0dfc2cb451d857a28a4211403f8dfe15ca003c03f05f223c428e800702ab0a8416985951829001e17c88f10b2a055435b86b50d661aac490884d0a4636bc16680071211148e17c88f1007e14762f680af0449055617c88f1007e1a0c2ba86f50bda02ba003c229130a1a7c01f82bd0d06167417d88bb15961e1c3c689b5041a26f442a85cd18d21b2c36380070aee1474291838902aa25f201fc683007e1aac5208909005a0c8c490403f930a330c198803f11a916762ca8597819e1a522c3c69f13b115e62ee85d5109915ce19884c50f1515c616781c31765077e0ef84a2880f072c0db84068abb068c27245598f7e1fd21eec39107b9022e1c084170115118e1be87b909a5016e641805a8673051434a42e5857a0b943c389c518622b545708a510fe60ce4050c0a1035906960e1846280bf017c0d2438380be0e0a064c05f019101e602f80788357017c0d5455180be15c200ec05f0039153602f8bfa8a87017c619454180be2d72062c05f018910be02f842e8a7f017c4db421980be0862146c05f0519074602f81d08033017c00c453b80be1c7229cc05f0bdd14d602f855c8a4f017c3bf451980be351a28ac05f1421144e02f89c28a23017c61f434780be0d1a284c05f0d51141e02f8c2e8677017c19d41ad80be06b2282c05f16f113d602f8c1c89e7017c51044f180be22d2266c05f0999139e02f8c0289cb017c61b43a980be0ea2271c05f0fdd138602f871689bf017c39c408980be022226ac05f1775134e02f87c68953017c389448f80be2e12241c05f172111f602f873c88f7017c574447580be27aa231c2fb1719118627486d681f7057c07d4003800631dc22dc07d0259001616081cb0009022e1c7808a827304e4228c16f0da5101e04d8247077619320d5c6ff035501b633d806c82d730e40b540798b0a01e210cc67f0431101619e8526801f0cfc00741118d02044207fc1f501fd0aa62df82a886b31a7c1ac43ff8d3e22e21f7c67b0b2d0fb633d84a887d31a041f7402d869a00b20c7c67b031d073637e81cc8273051409c43e789b2317a0e7c519039d0f9628c84f287c3146427843c78a32144a1e0c5190a210eae28c8514800b150400243418a7e0012188c53b00090bc62a180048397072c00241b1836200120dbc1b700090b5626a8004859f134c00242c388ea0012160c40700090a76202800484ef14e400242718a120012132c5050009097e283800484af139400241c389c600120e0c3ff000906ce2708004832b0704002419189ce00120c0c535000905be26f800482db11f4002415b838600120a2c483000900fe12f81c3081600fc35b8d4b0cca06fc1ea860d028a0b3a09cc6690d5a1abc16040bd87020e3c122405f82b622dc05e88ed00be0f9c1f282bd090e258407183d712ca11bc66d8c970fd9033e2478004815f276c5eb865c80bf056c499805f02720be44768005057a02bc1f483e50b2a25c42df80ce815f22dc0b68471015d05b647688b7042a02bc1f383e502162c3c22c41558216116209cc48f116e017c35e83e907ca0af449981550272319c17c858111da08542b9881510c6281c37e8971053a368a09cc2f9116e2594085814f07ce0f944768215161e0bdc22d8799161a196c3e5813912e105561f483e512f2335c2c082f911da08545cb8573066e206c3ce82f70206042c23d896480bf017c4b0815512660f9417d88b701c6362a02fc97500be25e40aa83e907ca2ccc067415b85f624ca0aac8ed017b0be4499405f92ea02f436c805f05f223b41f483e5019e2b4c08bc5b5067a2c4c15d40bd87ce0fa415e84df078e24cc483891d0d4a0cf437888690f3a2b2417c88ec815f2cec4b240ad865a2782055c9111b6a242204cc02508be119202fc2bd00be02f404c8941000216fc4a18699000a1c0415e805f0ff222c411f848711ce00144a180010e0221fc49985f30b06071c49c84fb07de32b463e834307c10266055800512860af402f87f91162026415d8117015a11e454280d105ca02bc3c340ad9162000438080ac822f233c24488b101b624bc43f800112860b943c381551272105c08b4155857a1c0406d82e50f0e21745f6878f0ffe069c352847109f631cc57a84b5078227d465a41179162250c08386a500021c045a983a6815f041c35280010e02314c19e8939082e04ba04cc7f902de2c4c18087f9119e)) (q (ReplayFast.packedGroup 6 0xa762638c1084d318dc31a8287015302a429340ab8b7e02aa0efc4471526113420d81df0631096e10a8aad1392350a055cd250b12201c2b38c1b02fe1c1a032c065077202ac14e891304d224440348bd5121501a623983ca80cb24241dc83990706242c1348911053a244c055811d1b6a33dc2ca8489090e245433286630cbe20dc37f80f700ca232c62983e9080210246e282bb066e01a46cd8319193a0e7c12d8b98870709a45ea891084d30a7448980ab0772240c43b870312020be447182bd079a242c1eb8a1f0b06085455685bf04d21c84402880f12120abc15b89c70f220e0c0608092879b0a7448980ab077211c4085838312120f2e00e8ce28707240417c88e3053a244c2438215155a36342d1429d92020be414e88cb077202ac4718383121633044848a1b09da27cc35686af01721b5c5e0833d07d90e0e50f88e3077202ac43b83d717aa0e0c488890909da27cc05c8701189d0a761dc80ab01b60be44718a1f15ce1e1c3c7878d138e1d4438f89bd037a242c1eb8bd50cba2b045de8625122102ae1a5890105f2238c0fe80ab12260ee443b807902722422055c0cf12020be447180ab053a1604347833f0b7e0f2c2a38aad010a24544028327138a271c15d86b7183d0a7648082f90af6238c05583cb19ad02ae48880ab12161a1c0b68a7e8157240405582f911c502ae4888595089e24041dc80cf053a02ac243840712120bc4071840f08de007467740ab8452287c48883b9023a21dc0a78079015601921e5c2150b7e162434c86fd054624644e38815095e20bc4318572877322b417d89008763103c23684fb08790e6617c89008697033c2bd40f788e203da1a4c15d0b650c563c7878d13a626f469042818caa03a4536427b8fe22cfc271850284db050409e84f2818b27f40624259931a350c4c841fb893e0f020f1c41b06e10776160809a817b2e5405e856d041e040c2d141bb864e23120dbc8dd1222124c494410f882a043c22a418b915e22a452a8784814f029c29640f3841e0bb45d2825881db22ec4618b13120e174c60740a7814e14aa050c1250142049a073c5cd0b55038635e83270662180c496802b11c103060fd80df05cd02de30086388127042c08484a908f61ef4049407b81ce0dec2c88dc6805f1c6c4ed402b95b600bc024802500560ec41dc83cb102e095403f8273040e23f42b485d51346175c4d284a3006e169c2d4831500f6261c05b81dd091235bc2ab845f155a0cdc6e740b786920d8203dc02f004a00ac1d883b90796205c12a807f04e6081c47e85690bae07ac452842507c201e4067833f19ad01260b484dc805f009401583b107720f2c40b825500fe09cc10388fd0ad217544d185d7134a128c01b80e10e22261c0dd815b018e231a015c07b092600bc2c7802b07be1aec0a9828900fa01fc1e683d480570094041817502a2053440b8037145600ac140825107a202dc04d402f80f6124c0128711037613740ad818b0ad6102c0b388c702a2054c12883490092205c1ef81e3040e177c4d188fd134a00bc3818269130d01ee03d84dd01820f641ef84a1093e03b421f845b02e103b606083d907be0b5403d84dd094e261c2bb84af004a034407988c708e60af44ae81b704460be463b88fd066e04b40fe809d0aa61e5428240c180f6137425389870aee269401280c113ce04b413d8317058a0b3413788fd134605c407988c701da0f7c06382d481db279c096827b058a23f416689a304ae031e3818268818301ec26e802503d609b42e38337060604b41a5807d02e2034401b881701da031c06088c705ce1e1c4e28ae1132217241ef8257079e0f1c1cc80b68b93127c572407b82a601ec1ef45c784da15ac1b0407b804a054403d8816894f13ac26c83de84f70094568828104f601fc12a8817094e0f7a2dcc473097a038c58587a515d509a623984bd01c609a22d8c32f076916b64d289bb091a1b4436985b5095e16b448a85b9130e229407181f505ce1e3c4e98c570b6116e6246830319ee121c4d182b31a0116b64d2848d0b5a261c4d287190da61b442eb8dc107be0b3c45281fd05f6231c66085b1870626422d6c9bb1afe2a3c36941ff83fe2d922d5c201026d168e15e82f6846f015c11b45798af2174c2cfc9bb0da116762ca8cd68af32ed42bbc4db1ae115d614e8b2281e703cc0768816835706ac4c142398e06009a029c2b700a608e22b9c5f317ee18d4188c4f707e60c42291c17b068d06560ca809a897704b418c43dd87ba110c1e043af835e0d2c1b043a5859e070c42642d78be6283c5e3413f827e050429f41cb85ae09f20dbc3af077217820d5c007126d04d616786d2809f06dc0e5809a800f0af417d82f9117623c409a8215000e1e1c4e282f702162f544be400785f223c409a821505f622ec15e81ab000e11ac23f897d02160bdc3cd8751009e23540fe82e3074a2424191832f124219ac4c243a5857a0be44788135000e11fc4be821505f622ec08582f70f321f2c349865d0bda1e5440382cd0c8e16d45de4007835629fc17c88f1026a085417d88bb106e1a3c343897d0216001c1d180510b0a1472003c00705f60be409a88bb11e21a1c4be898709f6042c15e8471042a0bdc3cd87eb08aa196c3ca880706ea334a0d5c0cf035508fe14e8065873a0e940328610835704d417c88f105f6) (ReplayFast.packedGroup 6 0x192153c2cb00c90a8e02b8c2885270a9c199408181f2020429e42818fc21e4406d8ae704c703bc47c413f8b6a17344d08263027e2372131cd6b0da21ab43578c22827f16d400085cd13422c4c15d83230b9e16f44aa889d01de23e417d8c0911861e1c3c6833d138a1e7c38f8b4d08be04fc001826318690946128806484f312fc27d84a0845f0a4c14a85c4830b061c0c2422d84f201920e7c6a10f9103860708942812f025c03240c3818600520e2c8a90216235a04cc3b706c1025e0d980988037085432e81fd10361e443ce877315ce006c064409581123112047c65f011e0254461408f811e33dc45d408f811e019417c88ab03f22e342ec86b1115e025c45483290d5a1aac093859517aa100445e84c30501025e5c68095012e230a04ac08f00ca1ac445786ab118e0cf466886970cce049c38085c305f222ac2c482b3040a2f9c19f822d0bda092c45e820f0389023e3588b8d0d5a177c13988c3045e22ac16286d7171a177c35886ad024e19141ed8b51139e023c04a829f039e0d82139c5df059a0b843ac422f824e1aac46387010c422e342ef86b1115e1ab4333822d117a355443388650dae1fac3e58c0f054622ec19f864907121272116c1270d56231c38086b1115e313c1eb41a59afe1baa093c8b1069608b44618127120e1b5c36988af171a177c0328323044d049e11688c3032205bc09381a5115235fc0328d31040235a41968ad8845b0e1c09385d303862e343684127859e070c693407785f223ca024c025009206fc20584dd0b1e09440a8816704e6128c438844b0cd212ea014c2d50805000e1b7839300060f841dd822d05ce1e344de878f13a61d441b78393000604741178213008a16241cf847317e204ac093841d08d231045c781a7020a139426f85130a921cc41bd8565005216f403b43e181c616241cf43dd821611bc09343bb819e08541bf85810d290e5601f835687271624000436f842a121a001c0030b12091646181e585f6000205ac1e51161000e3108001016a083c10a82fb118e000c46283e3019e121c2c082fb06fe1244003836f048a0e241c98b3b11790e4e27d8715115219141c3c7830da50dbe3338a4100ca2f5445e86d3046e088632288a8800708542c0837f0d2a02d410782150b020bec4638699057a22cc1bf822d0422011423580030a8a2f5467b834b117a001c27d840f097a088c6af836e80071a6435e82bd05f60dfc1258487019e17b41dd8007007e1bfc25e88a90f16102c197832700ca0aec63b812d00060cdc110807d0dd20f8443084a5141a154a1abc061017612cc1ab437d8d321734365436f8cf6192408783ea86af26d442a87870f3e271437f8699067a0c9c52e8485152e1304288431d86be09f2132c6b7069a2e0212ec013001200441b74237865a3392011c70f004507ee35a8265070d02d6114820f042a16042c480b503f62cec4c641fb8452083c10a85810b1202d4000858905f6121c1a588c31982260a05ac3910db215fc18e8225016a2f542ce866706961bd4379839508860f740fd864d06b6097414c8453120e0d5a05ac57f0cce02d211ac39306e507c63438938824306f406d8dbe8213162408589490212010c11b81ff09be11ec3d981f1046a047c09081f10a960df4443898e86fb152c573878f0f1a274c4de837c84b316240858949042a09643b58787046e07fc23e847b03e208d408f8ae686fb07c42c48c1b0b6a16dc2e085630ca60df453084af0dad11f612c876b042a0abc6754259842a19fc08589c504b2263c23e82f284b3271c10a8d430606188412c85890a8e27143558c1e88fb04244e385bf042a350c33f85890a8e1d8c6808085064e11f2253c67f1a21106e24486d91a9e263c47d810b090e053c10a81f90b0a151c25389a10b2a106c254c51d10a61e52253c21516c21dac11944a18e5e195221ac54717fa2fda0b5c0e309f6103c33c84730e020fb4085883f003a2b541a28cb90fd227ec17384350fe214d45f881a90f9e218c2ad816a880712840e18402894330ac0c888d28927130461e445f867a2a8222dc4bd0d89116633d83450a260bda228c6b7069a1bd2227c2cd00c91116176823703fe11ea188c69910aa20cc43186c50c6a1b9c2578310887f0974423441f8b6a2c4a20dc10b042a0bda203c7bd09510e1e002838687e31c04639428197120a040f288a887bf151c1bb853887a31b4c6bf83f0878b036c1e241b1836214ca1e7c4f9194d06c624b853080cf0a5403340b588860e441128647048e02d209fc3290d4a34b44fe813e832b06c40ca408d811a13b450d86690d5a1abc244888a811b24dc046839f800e260a046c93700ca0f441e7862111e20f7c4c389bb09a2102c1cf808d07220d2c1eb8a7d1b8628640fd84db169e21321efc58900ca0acc2e18201057a18841a581e5067e0dfc1eb857b0e0222ec4be846b07d2042c62984fb068a0d0c3a789210b321ac458984591b8217943f687e50b4e1dcc40383fc87a30f3c64288f0879f0be449b41c589f607121e6c2010acd0f2e5f8853e870312ac0cb83c083bb013c1a082f104e20772097c417070204ba161c4170586111a1dccae71652344a1cfc2a10fc50e6622886d70cd21ab420f844487072bec36b406d80da01820c1c18308f9008e34d869d09a5006e00d8023046902a631b80a90c69)))) (q (q (ReplayFast.packedGroup 6 0x2f5417c841b1189005e005842500ea0be403c802d000e188400b85950912121c67b8cd70cbe01ac5a5802b034a03b419682bb01270cf43c4406b80ea002c243821519ee197c2ca848919ae2f5415e807901b601ac448894903fa151c2c28ae708ba00343b787870f1a263c4e3871f0816345c0ff82a3012501ae08581bd0f2627a2015c8c7007e231200bc02d17aa0be442f81c5001b002c03a85950912121c2a3821513d2053c2c284a8801701d403c802d0c420e7c035800b1152330426e83d711ad002e0168621073e01e405d847301c601d4005802b02420b9c3c789d308d21d445c78787138a0af417c801701ee173400640f780f2188403a839f0176038c005802b02420b9c56a8b1301ed051e37f85b0802f113c01283af08fa019419b812d0a0a0f8c00b820a824307ac0fa83e3089e04b423e8360805718841cf8079017601d466085b5001a00ac07bcbd5131d00ae05d862100ea0e7c2ec85d31b2e13741eb8bbe801b18841cf8079017611cc0718075097a00ac197800d13c900ae03c8621073e02ec005800700ea00ac34c86ff03fa2c2a05dc00b0c420e7c03a8079005a001c46380fd118a1a6425e86ff01760cbc2ca80f70b6a0b8416686c51a4e213c42a815310ba20242298bbd087e0f5c19b876881ef113c23e864f087e102409640bb80f2001c01688c701fa231437f8621073e12f417c8b4b0f15002e3108007005a01e403a839f057603dc00588c710da22cc07e88c5097a1bfc05d81f503761e2a07ec02d011e18f2005c2bb01ee1884016807900ea0e7c03582bd01c611cc07e8ba90f0e1e3c4e2879f0ea2274c5628acf18622e3c5f8846909be13843aa850900160cf454b8307020a051a005c07908e6038c5d4878f13a62fc415e8787138a30c44da88550f3e001c2bc89a5097a329400586e5053a0c242d08c4281fb0aec07b8007064e03f42bc89a481fb0aec19180790c420e7c07b833d1a9a03f45ea892281fb10f46cb827317aa2efa07bc007005a01e4310839f00d622a4470833d1a9a2f5446b406b80f2001c0168621073e01ac07b80750242119c07e899109ba0f5a090c621073e01e4003802d00d603dc2398bd5131e007432a40fd8dfe0cc41da40f7918e231434c86ff157101ae0168621073e01e4035808f081608dc5ea88bc80d700b46988621073e01ac03c81a70c420e7c239802d02be03f469884bf00ea0be4180849d120e2c4c1048201065a02441ec855303c207bc3c783e50e96010402880550ebe274c24a8159024a30040b08469075a05f40a581d30e1901ae03c81a708e612fc03a82bd05760c945d48aff15ee1e1c3c7865b0082015402b875f02c6315403580f70242113c21e82cb0b2a072c32341218402076a07bc3690aa101d617c802d1156001c47e807900ea109467b8bd50cbe23cc07b82410836080404688c9065a048207bc2f9005a22ac00388fd00f2113c20588fb0dfe03dc1f48c5311920cdc15d804906c101d617c802d00f218841cf8bd5115611cc07188f30292007456a865505ce080403a407983ba1654067834b00f220dc34a41dd8c420be40004079805a001c03c41559a4e09541cc4079819e08fa019c0e305c900b631081e4800f188400086d9000e033c2ce4007805a1adc15d86b50d660be43558db505f62f54003814902aa224445e898f177e248c07184bd0b0e16d403c803282ab00b435582f905f62f546da800702921b642ce846b0d6e0aec15e8697081e330446281bb097a276c3c3878f136a20ec4e9885508621554365414991e622ac03488fa805b36d400382fb02aa052416982a1048e1a0c37b82710b4a0b4422782250bda00b415d8323003623cc5c488aa829336d400386831a96077417d85030c420be44558bd508e623cc00e80690caa052447d41dd8b2a1a0c06781dd03f615d2281cdb5000e0bec0aa82250bda006e2c284dd10da006a0aac68302aa1bd226ec0e31b16011c03cc1fd00f106e638181b900020e7c17d80ef0146230c03482f787ae26320dcc4890e0613744c686ff00020bec46180ef04c6335c5848581021615ec219821503720bdc3ca89af100e276c361856089bb1c0c37f830308f2137466b858109ff105c23c82630af610cc10a84a689bb1c0c23c82630f0e20142bd8bbd0d86276a219c5470af5035e20980d7086513461bd83de89871224223429f834e23943a68d7a85330a7c14c822c8977103c39641c98dfa16fc0e44491908615c421ec6ad0921026627f843c80cb0264032427384e601920d2c1a500c901260248064887f31dc032431d863a01921ccc43f00c909861308398894b09845ce408d84c202321e8c3d100c900ae0158064894317ec03241cb8396019224ec57d00c900b6130802c887710ec032415782ae01921fdc3fb00c90b1e1638064892335fc032447d8ad60192190c32100c90a26144806488a713740324443974e0192205ca4100c9100e1308976804b00940324401953201921f5cb5b00c90566130815887c7279c03243e1950201921dbc3b700c90f6e3ac806487770984563407d80fa0192137c26f00c90afe15f806484ab095403243938bae01921c3c2610bc901fe03f806484a7094c03242c5858a019213ec27d00c9020e041806486df177c032420984c20822170c5d500c90b362ee80648597176c0324207840e) (q (ReplayFast.packedGroup 6 0x32205ac1030169053e01188e700020d2c64284908207008c08e82fe80d311ec2fc817b014101462e18201062a0b9a011c2fd000205ac4a085bf00a212f40dc814f057a24bc43f88b101c611cc0348b251a52088c49c879510261d2c3fd8a73038e008c17985f9041e040c1e9402381c612f42df84731a521fec53988310e961e542dc81f304462c9415e817b068e0a1c14a806b052218ec2ad821d07ea008c62641c78b06151c10c85f50a4505ae028859b05fa2cec458893901c62b54173801d0402315c2578842829f01442cd8001125e21fc17e8b3b116205ac49c4051819e166c17e88b101c6053c0e380510602038c000869519ae07c400e8c57039212bc05c8940838f000410082e70f1a26f46b4834a829f033c0a785470695053e48b869519ae07c4352833d0975014606782fd1162038c2cd82bd125e071c49c840f08de007456b83750696151c0a783a300a20f743a489c5041a20ec570883f0d2e0a3419b84f705270c0c1504171801a0a4c150405f81b6017a0afc15f07c9006e0b8801a82eb05d400d417782ee006a0c8c1910035095e12b801a85a70b5400d41af835e006a03ec07d003501fe03f801a81f303e400d416582ca006a0dfc1bf00350b46276801a81e303c400d40838106006a166c4eb00350b2e277801a82a7054c00d416982d2006a0a6c14d0035059e0b3801a82a3054400d42c38db20f1a006c6f300190a8637b800c853b1bd400642998df20032138c27100190a3e1cd800c8513184c006428586a6003213dc355001909e61a8800c84e70d3c006426d8a1e0032134c3a1001909961a6800c84bf0e4400642478d66003211fc68b001908de35b800c846311dc500402d83fa00b20acc32902b108be37e8310819307f40644017818e005a062c32901890896605827a81432f7c050420b8cee10d2079c2ef01e5077e65481de801f11fc007402588060092104c46d04f1072634c81c883ff0b6421d41fb864e161a07fc32f01fd0136343804c803b11bc00e4071865a01c20dbc36508c504fe2e1813e80b71c0c249401f803e016a077c44f036d039e19780e6814703bc0514107820e0c0a0e2c6b90389055e16c8156821f1a0408741b9800e06e20fac28f174107be003889c83c3001c46141dd800e25520edc4e90941074e100832f157a27541be41cb808601142d141c584aa0d220ddc2bd0d3e301a0dac25f0019024606d809082f305e400d419d857a06720d9c589118506965a68957036905ce0b9801a833b000c071810b08de18c41188cce832b04ec18b418d89b6006a014c0290035061e26c801a80db0c9c0368a4882fb261447d898f118a038c0fa883f16ea0b9a0a0c007118622ac45d8589015503861828307049a05040704119898e172c3654063831a018c161811882c715242de856082b705bc1d24159860a34b4121826c82ab038c237840f15fd00a60af80288297285447d4121894e1daa08bc2631a9223ea080cd0111f503f637e80f7800e098a070c3a90ef1032e2f980cb10ca1f2c17d82fd0cba239a065c0cb05f621fa065c7010be619dc37481170e0217cc33b86e709fa1ba41f880e1177a032a070c5830a8e19dc4028809138e20cc56e806702020e2c1fc8406819717cc2c185471ad22144267855f040607cc065882f04d1032e2c185470cee271c1ef883a812f16845cf403b830e02a2012c973004a25ba006c9b1001a001c4d1858911f9003600688111286231c17c88fd012e00ec4d240978196250a01dc007134603840dc8026804b06cc012809708ca078c07c807f064211340ca803b0531003600689870606051434a80f712860bec2d688c681ef001c4d185bf01c21b04042833e801b269c4a1800d01fa16b2006c0f7001a269438c896b0da500364a182f901c22ea43c689bd01ee006c4a1815b01c6001c4d188fd0b7e2ab40fe8481095e0f5c0678991001a0d0207ec00701c206e41da40f79286001c4d180cb134a16fc05581fd0919017e29b806b00be32cc23a40ed835232cc095408d865a023400d40cb8d7a16b205dc1b3003502ae19884c901d21202038c2b303ea01c2040c15b003501e615d81fd033901ae1178637050a0a1c2e24049882e0ef2015c6a711d5006e00d82fb119d006e024801b0d0600ac464800711ba0bfc035807911be1aac3698dc1095a234c642843c80f300ac464800711ba2d1c5b44075800e06e4635406b800e1a0c1a6826508a21634065858a803700ac46488e10092001c46e801b04b6237a00dc00711ba17cc035802b1192006c09c88d480d7001c46e85f3005623243808c4f119a2c4c48385b50036272c21e8db6809322a401588c9090e23541eb834b1982235a016c9af100e27341738d130a1a1b12015c2f9119d005e0fe80aa801b13dc005ca451751001e31080010016368400b800b0056001c27683da800f001c016807503fa2f544c7810b001900b600b802d01fa2312003c0170056113c003802d00f20be40058bd502be1bfc05d806b10da22cc5a583570576062c0128049075e0fec1d5882707ce01fc0408154817701e437f80170056113c00382f900162f540af8075112225240fe8357057601241d7843f075604b41f3807d073209541878bbf09d60a22035c017005601e400583e918a60cdc15d8049087d00ae03c8241002e002c212808d005a) (ReplayFast.packedGroup 6 0x32642cb400b80520014100832d000e002c025878d0e3e1df44de808711e2045c2648155013f0f5c47940878b9a08041968085010e06ac2c481f700e2372407f8163097206da043c007099200cc0aa82f680171734100800b004500a60028029130a001407488a111f6008c5738d8909ba013c15d83d7131e103c23784d480d30914019c1fd0b1216fc055402986620c0c0038023005223c444b84c901d20bec455815503f623cc15d81b5046e0a32014c331000e008c4ed878f13a600a4015898301460f5c285898c80570cc44ed8787138a072c3c689bd03fa0af42c485bf1a922c9c2678bf30792013c25c82bb09c62b3c61884df0a86015c67a4029800e09140fe80230b7e002e17d8140800b002c1818339000a001c01488fb04c60cbc113833e8053001c0158029134100ae19785cd007900a664284868017001410080230102001c015800b11f6261414789a101c60acc573876f019e1e3410789bd0f9e00a2005c02b06060014100832f0b9a278c3c6871f137a1f3c00588f1035602142c482b303ee0cfc1e682a307fa0efc04f400b819e00142e6820113c61e344de80b1000e002c08b857a8017038c4f1878d137a1e3c4e98787138a17341978007040202141eb8033131a0674207846f0016058c0c282248067038c4f1878d137a1c7c3c787510f0e27142e6832f0402162411981f7043a0f3460d82a3042610ac034402b800a008c01582fb059900ae0038201065e173413d88ab1166078445d89e5036600941598c85005e08ec3c684b719ea0dec41989bd09ce31240434005800a008c04080bb028a0d041788271076e0b0414840058056008c04082bd021e0aec003800511f6261426e80e315ce0f5c3c3878f131e27143a8810b08de30c456780a0800b008c040810f05760c9c002826303de260c26e803305ed00160118081023208fc0da816d000a066c1b082a105320afc1eb8247066504662df80230102043c15d832704e623c44be80cf0b12009408c84af066e0d841db8271068109ce2df8327057a038c5d481d903f61e1c3c7878d11e6252444884b7098e27143a889bd03fa16240178acf18620a5c60d8bf308560284082853e83b30af407181d90065046657083b30f2a190447841138b7e0c9c013848511e2044c42d410f846e0b0a015c02301020af413d88ab1696231443681e1117616242df827305760c9c34f806118de2c9c01780850f0e046425784b708560dec213820d005613c406783d70682043c45e427b85f6008a139c23704ca0d8461083b71a0209c412f82a0821f13dc08740b784f609cc04d40a587262fe2043c729104a016404380a5016d0b3609388c4852b0b3404d428f8a9e0d2a014c5c30b1207f42b08bbd0a8a097c01482f106820fcc0da86390bda0a52014c029051e155a16cc23702a5013e18182370572013c16142d5861229dc3ab42cf810609f2166c23707d60944139831705b605a40b3816510e2128c1164107829a041a161c30304ca0a841b08271076d054e16c8152809f09a402742b984ca0a7200ec0e300390a561cb82f48523066c1b0428d84ca0a8200ec01d18ad0a160c886d684ff0b34041817884f708dc13d827e84e708dc142827284ff053418d427384a20c62130cb8b05b6054418d415980fa01fc09683eb10520b6c0a883d4818b0cf4062837902b108ee4da82e2846306d411f800c843b080459341f180120974009801106e60bd20e4c25f0539066e13c82730135040e19182ba80930124081808a82eb0b2c36b416b847e06d41184133859e241a095c07d02e9041e0ba826f062d00be0fe8a9d1a25008e011819a804b07f4017402382d600942cd802319ad016e2068cde803f16fc36386c500b616bc242858301ce151c31a83f90a4214940838749100a35242af82df003e04aa083c5830c6e151c15e89c5138e01ac69e82b9042e1e043ba8ce909c5008e0008583020e25040118937004a166c5d180e7045216fc2a3887f0d3200ec2428133122d00ee2f9884f10ae271c42e87cf0bea2fdc01d849a8267041c4a08699004624dc000859b174605ac55586c5170e12bc09986650cc6197c0a9893504fe111a012c001020e2504473825b0002041c4a085bf11ce2ef4407879102d6008c49b81c90e0600944ed41c991ce000408389410b7e2ef44048855090a000408389410b7e2ef440289c510fe31fc680818313d1054e129815702a60c7a0b5c023091224da083c023126e12240cd810702d503ce42e820d0e020af408584fb08e203cc22a85ed0b2503ce10689c5021613ec1f680f30b45071e24484170ade24aa0cdc023074e24da0a7c2d10da504ce244848a820f008c0008107011a089a083c13311ce0bf4458814f08422c4c48b8107091505ae0118937000e05140b782610921053e011893709ae210a099c1fd0a8e0004099814f135e201c03c841f0e8104ce011893705a2210c0b58bbd101e1e44011893705a23024099416b804624dc1688b72829f1e54000814f0bda17cc18189bb053a0cdc564414f9026197208ac23b0e91040e0cd82c2819706e41da40b58dfa2ae2011c14f020622c401188e7000202d408a8bbd155a16d44a086d10d2e032c4dd4115816a040c01188e70002162408a414f8206008c47380010b12053c4a080b5155a0456402880f138a1e443b9887f022a))) (q (q (ReplayFast.packedGroup 6 0x7d416a40298b02160c12f8269043e00a403140d78006001438185bf090a213c0dd832710b61e440ea82e3138a072c258817f0d3e008c006813b0296044c1b082ab090e160c06b83f915c5052e00180050e0616fc011800d02760b141b0413b866e09940cd835d057601f4193848506b2216c09d87910df6006a0a0c187184504de4e6880715e1046608c8003001a008c002827b10da07840038303037216fc1ff8027057604d4198823704ca0b6400c806305420984413807f026e12bc25e88bb031624ac1c08176826f06e40fe82bd04520aa43f584f7090e0cfc1eb88bb117a0e042368cdb06360e2433782a4826b07f410a8d01019217140c185a2824f09940d781bf05290486132836105560a9c31b80b70bda199400c41198046043e17d82f9115504165c7841d17e2139423d822b17e5035606e84730b121f84407807b01aa107429d8740813b0494082847b0e1e03b41fc81b10a99000e001809d00460bec46280e5004a0c0c24380fb8b1207f42a38215015a03244f4811f04b2108c20b8479024103262a387950f32201c38f87cb175e1d02058c4890a8e105c2538d6f100a2f0a056c2150a8e16240fe8ae70ede1e1c3c689c7137a19743128740813b00344dd843d07a2076c47f8009002209ec07d89bb087a23fc0ed8013002200241b681e31add000e01180ad00060bec4c28005097e008c17c88fb118a137400e810e800709ec0068023137602b400282bd1a62046400188bb128a06ac0d383030b3e16242da836f0726200442684af093e0a8419b826503362b9c15d809d0f0e1e3c19289c50ebe00bc56185048007008c064825f03fa34c400689bb000a167c2da836f0da6057c24f82a1066e099415d82750f0e1e344e2879f137a02c419281fd057a17145678003042200bc2b089d106ee152407040c9800a00344dd80070606167c1b7839301921b4a08cc119024e04c617c88f0824f12fc17c88ab003a027a064c0c902bd046617c89bb000e0c0c2cf839301421b4c064c49f02e1011e25f80e90b0a2b9c6c587870f1e1e3402389c513a61c7c4de807b0191045e05189828207063442640ad804600140568103130a0bec46284dd1982043e1eb898e820708a400680051376040c13d859f06de0e4c369818d1a4e21342008011001233041b88373001e2efa081c9bb001a09ec07fc43d1b821b4c0c68d2709ba2132056c023001a02b4072c2f911f502be23985830a8e0b9c3c7878d15aa274c4de841d17e22fcc39984d2815b26ec17c8086804b001c4d04019846e0ae2006c0ad000a009400c800d04f603942c482b30b860cb41008c6f047604c43bd88a112b22314038826b078a01bc3c7878d090e274c4de89851836312423980ae81cf001c0f083c50f1e121c1eb89d3035619544c64019804a02b412f8023000a003413d8019057608dc13282a109ee039407381b9065e009a073c229090e0f5c0be40e5800e268419780e4803300140568025001a09ec19180e5003206e41ff40198b120acc2e183230452080415e88c5181208ec3c3878d0ef6271438f89bd04d6099c14d814b048630c400c40e5800e07844d080cb090e260a012c00d015a00ac47d832f000a06e401182fb11560ed424388f0801b02b401180071376097c002859f004a1294006829d04f20f5c1e040d786760862057c4bf01ba035c1e540ad800a02b40578585190a001c4d081b901cd02be4dd8023015a001c181859f004a16d415c8103010902b61008005005603dc2e18583015a23ec0dc832f026d02b607b8d69101e1e441818023000e08044dd80250572040c17140ab83721212052cab710e20b24225402185c62a7c3c781b70ebe03940108a3c81430dbc05240878da2190c36940658da21b4c0c68afa80c709a40e4403982562fd40bc40258da2370401c40058606018c00289bb004a0a7400386d3038600e43684063800a008c4dd80250da60a4c138827700c900e62d38386804b008c002803904ca0aec13d80630652049c4dd8337000e02b418186d10f0e1b4c6e089c5070e169c118800d004a0604113857a80c709944dd8303026a10f4027cdc105b900e64dd81910da500ae17c80228053199c125400580460be4002402595c22632005c08106c1001600580050046001c17d802511f6268416680db15ce1e344de80290b860c2c2434029804a23ec011800b000a0bec16680db15ce1e3438f8787138e07f400389a1005200ac15d8325090e2eac057402b860608dc0278517057100a617d82cd01b62b9c3c689bd177a121a012c02300160c0c19c8581000e0014198802901b6009444b804b0f1e26d43af88550072087401540398046002c002802906060094025878d137a1e1c4e28791000e225c43982bd067216040a282fb084a12bc25c84cb007223cc08585a3067e151c08b82170abe080c0db87070d3610543b04039836a05ac031834080570cc4181800703f61b2c15d869704ca043c02782b9033e16340ca8160804b00a406d833106060ce42c0842503fa0bac3c6871f137a00ac2e683bb01fe31241e184b9004a07dc0db402b804600a406d8331060607f41758787138a0ce42c080070056121c27f803913d100960ee81fd066204dc01285610e0a12e4265854909c621aa014c02306620bec0f088ab0b7e00f2005c303000a002c4c2827b059a) (ReplayFast.packedGroup 6 0x16c0fe804b0f0e1e341a58433138a271c38f8585159208545608067068a108c02b809480ff016c19880278056016c00186fd004d016e000800700b60b3401581fd069603244f480fb00e31a1c12c405b934205bc47f8382805700ac47382fb00b501ae549815300d5016e07b802b000201c447d85bf00061a644558145069619ec0a585470be601bc11780bb1012016c3a340738cd21aec445407182de23fc05086d680df000c198804b13aa0732035c179089a05cc03f815106d9018e0bc827f00c334bc0ac405f81e203e4414405d800628bc01086990dfe00ac07b88e910e623c445585bf08b611cc07182bd109e216c42b85b9189a247c42e87230f9e080c0f9855b06ee1044209805d01da14fc0c981cf050e2fba02cc473097a1bfc34c82490aa61d2c3fd886100ba01ca010ca2f0006000401580f711d221cc47d88f111561c0402881a7041223cc1eb85f30041014621e80870d5e02840ba8bf8807b0b2c0814021897e03740d3858308e602bc11181f3097e00845e6843917e2141c268881b138e1c8c3ce882f00bd00862c185470fae1f843ee87db138e1c8c3e787fd0bea0272000c0030002018c01182fb00c2000401e802100a20b346b489bf07890086243802080a3000c0008701040900f60108023007a0be409c88fa807b00f4010c0210696000c0008b7700b1008602c806100460bec0288945111a22ec06d802080b30184011800100b20be4478834b04020cb46b480e915b10166011805905f60184100832d1a620ba43c7813113a6195417c809e80b30184196806a804300042e181f9065a0acc042877b04d601bc13387a100e21e8c2c4800313ca1dbc4e8802f0f0e1e341098211138a1c7c4de89f11892008412787770ef21dd4395870f01120ea427a8059021a050c0d08185031102164da82e880d7089c00040298a8e000c2f986a50cf61e7c4e3885d00520c1c56e86f1082204f41c585590a010186000800300c2018e37e869904020cbc5a0875280c3008c030806300460be41a5800111f60acc2e1810080c7033c04080010c42064414282f10da60704356838680c3018401ec003057a000438084870dc617cc2a3858301ea35a41fc83f5055a20144e3885d0ec62b7419a83cf0a2a00f41c584fb068a1502030c06100a2261404680010006089c4f0833f07ae1e1c079897c80a3018c03080e308e6080400180010e02170c17380510f0e1e3c3c68365138a21743a889d3137a1f3c0e5806a80eb11cc649837b057a2b9c3b787870f1e1e341098211138a1d444e989bd020a068c247406b97e21584076806b09ce195c28c4063804600042c4813100c2038c00180010b0601d42c48581023a080401185c305ce1e1c3c7878d15aa271442e875113a61ffc3e781cb083a11a403184f700ee0dfc1c7847f017901d6235857a80c711cc15e870100c601d431383f90dce1bb43508343068a074203ac47317e21c0431d85310bee17c40d4855c80c71c0415a86330c5214c40d1854080c3008c0008a3900c2018c519827b10da22cc45d857b07ae11ac45e840f000613ec00082b304021c0411e807501b202144f881ed0e161eec394838d00b219243f382b0810b103c00184fb0e021dac3b68771041a0fbc40387ff022210bc053407584022b9c3b787870f1e1e34109820d0ffe1c7c158811080c7000c00087010046081408740618b1228ca01ec7010f761f0427184e10d4213f45fb40298d4a20ea010c0c500050016024800501150036049800280030004001800701ee079409f81e101221e344de830b01ce0d2a000c0f7004217341978001035600340a280850af5000601080f7007a000c00080290102001c0f481d30f0e12bc10682fb03c2033c1eb83411412263201ec007014500a60018001028e0bec0f0402181ee00a40108007022e0d2a014c003004a1094003808d027e00f2010c1ab000203dc003811705f6078466082f6801b09040014005830e12ac0b94003800600341988119000a00a411c8119001a000c0028029066207f406d82eb136a21540d384c50372032c0d5848719f61b246138d930b0a0082014c331098a03dc2df8d7d10b61e44025401982ce0c5a006c1190032000c0068023000a00a406385890b7e1c0c1ff813b057608dc01a8121035e06fc1af809b024e018c4468134806b1c0c2df858903fa20bc41c8831138a1e4409b81cb0982005a014c019001a008c08c800500520aec11b8265000e00d40d781bf06be026c093811700c500d6132823706060a840038361054e0edc05b814d04da00d44c6807f1982006c07c81aa8053077408c801903fa0af40018005064e01843c389b5138a271c42a81b900ea33f46918d930356138c56788250bfe066200cc00d0046046408e80030d7a001407b86210b7e1c0c09d802905760b6405481af037e0d7c04d80b7024e094433282db062e00640b38289063a08b42f081eb062616e410388f08153003416c82370046000c35e800500560c0c1b082a100320edc15f826d032e09840a483170fee23c413780f9003500a60018327000a1c0c2df848510b61e4417181f303aa05fc42c87ff10ae1f3c42781bb0f3e271434f8023001a04ec15e81cb0e16035c0cf81af037e026c1418029022630c426f83f90152052e2c1848680530a0c3858c3109be0fe401480a98152)) (q (ReplayFast.packedGroup 6 0xc37f83e900560cdc2f68d9f063100d60c38048802f002c00186ff003a012c00081fd000e005c0f78395057600c400c803501f203c406180150f1607fc12984af0d761ae407782cf184500d601a803c803306bc0df83b7025a026c128801904f900f60038001009e09fc0a04035800e08a408e800102ba07142f6802b131a105c007402b8016000c37f869908e20fa40858c7310d21e44391879d018234940948458802f007400580030dfe16fc2c48035070a07f434c83f7007a12cc260804715ce0344015801700860104022851c802f3494060800b007a130400186ff0d320fdc15e80170f2a1db4282845905da0422023c00b00061bfc34c8787008e27140e5404f80021224035404b801a002c001888d130a06ac02e867b0d321bfc2df81fd0b1200d41fb8385007a12cc2608047002e03045738d250f2a1db4430804b0a0a1164108811f0845011e00580030f0e1e3442e89bd0a322fcc271403d8016000c37f869907ee16240fe85bf0cf60144362813701a6037c42a87950eda202428284591836111200ec03d003a011c17d88c50016000c37f869910da151c00081e104b616fc2c1803b0d8a02ac257818b125622f427d820b081a130a023c00d130a003400580030356096c02e403d806e0bec047814e807316241dc4037801a0004400843d007900be17d886c805711e420b892b089212bc1ba81e680530bec462401d801a0bec24388ba801b0034212800b0002001c00e89a1004207940f082810caa263408b83d6804310f403286af15f605d4611401d80161094006802103fa000c2c4802901d200ac2398c930aa60d941bd87950e962e3c241801d00061094005802b08e6003401080290e02069c0fe84bf01d2154c3fd84b50e962f7c15d841f192e0352015c425004600a4074800b001a008417d804715ce0f5c3c788bd13a61952014c00b084a0034010858900061c040fe82bd0052047423980e319260d941bb801d00560b9c3c3878f0f1a271442e875113a626f40e58c0517da2e3c5f88bf309e500ae000843d04520aec05c86b102a60b2c0c680ff0022002412e833f046a0a9200ec00b08e6109400680210b12324c1bd837706ca038c0fe82bd114201d457382af056e0072014c00100061094011802900560c0421e800b0e0200340108c4f06fe00bc17d808e805f1b4c0c6804e805710f405c82fb044100a60068d88803b1e1c3c7878d138a1d444de850517e605ec0e8400d8006002c34c86ff001a0af40fe8029018e038c12485b90aa607740f7801d0b761e5443080591b4e13e427184f504261712014c00d03fa001c00584bd00061bfc34c827b03c206cc2df81e708b604dc1ba884f10aa20c44048aad0e820dfc19f8545076222f423f80b3071e17b4532839c803b002c00186ff0d32172c1bb8c4c801b109402e800b80020034005801d130a200421e815a803b002c00680230262003400581ab0006096c1a5400b80460bec006802b0046000401482f900ae002c257801d05a6095c003802f03c2028c02a402f83fa0af400186990dfa16fc0f3805104b61b141bb837b01c60364216842906fe213c4368d2710760f5c19f815d0a76026445e401d8002001c001869901ee225c455887301fa007436288f307ae151c2a7803a80170204005835b025a01f4095803902f20c3c01b822c80170204017800a80af000c006802300520be4003802b05760c9c02b89db136a21540e681e101460f5c0ec898c80af000c07b88ab01fa044a028c0030d321bf42df862c80670d84017c107076d00ae1668001004600a417c802f00a223ea014c029099200ac00380690066137402ac01d05ed00ae00180290d3202d407b4029859a00a4015802f89ba0d2a015c023000200ac17c88fb02660282015c02305f22c4c47d4029857600a401584c9065603a4019807903f607743c385bb0b96000c19e867b0d4a00044e2879f159e2d3410880e080570aec014822900061a9416682bd03fa01e419287870f1e1e343cf8c0713a626f402a8007051e00bc2b083770a9200aa02ac003057a1a94603879f045216d402a80070dae0a3c257807b057a000c3528c070f3e27141928001034a2b1405f8acf08be084404b405580ae0092014c029099203a452481fb0f0e16ec2e5879f037600aa014c0030d4a008c16680dd057a0c945d487870f1e1e344e2879f180e274c4de80e5000e098c02a84af18ae069422f8ac50516075c02b80290436080c1bd843680af17042db802b864a000c3528001067a069422f828b0055015600382630002000c1928ba90f1a26f415e86a50f0e301c3cf89c50dae16d419e81a508be0ecc56280290516075c202821b0ece080c1bd87750aca1524126402980060cf4014405381060182025c0030a7e1c2c0e78bef056e13d2006c00d004500b635c8072801b0bec006402b83ae0382013c6690832055a006c02b0002016c0a2804b0176020401382f1090e0b0401682bb064e0032016c301025a03bc1b040278096020400080bb028a016c0138327057601ac068818b0056000c37e85bf0b1207f415e86990d7a1094573802d07ee1e1c3c7878d136a1e543a5876d10c214bc4de885503962fcc6e4874118361b1432d83c9099a126424b8b2b068a111439d870700a601540d6812280970004015807f03c2000c33d81ef028a) (ReplayFast.packedGroup 5 0xa003400580070356017413d88bb1a6202b40068007000a000c000800b00ba07f401f8985100212bc0d5870101b60a7c2944007890e008c000800705f6005400c801711fe10f40098d2700120974008800f184500660028003001607f401f8025118a036c056401580460bec00080f7002a23fc21e80170026349c004825d0022003e00781e3009a208200bc00106de118200ac0f70b06000c00587010a8e008c0028001002a00a4017869901d616fc01d401581ee008c002806f01c9003e001800b0e02001423884fb037a042c08a4005804600340008005128a077417d800f05a21b5c47f844307c210f41b7801106c5003e15e88b30006002c380800d128a0dac1b2836906ce256429786990b7e201442787450d8a157c3f284af0b0626a40e38948800b000c0058005002e1c040078001006e00541688c4f0dae16d41b78393003216243c3880515ce00e468980d10cd20dd40524017800200dc16883db0041003e00e8005006e000400a800f0296005c2da801b00060cf40058701178e0b5c43483f90f221e740bf821880370014243803680330dfc4e2885d169a063c10785ed11fe07c200bc005006e0b4436b401585a202e2007c00b0002017413182d107b5001600780e500060074007867b000a03dc2a38583002a072c08d8762802b000c2f985830b7e151c00586ff0d320034000803b039a1b1400f882f107220c44e3885d0e46201c6a1849b17ee3524176851b0a3e0b7c0924005801e03dc00e80010096003c00580030dfe16fc00282bb090a213c42d89c50f3e21743c881cb00d900160008005035e06fc1db812d0136094418b816502ce05a400c822c800b002c00186ff003a0474000800501f203c400a8017038e23cc1638820802f0004005800307d20cdc019401586fe110419f8694800b16fc00e800b00061bfc34c804f095e1b14427833f01e601dc00580050005003e00e804b00060054012800f0a8e03ec0388c8a801f07f4012800300161c0400786a5067a314c4c78479082e04bc3c380351a39003e00080250576014c0078017035e06fc1db812d01360944116831702d2006624481de801f0004114811d0016000c06880f901e2017c5738235004e1e1c19f800f01e6263a00bc00100a6002c001806304fe006c22b8d2f029a05741db8361066e0c341f680cd131d005600e804b002e07f400580030dfe000412d81ef072a0aec003801901f203c406180150f16054c24484af00590066000800b00061bfc0fe801d072a096c0038031003208542c2803d0056263434380b08057000412a86b90016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295019 : (runProg 6 (evenMask 217) (s2295019,get4 s2295019 0) p2295019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h27 h32 h50 h58 h60 h92 h94 h100 h122 h124 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s2295019 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3763,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 (R u26 Z882 26) 50),(R u100 Z2049 100),Z2832⟩,⟨⟨Z291,(R Z3910 u32 32),Z291,Z291⟩,(R Z1128 u94 94),(R u124 Z2259 124),(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z492 u90 90),(R Z4002 u32 32),(R Z492 u90 90),(R Z492 u90 90)⟩,Z1447,Z2404,Z3272⟩,⟨⟨(R u7 Z720 7),Z4135,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1751 100),Z2647,Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3806,(R u1 Z42 1),(R u1 Z42 1)⟩,Z956,(R u121 Z2109 121),Z2859⟩,⟨⟨(R u7 Z339 7),Z3935,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1171 71),(R u101 Z2307 101),(R u57 Z3116 57)⟩,⟨⟨Z555,Z4056,Z555,Z555⟩,Z1499,Z2446,Z3337⟩,⟨⟨Z759,Z4163,Z759,Z759⟩,(R u100 Z1867 100),(R u37 Z2710 37),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3839,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1019,Z2156,Z2889⟩,⟨⟨(R u65 Z415 65),Z3955,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1212,Z2343,Z3168⟩,⟨⟨Z609,(R Z4077 u32 32),Z609,Z609⟩,Z1569,(R Z2486 u128 128),Z3390⟩,⟨Z799,(R u37 Z1907 37),(R u50 Z2765 50),Z3651⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3882,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1076,Z2218,(R u121 Z2936 121)⟩,⟨⟨Z455,Z3979,Z455,Z455⟩,(R (R u26 (R Z1309 u25 25) 26) u28 28),Z2368,Z3226⟩,⟨⟨Z675,Z4114,Z675,Z675⟩,(R (R Z1656 u94 94) u128 128),(R (R u50 Z2563 50) u58 58),Z3463⟩,⟨(R u65 Z845 65),Z1958,(R Z2800 u114 114),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z912 u90 90) u114 114),(R u100 Z2056 100),Z2837⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3919,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1139 7),(R u124 (R u100 Z2263 100) 124),(R u121 Z3036 121)⟩,⟨⟨(R u27 Z499 27),Z4008,(R u27 Z499 27),(R u27 Z499 27)⟩,(R Z1472 u25 25),Z2418,Z3318⟩,⟨⟨Z728,Z4140,Z728,Z728⟩,Z1765,(R u50 Z2660 50),Z3564⟩⟩,⟨⟨⟨Z61,Z3823,Z61,Z61⟩,Z970,Z2126,Z2866⟩,⟨⟨(R u7 Z344 7),Z3939,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1177,(R u101 Z2316 101),(R u57 Z3124 57)⟩,⟨⟨(R Z571 u28 28),Z4061,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1508,Z2454,Z3352⟩,⟨Z776,(R u37 (R Z1888 u5 5) 37),(R u101 Z2732 101),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1038,(R Z2167 u122 122),Z2908⟩,⟨⟨(R u65 Z424 65),Z3960,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1221,Z2348,(R Z3181 u58 58)⟩,⟨⟨(R Z623 u5 5),Z4087,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1581,(R u57 (R u50 Z2493 50) 57),Z3432⟩,⟨Z803,(R u37 Z1913 37),Z2769,Z3666⟩⟩,⟨⟨⟨Z188,Z3886,Z188,Z188⟩,Z1101,Z2222,(R u121 Z2940 121)⟩,⟨⟨(R u26 Z459 26),Z3985,(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R u26 (R Z1313 u25 25) 26) u58 58),Z2372,Z3233⟩,⟨⟨Z682,Z4118,Z682,Z682⟩,(R u37 (R u1 Z1677 1) 37),Z2594,Z3505⟩,⟨Z859,(R u37 (R u7 Z1974 7) 37),(R Z2804 u114 114),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3784,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z919 27),(R u57 Z2070 57),Z2845⟩,⟨⟨(R u71 Z327 71),Z3923,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u124 Z2268 124),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R u27 Z512 27),Z4013,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1489,Z2430,Z3324⟩,⟨⟨(R u71 Z740 71),Z4146,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1817,(R u124 Z2682 124),Z3570⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3827,(R u65 Z66 65),(R u65 Z66 65)⟩,Z986,(R Z2138 u58 58),Z2875⟩,⟨⟨(R u71 Z367 71),(R Z3945 u32 32),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1194,Z2330,(R u121 Z3138 121)⟩,⟨⟨(R u92 Z580 92),(R Z4066 u32 32),(R u92 Z580 92),(R u92 Z580 92)⟩,(R u26 Z1519 26),Z2460,Z3373⟩,⟨Z788,(R u101 Z1892 101),(R u101 Z2742 101),Z3613⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,Z1051,Z2185,(R u57 Z2919 57)⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,Z1226,Z2356,(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z631,Z4093,Z631,Z631⟩,Z1589,(R u121 Z2529 121),Z3437⟩,⟨Z809,(R u101 Z1934 101),Z2777,Z3689⟩⟩,⟨⟨⟨Z267,Z3898,Z267,Z267⟩,Z1106,Z2230,(R u121 Z2944 121)⟩,⟨⟨Z473,Z3990,Z473,Z473⟩,(R (R u27 (R Z1362 u25 25) 27) u28 28),Z2376,Z3237⟩,⟨⟨(R Z699 u94 94),Z4124,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),Z2618,Z3514⟩,⟨(R u50 Z868 50),(R u101 (R u71 Z2000 71) 101),Z2808,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3791,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u27 Z935 27),(R u121 Z2096 121),Z2855⟩,⟨⟨(R u71 Z332 71),Z3929,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1163 71),(R u37 Z2285 37),(R u57 Z3106 57)⟩,⟨⟨(R Z544 u91 91),Z4051,(R Z544 u91 91),(R Z544 u91 91)⟩,(R Z1495 u94 94),Z2435,Z3331⟩,⟨⟨(R u71 Z748 71),Z4152,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u100 Z1853 100),(R u100 Z2692 100),Z3577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z996 u28 28),(R Z2143 u58 58),Z2882⟩,⟨⟨Z387,Z3950,Z387,Z387⟩,(R Z1203 u32 32),Z2339,(R u121 Z3149 121)⟩,⟨⟨Z594,(R Z4071 u32 32),Z594,Z594⟩,(R u27 Z1564 27),Z2465,Z3384⟩,⟨Z795,(R u101 Z1901 101),Z2755,Z3635⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3878,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1064,Z2195,(R u57 Z2924 57)⟩,⟨⟨(R u26 Z450 26),Z3973,(R u26 Z450 26),(R u26 Z450 26)⟩,(R u121 Z1279 121),Z2362,Z3211⟩,⟨⟨Z644,Z4099,Z644,Z644⟩,(R Z1604 u91 91),(R u50 Z2553 50),Z3446⟩,⟨(R u1 Z827 1),(R u101 Z1939 101),Z2793,Z3708⟩⟩,⟨⟨⟨Z284,Z3902,Z284,Z284⟩,(R Z1123 u94 94),(R u124 Z2252 124),(R u57 Z3011 57)⟩,⟨⟨Z484,Z3995,Z484,Z484⟩,(R u124 (R u92 Z1438 92) 124),Z2385,(R Z3261 u128 128)⟩,⟨⟨(R Z704 u94 94),Z4130,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u50 Z1731 50),Z2643,Z3524⟩,⟨(R u50 Z877 50),Z2031,Z2819,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 (R u26 Z884 26) 50),Z2053,Z2833⟩,⟨⟨Z293,Z3913,Z293,Z293⟩,Z1129,(R u100 Z2260 100),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z493,Z4003,Z493,Z493⟩,Z1451,Z2406,Z3278⟩,⟨⟨(R u7 Z722 7),Z4136,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1753 100),(R u50 Z2648 50),Z3547⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3811,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z964 u91 91),Z2112,Z2862⟩,⟨⟨(R u7 Z340 7),Z3936,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1172 71),(R u101 Z2310 101),(R u57 Z3117 57)⟩,⟨⟨(R Z567 u28 28),Z4057,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u26 Z1505 26),Z2447,Z3339⟩,⟨⟨Z765,Z4164,Z765,Z765⟩,(R u100 Z1868 100),(R u37 Z2716 37),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1025,Z2161,Z2898⟩,⟨⟨(R u65 Z418 65),Z3956,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1217,Z2344,Z3173⟩,⟨⟨Z612,(R Z4078 u32 32),Z612,Z612⟩,(R u27 Z1571 27),(R Z2487 u128 128),Z3401⟩,⟨Z800,(R u37 Z1910 37),(R u50 Z2766 50),Z3661⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3883,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1080,Z2219,(R u121 Z2937 121)⟩,⟨⟨(R u26 Z456 26),Z3980,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R (R u26 (R Z1310 u25 25) 26) u28 28) u58 58),Z2369,Z3227⟩,⟨⟨Z678,Z4115,Z678,Z678⟩,Z1659,(R (R u50 Z2565 50) u58 58),Z3469⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1962 7) 37),(R Z2801 u114 114),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z914 u90 90) u114 114),Z2061,Z2839⟩,⟨⟨(R u71 Z319 71),Z3920,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1141 7),(R u100 Z2264 100),(R u121 Z3037 121)⟩,⟨⟨(R u27 Z503 27),Z4009,(R u27 Z503 27),(R u27 Z503 27)⟩,(R Z1473 u25 25),Z2420,Z3319⟩,⟨⟨(R u71 Z733 71),Z4142,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1787 u36 36),(R u124 Z2678 124),Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R u65 Z63 65),(R u65 Z63 65)⟩,Z973,Z2128,Z2868⟩,⟨⟨(R u71 Z362 71),Z3940,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1182,(R u101 Z2317 101),(R u121 Z3132 121)⟩,⟨⟨(R Z572 u28 28),Z4063,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1510,Z2456,Z3353⟩,⟨(R Z779 u32 32),(R u101 Z1889 101),(R u101 Z2734 101),Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3866,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1044 u5 5),(R Z2168 u122 122),(R Z2909 u128 128)⟩,⟨⟨(R u65 Z427 65),Z3961,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1222,Z2349,(R Z3183 u58 58)⟩,⟨⟨(R Z625 u5 5),Z4088,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1582,(R u57 (R u50 Z2497 50) 57),Z3433⟩,⟨Z804,Z1931,(R u50 Z2770 50),Z3668⟩⟩,⟨⟨⟨Z247,Z3888,Z247,Z247⟩,Z1102,Z2223,(R u121 Z2941 121)⟩,⟨⟨(R u26 Z460 26),Z3986,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R (R u26 Z1314 26) u28 28) u58 58),Z2373,Z3234⟩,⟨⟨Z683,Z4119,Z683,Z683⟩,(R u37 (R u1 Z1678 1) 37),Z2606,Z3508⟩,⟨Z864,(R u101 (R u71 Z1988 71) 101),(R Z2805 u114 114),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3786,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u27 Z922 27),(R u57 Z2074 57),Z2847⟩,⟨⟨(R u71 Z328 71),Z3924,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),(R u124 (R u100 Z2269 100) 124),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨Z520,Z4015,Z520,Z520⟩,Z1490,Z2432,Z3325⟩,⟨⟨(R u71 Z742 71),Z4148,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u100 Z1847 100),(R u100 Z2683 100),Z3572⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3828,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z992 u28 28),(R Z2140 u58 58),Z2878⟩,⟨⟨(R u71 Z368 71),Z3946,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1195,Z2332,(R u121 Z3142 121)⟩,⟨⟨(R u92 Z586 92),(R Z4068 u32 32),(R u92 Z586 92),(R u92 Z586 92)⟩,Z1520,Z2461,Z3376⟩,⟨Z790,(R u101 Z1895 101),Z2748,Z3620⟩⟩,⟨⟨⟨Z153,Z3875,Z153,Z153⟩,Z1054,Z2191,(R u57 Z2920 57)⟩,⟨⟨(R u26 Z443 26),Z3970,(R u26 Z443 26),(R u26 Z443 26)⟩,Z1228,Z2358,(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z635,Z4094,Z635,Z635⟩,Z1594,(R u121 Z2532 121),Z3439⟩,⟨Z811,(R u101 Z1936 101),Z2781,Z3691⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3899,(R Z268 u5 5),(R Z268 u5 5)⟩,Z1109,Z2236,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z477,Z3991,Z477,Z477⟩,(R (R u27 (R Z1363 u25 25) 27) u28 28),Z2377,(R Z3258 u128 128)⟩,⟨⟨(R Z701 u94 94),Z4125,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u101 (R u65 Z1704 65) 101),Z2619,Z3515⟩,⟨(R u50 (R u26 Z873 26) 50),Z2011,Z2811,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3792,(R u1 Z37 1),(R u1 Z37 1)⟩,Z940,(R u121 Z2100 121),Z2856⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3930,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1165 71),(R u37 Z2291 37),(R u57 Z3110 57)⟩,⟨⟨(R Z545 u91 91),Z4052,(R Z545 u91 91),(R Z545 u91 91)⟩,(R Z1496 u94 94),Z2436,Z3333⟩,⟨⟨(R u71 Z749 71),Z4158,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u100 Z1856 100),(R u124 (R u100 Z2693 100) 124),Z3578⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3833,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u92 Z1001 92),Z2147,Z2883⟩,⟨⟨(R u1 Z389 1),Z3951,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1206 u32 32),Z2340,(R u121 Z3150 121)⟩,⟨⟨Z599,(R Z4072 u32 32),Z599,Z599⟩,(R u27 Z1565 27),(R Z2482 u128 128),Z3385⟩,⟨Z796,(R u101 (R Z1904 u69 69) 101),(R u50 Z2758 50),Z3644⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3879,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1067,Z2196,(R u57 Z2926 57)⟩,⟨⟨(R u26 Z452 26),Z3975,(R u26 Z452 26),(R u26 Z452 26)⟩,(R u121 Z1280 121),Z2365,Z3213⟩,⟨⟨(R Z647 u69 69),Z4100,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1637 92),(R u50 Z2557 50),Z3449⟩,⟨(R Z833 u25 25),(R u101 Z1940 101),Z2794,Z3710⟩⟩,⟨⟨⟨Z285,Z3907,Z285,Z285⟩,(R Z1124 u94 94),(R u100 Z2254 100),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R Z487 u90 90),Z3997,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u124 (R u92 Z1439 92) 124),Z2388,(R Z3262 u128 128)⟩,⟨⟨(R u7 Z713 7),Z4131,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u50 Z1732 50),Z2644,Z3530⟩,⟨(R u26 Z878 26),(R Z2033 u36 36),Z2824,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3775,(R u65 Z21 65),(R u65 Z21 65)⟩,Z891,(R u100 Z2054 100),Z2834⟩,⟨⟨(R Z296 u69 69),Z3914,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1135 7),(R u124 Z2261 124),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u27 Z496 27),Z4004,(R u27 Z496 27),(R u27 Z496 27)⟩,(R Z1469 u25 25),Z2411,(R (R Z3289 u32 32) u60 60)⟩,⟨⟨(R u7 Z723 7),Z4138,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1756,(R u50 Z2651 50),Z3550⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3820,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z967 u91 91),Z2117,Z2863⟩,⟨⟨(R u7 Z341 7),Z3937,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1174 71),(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨⟨(R Z569 u28 28),Z4058,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u26 Z1506 26),Z2450,Z3341⟩,⟨⟨Z769,Z4167,Z769,Z769⟩,(R u100 Z1869 100),Z2722,Z3599⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1028,(R Z2164 u122 122),(R Z2906 u128 128)⟩,⟨⟨(R u65 Z421 65),Z3958,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1219,Z2345,(R Z3179 u58 58)⟩,⟨⟨Z618,Z4085,Z618,Z618⟩,(R u27 Z1572 27),Z2488,Z3403⟩,⟨Z801,(R u37 Z1911 37),Z2767,Z3663⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3884,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1091,Z2220,(R u121 Z2938 121)⟩,⟨⟨(R u26 Z457 26),Z3983,(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R (R u26 (R Z1311 u25 25) 26) u28 28) u58 58),Z2370,Z3231⟩,⟨⟨Z679,Z4116,Z679,Z679⟩,(R u37 (R u1 Z1666 1) 37),(R (R u50 Z2566 50) u58 58),Z3477⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),(R Z2802 u114 114),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3782,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z916 u90 90) u114 114),Z2064,Z2841⟩,⟨⟨(R u71 Z320 71),Z3921,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1143 7),(R u124 Z2265 124),(R u121 Z3039 121)⟩,⟨⟨(R u27 Z505 27),Z4010,(R u27 Z505 27),(R u27 Z505 27)⟩,Z1485,Z2424,Z3321⟩,⟨⟨(R u71 Z736 71),Z4143,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1788 u36 36),(R u100 Z2679 100),Z3568⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R u65 Z64 65),(R u65 Z64 65)⟩,Z974,Z2132,Z2869⟩,⟨⟨(R u71 Z365 71),Z3941,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1186,Z2325,(R u121 Z3136 121)⟩,⟨⟨Z573,Z4064,Z573,Z573⟩,(R u26 Z1517 26),Z2458,Z3359⟩,⟨(R Z782 u32 32),(R u101 Z1890 101),(R u101 Z2736 101),Z3604⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3868,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1046 u5 5),(R Z2169 u122 122),(R Z2910 u128 128)⟩,⟨⟨(R u65 Z431 65),Z3964,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1223,Z2351,(R Z3184 u58 58)⟩,⟨⟨Z628,Z4089,Z628,Z628⟩,Z1583,(R u57 Z2503 57),Z3434⟩,⟨Z805,(R u101 Z1932 101),(R u50 Z2771 50),Z3670⟩⟩,⟨⟨⟨Z261,Z3895,Z261,Z261⟩,Z1103,Z2224,(R u121 Z2942 121)⟩,⟨⟨Z467,Z3988,Z467,Z467⟩,(R u27 Z1358 27),Z2374,Z3235⟩,⟨⟨Z685,Z4122,Z685,Z685⟩,(R u101 (R u65 Z1692 65) 101),Z2615,Z3509⟩,⟨Z865,(R u101 (R u71 Z1997 71) 101),Z2806,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3787,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z926 27),(R u57 Z2080 57),Z2850⟩,⟨⟨(R u71 Z330 71),Z3925,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z2276,(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨Z523,Z4016,Z523,Z523⟩,Z1493,Z2433,Z3327⟩,⟨⟨(R u71 Z745 71),Z4149,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u100 Z1849 100),(R u124 (R u100 Z2690 100) 124),Z3574⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3829,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z994 u28 28),(R Z2141 u58 58),Z2880⟩,⟨⟨(R u71 Z370 71),Z3947,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1198,Z2333,(R u121 Z3143 121)⟩,⟨⟨(R u92 Z588 92),(R Z4069 u32 32),(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1524 u32 32),Z2462,Z3380⟩,⟨Z791,(R u101 Z1896 101),Z2753,Z3632⟩⟩,⟨⟨⟨Z155,Z3876,Z155,Z155⟩,Z1058,Z2193,(R u57 Z2921 57)⟩,⟨⟨Z444,Z3971,Z444,Z444⟩,Z1231,Z2359,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z637,Z4095,Z637,Z637⟩,Z1595,(R u50 Z2547 50),Z3443⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),Z2783,Z3696⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3900,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1115,Z2250,Z2999⟩,⟨⟨Z479,Z3992,Z479,Z479⟩,(R (R u27 (R Z1364 u25 25) 27) u28 28),Z2379,(R Z3259 u128 128)⟩,⟨⟨(R Z702 u94 94),Z4128,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1712,Z2641,Z3519⟩,⟨(R u26 Z875 26),Z2025,Z2813,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3801,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,(R u121 Z2102 121),Z2857⟩,⟨⟨Z334,Z3931,Z334,Z334⟩,(R u71 Z1167 71),Z2299,(R u57 Z3111 57)⟩,⟨⟨Z546,Z4054,Z546,Z546⟩,(R Z1497 u94 94),Z2438,Z3334⟩,⟨⟨(R u71 Z751 71),Z4160,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u100 Z1865 100),Z2700,Z3579⟩⟩,⟨⟨⟨Z87,Z3835,Z87,Z87⟩,(R u92 Z1010 92),Z2148,Z2884⟩,⟨⟨(R u1 Z398 1),Z3952,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1209,Z2341,Z3158⟩,⟨⟨Z602,(R Z4074 u32 32),Z602,Z602⟩,(R u27 Z1566 27),Z2483,Z3386⟩,⟨Z797,Z1905,(R u50 Z2760 50),Z3645⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3880,(R u100 Z180 100),(R u100 Z180 100)⟩,(R Z1072 u69 69),Z2197,(R (R u57 (R Z2929 u25 25) 57) u58 58)⟩,⟨⟨Z453,Z3976,Z453,Z453⟩,(R (R Z1282 u90 90) u91 91),Z2366,Z3220⟩,⟨⟨(R Z651 u69 69),Z4101,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1638 92),(R u50 Z2560 50),Z3454⟩,⟨(R u65 Z840 65),(R u101 Z1941 101),Z2795,Z3712⟩⟩,⟨⟨⟨Z287,Z3908,Z287,Z287⟩,(R Z1126 u94 94),(R u124 Z2255 124),(R u57 Z3013 57)⟩,⟨⟨(R Z489 u90 90),Z3998,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u124 (R u92 Z1440 92) 124),Z2392,Z3266⟩,⟨⟨(R u7 Z716 7),Z4132,(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1734 u36 36),Z2645,Z3531⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z2034 u36 36),Z2829,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3776,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,(R u100 Z2055 100),Z2836⟩,⟨⟨(R u7 Z305 7),Z3918,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1137 7),Z2262,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z497,Z4007,Z497,Z497⟩,(R Z1470 u25 25),Z2414,Z3317⟩,⟨⟨(R u7 Z725 7),Z4139,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1763 u114 114),Z2654,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3822,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z968 u91 91),Z2122,Z2865⟩,⟨⟨(R u7 Z343 7),Z3938,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),(R u101 Z2313 101),(R u57 Z3123 57)⟩,⟨⟨(R Z570 u28 28),Z4060,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u26 Z1507 26),Z2451,Z3351⟩,⟨Z771,(R u100 Z1870 100),(R u101 Z2729 101),Z3601⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1032,(R Z2166 u122 122),(R Z2907 u128 128)⟩,⟨⟨(R u65 Z422 65),Z3959,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1220,Z2346,(R Z3180 u58 58)⟩,⟨⟨(R Z621 u5 5),Z4086,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1577 u32 32),(R u57 (R u50 Z2490 50) 57),Z3408⟩,⟨Z802,(R u37 Z1912 37),Z2768,Z3665⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3885,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1098,Z2221,(R u121 Z2939 121)⟩,⟨⟨Z458,(R Z3984 u32 32),Z458,Z458⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2371,Z3232⟩,⟨⟨Z680,Z4117,Z680,Z680⟩,(R u37 (R u1 Z1672 1) 37),(R (R u50 Z2567 50) u58 58),Z3500⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1973 7) 37),Z2803,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,(R u57 Z2067 57),Z2843⟩,⟨⟨(R u71 Z321 71),Z3922,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R u124 (R u100 Z2266 100) 124),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u27 Z509 27),Z4012,(R u27 Z509 27),(R u27 Z509 27)⟩,Z1487,Z2427,Z3322⟩,⟨⟨(R u71 Z739 71),Z4145,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u100 Z1799 100),(R u124 (R u100 Z2681 100) 124),Z3569⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,Z2135,Z2874⟩,⟨⟨(R u71 Z366 71),Z3944,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1189,Z2329,(R u121 Z3137 121)⟩,⟨⟨(R u92 Z578 92),(R Z4065 u32 32),(R u92 Z578 92),(R u92 Z578 92)⟩,(R u26 Z1518 26),Z2459,Z3372⟩,⟨Z787,(R u101 Z1891 101),(R u101 Z2738 101),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3873,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1049 u5 5),Z2170,(R Z2911 u128 128)⟩,⟨⟨Z436,(R Z3965 u32 32),Z436,Z436⟩,Z1224,Z2353,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z629,Z4090,Z629,Z629⟩,Z1588,(R u121 Z2525 121),Z3436⟩,⟨Z806,(R u101 Z1933 101),(R u50 Z2772 50),Z3675⟩⟩,⟨⟨⟨Z264,Z3896,Z264,Z264⟩,Z1105,Z2227,(R u121 Z2943 121)⟩,⟨⟨Z470,Z3989,Z470,Z470⟩,(R u27 Z1359 27),Z2375,Z3236⟩,⟨⟨Z687,Z4123,Z687,Z687⟩,(R u101 (R u65 Z1698 65) 101),Z2616,Z3512⟩,⟨(R u26 Z866 26),(R u101 (R u71 Z1999 71) 101),Z2807,Z3733⟩⟩⟩,⟨⟨⟨⟨Z35,Z3789,Z35,Z35⟩,(R u27 Z932 27),(R u121 Z2093 121),Z2853⟩,⟨⟨(R u71 Z331 71),Z3926,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1161 71),(R u37 Z2278 37),Z3105⟩,⟨⟨(R Z540 u91 91),(R Z4050 u32 32),(R Z540 u91 91),(R Z540 u91 91)⟩,(R Z1494 u94 94),Z2434,Z3328⟩,⟨⟨(R u71 Z746 71),Z4151,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u100 Z1850 100),(R u124 Z2691 124),Z3575⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z995 u28 28),(R Z2142 u58 58),Z2881⟩,⟨⟨Z386,Z3949,Z386,Z386⟩,Z1201,Z2335,(R u121 Z3144 121)⟩,⟨⟨(R u92 Z589 92),(R Z4070 u32 32),(R u92 Z589 92),(R u92 Z589 92)⟩,Z1553,Z2463,Z3382⟩,⟨Z794,(R u101 Z1898 101),(R u50 Z2754 50),Z3633⟩⟩,⟨⟨⟨Z158,Z3877,Z158,Z158⟩,Z1060,Z2194,(R u57 Z2923 57)⟩,⟨⟨Z447,Z3972,Z447,Z447⟩,Z1233,Z2361,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z641,Z4096,Z641,Z641⟩,(R Z1600 u91 91),(R u50 Z2551 50),Z3445⟩,⟨(R u1 Z823 1),(R u101 Z1938 101),Z2788,Z3707⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3901,(R Z271 u5 5),(R Z271 u5 5)⟩,Z1121,(R u100 Z2251 100),(R u57 Z3010 57)⟩,⟨⟨Z481,Z3994,Z481,Z481⟩,(R (R u27 (R Z1365 u25 25) 27) u28 28),Z2382,(R Z3260 u128 128)⟩,⟨⟨(R Z703 u94 94),Z4129,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u50 Z1729 50),Z2642,Z3521⟩,⟨Z876,Z2026,Z2815,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3803,(R u1 Z39 1),(R u1 Z39 1)⟩,Z950,(R u121 Z2106 121),Z2858⟩,⟨⟨(R u7 Z335 7),Z3932,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1169 71),(R u101 Z2304 101),(R u57 Z3112 57)⟩,⟨⟨Z548,Z4055,Z548,Z548⟩,(R Z1498 u94 94),Z2439,Z3335⟩,⟨⟨Z758,Z4161,Z758,Z758⟩,(R u100 Z1866 100),(R u37 Z2703 37),Z3589⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,(R u92 Z1013 92),Z2152,Z2885⟩,⟨⟨(R Z410 u25 25),Z3953,(R Z410 u25 25),(R Z410 u25 25)⟩,Z1210,Z2342,Z3167⟩,⟨⟨Z605,(R Z4075 u32 32),Z605,Z605⟩,Z1568,(R Z2484 u128 128),Z3388⟩,⟨Z798,(R u37 Z1906 37),(R u50 Z2764 50),Z3647⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3881,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1075 u69 69),Z2217,(R u121 Z2935 121)⟩,⟨⟨(R u26 Z454 26),Z3978,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u26 Z1305 26),Z2367,Z3225⟩,⟨⟨Z652,Z4102,Z652,Z652⟩,(R u92 Z1649 92),(R (R u50 Z2562 50) u58 58),Z3456⟩,⟨(R u65 Z843 65),Z1957,Z2799,Z3713⟩⟩,⟨⟨⟨Z290,(R Z3909 u32 32),Z290,Z290⟩,(R Z1127 u94 94),(R u124 (R u100 Z2257 100) 124),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R Z490 u90 90),Z4001,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u92 (R (R Z1441 u90 90) u91 91) 92),Z2394,Z3267⟩,⟨⟨(R u7 Z719 7),Z4133,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1749 100),Z2646,Z3545⟩,⟨(R u50 Z880 50),(R u100 Z2048 100),Z2830,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295019 ok2295019)
