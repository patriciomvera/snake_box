import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2189392 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455917625396) (lf 57349) (lf 57349)) (lf 10846892702916925472774) (lf 5167947789) (lf 3227913)) (node (node (lf 1433735) (lf 123159530176596) (lf 1433735) (lf 1433735)) (lf 16040468655) (lf 136903762043093) (lf 3473729)) (node (lf 10330320810210796666888) (lf 101717107974297) (lf 1585320401457250336) (lf 3539313)) (node (lf 53330676293663) (lf 175926223028256) (lf 9372026984762366017742) (lf 116558433779736))) (node (node (node (lf 1105927) (lf 2080950) (lf 1105927) (lf 1105927)) (lf 1333088032240467976) (lf 909391) (lf 3277079)) (node (node (lf 11879456909) (lf 17047535718) (lf 11879456909) (lf 11879456909)) (lf 35737416605713) (lf 136904298930329) (lf 3293515)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 23891312676) (lf 3506557)) (node (lf 88521223381137) (lf 4899512325) (lf 8892402629997261095088) (lf 116558702215196))) (node (node (node (lf 79790579942186610048679940) (lf 13893107776) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082649251) (lf 123709085524113) (lf 3227941)) (node (lf 46732801122323) (lf 97318390276241) (lf 12839366271999003951132) (lf 3244381)) (node (lf 88521223397525) (lf 103916399665309) (lf 128108608430249) (lf 1523847)) (node (lf 11208532131) (lf 44535120453701) (lf 140203706269886) (lf 116559507521576))) (node (node (node (lf 95118293082253) (lf 13422420040) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486564) (lf 118761551593620) (lf 3309873)) (node (lf 116560313385109) (lf 103916265447589) (lf 123710025195735) (lf 3506533)) (node (lf 4228112407) (lf 140200686117047) (lf 7584194605) (lf 16107044871)) (node (lf 3557105701) (lf 647245) (lf 3162371) (lf 117659287601196)))) (node (node (node (node (lf 548899) (lf 1523894) (lf 548899) (lf 548899)) (lf 127005875314855) (lf 14027432133) (lf 3195149)) (node (node (lf 1187857) (lf 17047388244) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 123709622509721) (lf 3178821)) (node (lf 1261025489527685128) (lf 136902151184567) (lf 15101321425) (lf 3424633)) (node (lf 53330676293661) (lf 12953575613) (lf 62129856946257) (lf 131951596797976))) (node (node (node (lf 581639) (lf 1523791) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 1958095) (lf 3473689)) (node (lf 11879587985) (lf 62126769446953) (lf 14832853147) (lf 3244369)) (node (lf 155033153003538) (lf 9150449853405299277976) (lf 61029808136231) (lf 10201653272)) (node (lf 123705863938193) (lf 117111747322053) (lf 3080313) (lf 131951865233436))) (node (node (node (lf 110511187435657) (lf 126456722931776) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 1744981) (lf 3326247)) (node (lf 29138736029701) (lf 132503030833297) (lf 123709890928845) (lf 3318163)) (node (lf 121506572230797) (lf 106115557073053) (lf 136904835670185) (lf 1105987)) (node (lf 1368227) (lf 1477224663142154308) (lf 17114734817) (lf 131952670539816))) (node (node (node (lf 139271) (lf 131954818023496) (lf 139271) (lf 139271)) (lf 8707709976289488437388) (lf 188022797295638) (lf 3424565)) (node (lf 47830433718291) (lf 103366442524820) (lf 140202699612319) (lf 3506535)) (node (lf 10805829783) (lf 105015911309471) (lf 7315497005) (lf 2080775)) (node (lf 3020201989) (lf 1925325) (lf 3252619) (lf 136350985551916)))) (node (node (node (node (lf 872488965) (lf 1491023) (lf 872488965) (lf 872488965)) (lf 8486285992611741450374) (lf 15906480325) (lf 3244303)) (node (node (lf 5435957261) (lf 136353804124246) (lf 5435957261) (lf 5435957261)) (lf 1450033) (lf 123709622493385) (lf 3408201)) (node (lf 119307280507029) (lf 106115288703145) (lf 1925351) (lf 3539321)) (node (lf 53330676293649) (lf 12953526449) (lf 1657386792662171696) (lf 94568469331996))) (node (node (node (lf 1630343) (lf 15033909344) (lf 1630343) (lf 1630343)) (lf 8560081976655523119240) (lf 62128917192777) (lf 3326235)) (node (lf 1543675923) (lf 91882494582086001678942224) (lf 53332555767885) (lf 3424597)) (node (lf 120409073901723) (lf 104466222637210) (lf 1612349146650951718) (lf 11275395112)) (node (lf 123708011454609) (lf 56630687899719) (lf 16712016057) (lf 98967321215016))) (node (node (node (lf 900803498022609030) (lf 13422362691) (lf 900803498022609030) (lf 900803498022609030)) (lf 90673421184014633310388236) (lf 186922681532436) (lf 3457321)) (node (lf 46732801122309) (lf 8855301943827497287824) (lf 1008927827197329612) (lf 3473761)) (node (lf 8117414157133615939724) (lf 1564735) (lf 15906726059) (lf 14227767303)) (node (lf 2751766563) (lf 128106595147973) (lf 16712081601) (lf 12215222316))) (node (node (node (lf 253959) (lf 14362001487) (lf 253959) (lf 253959)) (lf 4228259887) (lf 119311441649815) (lf 3211583)) (node (lf 118209782161559) (lf 855785096552431766) (lf 53332690051153) (lf 3309935)) (node (lf 14966579355) (lf 140200551833775) (lf 1957999) (lf 94568200896536)) (node (lf 99517145063587) (lf 128657491869900) (lf 3350935) (lf 105565196386356)))) (node (node (node (node (lf 2483134469) (lf 15033876576) (lf 2483134469) (lf 2483134469)) (lf 26940786663433) (lf 8707854109071898083468) (lf 3490065)) (node (node (lf 3288604689) (lf 136354475212896) (lf 3288604689) (lf 3288604689)) (lf 62126769446959) (lf 119311307448473) (lf 3162443)) (node (lf 101715631349897) (lf 136901614280873) (lf 7315431461) (lf 3391869)) (node (lf 123705863954589) (lf 1613893) (lf 16175194345) (lf 105563585773596))) (node (node (node (lf 22541666230281) (lf 2080954) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 101553901283135817486237712) (lf 3522845)) (node (lf 29138736029715) (lf 132503030849709) (lf 6510321693) (lf 3359063)) (node (lf 85837127537679366701088780) (lf 106115557187765) (lf 132506789404873) (lf 12080701492)) (node (lf 8265006124671490523280) (lf 963883583378350214) (lf 893021) (lf 11274838056))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 95119232770189) (lf 121510330671253) (lf 3522861)) (node (lf 117110136316053) (lf 20669964308) (lf 1826911) (lf 3375461)) (node (lf 2214846487) (lf 106115691405471) (lf 925805) (lf 15033171975)) (node (lf 29140078370853) (lf 7969930299079227113608) (lf 139654621692096) (lf 109962706092076))) (node (node (node (lf 1187975) (lf 16643981391) (lf 1187975) (lf 1187975)) (lf 7449468967) (lf 122060287959190) (lf 3350935)) (node (lf 1253401) (lf 855785096552431766) (lf 1585320401457348688) (lf 3441009)) (node (lf 1318945) (lf 1581121) (lf 132507192090855) (lf 105563317338136)) (node (lf 98967322140834) (lf 7315529805) (lf 3514795) (lf 13893009460))))) (node (node (node (node (node (lf 155653) (lf 131953475846196) (lf 155653) (lf 155653)) (lf 10847144907794660253702) (lf 7315628109) (lf 3293449)) (node (node (lf 1433759) (lf 126458065109076) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 119311441764505) (lf 3506497)) (node (lf 10330320810210796666888) (lf 136901614297269) (lf 1585320401323032608) (lf 3252619)) (node (lf 35736342732825) (lf 1441187619047604256) (lf 8855513644349823500462) (lf 117657945423896))) (node (node (node (lf 73735) (lf 12886425664) (lf 73735) (lf 73735)) (lf 1333091880732508168) (lf 1712335) (lf 3375385)) (node (node (lf 10805715081) (lf 136355548954736) (lf 10805715081) (lf 10805715081)) (lf 62126769446957) (lf 136903761928345) (lf 3342667)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 195720318058532) (lf 3539325)) (node (lf 106113677893785) (lf 5704884293) (lf 2039929) (lf 117658213859356))) (node (node (node (lf 79791760533807327459983364) (lf 116561118134336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167022243) (lf 132505178546321) (lf 3211559)) (node (lf 15944596496389) (lf 132503030833321) (lf 123709890978005) (lf 3277149)) (node (lf 121506840682651) (lf 103916399599773) (lf 136905372803273) (lf 12885426183)) (node (lf 11476967587) (lf 40136939708425) (lf 17114800369) (lf 117659019165736))) (node (node (node (lf 112710479126669) (lf 116561655005256) (lf 112710479126669) (lf 112710479126669)) (lf 8707655931444491223180) (lf 120960574849172) (lf 3326257)) (node (lf 116560313417877) (lf 103916265447573) (lf 140202833862871) (lf 3539301)) (node (lf 6375596055) (lf 140200686117039) (lf 893005) (lf 16107233392)) (node (lf 2751766533) (lf 181424653697090) (lf 3187075) (lf 123156845821996)))) (node (node (node (node (lf 9518817198302440767492) (lf 12886392896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059360931) (lf 14832771277) (lf 3326221)) (node (node (lf 1140957193) (lf 123159664394326) (lf 1140957193) (lf 1140957193)) (lf 16040452263) (lf 136903762043081) (lf 3227973)) (node (lf 1261025489527668744) (lf 101717107875993) (lf 15101304993) (lf 3449251)) (node (lf 35736342700049) (lf 12953575609) (lf 62129856716849) (lf 136349643374616))) (node (node (node (lf 1122439) (lf 1695930) (lf 1122439) (lf 1122439)) (lf 101716168335497) (lf 1712209) (lf 3490073)) (node (lf 14027071633) (lf 62125695639569) (lf 14967070875) (lf 3293521)) (node (lf 102815008792731) (lf 105015911211163) (lf 196819964190790) (lf 10469212167)) (node (lf 106113677861009) (lf 13691846853) (lf 3080313) (lf 136349911810076))) (node (node (node (lf 110512261177481) (lf 131954281152576) (lf 110512261177481) (lf 110512261177481)) (lf 59926672416811) (lf 51132995510293) (lf 3375401)) (node (lf 46730922074117) (lf 106114751733905) (lf 123709890928797) (lf 3375457)) (node (lf 121506840682645) (lf 103915996946589) (lf 1117024664621465800) (lf 13422362631)) (node (lf 1400995) (lf 1477220814650114056) (lf 17114734785) (lf 136350717116456))) (node (node (node (lf 253969) (lf 136352864600136) (lf 253969) (lf 253969)) (lf 1433647) (lf 188022327394326) (lf 3473717)) (node (lf 47830836387863) (lf 101167217803412) (lf 8265145767599913156766) (lf 3211631)) (node (lf 12819112095) (lf 140200551866551) (lf 132507057873069) (lf 2080903)) (node (lf 3557072901) (lf 1794255) (lf 3285391) (lf 17047060524)))) (node (node (node (node (lf 2483101701) (lf 1695926) (lf 2483101701) (lf 2483101701)) (lf 8486322024707295297670) (lf 13758931085) (lf 3260687)) (node (node (lf 2214731785) (lf 17047404630) (lf 2214731785) (lf 2214731785)) (lf 35737416622125) (lf 136904298930389) (lf 3424585)) (node (lf 119307280507017) (lf 106115288703129) (lf 1892515) (lf 3187075)) (node (lf 87046200935750735069642768) (lf 7121298999747529801888) (lf 13577312605488510795824) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 15436562534) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 53331750363153) (lf 3391773)) (node (lf 1812127763) (lf 91882494649641645491191824) (lf 6510321749) (lf 3473749)) (node (lf 119857371906203) (lf 855787295844155546) (lf 15503777959) (lf 11543085063)) (node (lf 8265006124671624773784) (lf 98530627489893313900199942) (lf 16711884985) (lf 12215189544))) (node (node (node (lf 900812294115631238) (lf 14227767363) (lf 900812294115631238) (lf 900812294115631238)) (lf 11068532859376786292748) (lf 1531274456545656852) (lf 3522857)) (node (lf 83418980732527781374738436) (lf 8855301943827363070096) (lf 1008927827197329564) (lf 3490145)) (node (lf 8117414155484147122316) (lf 174826577051678) (lf 16040943787) (lf 14228185172)) (node (lf 29140078338083) (lf 114912455614601) (lf 16711950529) (lf 12483657772))) (node (node (node (lf 647199) (lf 15033172047) (lf 647199) (lf 647199)) (lf 7449485359) (lf 122609976533143) (lf 3244351)) (node (lf 118209782210711) (lf 104465954168998) (lf 53332690051105) (lf 3342703)) (node (lf 12819095703) (lf 140200551833759) (lf 62129856897071) (lf 98966247473176)) (node (lf 99517413499043) (lf 1679437) (lf 3416479) (lf 12080144436)))) (node (node (node (node (lf 4630618117) (lf 15436529766) (lf 4630618117) (lf 4630618117)) (lf 26940786647049) (lf 663631) (lf 3358995)) (node (node (lf 5436088337) (lf 17047486560) (lf 5436088337) (lf 5436088337)) (lf 35737416605737) (lf 136903762026649) (lf 3195211)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 23891640388) (lf 3416479)) (node (lf 106113677910169) (lf 46734412161093) (lf 16175194289) (lf 10469531676))) (node (node (node (lf 40133852274697) (lf 12885450816) (lf 40133852274697) (lf 40133852274697)) (lf 102816082665643) (lf 114912724066449) (lf 3178785)) (node (lf 46730922074131) (lf 106114751783081) (lf 6241820749) (lf 3408215)) (node (lf 10478164982626875818004) (lf 106115557187757) (lf 132506789404841) (lf 1490951)) (node (lf 1335331) (lf 1035941177416278150) (lf 25502253148) (lf 109962437656616))) (node (node (node (lf 9887797112474236461060) (lf 16107044931) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130303739125901) (lf 120960776315076) (lf 3178801)) (node (lf 117110136348821) (lf 169328347742228) (lf 53332690001951) (lf 3391845)) (node (lf 4228128799) (lf 140200686117051) (lf 7584194637) (lf 15033491552)) (node (lf 24741763391493) (lf 8560262138234951729288) (lf 139654621561024) (lf 11543371820))) (node (node (node (lf 1302673) (lf 16644694136) (lf 1302673) (lf 1302673)) (lf 7449600047) (lf 118761685827734) (lf 3375425)) (node (lf 18143619768341) (lf 104465886920854) (lf 12986944728738600452128) (lf 3457393)) (node (lf 35736342749213) (lf 35738356162593) (lf 140203907735783) (lf 10201096216)) (node (lf 1368103) (lf 5436448781) (lf 3547567) (lf 116560312827956))))) (node (node (node (node (node (lf 155655) (lf 136351522422836) (lf 155655) (lf 155655)) (lf 100616656707747) (lf 6241755149) (lf 3326217)) (node (node (lf 1695903) (lf 131955623329876) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 123709622509769) (lf 3522881)) (node (lf 1261025489527685140) (lf 106115288719529) (lf 15101321437) (lf 3375481)) (node (lf 53328528777241) (lf 1441187619047604256) (lf 9372026984762365821102) (lf 123155503644696))) (node (node (node (lf 188423) (lf 1523779) (lf 188423) (lf 188423)) (lf 1333091880732491784) (lf 1695943) (lf 3408153)) (node (node (lf 11879456905) (lf 17047617648) (lf 11879456905) (lf 11879456905)) (lf 62125695672337) (lf 9150593986187843240136) (lf 3178833)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 195720318058532) (lf 3383707)) (node (lf 123705863938201) (lf 5704818693) (lf 3080313) (lf 123155772080156))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1053937981860438178) (lf 132506252353681) (lf 3227943)) (node (lf 29139004497941) (lf 106114751766673) (lf 123709890977949) (lf 3211615)) (node (lf 86322065875085) (lf 106115557138605) (lf 136905372803241) (lf 12886007872)) (node (lf 1351843) (lf 44535120453641) (lf 17114800353) (lf 123156577386536))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 8707709976289488486540) (lf 1761367) (lf 3375413)) (node (lf 1237015) (lf 846777897163456660) (lf 140202833862815) (lf 3359079)) (node (lf 6375858207) (lf 140200686117023) (lf 892973) (lf 16643981319)) (node (lf 29140078338053) (lf 1695949) (lf 3195139) (lf 126455380754476)))) (node (node (node (node (lf 1335431) (lf 1491011) (lf 1335431) (lf 1335431)) (lf 127005875298467) (lf 15906513101) (lf 3162383)) (node (node (lf 2214731789) (lf 126458199326806) (lf 2214731789) (lf 2214731789)) (lf 16040583343) (lf 119311441666201) (lf 3211591)) (node (lf 88520954929301) (lf 136901614297257) (lf 15101206689) (lf 3473785)) (node (lf 53328528744465) (lf 12953575601) (lf 62129722499121) (lf 17046896664))) (node (node (node (lf 1237127) (lf 14228602964) (lf 1237127) (lf 1237127)) (lf 6789194545579406164104) (lf 53331750395977) (lf 3522841)) (node (lf 14027202705) (lf 62126769446929) (lf 122060556427418) (lf 3375445)) (node (lf 120407194837147) (lf 855787295844155546) (lf 196819964190758) (lf 10470088732)) (node (lf 123705863905425) (lf 14228750533) (lf 3080313) (lf 17046929436))) (node (node (node (lf 110512261243017) (lf 136352327729216) (lf 110512261243017) (lf 110512261243017)) (lf 59926672416805) (lf 186923151433796) (lf 3408169)) (node (lf 46732801155093) (lf 132503030800529) (lf 123709890863261) (lf 3408225)) (node (lf 6936696433977169445004) (lf 864795044787617948) (lf 1117024664621465768) (lf 13422878792)) (node (lf 1351717) (lf 1477224663142154248) (lf 17114603713) (lf 17047027752))) (node (node (node (lf 385041) (lf 17047289928) (lf 385041) (lf 385041)) (lf 3288719403) (lf 1540282755446259734) (lf 3506485)) (node (lf 10256524826167014998022) (lf 103366241058964) (lf 9371950412022486253726) (lf 3244399)) (node (lf 10671579287) (lf 140200551866543) (lf 132507057627309) (lf 85772107743256)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 3293443) (lf 12215287860)))) (node (node (node (node (lf 4630585349) (lf 14228570196) (lf 4630585349) (lf 4630585349)) (lf 1384489) (lf 15906611405) (lf 3293455)) (node (node (lf 3288473609) (lf 126458870415456) (lf 3288473609) (lf 3288473609)) (lf 35737416622121) (lf 123709622493337) (lf 3457353)) (node (lf 101715094446217) (lf 136902151184565) (lf 1925283) (lf 3219847)) (node (lf 88521357631641) (lf 565315) (lf 1657386792661942320) (lf 12215091228))) (node (node (node (lf 22541666164741) (lf 16107651184) (lf 22541666164741) (lf 22541666164741)) (lf 8560118009301034123400) (lf 62128917192721) (lf 3440925)) (node (lf 1234000593027235859) (lf 97318524526761) (lf 53332555767837) (lf 3490133)) (node (lf 119859250970779) (lf 103366643761306) (lf 1071984270166769830) (lf 11543830572)) (node (lf 8265006124671624773776) (lf 98531217785703672605851654) (lf 136904835801273) (lf 12483625000))) (node (node (node (lf 900812294652502150) (lf 14362001475) (lf 900812294652502150) (lf 900812294652502150)) (lf 11068532857727317475340) (lf 1531274456545656852) (lf 3391789)) (node (lf 99516339658901) (lf 1482805) (lf 1008927827197264028) (lf 3514795)) (node (lf 8117414157133615890572) (lf 106115691405495) (lf 1925291) (lf 14362001415)) (node (lf 3020202019) (lf 128106595147913) (lf 16175079617) (lf 105564659515436))) (node (node (node (lf 647215) (lf 15435874383) (lf 647215) (lf 647215)) (lf 4228243499) (lf 122060287959238) (lf 3277119)) (node (lf 819742003801809030) (lf 104465954168982) (lf 53332689952801) (lf 3375473)) (node (lf 14966579351) (lf 9371810785588751483038) (lf 1648379043718479918) (lf 12215058456)) (node (lf 99517413531813) (lf 5436448837) (lf 3449251) (lf 109963242962996)))) (node (node (node (node (lf 4630683653) (lf 16107618416) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 647239) (lf 3227925)) (node (node (lf 5436219409) (lf 131956831289446) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 136904298930377) (lf 3244363)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 23891640356) (lf 3441021)) (node (lf 123705863954585) (lf 5167980613) (lf 16175177937) (lf 109961632350236))) (node (node (node (lf 40134926016521) (lf 109964048269376) (lf 40134926016521) (lf 40134926016521)) (lf 102815948431523) (lf 123709085556881) (lf 3277089)) (node (lf 29139004465171) (lf 132503030849705) (lf 6241820701) (lf 3473751)) (node (lf 10478164982626875817996) (lf 106115557187741) (lf 136904835915977) (lf 1491079)) (node (lf 2617548835) (lf 1035945575865442438) (lf 17114718399) (lf 11274936360))) (node (node (node (lf 9887797121270329483268) (lf 16643981379) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 103915460010125) (lf 990910679573102740) (lf 3211569)) (node (lf 98966516727957) (lf 169328347742228) (lf 1576312652513787934) (lf 3424613)) (node (lf 4228112411) (lf 106115691372719) (lf 7584194605) (lf 15435874311)) (node (lf 3020234789) (lf 8560262142083443769480) (lf 139654084690112) (lf 13892943916))) (node (node (node (lf 1433745) (lf 2080847) (lf 1433745) (lf 1433745)) (lf 11879702695) (lf 123709622509781) (lf 3408193)) (node (lf 18143619768329) (lf 106115288719541) (lf 1585320401457348640) (lf 3482023)) (node (lf 35736342749209) (lf 1441187619047604256) (lf 140203907735727) (lf 109961363914776)) (node (lf 25841275035683) (lf 6241755205) (lf 3178761) (lf 117659824472116))))) (node (node (node (node (node (lf 286727) (lf 17047126068) (lf 286727) (lf 286727)) (lf 100617059377319) (lf 7315496973) (lf 3178765)) (node (node (lf 927837191354318982) (lf 136353669906516) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 136904298930391) (lf 3547567)) (node (lf 1261021641035644936) (lf 106115288719513) (lf 15101321433) (lf 3408249)) (node (lf 35736342732817) (lf 175926222913568) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 319495) (lf 13423296584) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 1827023) (lf 3424537)) (node (node (lf 14026940553) (lf 17047683192) (lf 14026940553) (lf 14026940553)) (lf 35737416572945) (lf 9150593986187843141784) (lf 3211601)) (node (lf 1269787) (lf 9150449853405433495704) (lf 1892455) (lf 10200743943)) (node (lf 106113677893777) (lf 97926090784102505085681668) (lf 3080313) (lf 126454307012636))) (node (node (node (lf 92919001391241) (lf 123158187999296) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064422562) (lf 8855446076609906966728) (lf 3309863)) (node (lf 46731190542357) (lf 132504104607917) (lf 121510733455517) (lf 3277151)) (node (lf 121506572230805) (lf 106115557138589) (lf 132506789159081) (lf 548871)) (node (lf 11476983971) (lf 44535120437257) (lf 17114800321) (lf 126455112319016))) (node (node (node (lf 112161730035853) (lf 126457259802696) (lf 112161730035853) (lf 112161730035853)) (lf 8707709974640019669132) (lf 188022797295686) (lf 3391797)) (node (lf 17044108140563) (lf 103366442524836) (lf 140202699612375) (lf 3457383)) (node (lf 10805829787) (lf 105015911309487) (lf 7315497005) (lf 16644104312)) (node (lf 3557138469) (lf 1794253) (lf 3227907) (lf 131952938975276)))) (node (node (node (node (lf 1327238) (lf 13423263816) (lf 1327238) (lf 1327238)) (lf 127005875364007) (lf 14832738501) (lf 3211535)) (node (node (lf 3288473613) (lf 131955757547606) (lf 3288473613) (lf 3288473613)) (lf 8781505959783715651750) (lf 136903762043033) (lf 3375433)) (node (lf 84122774184073) (lf 136901614297241) (lf 8302034753247350751392) (lf 3506553)) (node (lf 53330676293657) (lf 12953559217) (lf 1657386792662171728) (lf 92369446043676))) (node (node (node (lf 1368199) (lf 14362820694) (lf 1368199) (lf 1368199)) (lf 8560118009301034123428) (lf 62128917192781) (lf 3195163)) (node (lf 7674638256168252833928) (lf 91880723694654925561987088) (lf 1810525) (lf 3391829)) (node (lf 120409073885339) (lf 104466222637226) (lf 196819494158374) (lf 11274616839)) (node (lf 123708011454617) (lf 1630279) (lf 16712016089) (lf 94569274638376))) (node (node (node (lf 756688309946753158) (lf 17047224384) (lf 756688309946753158) (lf 756688309946753158)) (lf 11068532859376786292772) (lf 186923151433748) (lf 3424553)) (node (lf 46732801187861) (lf 8855301943827497320616) (lf 121510330736797) (lf 3440993)) (node (lf 8117288054694580748428) (lf 864795044384964764) (lf 1080992019110232232) (lf 1105999)) (node (lf 29139809902627) (lf 1477224663142137864) (lf 16712081633) (lf 98967589650476))) (node (node (node (lf 647185) (lf 14227767375) (lf 647185) (lf 647185)) (lf 3288719399) (lf 122610110881943) (lf 3522869)) (node (lf 100615985504407) (lf 105015642742935) (lf 1843297) (lf 3285391)) (node (lf 12819095707) (lf 140200551866527) (lf 131957302051020) (lf 92369177608216)) (node (lf 95119098552483) (lf 1925339) (lf 3326211) (lf 12483723316)))) (node (node (node (node (lf 1409392645) (lf 14362787926) (lf 1409392645) (lf 1409392645)) (lf 22542605918217) (lf 14832738445) (lf 3326223)) (node (node (lf 5435957257) (lf 131956428636256) (lf 5435957257) (lf 5435957257)) (lf 62125695688745) (lf 136903762026697) (lf 3490121)) (node (lf 119307280490633) (lf 101716973658265) (lf 15705358498) (lf 3375485)) (node (lf 106113677910173) (lf 581699) (lf 1657386792527724592) (lf 12483526684))) (node (node (node (lf 40133852209157) (lf 16644522104) (lf 40133852209157) (lf 40133852209157)) (lf 8560118009301034107016) (lf 101553310987325458780586000) (lf 3490077)) (node (lf 1220629) (lf 106114751783085) (lf 6510321741) (lf 3539285)) (node (lf 1286173) (lf 104466155389082) (lf 136905372803303) (lf 12080021511)) (node (lf 8265006124671624741008) (lf 127008023060679) (lf 136904768684216) (lf 105564391079976))) (node (node (node (lf 1155085) (lf 15033172035) (lf 1155085) (lf 1155085)) (lf 11068532859376786243596) (lf 121510599237829) (lf 3440941)) (node (lf 117108525703317) (lf 20669964324) (lf 1008927826794610844) (lf 3539297)) (node (lf 1302559) (lf 106115691405487) (lf 1941613) (lf 14362402902)) (node (lf 3557072931) (lf 8560262142083443769540) (lf 139654621692128) (lf 11543273516))) (node (node (node (lf 9961593105864873607174) (lf 16107044943) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 999917878962077846) (lf 3326271)) (node (lf 963857191877664902) (lf 101167352037526) (lf 53332555735073) (lf 3408241)) (node (lf 14966841503) (lf 9371810785588483047582) (lf 1648378493358686254) (lf 12483493912)) (node (lf 94569275629730) (lf 6241787981) (lf 3482023) (lf 12080242740)))) (node (node (node (node (lf 4630814725) (lf 16644489336) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508196) (lf 778319) (lf 3211543)) (node (node (lf 82209907429036952849055752) (lf 136354877866086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695672361) (lf 123709622395033) (lf 3260747)) (node (lf 7969822190145161576596) (lf 136902151184553) (lf 195720318058532) (lf 3473789)) (node (lf 123708011454623) (lf 5704851525) (lf 16175145169) (lf 10469629980))) (node (node (node (lf 40134926082057) (lf 12885549120) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 132506252353737) (lf 3359011)) (node (lf 46731190509587) (lf 106114751766697) (lf 6241755165) (lf 3490135)) (node (lf 10478164982626875768844) (lf 103916399665325) (lf 136904835915945) (lf 1523719)) (node (lf 1306066984232058915) (lf 1646665) (lf 17114587327) (lf 13892911144))) (node (node (node (lf 9887797121271134789636) (lf 2080835) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 6936768500368374268044) (lf 120960776315028) (lf 3244337)) (node (lf 116558702772373) (lf 169328347742228) (lf 1576312102153994270) (lf 3457381)) (node (lf 6375596059) (lf 106115691372703) (lf 7584194637) (lf 15436144742)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 136355549806784) (lf 116559775957036))) (node (node (node (lf 1302663) (lf 2080975) (lf 1302663) (lf 1302663)) (lf 12819243183) (lf 119311441764553) (lf 3440961)) (node (lf 18143619751945) (lf 101717107974313) (lf 12986944728738600452128) (lf 3506545)) (node (lf 53328528793625) (lf 175926223028272) (lf 140203773485287) (lf 10201194520)) (node (lf 56628003282983) (lf 7315497029) (lf 3211529) (lf 123157382692916))))))
set_option maxRecDepth 524288 in
private def p2189392 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbdc17a828912fd296652b82ff1041295e3b5899894ab02dc0854a53886217d62d685f50e1129461a382e4949f03945004a4d8966113a523c033148d292e1cf851a94930d2c17346678cce0b6a325c6b90c95291e0fd8222948b1514521c559114924b649685969483081449d4a3f82560cb24c6c3b10a5d22f616282b7010d0abe15788bd00ed18b6316851a8dbf0614281462d931a1b7a313c70b0c4d17ee2fd862c947b0a8c4c8460f8c1e01da48ec91d021528ee06c82e89473036c174499b80ca099a328c99b0ca128de2f9867c8bef17dc3284a3580ee1a94389860c94671c142d54a3184120bca517c18913211b6e2ae85f38be61b6a516c5a5118a1472515c5ab12ae113a471c8e30449193e385864e94530c4417348e391c6193a513c4310a051a7634e83e2944b060c1c0491b92361aba511c9750c992886078847a943f0e7c2924a1d83f6087a50dc30d05e928662ae851c942f0aa41c34a15873e1142509c0f105e928461a882f2941f0614506c03f0215282e0788a0986160bd2361c20505e5076e0ed82248d3f1b0c2f5c3e30bd61a7a503c1fb0a5d28160328268940705b409a4a018b5a041438789ff8daa18aa1bec2f705e603941a8810506fa27f64718626922f067448b49fb81e20bda36dc6db0a3927e62d688c391860b5a4fbc42f086a1a661f1805b0d321c4c30349f5819a0b7a35cc7250d7127ce1aa833093e310542a883f093df12a409949ed86720b9a2f1c09b043e089413b80770c1a178c31d86a5032600fc21b49eb80ee0d4c30986ef0ce90af615e808693d3144c00749e781e211e24f2c5e30d320f8a4f1c7150bc9278615689df886a165a4eec3bd0a820ee20dcc331095617020d9c1b300f606e24edc09501260e124ecc217037a08024ebc3cb012e0f224eac0cd05b1237629088dd05ad0b760f08804851712cc16e428185160a0411a46b591e60e0a16ec6b505b9274e38e86b18e161ac235ac66d0bf317e435a84528a1b05a428649c1857e2702477c8ef05d9047624f811c93a308f419749cf938e021c09583690661271e11d89c6938708ec4e149cd84720cba4e5c32d032e08ec043469b8d360f8a4e4c33f0661271e1b3832e8c6f17e431b49c586da0dbc04349c38256021a4e0c1ef04590d6611e8334823b069408e435786ae0d62142c90f065d059e0b38331066a05ac14249bf856a021a4dcc9b905bd26f61b6832e9377081c1b382f09373232c31a49b78aca16ea4dac23d066522c62a488b09363151c4d849b386c60d9404349b1846a070411b49af8966140a4a1c9430dc926b611e826093570dac17a49a98a2a0fc2142c285010d269e29086df0bee19ac16f49a583e60bb2319c71b0c65268e4ac82de934307d44cfc2c3046d26761048232932b0b7c4ca8666933717dc3864999916a0baa4cbc3b708f525864b0870c932b17cc49748f591ea14924c9c6550e0d264633483868a1b14340da498f86c20bd24a2c235128a08da4c6c6fd0e3d262e24b85b6931308141164987840a003a1acc359010d261636f86fd0d65260e10282f0930309fc4bfc16b010d25f610282f68c7317ec31c497b8d5e1c6c37b48c5918a1b6a4bcc2bb010d25de37b89758e361b6a4b9c1f105cd148e2b2852292e317cc366850292df0c5c4b6c4a312d715242db4969894616da1d6c3dd07b610241d645f58a0617d43674967897204fa480c5f50e12169a342c3850cd32404342462f8e2a18ba32ac71b0ca9195e32b86688ec71d8c00749658e8a22d24b1c767001d195e385865691eb23d436d47398e72003a4b0c5f70dbe14824afc52112bb243436d495b895e116a4acc8c10cf91cd639a800e92af234438349558e8a003a4a9c74d11691b7638586dc92a31d04007494f86260c5c3db452384ae195c2fa86dd0a45253644088890b8a221a4a5c31b062e1f2a4a4c1710265103e20783aa928f071417349458382003a4a1c7250de925062b9893f80ee0f8c30787150d3524f61f784d492770bcc17b817301ed24e64698386926f0e6423049358996117a499c8f3070d1b4e36a86d29263126c2db492f8cfa0e1a496c8f10ded24ae25a818909f924a63858708924f14b4492c8e90e09248e0b680f4924304bc256491f83060e1a262c4cd098a0fc2337c5fb0cdd2476333891b8e36189248cc8f70cd9245e0d68086922b105c033491381b60bb2488c34105d9243e11e800e8be301dc2f88616921b17cc485c7070b4d242625c84fc920f076416b490580c202ba481c1e705ad084e0e38212920316ac2fd871091ff0e6422848fd83c20b5a47dc5650a3923e60c7838091ef17e435a424784d209940e1824691eb1c6c33e48f38cfa23c638d871891df07cc00748ed83122392475c6d911d31c9437248e7838a145a472c5ab07021c24471c70b0cfd17a600580770bca1c5430745e7801617a42f348e185ae237e28e88dd8cd6236e37e86de91b316ac46bc70711ab17cc33382d891a717ec34248d18e361aba467c3a3119b002c1f185e70e061a72465c5f50cd117be00585f10bdd23262d388c78e32231638d870691871c1c460c71b0ccd22fe03b82b1117b1834389865a917707d417348b986860cac13248b78352066404348b583e2003a459c53b041208d2458c3190b6d22be413882d115b0e7c22648ab8386003a454c2a306fd) (q (ReplayFast.packedGroup 6 0x17542b744d38716050c1a4830707262a5c030835d06aa038c0a8835f026a0fbc123855706c2168c2eb859d035e2a242694143828620221c7c1e10bb5050e1c7838b01c6050c40448b9873e0f22269c7b5104e07844da439187ce0fbc2b7438d816e23620a1c34906ae01840a888b90aae169c030890502850cb6054898084b70d0c552825b0722019412c83f1025e0cb212dc38d04b6134a1c5c823071613163a2838f098a202a482c707039a17ca12dc34304b5134e1a1839181c2055215cc2c90572021a1c7c34305090cae3a2827d838a003a12dc25b065d06be024890482870d0c0a8832b04bd038e54180e302861f540d786170f2106be0d785cd0fd506be26981af07220e3c22487d3155e0bcc19784d104fa071c1f48244835f06bc55646e589b211d20d7c4d3089206bc18386e507252ab655887708dcb0cf43e944d386c21faa0a1c14309a61b92079c0f305e92a9e20a841704c929e630b879689a7112455e84d294ef00b401782fa94eb138c2e04a71861629e2372c1430717185c3cc414b8e4a1b94295414381c6050c1c5814a88ef03c423b4a05810e27c6016802f05e1272e1b0876b1395273e4158a7487170d2448685cd10fe0e2c41c49cb90fe2a5a486c35510830d8441c44c586d6213a0fcc04d0249052e0a18841098a2a9c071884f06d6208a0a1c0e30296050c486802d005e07e43a0490d858a0adc2248aad010e2a5c4e789cb14ee24324e7c2c508922ab41a489ce8287052c0718143005a00bc4f889cb0ed60d8417c49f1805e00b40fcc35505f5050e0a583490892038c0a181f913960e4c0d7890c93970c1c486cab10eed199e3578a4c8c7715ec29a41f9869211245568a97034e018446c89f9016e07340a6826904be12a44f8414388920d241aa8aaf05aa050c1c983050692134420b841504ca28140e181f88bb7243433343258686273a0a5c14b0b46176a0a5c74501c6208c1a1836b0509038e54180e30fa10526099833081c7052c071880b101e202408e833b10261cf431d8813098a08fc0a4832504be155c0e689b58b5a231450f46ef86b60cba31dc2c5056e0cec043835713690c96262823f04ca05261a1814882972a0c19287d08287069c0a58142864b0c94404440b881601da192c80b064a1cf422482c5056e134c1a48aad0c762ad2192c5a90e0e1c6c357880b0dde0c943ad8729121f033452643258892134c1a489cb0b460b5431d8143034e01841c98a7106491bbe405873d0892134c1a481af0c762acc557806109a21054007823d04c918ee2248aad0dde0d5a205c60d0e2618ea1c6c343121e0982071ca831016102c55d87d101c6047630b879481c704740718808823b173443f40e381c60adc162838d069203e455a81370239038e0718abd8b9a185c3d640e381c626ca08ec11d098a051c11f83329367173441c40e381c60d242e6887f07172a8c26240e38c2e03e407189cb0239038e16a844901c6204c4d983571071038e24f81af0882012405780610716038a205c40b15771dd4558c0cd11b11bbe22484d3069201f40d382c500c2272c0a684a909a20fa420a88b9048d102e54187d10892202c55684d306922ac420586ef056e1cf44048ab5810e26d609589b48ddf1cf44058449035e2ac4269834908162ad2309c6ef0c252ac6205873d1561102e22484d3069206bc162804900c202bc20584d1095205344e5cabb0b51270e2e588208287134c1a48aad1386050c4e54abb8e0e1c6c35784af157302dc2274ab78b9620e255ac8091567134c4e18147136b26d400749c3955e270c20a84d09563112455683571011270e55684d3155e134420b814d13860992557c4a906612ab61f283eb09a124162218904823b00b4015872d023a1ca2555c03307b92aa648c85a8954f208c552c343154708fc1974aa18ab22a2a0a4c14906692a7e28c82d6953b1d7c0074a9b8b522a661cf8918922b245454441af834606bc26940e381c6049254bc35f06ba021a54ac02f006214d2549c4e308e925e616589789523261c1794a8f86e20dcc0434a8d81e2048a545c8c90b752a2602380ae950f0dcc53b4a8583ce1472541c1e713f12a0638d86af089929fe17a8a7d805a003a53dc4310b2d135e019822089a7135c1f384d294f30bcc103808714ef03bc17a4a758e82021a539c553048929c60078a6f83de08f412f4a6d859a012c11a4a6b80c206840aa45e18e261784005468b8e061a2a384c7090e161be24b8c0e508d51806381860092af128c2a4804d07bd24664ab844c8e330ec41e484670d721a3a115c9710e3105ae16c80539232113a027c04f02d605a4051876b0456014a50dc8d30701185e06788d882330c44172404f82ae020c0bc876910be21f43b5887f0232229c027804d032a245c0cd87cd0f5a226c42784b90b52264438482a7052a1c2c03b871d0d9e185c2dd85030cf20fe4351c6a307c5013e051876b009e05ac0b4822a82330464427819b143504660b58169023208ae11588208233028c3b58119009d29a619f82ec82330de4041876b10fe128c48b811914cf16dc532c5430bb9298e18182f49447288c28e4a5d83c2089250dc16b02d2297450d882094bb028c52e4a61861a2082315c62b0daa1c3c2d44a5f8c561b5433682d8845708ac17a4a5d8ed6013a115c22b05f5296e21983cc92ff) (ReplayFast.packedGroup 6 0x12545494933926616ea5adc3470f2d2d6646d871f0b752cce2ac81e113ea19ac46088cb0c2219f438e8b3296af15642dd4b3b96762aea5aac5710a552d4e18181090216039405b82f7169607ec0e6821c96a315944f74b4f83e61b225a6c79306921f3a5a5c30305d528d620d874b1469247e154891e9283165c2c88435085e25025a4c1f312a92d1e0f98762968b09d41294b438aca1f4a467cb07119d2d0619382e482b305640b184fc967f09e4139821e967b07342904b3583c20b7a58bc82d162e2cd455b8834966b15642d6870711e216ec41c84b30b9a20c258bcb3510461ddc58b882c96730a6c58a4b178b5a1c444698b2b0e1e1b4c41488250ab2158c41a8b39123220e42e4863f10621a9c0c78b1714552cee0f98950966b20b42d6870711e22cd441a85bb167320e42598b378b9220c259ac8230eee16b438686110e0e23c438888d31052209439f8b338552164459585bb070e0dfc25d817d04f624fa598c3a503c61482597c76910be24fa596c76110b624fa595c2a71653062c1c34b278fd60d2c3d648bd872603cc45e469f8d3e1302592c347068a1e42591c41b083e13e2590c3950899086610c81be963f1f6c39987d7127d23fe05b88fe963b0ab44c841db806a076a58dc18b0bc52c6601a81e304492c5e1d1839f08962baa58ac18f070d1b6e2d686db0e0d2c4e17e836105e52c462c8859704f228d651a8436961f0aa41bf4b0d83c227d2585c18f13212c2614f82a90fa92c1e0e8851c960b0bf41734b0382fe2c060b08a0095ff06ec4a84afd8072062c0854afb826e037a57cc1c105e52bde0c4838095eb169c38888d306fd2bce10f801304452bc6012802302112bbe0e682ec95db0bf41744aeb8872140a574c41b08421652573c9ff0d060e02572c2a90d090a5e14b827704f6087c28c859095c7106c20f850085570aa44c8409f80720aac21a809e95c314841d1863e8f7f1efc1f84adf83d6148256ec49d15692b6e0fd82f288330e6420c42d1810601ec1684ad983f6039417b447188e20bda56bc0e505f52b560f0851c95a707644ca46a5887227943524ad192ea1a423fcc7f907e1041e1128223039a07ec17582f7016e03940834acf83f62b3617982f702e603da2a7c5270a9d2b2e0c781830f490df610f81fb06f92b2635c86228db7077436d4ac785ee0a24562c1c104212b0e1068950958325dc2c84abf818e12d42274abd860616da55dc30305cd12c625886a2956b14f42db4ab383f60882557c39f0a412ab6215859694f300e40c6810a89eb13d42cb4a73807e089214ec5710b21016614e805904ad287e2ae8a1e94db07cc1734a3f8bda18a250cc42f127d28160e682e693ef0a6c1bf49ef83ba14724f1c29f0b2d27760ee8a1893b30a8c2cb49b593fa042a4c0c1dd0449248e25c81890275241614c893e9083199c34385e88eaf16fc287475385820ad4502474d83de081417b82f301de0d9c0438047058208b23a4c2bf063a0e4a396c36b066d1ca60248443015d1c9620a841108c51c6e095836906650b161b5832e856f0cec15b82c50e251c562ac87c88e270d5c51f80868e1716ec25f869c8e0712a419a46fd83c21e3a37dc23d0d551b9e2f385630d391b56132856b07e1176e0ad85da810b01fc04246c98eb6003a35fc729001d1abe39e800e8d571d4c00746a18eae003a34dc72d001d1a5e3b5800e8d2b1cc400746938e9a003a212c42513b91a1e3a7800e8cf3008400746778062003a333c749001d084e0178212877b10941de43b9884a0ee21ddc42507750ed620e83b4876710741d943b5872e0ed21d9c3970765198e33c86768cb319e433146498cf21922318c6790c61182e33c860a8c0b19e430243e38d920f8a03bc6c900ed002e364800a8ca71b2435546038d92180a322c7030c89190638186408c3b1c0c30e463f8e2a1a6a1afc71506bd182638a86088bcb1c4c2f2461f8d0e194a30dc6870cb118663858692813f1b5404f46158daa1afa309c6d50d2d184637e86fa8c1b1bf437345ed8dfa1a520dfc725037d02d639280b487c71a841f141bf8c7e06fa05ac61b0169027e30c809e80ef185403b45e58c1a01da2f1c61100ed002e2f6800a8bb7106c2f14167883627da042c08502cd16762a38a6c8b0b008c4ec450d81561432100c027040103b601280ec8407009c1014575884215d221cc41b087115de210857689bf107c26f44dd883e13721d3c395074d011601180448087008c0214041804601021dac02907690ece01483b2886f106c21b444786d61702028c02b00a1108e211844681ef00b407b40f5805a03d2109c2830425084601782108b0710a42c1458188521602276c4290b0913ae21384ec89a7109c2754055805601521c7c28714e50e2e0a389ee823b00b449140e381c6047453c435d8e361abc227411d8c2e0e2c08e80e30b5a1db438380cd0e361eb42e686670f4904761c5833b023a0c1c1aa839284b7184c03b41438016278c30f411d823a038e071882b01c6109c214814307160d542e0887e81c7038c0a1835d0716096c3bb87b5019a0e3a12dc349060a21041c940e382860d741c580e308920b541aa825a8287204c0a1435f8bca002a1aec38b06920d74409830707260d8443f435d87160d240718143060e0e4c1aa835d06be2a5c0308151026a0f9c1f7824709a6))) (q (q (ReplayFast.packedGroup 6 0x65c0434bff88fe11d204bc095012e165a5fec05f0b5a20da096c12d09592fee2d5870717f325d45a8422b845616ea5fbc4810b6d1b1e36384de97eb23445264bf38d8a137204fc4af013d2fc62ac893297df0e645f6c5590a352fae0c78be9896613f25f3c48101e92f960e888cc97c725d428d4ac18ab22b025f0c559149524d606d893480bf017c4044bdf8c2216425eec54912d30c8c4b44ad18a362b441e44bdb8ab22f661cf84b317af18b42dd4a4983ea29225eac53f0b6d2f4e25b8bcf8abe16ea5cec1e1073e23725c9c2a7173913e65c984f8979b136c49f4bcb8c1a1aca5e4c29f1259247648e82de9777183c1af8bb181720b6245cc8d30c3e22e2511c55903c2288c52e4b958cfa2d4e4ba8ad58ab22b52496c92d0b752bfe2b085ba958712cc02949af84ee0dfa4b5c66f05b1014e066805313a922e61118b2b070e0dfc13b817d13d522be4748a0705ed16c60f088dc8b1b078410f405f80be2ec4418405f92d6017c4d7409f8732118a02fc58d096620b45e78aff097222bc3bb818f0b6207ec45c873f104a20a45ca867f0d021a0c313864f0c3218444f2860717762f2426d84f1158624fc5e587b50072027c10e8b53002e1fbc0ec805e97970c341048bd11066209c01d894095872b0c2b9859497932e5434186d3179e163457f80b7096620b425788af0eee063c5d48827092e117a5ddc5b105522f2a5cac58d096620b44578777031e16c445c873f10520e1c15482ad0f6a2eec186820917a220cc41383b1172916364578777031e2f3c45c873f104a20a45e488350b1a1b2c36b86b911a60e1c1568905177603ac234458d979a16ec5e48835115e1ddc0c788b90e7e20a428184fd086a16242c68bbb0d022ede3088bb6979b2f2441a88af0eee063c391872111a61b4c1c382ad17992f3e4578777096e2f2441a855f085e16ec39086d30a0620e40c785c710452bfe57f8bcf0f692f462a4898a97770e045dd8386979f2e9c2d84bcd979220d445c88af0eee1cfc414818f07020e1c27e8bbb85322ee257fc8b9115e1ddc41c85c30b8e20d441182a9031e0e1c33f86270216041401a80e915fd2ede2ac859095ff1cfc412882915fe23322d8c9af115e1ddc5dd8309104616c42d98bb6972b10c45ca4bcb974e1ed2561cac310652f160c28908977722bc45c84650e8224ea5d5c53f0a6922e645c89af979220d245cc82f117225ae5d588228917122c4b548b9917222bc3bb8559176220c40c78bb70916120441389af10592ede0c785b7157a0c343f787b5175f0aa40f08387172319f459dc8c105ad22e645787770b5e20e42e28831031e22e44198b3b0f6a0aa41c3867d0d0225d430885590b2224cc4f08573096e2eba59dc7410a92209c1dd8559167620b423a84d917521b344ba88f10a3616ec1cc895a967715644d7c431149626bc36986e0915f2ec441888af093620b425984a31072170c41a8b3b0e3a2d5a5bfc3b10ae62e4259dc4b3167503b605880ec96771ac45bf494187620f32457c831061e1d042db88af01e22eac41188b9128220d42a18bba92830c3c4578bab0b0e2f142ee48b98a6e14f429f8835104e1ed42188559117122be18785b7106222bc41985370a7a14fc41a88270f6a10c42ac88390b8e208c45cc2a91172165a457c82f179220d418785b7106220e42e38823115e209c2a487b50ab2250445cc6f712ea23c428e8b510b7607843e984b90fde1e5c1a58b3a915f0efc21883b1176e20b445788b8976f0ec42188839061e20ac3a0873f104a20a42ac8bb7095e12dc25c86a30f2e035c22e83990e322e8426c84db0ae215cc2e085f101122a3a5dbc5bb0e2e1c7439086b90c321b4c23583cd0a0603940198bb69793170c41c4bc78a6e16da5e2c0f108f216fc17a4bc3831e285a5e0c31b12d12efe5a581cd177b2d6428e4bbb877611ea5dcc4db13d52ede0bc8122976b03641754bb387b20e6428d4bb18b8a20e24a0c2a90b2215cc2cb89e1085e2ebc36c86dd0d7225025d7c73f1052146c5a8851d0fa6073400f81e10fde2d2c55d80b706961e5c0c484b90b761c8c469863916c20e0a4a0c5970e7e2094414867f0e3a16ec27884f708d225040b08382975b0d1458248af905a12cc45786909757171c41c4ba98862140207ac47b08ea05d407a4ba7840a25425d2c5e50c0e016a5d1c2ad070d2e861e4852b11d21a3a5cfcb79079124e649c86d6973b06441c34b9b839a2aea5ccc033052208b250cc43514312e5e13a89ea972b14045c9c6cb0d72119a52fc0c514be04125c8c9430b292e3e2188594971b15742c84b8b92ea292a5c4c18f0709250e4a1852a970f1aec35e89750bda183429083cb042e14ba457c8d1115d2e160f08520930b26142264b8383ce0b7a50ec5f714392e06371861f14e5246e0c1844f123604125bfc449115d2df61d8882e959311a4564810496f70bfc5204b798bda1b425bbc2a914e52dd65b78386881f103c22f4b7387ce0eaa5b8c8e90a5d238e471838696df18443404b6d890211d24dac31916cd004e0648995070e004c4da4b6985062da25b5c1eb05b52da60e38244857b0b3415e4ac19582146a5b3c1f5067e0b9a5b2c8c113a92d8e306868096c304ec09f815d00ba18243074ac7958e298a061c0350186042a5afc30105ed17a607580e90bd12d7606c8a689527) (ReplayFast.packedGroup 6 0x265264bc48f09460ee264ac7e90b8a1faa649c7690b8a1d62648c84f0b8a211a647c821191b171440c4c8b900e17143ff4c89914e22642e488a2807b00f452d493d87d224f2643c343025e0d62539c0bb089d19462d6865114e5320664082e6990b15a434e4c8380ee1bc2640c1c50d5d31fe097833098fb158c25b85ba8df71bec197498b81aa30d20efc5431315073e0ef81cf0bcd31ee4ae89ee8817102c0c94c5b89b2111a5bdc34306612c4625a80cf02d52ba60138ae89237031c48d4a3f807628fa3a6c00d16f50b4e006874c859f0b3c03e82d2920b0ab44824ae995d22c4246bcae311ad2a4e29d8a9298330e5462d4bb9883e2ee250cc41b14312f3620f8bcc8bd300942f448418cf221020b6c30502d91a261ca8688965f21f45974b2d90ee2cb23a6c30b0e991c4e19e871292ff31444bf404f8146013a520c00d14812f561868bd485030c341404b4d86463062042c07b01092c965928b4c90f7036c35547dd8fba0fc2415c82b07e1109643d83f0806300c421243bd80620ef21ddc031077520de02f883698f3071c108491b897a246a5e5c3b1073e14bc5e5845091ef0ec41cf85210db21b8435c861311ee11ac1e5845101ca00cc05b812098ef187c10f4a3f886606341e68a3f0211013e02781b498eb10c41e44c7383e61a5a56fc3a115bd31c643f83f098df25cc34b446f88e611bc1ec4c6d840a258a372c6e50a0131ae016803108f50ee601883b898d30d541794c67840e0d9c1794c65841214d42cd822e98c723c42dd4c6187d20eaa028c0a500a1317e0f88a9c98bb10cc0c8850298b70e741d088cc80a301441194c5985ee05cc1794c578aca2f8a62ac34100bd314e4c382f68c2b18543704c4f8862313a4a1c9430b1d08ae25c818904552f5e230845f073212bc5eb440f881e1182628c02d005e0bda627c185097208aa626c20706e20bca625c1cd05d5312629786e9188f18542354c45952a0bd2621c6c30e71281e4748a069837306c17b4c2785e6261e017898682db0d5419e82f505e6081c61382cb010e05b44f949d393a62932620c0b705d530fe0f886be987b25cc3644c3b92ee147261cc2e7186f07c439a4c3586820ba2619c1f10d2d30c60f886ae985f07c43b14c2d83e21b22615c84305461f7a576c34715d930a642482a30fc913b661084ed0dc1309e19e8c010725307e60f884f0b86212a612c6590d45308e1c9828f180130862ac851c983f171c2e888a4983b0d2c1724c1b840a1ce260cc549182f013411b4c15809608da609c18f14192a560b680f6841b083417b493b8dba1472276c8f7089d11c625e844e814b08bc05282328503082414082f30a7e16dc238828d851a082429f84ed1826166c11a4471841214fc5d58a950772128c49d42818a7e16dc2388209182608d4140859b041213b628882f30b7a13b2238c20908e22eaa609c02b13d12a5e1a5891285f3078405c82da85770c7416582bb152e021c07782f8956f03c4241847a91871574542474183ce2382005c741106212e400588350ab2230c2dd400b80162adc4114c0f89b224224d9c0c511b1230e38e892917f91d4e10f86510b551a262f08689074d1d0600589b31045002e005882d00be185c41b400b8016230c0e681e10f6a1d0441985410ea61ddc0268809133b0c2c4ce4753818a1d4c581c8d50cf91d4e46181e10f6a1d04419805f106e060c1c0838705220d44062800b0a820734404820905f608c407280330c5604023a0c8c303ce1f4c0f087b503d6075c0e6800b00be20dc39f882510522c0c41885a70e2219bc3a987410eee2e9e06282d88ea7169c38888d3181e0dfa3a0c04d092220ac3a0835110120c2c5d3822d056a1d4c48b8c109607017c41b88c303c21ed40f581d7039a002c39f8825105206242d587050e221c3c47488d30cde17ec3698381070e2c0c3bb804d03120e1c148838104e21cfc4148c1518262024185822d03f614b42a388350b1627ac0b28500982b013414882ad106a151c609c23706162022581c27103120314581810b012a2eea608c30b01de048a5bec12502d20482549c30b041208d4092812102d20af24d3c45f08b602dc1cc89a691af09c428184fd013a05942f1400b8016230e4618bfc8017017c41b88270e8207840eb88d70a4e0eec30b882d0016017c41b8a2f10621cfc41485ab0e0a1c4447488d313220dfc0bd8183030e1ddc24a8809144220bc1d8852b0a5e09ec10086450bc5002e02f88370b561c1c02f88370c2e20b40f581d70e7e20942d5870f0c26235405b80bd018a002c1af87770cc2191c549809d012a0f3c1e68399076220bc24184609527017c41b85ab0e0a23a4606870f0da6185c41681eb03ae078439f88251052183c602817b181e059441c8ba9040220c42978a9316f9303e2d387050e2223a4469866f070205ec0c38c0d0bc630242f34c0d84e609bc29648d783c21ed40f581d7039a1cfc4128829106630341488bfd0e22234c46b80bd018a0d7c3bb8c0f070205ec0c3860f053220d429d880904120c2c1174c0f90661ed41a88c0e91af235c5fe4c0f981e1dda606c05f106e07843da8c0d03061ddc2d3871111a60dfc1a88c0f9012082418582f2981b017c4c888369817075c0f5835f181302f416c4c0583c23012603c1d70bcd30160f382b0980707842924c01834e)) (q (ReplayFast.packedGroup 6 0x1772687c97312c5343618580f112fa2a72020c3cb13ae0102685c677156d342613d89ea9a0f274435f41af835e0c921cdc1cf07361a72682c8371a0734043f4447388e61702680cc010f5514ce078847b0a660bda0cdc1ab0336021a556c0490249255e0e6851b169a0e641488aad12ad33fe2e187c899fb170c2e2889699f701e400748b3857a22ca67cc30b19f106be16481a1035d29ae1a18a6a99f331445478a7099ef01341d6420f98a22a3c17982f5041e03bc0434cf3809233ca67ac049010d33ce0d0812499e3134c2e04b8f85522e3a677c0f108f62bb4676c53f0a920eea146c535051a0bca675c8490a262552535ca6b064933a62e4881c8c7714ec31d4ce78d862a725cacb95112933960b289ea82db0c140b6802f18d133662638cd899c70dac17d4ce187ae337e1d483f099bb081c0434cdb8ab228b25a9c5ad16a61c1a66cc4cf07e1335e262882299ab31ac0074cd381ca0422668c86d0a921f32667c5d3192133360b08108898b13143ea4ccb816e0412664c3510701174e2e985c71135331e0fd835105e13316561888899871b9c41b4cc1952a0cc265fc2a3162932f61cc87009977079c0f087ae997302dc5eb4cb7822a1aba65ac1150d29298653087cc856f1a5c08ac2b70229038615b80e092f30adc4bc42bb856e0aea0b6c2b702d92a4e15b8a92857b0adc15e48bd856e22f2169c2b705a50fc615b83f0951f0adc54749c5856e2712538c2b714e10ae615b82b892ff0adc4bf4917856e245a192c2b706490d5e15b8356810f0adc04348b7856e22da657c2b7022a003a656c8a11953144c34b4ca589560cc2650ca77001d1b9e15b87ad022a1a5a056c1d70dcd029e05380ad0469327e1868bd0990f14fc29e87ba984720dc600c2b7022a258a5d1c5130ec52e5628986c8972313f41fb8500971314fc191893095db0c342db4ac583222e8a2f7c0b9019217ba071c2bf01c52a66026840e94df0ec42334a51869626a2521c55f097e16ea51ac313147526fe06c871293530354389495d839e1a7249cc1c503ed244629e8ac490ff10c449c850290570354528481386020baa3abc1d905bd1c6e2b28a2c8e270c0417446d583860bb22f8c0db122116060c885f0885312cc54c442783ea0462206c1dd043d0fb606d8aec87d7035457643e584220bea15bc87f07d60fb421383e508520adc4154377854224fa196c18313210b460c788e4856f111c409428f85360764127427f92ba230a132c4b31265085e18c8972822b144c07040e782c20412070c343001a08f465089a901ce1c6c08a89bf01c1051e44288030f122b0c44b4115857215b413240e18686328411e80e70e3609fc16289a907d200342c080e1022a07cc55d85d8822b051c5218114828f32d43e68b95195d04563e68115195a2292070c35501c10456654884a81cf0d0c11e80e70dde2082070c23d0686328400682b704be07cc0e089a904ca1034553814718460a3c3898c01015e055408a80e081cf26a41a1800d047a328464f8217065a039c0f7827f04ce04ac53740e781ce1eca10bc23d1949039e07386d51039039e10a89a907e6051c1a1800d047a32840dd8587172207cc12f826705220b442ab8415081a29a4173832f066a02dc0a080d506ee2714193808910160d44073851d0dc61b74469861f0df20e1410f877517122ddc0be8ae881cf206c0f183510eea204439d8815101a1d5c10b81ff190e17bc2f880e702fa0e144fe81008eaf28d44688975149a292c40c8757101d28d61a8867d0c9a1bdc1c28b89044616442cb817d103200fc2b987571469321e40688110d452e465c881e10fd92e461a189d10fda0d444058b91161d26a664389a8995f0d0c0e6825f056e07843f84cab83c220023abc49d0ead328e1848c6894df10540a849bf86a227420a1c14301d9051e1a1814713a109fe0068a6f058226fa0a3cca1068608f4652827f0686003411e8ca1028e326c14882b70daa07141338557196e32ba13fcca10686003453782c104fe328c6554cb7996e0b743e54cb786a232dc57a87b6996f0784403836b0fd932d63e481e1100532ce2ac88a2995f0d44657836b103e1ecc405881d196316ac38888d3161d32be51688a6995b28dc5874ca9909e2e565ca8806933725d46104147828e125c4cd470187be0f6429e83bc828f1c042498146972b2e5458747018e02126c0a34ca790060aa43d846d5847a0d0c197833502de32840068c8705721b52380c3430e022742609c7c50552225a380c343194208f438081c504cd1c06653800d195605bc13f8087058208f415b829106a2321c1a18701058a213c6098515016e1c941f84c1391360dfc33f862710da1f34609878c8e0300342ab8ca7195605bc15c827f010e0b0411e82b705220d4465480b70e0232b440c47018e02211a656c37f0cfe1a043138611195a29ec4074cad8f921e2460988688e031c0440e4cab847a0d0c19a4ca9801a329c1968ca1190e0d0c0aa84cf13511c0640784310b2e1c04469837f1015329e650823d068632960e2825e9943321c6504ca382de021a650c06513511b56132856d0da9326e0f98a969337321c0a38c9b13510dde13f82b706ed051e11e8343081e266c22d81470669266e11e8343075610440e2899a993f0d0c4e84c9d8ab2149264dc3a9099e116a64cc0c50306) (ReplayFast.packedGroup 6 0x319208dc53301da213c45385a90e0e234438888d30c2e1eb408d80b7142a34b4436411b8226213c453830b0ed62a4c09288a502f206844f38a3d0fd503b644d88a70b521c3c309870711a21c1435c86170f5a14cc185876b10fa1da408980f9114219dc449811b0066013443683b108ce11ac1e684db01ca13c4219844f016e03b408f8621141209ac12d411b822614cc453884f0c2e1eb433b8893114216a4388866f023602dc34b883905a62e0c3f5411b8b521c1c4ba871111a61c1435c830b0ed6046c0928b7d01ca05e40d0846b010e0ec4103886d13ce1fac56c8235052226424f3c76b064a20e2299c8a71136213c3b481130f9a16a4388870f11a61b4c6a7880713ce14cc4498a510f5a0624593892a94a316a438384b311e229444db87ea93cf226c3e685a90e1e1b4c3b48d510f5a062449584d913ce224c6918a2f179623926a8c7cd11420c0444d85a90e1e1b4c38388f10e22187c46987050d7221f442f876901aa028c44983bd09662aa41cc8d51006629443f5829b06fe088c13b8d351a4616ec0c08569127d3546090812501ca05e42358503076210ac1ec886c9a9f229c3e685a90e2219bc48386171a9b34843d64d479a8e2af245ac30b07970f2c0268d428797036409082eb005a22d20a1c3b101f20e7c47b83cb03ae07ac34786910d722344235846708a2058c0588142933f15144cf4d4b840a26c26a4c9311a8f15142ee4d458a8a3512685c30b01e225f46854a118e22234c5084945809a25126a2c2bd046925162a382bd1289249649285a48cef0c2c0788a2112fa19da6a1c0d9081d32f62158cbc978f2f1c2ee4a65861e16dc5108a65077535061a889f68a670c042994d2f82c211a2695c1d9134627da691c2a703222642604c7e501c3038454e4a4d9a5e200235ecc091a55028e0788121023e028c4bf439b813a14021bacb910d39044e654839b113622846a1889306ea128c43683b1093622241858d2301ca044c23586bb0d7a25d42f6860d18ea0e7c4c6852103f6293263ac545114a0e7c63a4d23861635021bacca90736350c450889b0616229c1ba88071a8a12644448d47016e035469187ac9a8f0e6c1ba880714af0c2c52b4d45914e224c43e885f10da12941d880d905d607340fa87eb0b4a1c1438388e912ea263429585210a3a09e41ce855d199318fc63cc6eb0ae90dd6427889b114e32a41cd8d43112622841ba8889093221b44dd88a70b521c1435c88a11112126443683b112e126ee2d4870507621c4446988e9061626ec3d6818918f20e024ddc8890ed626ec41c41bd837a14ba1bac8a70b521c44469839b1a860c2c2248617094a1eb41ba81111a812b662a388c3114926c60f7822d056a0b040434375909e013408d80ef06161a5c361835106ea1fac454837f114a0a444d84375840a0c2c0f782d3045a0ad41ba411b86162b6408d8179032a33245034d43861603c46a0c97d0d2d34fe103822c9a7b0b4c3644a0995b22822691c4b51455337648086ce998f07c43554c79998e14ba504c195010d26ee18580d715b226ec5048369010d314e234882e95b3011c0d0811a949b07341194a0793e23374178467b81e20c2c629439b99520e6c44d88a10cf6123c251849b112621b444483b109662b6405b8111149a2d7c50386ac8cf732a445087cd109e226c3b4839b0602229c2d687110e1e234c30986d30cf622242418499112621b41d8803d13b61eb40c48a2f12120e045e5c2951771276e4c588388cf732a43e688a7109e226c2d6870f0da61c1c468871111a61da41cd84490cf6224c25283bf0966293455480b7003a276c3d6818912122c9e472838704e20a9c5dc49db8f9a16b438388f10e22187c469887d10be0c0407c85bb07fe20e44f283410a6217f41728d1706a2276c021467b99521f34427889b0b5a1c44469839b060203c433d82f506a223941bf818905362c9a5c3c1fb17952b665a581cd073e26164c2852092bb07045af467b860203c45af82f5051208440e082e68737213c44d839b100d192e1cf8b8687370e6c65488a711420c3c24784a30936224c436888907622c443d688370f9a192c69e87ea8c970a6c0ec867b13ee0d4417a82f301ca07ec235864b043d19ee33d867f0d72193c2358ad9043d14c619782f305070a0c63c439b909e226c40387cd0b521c3c309871111a61c1447486b9195203e41cd895d0ed221f445088931112126443683b108ce11ac01e84db1a46188412d829503fe0dfc13d853092bb16a438388f10e0a1ae43aa885f10fa12cc46a8aa90b7603044fc83ff12b90e6e2418889091a16a4383876910be21f443684b311aa2464060839b13f134f607086969a77024c2054d379a7234da67ac3b10f3900ae0158cf49a730bec0e3832e9a6f0bec1978283042134d614d83869a6703942344d31896a033c2274a3388d21ae45194d2f8a261ce2508ca11070134b61858209009a150411a829114220dfa695c1cf05ad34a605e88d8966b033c59a4d278fc6349608a86c89a4703b446c4d218ed620e465787ea9a3f20b468f87de8eab0094014846b0ea9347e08a86aa992f344c17548ad8e3a1ac4456428d8616082464b853f0519347640387cd10da2e744444d1b8a222da2569c29b15a534660d0897e9a2f0734112829b1a2b31cc3f54d1383e2258a688cabd0a6e)))) (q (q (ReplayFast.packedGroup 6 0x14aa0a4cb6907de05226a7c6c312a127364e6824e9a971ed41a0878e9a9303541754d4783821cd234ac695186f07d461b46958d2a1eba696c0ed0fd10dde14983769a3b29443e24d1986062aec1798d1383821b22688c3030f65343e36187349a170cfc5b382e70d2b07cc34a4cf391ee1ea2333c7d70f3604543334ba181962e82677c1150d7d33263ab8792997b0d041724c3d85fe30f265acc59057a08b2654c303157631444554c998fa231d665b87948a4b14943c74c73842e26d439a4c65986a1f2a5d2c011174930d617f8d0e93030a6c4c04c1d86320ba2605c67d06fd2f2e18182e8978f2b0c3bc4baf84ee14b25d0c0350215183630686289733161c2ee4b838d160e9a59fc1e719312c9e2a48aec95e734943d24ad982162e641c2440387fa100a01ec03d10412ad624d845e952731cc1734a6781aa307252eca5d0fd50ade15b87ea94cb0c5c6374a5d93a21a5a52bc4bd0f49294610b86c887970c5c1e54a218c1e302c16b4a19842e1aba508c80313b3157421889d894131e7424587a293cf027428149bb9a260b9208bc11705d526b60e982d6930b19a44fb4335930a1f520b7c32f02de0cd24c4c1c50d2926164e8895492c3286c36b416f82de04ca4a2c1f30d3523de3f388e3822a1d8a46bc53d178122d63e78757822a1ce233bc0d506360ba2325c0d5063630d2310c1f31359161615083848b03088c57980428a672d243ea452983021602292ccb50f5d14361d18aa90807100c292440b8136102a1cdc0990735044e65b87d081db07cc4b1404f8b560e7c4b0403d81da00f41858d49007a0c2c427889b114e14343d68189009e082450885a8809f213c08980ed007a22d4403850d0f5a226c0c488a70616013c0268d0b077a16a44c887110e0e0a4433789750a5202dc16f8697039a2622294c04d116a201c185876b024a2df40da80ab07ba2b643f58d4b0d2d013e450886d07762adc44985a50e0a1ae41d88449009d1436427811301da00f44538ca901ae226c18584490ed6228433b88930a1a21b40268cf3024a2df40438179128a081c4c888a505220a8c11687eb03de1a5a286c5a90e0a1ae41d8804f92e226ea01ec0ed109e044c3e6803d0602036402788a714ce103a027c30101b20ba444d804f0f5a28bc14d87eb09630cfc41c404f8602276a01ec113100e12c401e830f178d00f640384b101da0c3c44d884f0f9a00f43d68189009e077c5d788a4809f213c3d6889b03122284187811310fa217c3b4886d0776288444983b103c212e429480b70a1a00cc02788e3023e0a9c14a80e505ae199446f86b90ac62f34236452983c2265456982df11aa0a9c14a866d0cd6237c33e863711b6158c1c08adf16c114360f08121024a2df407281b501120b5c332866b11be1ae40a585f70ac611b459f8bcc807b201c258830f0226299c3e6880709622284089830f01da035c0518893007a00cc427887d10be21b41d885dd0b0e14a4332866b03c223a42fb822511be14ac14a8563199100f6089830f0a1a03b4089889b0762201c18781e101ae04940d0876b16fa021c135812101ca217c3b485290cca19b446f86b90c26158c236803d179914a647e880689630f3c3e644338d7a12e446b43cf914e050e0f089f88237058423640ed82262224076811b0286351c403414382262224076811b17aa2284187885f0ed20f3c019804d10da0eec0a18a2111250f3e089888901da046c1878215079e33442db43cf9112044c08d80ed17aa33bc449889b11420c3c43e885f0ed2050c1d888f7073e07340f387eb133e16dc4528c7508621a3c3488ba111d223442b9898d089a12c4324858482372224076811302363444089888901da046c18785288237044c44480ed061e299c444811301da046c2198abd07aa28844498533009e0c3c3e688a110da0f3c072811f16be02dc5c343d587aa0eea299c8a1061e03545a580a314ce073444988f710d910ce08d87cd0226226c427888901da21f43b488070a66224c21987cd109e044c076830f0066188402485b70ed6150c45282a914ba19344ba88c310720c943f54621861e228442f8769028621b2299c30f14420eec1ea85b68237044c44480ed02363444089888901da0c3c08d8529956a347208dc889022603b4187811b0a1b299c436411b91121f3408980ed061e046c294850d016e299444988a1079e03945c382f68a1b226c3d684b501da0c3c08988a11696048409280a3039a03942868893079e21b43808399130914a644480ed061e276c08dc889100e1f3442780ed113621f43b48113023610ce3d680cf0312235433e86cd070e0e0449582a7052a339208dc30f0f9a228444d811b077a12cc21980b7089e1a5c35b866f107204543ab87ea8867224c3b58121024a2df407281790342021c1e7826b10da10cc35d86b911a21b2c2268cbd0a0510ce09080e5112611ac21986d70d9a1b4430f88d10c2211341cc870107b610ac2a188a505521634294859488670484072846909b604940bc885f0ed2140c21583dd0a86286445243cf8762192c235411b861e03c468c812281db03b4299889b114e046c3d684b5079e02dc51543cf81da201c52b85328237201c06a8a5681db14cc18588a71136044c2d487070e1e25d430980ed0cee046c019804d10da0ee41cf83cf08622294290853b039a) (q (ReplayFast.packedGroup 6 0x17ec4688a8102122c846d0863f0c0a192437580450aea0f0c295824b040606fa0a0c7230e4217ec3698af119ca2fa2006c99306a2112407c865d0ce202d4198832f13d6101c0ab8161016e0e2c082800d0482090c06f8087025e05140a083f1087a02bc01981010c4a234447885bb0aae1064229410599fa258a00dc99304e20d4425984bb0cba19c431989eb02c2101c19880b7065e08e409381050c46189432a88d10aca006a05ac8991a32206200dc0b7016a114436a801b003e095236ac6a30c16233402d81bb04aa1abc5cd8962880f264c19786d5080d08461088add8ad216ea4c9c3410f5a1ea42e187aa8ce3226c45285cf114d101e36485c512c5084615082a3165e2cb410883770b861d92108c5c310b9001e108899100020a8c15088c9136e0d4425d800702c2280425d84b3016e032c22a86330b7216a44c984068c67215c42f85c910b5101e4f2860700b6101a22ac3410f5a1ea42e487a4880f0cbc11c8aef04a9001e1a989eb1b6e19c2000c3510002001c203867d08aa09c41c34407818e2fd4203445580220002047c15d011e27aa203c4bd0c6604ec09389c904b732543f14011897a031c0088219870e00961ae867c8023246c01284bd018e0864391871d0bf618e4358810b027e115404a801108022d8210cc91b004a12f406385bb089e1adc2fd8639021604fc04a8011080e2d82003c007042309c44c840079236058425e8353000a19d41c3844b0cf9001625e80c706a619d4225862515e2042c04a825a8003358c1a8800104d609c41c3867d0cfe25d43138991000e149464980b71a062fd4506800506062aec1798d1903822b7410840058fa21e5440c89fd022a173c3b14001843200040038525000a05840b2884115fa340a4fecd6313fa07346104afd820a189c33f83870552358c6de8d6113fa07cc2e786c893fb2aec63a484197ea1b345f44021968224fa002c001000e149410c8004800f358c6398d02800308645808000800b001401089ea800b2bf44fe8b2a800308641a986751932096c0008005000e1ccc3958115108132664c880950c56042a10cc0b70432324a0dfc1bf1199324e6818d63179632625a0c4bb0ac616ea32ecc930ec9112e47888d10b762a0459083ff0bd508661a88d7d00e201ac0b08165019602ec07c89910b521c1438887070e1e17ec369810917d236fc32e88f112ea23446b1844b15022c842dd83e30d3a0cbc33085e7047208642c382a90e29086615885190431112e2d180b706f212bc2258db91ac61e3c5a087c5035236ea32ec8f112ea19746dfc4bb1abf0e8c540465d816e19745f68559089616ea32ec2151ac60ac432e8dbd03ea0b9417f8d5e9b7b1fac3f185c90fcd35f66be89eb0c562bc25e7c4bb179d35f62d180b706f203e40448d7d16820a9c4c84b419ac61e3c3d78731064a1a545a04d7d8b521c1c47888d11afa2a0459085bb07fe36f26bec0b7097636f46be87d69b7b18fc33883528e8f22fc1588747184936ee3c787af18fe2a940aa80650f7d36e610d8520857b0bfc15e4be597ca1482669c03319a536de3a3863e9b6b14541f84db3935a034606881e505bd26b64d685e693430c5c2a389a09b630fd428d4b67862e2d9a6d7ccf3106936b6525824d155d268602689a09b570c045094da983ea0c9a488c33f13a103de1818abb157a2b3407b89109b4f1c740ee893a81ef0c0c5668083051203dc5314da585461f224acc9591a6900860108733195e1caa6d1cd630f260d0c3e74d6386820cfc3c843859ac60e1259fc0c5123912b61518b3e823b04742564da18ad21a8a6cfc4450a1d325e17f80db192d367617f887a9b373144520800e9437060c50d41cf85ae2ec40e74d998cfa23e26cbc7c5112a36561868a309b270c3436186c89347060c06289a3070136463a6800e99ab120408a8cd496f314045bc83cc90f70d0451c45b1873a16c2208c11510f5098e20983ab0822098a6c7c2a71add36360e988cc97472e8c44e4d8b894200f207acced01e932d665a877099df33bc3bb4d898602207a014c029004e14ba6c3c6490de536163f4833f1a5a35e26c1c20905f5360617f8a309aff15540e5851694ff0bfc4b98a7e9afb07d4534428d851a2f526bdc9730d3532d6677876c974b156449d408b8046022a4f8cc51196922f64f888bc8817106c205408b81162e926bcc30105cd26c600689b08c430cfc3104c81868e3202213c345084d20ae189882a8827104c1d54d77808e08b2683cd070ee1030606082d89aeb008c013872f0552088a6b9c5910b2a0fe421b4d718aba28b26b7c187070d35b60c188e49aa70ad40434d3b862e354a538c30b13e229c259eccc90fdd28560118d3a928b14943da48e391c620d2457c2e7128a1e4236cc39f142a22bc05b86d9167a2d2a6b5c32306321dca50aca150d5a22be1d886b912e222ba6b4c49d164d359e18687749acb2cc4021437d86060df26b1c1070cfd2c6e0be8b1a820f189c32781069ac3238c3d44b0d961e19f44608b0c9abf203431f4d5d872a146a664ccc90f9d356e01f82229ab32c0c1c34d5781c21e9a6aac69505cd34ae5a382e6943b0a6c69581d906a20b7c1798a1d0cd530565a387e6857b151c15e8c15040e08ba60ac547057a30540434b8d85462e3256ecadd0d2516160c385849aa707d45334d51872e) (ReplayFast.packedGroup 6 0x1ffc39b87f702ad004600880cd11b2171400880cd0406094c02984bd0976119407d82ab00020d441bc80f910ba1d9443c87ab049627ac1388837042e0fcc54a8331068601c21f9cd83065226aa10bc01101f6080c02984bb097a0334129876510f2092c4f5883707e609ac2c38583042d0fce13887ab10f221741a88aa500e31fa42b08070842f0aac0088053019a20dc25e87ab00020d441bc80f9042e1f2c1948a1d0a620d0c64a425382ca094a10bc89f040611941de80110eca03ec43c824b0ece161c06683510b82136427285090a0e094c4f5826b04f609c4043821710d6012c1ec8399196611444bd8590842f2d9435d8a6e840717141a884ef0406224410b80fa838f071c46589d486fb2d9433e421789c600445b280530496189437b84af097a1eac10b837d0afe1094490883686fb014c25e87ab0eca21e45b286f70ae2161c1a8837d04d609c42c18591106e2a942b087e886fb03345b2862501ce090e12589ea842f004406680e70ae2161c1f383e9048609c4659859081cf056c07340fb8b921714451401186fa00043f987370fee13bc2e48803002216a4383870d11a223c43088bcf0c7e1b141f98217120a13744c88a3301f6113c2dc800487e705840b28a32802300042e4880306fa0d443fe84e30b8215c400885ad176e1c32008c00110061fdc1bd827105461f3c00887930eae1fba1f0c00110061fdc1a882710546004440182a3194e1f3c6d1830d1462271c1c5caa30b050df600085c510090aae155800115621fb2155c00105561fb45618818859f20145618898855713bc14ecc8f103d09560668d5884a7056c0b08ac8849703340c582ad1ab1071e33f871d038d090e42e876510f210941f9893e84831c4430f8d750f7a1ee410b406d96a2077463b86e280030004036883884330bfc45d40bb8d861a5a036c0bb00021cfc414806d1062055e0c78b0b04e2055c0b28cdd17d1055e259818f13d60d4c33a844b0cfa1b344f38b1480db055c1a880bb0002090410c806d04f609dc13884ef0b9220d4412882917fa264438887070e1a060c30f88f10c221e5c5e785950b2218fc2b086a70fa610dc1a58a7f1ab61ed2120c157017600041a8815b0b9220d415587b505fe353a10cc0010176172441a882510521cfc2d582178e221c1c46988f1038f2f3c49f89051651055e00088088177000441b40758bda0f32039c3191491018e232829d040500061a88001083e018c43c806f10e6063c039879f018e2102039c87900de21cc1a0832f031e1d3c20f8841016e22ac176406f8b8a21f2031c00106a2018c439818f19ba2b8a031c87d07c201d4039806f0842106c2e4887700c62c7c05d89c90f3e049c0c180c7097a04ec31a86b1089d02ee1a089d10d0d018e15185610b26240437c401989562522006c9d10d9100061a88001030600646b18a5d06a200040c180191ac60cc4006837b031605f407c80bb13d609ac13d806308ca2a546b181450fa234e439a406382f2060c0c780bb1ac60cbc0c5837901f2018c565879b0f221e543d185ad047e138c38887070e1a111c2e488f10c221ea42c18bcf1b0218fc3c786a7117200fc6b940639ac60cbc1988c7f00c6358c0a2c9d119421aba031c12b0fc636f43f087d10b0e138c53b85c1010e001c2a982f30fba0bfc266843d00c60b3c28780af090a015205dcd630e66274433c4019801a00041bd818b02fa060c1a880bb08ca16a438287110e0e1ae430d88f10eaa006c4f58275028a0d043cd8018828b16a438388f100361c4430d818b0306051442f80198d46182c2b28018828b063c0c5818301f211941988a95028a206469c86c8828b0cc407c8465152a051453b8d39001d05162d4870711e2006c388861b101a1a8c30580190ac233a205dc00d00020dec0c7818b02fa060c05d834108aa1e6c39585ad0ac227ac388870704ea186c478801b028902ee1a8832f0176072c34b40bb8002063c05d41458d46182c00c40bb86a20cc407c80bb102e2a5469c86a081770d4419780b503961b2205ac32f0492138c05d85c0803712ec56e400d8002063c0c18351001a358c19780b50036171468140bb83960e3a006c00106f6063c0c5817d03060032038c27500e100361a880bb0ac219740e389eb04ea00345e7807193ca181c00c86550dee001200cc253049e006402d400d84ea09ec2b087230e3e186c3088253049e164c00c83fb0d31001e2a98b68800b09ec2c84001800212f40638219000209c448d8161000900060008007001a055c038856104ca0512108c06d06a5071e42e88570b8a217a0a2c3870cfa19541a881c7065e08e4129824f003202d400d82110d46182c331814500b508462e2885c8407226453a8890838f0d043d687a50b8a1eaa038c001001a05040384157897615a4499414580da0416035835280e301c400683870cfe193c003835108aa0cbc00d810519122f2c55d80b7039a0df2082ccfd103d01c6000800d000e041403881418aca0992038c46506a203e40384105801a0e1c33e86830da6001c1a880bb09662fa422581650d8d02ee4c9832f003633f4644407193260cc41978a95003604140e38ce3103e085c3d9401b904232a4453400d80020a6c13882a105460a44003801b001a05042dd82110ad20934038816102ca2fac42086cb0dae1b3405d80cb11d2))) (q (q (ReplayFast.packedGroup 6 0x440a412d86820c641738a39198d044e2b28740820f07ac60340f7848e018404340ed89d204b2031c2ff1871009627384788003009407b87cd00c6009442f887d0ed2000407685ac81ef009403180f71562201a07bc02500c6051c3d6841904960d2c3f58063004a217c43e8769000216a408987110e0e05f4143406380c610d401283790bb9018e012843501ee201c03184530f9903de0128435114a018c3e682a9087a229c00080f9161e19f433f88d1059e1eb44108303020e21b424e8c5501ed018e01288a7086a229442f887d0ed2018c4108d6917c221b221ec025086a2294000844b100e10f458687cc88a7033401288a500022c0c587443d883200944538487086a229442f887d0ed22bb4031843c889700944538487086a229442f887d0ed2000420c8abd00c610f43e68b0f0cfa23c42ac89dd0b761fac25e89fd1071041e01f8106887b08545228a4b19a110d601288a70b9e226c21a80250b9e226c0c7841900020e0433e88d117ea2afc05b87ad10720d045e544359586201a20cc0251041101e2b28bd887e709bc1bf42ab91e616ea031c0010dc61b74469871d0555009603180c703060004012437d96060e02167c0c708e1009625e80250701071e1ef803107b1051e0c181138002239205ac5ad1009018e031844901f202d41f98113028e0df4561875910e6215c000838106fe05f414c81c68227044c2e182ce87e7044c1678001089203e43ff818f09660e0433e88f10b76170c2ac81468227101c55887fe816b018c2e285c902261fdc39b87f3100a200c2d680010169044e06688d90f56228c0668b03000222a461187e8816b1c4438388d311e20aaa031c06305aa000405a811307e617143d28acb0b8612cc1c087a90cfa0aa402f8bf5126602dc2b08da317950fce2d1838f906e09561818c5106d60d0419788ab1575062e5fc867c822702d403181130b86207440c82a9031e12cc5f841138b8a018a036c29b00d902d603182d5016a1e3c2e187a90226062c232838f0f4a2b2c259805f06d609521c7c2810f4e0c646b486d90f3909ae1b582f28317170c3d48319000228242e287a5159612cc4b08a2682271e5405ac063016a168c08980011796171405b83f317ea366205ac0630b46044c50c87b280c7018c16a8001031602d43cd872b0f3e16b4388870711a623c41c0837f02fa09ac6d18796816b0d2c1a0818b000202d40c58341080e2cda192c71d04831b745a8418b8f56044e1a08836816b1f4c1f0883480c7044c00080f900c6101c05a84650b521c1438887070d72234c478875507020dfc0be818b10ae21cc3d2875b07e609ac3f18caf0481062e00085a90e22234c07c818b196227dc12085c919e509062248b16831700042d4871111a60e040c5817d06fe172438388f1071e0c945e78299163e086412040b5880e02d41f985ad0eb221cc42b800101db1c4438388d311e20e041bf8b2b02fa03b2203c00105a10fce61e87c4816b000405a879b0e561e7c2d687110e0e234c478838106fe05f40c5826b0f2208643c780ed852a008205ac001089203e42e480ed080e0fcc0008407196220d40008407196202d447b440780020e3c1f0840705fe3552203c00107c225121f9c36b162d0e3e3e482ff06ef25cc3b140ed81da223c65887c284a7314417f873081db1d34350406382261eac07c80ed00c6119441b8c65042a0b141b58c0106622a5417d8d1b1a6d03b60008899031e0e0433e8683106e094c36982c5016e2fac17684d901da070c1c7844680c722440898c65000213bc64482a906fe1a04308883706d60ddc03142ab87020dfc0be82aa86ef158468241139012044c0008377103d044e3ca85c90002207c40e811307c30a8c57a437785a22062192c2a300360a4c59642ab979e2412143c8d311e20dfc135c01b06ed094e5fa889884970bfc637424583ce095a121c6cd09f9085e00c872c840710d4281417585da36a4174415784f62f7a07dc553050e160a05dc18b163901c653b82ff1521014e40e85c3103d004625a813a8003004400088071586226c41c8ab1114e21f43b482ab0b9e229402984bd0f5a01c43e68217056d01c61a8830d017500460008011055601c455882cf01f603341298ac30eb21d6c439846506a220c40ab824300a609ac25e87a502ea1f1410b87e3154a0c941a1807b18fe0fc4269824b0b8105d607c830d04061b0c4d585c1152a05d4396833109a60d0c1f7824482af00440ab8070851f05c425584d2840703e418686c31356039454a891b0e5a0cc43d28343071d01c600080110ffe03ec23282ab06a21fbc0388203100612cc0c78255194e2fc212ac0f9061a0bd40728a9512360cc46d182a30ac224ca101c3790bbd01c600080710b86201207dc01101f62b0c101800105562ac4167875910ae21cc1a88d9316661f1210bc561019a2b4c10b817d03162e5a125c0111586014c25e87a500022ac441b82cf07d2349c0088ac30eb221cc125858705560d44151856104aa05f44f5826b04ea160c10b85271b2d085e0ec828f0cae27d2101c01101f6055e5618001156233f416740fb81f6168c41b800101f2004422480fb0b86051c3ff84b3031e1fdc155835102ae13640b285c107c20e1c33e844b0d8d055e0c78beb10821b5c06388d30f2632fc45a40fb80022014038c0010022) (ReplayFast.packedGroup 6 0x9dc17d80e508d60e8420e893e88e3222c3f08b390f050f9646383e484a7133c263825307e214544b1800f06063142129c4af04a60d041a588c907cb2d0c2dd4253899e244c0e284c707e21554114c2c512a105a61ef83d90a720ef20a9c13502a503b61b88351060605e41f680ed116e1d14472876681db03b464d837306020fb423840ed845224e2041c22901da094c18083ed08e2020c1b9816907c9121e03f800e81db08a412983030602036c07684a7081d03b6288822904a60c0406d83ed19b2144423183a907e203b4238ccfb036d094e06d82e905d60d2c0fb422981b6085417f82531331089e0a7815514060d2c17082f505ee314454781c103ee089c11480ae887b06b40cd803c880b17042e284d287c30bf4179424b82b633320abc9251319051e08e80530fa2204439d880d028e1fb412188190b9220742b082a302ad051e3e8824b0b92051a125c24b10310cde2108c830ae9092e2d4871111a623e458a82930542063c38786d31012204439d89eb02ca2424125417d8396006419b4157947a02ec2d483e102fa1c340ab89ea850f0a1c0f2c1e505ad0e861cb846a828f0e840c18795028e20221d0ca3d1039092e3ca8c310be1051e2f881cd0e350476029800110de1d4442987df102a04744408243028e1fea121c18f0b522644388870f05420a4c469866f0bf61b4c47c89eb031e05940738b9105ae032405c8d8c828f000441682ff0495047600080530fbe214c3a8886f06f213bc2e488851856158419685a9147a02ec1f087110e0e05f430d88f10b761a7c4f584051689023e1b5881480a720dc0a3811d0e62023c02985c50f8a090c3d885c30e2a32bc3c784b90b760e8439142438606342a0a3c7b3023b20dc0478073061a10f2039c83700e6051c08e808f0b8617145658819048603143ca42ab8ab22f5a121c73b10221e5440e881709721564121837d1266136c2384147996e014a08ec147106d0096273811d0049051e04781470b8a170c039805319aa206440e879509720e842ac87230b7501ce047814701f201cc18684dd148212b439c40f5890203d2039c08f028e014c2e287ed0632170c0398bd10555112e25c8a26855720643ca881d086a203a07ac31901ea2fda0a3c147011e00043e0830d106e092e1b581f58d861aaa047c0530556023c02987cb103e07d44028381106e19f4460824b05b1023e029808f0557060c155408f80a61f2c40f81f5100a21e43b2844b1132121c06288d50cfa0e1c13882d90cda18dc4b3808f1245121e15580528897014c3e5881f03ea20142778c890556112c448876510f2297c06280eb1ab211c614c82ad13d5112e1558001110e11f4271847901ca07d452f8804874303144b542ab98461eaa125c0c51a01090e06284b911aa090a0facc3505fe07d41a582eb0f5602dc0c18963040a25f43618c5901ca0d444d8803315ce04020e9c0a51aa608ba029c24b089617142e180530f1e1ebc3e282ab0f91014e125844b0b8a2b2c2388053061a2f4426e84e503a60e8424387e30fb21f3c25c80c5144e13a646a86cc83a7170c67e888f0f521f9c3b0885b10ee074c40144e58896014c07c847109ba094c6c844dd85020c345e883bb09022db463585bf1521121e1558486895b094c0074487895a1ffa1d0c3a10f4911c6225824b00021f7c3d085c3129a2214155c4b905550936104863a83a703140c181d311aa0934497444b84961f2c02987ab03061fa41bc847105460e1c33e88c108962e9c40244718f56060c3f488790eca0de4644844b100a031446a837d0cfa0e1c150829313d60574491863511960b62225cc3505fe0d3421ec9ab06d61b0c53e40538f66092c40f8053191a0e8425c82ab0fa110d62ac8c4e855715841558cbe874300043d0879b0e561e7c3c88453197e1e4c34083190c222f444ec879c871f2204240888a849710f41c785c30fce15641c78001049610f43d787df061a2f443ec84350f9e0e845fb87e1089611561b5883688970bd451882f301ca1f940fd83b118910e863d7830d0b861f9c5e887d90b8a1f8c21887db0fae1ccc29f87e508961f841d8894315a215cc1d0839d0d46192447081d7119a08040748c48889733b41868b6d0b7e343a21ac7af1b3a20da1c7c43d04960e3c3de87b90e5e10d43d88cbb08961f142298cfe889710d43d880010f82132c24989a6886b00043e0830308950e3e2b2824b087a0e3c18685c317a210d422a81130fea200c65f8b6f13b1115621e824b061a0e3c225cc55147110d621e85c5086a1d043ff44358b8a315468e438f887a170c125843d000222142e28881086a0e3c3fd443d84961f2c3f4844b0226201220cc565087909362b48453031e0a84149824d179a0b5c332866d11961ae44ff86d30cfe14041c089eb0c7e0584353846d02120f161e2843883a7063c0e984191629074e0c782a10526074c33288cb0d7219fc1c08bb91a5e27aa0e9c2d905ae032405c81d30bd22eec2f084db0bfa0b3c38b87230e421ae42fd86d308da042428083c50089114e2b08cbf0cfa230447882d901920b3a1fbc3f70d3d112e0008c97110d092e40f824b08961fb2167c2cf0b75112e08987d0887b237c4814435997e19f44608902883319f4499801311820b3e25b869d050f0b6405c89ac849700043d9812d1011091e2b28a84828f)) (q (ReplayFast.packedGroup 6 0x1e1c16c80c50f4e10cc4194605917e073c2f144338f0e0084400887510b21d741218c0884db169c388866f103610cc419802110020b5c1b58021100230240ec826d0f8d10ce3d38669004220041d08af704e206242d3870f0da61c4433788590eba181421987c68c0b206c3ae8cf91a1a02244468bb9121117a60f78a9c8043008440d45e187ee34d22cec4b3151516562b089e28aff0a7c0ed42858ebe0a12010c0210afe20ca2c1c2fd115627b22bfc2fd06aa160c4f641bf8aca146a010c8490042220c0008787060215fc44f859501aa0bac62f81be8b2b21242bf889f0042220c0008787060222842ce88950f4e12f42f485e1067e1f94302844f016e165417546058d621c7457f85c9113917863d385e90bc20d322f4c8490042220c0008787060215fc44f82e70b2b317c2ca45e1909215fc44f85951092008444180010f0e0c044508cf900f6011c0a98a9c80432284424857f113e020c3d380210f8e0bfc62f82eb016e036454e8787040a060c3c38a010b5a039438882f111a617ec1a88ad8837f06fc3e3459d914221242bf889f0b3a220c04187a70b2a167444180830f4e21242bf889f05fe317c17580d90f0e03de07b88ec8b3b16742bf889f096617843f285651515178619f88328aa700843d341bf8aa606fa2cec84900021e1c18088490afe227c17389a918be1e9c2cac0210f8d164e44a85c51141160e57c8a9c864b0c94284457f8b4615fa081c39f0ab2040c2dd457f9142227c1818a9d106607241354567951e339a2aac30b040a35dc67c455383e62a7227bc3050d8513163e382d310350fde2d3870d0c221c1c47885610b76165c27b83f68813014c45042b391421f1c2a489690b46014c3c3426d8616339a0f1c61f11a60dfc10f822502b609dc50a4021919200840dfcbfb0fc900860f181830f0e061c0bd8021110606fc06c8833067e09b2010c87510b21d7425e80210b7620cc14a85630b4e1a7438888d30cde187c1bf86bd04ee200440d821f067e07346bc41e3849221d442c875d03c6220c25e85bb0ac6169c35187110e0e182c469863912ea363c1c38381166209c402e893f04df057409e426d8e26206a0fec1dd1a6a19f44ba88fa83c706fc10a83790b4620cc19f81e301b22a740f9823d05ce0c9c16288a083c70cfc3af88ee837f200465589f881ff038441940cb820e0b5a048c4c50fe2024441183411352202a048c0ff0122210c2598743107e20ec3bc85a90e0e23444ba835d14e6113406588ce81ff03fc2b287d481ff024442180ff085216b207fc559037e158c07f41bf8122210c0f183a512bd03fe07f8955098a1fc41a580d5134903fe124809110861d0c41f883b0ef212cc2d687110e0e1c3c30f88d112ea1b4c5398be50a3200e40df81fd0566089435280fe83fb196c33085e50ca605fc57541bf896616b4388861f0e0e2344539870503fa09b413781be81ff1c3c369870711a2140c07f844e83fb29cc10f81fd119900e60c680390a0602741124091898a1fc404884090fa9024610a85a90e0e25d4048451581822332262c5a70e2219bc41189030989006e00d869c8a1312e457f450781ae1182278c98d11d61472273c7b309cb156426fc1e111c11376521893f120a35ba199c0190665131e38a8bd68957116c1d48db48803159c12b84010a3d10162b8844709561012256c30f01e226aa253c3031015121e35d869108ce13c41e64471898a1e62206c60d1319102664d8954878b1514576415f86821e62048cb510f6d0046008884301b2126c1558c1e80230c6c09f896f0f6e213c2e1884b0ab2024438e86dd16a21f540088822827f04fc41e884717b6307a09fc5c5109d040e2ac862c812332442dd84b91046192c3cc4011867e2d241734003830a12f4063883f10760d7435d86250d9a140c4848abf0d6e1ac431c871d002204fc2dd815f01220fec351863f0c1618c435386c50252137c00180b300ba040c23585610789100e34586a887d30dac181853087cb1dc4677876c875716ec25b869c874306241c342e185e6167454742db911200043c6427d91be0b6a12cc6dd13b9094e240845a84530a7c2064153840a26c20a7c70f0da6063c27e816515c61c442fd8af113d503de0c784b90cd22c5413885ad0e221c3c2fd86d315e22f142818ae302ca02744f540ed83ba1eda041c08318a2003c04180db038a0baa049c1dd0aca23d459c40838106024c41b40838126020c07b8c9b069603b412980db08c62dcc209848702a503de3e982ff17f61ed2076c4911269020e18082ff04a60fb406d808308c6117c23f8413012603b464d83ab07ce1ed441187d304520d4414d80f7132207ec0bc82fb1406053a076c0830126094c06d846308be11fc209830105fe0fb41d5848707ce0fa4392840901da2a5c650835112aa08a611489850ede0b443e242298ee20b443f142278536369207bc0f70faa1edc3bc883d036f077432840f78f6a16b438888d30c3e087c0ee8771162a1f8a076c30105fe094c1f680db05c2089c0fb80ed036e29dc03e80a901ed024e1b585f114ee09f2041c2ff0106024c49c85f081270fb4049808384a6036c64d8a970696020c0aa82590451024e18082ff10461ed42d487050e221c1c1f286b911a6187c4ba84710fa60a6c69a81dd044a0dfc0498403043e008c1a8815b03f6) (ReplayFast.packedGroup 6 0xaa42ac891f126619f433f84bf12ea23c4327851b0e162c645c146718b46226c334c21500a5196e0ee8a1e8c6316ac3a9870503f61ae46998b5e8c470c0406c85d905d517a624180a28bb30714007459385461a122c1cacb147915ee3a688188af30724179451784da337a1abc357066111661858458858b145c162456f842a168c18f832310961e2402988a48acf0ec423586151495157e01d8a5a8aa7082417b454d985e27b22a5c30314c60bcc07281fb02122dc431142cb85962a222a0c23d022a05ba016c02d0b0510f6016843c85c300b417040e3805a038a0e9c02d03a514fe0168d90857b00b415e453d805a32ba29dc02d1a8912a601684a8835f00b40d7419b805a066a22bc02d08ad14e60168978857700b415d4537805a2a3a29ac02d13890ae601682b886af00b41ab4087805a021a298c4bd0b75149e40580ad9386207203ccbb10b760b5c03c80ac801f00b400745178a4e35fa07dc52701f5144e2938ac68043235c01043e98a4e0fa2288cd95004109361268020851b0a3401044e99b0200821eac52707a913562938530895327a4010420d841a0082107c20f00411166518802088af22cc0104453990e0082225cb8900410a0e293828288672f5401042818502008220bcbab004110564ce80208817265c01043b7876e0082204c57900410ef628980208413082401043bb8a7600821c5c53f00410d662a08020869f14f401043338a720082184c53500410bc62bd80208567149c47342858a4e145a136c5110041098629383bc847f149c2a641318a4e152a070c5270775037629b8020810312cc48c407f945a007c28d407981922daa017c5590b1d00b639e808100fe01e4017802d139e338c3b5402181ba2254010826d1091008641988a1004203742e488948043098444e80e10fca0de461480dd0566008409b80f90eba15842d387110e1a234c30888a9070e16442cb815b04f6102a070c0e10043206c1bc802102620d3c15984090aa60982099ca4311820bc2098c13106121f92098c131050a0f9c450836f153a04cc1ac41318f4e0de415980dd112a1d7c13085a3047e0ccc20a84950716176440d89c715460cc448b83f10262130c6cf80868717037444a83330b92206c4e3838b088d0cce21988a0847f08fc2df88a0847f32941f8823f0665105601088010c2e220a204c7c705a62a72130c261113d0c26010811310010bc635e869c856720cc130889f004220043c385a911b21c44062866f0f4e240c604426d8b9a2282130c59301bb09b406e844a8427291c17840ff88ae116409240dd906609b407f878701ba12bc44e82130fca15842dd871d125209842d38bdd113d098606e84af04da227410987e50ac216ec38e892910ce1694136889d0426037425787e50ac216ec38f8611113e09b444e863113b22122109c21304c203fc3c3830b1035084e07f878709de084c01e85671035098610983090042200407f8787109209b444e80dd095e15642dd87230e3a1c8433789290da6169c44f82610566219c218892d052208dc16c80b70a0605e42d7812484c30084400826d04c22272184c26d113a008440081cd04c31564470421381fe1e1c18485e9057e0cec18e80dd09de1d7c13480e104c2105c26a823b0952066c4f98749042635dc1ab430981ba09b4277841501c224f42b740ff81fe09b427788490bbe0374257826d113a0084400887510b21d742d18409061219f446088f10b76073c2af869c81ff19a4010880101ba12bc136889d136616a43d3870711e213a206ec0ff113e18c406e444b913a156432d40dd84da2274010880101fe03743c3887510b21d74424845306121f9433e88c105b220cc0628d5681bb03fc44f80dd08962ad4441444b81fe112c334c89f0c63171c45044e98b7620cc2b08c088897206c33880ff113e0c3c22480dd0cf21f1c22588670946152409080f10c61112e0108801109209b444e86690f4e033c274844a8cd309b444e8669185203743af86868cd309b444e8849096621fc0c487a7115a12cc136889d01ba1d7c2dd88330ac219a233cc849096619c407f889f061e09b444e80dd0ebe0aa433c8867086213143f2887f03121e9c343ca6b106519e6251812502f22fc2338c84900422004277803d04da227401985670f8e0aa4511466994d61f9232dc02110021f1c65588e08567008465582b281ff0084400865b0f4e2a0c07f87e48cc31694383865d91e212cc5ab465b84da227432bc5590ca712e4545444b8312112a328c29906f62ea40b2893e8c770aa41d0456786161d7c02385668c6b041c34e416b891a2a3206ec0dd02d6220a318c3bd075905ae0108801096602dc0b544c58ac22f2206ec0dd10650c26136889d1786102206ec0b70042200446c881b0042200426287e504da2274318878710ea21643ae845310920c2419e80dc86132a7444f830906aa1b0c29844f786aa13da318c4c50fca206c54e80d70f4e02dc13684ef0c6a1f1c18586308c6b0084400826d113a076416f88cb0c671c742844631840a09ac01e8ca30bad18b61aa832e898b03843d3802101ba12e454e80b704da227401088010ab216ec391866f05be32ac262441983c21062136c26d1092172c450460d8906117a136c26d113e170c4504607807e2cfa219c36b103509b62d387110cde008440088a104da))))) (q (q (q (ReplayFast.packedGroup 6 0xb6434e8651120a03243008045049500f66158884806b2ec40654021825e2dea009ccad004201b4453801310da00f416d8b99114a077c224885f0ed21e3443e800d00ea158c410830d0f9a078416b81e1031e19b433588cb13fe236c33f852117262c5447c869d052a1a2c4f583a702c2032401a810080eb004c43684df004201b4453803d05b6125c03a40798dce1faa03ac7cd164e2082009c07904860084036803d05b61e3445385dd00261fac2c3800d031e01d43038cc280eb00f4010806d0f1a2384006876910fa0b1c3d68075106d01e6121802100da00f416d878d114e1774009858710be1da443e800d03c2075c0f58375059e1b5c366866f11e201e425b811c859f063c42f887d02360b3c61282b086eb09c46068b6311f10b3e0c7811b077e038442f876910fa00ec1cd8c5d09b22db4466889317620ec44608486858f063c25c80c511aa0df431286cd04e2039c62e88be848701b401e878d001a063c58a867d0d062304369811b023b00f43c68bb110be1da443e80cb0d39046e21684b70a05004e3c6800d031e217c3b4887d02362c54009867d118223c41438c85059d046e1df80e110be1da43c6887d001a0a6c3e685450236224c2408aed17cd046e1508293031e0ec408d82870bc603ac26d846d0d721b2c1ba411b85420a4c33288cb0d7219fc47c8bb9023627aa03ac565056d01b6010884d1732307a010c03d0f1a217c006884f031e16a438786d315c61c442fd8af10042090c6904021807a1eb44d9878c801b115c0108075113204743ff806d145a155c5a78831023a1ffc01080751132225c0368a690d92003431082c7108d115e08e87ff004201d444c806d039a20c4534800d108e2eb440c411d823a1f140f0802100ea27e444c400d8b4e1c44469800d00da036c06c86c90f4a1e140c1838106a2244441843e985fa144a1aec711013719bc47e40218042211c04d87ff00da0d1436481f308ad04ce2d688c51939026e08e84e50f890086418811d0b0e304c3e2887310ae1d6404d80210ffe0fa43d281330cfa193458783871b1e056c4f582770b1904ce478813281370de42c385de801b2204418806d001a12f4579400d80da20c4579811d06ba225c0068847182621cc3ac8559125a24cc2dd809b02f61c8c38f88d30c220dfc6848590801b20c444d806d06760d6c006435d906213c4440854b0ffe008444c890b0a9e1e1425e806d06ba02dc418833f0e2620622a7c001108e172c44d454b9102152c30b88988a97161c03a4513868a0ba2160c2c1056a021a08ec83100da0474423833b0d9208f4377889a823b04743c2883100da34f440c44f7897a2a82278c3e90f4910de0238cf887df151c60b411d823a20c41f4cd2500d9051e2ac80010b4e27e4388870703d6075c337897511e2146c5d8807907fa1a2208ec67111321e9408e89b30ffd04763d286711132206417f86c90d860d446b6406d87d21ffc01088990fc601b45fd87c480db0fbc1f487ff023a211c0368785042a226c0a3883105fe09aa1f7c3ef1135100e17f82ea87df01b43c2811d108e0fa43ff802111321f8c2b28a2d03ba1b243e28205028d047644d85cb023906de1fa83a7080610da08ec6c907d21ffc0108899112e1f8c2b0811d10ca06dc3e28c2d09e21e942d6870712ea0fbc525888089e30fa43ff81b70f8a30b401088990fc601b43c281370b06211c5148339106106de1f487ff004222643f1806d0f0a0a7c0db43ef8be220c208ec3e90ffe008444c88970fc6158408e83eb839a28b208ec89707d604743e2806d0f0a0fa43ff80210f4a215c43987e311320fbc423834708af2c1440c43ef8b4e1c44469829f0002178208ec3eb0f4a0fa43ff821500da1e1444d88310be2047442384f710310fae1df83e90ffe1f8c44b8561004222644398857051f169c383897511e2146c28e85bb14861c2c00f84bd1705052607d85c080db20640a4884707d21ffc1808021007a20c41b589ab04d636ac07783eb0e5a0a3c2e085df0b32166c2be808700da1f146168047046d01b60fd806d0fc50fae5b4800707de33c20a4c3e90ffe0c0422b80ef07d620c444d8355067209ac0a4862c87d70fa41f587fe88af0fa43ff8301131e226a206c30b049a115c02683b887d3044c3f1438f869e16da0e0c27b0ae90156141826a804301543c2831b03820b9c02a878503820e144408a510636168c0e686c90cee0ba453687a5016e1f8c25e8565071e2194010889b10320fa441b438f873e147c2fc86e0870b0c6c51d41c180ea01543c2831b03821f1461682eb01b2220406a87a5097a220402a878512de1564432825d96b2292a0e0c6c900aa1e1418d825d1102036417581f303822064179889b0ba60dac041834c84bb01d42ac825d0e3a1b745a887e3067e017a12ec5bb18aa295a03accfd1135015644d8055110200042e3884680ab153c02a87c5090203e42bd86c880ab11242a7838f172a125c43283b1090203e410a8819007e0c0c34284f1108e226c04181b31596152c1a8853706d60e141a6829100aa0bac05b8acd021607ec2064055860603e4289825d01ca015408480af0c5210ac03a44f186061a141a287e30aca077456784f08d0b0b9c6898acc8a9f226c67e8b950b46171c42386690f8a112442b88730b0e206455e80830a9e1e9456583bf0cf3) (q (ReplayFast.packedGroup 6 0x2f443a686c301c20144240835108ea151445284ef09e2116c1cc8bed0dc6234c1c182a30fd626d441c4589904200b4081878d00022224201800f01b61eb405b818305fe240433f8a2506a2293c4c1402d909e20e44108339005a18b2289c48708bd12d625087ac892325d45f64337885616245d94103820623443838336884f12d42dd41038baa21b4026851311120c5c2f0842709221eb425e81028923035424841038baa21b408188a70bba1692213c5d510da17842898889009a040c45383170bae1eb425a85a50e0e23c455c8b7d024a16ec21e8565036a109c3f5416b82d603c42ef45e18baa21b42898889093e175c3d684b5089e02dc52c45df887a25fa2eec70711e216ec2b285590fd6268445245d78206229c18b80d50bae28b441c81cd1979175e69d85650fd5175619b870712ea144c444839f123212f43d68d3b037e1faa19bc10304bb1694453411784f20cda081c51311120c5c4b7886d186609743f58d3b0f5a12f408188a5133e151408b85b684bb0974427896f062e090212ecc3314ca144c4b7886d111220ac1a287ad0fd612f42b2825c8a2730cc28945cf879a31e22e6c0c11b650ffe2d487110cde030438388f1123216ec1ff801305ad172637d87de899310fc1ec43f78b4e1c4446983f706fd130e0d480868923069409243c18782169a0fac1f510290f0604485a30aba1c14383870d11d225d4308851d0a36165c0e681e9036e0f041df852f026207ec0524097812e169a0d8cba50e39025e12c87110e0e1be430f89750aba077414f82250a3e165c04b8015078e06da0cfc19f0362021a203c4c9098631c2136c3b717fe0ccc136424190da124424a88390aca192c3d68407097222242dd849b07961c7412087cc89230de4277886d092217246a188888b93101c4ed87ac8b8b2d443e64407880e22942ae84bd04b9101e2038494874f0e9c345834e87ef0e1c0ad85610e0e1c3447886110b220fdc13d84dc8b371b4c27f45998762311a009c0130c69051e0098146851f004c147458d802619e22c1c0130c09078e00981e287ef004c1fb4515802614521d5c0130755006e009801a8afb004c35244dd802613722bdc0131199154e00987468a9f004c58d454b80262882294c013117d022e009808a89c3004c29442af80260aba22bc013183110b60098b608843004c49f441f80261a7a20ec01315c10f8e00983e28837004c2f543cd802618fa1cdc0130d450e2e009860e80ef004c03b4361802617921a7c0130d390b3e00985e2858f004c3854243802627aa08ec44107b103f606a80fd00ea255408a882281fb035403a80d500020d2c07e82190ee903f607e800101aa11243c5876f0d7e045458b40fd81aa000435f81f306962aec07ac0010ee901d63b880010fa901be271848908e900be0378361005e01be1888c810f2a169438388f1096a01b42dd80b70aca109c3e8406d896628aa017c5cb07c208142d287070cba1d8a009c01300da21e2009c02f10de10842d1801310c201bc16784b3058e2c8c3de86d10c2221f42e385c3107e2e3c43b406f871600bc437839b04861dfa009c0130fee00bc437806f07362f043bf406f8a8604741a7402f883e107401784e110c203d4438806d10f2153c3bf854b085a11b4037841b079a00fc07e87bd15c6115c03a86ca8a9f1384036887900261fdc230c0d90936103a07ac06d10f21204270886100261fdc017841d083603d406c860d08c212bc1cc8b9f164503d603688790902004c3fb877f0a9e1ef41638aed01e9153e2708861007e1384430806d10f2107420d806f07991386270854b80da21e41c5c013071513860368879092e0e3c036887903be047608e8876805f0b3c2d3887d099621dc38686110842106c017426d887e0dd427083b704da3382289c31717690476210841d08360472287c3b717fd01b603684a887171fdc18188108597138c23b428f8ab20a3a002c2710009038e1bc80e2858f0b1c1c541ab83560b2a21ec07d087913be27785dc8a1713bc2eb44a589de12920dac4ef0369134627784d08a0b13bc2ef442389de108a0d9c4ef0365134e27784d2801b143c00641ad835a00320d8c1b1001906660cc800c833b0674006419f833e0032270c4e1001913e6285800c8987130c006447d88fa0032244c48900191216242800c893f127c0064445888a0032220c441001910fe21f800c89c7138c00644f18a0a0032264c4c900191336266800c8997172400644a1899600320d2c1a5001906a60d4800c893b175400644958b9e0032249c49500191246250800c891f17340064487892600321bec5c500190dd6248800c80df168c037800d0c321b3c1be4073893a0032009c01310ee170c43e4013802613943de4013842a168c0098323063e0c343bf883f00e621f2009c01306ea1dfc22bc457073621ba22bc38b083e10745fb8871085a11b40728553102110b62d1806f001a1ae4365837d95c6063c1be439b80020df641f85c710f90dd6009838b04870dd42db40138842107420d824300da21e42e785d10b86004a1bac41f083a106c24d848f094221bc438800d096613e2167c06f00190b1e210841d08361514121c877023b15644a1406f80de21e2036c92500d901d6474806d883a108429540458b521c444698ac5096e063c38786d315c617ec578899105a2) (ReplayFast.packedGroup 6 0x48c17b810f05d5048e65888a5087e05a208ec087005606b408e8123075e25c20cec2ef0512021c015867882630c046d589fb02d60a240154111873e16ac38380a991a20c046208450809f229c088804f091202a4449404f914e04441df8449060212942d6804f1b561c440ee835111a61fac533812195ee1eb2088c30110da127c24688930b5a1c4438788d30da603fc08881dd0fd6299c51787ac82230c04436849f091a224c2d6871111a61c3c36980ff0e0e25d430f876901f21d4c1128b930c6226bc26d83610bfa359207fc76905360a5415387eb14ce1eb457b8bb91255029e03388a70f9a217c07c81cd014e21b407f849f0b5a1c4438388d30c3e25d42868b311a2e2e4c02183cd0bfd03fe3e68067014e21b40e688a70892044409080e501e2224c2d587050e221c1c35c861f12ea11ac68b83af00660eb407f8521047e0e64264412192ba1a5a088c067114e16b4388861f02221f34018830106f2045c0198d16822f048409180d5087a06d2088c7cd00ce229c2d6870712ea1c4430f87050d72029c43681cd089203940788d17112600cc23583af075a03fc4af823f0732167c1ec40ff90be0ed420e868c814f229c1cf81cd12bd013e02788a680cf019c05340a986020bac34b80b702220bdc5c3820c814f168c18082410fd602ac549406780621f3403388890d2e2f042a188a50b4602a455d80a70fd602ae19f8836815307cc3f580a793ba157436e871d0b4616ec41b84bd0c961eb2033c5a30602036424d8b4b08c2019c092802b0d2e2be41b3883680cf0c0406c8b4b08c2077c45282a902f21a5c57c81f306a21fac0c5838280630c0407782f506022a1c1b48838801b003440387fb00620df4265880510061694383897519f2156415d84650a36011c1cc839f0fea127c22081c6801b00c415d84650616029c06b8739015202ac077810d02a6156c526819d022e1b0c2d1823504c2124c03382cd02620f6407f800d0b7e201a033c0af122a019c00683e70b7e13aa11ac441088906766458804823f157428e89771719045e526855b01520c2c39c80ab01de054c3e78205089200c411a8291059a0f0440140ab815200c4249830b0d0a25fc09140a9808e156a053c03109260c2c05380470152021c077819d023d02a6403830b1899029e0188493061604940d6855a8063201c67c803105c2201415d847701de119402380a7081a10541e28803039a35c43e740a7808e0b8440282bb051a11dc232830b04c21694382870d11d2184405387f5131a07ec1e282350f9e0b3450840a7808e0c2c24c83dd0e720814053403185c2201415d828d08ee03bc232830b006216943838975022e01342a3880319f202a42f880d70e721e4c361815303120d442c987ce8153126402680a901560f641cc85210e7207342aa411785760b8440285a50e0a1ae423b80ef01ca1cdc23287f50896200c20683b108da136c67c8089022d112e3fa82e1100a1694386861108ee27643e78cf9078b03bc185804702a61ce2170c28d05760c2c225849b17a20f143fa8803076210c42ac8ad104560e642838792851b11dc39c8205061603bc17087fb100e33e4023853b1006022415d80e50e6e1fcc232828d0fea128c2a483ad04c20ef2170c47709ea0bbc170873889eb0c2c62142e18ab6011c23b87fb0576201440380e501de0c2c361815306a21f3c27a880305c20ef432e863f039a185227ac5a90aba0a8c382870d0b261ae430884f508d1156e403830b0a6e310a146c43105760e7c14685670e32156c2f18bcc88ef0c2c60d42bb8cf619c20a4c1490ce203c4185848913f6081c104868512fe021c15d817701c211da342c0470cf306b40914149941619c200cc36b065e0cc400c81488ce31a84449830b040a09ac41746518b561c244ec443784c20822165c48905950ad615a8d3e846721b421b863f10d208cc0e6869303de35c43ec42338466081434942338c7e168c1858131046518fe31f87f50ca21a4a32ec555059a33e2328c1130fb20b4c413463f92a618fc1858693040a27c231fc04719f221b2116c00f038a08b2222c4450261045e5b88117029513b625984ec8c2b0ec42358615155d18d649385a48577013424f8122845b261c18582bb045a011c4e58a708c5322143d085590c3312e42dd41bb8376003a307c1ad033a021a306c85b0ec2044c3f3810311c61ea2081c5a70e2219bc16b81eb03ae040a303c5a90b9b1c44383866f003723c42e6801a8207040c11b41f9893e07e2302c7810eee21ec3b6409181221e622fcc7b50f1e21ec3e0415f8bf20ce40af45f996b6208a2f8c04d093204922f5c973001d17963f68c810f29178e14c8b7e850327642ae82810ded17861548b748bbf0c141048c688bbb101c22d45d7960e146c59883a30af512c6258878d05b6060c2ea87ac89630c6c2588a928bab326c007458995261faa140c975150908de2d3870712ea23c446c851b0b7614c405e83fd08ae1a22028c85f0ed2044c3f5805113f2040e2b18d290025014642f876911c2075c081886d051e014445241038b4e1c1c4ba88d90a3602f422b405183c21f3412485a70e2219bc0288ba70f1901462d387110cde1fac1618547009a20841858237039a0b5a016cc33104200b4081878d00022224201800f040a036c3d6818305fe0de42c488a70502))) (q (q (ReplayFast.packedGroup 6 0x1b4c2c88571088e24ec26c81dd00c614f4484879281df01bc3f8880706fa1fd415087b10b86200c3f987ef01de1dcc000818f0b1a1e4c29e80630317062c59c40ef80de1fc440387ed0fde0dac1be87f505421ec42e18803194e0c3c256826b1356135414180ef0e5a0b84215820b0732101456042e18ab2165c49686f709722fe46d1420b861e1fd450982f305ea1c04077820a859b0174305839a84f712e413d42a18b4615243348d6b0b6d0a4e29b82f284171ce4105802a84f706244994149896623444ba8a730bad01be2e38806807300e42be402980de169438288e90e221c1c4ba88d31a6a263435c89910542159428e81d5005101be03785a50e0e25d46d6899080df058c1df85ab0e22234c2fd8d3513220a8c0378149111e224c0b184ca82930a8c0b183bf01c205242718111099622120a4c163077e2224070847d08ea11ec27880e51996117a037c0e102921dd4410806f102d052614981490f0609ec23a84e30f190a4e3e1876f156e1f0213dc78108fa1e0a0c8c149187e1dca0b1c5a50e22234c0b182930e0a23a413d4163855e169438288e90e0e25d4388861f02c614ac29683c31302064432185650a3a07541004191855e0e541ce83cc82c719441578395073a173a091c18103220e2a03bc645024500a61d8852b04f200a4091864700ee11ac0b18a6e855f169462b870684f709ec1bf42a58c0a1dca13dc27b175d0a3613b82008513048c02086030c8d096e297852b04f2173a0f2c3ab03ca26b2126c1990985090615289de846b31ec3d84223964e202a109c0a9103d083625c86de840705c4269407180e2169a0cec17b0841027604e857c82ef064410141218b1e09cc157409585e21702031c0630fa101c624887068093127c03e8049023a23fc092406380c601c43e7809507c2018c03887cf02420ce43e9412180e21f3c0318d471609025603887cf00c60e240bb8b0480e301c43f54075948601d2038c06302421f4c038822d02da1dc44d9879080e3048403887e70b4e1c1c65d899a80eb1af41a740718b96018e031807102860482038c12100c61ccc03a8771012a1f642d287110e0e19bc4ba8bb100e227e42ac81d708ae146a038c7d30faa018c03a8771012a1fac1b587d70e6604842d287110cde2ec406586ed0bf6234c38288e90f5e1f9c109819d19c601c4106824d05e211cc1dc420d8a5a30344d7419d83f614b4104414788fa116a04ac3bf00ea1dc43d787d50242018c3eb8733028e16a43f3871111a619bc2fd8bb1019608341048071012a2c540ce4095824209c4168819c80e3197c03a87710faa0484399854f13220e041588351012a01c2106c5a90e2219bc5d880cb0dda234c38288e9077e051c16b81eb03ae0d7c321820d0a5a084e2ba827b04e60dfa106c20104ee0fca0abc3b3024714ac2978279040101d63f587af06161f4c1b58d0e80e32b5c084406382461f6409081570ee21f5403a87df0f9e1ccc3f580830f22060c031834d06d601c43d785ad0e2217ec4c88a1b038b09c401f82a7035b092c121406382ae1dc43ea80750fbe1f3c04187910306048c3ec812100c61ebc2d6803f0e22234c2fd861f144a28340848351016e039417682fb039a2aca0abc7d50242048c3ec87cf00ea1f7c3eb87330602036438985e905d61f840e687eb01061e441a6826b0d2a07ec2d681570ea61c1c3878295161225d436987e70a3a0bc42b1839b088e132c2708c0e82ef071439a41238faa01d43ef81770ee2048c0d687908247048c03a87df0f9e1764489412382461f5403a87df02ee1dc40d6c3bf024203dc3eb828f1b79067626587ea82ef188c3e7407580ea1f3a098c49f033901d63f5807506d61f4a03ac07506020bcc0e487348247368c3e941218fa205dc3ea813102461ebc09087e7161203e403a87df04b6063c2778559035a24cc04184b90f2105de0bb87e8838f1564460897505f22c1c22b8c0282d7178453d4169876211ac53783cd01d62fca098c7e902621fa43b881690f5e05ac3ef81210fce1f440d6855909662efc2dd80b713a506b627287ce82d71dc43f481210fce05ac24d82aa824304843f4416b81ae1e4406c87cf016e1fa40b487af02d61f540bbc5c70fd505ae3f487eb06fa2c0c31d41698fd205a42a285490fce1f643f585c706fa16bc218855917b61f7c0b58bdb05561f7a0b5c7d501ae08ac3c841698fd20c8c12d87eb0b8624c43f387df17b6156425987d90b761c7438f86dd0c22255c28e413186fa1faa091c6690fd503c60788483156e038423c8a1313f605ac1448177005504862e187ea81531f2c63680a8822f0e4c285819e822311f423a40a98f9602a418288a701ff09ac41b40a9909a02a43c58053114d02a63e58837114e0c2c636826a814f0b0c1f7404f809e188c44440a386021224051404f8f9a019c45380310602029c02781230b5a1c4446980a906a203fc44980a301aa048207fc5ad0e1e1b4c38888d301fe0dfa054c5ad0e1e1b4c388861f11a61c1435c870706020de46d58893015203fc088886d022e039423583af15b60e642d687110c3e1d4c11181dd0a3200cc3f583d914ce10ac11587ac822f0c041098116824700c43e68067014e013c4538301022221b409888930b561c1438386b901520e6408e812306020bcc1058696824704c41808351033a) (ReplayFast.packedGroup 6 0x33dc4364043842a170c2c380430506019c60f40438b86208402f81e111ba170c2c38c1f09be158c08981e110be1da407c82d70cca19b433588cb11d218dc2fb867f17260d3c30085b901e222241cf83a510da010c0d782210f5a07fc0c480cf04b710b457b40f1861e170c42f858703be03c443688930762096a159c2bb102d0a36588852484cf031446a41f38efa000443141cb83e21f2204cc5a70e22234c1bf88e5181a026460240fd83820a3429640df817e113a055c33f023a208a012c025015603f406f831b0b462bec3d083e9106d037e01280fd06360c5406f80aa82df202c07a881481fb0bac007406780ce208207dca37178502ae05580fb08a21aba07dc0ab067e2022055c5a301562f2a050c189071d009e2c384ee804b168c05580250d2e07cc55d8820804b12a401382b301b2003c050848104a600941818579157a16fc5b683d101c100962408be701c2009425540a18b4612a407e80270566003c0e581f301b6170c17582e3106e03ec0b7853507220f14050826685d7168c05584568567117c23184970b660bac63082b288b70aa45f8441181b21afa07ec37d01f9097e11e800e81fb168c2e9883704be0cfc253832a81bf03f406f425f8b4620dc19f825f08920b6c18d858884bf12542d188a5106e097c3e6885f08220cfc444848708b60e143d6878d123e19fc31385590b1a2f5c01f8a5488c307cc007445b8942036c28940638baa018a1acc35900c50ad615a8062814f029c03144118962018a1f4c41100c509261f4806280430084031403d849200f2160c2c100c5115e536806282a7054c0314451934a018a10cc21900c5074e0e98062800f0924003444b9342018a131c26300c511164d88062835f06bc0314115822a018a21ecc9b00c5109e4e88062883b2724031441596ba018a206c8bd00c510163a4806285a70b4c03143f3954e018a15cc2b900c50fbe551806287b729a403143b3938e018a1a6c9c100c50186030806285930b24031423d847a018a15fc2bf00c507de12481f684cf099c031406580ca018a134c26900c50d2e124834c869315ac03143458ada018a19fc33f00c507be0f7806283e707cc03142c38586018a1a1c34900c50a4e1a18062847f0d2c031411d868a018a02cc8a500fa228c2e3807d1146221442580010f120c6c02c898b106d0166442807d023a207442588a3047e0164055c0ab00c5016642587a9031200043c481f10f921d8412482270aca07741a68427095a1c8c390888f11a6186c369892b070601641278275177108fe0008789063607c455d89a91a561ea403187630aca06241138af9084e0d4435a420f8aca09ea08ec07d0147228c1be88a480fb22141d983e70f1216b438287110e0e1ae430f88a5103a07c43e48bfb11e223442d18301150e0fbc55c85bb0146223c5548399073e1464434849f023a01f41078293047e09840fd84d707b50fbe1808063097a1ea460a8a6687cf0f9c42585a70e0e23c43c484b30b7615941e0c063068a0f021f3c1f10f92216c3b085ad07c312cc38388f11abe1c3c36987110c3e234c21485bb12322e4c1a7857d0a320e941e686010a06048c021829504490f061898d2a876716b40f887c90e0e25d45a88063168e2214000884b103a0dde5d6806283e32e8c07f88a3076a1d8c1bb8789062e07c417580ff11460f041bb878907661ea406c8885079312f454543c186ee1e241e4880307822d9c41a43d98ad226b41a743c981fe1834451437781fe228c1da80ff114620d41d987a910b60f2442580010306169c383897511e20ddc19f80630e3600a42b281e90a360b1c2dd83fd17050f2641a83110a990f1631080628783159403143b3914a03fc45183b50766212c1a3837787820dda1d9c3b30f120004442808310390f0607f88a30c1a200c17f881c876703fc45183b301aa0ed63068802876703fc451860d10062074617840281c7038c03140ff8b4622942b78763103a081407f43ad876212cc1cf844d0d5a1acc47485ed11b60f2452583f904b5097e4da8062847708ec031420384be018a0dcc3970a5d01d6478807481f70cc419780fb0372080c2e04145828a018a1acc33f02890296104835901490eae541877282eb05d4031422b88621564115438f8ab224cc1548d670edd0cae19582e684e7165c139858e816b0a0c05a4389801a1fb21b4c15f05d10cee29e8062804f0cec03140238536234c1c3818117260dfc30f81d90046087401382428047008c14d837f03b209dc1b4866b05ad0da60ec85f7043d008e5c9829b06fe0e1c0c0802304850d9e029876e86c30c6c5da433b80be0cfc007823d0e06150217dc0110ef10bde2d2870914f50a0e037880681df0e7c540406f80de1dcc141806f0ee603bc2e1880317b60df2077c7f5094603ba141c7fb09360a0a177cbf90ded01be2e3806e85c330345e68a6e8543156453d406f8fe200043fd806f092e1fd40b5848684170cec031406f991603bc141877302d601bc3f8416b8416200c2ac85a306f2063c27786690f62329c0b5428381de1fb410588030ab2322c5ed84310ff6201c2e387f1001a329c53d86f712ea08ac3c980d717de1174257892c8417170c40340ef8fda03bc3fa806f0fe20e3c18787730b46201c15087b10b86200c6538c8b031e201c2ac8837178619fc34086830c22)) (q (ReplayFast.packedGroup 6 0x327202ac00107c100be01784a880931c1c46887050d720124043402f805e010c3d585ad0e2219bc02a870711e20b5c395879b018216ec036c4bb002500be02187ab005e01542ce402f8f2a01b43d18793005e1e64000876d06021eb402187ab0b4a1c1435c879704d626ac0fd80e50c6a11a42b88c5a80db00bc3cc80010eda01b4070879505961eb2036c793005e1e64000876d0f2a0c040188dab026227ea02ac0430f561e6c39585b900aa0ffc3c940558f5a0b542b287970f2a0dac6d18144805f00bc02187ab0f5a123c25980550f26172c55083e6805f010c3d587ad091e01543c9879b0e5600bc3c785a50e0e172c3d485590291015602187ab0f361cac2d685cd00aa010c3d580e300da1db42d6879704161c1c468890f033e0ecc3ca406d8f2e082c0cd823b0dde1eb202ac79704161eb402187ab00aa0334036848e80ab1eb43cb876d0f2a18b4183805481270d543ca4043806a1ea40498283004a1584021878f053e077461086e30c361eb42e38799023e15c43cb824f0f2a111c11c821681cf2b542598b588127010c3c7803509ca1ea2037c55903ba03ea021c5a300860c8c18f876d0f3219a43d6404381261e642d187ad0cd21db4077849b00860f2c037404381ce00d43d485a301261e640778bd10f3a1eb4334876d0ab2126c14081050202146c3cb86dd0e3a1be42dd8a7b0522256c0218262820b07bc34d41018f3a0e6421885590202003c2aa879482030a444ad892c81df024c3cc80e70b461eb4334876d0f4203bc4b6879c81df00d45ed87a881cf0df43d640c982be35ea049c5c70f59010e11e869a807316b43d540218042010c0c287ad006a229c04987cd005a201c01c85a8812700d445380430042063c0c287ad109e16b438380c9100e217c3b48d210aca052444483ed1041010e01a88a70042039c3e680430b5a00040c188890f5a024c4038bfb00c5039e0108035114e00b4403849d109e060c2d480938f5a00e6388866f1072240c15b4021804200d445380930b5a1c3c369870712ea12dc28183f91b6100862c38035114e008440380930b5a1c3c369870711a21c4430f85fb005a1f3442f876901ce2e84259850314e615ec25980ef03a200e2073c021006a229c403809302022224410810501ce213a082c0f70f5a10f434b41018aca00d44538021100e00b463d87cc81270084403802d0f9a00d445385ad0e0e25d45a88021100e024c078c82101cf34541bb4093909e00844038035114e16b438888d301e21eb41c38093005a1f3414a8035114e16b438888d3165628943b4824306a21c442fd802d0f9a1da40738839038a02dc19f886d07de0dd4203845e81e300844038093006a229c01687cd0b5a1c44469882107da213c69a8062804300d445380210b521c1c42f876900d503262d487110e0e19bc4788bb113661eb442f876901e2032441c82b707b20792078c2df03b23482010c02101272224000804280430084021c49d109d00860108035114e21b42d2871111a626441c08a83006a229c2d287110bf61da42c38043018a3532021c271141a042c073803b0a51008601a88a710be1da41df80430042119413685ab0e0a1c44474866f17620b5c0f081d703d60d7c346864302ad010e01a88a70a8e16ac1ae87cc8043010c1ba843f00be1c44469866f012603143d6849d109e0e0448180211071024e2fd866f10420b7c08581cd03c2079c01987cd05860f7421b823080bf00d412e404380860dd421f8035114e217c3b4858704c20f741eb85ab00660e64382871112be23a433785fb03c2075c0f58bb1021617bc2f3835f0de6197c321849d01fa026442740438a2e0dd421f83df0066010c02f891d03ce0d141a48c7080bf02dc06284b508b9010e1ba843f006a229c2ee84090b4212741488991109d00d62e1803514c2010c04985c30b0e307c02f87ad0f1a0a0c0628495031e1da4133867d0c4a363c512838704e2090c065c16102ba0404491821b1371024e2e180350606208202fc4950b0e307c2e18043006a03c402f8a6080d723045d8806a80bf0b6c44984810f1a017c0658283004a036c49b80928197217c3b480ca80bf1e3433e8b3900bd03c660f878d031e217c3b48821061a0c0c3e6828303c202e414a80cb0cfa189436682a711f206b40f0803f11c2158c5e6857d0a01032e46082f900d502e60c78b15132a19f405c806b918223c406580dc80bf0cec02f40358b0e307c02185c305b61e340ef886d092a00d4035803f10be1da406e872311a617ec58a88f91656092c14a82ce80d700d424a85c300861e3442f87cd005a0a0c035867d11e2037663e834e80d7197c2c38b1511f209c408982b100d619cc1a940358b86010c16d81df10da1e3424a818f10be161c06e80f10f9a00b401a82830cda19ac36988db162a23e408d8271073619643318105048e0ac2082c271020903c606e85c300860b6c0ef886d0f1a125442f8769007e2ce40128283039e16c43368b1511f22cac4ff82950496108206ec5c300860b6c0ef886d0f1a217c3b4867d0cfe230432780350f9a00fc4c08025039e0a0a01ac5c300860b6c0ef886d0f1a217c3b4802d092a00d40b5402186a20082021c4950b86010c06e85d110420c3c6c585b68087010c2e185870ba2217c41087cd061e151415d8d8b126211944448261075a) (ReplayFast.packedGroup 6 0x146c2dc814e80130d4442d839710aa119c00884d9012a0e540048d5103722e140e08d870401047e1ca847f023e257c6a881b90a362e140e6857103f6155c3dc85470b4208c421583d30dc9047e23f83330a1e0edc20584d901ca1404084842b155501ae03b818f0b521c4438385fb15e201aa03bc0770b521c44337890311b20314333882480ef236403b85a90e0e23c44ba81370002004408f82d50ab2132c1da417d89c600420b6c29b17f2302a0b5c81f1b0a20da0aac155003105a619d883682b7033c46a40d1806a161c644408d8f6e00043e040058e4e1dec0028789006a181c3c5400582d21c8c33780d10ef61c9c06089ad0546006c33e837f070e056c37b8561011a0014167408d82d21c8c3bd87270c360a8c00d867d070e1584046824482d30a8c393877b003619f41bf838702b615842dd8bcf0a62106c259863d0cea08440c9401b9182006a0abc2831009052603e83b4826320f4037884a822b25644834107909a02443db40cd88c60bb41cc80cc820b00d40e540db81b60062041c01101061edc17e87b281071dbc07e87cb06f2000407b83270f82020c00c40fd9a22041c3e080d7004a041401a81cb0b4603f425985bb0e3a1b745028c20820f035c1c2810713120b9a083c5a3062a0452082c0350ac2072a06bc1070f96035c3e0810500220df401280350396352c1b08509039a06c2082c107020a04563db83670021041e08a8106822f172c00841158f661ed419f8d4b022e04543b741178f6a0cfc2b280d70f8203641f58812822b03dc0c18a3d0126072a085c0d90f661a5440940d781ae0cfc3da40d781ae352c2d4870711e212f44db41078f6e041619c87b481af035c07ec7cb01f70df400840d78f96009401a81cb0ac212cc2dd871d0e3e1b7430880d70f6e0004113876f129616442b88c21039a03ec6a4801881f71f2c3db8011006a009411381cb0ac216ec39188d3026e06241a5838306a217040be800e81af0ce441b40bb8b8e004204cc4b30b75024e265801080f3069400c405f99ae0062028c4e50f6d011625784b908ba010e06b8018804f0d0c00c4021822a0062008c05100f2010c4108011015200d4277401180861f34410802700421e34008880712060262010c011100e01e442780510086217c010818f05a2072c2d480bb132209c4022814e804f23043838043004e017c0e5402780a2009c03cc051008620843e6822d0f1a00840e5807910da10c4008880701f6024c00c40fb841a099c366407980f2014402188210f9a08b43c683050022201c5e88cc4812705b441c407980a2010c41087cd045a1e34010850a8093127c0268c110091014600888070126229c41c85a90e2219bc028890300f1032625080188127024c064878c81e3156413e40c98022201c02187cd1042044c04cc83905a61a5a049c0430f9a208418680f90ba6213c16d848717a210cc2db886d148a024c07c85d3109e0b6c24380430f9a208418685b7148a32e2049c011100e217c16c86650cd6232c35c88db0e3a146c2dd8399073a12bc0b48253112501de06280188087010c0088807114a00d41e74075881a3112037c29f0ac229ea021c01109ca201a016c8c100e90046008802d0f9a010c5fd80f1109d013e06f8038808700b402788890002010c3c6406786760062027c02d0f9a0044027878d0042229436d8011009e1e3401088a5005a1f342d6871111a6247c031c0630031013e0168043809e2082008c02d114e01bc3c6804300ce0042037c06f114e333c4538035114a00b43e6802503ba01bc14f876900022fe433e864d0dee2cac5878387123e2ddc0ed85950bb606dc1fd852280df229c01a88a5004a00b43e6807700de213a03bc8a7004a00b43e68077006a0c944524077914e0c5400c8347128e1a5a021c5d3008600641a386768087009401a88a50a121c7436e8025005a171201cc5590bad00be1bc831d129e1ec200cc01900721e3a00cc0190f2600bc1bc8311019100e63ca87ad00321e4c03b87a900861eac2d687110c3e00bc17e8b1303f608a401c401980321bf402187ab00ee336c3d44019805e1e5c049801880ff082c198401980ee1ea4017879700861eac2d6870712ea1e542ef830511860bcc15f820b040e006408b40778f5a172c0174039964a22ba017c099005e00e438388f1136d00be07d8105095e026402187ab095200bc3d0879b00721c1438388e912ea27bc28e851b00fe07541cc83fd01fa051c26083bf0f461b0467a8076820b026402187ab09521e64017879b02c600e438389750a3a146c080c1e901fb0ff41d34039808600e207dc5650133026425487ad0f2e0cfc082409980861eac25487990f361e4c2d687050e221c1c474866f11e2042c07e80dd18fa19141cd83cd0cb21bac07d85bb05ae15640f0809881f7010c3d5872b0f3616b4383806b0eda23c463e80dd095e16e402187ab0b5a1c1c08089750e0a1ae4254802f0f421e6c395851d00fe146c0838399074e02c422e83bf090603ec3d140fd80861eac2d6870711e225d4017879b01fa047e28d85bb02370ff420f40fd8f26010c3d587990b5a1c44337870511d212a43cd85590ac60e6c1e688fd0c92196437589f9013302640eb80fc821702dc0804105858a1e52080c04311b21eaa07dccf508d503be15183f681c70a1c16740cd839a)))) (q (q (q (ReplayFast.packedGroup 6 0x7de049884a834b06940ab80b901f621343e580f903c70a6c0ee8b510dc6234c0f18386834b034407d81a50f9506860c484b90ca6348c2fa83f90af900b62d3802d0e0d06560d08195010e040404741f582d20fba0f7c1a7032e023c043401980c2055400c812f09a2097c1f941e5857e0c141c9410f8192124c021810e839f10c427d4065839e01940aa41d3834e0e4a0e3c3570256021a0dcc16909d106de0b482f4836306c41794007808e05a40a5832f000e0bca015c12503ee00ac0d88af8832730dc17f800f040a31640e941738376054a0b5c1db0e25054e080812b066105460308086827f035417240c38c56030a098c1d50725043e087803682230fd407f403b81b600ea087c41302a903ae0be811081d306e40db808681cf0eec104822e812305a409b407780c20542028c003109a169c383883b0e8600b40484003800633aa01dc0c908bd00de02180c908b9000e01b800304461edc60f803b09ca1fc2001cc1f00761fc4028880b006e000c01e8c1f0ab22f5c070803b0fe2307c05b80f103ce000c01e8955061a25f4361817302a6043c520819316d900ee01d87b7006e22c441e8003007a0bec60f840f01b610d4667403b804a000c01e8c1f16a21b7438e880b0606039c6674037806e000c01e849709020ee403b803b0f6d039e28480e680ef000c01e8487092e00d42d1807702ae0094177813081cf036c1b44077800600f424d8779092e20f401f8c1f0ab200dc243843109020ee43a181e1038e193437b82210b1e07ec2b8880b061216d4566403b90160824288816b082d00de001803d0902211424b883d0762307c243843109361de441d874301ce03ac074813f0076157c4a082cf006e01da01dc003007a12044228497107a0ec434788e916aa307c001803d090e125c41e843109361de42408845076204fc075880b10761d0c0f28421007606345bc84d90296208a0f2c69111e22f4a0a5c169002104fe001803d0902211424b883d0762307c2438431027d039e001803d0902211424b883d0762307c243843101ce04fe2b9814b0dea156413940e7800600f4243849b0ef2125c41e8481108a0ec451f85990e86000c01e84870902211460f8497107a126c3bc883b0dd21bfc37082a117da0e741708bcd08421ae40bf86cb175101ce080813e800703ec03987b700061fc460f855901cd04fe0b484d480e704fc00187f100e62f745e341df82d20cd20dac16908b102be0d4804b08820184057407380e6088a001c003199e307c4058bcb157602dc0e684ec80070bec667800302bd04de09b834a836704dc0da414d826e06ca00cc14d003105460a8801883b708fc00c4199833200620d4c1a9003107662668018832b065400c4197832e0062030c0610031069e0d380188343068400c41a3834600620eac33d003107461a3801881ab035400c406580ca00620e7c4cf003104be0978018825704ac00c40118b8200420e2c48f002107061b6801083770dbc00841b986ca00420dbc363002106c61b88010835f0dcc008419f86b600420c9c5bf002105d6178801082d716f4008416986d6004208ac02502e9000e000800281ff0e541d340cb804a34b205cc02502d501ae01a80fe807b00f44214053835e21aa004c0090022014c0cf811502d200640628267019619f45e18b15165620dc096819b052a01ac0c980b9114504560cf818f0012004408a805282d300240b441af806a21a20cfc01106fa067a0d6c24d0031067e0cf80090022014c0d2c4e51145067e00480d083371d9401a876083270024008818f00a62b4c01a88cb0cfe1c7458a8b2b052a31f419d8b2d0032032e133867d11f22c54312818f001200440658052817300243b2801100a60b5416e80d105be02e433688cb13460a9c14a86370e3a248c63e815d0841058e3c580350f1104b642e803510b5023e0478010823f00f425985a90e2219bc2ce8919153e1fb401e80010ee6167400687b10ab200f425985a90e0e2344590873700a904061498018808f0d0400c403d8022011c0808887006a221401e87fb06fa058c43189d9023e1bdc0ee88f10f8218a4096883682c70404443803d0022058c3e086691ad625b43c04163808e0404443803d00220df43fd8035110a15744f786dd102a1c7441b82550c5100f60808887006a2214023855d06f200f442981e711861b8c36e861b0e3a1be412b81630b2e03c42848167802e059a0b1c1011299047e2ae8c3b13b1040602388530952047c0b185ab0e0e23c44ba8565037e147408089b6823f047c0498148823f011c15188530ea20fda047c23b1379011e08f808f0292011c3e0801109ca1fec40a882d067e0dac2e4408f823e011c3e080111a3e00640a187fb0996053c047882c829f1c442d4408f8972062442988d30c72363c57b8351083a049c491813d002e232403dcc7d0599011e0478781002220541858cf900f6011c0a986aa823f0044047811f08aa205208fc781110e00941418035110a13943e0832303e9038e2dd892d0e420dec2cd408f802203e40478887006a19a40128283110a13941b3408f905a00243fd833f0b92023c00840959a3e006203bc1bb0bcd01ae0718582801300040358397072a214c038885b00ee0b440c789910b520a4413887050e221c1c38786b911d217ec4ba86130da6002408f885113ae) (ReplayFast.packedGroup 6 0x1e409b8169184d01e617f85ea8097004c3ba802b00921dcc17f800500ee003c0258d9b05fe1194075819101c20b9c04884e880971dcc17f844905490126015800500ee004c3ba8113001f01243b982ff0326003c102874d18b203ac22283d507790126393877b02060f92009c05f0056004c1c48005092601dc015806d00e22a841cc84af071a1172009c005092600ac18b80d91532117c27c8124801b076c06d8114800f0854109400580be00f4000802b002600340028773015e08240f9807902fa121407a82ff012e031c61f8087057a029402581f100920004003877680f3017c006803d002600040158005015e1dcc07a82ff00da13dc3bb8169008e0322006c03d001a004a024c4bd0aca0a8c57f892d0e2e1c8c38e871f11d2234c36e86110a362e341d18571066e00441d783510a5e0e0c2c2817b15d1003603b805f005601e410480a3001a0c2c04b85a9009208cc0dc8826814701dc015827f00d901e6036827f0fda0c5c27b807901aa07e4104880e80ef00ac10a810f0539004e015801300db024c0f840138026017c01e80010056028c07d813f0b0e01b461b82ff018e025c160808709ee076c0d6806104d2080c1c885510d7e0fc401081d9026a01da036c0010e4e01b43b940fb807a02be00080fb0f15004e015805f0146119415d80fb103e00f404981f10ab2119415d83c901e6004c3f640a3807a000407d809303e2028c3c585590b521c1c5c581f30eee03d40b484f702a6030416080ae8147085405180a90b521c1435c8755028a13dc079414580da0032051c81f09ee03cc051413f81ea00f2024c60f05760c2c024406d8ab201b2087c0fb01510306080820080db169c388866f01821c1c4ba8d5d0a3a01b454540f3986e0c5c077c1db027d028e2ac85a70e0e004c3f78b8b0fea040403c8173011e0b04043806108822a22009c5590b4e1c1c4ba8d5d11e21c44337873b018214745e7801280bf00ac02f880b01de024c0f880a305fe0cac4aa813702d21b0a051c0370e86028c3f840ef9016017c01581130fe20bfc0af832a819333040db40c7835e03ca02fc02b0073017c055803880bf00dc3a1883b0fe2040c02f40a38ab227e40eb81eb046d025e10381b080730864405402d81aa253c172402b807200b43db802b01f6024c3e581cb08921cbc3dc80ee805700e42b2802d005600f407d84bd15161f2a01cc02d0f6e00e43b780090f6200ac0c180fb0f96035c4728351028a1ed201cc02d01f61f2c0158039007a1cbc3dc87b302061ec406b89be8073024c0e587b903fe0a3a016c02d0072031c01580c90146025c0498789030607f4472835106b220d204bc449021e05543bb8169012e0cfc683415585520cb2087c2a9065a1dd2051c02b005a031c05180c901f61e2c40f891f0cfa2fe4076c83702d20d62064c21b01da032410d40c78072031c08780d90126055440e881317f630520aac0d909260aaa0a4c4bf0ac62a2a099c4611025043e01680c70056032407640d186ba1fb2064c5a70e0e23c438888d31b1e1c34308861f09ca01c45878a171aea290c3f982970339031e01c802d018e028e06880a2818f124c15484e502ae03ec06c80b903ba2fe433e864d070e08940bc80331b12049201cc02d005600f400080390462031c27b810e818f12f44db82590e3900e601c803d005a00ac049805909ee02e42b2829b03ba12f422d8aff17f2061c0bd87230e3a193437b861b0dba087c200865b15d100e60158093007a12f401c814302922a6c3f9828e807303ec0ab84e5191100b601580390126212c01b8779018e00b40018097104602ac19581df064d031e01b80bf897a015e0638a2a807300ac016803901b2024c425803719b60734409880a807300ac01b883b0e8600f4049884b097a28ac2d480bf0e0e25d401c402d8fe220ec01b8743005a07da015c0570f6e00ac3b780090f6203f43e5808d0192036c06b80930266072a02bc21117f600ac01b81a502ae08440f1803d01b603242b2829b03ba20dc023805702f206640d48387010e19f40e086551399015e2b2829b03ba0554176805704ae003c32a81c30cfa20dc6a0832e83c700040f14211812600ac1088223045e00f40318b3d09ca1832118c0930f1108be00083e48447024c015821110962d4c3f881db044600f406480db0267118c1768399039a04ca111c44908e22c5a108c02b01a200dc108821b834a055a108c10f007a032401b80db03b6009422f82ed08c61e2c4518cb306ea07341cc82a90a3e2e0443541a5801213940b1410f806e00043c58163004a13940ab40ed81260ed201bc003109900ae03c80f901da00dc08981e30f62035c0d2803d092600ac08741a581260692104c39f055d069622480f901da069401b81e300f205240ff87bb093e00ae08987b101ae03543d98301006200ac1724037834a082401e8493006e00ec1cc809300e20ed2104c1a50412024c38a82110e5e1ee43d889f903ae07ac2d38a8b0e2212ec3378514842303540ed87130f65082604981a5089205241048cdb039a084210bc1db0401084606a81db05ca0c0440480d507b508260d284490292139459e4201811e05cc04341ff873e01c2076c1a503fe03b40498cdb109507fe0ff87f103b60354100880a82a30554047817302a10806180853305c907fe3db81a516a6)) (q (ReplayFast.packedGroup 6 0x1ec406b80fd01061f2c17480f701b5000e008800500060054015829b041d00ae004800501ee055c0768025103d00560088003000200f4002801517f6018c0c785ad0e2217ec5fd85a3000200f400480f9065200ac3f7800901f2368c0608073036e05a40fa80e5066204240978a95006600fc1f887f508760ea4237850e80572fec00cc0671011005e28181110a350056002818b000200f4004815701b6076c06582ec8007004407c80050006041c01b89b30fe216b4383870f17f21b4c5e28823015613641958327029605a40fa8427050a05d42824011802200543b7801701ae03f406c87cb05da073438d810a802f00543b7872f0f7200443d8801902061ec43d987b5022605a40808017025e0cc200ec0430932065455680c08033005400c80050ede00443e580350e2a00743d9830f1262041425c85bb0e3e18444f0872f0e461ecc469871711d209ec57b829906a2090c0b280e305e610c42c581fb0a5a114a00ec011002a1f2c3b7849b008600d426340178202010c0b483ef032a01943df4015803200440028015003a00ac3bd87270062169c388870711a618e44788bf9002e018a018c2d50892003c3c581630aca0c0c4f786dd0c660a92015c015003a00440158bfb01b204ca015c015003a004406c8713000a003c41b8565008e008e25c8da7136d00763ba801500320044002801d17f620242308414803b003c41b829b0aca09ec0238385103d005600c8011004600543b9814304350056002801502861fcc39b8bfb0b5a1c4438388d30c7223c400b801d0fdd005e25c818915ee0e1c5c98c7d052a10840ae8923027a005c03d401d808605a46d1819503ea0cc4032812f0ff100560ab883709ca066c0968005002a044c018802b03c223842b1818909720b5c33688cb11ba18dc33f8b9315ee0e8414a842102ba248c09e801d00f500c60218169020206540fa833100ca04bc212401582d2139401a830f05e607ec089801519e500ae04d8722802b062425c81e111c2158c08984e505ae0e6c336866b1196237430586370bee19fc10f822117262bdc14a801500ba09bc5964023804603442d340238056055a00cc0050006041c01b87b70ef2202c00c830106562fec0554019806e20ec3a181030fe10046002803d003200443db876f0f66008c07e80490151008e002811f015200d438a810501321c84369872311a600d4259872f02f224cc5628381044e0a643da824302ca24ac0ca401180a2004400c800502f200f401d80550046012c018814d07c900c60bc84b30b5a1c3c36985030e0e23445908dbf060200c4029897f036604340b5405582f200ec259811f02ae086c0f084e5033620dc02a819480a3202c00c8179007a001401d8051023e012c0bc84b30b5a1c3c36985030e0e23445908dbf0076014c02f833f042e02140d9405381122a6c2be40518056003c0ab403b85360502015c4e5003700ec40f40198056004401e800500321dbc00d80a9023e012602485650b39012618080d71aa9006e00284b3006a03f414181050e2a16ec38e86dd0f6a230c07e828d050500660158011007a001400d811f009616b438388d109662c845fd8081073e017c08f80590342006200dc02b002200f4002801b02ae008e00781dd053612cc0258565136e058c13d82650e461c74180818111a6186c30f86b106fe095c127835104ea0bcc0fd844d043a0e8c045401b8056004401e800503c212cc272812d0336012414d8565136e006c391867d0c36008c1bf8275049d0126272819b173a014c0f084b3106e05a40d28049114601440c48055819e2cd40ad828b132a19b433e83a3074a0a54153863704b501460a980c1057201843944049806a2c4467940118ef21edc01b8005007a000c08384bd009216b41808707010223444ba8bf91b7e318c1d2839f01be156441e8823015601640b484d502ea0042015c02b1016001402885050f6600f400285870e76203440f80550b59017e39f805480a300f401a80fd00960162008c08f00a206ec00881710839014615c8087088620ec3a183330b42155c583857a8093000c02487f08033076c10b80210592006406a86be80970aa4259804b17b6156400785ad0e221c1c387870d0c3e23446df86d30c2235d459081770b220d3c1e686010b0209e4210812309fa0594572404b83ba15742598bf902da26dc22d827b098a19343918181085e08a4112861b04ee022c12b402b800a00ac3f8811f02ad00ae01e80050056012408f881e8093041c30b8036805700ac01dc035103900ae002802b0076047c27287ca807701443db402b850600d4273881c800b0714002400b80161fba009c339065d003e01280b90f15001602f8077001e0014015803b0306004c04980488027004c03681830b5a2644382871105320ab455080710292239435c85fb095e0e641ca83cd06a22bc40a3838b06b205940b08c52802708540368183001202d438888d3070e2894138870711e21c3430889750bf61c1447487370fe61564521807109ba0b1c28e83e3003e004c12586410de20f1c1e181ed0b1e06f42bb403b80ee0014224803b00be003c00480f9000a00ac59e800d801a076c10c4049947a07c201dc5a90e0e159447889b712ea357408d81be802701c41ca828e801f01dc002802b00261dd400780490ee60bfc02583750076) (ReplayFast.packedGroup 6 0x8e3e0882d033e1012004c405008600240748065084601840d54015800600541f24021804e07ba00ac00300020c744a24007804e001c05d81170f961e2c44382bf0346010c004839300ca108c074806115110036000800509660034009c1171542072a006c0030002001400380bb022e1f2c3c581cb17b621ac026896303920d32003c0070ede0c7c3c54007863a0c843e54003801a2fec0068001000a045c0e58657000a00340008003000e045c0e5855d0e36073400980830b3a17e2009c1d105aa0c4408c859d0bca036c011882c801b001c0018001000a004401081dd017621743c58cb311462d44192829f0dc61b7430d861f0df209042cb8837085e067c009839b0472182c128857f00b5001e0008005000e003438d801503ba1fbc3d887ed004707540cf830518ce27cc09581c70a72074a006c27f0069000e0008005000600340ee80230e3621ac5a886dd0df201bc018402381760002006c005005a00440e5855d001a00540008379005100360018001000a003401b855d04fe1fd417b86db002a0a443f7802f0346008a01bcbfb006d00d620c8036801b000c000800502ae00b401588c3053e1b7437c80bb001900b601080008047067c09840218176084a006c2a110d5000e011855d005a31ec002802d002a000c00680d7004600b42ae800106f20082016c0230002003405d831300060de400287cb03ba308436e871d0a1203541b44023801a001401680390aca008a016c0010176045c0e888a3146a01f2006c00300020014016800d0076157401a403b800a000401680390076045c401403b83ba27e40064039800200de08b81ca801b055c006802a8063045c451402d80060004002802d0aba00c401ac27f046900c62ae815703ce230c37186dd0c361be405d821310ba0a7c078859502ce095a016c0110226200a015c1170176228a001c001000a000c00a8001017608b440f4011822e0002001c31d042a0de40d18117039615740018009002200a60e8802187d600b2008c27f0cc21fea004c0430be1000e10a831d0346045c0e580bb0006055c0e88010800715740f388c30dba03c438e80b7013217c44434001800a000c00080368007001400180018012000400ac5650ca5000e00480050002000c01f855d054609ea006c55d11861b7438e861880130004002800d002a00842b2800900560efc01884490aca00a2015c02b01b600ac485897511e226dc04f81be805700f410481f28013159408f844900120efc014c71b0b562a2c0f4804080130eac004818f0fea00a425440218006000400680150042035418b8565189628b2010ca8307110056001800d0002001454187f1002a036c4058965080500562b28030801b000c10a800d00d6084a008c215129603544dd400d806e000c10a8005001a084c00a802101b60042010c319007a05bc5ed81f3091614fa00ac00d0006085410980d5002330740238836801b0004003c11302ad00060158011000200f4002800901f2000c00a806b000e03dc00687ef0012332200ac02b000a004400185870076002410a8157004a084a008c02b000600140108049007e07c41618011006a00543bd87270efa151c01c81030eea064c3b94039809600e200ac1f1007e004401a8563002a01141c48c3701b2112c409880e808b06240a788d3070e2bdc138866f03e2085416b81cd00a22144022880c80a30e6c081865900d20ac200ac0350aae03cc1c485a70e2219bc16182d7039a00544048827008b0c2c05340358892011401a87730efa151c0c98774806b112402286530069011647085a7151607ac020c707096e03fc5f1401183e20b0c10a80110ac60114020805100731dcc61b803880a3158c022804b8aae16b43838b3b0eee073400a4041842a00442b1804501e60102022c5ad0e1e1b4c38888d3097206245178af71212317413881650aa5010600883890b5a1c3c2ab86130e0e23c44ba870511d207c410a89f915be073428c81d7008203741cb880d104a0a240da4041858608543008041002a202418582bb0762039a00ac101002a09a2008c5ad00221c1c478861907c900462d6870711e2186407985ad0e0e25d42248c63095e004428d8399008a120c46c88e103d612dc2d6870712ea357438888d30e0a1ae41a7839b0c3a198c06980b1056611a427984db13220e0413883528023010c3f781010021012601f803d023e01242ab8563186e07c416185ad0852012c07981db0eee09a40308216809712cc2d6870711a22c840c48a2f013a17d2024c031007f01ac0034021800a00842c3803b8b46141201cc0db08061dd201ac0f3071100c62ce803c80430014001802b006a003c0ab8559004212e40c4827b0b760a6415687230e3a1c84469866f0dba1b4c57b8d5d00621c9c3c580a10a962f440b281cf0ef900c62ac84b90b761c7436e8d5d0e46234c57b87210da618e4337827b055a0a64148818911c2075c0f581cd08920854115803101520aec64f874b0a962ee428d815d09fe0fd449180bd0d1100860108cb5106d00860028035106e010c2ac802112c6126c5eb4035801e055c2ac803d01321c743588d310067019c41b4031842a084c5a6880e805700e4001401f8ab2146c28e801f01fe005c217818d02fe04842cb401580c20302008c19502a1000e002801101f2000c3db808d0012))) (q (q (ReplayFast.packedGroup 4 0x4618983eb01dd003600180090002045c005c3c10f1100260008005001600240ab800d0972061400880c3017e16b4383870f12ea1b4c08b88030ab2294c00b4011800a0034004815700161cdc001800106f200444018185097216b452987070e1e1c344ba86d30c22015c00f400d8012000c59e40098016000c000800500120034272800b0012031400284b9030a0004001800d03c20b7c33686370276049c4d98013121a006a009c00b00260022006c0c51366061425c80190ab216ec39186390276049c006401b80fe20da00cc9b3020a02a4009c9b30035003641b819f00fd00260058003000200240068143004e03e4009890d003227cc06081a700e900662d487110bf6009c3da81e513f205e40cb81a7039a021c5038cd30569004e404801d057e1eca006c009000600040068b530002000c00983051289004e0018018801b045c6d7400b800e003400180010b4e1c4433780130016067c105842711fa1ce200ac4b9009d004e0018b3d000e050c006c00702ae07840028009097200342ac8bbc801b00ac0004009800600ca003c007005a001400084b90025001e0018001000a00340038015022e00243b782bf0eee0076013819f00420e4a004c1cb0ab2068c0e58027004600243da819f003a0e4c3dd829105ed00260d180270011) (ReplayFast.packedGroup 3 0x29e45008159002e158c21c86a70c1218bc02e8139016604a2008c11700b1003e002800d0002000c004811d001e004c2d687070ab2004406d809480272bbc66d40118966318a007c00d0002000c00483790a4e045c00c807c801b00040018009004a207c06583768017001c07c80010006002408e80051aaa0c4404140078002000c004811d000a003c006800700161dec39385a70e0e23444ba8777033e109c08b87890ab200542f98781039a1044176400b801e045c0058313023a281466d400d800a000c004800f000204740068559002216b40098707095e12cc4ba878101b6033200cc0db0491004e2ac8a8b001d)) (q (ReplayFast.packedGroup 1 0x25d4369800f0972061406180110ab202fc5138016802300442248013016e092405640138b5a1c3c369820d030a12e438380c312ea1c4431c85fb141e) (ReplayFast.packedGroup 0 0x50002000c0048007001600342d687070e1e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2189392 : (runProg 6 (evenMask 217) (s2189392,get4 s2189392 0) p2189392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h58 h61 h62 h64 h66 h73 h113 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2189392 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4029,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z938 u27 27),(R u37 Z1912 37),Z3353⟩,⟨⟨(R u71 Z328 71),Z4133,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1165 71),Z2252,Z3617⟩,⟨(R Z567 u28 28),Z1423,(R (R Z2460 u44 44) u64 64),Z3832⟩,⟨Z768,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2853,Z3951⟩⟩,⟨⟨⟨Z88,(R (R Z4049 u27 27) u63 63),Z88,Z88⟩,(R (R Z994 u28 28) u52 52),(R u37 (R u7 Z1974 7) 37),Z3427⟩,⟨⟨(R u71 Z363 71),(R Z4161 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1196,Z2268,Z3668⟩,⟨Z596,Z1439,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3878⟩,⟨Z795,(R u50 Z1728 50),Z2908,Z3971⟩⟩,⟨⟨⟨Z162,Z4069,Z162,Z162⟩,Z1060,Z2055,Z3491⟩,⟨Z450,Z1220,(R Z2351 u45 45),Z3745⟩,⟨Z679,Z1532,Z2683,(R Z3908 u29 29)⟩,⟨(R u65 Z840 65),Z1819,(R (R Z3263 u123 123) u125 125),Z3990⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1124,(R (R Z2167 u105 105) u122 122),Z3550⟩,⟨(R (R Z490 u66 66) u73 73),Z1325,Z2409,Z3782⟩,⟨(R u7 Z722 7),Z1586,(R u62 Z2768 62),Z3931⟩,⟨(R u50 Z879 50),(R u37 Z1873 37),Z3317,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4034 u27 27) u29 29),(R u1 Z17 1),(R u1 Z17 1)⟩,Z952,(R u101 Z1932 101),Z3373⟩,⟨⟨Z334,(R Z4139 u63 63),Z334,Z334⟩,(R u71 Z1172 71),Z2256,Z3632⟩,⟨(R (R Z571 u28 28) u44 44),Z1427,(R u128 Z2469 128),Z3860⟩,⟨Z774,(R u128 Z1636 128),Z2862,Z3956⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4054 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,(R u101 (R u71 Z2000 71) 101),Z3436⟩,⟨(R u71 Z368 71),Z1200,(R u101 Z2311 101),Z3691⟩,⟨(R (R (R Z625 u5 5) u29 29) u45 45),Z1446,Z2613,Z3896⟩,⟨Z799,Z1749,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3976⟩⟩,⟨⟨⟨Z185,Z4074,Z185,Z185⟩,Z1076,Z2117,Z3506⟩,⟨Z454,Z1224,Z2366,Z3756⟩,⟨Z687,Z1540,Z2693,Z3913⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z1839 u44 44) u52 52),(R u128 Z3298 128),Z3995⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4110,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1128,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3566⟩,⟨Z497,(R (R Z1337 u89 89) u122 122),Z2424,Z3791⟩,⟨(R u71 Z736 71),Z1591,(R u62 Z2773 62),(R Z3937 u63 63)⟩,⟨(R u50 Z883 50),(R u101 Z1892 101),Z3322,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4039 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,Z966,(R u101 Z1937 101),Z3385⟩,⟨⟨(R u7 Z338 7),Z4144,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1182,Z2260,Z3653⟩,⟨Z576,Z1431,(R u121 (R u113 Z2525 113) 121),Z3864⟩,⟨Z778,(R u128 Z1650 128),(R (R Z2881 u52 52) u64 64),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4058 u29 29),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1019,Z2028,Z3449⟩,⟨(R u1 Z389 1),Z1205,Z2340,Z3710⟩,⟨Z641,(R (R Z1496 u89 89) u125 125),(R (R Z2619 u52 52) u59 59),Z3900⟩,⟨Z804,Z1773,(R u128 Z3096 128),Z3981⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4079,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1099,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3512⟩,⟨Z460,Z1233,(R Z2376 u126 126),Z3761⟩,⟨Z702,Z1553,(R u101 Z2736 101),Z3921⟩,⟨(R u50 Z868 50),Z1847,(R u128 Z3308 128),(R Z4000 u27 27)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4116,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1137 7),Z2205,Z3608⟩,⟨Z529,(R Z1388 u89 89),Z2437,Z3824⟩,⟨(R u71 Z746 71),Z1597,Z2806,Z3941⟩,⟨Z892,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3328,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4043 u27 27),(R u1 Z41 1),(R u1 Z41 1)⟩,Z976,Z1957,Z3397⟩,⟨⟨(R u7 Z342 7),Z4150,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1191,Z2264,Z3661⟩,⟨Z589,Z1435,(R u50 Z2560 50),Z3874⟩,⟨Z788,Z1712,(R u128 Z2890 128),Z3965⟩⟩,⟨⟨⟨Z158,(R (R Z4064 u29 29) u63 63),Z158,Z158⟩,Z1023,Z2034,Z3458⟩,⟨Z443,Z1212,(R u62 Z2345 62),Z3716⟩,⟨Z674,Z1527,Z2679,Z3904⟩,⟨Z810,(R Z1813 u97 97),(R u62 (R u61 Z3166 61) 62),Z3985⟩⟩,⟨⟨⟨Z261,Z4093,Z261,Z261⟩,Z1108,Z2161,Z3534⟩,⟨Z482,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2382,Z3775⟩,⟨(R u7 Z710 7),Z1582,(R u62 (R u50 Z2764 50) 62),Z3925⟩,⟨Z875,Z1866,(R u128 (R Z3312 u126 126) 128),Z4005⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4126,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1148 7),(R (R Z2219 u105 105) u123 123),Z3613⟩,⟨Z546,(R Z1392 u123 123),(R (R Z2456 u44 44) u64 64),Z3828⟩,⟨Z758,Z1606,Z2833,Z3945⟩,⟨(R (R Z914 u66 66) u114 114),(R u37 Z1908 37),Z3337,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z942 u27 27),(R u37 Z1913 37),Z3357⟩,⟨⟨(R u71 Z330 71),Z4135,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1167 71),Z2253,Z3618⟩,⟨(R Z568 u44 44),Z1424,(R (R Z2461 u44 44) u64 64),Z3854⟩,⟨Z770,(R (R Z1630 u30 30) u64 64),Z2855,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4050 u29 29),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z1988 71) 101),Z3432⟩,⟨⟨(R u71 Z365 71),Z4162,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1197,Z2269,Z3670⟩,⟨Z597,Z1440,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3879⟩,⟨Z796,(R u50 Z1729 50),Z3052,Z3972⟩⟩,⟨⟨⟨Z163,Z4070,Z163,Z163⟩,Z1067,Z2056,Z3500⟩,⟨Z451,Z1221,Z2356,Z3746⟩,⟨Z682,Z1534,Z2690,Z3909⟩,⟨(R u65 Z843 65),Z1822,(R u128 Z3295 128),Z3991⟩⟩,⟨⟨⟨Z288,Z4105,Z288,Z288⟩,Z1125,(R (R Z2168 u105 105) u122 122),Z3551⟩,⟨(R (R Z491 u66 66) u73 73),Z1326,Z2414,Z3783⟩,⟨(R u7 Z723 7),Z1588,(R u62 (R u50 Z2770 50) 62),Z3932⟩,⟨(R u50 Z880 50),(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),Z3318,Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4035 u27 27),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z954,(R u101 Z1933 101),Z3380⟩,⟨⟨(R u7 Z335 7),Z4140,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1174 71),Z2257,Z3635⟩,⟨(R (R Z572 u28 28) u44 44),Z1428,(R u128 Z2477 128),Z3861⟩,⟨Z775,(R u128 Z1639 128),Z2869,Z3957⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4055 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1004,Z2011,Z3437⟩,⟨(R u71 Z369 71),Z1201,(R u101 Z2317 101),Z3694⟩,⟨Z628,Z1487,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3897⟩,⟨Z801,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3977⟩⟩,⟨⟨⟨Z186,Z4075,Z186,Z186⟩,Z1080,Z2135,Z3508⟩,⟨Z455,Z1225,Z2368,Z3758⟩,⟨Z691,Z1543,(R Z2694 u114 114),Z3915⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z1842 u44 44) u52 52),(R u128 Z3299 128),Z3996⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4111,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1129,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3568⟩,⟨Z500,(R (R Z1338 u89 89) u122 122),Z2430,Z3820⟩,⟨(R u71 Z739 71),Z1592,Z2783,(R Z3938 u63 63)⟩,⟨(R u50 Z884 50),(R u101 Z1895 101),Z3324,(R Z4016 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4040 u27 27),(R u1 Z38 1),(R u1 Z38 1)⟩,Z969,(R u101 Z1938 101),Z3386⟩,⟨⟨(R u7 Z339 7),(R Z4146 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1184,Z2261,Z3654⟩,⟨Z581,Z1432,(R u121 (R u113 Z2529 113) 121),Z3866⟩,⟨Z780,Z1653,(R Z2883 u64 64),Z3962⟩⟩,⟨⟨⟨Z141,(R Z4060 u29 29),Z141,Z141⟩,Z1020,Z2029,Z3452⟩,⟨(R u1 Z398 1),Z1206,(R u62 Z2341 62),Z3712⟩,⟨(R (R Z647 u69 69) u73 73),(R Z1497 u125 125),(R u113 Z2636 113),Z3901⟩,⟨Z807,Z1787,(R u128 Z3097 128),(R Z3982 u27 27)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4085,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1100 u30 30),(R (R Z2142 u41 41) u58 58),Z3515⟩,⟨Z462,Z1234,(R Z2378 u126 126),Z3762⟩,⟨Z703,(R (R (R Z1579 u27 27) u29 29) u63 63),(R u101 Z2742 101),Z3922⟩,⟨Z869,Z1851,(R u128 Z3309 128),(R Z4001 u29 29)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4118,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1139 7),Z2214,Z3609⟩,⟨Z538,(R (R Z1389 u89 89) u123 123),Z2439,Z3825⟩,⟨(R u71 Z748 71),Z1598,Z2813,Z3942⟩,⟨Z895,Z1905,Z3331,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4045 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,Z982,(R u37 (R u7 Z1962 7) 37),Z3401⟩,⟨⟨(R u7 Z343 7),(R Z4152 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1193,Z2265,Z3663⟩,⟨Z593,Z1436,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3875⟩,⟨Z790,Z1723,(R u128 Z2894 128),Z3966⟩⟩,⟨⟨⟨Z159,Z4065,Z159,Z159⟩,Z1051,Z2050,Z3469⟩,⟨Z444,Z1213,(R u62 Z2346 62),Z3718⟩,⟨(R Z675 u30 30),Z1528,Z2680,(R Z3905 u27 27)⟩,⟨Z811,(R Z1814 u97 97),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z3987⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4095,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1112,(R (R Z2164 u105 105) u122 122),Z3545⟩,⟨Z485,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2389,Z3776⟩,⟨(R u7 Z713 7),Z1583,(R u50 Z2765 50),Z3926⟩,⟨Z876,Z1868,(R u128 (R Z3313 u126 126) 128),Z4006⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4127,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1149 7),(R (R Z2220 u105 105) u123 123),Z3614⟩,⟨Z547,(R (R Z1393 u89 89) u123 123),(R Z2457 u44 44),Z3829⟩,⟨Z761,Z1614,Z2837,Z3946⟩,⟨Z917,(R u37 Z1909 37),Z3339,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,Z945,(R u37 Z1914 37),Z3359⟩,⟨⟨(R u71 Z331 71),Z4136,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1169 71),Z2254,Z3619⟩,⟨(R (R Z569 u28 28) u44 44),Z1425,(R u128 Z2464 128),Z3858⟩,⟨Z771,(R (R Z1631 u28 28) u64 64),Z2856,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4051 u29 29),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z996 u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),Z3433⟩,⟨⟨(R u71 Z366 71),(R Z4164 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1198,Z2270,Z3689⟩,⟨Z598,Z1444,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3881⟩,⟨Z797,(R u50 Z1732 50),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3973⟩⟩,⟨⟨⟨Z164,Z4071,Z164,Z164⟩,(R Z1072 u69 69),Z2057,Z3501⟩,⟨Z452,Z1222,Z2359,Z3752⟩,⟨Z683,Z1537,Z2691,Z3910⟩,⟨(R u113 (R u65 Z847 65) 113),Z1825,(R u128 Z3296 128),Z3992⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,Z1126,Z2170,Z3563⟩,⟨Z493,(R Z1335 u89 89),Z2418,Z3784⟩,⟨(R u7 Z725 7),Z1589,(R u62 (R u50 Z2771 50) 62),Z3933⟩,⟨Z881,(R u101 Z1889 101),Z3319,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4036 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,Z958,(R u101 Z1934 101),Z3382⟩,⟨⟨(R u7 Z336 7),Z4142,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1175 71),Z2258,Z3644⟩,⟨Z573,Z1429,(R u128 Z2481 128),Z3862⟩,⟨Z776,(R u128 Z1641 128),Z2875,(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4056 u29 29),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1017,Z2022,Z3439⟩,⟨(R u71 Z370 71),Z1202,(R (R Z2325 u105 105) u125 125),Z3707⟩,⟨Z629,(R Z1494 u89 89),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3898⟩,⟨Z802,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3979 u63 63)⟩⟩,⟨⟨⟨Z187,Z4076,Z187,Z187⟩,Z1089,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3509⟩,⟨Z456,Z1227,Z2370,Z3759⟩,⟨Z699,(R Z1550 u126 126),(R Z2695 u114 114),Z3916⟩,⟨Z864,(R (R Z1843 u44 44) u52 52),(R u128 Z3300 128),(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4113 u63 63),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1132 7),(R (R Z2195 u44 44) u59 59),Z3569⟩,⟨(R Z514 u27 27),(R (R Z1339 u89 89) u122 122),Z2434,Z3821⟩,⟨(R u71 Z742 71),Z1594,Z2795,Z3939⟩,⟨Z885,(R u101 Z1896 101),Z3325,(R Z4017 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4041 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,Z970,(R u101 Z1939 101),Z3388⟩,⟨⟨(R u7 Z340 7),Z4148,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1187,Z2262,Z3656⟩,⟨Z586,Z1433,(R u121 (R u113 Z2532 113) 121),Z3868⟩,⟨Z785,(R u37 (R u1 Z1666 1) 37),(R (R Z2884 u52 52) u64 64),(R Z3963 u27 27)⟩⟩,⟨⟨⟨Z155,(R Z4061 u29 29),Z155,Z155⟩,Z1021,Z2031,Z3454⟩,⟨(R (R Z410 u25 25) u41 41),Z1209,Z2342,Z3713⟩,⟨(R (R Z651 u69 69) u73 73),(R (R Z1498 u89 89) u125 125),(R Z2645 u123 123),Z3902⟩,⟨Z808,Z1788,Z3098,(R Z3983 u29 29)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4087,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1101 u30 30),(R (R Z2143 u44 44) u58 58),Z3528⟩,⟨Z478,Z1288,(R Z2379 u126 126),Z3763⟩,⟨Z704,Z1580,(R u113 (R u101 Z2745 101) 113),Z3923⟩,⟨(R u50 Z871 50),Z1854,(R u128 Z3310 128),Z4002⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4122,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1143 7),(R (R Z2217 u105 105) u123 123),Z3610⟩,⟨(R Z540 u73 73),(R (R Z1390 u89 89) u123 123),Z2444,Z3826⟩,⟨(R u71 Z749 71),Z1603,(R (R Z2830 u53 53) u63 63),(R Z3943 u27 27)⟩,⟨Z901,(R u37 Z1906 37),Z3333,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4046 u27 27),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z991 u28 28),(R u37 (R u7 Z1971 7) 37),Z3415⟩,⟨⟨(R u7 Z344 7),Z4158,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,Z2266,Z3665⟩,⟨Z594,Z1437,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3876⟩,⟨Z791,(R u50 Z1724 50),(R u128 Z2899 128),Z3968⟩⟩,⟨⟨⟨Z160,Z4067,Z160,Z160⟩,Z1054,Z2052,Z3472⟩,⟨Z446,Z1215,(R u62 Z2348 62),Z3721⟩,⟨(R Z676 u30 30),Z1529,Z2681,(R Z3906 u27 27)⟩,⟨(R u1 Z814 1),(R Z1817 u97 97),(R u128 Z3246 128),Z3988⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4097,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1119,(R Z2165 u105 105),Z3546⟩,⟨(R (R Z487 u66 66) u73 73),(R (R (R Z1313 u25 25) u30 30) u58 58),(R (R Z2406 u45 45) u63 63),Z3778⟩,⟨(R u7 Z719 7),Z1584,(R u50 Z2766 50),Z3929⟩,⟨(R u50 Z877 50),Z1869,(R u128 (R Z3314 u126 126) 128),Z4007⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4130 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1161 71),Z2250,Z3615⟩,⟨Z551,Z1421,(R (R Z2458 u44 44) u64 64),Z3830⟩,⟨Z764,(R (R Z1627 u28 28) u30 30),Z2841,Z3948⟩,⟨Z918,(R u37 Z1910 37),Z3351,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4033 u63 63),(R u1 Z10 1),(R u1 Z10 1)⟩,Z948,(R u37 Z1915 37),Z3372⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4137,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),Z2255,Z3620⟩,⟨(R (R Z570 u28 28) u44 44),Z1426,(R u128 Z2467 128),Z3859⟩,⟨Z772,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2859,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4053 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,(R u101 (R u71 Z1999 71) 101),Z3434⟩,⟨⟨(R u71 Z367 71),(R Z4166 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1199,Z2274,Z3690⟩,⟨Z599,Z1445,Z2594,Z3895⟩,⟨Z798,Z1734,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3975⟩⟩,⟨⟨⟨Z184,Z4072,Z184,Z184⟩,(R Z1075 u69 69),Z2058,Z3505⟩,⟨Z453,Z1223,Z2362,Z3754⟩,⟨Z685,Z1538,Z2692,Z3911⟩,⟨(R u65 Z849 65),Z1831,(R u128 Z3297 128),Z3994⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4109,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1127,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3564⟩,⟨Z494,(R (R Z1336 u89 89) u122 122),Z2420,Z3789⟩,⟨(R u71 Z733 71),Z1590,(R u50 Z2772 50),Z3934⟩,⟨(R u50 Z882 50),(R u101 Z1891 101),Z3321,Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4038 u27 27),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z961,(R u101 Z1936 101),Z3384⟩,⟨⟨(R u7 Z337 7),Z4143,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1177,Z2259,Z3652⟩,⟨Z574,Z1430,Z2483,Z3863⟩,⟨Z777,(R u128 Z1647 128),(R (R Z2880 u52 52) u64 64),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4057 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1018,Z2025,Z3443⟩,⟨Z386,Z1203,Z2329,Z3708⟩,⟨Z635,(R (R Z1495 u89 89) u125 125),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3899⟩,⟨Z803,Z1765,(R u128 Z3095 128),Z3980⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4078 u63 63),(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1098 u30 30),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3510⟩,⟨Z459,Z1230,Z2373,Z3760⟩,⟨Z700,(R Z1552 u126 126),(R Z2696 u114 114),Z3919⟩,⟨Z866,(R (R Z1844 u44 44) u52 52),(R u128 Z3307 128),Z3999⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4114,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2203,Z3570⟩,⟨Z525,Z1384,Z2435,Z3823⟩,⟨(R u71 Z745 71),Z1595,(R (R Z2800 u114 114) u126 126),Z3940⟩,⟨Z891,(R u101 Z1901 101),Z3327,(R Z4018 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4042 u27 27),(R u1 Z40 1),(R u1 Z40 1)⟩,Z973,(R u101 Z1940 101),Z3390⟩,⟨⟨(R u7 Z341 7),Z4149,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1189,Z2263,Z3658⟩,⟨Z587,Z1434,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3873⟩,⟨Z787,(R u37 (R u1 Z1672 1) 37),(R (R Z2885 u52 52) u64 64),(R Z3964 u29 29)⟩⟩,⟨⟨⟨Z156,(R Z4062 u29 29),Z156,Z156⟩,Z1022,Z2033,Z3456⟩,⟨Z440,Z1210,(R u62 Z2343 62),Z3715⟩,⟨Z652,(R (R Z1499 u89 89) u125 125),Z2678,Z3903⟩,⟨Z809,Z1799,(R (R Z3102 u122 122) u123 123),Z3984⟩⟩,⟨⟨⟨Z247,Z4089,Z247,Z247⟩,(R Z1102 u30 30),Z2154,Z3530⟩,⟨Z479,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z2381 u126 126),Z3764⟩,⟨Z705,Z1581,Z2753,Z3924⟩,⟨(R u50 Z873 50),Z1865,(R u128 (R Z3311 u126 126) 128),Z4003⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4124,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1146 7),(R Z2218 u105 105),Z3612⟩,⟨(R Z541 u73 73),(R (R Z1391 u89 89) u123 123),Z2450,Z3827⟩,⟨(R u71 Z751 71),Z1604,(R (R Z2832 u53 53) u63 63),(R Z3944 u29 29)⟩,⟨(R (R Z913 u66 66) u114 114),(R u37 Z1907 37),Z3335,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4047 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z992 u28 28) u52 52),(R u37 (R u7 Z1973 7) 37),Z3424⟩,⟨⟨Z360,Z4159,Z360,Z360⟩,Z1195,Z2267,Z3666⟩,⟨Z595,Z1438,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3877⟩,⟨Z794,(R u50 Z1726 50),(R u128 Z2902 128),Z3969⟩⟩,⟨⟨⟨Z161,Z4068,Z161,Z161⟩,Z1058,Z2054,Z3477⟩,⟨Z447,Z1219,(R u62 Z2349 62),Z3722⟩,⟨(R Z678 u30 30),Z1531,Z2682,(R Z3907 u29 29)⟩,⟨(R (R Z833 u25 25) u49 49),Z1818,(R u128 Z3247 128),Z3989⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4101 u63 63),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1123,(R (R Z2166 u105 105) u122 122),Z3547⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2408 u45 45) u63 63),Z3780⟩,⟨(R u7 Z720 7),Z1585,(R u62 Z2767 62),Z3930⟩,⟨Z878,Z1870,(R u128 (R Z3316 u126 126) 128),Z4008⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4131 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1163 71),Z2251,Z3616⟩,⟨Z557,Z1422,(R Z2459 u64 64),Z3831⟩,⟨Z765,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2843,Z3949⟩,⟨Z924,(R u37 Z1911 37),Z3352,Z4027⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2189392 ok2189392)
