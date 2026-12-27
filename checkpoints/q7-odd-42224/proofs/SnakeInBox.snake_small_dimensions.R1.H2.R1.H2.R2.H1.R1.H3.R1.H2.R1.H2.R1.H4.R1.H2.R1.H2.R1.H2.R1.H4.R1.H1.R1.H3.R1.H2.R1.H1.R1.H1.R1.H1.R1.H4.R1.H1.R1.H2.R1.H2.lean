import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2294949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109961363914776) (lf 57349) (lf 57349)) (lf 98967590576290) (lf 6241755205) (lf 1135039063399416012)) (node (node (lf 1302673) (lf 1474627) (lf 1302673) (lf 1302673)) (lf 1062946280693907620) (lf 47834326425623) (lf 68727664902236)) (node (node (lf 17593863946248) (lf 136352864600136) (lf 17593863946248) (lf 17593863946248)) (lf 12148048020) (lf 51132995575837) (lf 3326223)) (node (lf 1318945) (lf 9371810785588483047582) (lf 7315431461) (lf 3342675))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 647239) (lf 140203907735783)) (node (node (lf 10805715081) (lf 1491023) (lf 10805715081) (lf 10805715081)) (lf 11879702699) (lf 119311441764553) (lf 17114833145)) (node (node (lf 10404224882845128286226) (lf 117661971955796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8254906427) (lf 139103053717709) (lf 3326241)) (node (lf 87045020344130017658339344) (lf 5704818693) (lf 15503777959) (lf 3342703))) (node (node (node (lf 40134926082057) (lf 102265856147496) (lf 40134926082057) (lf 40134926082057)) (lf 1400875) (lf 62128917192721) (lf 16175177961)) (node (node (lf 46731190509587) (lf 117660227125306) (lf 46731190509587) (lf 46731190509587)) (lf 26941055115281) (lf 123709622395033) (lf 16712081633)) (node (node (lf 88521223397517) (lf 138553498501216) (lf 88521223397517) (lf 88521223397517)) (lf 8388976669) (lf 105785658223678075989245982) (lf 3326257)) (node (lf 123705863905425) (lf 44535120453701) (lf 1925227) (lf 12482723847))) (node (node (node (lf 112710479126669) (lf 102266124582956) (lf 112710479126669) (lf 112710479126669)) (lf 129205167022243) (lf 1744981) (lf 2039929)) (node (node (lf 47830836387863) (lf 136352327729216) (lf 47830836387863) (lf 47830836387863)) (lf 132503030849705) (lf 14832853147) (lf 3285391)) (node (lf 4228128799) (lf 106115691405487) (lf 53332622934096) (lf 3227973)) (node (lf 11476983971) (lf 745549) (lf 8389533805) (lf 16107044871)))) (node (node (node (node (lf 286727) (lf 117657945423896) (lf 286727) (lf 286727)) (lf 56628003282983) (lf 7315496973) (lf 62129856929895)) (node (node (lf 1187857) (lf 14228553812) (lf 1187857) (lf 1187857)) (lf 1062946280693858444) (lf 531472590289027094) (lf 69827243663423)) (node (node (lf 119307280507029) (lf 14228774996) (lf 119307280507029) (lf 119307280507029)) (lf 12148048020) (lf 105181121517887267174711324) (lf 3211543)) (node (lf 53328528793625) (lf 4362477601) (lf 557092) (lf 3277149))) (node (node (node (lf 319495) (lf 13892812828) (lf 319495) (lf 319495)) (lf 26940786663433) (lf 1695943) (lf 8855513644349823500462)) (node (node (lf 7674638256168252833928) (lf 15033876576) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 136904298930391) (lf 17114800369)) (node (node (lf 120407194837147) (lf 136353669906516) (lf 120407194837147) (lf 120407194837147)) (lf 12752216234) (lf 8265136760400524181660) (lf 3211559)) (node (lf 106113677910173) (lf 14228717765) (lf 132506789404873) (lf 10200743943))) (node (node (node (lf 110511187435657) (lf 11274936360) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 132506252353741) (lf 974931)) (node (node (lf 46731190509573) (lf 136351925076026) (lf 46731190509573) (lf 46731190509573)) (lf 62125695672337) (lf 9150593986187843240088) (lf 1144052860462170336)) (node (node (lf 121506572230797) (lf 138553901154406) (lf 121506572230797) (lf 121506572230797)) (lf 1564735) (lf 140202833862815) (lf 3244349)) (node (lf 8265006124671624741008) (lf 43985364631620) (lf 16040960235) (lf 1105987))) (node (node (node (lf 112161729937549) (lf 13892943916) (lf 112161729937549) (lf 112161729937549)) (lf 3288703013) (lf 51132995510293) (lf 8389615723)) (node (node (lf 100615985504407) (lf 14362001475) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766673) (lf 53332555817045) (lf 3178761)) (node (lf 4228112407) (lf 106115691372703) (lf 15101321437) (lf 3342663)) (node (lf 24741763391523) (lf 876611) (lf 68727060930605) (lf 16912449543)))) (node (node (node (node (lf 1327238) (lf 136349643374616) (lf 1327238) (lf 1327238)) (lf 96218610196643) (lf 14832738501) (lf 62129856897071)) (node (node (lf 3288473609) (lf 16107602032) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 122609976533143) (lf 572024230805094494)) (node (node (lf 972865490711134356) (lf 16107044943) (lf 972865490711134356) (lf 972865490711134356)) (lf 12752183446) (lf 139103053766869) (lf 3162395)) (node (lf 53328528777241) (lf 581699) (lf 61029808136231) (lf 3318163))) (node (node (node (lf 1368199) (lf 126454307012636) (lf 1368199) (lf 1368199)) (lf 26391030841352) (lf 53331750395977) (lf 62129856946225)) (node (node (lf 5570207763) (lf 16912924796) (lf 5570207763) (lf 5570207763)) (lf 8781505959783715651750) (lf 136903762043033) (lf 17114734785)) (node (node (lf 119859250970779) (lf 126458199326806) (lf 119859250970779) (lf 119859250970779)) (lf 4362559533) (lf 53332690034719) (lf 3195179)) (node (lf 123708011454623) (lf 98530627489893313900199942) (lf 128108608430249) (lf 11274616839))) (node (node (node (lf 900803498022609030) (lf 123156577386536) (lf 900803498022609030) (lf 900803498022609030)) (lf 10994736874783114616866) (lf 132506252353681) (lf 679987)) (node (node (lf 117108525703317) (lf 109964048269376) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446929) (lf 6241869907) (lf 1144050660901912768)) (node (node (lf 8117288054694580748428) (lf 139654083887216) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 69823350956079) (lf 9371954918371161129118) (lf 3162431)) (node (lf 2885984291) (lf 110514274869385) (lf 16040943787) (lf 1695879))) (node (node (node (lf 385041) (lf 126455380754476) (lf 385041) (lf 385041)) (lf 3984712917445207425036) (lf 414377900465750036) (lf 8523833435)) (node (node (lf 819742003801809030) (lf 16643981379) (lf 819742003801809030) (lf 819742003801809030)) (lf 132504104607913) (lf 51133398294557) (lf 3178765)) (node (lf 12819112095) (lf 105015911309487) (lf 15101304993) (lf 3260747)) (node (lf 2751766533) (lf 1925325) (lf 110016824881924623630434348) (lf 85772107743256)))) (node (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 14832738445) (lf 69826438291503)) (node (node (lf 5436219409) (lf 12483739706) (lf 5436219409) (lf 5436219409)) (lf 4228243495) (lf 118761685827734) (lf 572022031244836926)) (node (node (lf 1269787) (lf 16912449615) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 123709890928797) (lf 3326235)) (node (lf 35736342700049) (lf 5704851525) (lf 15638257863) (lf 3211631))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 62127843418129) (lf 62129789829168)) (node (node (lf 3025491222364862709779) (lf 109963645616186) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 35737416622121) (lf 136903762026697) (lf 16980582593)) (node (node (lf 6241394717) (lf 139652339056726) (lf 6241394717) (lf 6241394717)) (lf 8389091357) (lf 69825364451415) (lf 3326251)) (node (lf 106113677893777) (lf 963883583378350214) (lf 136904835670185) (lf 1474567))) (node (node (node (lf 9887797112474236461060) (lf 138549740404776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 102815948431523) (lf 5704933395) (lf 8121147479)) (node (node (lf 116560313417877) (lf 117660629778496) (lf 116560313417877) (lf 116560313417877)) (lf 97318524526761) (lf 8255168603) (lf 3195139)) (node (lf 990879889489035404) (lf 11732417495893935505438) (lf 53332690051153) (lf 3326271)) (node (lf 225203073663139875) (lf 8560262138234951729288) (lf 68727060930667) (lf 14362402902))) (node (node (node (lf 385055) (lf 139649520484396) (lf 385055) (lf 385055)) (lf 97318390243469) (lf 120960776315028) (lf 2072701)) (node (node (lf 18143619768329) (lf 117661166649416) (lf 18143619768329) (lf 18143619768329)) (lf 8855301943827363070096) (lf 68725987057741) (lf 3211535)) (node (lf 14966579355) (lf 140200551866527) (lf 1925351) (lf 3211601)) (node (lf 99517145063587) (lf 5436448837) (lf 139104396091597) (lf 12215058456))))) (node (node (node (node (node (lf 155653) (lf 10201194520) (lf 155653) (lf 155653)) (lf 1368103) (lf 7315497029) (lf 1080994218401956012)) (node (node (lf 1433745) (lf 13423247432) (lf 1433745) (lf 1433745)) (lf 8707655931444491223180) (lf 52232641372183) (lf 16980476124)) (node (node (lf 17593863929864) (lf 138551887888456) (lf 17593863929864) (lf 17593863929864)) (lf 1482916) (lf 68725718556701) (lf 3195157)) (node (lf 35736342749213) (lf 1581121) (lf 884804) (lf 3178845))) (node (node (node (lf 1105927) (lf 10469531676) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 778319) (lf 132507192058031)) (node (node (lf 11879456905) (lf 1695926) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 136903762043093) (lf 17114833137)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840811) (lf 121510330736797) (lf 3227941)) (node (lf 87046200935750735069642768) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3252619))) (node (node (node (lf 79791760533807327459983364) (lf 105564391079976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438747504683) (lf 101553310987325458780586000) (lf 16175177905)) (node (node (lf 15944596496389) (lf 123157785346106) (lf 15944596496389) (lf 15944596496389)) (lf 62125695672361) (lf 136903761928345) (lf 16712081601)) (node (node (lf 121506840682651) (lf 139653010145376) (lf 121506840682651) (lf 121506840682651)) (lf 1423172670513840156) (lf 123710025195735) (lf 3309875)) (node (lf 123708011454617) (lf 40136939708425) (lf 7449976939) (lf 12483354682))) (node (node (node (lf 112711552868493) (lf 105564659515436) (lf 112711552868493) (lf 112711552868493)) (lf 1053937981860438178) (lf 51132995625029) (lf 16712016089)) (node (node (lf 10256524826167014998022) (lf 138551351017536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106114751766697) (lf 14967070875) (lf 3293443)) (node (lf 6375612447) (lf 106115691405471) (lf 53332622934048) (lf 3211591)) (node (lf 1368227) (lf 876621) (lf 7584194637) (lf 16107233392)))) (node (node (node (node (lf 286739) (lf 123155503644696) (lf 286739) (lf 286739)) (lf 10846892702916925472774) (lf 3984911095072614285324) (lf 69826572574827)) (node (node (lf 1140957193) (lf 14362771542) (lf 1140957193) (lf 1140957193)) (lf 1433647) (lf 531476438915268630) (lf 69827243532351)) (node (node (lf 119307280507017) (lf 14362001487) (lf 119307280507017) (lf 119307280507017)) (lf 105015642742935) (lf 105181121531399715324264476) (lf 3227927)) (node (lf 53330676293663) (lf 35738289045536) (lf 7248314404) (lf 3211615))) (node (node (node (lf 581639) (lf 116558702215196) (lf 581639) (lf 581639)) (lf 26940786647049) (lf 1827023) (lf 9372026984762365821102)) (node (node (lf 1543675923) (lf 15436529766) (lf 1543675923) (lf 1543675923)) (lf 12819226791) (lf 123709622509721) (lf 17114800353)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 12752216218) (lf 1826911) (lf 3227943)) (node (lf 123705863954589) (lf 14228750533) (lf 132506789404841) (lf 10201653272))) (node (node (node (lf 110512261177481) (lf 13892911144) (lf 110512261177481) (lf 110512261177481)) (lf 32438747488291) (lf 132506252353737) (lf 974899)) (node (node (lf 10182728842672787832836) (lf 138550948364346) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416572945) (lf 9150593986187843141784) (lf 1144052860462170304)) (node (node (lf 88521223348365) (lf 139653412798566) (lf 88521223348365) (lf 88521223348365)) (lf 35738356244527) (lf 140202699612375) (lf 3277117)) (node (lf 8265006124671490523280) (lf 40136872591368) (lf 1941739) (lf 13422362631))) (node (node (node (lf 112161730035853) (lf 116559775957036) (lf 112161730035853) (lf 112161730035853)) (lf 7315267629) (lf 50583239802948) (lf 8389615707)) (node (node (lf 118208171548823) (lf 15033172035) (lf 118208171548823) (lf 118208171548823)) (lf 132504104607917) (lf 68725987057755) (lf 3211529)) (node (lf 6375596055) (lf 140200686117047) (lf 15101321433) (lf 3162443)) (node (lf 2751766563) (lf 876635) (lf 8389501005) (lf 16912539772)))) (node (node (node (node (lf 872488965) (lf 138548666662936) (lf 872488965) (lf 872488965)) (lf 100616656707747) (lf 15906480325) (lf 69826572574767)) (node (node (lf 5435957257) (lf 16644472952) (lf 5435957257) (lf 5435957257)) (lf 7449485359) (lf 122060287959238) (lf 572024230805094462)) (node (node (lf 972861642219094152) (lf 16107823216) (lf 972861642219094152) (lf 972861642219094152)) (lf 12282282134) (lf 121510733455517) (lf 3195163)) (node (lf 35736342732817) (lf 680003) (lf 64878568857670) (lf 3342687))) (node (node (node (lf 1630343) (lf 131951865233436) (lf 1630343) (lf 1630343)) (lf 26391030824968) (lf 62127843418185) (lf 62129856716849)) (node (node (lf 1812127763) (lf 17047142526) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 123709622493385) (lf 17114603713)) (node (node (lf 1286173) (lf 131955757547606) (lf 1286173) (lf 1286173)) (lf 4362559517) (lf 69825498701911) (lf 3244331)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 136905372803273) (lf 11275395112))) (node (node (node (lf 900812294115631238) (lf 126455112319016) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994736881380318601250) (lf 8855446076609906966728) (lf 67078128812082)) (node (node (lf 117110136316053) (lf 12885549120) (lf 117110136316053) (lf 117110136316053)) (lf 91880723694654925561987088) (lf 8255152219) (lf 1135043461647171776)) (node (node (lf 990879889489084564) (lf 138555109113976) (lf 990879889489084564) (lf 990879889489084564)) (lf 69823350956063) (lf 9371954918370892693662) (lf 3244351)) (node (lf 3422855203) (lf 8560262142083443769540) (lf 1925291) (lf 14227767303))) (node (node (node (lf 647185) (lf 131952938975276) (lf 647185) (lf 647185)) (lf 97318390292621) (lf 50583239688212) (lf 8523833403)) (node (node (lf 963857191877664902) (lf 16912449603) (lf 963857191877664902) (lf 963857191877664902)) (lf 132503030800529) (lf 53332555767885) (lf 3195149)) (node (lf 14966595743) (lf 105015911309471) (lf 15101272225) (lf 3293515)) (node (lf 3020201989) (lf 1925339) (lf 139104396091627) (lf 92369177608216)))) (node (node (node (node (lf 4630618117) (lf 12080873500) (lf 4630618117) (lf 4630618117)) (lf 100617059360931) (lf 15906480269) (lf 110620845065368920025317422)) (node (node (lf 2951695242168969035784) (lf 12886392896) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 7449468967) (lf 999917878962077846) (lf 17114718399)) (node (node (lf 32437673631771) (lf 16913129596) (lf 32437673631771) (lf 32437673631771)) (lf 4228341811) (lf 139103322218701) (lf 3178785)) (node (lf 53328528744465) (lf 4899512325) (lf 15638257831) (lf 3244399))) (node (node (node (lf 22541666230281) (lf 94569274638376) (lf 22541666230281) (lf 22541666230281)) (lf 1044928033423917192) (lf 62128917192777) (lf 62129789599792)) (node (node (lf 1220629) (lf 12482895930) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 119311307448473) (lf 16980517089)) (node (node (lf 6241361941) (lf 126458870415456) (lf 6241361941) (lf 6241361941)) (lf 4362444829) (lf 69825364451359) (lf 3178801)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 1117024664621465800) (lf 1474695))) (node (node (node (lf 9887797121270329483268) (lf 139649252048936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 129204227498147) (lf 6107619411) (lf 8523800679)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 106114751783085) (lf 6376087579) (lf 3227907)) (node (lf 1302559) (lf 11732696719620923834398) (lf 53332690051105) (lf 3350935)) (node (lf 11208532131) (lf 8560262142083443769480) (lf 62129722712109) (lf 15033171975))) (node (node (node (lf 647199) (lf 1491124) (lf 647199) (lf 647199)) (lf 130304007577765) (lf 118761551593620) (lf 8389615725)) (node (node (lf 18143619751945) (lf 123158724870216) (lf 18143619751945) (lf 18143619751945)) (lf 3959840803) (lf 53332555702301) (lf 3244303)) (node (lf 12819095703) (lf 140200551833775) (lf 1892515) (lf 3244369)) (node (lf 99517413499043) (lf 6241787981) (lf 139104396091565) (lf 102264782405656))))) (node (node (node (node (node (lf 286725) (lf 13892780056) (lf 286725) (lf 286725)) (lf 25841275035683) (lf 5167947789) (lf 1135037413930401964)) (node (node (lf 1433759) (lf 1474639) (lf 1433759) (lf 1433759)) (lf 1062946280693907596) (lf 531476438915366982) (lf 2089087)) (node (node (lf 88520954929301) (lf 139651399532616) (lf 88520954929301) (lf 88520954929301)) (lf 1482900) (lf 105180088500219139439820828) (lf 3277077)) (node (lf 53328528793629) (lf 4362592305) (lf 884772) (lf 3195229))) (node (node (node (lf 73735) (lf 109961632350236) (lf 73735) (lf 73735)) (lf 26940786663461) (lf 909391) (lf 140203907735727)) (node (node (lf 14026940553) (lf 14228570196) (lf 14026940553) (lf 14026940553)) (lf 11745452199) (lf 119311441764505) (lf 17114833121)) (node (node (lf 10404369013426501148690) (lf 126458065109076) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4501284809600976371738) (lf 139103053717661) (lf 3309861)) (node (lf 87046201075363972919820304) (lf 117111747322053) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 79791760605864921497911300) (lf 11274838056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32438613270563) (lf 101553901283135817486237712) (lf 8892402629997261095088)) (node (node (lf 46731190542357) (lf 126456320278586) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605713) (lf 9150593986187843240136) (lf 16711950529)) (node (node (lf 86322065875085) (lf 131956831289446) (lf 86322065875085) (lf 86322065875085)) (lf 1423205655862673436) (lf 140202833862871) (lf 3178813)) (node (lf 123708011454609) (lf 44535120453641) (lf 7449960491) (lf 12885426183))) (node (node (node (lf 112711552966797) (lf 11543273516) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 51132995624981) (lf 16712007896)) (node (node (lf 10256777031044749778950) (lf 139650862661696) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 97318390276241) (lf 122060556427418) (lf 3326211)) (node (lf 2080595991) (lf 140200686117051) (lf 53332622835744) (lf 3227975)) (node (lf 1400995) (lf 745551) (lf 7584194605) (lf 16643981319)))) (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10847144907794660253702) (lf 14027432133) (lf 62129856929839)) (node (node (lf 5435957261) (lf 15033860192) (lf 5435957261) (lf 5435957261)) (lf 3288719403) (lf 122610110881943) (lf 69826975227967)) (node (node (lf 720660063086346376) (lf 15033172047) (lf 720660063086346376) (lf 720660063086346376)) (lf 104465886920854) (lf 139103322218715) (lf 3277079)) (node (lf 18143888220177) (lf 106115624206496) (lf 7248314404) (lf 3244383))) (node (node (node (lf 1122439) (lf 117658213859356) (lf 1122439) (lf 1122439)) (lf 26391030841380) (lf 1958095) (lf 1974385)) (node (node (lf 1812111379) (lf 16107618416) (lf 1812111379) (lf 1812111379)) (lf 16040452263) (lf 136903762043081) (lf 17114800321)) (node (node (lf 120409073901723) (lf 139652204838996) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 53332690034775) (lf 3309863)) (node (lf 106113677910169) (lf 1630279) (lf 136904835915977) (lf 10469212167))) (node (node (node (lf 110512261243017) (lf 116559507521576) (lf 110512261243017) (lf 110512261243017)) (lf 58827831861283) (lf 123709085524113) (lf 1007699)) (node (node (lf 10182981046450943836164) (lf 139650460008506) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 62126769446953) (lf 1794139) (lf 1144052860462039232)) (node (node (lf 121506572181645) (lf 136355548954736) (lf 121506572181645) (lf 121506572181645)) (lf 35738356244511) (lf 140202699579551) (lf 3309885)) (node (lf 1335331) (lf 43985364631560) (lf 15906726059) (lf 13422878792))) (node (node (node (lf 139271) (lf 117659287601196) (lf 139271) (lf 139271)) (lf 3020201997) (lf 50583239802900) (lf 8389615675)) (node (node (lf 118209782161559) (lf 15435874371) (lf 118209782161559) (lf 118209782161559)) (lf 132503030833297) (lf 53332555816989) (lf 3227913)) (node (lf 6375858207) (lf 140200686117039) (lf 15101321377) (lf 3195211)) (node (lf 3020202019) (lf 12175328519692063703106) (lf 8389500973) (lf 17046683655)))) (node (node (node (node (lf 1409359877) (lf 139648178307096) (lf 1409359877) (lf 1409359877)) (lf 127004935774371) (lf 13758931085) (lf 69826438324327)) (node (node (lf 3288604689) (lf 16912908412) (lf 3288604689) (lf 3288604689)) (lf 4228243499) (lf 999917878962077846) (lf 572024230804963390)) (node (node (lf 972865490711134344) (lf 16643981391) (lf 972865490711134344) (lf 972865490711134344)) (lf 104465886920854) (lf 139103053766813) (lf 3244315)) (node (lf 53328528777233) (lf 1613893) (lf 64878568857638) (lf 3178861))) (node (node (node (lf 1122313) (lf 136349911810076) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 62128917192781) (lf 62129722499121)) (node (node (lf 3422740499) (lf 105565599039546) (lf 3422740499) (lf 3422740499)) (lf 26941189365801) (lf 136904298930389) (lf 16980582641)) (node (node (lf 18143888236565) (lf 136353804124246) (lf 18143888236565) (lf 18143888236565)) (lf 8389140539) (lf 53332690001951) (lf 3260715)) (node (lf 106113677893785) (lf 98531217821735768159698950) (lf 136905372803241) (lf 11543085063))) (node (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (lf 96218878664867) (lf 5839167571) (lf 8523817079)) (node (node (lf 117110136348821) (lf 13893107776) (lf 117110136348821) (lf 117110136348821)) (lf 91882494582086001678942224) (lf 6241869851) (lf 3162371)) (node (node (lf 990879889489084556) (lf 139654620758136) (lf 990879889489084556) (lf 990879889489084556)) (lf 69823216705583) (lf 9371950412022486253726) (lf 3277119)) (node (lf 2886000675) (lf 7969930299079227113608) (lf 1941613) (lf 14228185172))) (node (node (node (lf 253959) (lf 136350985551916) (lf 253959) (lf 253959)) (lf 95119232770189) (lf 120960776315076) (lf 8255266875)) (node (node (lf 963870386419851398) (lf 17046683715) (lf 963870386419851398) (lf 963870386419851398)) (lf 8855301943827497320616) (lf 68725987057749) (lf 3244301)) (node (lf 10671579287) (lf 140200551866551) (lf 15101206689) (lf 3342667)) (node (lf 10773096719422698307588) (lf 128657491869900) (lf 132507057873069) (lf 94568200896536)))) (node (node (node (node (lf 2483200005) (lf 12215091228) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 8707854109071898083468) (lf 110621361578709332567638062)) (node (node (lf 9731940489) (lf 1491011) (lf 9731940489) (lf 9731940489)) (lf 7449600047) (lf 122060220711062) (lf 17114587327)) (node (node (lf 50031738724379) (lf 17046683727) (lf 50031738724379) (lf 50031738724379)) (lf 4228341803) (lf 123709890863261) (lf 3211553)) (node (lf 53330676293657) (lf 5704884293) (lf 128108608413863) (lf 3285391))) (node (node (node (lf 40133852274697) (lf 12080971816) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915957384) (lf 53331750363153) (lf 62129655382064)) (node (node (lf 15944596496403) (lf 13893058618) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446959) (lf 136903762026649) (lf 16980517057)) (node (node (lf 3394345040695296950284) (lf 131956428636256) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 8389140525) (lf 69825364418591) (lf 3211569)) (node (lf 123708011454621) (lf 1035945575865442438) (lf 1080992019110232232) (lf 1490951))) (node (node (node (lf 9887797121271134789636) (lf 12081004588) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 129205167038635) (lf 5839151123) (lf 8523800663)) (node (node (lf 17044108140563) (lf 126456722931776) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849709) (lf 4501428942933745877018) (lf 3252619)) (node (lf 2214846491) (lf 11732696719070832476190) (lf 53332689952801) (lf 3178821)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 8389501035) (lf 15033491552))) (node (node (node (lf 647215) (lf 12483723322) (lf 647215) (lf 647215)) (lf 130303739076749) (lf 120960574849172) (lf 8389615709)) (node (node (lf 17593863946260) (lf 126457259802696) (lf 17593863946260) (lf 17593863946260)) (lf 3959840787) (lf 68725987057693) (lf 3260687)) (node (lf 14966579351) (lf 140200551833759) (lf 1925283) (lf 3293521)) (node (lf 99517413531813) (lf 7315529805) (lf 132507057627309) (lf 105563317338136))))) (node (node (node (node (node (lf 155655) (lf 116558433779736) (lf 155655) (lf 155655)) (lf 56627600613411) (lf 7315628109) (lf 1957999)) (node (node (lf 927837191354318982) (lf 1695924) (lf 927837191354318982) (lf 927837191354318982)) (lf 1062944631225090188) (lf 531476438915366934) (lf 69827243663455)) (node (node (lf 84122774184073) (lf 14227767375) (lf 84122774184073) (lf 84122774184073)) (lf 12148048020) (lf 105181121531399715726917660) (lf 3162391)) (node (lf 35736342749209) (lf 4362592289) (lf 7248314404) (lf 3244381))) (node (node (node (lf 188423) (lf 10469629980) (lf 188423) (lf 188423)) (lf 22542605918217) (lf 1712335) (lf 140203773485287)) (node (node (lf 14027202705) (lf 14362787926) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 123709622509769) (lf 17114833089)) (node (node (lf 102815008792731) (lf 131955623329876) (lf 102815008792731) (lf 102815008792731)) (lf 104466155389082) (lf 139103053652125) (lf 3326245)) (node (lf 88521357631641) (lf 13691846853) (lf 136905372803303) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 109962437656616) (lf 92919001391241) (lf 92919001391241)) (lf 58826892337187) (lf 114912724066449) (lf 1007735)) (node (node (lf 46730922074117) (lf 131953878499386) (lf 46730922074117) (lf 46730922074117)) (lf 62126769446957) (lf 8265118743802991411352) (lf 16175079617)) (node (node (lf 121506572230805) (lf 136354877866086) (lf 121506572230805) (lf 121506572230805)) (lf 1423205656265326620) (lf 123710025162911) (lf 3195197)) (node (lf 8265006124671624773784) (lf 44535120437257) (lf 549499634927362090) (lf 12886007872))) (node (node (node (lf 112160656195725) (lf 109962706092076) (lf 112160656195725) (lf 112160656195725)) (lf 3020251173) (lf 46734814781461) (lf 8523849851)) (node (node (lf 10256777031044682629126) (lf 14227767363) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 132503030833321) (lf 1810525) (lf 3350935)) (node (lf 6375596059) (lf 106115691372719) (lf 53332488618016) (lf 3260743)) (node (lf 1351717) (lf 876623) (lf 68727060930637) (lf 16644104312)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 10847144907794593103878) (lf 15906513101) (lf 69826572574823)) (node (node (lf 2214731785) (lf 15436513382) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 119311441649815) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 15034081376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12752183462) (lf 123709890977949) (lf 3326231)) (node (lf 35736342732825) (lf 565315) (lf 1892455) (lf 3277151))) (node (node (node (lf 1237127) (lf 123155772080156) (lf 1237127) (lf 1237127)) (lf 22542538801160) (lf 1712209) (lf 62129856946257)) (node (node (lf 3422724115) (lf 16644489336) (lf 3422724115) (lf 3422724115)) (lf 16040583343) (lf 119311441666201) (lf 17114734817)) (node (node (lf 119857371906203) (lf 123159664394326) (lf 119857371906203) (lf 119857371906203)) (lf 12550750362) (lf 69825498701915) (lf 3326247)) (node (lf 123705863954585) (lf 56630687899719) (lf 136904835915945) (lf 10470088732))) (node (node (node (lf 756688309946753158) (lf 117659019165736) (lf 756688309946753158) (lf 756688309946753158)) (lf 10994520702001000833058) (lf 132505178546321) (lf 1007667)) (node (node (lf 99516339658901) (lf 12885450816) (lf 99516339658901) (lf 99516339658901)) (lf 62125695639569) (lf 6376104027) (lf 1144052859925168320)) (node (node (lf 720662262378037388) (lf 138554572243056) (lf 720662262378037388) (lf 720662262378037388)) (lf 69823350956091) (lf 8265145767599913156766) (lf 3326269)) (node (lf 2617548835) (lf 43985364615176) (lf 1958123) (lf 1105999))) (node (node (node (lf 253969) (lf 123156845821996) (lf 253969) (lf 253969)) (lf 7315234853) (lf 46734747664404) (lf 8523833451)) (node (node (lf 118209782210711) (lf 16107044931) (lf 118209782210711) (lf 118209782210711)) (lf 106114751733905) (lf 68725718605909) (lf 3326217)) (node (lf 10805829783) (lf 140200686117023) (lf 15101305049) (lf 3244363)) (node (lf 3020234789) (lf 1794253) (lf 7315497005) (lf 17046757502)))) (node (node (node (node (lf 2483101701) (lf 92369446043676) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 15906611405) (lf 69826438324271)) (node (node (lf 5436088337) (lf 17047126142) (lf 5436088337) (lf 5436088337)) (lf 7449468971) (lf 122060287959190) (lf 572024230268092478)) (node (node (lf 972865490711117960) (lf 16644694136) (lf 972865490711117960) (lf 972865490711117960)) (lf 104465886920854) (lf 139103322218709) (lf 3277083)) (node (lf 53330676293661) (lf 5167980613) (lf 64878098825254) (lf 3309933))) (node (node (node (lf 22541666164741) (lf 138548935098396) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957412) (lf 53331750395921) (lf 62129789829200)) (node (node (lf 5570224147) (lf 12482797626) (lf 5570224147) (lf 5570224147)) (lf 35737416622125) (lf 123709622493337) (lf 16980582625)) (node (node (lf 2214830101) (lf 138552827412566) (lf 2214830101) (lf 2214830101)) (lf 8389091373) (lf 69825498701855) (lf 3309867)) (node (lf 123705863938201) (lf 127008023060679) (lf 132506789159081) (lf 11543830572))) (node (node (node (lf 42334217805837) (lf 136350717116456) (lf 42334217805837) (lf 42334217805837)) (lf 102816082665643) (lf 6107603027) (lf 8121147495)) (node (node (lf 116558702772373) (lf 116561118134336) (lf 116558702772373) (lf 116558702772373)) (lf 91882494649641645491191824) (lf 6376087635) (lf 3187075)) (node (node (lf 990878240020267148) (lf 139654889193596) (lf 990878240020267148) (lf 990878240020267148)) (lf 69823216705567) (lf 1843297) (lf 3309887)) (node (lf 3422871587) (lf 8560226109437932765320) (lf 7584194667) (lf 14362001415))) (node (node (node (lf 385031) (lf 138550008840236) (lf 385031) (lf 385031)) (lf 130303739125901) (lf 990910679573102740) (lf 8255135803)) (node (node (lf 1253401) (lf 116561655005256) (lf 1253401) (lf 1253401)) (lf 8855301943827497287824) (lf 53332555767837) (lf 3162383)) (node (lf 12819095707) (lf 140200551866543) (lf 8302034753247350751392) (lf 3178833)) (node (lf 95119098552483) (lf 1679437) (lf 139104127639725) (lf 12080840728)))) (node (node (node (node (lf 4630683653) (lf 102265050841116) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 663631) (lf 110621361574202983892762670)) (node (node (lf 10805715085) (lf 13423263816) (lf 10805715085) (lf 10805715085)) (lf 4058562945784431853606) (lf 123709622509781) (lf 140203706269886)) (node (node (lf 50031738707987) (lf 17047347326) (lf 50031738707987) (lf 50031738707987)) (lf 4228341787) (lf 139103322218653) (lf 3293473)) (node (lf 53330676293649) (lf 46734412128261) (lf 16040911015) (lf 3309935))) (node (node (node (lf 40134926016521) (lf 12215189544) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915941000) (lf 62127843385361) (lf 16175194289)) (node (node (lf 46730922074131) (lf 116560715481146) (lf 46730922074131) (lf 46730922074131)) (lf 35737416605737) (lf 136904298930377) (lf 16980385985)) (node (node (lf 88521223397525) (lf 136354475212896) (lf 88521223397525) (lf 88521223397525)) (lf 8389140509) (lf 105784551419033653416149022) (lf 3309873)) (node (lf 106113677861009) (lf 1646665) (lf 1117020816129196200) (lf 1491079))) (node (node (node (lf 95118293082253) (lf 12215222316) (lf 95118293082253) (lf 95118293082253)) (lf 102816082649251) (lf 102157552558725185994768402) (lf 7986798679)) (node (node (lf 47830433718291) (lf 131954281152576) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783081) (lf 14967087323) (lf 3260675)) (node (lf 2214846487) (lf 106115691405495) (lf 53332555735073) (lf 3195205)) (node (lf 1351843) (lf 647245) (lf 7315742765) (lf 15436144742))) (node (node (node (lf 9961593105864873607174) (lf 12886376512) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 792728653582860428) (lf 1761367) (lf 8389501021)) (node (node (lf 13745371906056) (lf 131954818023496) (lf 13745371906056) (lf 13745371906056)) (lf 1378133375235407890) (lf 68725718556749) (lf 3293455)) (node (lf 14966841503) (lf 9371810785588751483038) (lf 15705358498) (lf 3342673)) (node (lf 94569275629730) (lf 5436448781) (lf 139104127393965) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p2294949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96c1404b5389ea1a022d1c3ef07e61802176c5a3062d0b7617682dd010d2d4622b86528edb0fb430d876d0f4e1e625a7c52b09252d360778310961b1f1c5864b4b81da1252578c8bd15e12d260268116968f199c3404b45843a00425a1c6210b492d06017803106192cfe2ea8b3d83ce161259dc53d0a72269259cc5d515892cde58d846a966b14ac599c6070d3d2cbe597807e966301fc0d08b2f8dee1e9438d4b2988da19345944b2d8c1e165224dc3b709352cae3338b298bc21a023aac75500fd1bf63ce86fc92f70bac0dc897a964f19544594b2589c20caa591c659114d2c8646188cd0a6623024bdc44f12f526264c4881e963f00d41ed4b1d84ba0ca258dc4670b111f7e3ef80109633012c1b3830e962f137c2494b1581b6121a589c0db06292c46130832e86cf0da41b38086961f00c401985a493bf0bbc4ef4b0d93de0c3a585c37b06fa021a584c0ed02292c1e02380a8960b0df457b4b038c9a11aa580c45509112bfe1888afd805e004257dc43b0c792be61878217010e2bde074831095eb086418a4af384320c4a578c7c3010d2bbe06d8aed8a56125a575c3990b112ba60fb825904fd2b9e1798ae5809608f2571c45b0a5a1212570c6670d292b7e02f81b302b11b563d286d500191d863d187608ddb1e8c3764add8b6a19923bac77507d92b6e3328ad98b661b3a56bc203062d2b56250847895a7144427249e586260c4415589e495a317443224acf854a0c5a566c7ef13f92b2e06d80fc95930e642374ac78c9a11b2562c3990b052b0e10385969583080c1184abf84262682193c127064d2af61d7859692d30ba416d808685a70b4c4b4807e957706442b346f98df201fa55cc3af0b252ade06a8304956b05e40984ab380ca0a1a558c445155f01fc3bb87a50ded2ab610c830e955711542364aa9818a2a22553c6b712852a9621d83ce954710ec2b3476f8ede0fb2550c2cd153f01041194a9d88aa11aa54dc0ed09312a661cc858c952f00d41194a95833a03f2549c4f715192a462f28584951f0e644ea4a8d873211ca545c349061d2a260c88a878082040a542c0ed06212a0e03281589503084c18747718f121b861f686e10ee129fe101859694fb01941444a7b82ea04c253cc04101fd261e0d7898694ef03b41894a758a2211f2539c4e1025d29c603f835d0eab1bf43ce875494df03a40434a6d85c2021a535c57b002129a62f98a678bf20fd23b5c3b709251b5e36b876b07d9299630785330d2d298e3d386d894c30b4452fc4410c7929761de85b10771296e19584e30d3d072e2e4862b055e0aa419441c7838e02040e54a598122023c1c54227844e073c1054a578b86160a52ac17909c61542529c455090d1a661e5809307911a5e34c86470d2d2946325864f0d290ab615682a3047928c61718a3092e725cc1844a4f867e205a526c2590651292e51b80871493049c1b9832a946f095c51b4a478a961392522c60f0c6d290e2ea868294830edc24e4a3f81ae0c1251ec1fd1477035c1844a398eda0fb2507c0d5141d28de1b88328932b1f1c4ca4a358662232a519c37706f2021a518c1f7046928be23c8888945b0d241c54a2b84b20cba514c0d1141d0d8e1b9831086c30d841b14a078a661a520b8c32b065e05c45034a27819e0c12512c3770651288e10b8a2186e20c3250fc4f508e528763ea899494370d241884a1986da0dbc0434a17847a076c11f4a1586be0c42509c259050128461ba8310941f149423c4a0d8afa0fd2505c38b14130d241954a07854e021a208c411075528160fd8308940707ec1814a0183c600424ffc1fd05ce08fa3b3c79d0ecd27f64b1830693f70edc24c45a38b461a7a4fcc33b10e927de1b5831093eb08f44d4823e93e71eac4ca49f1897219924f7c21300210d8e1b1808693db224c4f5c7e7132927a6018801093cf084c18649e582e2021a4f1c01113c3084c18949df85be021a3dbc7b71329080611f823d03b608024eec1f90605276e2f2858c93b3130c4ebc5b90cc910361ed83d9081a0eaa4eac45508dd1c4e3d3871293a71f8c00849d18f8e258a4e7c7e7002127364e682e305ce237a4e6c86305e221ca4e5c1f713931eec00849c785c607f411a49c589ce11d24e1c7b70021270627b84728e631e9c39849bf8faa242404349bd8f8e00424ddc7c3002126e635288da8e6b1e7439a49b790fe22544dac6b9112526ce26184af12691c1e3d28706936305e409749af88220e9a4d6c0111357077c18149a983b600424d3c6110c12269603f83ed0df2268e3d3876c93430c3c189817b01e5267e1ca847a933b146423c499b897a19924ccc0d30609265e27b81970ac526564b18302932704ac27249918c1e18e24c7c5330ac5263629286829317086418785a50af20abc31549898a3a143c1fa49878382021a4c2c07f008a1bdc3d286e89307049c195498181aa0c224bfc05f05111c063b486e780fe1b9c380497d89fa158a4bdc05f015125e61ca846e92ef02ec182497588aa194a4b9c1fb00211b76006807f0db21e9c37c46db801a1b7436d497181760c224b7c39d12db00341f686db0f461dba372c00d0dce1b924b5c07f05aa25a637b87a50e75259e0fe830292cb06ec0d5808692c707e400849618b56086411e495f873211aa4aec1dd0021256e28a852707e9256621a84fb0acd) (ReplayFast.packedGroup 6 0x1a52516ca2d1196254c615894f112a1b0c61b4c39888a1592615c8b1119622544958c2b12ae1ab461b4c2b985630de61a88e297a712fc5e94c35866230ce1818c3190ee30be0fd87cc9857204c36289411856240c0208be698571fac61589a1060630b60ed87cc985712b433285ad1292183c32d8c2b04061652615c6c512820c3c1a4867317d62f5c4a48bd5126d30a6101830e945b28b460bcc171125309e307865b0d2130962b286330d2d308e2eb85849843115c274846c983f182c60ec5d70c71306e1ab869498330e5420e4c178606077c4e74c158bf61a0a609c65d12690bde04082f69823017c0274c0f8af6273a516ca2d117e201c35c86b70d421ad446b8923125a249c0ce834f1725303606d8312891f123c1894c0b91aa0fd2604c027004a03fa5f9cbf309312c4e1018b1295df2bbc07e4c0786a20d4c3714c05888a1b5c3bb4c038ce60d3c5eb4c018baa2e025ffc88707e92ff6119823103ce080c18383130176036c07f4bdb861e0c4c0bd80f2975706740c7882e9147228c1fa4b83833a0e2a516cbdb0d721adc35086b5145a231c46f8951069e2e0a5cbc30501762a1a5c1cbab172d28b635b86b917b62e0c44c88b510fa230c166819d060a02ec54a80db145a0c425fdc31106260aac5fcc1db04412e9e21d863a97071ae45ed8ba711362f044db867317061ae446e8bc10d720c0c5f58349061e076c4de4bf381de15442494b8397062f0435c8bf311b22f5c1a4830f043a26f25fbc0c517eb13dc2364bf38d722f545f9804111a12fce5c186b917aa23445f3c43b07320f3a5d3cbdb059a2e9c5f34bed855608825d3cbed174d2fc63398bd6974f1a8444b834f174d2fb65cd82cd17da0d24187820304592fbe521858497db0b345d34beb8ce62f425f4c65b0c1e19cc1a78692974f1ad435b8b97071606745d34be7859a1a8435b88a9116606741a7838a97cb0e542c44be389d22f86279877497b72f6c3fb4bdf887a10c45e44bdb8ff61ae435b86a10ffa202c40a8673069e2f6c5eb880897b71ad43508bdf17362f6a5efc80f17a220525eeca430c712f6e4068bd515d620025ecc60b0ea12f5e32e8a0697ab12b45e9c5ad0cc92f4632d860f0d252f3e5c587f4979b1b8c3af83b2979701fc37e87370e2e09440918324979314bc29b89a4978f00ec0cd8102978b28144e74a67848a0762434c86914ce21ca5e1c45908d92f0635c86a111c92d7608c8b5c9533179454c4bbf92922ef62bd87cc977719cc3498325052e17145dcc07f0f3e186a5dbc6e3176b2ebc36d4bb394061f325d8caed0d292ebe0e687cc975b20342bd87c8975722445d4ca0313a52e9e4468ba594061f3a5d1ca030f4d2e8621a89a4973f04c40aa4b9d86621fd25cdc1e706052e66198885c972f0cc44378873172b06745c9c2cd07152e46198886c971f079c4b84b8d8836180a5c5ca030f912e2641b833311952e1e50189ba970b280c3d14aef95de158a5c1c6b90d6e236a5c0c1ef0b092dfe210870107692df60e686d896f707bc5484b79858e18f25bbcb7510320cc440f4b7586660cec4304b7383de08ca5b8c849108a1b725b7c8eb121a1f6c36e4b6d8dce1e4a3bec76d0efa1b7257bc35f071a2bdc4b442e385c60e325b5c57708961b2a5b4c049089e02a25b3c417082611f252ec12706e60cb2193c37506510b6e16d82e906c20c9c0434a3989c20cba3ecc25704b21d6c04347d1850a17d41fa47cf8fba00423e6c7eb00211f263d580108f5f1efc00847a78faa00423d2c7d900211e8e3d780108f3b1fbc00847918f6600423c2c7cd002110a62148a5c8f031f441fa477d8f9e0042011c02300211dce01980108edb1f2400843bd88520ef21dcc42907710eee21483ba8eb71f4400843b588420ed21d9c42107650ec621083b0876b0e441da43b387220eca1d8c39107611d663ad87588e9f1d6c3a747418eb61d0239cc75b0e711cbe3ad872e8e4f1d6c39347218eb61c8238cc75b0e311c3e3ad870e8ddf1d6c37743ed8f220fb203fc79100fd00363c8800c8e3f1e4438f47658f221df236fc79d0dbd1cae3d1872a8e471e8c391470b8f461c2a3afc7a30ec91d463d38a388db31e9c36c47478f4e1e123a1c7a70ebd1c463d387468e071e9c38146f38f4e1bca37bc7a50ded1bfe3d287508df71e94388445f8f02117a1f6c77307d90bfe3a182fe80ff1bfc03f46f78dee01fa371c6fb00fd0036371800c8dbf1b7c006442d884a1db20e5c42d03952616012898495cf16dc5734989917a2622113c025044d083e014820e841700a410540e3804e038a106c0290419117e1c9845e8c3b109430e4445883e111230dc4250c35187e212861e8a83108c2a0453f884614fa1d1c38f0745011601280448087009402143b580560ed21d9c02b07650ec601583b08887107c22140e7804e039a072c02701c9114e1ba869e80a700b4029404f805a013a028c02d00a1109e213845281e700bc07940f5805e03d2078c02f01e1088601882208c5310b4314455188561542315c42d0c55155621585548a9f10ac2a745538856154a5b2c14714e529562158a5496c71c3437ec6fd00fd298e0068a630e112d86599863a96bf116432947558eaa0d624d1c3ed13461e2a36cc6d900192d7605d815296b70e641e54b59812608ca5abc6370c7a182c16789a496ab)) (q (ReplayFast.packedGroup 6 0x1d4434f85c108560fbc2ff841b16ee21b40aa854d026110ae32b865908562c8c2a588a288570c5c5a08011085608741fa854b12611c56124864918c22fdc237846d0cb2191c3258c850e2a325c15d8c9a992f302437b8745192d1c566048c2119061d443ba86f90e9e314c2af80fd0e2a32ac1928243068d32ae15d8299053a08b42c0863898a70aec31d863d0536160411642499842320c6048c5300f6062454380fd020605a40b580dd02ca00dc2b2856309ee13cc124838b059a32a6222877b0ef21b6c3a88c9d85f619d412683248493320c64282490cea1dd43a786e503d632742c24249990632a43288325048a1dd4124824d068e00343a642458e9e1b9412283469953320c653865305f61b6c3a48c97992e308a653c7750dca31c617d865298a731c40ce8c53194b0ae4651c34b0715314e0ce8ca1020600dc5438a951812314c64a4ca1883e108c2b24c95833a308464186f70df21bf437187770f1e1c3464c8c61192a19d43a84c9988aa11640734c959842320c63084450aca150432980df05f61b6a629c19d1812320c166838b06421a0c2ea8639084a314a638cc21190631fc6428c710576326c64a8751086a13cc31e840308e5325664a864d1931327e14d863a993330846418c610eea1d3c15d8bf7193218e464ec5e5068d32666108c8318c20aec3ba874f17ee0a6c1168c9783de0d1a64ac78b0e120aec6048c21192a115422c85411932101401b8c96993718345ee4c979842320c64b87749933039c07f4c9799061b9410281eb0459325615d8c091842320c2378c611922324c32982fb0db61dbc3068c1c992700dc010823299230bf43294c7f923a1a9c4694c719812308464186f918e2193433a8c7598c21d42638cc090df230246418c66880b10d42798560873f19543398c57181231dc641839f07060d3c34a869318f60ccc639840512ea2f8430c861718be14fc3c587130ea23184328845918fd3186236840108dd317e641845513aa11b42008c4b8dc21e242834be198e61bdc37e87830f1e14fc22a89d508da10042834975869e31ec63b8c0918e1101632a867318ae1a14330862d189a182c36886f90dfa155c63a439f873e2f1c20280718caa00ec0818097012a01c46418c09046218ec119860f039e25d432882fd08de083c01086d90e5125d60e78c830ce6311438dc729041d0e7e38d839f080b101446d86bb11bd101635f86bd12790e7e32a8c8318ee30243398c5718420e7c07e8103006e10141aa869317e20a5c30b8715064a194417d82fd08da1b945f047159842320c05980e70e121c4c3a8812309e6270437dc3f90acd1016641867318ae1be46488c570dfa1c345af8974873f19546108c8318ee30243398c570322312c1aa86950d26156c30c82970c2e0a4c239846d0ca211645dd81230e2a1c5c37d86e10e8a0e7c2028403068e1b6c0f48270989719546418c77181219cc62b86f91896195463b867318ae302437e870d0df21bdc3a281911842320c329845508b2039c07f80370db2318464183470b120e742c285df0ea12d4612281d505ae08b238dc655190631dc604867318ae313437c8c5f0e36040c01b8b5119230bec17e86d896a32d4437c4c4783b60c4a38dc65518ee19cc62b8c09189a1bdc38d86f91906069408e8c468907120c2c9497592ea039a647c13908d9047622b811d09e231cc26e4c8d98e614fa5a8cc8316a2311a62fc655189a320c63b867318ae317a641c393071e11ba62fcc090df219cc32a8c6698ab317c64680bb018a02fc06387b91102221444b8c8310361a94351888d112206741668159071601541a5834d18aa1be463e86d8991b320c44b86a50d462234448819d059a03f406d838b19170d24644c31110f5321e48686bb1221321664288e50d46237a642c6a70d7a2542641c8970d4e21fa62fcc5f10f531fe0918bba98ef19cc62d8c1b01f9317e51686550ce6317c1a7833306621a543dc88811036217463d8c77017602fc063815902a6017c63e86d918fe061c29b838b111a0b34640c6bb112131fe44387b90f7619cc62b86f90516021c0bb8175062131f60e689c898ef19541a78c7b0ce61a5463c8c7698f70b2c0cc838a98f3061c0b580fc98ef1954339834f0d2a31cc44087b90d26315c638888d0d762244626860b0df21bf463ac7510f1e14fc555840113a931ce22b84cf08d931c61a7867318ae06746018a9507160ae437e870d18df039c636c2fd16bd31ae29980e698d3319c632c0bf018e3192633cc21188d317e51686550ce6315c3dc887f0d7e1af4446889118a2313462f80bb018a02fc063881b02b2015463386f903363152633c67311021ee4632cc4f0db1318e22b84e90a5e1372630c1e9068d317e32a8c4d111a314444087b90ce6315c6294c5d88aa1164531ca6301cd306e339816b1835316e0b081630d29316659781a498af1094211869098ab00ec16784410135313e17d8c4e98a730845e38c470df1314633985371835313e0f58b1b0ca52f6631e8639086a2f62626c67306aa184c3494c47988e312e32882fb05fa312623783a10db1311e6228c3f984630fc2c44c4583d607c45af86d89887308c2c68c3f873a1d42516ca2d10b230fc42b484b90960fd2620ca050f2130fe41e88410d72210c1988c3d907630ee5018790986f178c3b74c2b869e) (ReplayFast.packedGroup 6 0x25a40f3828900be28641c645078a0e172e116820311620dac1874507923223cc3f481f103d60a8431e8441123223cc3f486390c7a10d462a8459017e11b42af80fd09ab22c406d89f685ef0a5c19242a18bc6175c2c087750dca116405f846e823f03945168813119624ac1668333106e198431683830d961a14369855709aa246c48c88f30fd2172c28384cd08ae047c0f382a1193e0fd2150c06514fa2acc0aa82a105ee04c208fc67707d60f841668a9f045a08cc01b803b19d218ec221877b0eee1bdc1a58205071632ec36d80f905fa047c05c4ce9853601fc371879f0c3e195c103865319cf0bf436d4ce58c7218f414d8aaf955e110a64fc57d0f99141e166850718461e0e54f822d046600ec3c185e30ea21de437c8443193d1e0e31c8c4305361be2283c2cd03ce07c40f5830901760e7c38a85e30bae160436b84730f06141a38ac6390c7a10ac38a8bc318a9338e48d83f48b9728b4330862d0d961b4c2ea86390c0e172c30083ef08360554098854902ee1a7a072c0e51112338666e868299bf0d241c64cdd8baa336e5cd858499b30b04119418d807606340814cd18bf617fc48983f4998b19645294c75894e23625eecc8318ae1a543498c730a7e182c22a8c74848b3024373877f0df2320c339863d0c7210ac221860b150e1d4408e8c5881cb28b4072824501760c1443e42458ff6091443e88b50d7e230c35388cd18422f1c35e88c711761f046688bdd05761a0c66286f90a6e06246124cc5917622dc2ea8b9b18852f7661088bb116e1f045ee860b0c26331429b81890aca101407e81030c5e1dd406e803719af1b9466ac1eb0b09334645a86bf118630841a48c6719a20acc1c64cd199a20a64669cb9b0459334645a86bd118e1afc46186a7119a331645d88b70f822f62633c18904a705a407e424590fa1fec12282530176031405f80c70612207c0ac8c67118e02ec18487fb198a1a0a667c34915ad33160f388bb116e1f042fc85fb00d221840ff8089057e073465d86db180d319e0f388bb116e1f04166822d197608cc14c835300761be436c8733839a26ea129c253118e1a0c2ea85fb17022182129c39f0d0a0e0c45d88b70f82198431682cd0da2155c1298b93030e063c52186550c7a18e4215860b0c261be45f087510ce21a52129c39f11761f045218351059a18f431c842b0c1e094a1cfc03b0491094e1a982cd180e1b9c395877f0886010454f8cc50461091646686a50d46230c463887d0ff60b340ce8b93117622dc3e086830baa298431c829d048a02ec06280bf018e0c2440f81e702b208b402a827d10c209c40ea85c50db61ccc129424581fa05a453840e5945a09141cf80e512ee1fda072c0e50ffa1afc40586550d7a203c6108c51189a19cc40187a90ffe333c1678c670df1333e6288c4d10061ea43ff8bd994862f62666c1950acd332e0f3822c97b318f45ec84410df133261a487f906061f243c6c1db061d0e7e1cf880f066230543fa439f81ca0d3c1c186730caa1a1440187a90cc218b416686d10aae2fa43498c4d0c160ccc3fb87f10f1a02ec1cf478d869e195419986730716316c34a8c7318be2f8429f8a590f1a331e11982310e5633160e7820e989731cc2368b9d98c2312a072c8150d4e1a9435187fd1016203c19987f101ca02ec3fb839f8ffa1a0c184815904fa2e72072c7fd059a0e7c40187a90ffe308407286830baa3304530863d0c7210d462a8cc305361be437187510e5618241074cc3845a005c1184cc1839a1f2262ac6d90db61be4306876e81cb200c3d48a4301c90e7e1a6818b17250396166863d14c20bf422c846d0abe2e4c1a58321069a0c7c5af86fd0172196438680e4848b31541cf8244997f21cc65eca0513a532ee11980fb071532e61498692996f01041174cb589d2158a659c67318ae0bec2cb8bba9963009c0128100995f14c42b14ca584662cfe0f38308937311142b3439f81761a0c59f8308848b28b41cf824500762f1c65289b9049306640814245848a326465282491371329635386bf128526e64dc88e4993332444a886bb1285324635286a31279092616684d5049231fe20f84250c7513561a681871725092616682490d06175431e842b87f60fe4239424998fe30241668c830856063c26a86510c9a115c22c824906961a0c2ea86390c1a0a5c3ba83250e32048a124c2cd18121bdc37e82490e1a326453c44d5831e0b34641846d08de324c652867709aa324434185d50c7232bc14b829b064a08c417d82fd00821b541244caf8dee0e641244c91859a324c1a586f70df209240208a9f0462073c64886d8995b290c31e4ca5859a1c545ee4c7f98120b34641864b0c8e192432b846d18c210ac0c783870d06175431c871507d61354192829700fe1e7c30f47158a0e1e2437e860d0dc110ae60482cd150e2e4c1a586f704931a0c3bb85d5088618f2122c71519063084124864b0c8e19245fb8c61085601d40c48c7f190a03f40b480dd02ca0c9408180370d0609142ea87750b8a308c115863898ff0d340c4838b020608ac5f7471598fe0674650442b8492192463086591842320c2ab8715033a10ac64d87ed0d461f8264dc19d150e329437b86fd0eee1e3c222854d8a821592215c3830cb2198431682cd0da203f401380db06621a0c1c585d506920d2c31c86f90c0e))) (q (q (ReplayFast.packedGroup 6 0x161250cc63d0c72110c3bd87790eee1b6c3a880dd0c1a1bda4bcc63b06922cca2a6cc09190626921a3c0bb12f100e651680551082213442c80390d7a210c1988c15107500e63f9885910aa00e442186a70d7e216c428834701760c1441e434790b220f4610865518a2313442287b110920d1c0cd810301222f621a3cc210caa314462687b110921be44228849060609260f38c3e80731fcc41e803901763104198883a80730e0c42a88590f62212433080390d0a19543398c4d069e107419986d10d2a155c5f08a59049100e641e87b310b61a94428819d0a9a2b3c01c834714320ccc15982c7109e205c41d8683188217fc2fb884b0022152c27281fb0deb05140f2827e80731bd40ce8103152a308442287b110921bf4373878f023e2a0c01c843b0aca150422a80df18e22dc25bec6090b252b3e5218a6095071b8c4c2870b000600644ea80e68a9b1bd40ce8103184221143d888490f66192432c846f00321a0c2ea8a610a9a31e464f8565087601143758b7d0021153600c89850dfa0f1c3c7854c8deb0af437a4a1981c203f24bacb3f1975246e0cc86e280e301c408046258762165a2e5c03709ab07c4119411f8c9a19d433b8c610ee9039618d83210ca501be11981cf0461015651680e51256232c02a894f023e01bc47186c70d6225044ab865518a101be409811f09aa02ec062883702a604640ac815b00de253c3f5891b0cc20e0c1a68187068e0cc4159887700be021c2e5862512ae1b343398c1b0d2a0404295853d008224dc48184a716d5189606380bf129e246447987e90d5e25044ba864d0cea19dc5da877b0ede1894279846a92eb21dc15980c7017e23cc3f48c4f0db61dec458837b0c4a16242c181e704561754080828101b62b3a312c39d073211a44dc45cb8fd6246c32586470caa195c1928957116225241208b0b0c4a087c15844d580de253c48c88f30fd210744ab86af0d62250447181891842319c54a8c79193e2a1c08181650ac6159401b83fb1951107632a8c76868f0d34160c1870715047e44a8813083a047c06280bf018e0acc4a7891911e61fa426a85cb11c61ac44ab867319be313c34986db05261d2437182c1068d172e16582b90c0113564a7891911e61fa432a89570d62238c16582b9176d09162c4824d073a17c208fc94f023e24643f489410d8e1abc4718957073e0ae432a867306660d3c5f08694823f0acc4a789190fd230845e3811f048a238c35889570ce6135466f8cb8848b2f1c0ce8a95057225d45438245020510764a78813123223cc3f4841d017e031c2e589410d8e1abc47189570caa19cc1a78c7b07161a4c30080fb0f070a6c11845cb9026031c05f85cb0f0600ec5c782328f07031c05f80bb123223cc3f486010dea238c35889570ce60d54349829b19960c0237ac19d1945180637386e30db607ac62785890cea19dc1ce87748b97246447987e90caa195c4ab86b111c606741c5834b175e1b6c36c86e30e5200ec283c20f046110764a7891911e61fa420e89410d8e1abc471895706660e7c32a8673069e1a543498c7317c20a6c30b8c5f045a312c29f8651188a1e2a20ec94f12321fa46108bc7023e107447186b112ae19cc26a83550d260a6c66944d58ce6246447987e90dce1b8c37c84d503e210e226ac673123223cc2c4839d0eea16142ef85c310ee1a4c1758cde887307ac6738c44883b2f1c0ce8975152a0e2c54381030696091601b8c94823f30844a789190fd2192432a865918c2255c64d86b111c50156072805511290476032841c80ab039402a8b7b10ed046e306863880e32c4c1184055945a0394409892b023e232c471811d0c5a246447987e90cc201542e0807105660aec16786fd0dc61be43c7811b12ae1b2432a867319be155c300411b823a246447986850d66250408d8751080a0e742798a9d0a81047608e89570caa172a08ec6b309aa2502038c8e30c5a246447987e90cc2141c4ab86c90aae10e44bb84570caa31343398071023a2f84122846f00fe1a442c0872d0c1e08b432982fb041d141e35989410a0e046e4bb8c2080ab238c465891911e61fa402a82b305760b3c08d89410d66255c32a86730b961bf437186f90f1e337c300cbdd017e031c62786da82370b3c15d88e30c5a246447987e90cc2155c36484d50dce1b8c37c811b07ee1e0c3ba8c3f0cea07c40f58c690db6192405f8bf7192d046e48c88f30fd2338c266811a89ab062426a897701f9046e16782bb04ca1bdc37186f90e8a30fc0f881eb0db60d1c22c8bf680ab238c465860100aa250435989570caa172c339891911e61fa421c811b018a047208dc7e911e6246421c84570caa3134339883700ca056405d807108de2f843e6807f048a1a440e6872d0b02183c107822c80ab0fdc1f782650c5a232c47987e90cc2155c364878300aa141c2ea841b00de056c0c48585193e07c40f586db0dea016c5cf811b106d1e0e22b8c2117ee02ec54188368c03238c316891911e61fa46718601099a01544a086b312ae195421c85cb92ee31da21ccc1f0f06307c32a8c4d03e207ac150863d0872091406285ca887301c421c8715817e25b22e5c6e30e2a02fc36d40558c5a1fac48d86610aae1b24283815b031225a42e581e714320a2441b80550237031427b811b0279327e05f80dd01f9286648d87eb02b6) (ReplayFast.packedGroup 6 0x177413c88030f521ffc239846d080611643ba83a119821b92128c5e106460ce43f883370fea19b440287ab0d0213d440586b3102a330412882798176056413c87f884a3200c3ff866d176a1a0427787750e72195462682510e5e1d443d4841d0dca0d5c40187a90ffe2d5c37c8099012613521abcc4d06ae1a545f58167041e0c94328846f00420064117441d8cda195463643238cda176434084f510161acc40a86550c16332434941a5866a1ff205cc039017222240d2866d066a0cdc19c824b11221ee4440888510361b1c358888d112e13d432a8c510d020c7c2ee832308060ff4239846b0ace02ec05f80c70ca2066c07d8153023210741aa86930c322eea20ec6f900fe1b6439f82d700dd0c8e32a8775083a02fc0638322883b1d443b187750e321954628846d08e62aac5e38a8d08b20e842a683b102461b941aa8205196506962f081a486b7039c08041a586b60ce444288810f72092c1c1866d176a1a0427a84ef111a1dbc3598897034a02fc0638c7d0db50696336868109de13d45da81a5175e1c721adc24b0cda176434084f5111a1acc44b865513ed092e19a887e817300e405c824b124e0d6c36386b1124624b432a841d124e1f54484866d066e0ce4435882b05d61d5c66f86950c0210e45e34601924e21ac17585c31056175448388e70fa618042f58bc88c031f54484829b052608b40f388a50512017c30047578d221a4c2998bb71241107632a8927120e1f5448488e70cda1a0419b833909f213ac435882b083a1dd421c82eb18a2241c3ea89090fa62f1c37383550d2a156c0818035008223dc452897b0c030d9c1c6441d905621ac3ea8909083a10e605d815904f2229220ec65517ba31441c1890711ce1f4c5e3807f0dee1be439f875d05ae33542c185cb0db20e8c17e8a79016e194a1adc33511ad092e125835a8647313c372424b864619b419b83390cfe180412584390cda0c8c19c867f0c02092c06380bf173e10723a0c73f05ad118e1f68796883b02ec33f8b7106720cdc1c1866d0bd610743588463189e1d5c18f87750e821b94012802900da01dc16b8230863f19b42978c63063e2b823abc7ef123e20e443c815904f222ca231c655164e1fbc48f883910f209e40ac441d8176118a125cb71181211b423986510c92115c22c8403083a2e7c5e387750e3231141d08c510dca2694091835504960c92300c5dd064719b43408337067213d427784ff0646107405d80bf018e18043ed890d11d61dbc36d81cd0f9d10761c18c0919061d5c36386b31222254420e876e8eaf320c6048383121a24f43b786b11286107632a841c86470c8c21cc0bb0872180636384638fc6244c419887302b209e44564439921e1f74417886f02b209e4454432387d20f9c1c18c0908721b1c359832312a110e660483e907ce0e0c49e86b112860c8e32a843917ba0c8a1adc3350f8a233c46988df0cda198433c83370672218c41084630cfe17742f5835b11b61abc47286550c0202ec05f80c7189e054c37281190eea115c23584dd073214ac29c88d118ea2daa300c46d08e6115c22c83a10eea0694372803b00de0254081435b8f8e23543e288cf11a619842ab86cd0d0a311405d80bf018e05640a9805f00ca0464300808705160d6c01d819b0ace026403782330dca16043ba864b88ae11aa1adcc45018e02fc1ad81890ac6159c0b5853102021d440208779088918060948c0b0afa26f21adc6f90c0201fc36c864b0e7e1d5c0f5835b16a20c92622cc2115562f1c54687510ef21e2c22285670ac206242a0446386721f1446788d311be19b434084f509de13fc46d86af11ca195451684630ede10760d2803b0206025403785cb18da1b6a0d2c7510f161dd4390841d0caa15340d2835501fa040c34a80370a7e115406f8ca688c719545ee87c5119e234c21c83238076040c04a806f0462172c2c184630ca60bf419186d90b8e1ca430a820e8873107432a843917bb0d5430bc6170d2510e662c86f90dc6040c01b84390b0917163f088ef134902e601c833501720cdc2e2886b01762f7213cc05f06ce09e2620c2b30c712f7650287a697b314ac2e8869e9437182c34945c5866e0ce446b866d0bc2171449186b3125a195466a89f714352ede3ea8909069222941c68b4d12d11dc63b885049437195462689070fa6107450d8baf18b1286e48388e70fa603f408180db006e00ec37c88a50e621b6412882fd0166286c19249f78c16171c18e86928b8b178446b890711ce1f4c316866d0cc219e42ab86c9178e1a0427c84eb0b8a27dc0c4855f134a0aec31e45c599aa2f1c34288d7120e239c3e98c2303e2160c4fb81890abe18dc31e8c530b8a3154115807f05fa03fc3ab80b306b60c924fbc0fd01b627dc4524279860209e41c64bb589fe179e2f38680975f0b3c04b863c973f107c211856096e30e4c1c7846a966718f454f8442950705a40b2832481731c7419c866d0bc21a0427a84ef09fe2a0c5168cd51812320c05c4acf8eee110a38ec66d0bc21a0427a84ef09fe1c74541c41f084a18da38ec71d145b11a42c1471d99aa32c46418a8282bb2cf418440b981720aec1678c5902be28b407f40b98b9618f431c80970e3a057c0ae8a7908861dec36d82fd08b202e238ec1a518b21c74306875095072a1c07e8103006e00ec50c8a2d8456)) (q (ReplayFast.packedGroup 6 0x31a612488cb0bc231a2682c4ad13ad340e1ca89c49a0310ec2b040e38156038a678c6c319e133fe22e870b01c50dfe24b8313055605fc1bf4cfd8b4e199267dc65b199533e632e8cf78c1e2ae267ac3ef09be27da679c5b30cc933c640288b499df0e542c14ced843a0c5a675c43b0ac903c624c80f1092533a623a83a719af17fc34140f182fa03c2665c60f0b252f9e3198ba10cde1a4a5eec30f06921a5a3e1c6f70de20162191c32310c109263e186b70d7222d435a86a1119a231c46187c1116e22ec1248bdd031606740cf87fb098612c425e88b9118222fc21d840517ce1be46658cd70ea12f9e1a88be699af13a42b04ccb8cde182c3f14bdd8aca10ec45c84ad1182197425c88bf09861fec21a84410f8222dc45d8bdd14a6038466583b30c1e29943f1835119a719bc6694ccb8ed21d7c3738c0717cf184c34b4bdd895a12e446088bf0cba2c8622a848484931f0c35b86a1164212b425188b9117e0e6445d88b70f821adc46186b5118e1a8446687c3164212b445c84a3117e1ae445a84b10ff606743318be7199610ec297853719ae2f7442083cf0c7600d415982bd047e092437c4cd7917622dc3e08ccb087614dc2998cd699bf0d4415e838a99af0f2431d82bd16fd332e21d86130c162f24279856697cf00f45f347c38d6e1ae445a86b50d42233446388c30f8222ec3328ccb0f8622e42d685b9118a210430782cd19ae14cc66f84410c7530de2eb8c3699bf196c30783530e01335e35c88b50d6a231c35086b70cca1f0c45c85b910820b3446685ad118a183c665835106a6230c3e088b71176335c66f8ba10bae264266fc65b1935335e35c88b50d6a231c166863a9213139c52147c38d7222d435088cd19961adc46186b5118e19943e188c50b5e2104484843b0aca1ae445a838719952426166868f174d1f0e1df86a1119a1ae445a8ccb0d6e1ad446388c30f86163c1dd89090cb6183c21d835106a61f0445b88bb0d2219bc3388cd719be269266bc19f0ac9332e35086b70d7222d435a8665119a231c46187c1116e22ec66588410b5e16e446288b919ae0b4415e8cdf19cf183c5e886970cde2f2266fc43b0bc6291266bc8b90876183c31d4ccb8d7222d435a88c7059a332c1c54cd38ce22692665c8bb0d7222d435b88c303161a8446686b5118e199466586130f82067c0cb881f033a1fec0c0860f118a16b445c843b0c160b3445b863d0bc626943388bd716fe0f241e68399006a22fc068811699970b3446688c30d2e332c5d388b8999714dc29982cd0f8222ec1df85ad118a196c31d84410e01332637c87110689330640f8cb3944e21f2654c035056608d2651c51108f1326e3388690974311045d04c978456040a64ac5e50c7131d6299856098d316140f3830310f9317e0628a92988b17dc1fa4c43833a2a1a5eec2cd174e183c35088cc976f07e44dd49af935e11e25d7c33510f9201619a880481b3045408981b301b12dae61a889496bb22d4125833716af1eac4314b518946124a599c763076129be1528a6e964f29343e64a6f83c2098a536c2f314d928fe07b8a3e945b0ec43af876e8e0316542c982090e020ec250cc0d108f127de1d38474818700dc0618102934f0d9c1878311043e29ba4bdc5df17011b7607080df0db9244e1d187430dd5243e0698308921314ac2498b2091ab0d246144805867a1fbe38a887c8fc7197429986908fbb03140c78a868fab18f431c8441086a269a3d5c3030eaf07ec4de42258cb618e411285948e73220c2d6888e8e67067427a856708d60fe422247318bda2e0238ec05f02b11c662f08b528e2b2e1c430415f82be05ac2b1467d8e1e1e4a300c1890201176614d8293045913560af80fe88730a4c216411b8576046a20ec095046509463d688231349069659f8588817302e443e80b90ff622fc01c81a504a20e0c2f088c70d8e1ac446188cd0cfe19ec45d88b70bda17742f5841d018a2aa40c8818d184230142b3441d917622dc40f83430e961b846108b5d18c5094620e8251118d107636386b1118623341abc4f5168d094645d88b70f8233541ab86810c9a09421abccd5070622ec45b850309ea19f427784ff11861acc4668357058607bc62182330ef200ec599435786861d2c39a86e1063f307c30582bb049e171a0d2c1a5017222d445f8039067a19fc43085dd0bd60c7c05d8301064707ec4dd431f917622dc3e0846d04f2115c22c87750e661b920d2c0b9007222fc45a87fb117622dc3e0833d19aa0694326867d04a319a4335858308da007c1ce8714834b1fec0d288c7116a1a0427a84ef09fe230c35788cd145a335432a88bb116e1f041cf8279063e1dd43a886e513760c8c37c83510d2618641284323830e327a18fc8bb0f8226ec18f85c70d221a4c14a8c79049e1cc437c431f8c2a09462bd88c4834b1fec45a82cd0c7a22ec45b87c1034a193433e86690cd611ac236801f07f202fc66b8774834b19e4330862d0da61a045da84ef0ff622d42ab88bb116e1f0416686390b9633540d280bf08d21b9452b8774834b335416685cb0c7218f41cf81a51432110c07e87790efe061c3a8860d0dcd06961cc8a79150e11bc0af8c5c817300e405c88070fee09440d24279874207c42c44251900a1eac3368251101e1b1c358880b102a13d432a8681066e0ce418f87f50fe2) (ReplayFast.packedGroup 6 0xe2a559cab3112137c6501887a941b37c45064e0b819e0c02559cab3111d381e05d8d569c0301041184dfd843a0c3a6f9c65d111509ee12c8dfb1c0237c46f98c4504f60c0c44a4b4f86922932315ccfb184e0eb45a742a3854618aa6f9c2591bf637ca567c3990dae2b3a54bca9701511f462bd8a4d1bfa37e43e88891069222544478d8d112e38161ba887a9567363444b42db85b612d455942db85b612f45594e0391220b3441e47d184b20ca419781771bf6003c6f882dd0fa10b6e5268dfb04b20b6c6f9c1df050d28ae3fb8883153e20f216dce03001e28ac0bb82dd04b20b6c15983491be637e470383270af6222c7028dfe9c13199c5eb4e07801e17547018a2b02ee0b7412c82db05660d246fc8e071c0b38144464e079c0e236a6f9c4a31be5381e4568afb110538161c5819d0fed380e6fd82591c03077c13f4dfb9be237ea6ffc8df11a2239467c88dc9bfb37c42928683188b17fc6224dfb80ca28323e8c2850bfa1f426fcc1fb130137ce6f88ab31be628326fbc89117a2223a559c259135e2acc23a8147065d2ace12c83a70826077c5594df58bc216326f9c3a50a4611d204fc15302ae027c0344df1825628aa5e1c0bf178537be16782bb179137b6338852f0d2218bc2b0471b8db21c6a6ebcdd70605276e1cc89da9b9b373442f4deb945a164a6f4c25504fd2d6604c8b589bcf21ec6f38dcd9b9a0c0a6f3cde7060a21ea6f3c85f0d7a22c435888b30d8e22a4333887b01aa22946f2c5ed16a5378e09581549bc3360c41f4ddf8d2a0a743484ddd86aa17643494ddb807604023cfc07f0f3d37660f287ae9baf077c3d74dd583ba1eba6e9c12b065537462e683289b9f02ac0804dcd83f61eba6e5c0d508f92cbe37e870d01cd27c66cd8a6a8b6716cc4f841a3965e068a6b9cd7306052f9e20f8be699cb00a46724d63807634b2625cc831895276e0f789da945b0e445164c5d8726317217cc5af1ac50bd617a808305f1329e1c78ca69343107c4d04ce598fe33925f0c42317c11f5663f87d49897108c6254c55884a31526d2c38f1b492f7e2118bde9b4719746d14d07884a341a5d0c41f174134562118d148dbb009c36e4b3b88462cea3bec0230ef92f262118bc89b93197c2c94a2d884628b236ac38f0da931760138c5c8b8b24442e24251904e094202ac22300a927966cd89e4957f003c55f4d3d8bfa34f2533c2fb14cd2d764028b5c98c719c46314b6b866a2daa5bfc02b16fd21a666888689b8f03543d34dc5819e1f22668c5f719a1245e48b83f4885300cc21443bd80660ef21ddc0330775232612488c896fb115c22c86e516f9370e0f0822096fb1da43ba83b116f93706166822c9b7f02ec0894dbd83f61e7248fc91f07e936ee4418cf91115268631a89a0892327743ce448d892212341ea4db994e61a0a607cc0f128d36ce1948259139d2c6623e85d519dd0b7e58c82ef05be36ca516c5330a5e28b258cc2190b622c626dbc02f006612626dac4e70d050ee601983b89b670d9c5a680869b630d7c1874daf842e0dc41874cf58b2a23545324bf396a233d45f94dad9b3600426b1cd630cc936ae21e819f0acd36a621e85649b4f0d2454087c89b4b0e5c1cd896c9b4714cc5eb864d090905ee189817b061d36864ee87de9b3f27bc1894d9d93ba1f324d7c9af08f5366e0178031062536663dd8abf1391365e54089c89b2b359418949ef806227ba58cc4db1631364e3078d1e9b23183c3f14d8f8cb60d4430c86929b1b199c5e84d8b93ba1f3a6c4cba310d5359e6b3830e9b0f07e43d24d8583f2270a6c1c3031b0307e43d74d7f83f21f3a6bec94f0d4225426bdc6b513a535e620983aa9aeb24ac35a892697bb14cc6ba860f04062f726bbc8dd058e21c26bac60f0cba165258ccb19047935ce616830e9397272c42e4d7191ae1ae449544db805a00c411e412589b604926b7c1f90f9935b62f085849ad714dc34a4d698cb62cb26b3c2130f49359610989c89ac3013411f4c69809608fa4d0cba10c66171a079c17501e51a6e10e8312855f08dc051823a855b0864156830f0b5e19944d082af0c7f08642d7869b1ac218fc11e49a1843216bc6348b0f0772130c4d042ad8b5e19946b182191ac208f4156863f04321a6e2bc830f0d3618aa6b1c219091e31a26b0c02d14d520a641483f49abf0ebc32e85929abb127c28b89f694d3245c5344d5b8b620edc2d24d598f0200425aac5f516a9355e563868089db13b429785629aab33bc23a4d5385de0b7c1b38087062b03a418a4d5181da129424c4d4f826e04ec2b34d4d89da14bc2b0499f933e162236ac6d51a971d741d14d49876e12bc54d4d47822e05bc0894d458e561b8a6a1c293051e16526a0c5270bf21a0a69fc2f1046d22f645e895a9a7b0b9c53e4d3b8942124a69cc0911a6f024c31e4d358126023c2b24d3389461992698c6e10f1e15025dbcbb7060534be1d7848a9a5b066c0804d0d89ce3432695c5e10b0534a60ce8d2789ea158a692c4a301e1348e2ee81eb12d934863038d1f8bc218e268ec0bf018e1b6268dc0bd0db5267606a899c9a3316bc3324d17869206041c64d158a6a14b44d24d1381e60c42688c3511a1f0d4c4d24d0d872a11f2685c3af0cbe165a684c5b913e1341e309860b134933c621d8a4498d316bc2d242498492232c6348cf1118d)))) (q (q (q (ReplayFast.packedGroup 6 0xc0c0848bfa9e7320b43d2833b140621b279bc31303b636b270ac88d1c2a27c44498897111e12c426184bd1e5f222c4418f2f11113cae27a8f2a97db0c4c5f683109e6b036c5804f338652370e18782a51b853cc606d8a529e5f0ebc7824f2d8112292a795cae1070e158a1c9c391072623a429984849e530eec24e4e15911a225c70a80ed01b627c4447888b0a66122c66283af111212ec4414f27811e068a792cf1704413c8e1d788249e43009c015848a81c710841c884550a6629945eb86970cde19c430c80e31e413c0e29280d10d061b443168d410be63c0c1a4832b02562ffa781cf03111614cc5eb8da30d2e19bc3388f2103023a840a94f2188420e2c7288f1d05720ebc21640e38316067c0714f1f866221f2071ccd30dfa318438680e29e3b0e2c72885650596301275ac02d1d693c6e3858c069c2b0c4c4f883110556385278cc1e3062d3c5e18b81e106513c5640d8f13866621f2788c85d1e1f0cec40d4221862e0ca4152822093fb366c4fe4f0d8a6633126d4c8d9151714cc10c8a8a962b15ec4e44a8b9516193458a8312981b14cc6068cc4951708645458bd6832b06546d44f0b90de3c2652e87ce9e0f158c72884e90ea13c162998b20979b10845e64f038722368c4744f01804e00ac58087d69dff19bc3b74efd912a0cfc40d4efb905a300c40f4ef983d61b6a768c6e3180e0ae41c547838a6636ac2b0856308620e240c5838717ae368c34b8cd3078a1e0a709ce091de20e1c76887d181a21f4456f8a4b005e00c43f587a51c260c5a77bca5d0f4d3bd63418ef38bf61b42778c895067a21725cccb9910f93bbe1cc8b3715193bb60c585629dd72ebc44a45a59b36169272ec0ed1cb92d1627b8d008b4b2d1418942a38b4a15e41514ee99c4a205a773c089010d3b966ef842d0d213b8e60188c89dc3288452480869443087c5104edf83f2273a76ec6650b4e1b3a76dc5130a462ffa346c83d1122380c5ca868d174d3b66496865d12413b5e3ce865d0f49304e60989549be737cc44b4ed58ee63542769c4970a5611e4768c4e70ac53b3e3518832841f00a41074ecd8366043a2a5c54b0d3d3b2e1b58a849cbb39741894ec981da12642d08312835b06fc0d680869d8f254432e89329d8b255c32d89489d8703b450a4ec1928619744974ebf92ae197449b4ebd894a28a275dc1b3010d258653689609d73366c5858af89d6f170468a4eb58092021a759c54f0d3d3ac6459865b11553abe459865d114d3ab61568e809d5703b424c85b98cca16bc2dc83ba9d53146c5924ea791ba15ec4de4d3387762a6a679cea71a6520364068e81096203b424c8cf30775167625880ed0cca167424c4ea79aa216762ce8a769d033a0432d865d1261203640a865b10193a962ff85270d052d0e2d58b429d470b942ff897e922f145429389169d4304ac1fa4e9f88020f22725c375062d39262308e491c953a761d283f49d37085c0434de79bce22b274cc4450ac13a5e0e680109d2b129c3b54e93926215ec3d24e918d4a1abc4a74e8f843a2f6a746c4e717dd3a2e6db80109d13036c0804e879286147c41c4e8582d20402738ce7110c53a06740894a9d070d241864e818cbe24e2553ce81154e255a740c6a10d56250273fc0f3065539f62908c0a8e0f016c07387070de139ee3c985409cf3232473bca5d0f5d39d652e879099d31494674495b94ba1e723adc75b12b52d3e3ad8b4e94bb1d6c52e43278eb60c9a16fc75b05bd277e3ad89de988b1d6c62242db8eb60b6a13dc75b04f51f463ad87d09aa71d6c6a949a78eb6269a536c75b14d925a63ad896887eb1d6c1fa4af78eb62bda1b3c75b06cd2c2e3ad8b0a94671d6c5194af98eb62be216ec75b05b927963ad89e4930f1d6c4c341718eb605c2525c75b14950d863ad836093171d6c4c540878eb6021a4b2c75b12c939ce3ad8a5d002139c63ad8a5d1379257e32484f512bd39be3ad8a5d0f9939b652687ae964b2c946ac4e6b8a22148448b4e6985f236bc31f4e678d6a2152053c0a5014e08f2732c57b0f5d398e20986829cbf397c4644e618cb6303a72fc75b14ba273a027c0a1009d397610e89ce9cb715ec4e94e598af61f3a72bc3fd07f2162a72ac929106a14944a94e5389ce159a728c56307f61592727c5c30b09393638580e69c9724ac41b85230a26338a724c5250a2214844144c1592a621d460a894c95fb15ec2508afd13f5391e4a385b5128939166da85629c8724242b34ccd80322612443c44119991d6e3ad88869c83139c5a34e3f8bc22b12392c00d0e4a07d271ec3af090938ee1ce85829c730e542c64e37853208b271ac705019938ce09d81370ac538c630186829c5f11040ca85649c5b17541384d458a66294a107cd45041d323e09b8c8e9c571934613460181c21802714c19d19d5389e66a820e9c4b14cc4cb4e2383be07fa2d6c5ad17f11d6e18181df0eb5388606d848a9c3f17b42c24e1d88d2162270dc3870d2938660cf86e69c2f07bc1164d178a662f5c68b85629c2b078c1104e1386923822708c639134218da707c515132537ee0f283289be32b144414b4f82f636bc0434ab3897e12a41dc4a5d8af60c9a2e2c6150b89283642d885313222152193c00f04b237ec5068df114ba2acc5a7832695670b742fe8284864f09646f8832704f6280c5594e0d8302) (ReplayFast.packedGroup 6 0x199401980d915b22802511c2cd1b252806084803301b22804797888e9403199454d8ad907750366084803313e20364500888e940f2f744194a018d6a22445ee888a81b31ad406c82490ce60d3c6fb40a190da219c67c88728067028401989f1127516962888e7c89bf05a424340338066028475340338066028408484df019e034c5008a071d923ce42d285331806036c52988be940f20c419988c4940327c4418892501b2265c2998930920b3bac3e8cf410f07206c320c9c914ba3bc226fc0a101c500ce182883d060a00cc7a6803301da042443e8673069e2ec2019c3050066065c08484df0a66158c4cb84e7145d137e0cb888b01da190476988888067206c019847f09be22546978e0911120d247788b1d1db61f4226fc47f072614cc79080a102123c0c447888914a6036c3dd8ee1110a06cc0878049013a220c0ac84e70f050f4643883270fbd00ce019881a81c72c544474033814204247498a4901da241424c8a210066021c0d9810f013a053c52a84968143028446d80e3118622341bfc7cf0662280c43740e38212028407180bb10a2223406780d3105e1f3c491837f1556139c281894114061a0c600886e86ff163c06c892e81c70c1444640a18142038c10d88d910fe02ec06780d31042235c0f1c4f7155505ce18381e7133d038e182887f01430284071810902e6034c06881e31e263bea0f1c0ed06fe0c420b9c0a101c6163c0848173060a3d32050c0e3014203440698efd0142038c06980d103c6086e07683131b362802050c0e304360c1477e81090142222c2998e131129086e182883d060a042405080e31e06078e44585331036065c51140e381c6078c26f8f4d04360f420f1c10901da1264076877303c60c4a071c0e31e762222071c1090b1e03640718a2704363ba4427421b944e163c7808f390a66294c7418f0481c704242c780d901ee3c04445883d0a66294c78280db01c60d2478b89c881b303b424c8d9b17da0c4c18883bb0436076c1b980871d6a0c0c06c44df9242300c45f43d19082213c339834f140d02860768113022202844f2417381da12641dd849708f211ec26f83d10aa205cc0874a238ac6139c19d894b8d063bcc42e492d81321592482cd3309323c94019837306e2021c75a8ecc8c832bb44cb44c58a5e32d2100c3a10b1104264f88bfb0212252c3208939098a130c48283af097a24b479a8200898b04244f88bfb0c8224e44a58943112e131425d892d08aa288c05d80cf17ea20e2511cbfb02122b3444b44c59272250c48e88f5120a13141d780d3060e079c0fe887915c62af42c985890b0a0a6c1cb85e50bbe1d443cc861c93fb07dc11a82d905ca021a320c0ed040327843ce4109840204245fd89f11276279c258892f098623ec1d784bd1e6a248a085c5b519f224f2084cbfb021627f46cd810913c5042e1008bfb13e2042c08489e10fbe12f426186410cc702ec3d3878519f2274c55586b509ea1f32320c4b10f49042e51180db040212f425889f1021624946a289308217288c08580e9005e080425e84c317f6198c6b388f719f2249c2da86409acf14cc7984d2f8a663caa331c10b01d2130c25886631ace00bc185823d14da34ba511cbfb13c2288c4de4dbb9b762242511cbfb0402278425e84b114461e943d38e250f45361e199881a944708045fd8a23049227842588c030f4934be6dd893294473d24511831106e6366c043420197f608046978f290212361a11fca6d047d3ca610089e717f5361e6bf83069a5f08044464d0f8db2333e394820a93cf27843e749bf89b63c3418389b383f21e9a26dcd87060d080679b89f10402136c295853311b203b42578f2889b708044f888dd09b6036c07688d91366235c25d8d2f11a126ce46c8cc511c1190e242864d0d2a333c2cb44db84022fec1b1c9e1137908064d989f106c6080406d80ed1e96223c4418d2f11150d8e25d8888840308044d98bfb13e23d1c2628f4b1dd6136c0688f4914460c441a48373010e2b843f5420193662fec4f8836301b600bc07680e90216080425d8921124a14cc243864d184e249c2db864194da285c3d34201898a08047a584db9a1e223a100c5250d061b442fd86430c8208021b1c9b317f627c426d84af097624844928c03117e288c1b189bf0f4e084c4f38ae70692299449344db89b614cc29589f10776127444544db93e2223c4d984db1e9e343a7a8c2031579343e3dc8881110a220c40d888b075e065c6af86150c32368c57181951ca2343a7a7c4a51111136e4d98bfb1e8e13140688f4909b63d3643e8c031115136e2928a2306c61a0c36880870c86190426d4f49808e06cc0864f47894a27843d34f41867e225275dc1a71d7526ce7a08f4701b63d246a289b29e932fec7a08f47005e03a44f884af01b63d2478689309e933d247a5c53311153d267a48087198a36bc61588c09e9302241c98f01198a242c7a489330c1e309c20286970cde19c46884f49809a16dc5368a170f493d1e6cf8bfa9d372d0474d830c9e8b1a4c6c7861517913d0e34385949e832fec23084c51e7f03b46cf4c2b8ce630aa79ec33b10dd311e25883050606042462387a49e77289c70ac30501a61e9c4158a03067621aa5fdce1513e22fea741c0db0a66289c07b8303132e20c43d180e303b63a0a79bc3050606042479b4bfb860a)) (q (ReplayFast.packedGroup 6 0x20dc19e88189c572244710c5e508762de22c6c4690b193866521858a9c27277451387a29bff14dc77642d58716159c14982d49bd7067c1c580990acd37564ca887e9b7f0cec41a4dbb8f460cec4e14da984de160a6cfc42508461a5a6c1c38f0b1135fe6c1887a9acf17cc1fa4d4590de28143e74d018a663402699c33f103934be19a8248825f0ca4097832e99eb104c301461b9742186c21687a1086e1b9a661c95314030cfc5008834946b0cf451a4cb590ee0cd4430438181060e02485c3fd08c500ce019890a981b21fc3e3c7c7135930064d6800f0f212fee6838cd30d252f7634b86950ce2341a46dcba910e500ce01988da825f05dc097403380662f7443d4bed82122f9e1948dd506052f763df833b12c6217a5dccb8510312ec60fd87a29213289c576458d921216325a7ca5d13a52d1635a889095db217455eca5d1391236e01988db10392a6e35a88ac85ab026403f8be70e7e0b52509c1fb142526be1a48109067626fa343c52f0b120e641ce86870d262f447a28615135e2a2e0cf82c507151a1e33786871bd528be33c860f0b0a26bc2ea85ef0d061dd4273892d0ac5280619e8875066a397a4facef510e927c619a8ef7117d010e1188cc30085279e19e89c293c7022c3e149bf9cda217a4d7c5850b120e74231c4630be1266e15f838a91d31a5434b864d0cde19c430c860f1e3a062c474496394060042498c2cb03260e2a496c18b1c31248673a883a921700cc44d48db944e236a47ec667176a341a47cc3991dde2a3423581eb03e2116436f8705019523a60cf86e719a62f8c2b088dd87f211aa46dc03310f51f5e1ce8a9d080e16323abc0970345198e10d8866812b025449645b590c61d5c18445b382b21a0c20d8068881b07ec4e74363940a1e9211fc4251771086e52e878482170e644334109869e226206cc399034900ce3218033112d028622b854080670424019823f022603644eb8d190cca0eec2da8a9b04361b3c33c8967144e028449d88fb021624ba050c5b50cc202841b185331402103449288fd168a391a206ce2511ee33e46ba4363926223e4499860f08760c9e2f286368227198c08940d9864e236c019810913ea0c9c46d8033021223741b1804d11a20eec2d980d886c70424019832711ba236c57683bd11b214cc5d288d1081a2f7446f4327847e00cc0848363005a198c53583268cc701344d74327821200cc1b1804d07762a6c01a823f0cc624ec49188fb064e24ba331c04d008e00b433187d71dc6273c1098b4e8faf14cc3eb8925174a23da3ebcaf906921f5c3ef8213169e2fc446247d78a662e943c2899b13c2036c4df46638f4a278408384da86c708fc0198109022627c41b1411381a6044c183802f12c50d8e3318109006608fc6cd8aed077a10341b1893d127635fc307859517d2080c4618235169e0acc17286390bca21ba1b1c3630a661f5c4f189248faf1f5c51789268faf14cc5ee894d198a036c6cf440d8b6e10321b1c3bd077e242c3eb88e9126224841b184db105a02ec0cb84f7081a1e9423985b7039a11b42b383f907422df449949e3932e2a2a4cdc0cf132e2092331c3bb021200cc54d86631276248c47d892f075e2c0406d89e68cc7042401983bb1536366c11f899b0cc614cc4f1892511fa251421d856109ee2a2e513883093c716cc5ee88fe9337266c4a38931124a23f42998399198a275406d8dbe9337198c299899b13c620944cb88f693c72a2c07489e295173d4418949e394da2af4101823503ce2bac4d9499b819e351c08b81130366036c0438daf137e3b8a331c92111f20e642c481e706c620b44b88a9286c7033c26d423f847e21fa193c3af16b508fe0848033064e346411f836313ae23ea1b1cd191d5624bc49d810b0cc908fe193803306c608fc023804d0cc50d8e4cd8d0906c616d456c423f80660c9c6cd81091d56275c444888315b22bac2da89e303ce03a411f4663821200cc57683271b36198c07480871b5e09245458c0312622fa44994a8b9b5e092410b86b50b6a0b8411b8c03124223e43d2893703ee2b142f6886c8cc7278433189e50221198e3d286630fbd28a6715848686c703b44f08ed4864f223443f803302120c9c5768a8b11150c9e1b18efd06c622545d78ef1064e27221b1c033021228a41b189f595da36a21b1c03311ba3cfc46c8533174a23443e3836301b603a424389f50c9a309c46f4a2993e228a24fac04d13e928a60198109176201345148bed077a223c445881b0a66065c2b2842f145e0f6c5fac5b7112127d62db8a6d13e92fb607681090626080c54d83ad0b2e223a514c03302122bb45148893111622246b28c0c976304241dd8a9b111e220c44585b3875e14cc2d94ba5875e16ca576c0ed153627843b94ad99b76223a050c0a110e12b3629583490d2900ce3218032940f2e944374033806622324d7c0d3135d28065038830806700cc321c9ab1b5900ce019887e8b67388432142db875a33ea10dc3bb1bfe036654d88d8806700cc06c821b0d9e16cc44a833d10ba0cfc40d8eeb05b6272210dc1090066036410d8a01111614cc35a88910b1e266c39c8a291036065c6754a538af22ffa500c6b5111e380c4488a01049226442ea898d1b0d28be3078cf494031ad4447889111163ccc1a48a6481b304240198a0101b23b72500c1090066) (ReplayFast.packedGroup 6 0x164c328820d03b10f8e33c880b033a048c1a7835306a232c41f184f709ce328466484f3068a28bc3a4870b0b1a03f40818d350a66039c30bc0b516bd162e05a865287c7202c0ce8cb1024619e41a9819d178632842b185670a660f8c06280fd0206039c0498f1a87c706742b185330ace2f0c1a9834f07c6024c08080e7068a1c4438443e3833a32841a88353069e332216ac96710ad048e091880b033a19e4658838b07c6162c16a833b058e20ca2c5c4c51b3e13dc279882315a220ca16ac19d098a367c5b8856705aa10d456843e3901606741c583e304d709ac2c243e38c5a202c0ce8cb1024619e416a84e709ee3bd440c42d5833a13146cf8b7105aa37fc2b38deb018a27042158103078e185a091c1230da10b560ce85630a66159c6ff8b711bd613141c58d9f085a1a4c31982d505263b4437c875f0e161c441f180410ed60d121f1cd9f0df22dc430b83e307f2186c1d88ac2885b2dc432688dd1c31048e091842d09e6202c0ce82230c5a04cc6cf838b1a823094545826b056e1c5c29b858b08d20e844c281028e2f383c38b4c25833a0e2c6cf84e709e632c4111862d145e1a543498537052625ac52c8c2502053506405819d0716048c21682230c5a04cc6a0826b1589383e1c7858a9a8306741c58d9f09e6139c6588a2f0d2a1a4c29b8559052625ac52c8e8d020528be33c8e191dea2192216c80b02463bbc0ce8cb1044618b46f5819d0716158c29985671bfe13146cf8bc316e2185c1fc842b08d6031c326869305261b8c4c2870b06b5048e316880b033a048c1c584c51c1e389427384f3085a14ac29b8d41151628ba6a0c8450f62212431681330cf2350465cce19197225aa712c4c5108a1ec4424862d1bfe159c6f58e570c2d383e405819d024613141c588450f6221243168e0f09ce13cc216852b0a6e28bc5458d4186620adc4208d41134928be77a883a885b13cc42287b110921a5c34a82930cde28bc2164e0f871621143d88849026619e42b185670a5610c47128331056e21045ef8d419c1e17046a0884a9c4b37fc16a86931c3319cc3378671068a36e63a78774984b11a470c4bbb8662232238bcca10aca1a54222866f1e0e1de230bc4450ef21ddc3a886f70cde185a1f4c2bf16e5048e405819d194232c4099867907160afc15c82cb184a13cc7128f3b0a6e1bf4373874b1b720d140ce8cb10c5a19e40ce8ca10a6e1bdc3ca83e9033a328429b86fd0e2e1b8c38586f90a6613147a28c6d02462eec17d80e71a3a03f279dcca10c5a19e42b284450ef21ddc38886f718a20d12712c80b184a06741c582bf194204cc71285590082310c746c469079d389633c8e250d2a19cc1a24e258e9e1a546dcc4e70cde3bd44328be2984b06741c582cb05723284658862d1bfe159c37b87771dde395c2224ac388e62b0c68e43e987d217c42c2476b98da0d6a343c88d10160674262876b110a22043dc86871122337c7668ad106920d3c1a9887d0652090400a84e70d0617545308eaa802b0d4c0ce8cdf0ac6159c5e18aa30a661104603870b01ce040407e801513092b461c582d118491a1e446880b0ed6067431686871036031427b89c1020600647844687911a202c3b5883d033a2bac441868706920d3c43d887d06520cac52a8a2b09ce252c2f9868294571eec5248a6d0b6e159c217894b0be62b42343ce8d111a131444288810f7219e46ff85630a561a1c4478579129621f4339833118d5252e7078d4117fd1dae4a5880b044622340198f3b10361ad45158f3706920d3c43d824906562954712888b095a1dac1958f250b0a05d42ea8db89e6f3cdc4464f3b911a202c4a586b511223cdc1a4834f0492356479cca9110b928ae7018a2a9e6f088c7018b829297202c446894b14a7067444287b9018a13dc0c68e2501fa2f0c6ff8e4d1da1252e446880b033a294c27386d112960e2c1a4834f10f621f41948ef50d060c3c2f98a6e92970afc4a54a53844606745e18a531c060e2c1a4822d185221ea529c81b044631941a4834f10f621f41958d411e6604ac5294c65833a158c2998dff110a1ee433c8b831bd60afc15c8ed10dfa1be4385874b068a19cc07388810f72319454a4f318606371435a81fb101e2a443fa480b80661fdc40588e993e61fca405c03310160d241a787fb065207943e4480b8066202c3d487ff100619e45758bad0d0e23a2797c9dd1b893cae3fa8a050f913a663738bc90efe3a62605c5ff18153ca614c85949e3b181c3224f0988e6159c081809308560f1c22280450dde1dfa782c6d70dd13b6e2798eda9e0734d40804efd867e20ba77dc03702053bce3b083a29ddb115c22c81229dd309dc1974ee39e1220ba6f1c5151bc53b8652687a29ab33a9452e8b1d065604ac6ac4edb873a11ca769c2d107153b3627984350acd309666f838b17f614dc6124ec99bfe31742364eab99a6269468385c699531bac0224c6b85aa1a4a625c64d0cde312a5b1c10319520e2a387c70f17ae1a4c073829316c51c3e279866f19a62f8c149870f18d61a5a753c6710a5e1a526decdbd0605256e4ad88789acf07dc10a82388dcb17e46b3445f8dca117a5d7c33f103619045d74b51915622b44538cf9113d16e62dc8d0516a212640be855107de14444fb4e939caa27d250bca1713913a0e19e88669cfb0cfc19d88769cbf))) (q (q (ReplayFast.packedGroup 6 0x16f217fc4ab16950b861c88592854b086468c84a917b509ee2d78d191566262a0e9c307002b005400bc1fd1b090056707883a801b103443a4001800200344288d8b1119004e0cc86f8801b0e0c3428001001a004c19e894103de0ffa009c001140e2232006c001111a2e6c00086850706004c4a08d2f07061a14000801312820cf434283830002004c4a08f0b1df9000634283830066000461a827b0fee1ee444088850e1e00340ce892107c6031405f80c7085a1c94279846503a63864329400d84f61a141c1870f107a00cc3fb819d110a1eec3dc8c35112a00040f38349069e0d441a9887d10f60cac194811918ca206c5248a5310ba003407e8103006a005c0f68c5d159211bc44189850b020224530808711220b8415285b70471003613d8685070600040f38c35112a1c3c41e8349069e21f443d80330fee1ee4442832b0232319440d8a5310ba29540ce84c5110202fc063801509e611940f686db001a0bfc77f8652802b20f41a4834f10fa21ec1948351033a221444087b9002a158c2b388911456220c5ef85c11295294e1958b1d14a531960ce80c509ee04f44e0801b1bb1294e3dd812b14963a8c5ff470f87061a14019827b0fee067444288810f761ee461a88950002079c1118a53103635cc1c589210566380c11582cb10ba21ec2fd810302020a2405f805f18ca292c3878c5110f935ce3428383186a09ec01987f7033a294c6f5888511021ee4000834f06a20d4c6b98c8b017e036c6b18c070df21b6c38881e9068938b60e8832495a3217452689c887c7367c4908c8307c524860ce8269071510b6490842d0acd0f8e0ce84c50716040c52c8e2d09ee13cc70c8ad10d2a14dc1f14e2d958e2482712c14716221d6a12dc14d0a2a1d6c622825b050d37660ce80151e1135ce0ce8ca1033a37ac1a98351069e2a545e386f90e2207bc0f5834509ee3b22625c46101ad30d613d8ac38cf22eba4cdc33d067e0f1213dcb9b00031a141c18013000209ec42c8d9d120909ee342838300260004625890504f630d4124427b8d0a0e0c0098905000200cc4098c3b033a2b0c27b88370f9a09ec4cd887695871a141c18013189600040198813033a158c299893715863bbc4814c3b869235cc4584b2f804e2cba540c33d067e2014004c1d504e1000634283831bb21a141c18c4b000213d40098905033a34a42b38533001202640498dab046630ec19e886d1586219a004c33d0692002461d883b10be2a044e14c3b92ce30ea707c1fb0f2100266948533033a0d243428383001221b442f831101b62b0c433804102012b0e2568ada80130c0c0fd876d060607ec0ce8ca106a60d440118ac2800f0d3c73988c880031a141c18dd9067e1a141c18c4b00262414330833d066a232418181d504e2067419e8667060a383c05d86950a6e108c5e38b8305722b0c000800700121ed40fd877c9c1f21940fd876c9bff29743b64deb818e3bea6ecc0131bb2312a5cec33f0fe20cf44028305173a1fd26ecc03310260cfc3f88813067a0cd43fa8d7b8492351652e87c89a833a5c68e4cc9867a217465cc33f18d72af440d4c4b80261b3261ec96710e930967378836973b29746e24b6d867a204a490c6950a5e108c5b8892096bf25c40814ac389ea199c2628a2f134a2a2e2ee8680945f17ac34049bf866a2322490cdff18d51a1e1248437886e0ca2009c0130d0e202e18181df0f9d0ffe009880b0d0e0ffc79e80c50fb6243477a84e7178611b45638aab08ae24844b388509243063c07e818d12420d4c7268c0692430e2c34a82b918f22db429f43ff8026202c34383ff1152362c49083310692230c19489bf070e03f406d8f170f9d26fe05d830903ba1f3a490c7db11d6243433c8851057e0e2c0cc818711ba248407d8c4b0e2e1a4a490c23310a1237634a864d0cde19c411980fb0f872e74563476b94b22f821ffc01310de3b8c461834f00261a1c4378ee3118619cc4b3885110161f6c33c86930d2a0ffc1c58199030e1c5e11985d901f62f821ffc6730d2a21bc4b388510fb619e416582b91a8a02ec63c8be08247075461e40138026202c343812307fe186e1a4834f04920ca42edc4371bb10ffe2ed83ff033a266c73345db833a1636163838a8247004c343812306920d3c1248329137e10de1818d9b12b90ffe4ee8d7a8247202c343812300250f8e6cf8cb8878b217c162ce77103909c64908816848f2f0c073412383aa190c091420d859a20fa091c19d02460e2a0eac9dd12ce270a091c83f059a2a6a02cc9eb10ad004e091880b033a1a1c65883e300b20e14273834f06920674009830501762f1c081808b011a0752009c19d194213a427984f709ce0d441a9834f069225dc081854d002602344bd81d5976e2102009c0130f8502361948683048238b202cc3e31016048c0ce8cb106a62dc45e18ca1098a158c2b3853300b210dc1628093011a040c08080e70e121d4468e82470bbe09c202cc19d0ac61a3c299856719422f0c5b8835106a6301c37c870b0e56039c54a8101018e347402c82bf130a0f1c5ef83c508d6091c1064059833a32841a983510df22dc45e185630a66301c38580e7152a347406380c502021bdc37886e70efe1cac347856700b210c41ff83fd130a09c40ea822c80b32dc45e48059048e09c42ed844500820f1c1e2846b041b) (ReplayFast.packedGroup 6 0x274087862d0d162e1c1c58803107a18b4000809d05fe21f43398881021e2e1c2ab868b1b3e3d147468c4d18b637fc119806f0a0e1ca40f88c689007289c4018b76970f18b41668e03144e205a17fc62d05fd1c56445888f110603b424d409d8c5a0274099833316ee2e1c789410f800218b43458dd908c2043c38a87f10a3e1fec33c8bfb066224c25fdc7f316fb00e41668e0c8e2b043c19987fa821f18b46ec809d0d161c540874aaf88aa2df220fc41f155d2f3632a8ea2970b2e7c74c4b7d8c922df25b2cd9f17f51f0e33387c2962b32847834757883e1d5a485c41f121516e625185b88173088c05c427b8d8209ea323c6471e8527f600789fc94e700ac5e649af819e27224c3c415074d1c563f887f71e5e0c1217fc09d1bb21a2c000810f1e8a1c5417f8c6b1007289c5c242ff85fe217238ac55704ca0bfc40d851f107a0b1c1c58d9f11020b1c33c8e1907c6316c30989ae85ff289c21b830306e61e8c0ee832f025e29cc1f783f31c61043e00085570fe21fcc28f82cd021e0e2a0d1c6130345043e40187ff0f5219e434185d50c7218f430987571c32316a051c123107902766ec868b00021c5404e82230676048c58a888f0c1e332c3498697075a193429582ff111614f4647838b19be0b44111812310ba04cc051851b0a1a32cc5ff40a38d061ee44408d9f0baa17fc2fb8bff099a38ec5fd409d9bb2000467b8a371b5a380c3dd838b130e04e409b8aab111612ac0768e6d0a3614345ff85f704ba2c74197837316ca021c08780a3013a0a12736ce6d0d053d262f18e3a9cdb17542ff85f70c7a2ffc21785430aed36b65018dac99ef0cec559c85d1356270a38ac7150fe60cec498c7f712ce1fd238ac13300020b34498833b07161fd409b81830e2a14345598cb384ba04ba38ac8030ffe1ea434185d50bfe17dc31c863d07ea184c266842b17f51a2e6ec800106920d3c38a868b11322e3640e87f910f606dc28f8e6d019e1a0c0ac8dd117191a2e38a8dd919663d241a787fb103e00040db851f070a0d245568a85118a2304307863b0d1633dc2178c27117214ac26085769e9332cc38a83491d913cee28f86829d933cec556888f0c1e0f8c7644cb38e2a0d3c7a487fb103e0d3c6594f498e2a37647a2838518fe0d241948679086e1eec40d883d14920d1404480871e8f097c4e4434586a60d441a786fd0e962dec1a249af910a1d5c65647158e2a26ba7a2c02500521ec416682309e7b18e431d83fd08853cee11183030246079c5484715869e3cec43e833b0e293cee1a484371e5b0cec568495d92ba0c0a559c51b1565102637e878f1e2e32343488f2d1a0e1404215813d081218f2796c45709e2137278bc64d1e2d3c9e3e1869518f23a8a78dc4570a7d3c5e6308cd29627063c06280fc8907063c062848301f91a2e30783490d1616545898a2894fb0a0453e825704ba1e044b24f0b85b2021a77fc22303a531ce63c8c730a993b4e0cc8ed29df7289c771c96710313b4641a8a2711253b26111812317512be65a08af88f8719bc33887c29d471a4c34a861317c11f0e32687c29d1b183c2ca86970c7608240b187569caf141c5a580fb0c7a2f8413788dc8e2f0b341c58199030e063c00085571c321a4c34a861317c21c5c00981eb1a39389e1a98351059a0d241c3807100761be43888c070e5637ac1a78c1f1cae0d140f785e51c4e08b272bcc0706a60d2406280fd01b60c5c101822d03d61b6c62e8bc318c213c46884e199cae178c2f28e189caf2e0431e858307f23862652cdff019e329264bc6810b0616142348c969c9b2c4c0804e0f87a22312700cba910f90b16162885e9bff00947934dd98d0a09241c186ca9b8309245004a558c1e0b3431c863b07fa2f446c7835314aa2abc0f3838716bd36165a7834f118d0b161628898945f13fc51742219cfe08825cec33f067a2e745138bb897632ec440c4d7b831e0e2a124c0010d6e092477582490fa1004e0c380129ae727744e9424984923674697c33d03a9092600086b704912ace28683f4924306ec0b843d187a220c2124c2490d82000248dc1871235141e037850684930924000892110b22acc44a8c3b116131a663686d89877253c1668bd3120601045fe4bb598762252559c2491026092444a8a27121320dc160c33b186509264908e5b1566199c62b890918d20cf419a824905821784333833f059a1a4c305861310be2ed434084ef0716061c0cc82511bfe1ef447e4c95871e160a160c921121231a42f0833504920cf4333833f0002198c778881b0d26182c3098bb50d0213bc44087b90f760b3479682c11349198e1818bd303ce2a84331882498d3242419f8921069e092419e83c506920b34000830f17a60876101821d1c021e12632c257186b25940aa4b4b804a03ec2158a5492132d2c19e8335067e09244848bdf9772206a5d4cc6b10b92d2e19e8335067e1fd46bd87f09593374c6714ab3867e0cf419a827104912abe1668dc10466082452ac03b00822aba490c92114a72164515ca81107924864908949111e288e18187df03f60cf443849219242281e4a7894b91222ea419e88729243288c44a8b7b18651c3e1c381008437086c41245bd83b61e8a232ca8110b110b65ce881287ff16dc53683ff042e08da1ffc5b714da31a404343e3858e32521c8c6650d82)) (q (ReplayFast.packedGroup 6 0xc240ac81e7030202344f18100881303f407f8583158a0664666412d861a083420f8655013a000410e80f708c204cc0c780c51626337c6588c8301b604b4769838b058e09042048af3147a217a204c83b109e119434185f708e1090606280e1026e2aaa096c09d083e195458980db018a320c0c781031962337c18680010aae0d241a9832b0652046409684830f7e228412088a7070a0cec42f82570812022401e8087113e05e4253849a8483083404e8349025a120c194824106a60314641818f020632c466f84551556318427384f10d0617541c288a11a6e3aaa096c20d06920cac1948353013a107c32a8b1301b6063c6588cdf061a000410e883f144233b4096833b10762c7475484718d0617542ff884b0b060e642a18a41108d04b63d9884904820314641884f08aa2aac2bc8c6109ce13c413186830bfe17544258eab025a3b9a186c20d083e19540008557043a0c342868d9f08e20c144ee80bb0fbe1db43e18bd088e318b434284708a1b0d24280c329091f174c0f2857e8907277457f4471902e147c34182710baa0b1c506430d813a03140c7820d070611c4186838b12ce33846bb84e7158e2f42186c30d08fe027420f86551626036c0628c83031e040c6588cdf0002155c1a483530656046418888a11156183c1c2863b01261022238c09d1626036c0628c83031e32c466f821d107e2124429860f1e4a0d247698bd10d2e31e478b430d813a03140c7820d061a0e2c163847112ce338443684e7155511c604e8b13043a213c0708470861b0e141a98471041a0d24194809d083e195458980db018a000419d830d0d06139c28d850d15560fd412e886c861b0ca42ea8dd1061a2644455430d92ce29bc1864471883e195404e80c51906063c6588cdf041a087431686851092213c4298aab0c1e139c34184830baa309c50682d11e2d11962b4856f092d10de0fe8308883f107c10e8de0883f107c10e8058883f087431686850492196c32e841f02460c0c0f3843717aa11942d782191a32123c4c544659532211a21bcda110a5107e756884e84fb0d241a78686843b083433c809d04460b3410e827d0caa00042ab8f4518fe107c1c58ed3031e061c18280bb19061f0c5e6427d843a0274166827d11522e0c10e841f86922fb21c0c09d0c922fda13ec21d041a1adc457421d84fa195410e8e6084fb00042ab827d1726367c1118f450702163c21b85d5041a3cec20f4437813a061c166863d0c72184c48d8b4b198d107e106827d013a088c7a28d9f1726063c33c88230e2d0e0604e82231e8a367c5c98199030e063c0008557059a08341c0851f0a36143441888290c1e29542e086390c761a5c338864707fa08241284381813a2e4c0c0820d0cf203dc2308055059a02741118f451b3e2e4c0cc8187031e00042ab820d0cf20c6434185d50c72183c30988ed1c1e246c3958e5686ff07bc550434596220042189c9650e3909f613e858f06a20d2404e82cd04463d1463f831306fe00ec1668c7f041a19e41a2437f80e2141c395891a86270b3404e8c7f04463d141068679018a320c71342ff81e633b4170c9e9062d09f61068223013a0b3433c8f4518fe09f44768e2684fb0b3404e8c7f06a20d4c00085570c1e0b8431c863b14aa0ff420f8cd303ce25c41cf421d841a1adc3308685013a092432d821d11920d3c5ca837e843b0b34111830303ce087413e86b717aa10dc1a482cd15422e0c47d421d9e661adc1a48b83127508361068eeb0fa20836106862d1bb2195445889bf041a266c458420d8c5a376432a865b181e18b43428383043a08340c18464843b18b46ec8655043a2dac464421d841a02743168dd90d0a09f45ea821d0606079c55089030f0a0cf452e8866843b1a1404e820d043a0bfc41b833d172a198c77e42ff8c5a0e0c19f8c3b0d9d08761068685013a18b46ec827d17aa0b341a4821d061d09f607b8e8f1dad08363168dd90cb61a145118ec4813b1a1404e865b0caa083413e889310f6223c2ce8df284fb083404e86550d0a190c7588eaf115e12c468c8bd5107e227c4ed8dcc841b02743fb86551022083421687f684f7251c72e88ae841b0c0c18281e71e62064e6258304830709ec3674163902e043e525881a813b02740d18183059a043c04e80010aae18b4345881d11421fe444c86730d2a31341c58163194a21ea0c1c62d1bb2043c04e80010d0a0e0c40e87f9036e147c5c6887b019e1a0c0ac830902a609f409383810b6504de278850116c9043e04e862d0d16043c1c58193013a18b4345838b026e04e40c181a39afe20fa0c1c1830c5a1a2c00085571556083430981a2841b367c34b86930c7218ec326866f0ce20ff4238853f071e268a0d1c2231e8a2aac0c1862d0d16367c00085570dce1e4c6468ac70d29043e6bf820c813b068c08782ff013a00042ab862d0d163764401887d103619cc28f8c4d0d2a1a4c6fb860b04320c4c168863114ee1d5e44087b9111638ec59d4313871619cc3dc8c4d18b61d5c65641a3800218b46ec868b021e027417f8223135e0b1c1c5810f05fe18b46ec800104921a2c04e8ed11d920dcc1b88e130f76021c04487b9044626bc2ab8d9f15be223c10c831301b603b44458cc50a7a068c1f14adf8c1e0f8a525c9dd0f4526be091885d10361eec52e8a4b0a3e26bc56f42ff85fe) (q (ReplayFast.packedGroup 6 0x27433186b50c8e0ab444f88ad0af61a1c2ce87ce8d0f0ab4453464796a203dc1e8461b92ce277455b8dba8893060c2d785a703061ad44b389dd060a11244358dc7067620aa224c08d0492112432d82ad128916f62e6832e8b4f169c41e85a7180116ce0468e668b4f060c35a809d0b7a169c0c186630c8e1a1c25185b30c362242343c6871121191e32384a30d1736dc4d646478c8e1a1c49e819d172d1a1e04682cd1706248a331c6b70305191e47b808d11fd16f62d381830b7a027231fcec10492248a160c2c10492249a2dec6b50b7a1adc31f884711fe2e5447d463f8c7e2242321cb3b17b918fe445859d1119186e1668bab071516f635b80f70b7a227c45388a9033a14cc6758a9a8ba73abc12488a48b7b0c0c6cd89a917b5169e0c1809d069e232434285a70c3616f42d786b70b7116f62d3861b069221ec35a8aad15b1169e30d88830b4e186c2d784a30d6e1ad42d9883d111a224440d843b1a9e310a2d9cdb70a4a33a4008868308ea15f467a45af911202345a245a786920e1430d888301ee21ec41e8041065603cc56083168b3b14cc714453f88fa079c71c41838306330a28dc98708f9131e04686c1129d0f466cd83d0889302344564409911237cc1244391840635a20c1c09d01ee060c2048391112a11246928bbd07751126251868507061124254c99d121111c66ce885888130e444588391112a027407b8303185a2f6a1e8cabf00210e4619a88c907220cfc540878287230cd4464899b066a232419f81830d0a0e441e88ef11036128c52e8e8a87a3128c19f833d07061124181899d17610e4619a88c9013a0cfc0c180f708e20e4420483d11106010470483490622036c38743d1867e0c0c55b85bd17b50e4619f83910f060cfc19e83d11d1e2adc3d14391896a088c2c783908937036c22d84868893128c2248edd077511c64458ab7105911262518bf28813223455b882e85f3133c22d8484843716041e5411d889217f408e41838812060c4448895110622344af82488307086c204809d01ee1a141c184710cb6126c26384a9124a229417c81828953196c0468d2f129222c44a782f985f2188c31f447188e2086e20484a90436222444a888312be223210dc21b085a24aa10dc09d04362164458890300822ecc43b82bf17f9143642f8e791039086e286851b067e086c402451b873219244bb846e8a1b3a0c19e895f10dd12a6124892b067a21ac19f89f110551026360840908e2196c16084a90937199468c8925011a391a238c249111234bc49544098d821022216c33d1b111026204842d011a224442a81ef11b510b60f38889125621340f7886b066a0cfc45f882b061229746e34409940e02346b6892a85831a1476c808d1d8d0a0e4c383a708260a0a04ec09d0582224a04ec2c1081210b404e44659cb62512216c685070610b40198ac30d6e2252216c6850cb637cc4478cf310f5107e77b882a813b0b0404e888888130b043fb43f79a8a1fea160c2c1133202741c0c64311490b0632187f8854b2adc3f8427b866a207a120c42d04f62e74120427b867e0b02120ca27106d04de01580290b2d027634282410cb60274408827b18250276120865d0cb60234342809d026e1ad4152409d8482196c046868507021fdc4488df3013a223a1c0c2410cba196c0468685026e0a9440685a70cca311c21642a5901e24cc2ce8944848309246e0895304920876000808d041b1aec4a641cb8bd6160a006c00d060504de3fc88af1d623abc456809d896233f2046c20d026e023404e8881110a1ee443e8673043a19540008557189a1a547698333039609040c380130dce34743c98c7108aa3c6a120c09d011a04dc106821d0caa000443e86730d26182c7698695189a2f44447838b0c622b14441852b1d2a1d5a10ec20d011a027407b88930492196c447887b04820a9410c85af111a06741c582b3058e272c11b420d826e02341a7887c826f0234106809d026e087432a80010702072c6cf80bf018e206c28f8aed0f72220476982c714860e2c0c383e30c261b8c36d81ed0b090e060468349061b21ec194830f03c2272210ec08d0d0a087432d8df3112621ec4478e690483027410e808d041a224c35b888d0cb6223c3428df30c5a1a345ea8882843b02341248892826f02740c780c5061a088c10e865519be32c408180fd19060e04769838b1b3e04dc63c86950d2e193433786710c62318423786d700321ba45628044826f031464182411b3e04dc5e18b2e878b05940598b2e87030d240468f2c861b02740c7808d061a2e4c41e430d813a0234062818f069203f406d8c88843b0234106889304920e0435b888c811b107c046821d078a0c341a78bb6843b0f14046841f0caa0274000821d041a19e407b8461102e210428f834f0072072c0c080bb07160c241638014878b023410e812d866621044b38b74811b107c096808d061b25dc0e5c09d1812320c04e86551da6367c0008557041a19e4793408d825a0c34106841f0caa0274000821d0c5a1a141a4835306a20cac194808d155a1efc450881d113a0f1428f812704ca290c3418d81039637441848a6f01761ebc2c18ac50812073412f83a1113e021c6ad80890dba229a046c32910921ec440b883f0a3e374c34182710baa374413282c7109629bc1fb841b062e036c20480bb018e) (ReplayFast.packedGroup 6 0x4046810900460d2457086931dd205540ab818101760e2c0818c79052602444b541438bfa17d475080070baa2d1c27386670caa000408483491dd205540c08c97071504266e9832d0f0209dc632402d800e19546ec863f005a39bc0848265002a29743c882e7051205341844109800e19542738bc316e2000428e8a5d08c2199c5a38c570212050c0a481270756008c3b98279145e177412e8ae10d2614ac3238581073217643c285b3089632ec1658389167615bc3d283d5092a00d4744425d800e1954000851d0a1e0d241c28b1d0f020b7414282890fb2079c2288a968213001c32a866718ae139c5a3822317862dc4000851d14ba118407b83ab00461dcc13c8a2f0bba042457086930c8e16041cc85d90f0a16cc22580bb0ae215bc0a78c1107a90426003865504f21dcc2738bc300020d241a98351070a0e1c0848071006a010401d87850efa112c1eb81eb0b5208b410387de805b297413280070caa376431f8e6f005a09cc0958127002a1e4469e82e7050225fc12e87810fb109ce3338a5d04ca001c32a800114121a4c303801512e21e4417384a90f0a0e6408ecac50cfe11ca016ca5d000e1954000802d06920e1c08e80bb0f5e2d046e98273024e0c4c1944273865a055c0a9827504e629f208ec0fd01b60472170cc8315561b7433f8cd4823b297417087ae805b199c003865500022b84349852b0c0e00b460485b91326297423087df0af239cc3c08b0f023a16a41d4402d94ba008c00386550cce2974517876d0ee6031c05f869315c2315c0008e73005a191c1ca839908d21e145a3844b07aa17742c084a70bb21e9459d803b059608ca323c20d14ae1dbc77c85888627095c18987d88c7f001c32a8001011a18fc6408f408c7f001c32a8001011a18fc3c180070caa00040468c808c7f320477545d3854e30d22dcc0070caa199c3498ae11b1e18542d9c0070caa199c62b80010aae0e7c63c86fd18e61e3c27f8aab191916be7788c251dd516b619a89ba8a0328d465a44c78afa0fd2256cf1d0d2111260c184491056201c5138888813b16dc04e44a9889616dc32244498266060c4038e15111110b635d8854883f223c1db888a881b21dc204c96711290ab66698241873a17bc2c1420d89de192a0c1c183041a1aec04682411122023451388330676236a13ec6bb118d09060468183041a1aec407410982120d2419f881d067a143c28e885f163a228a106c0070caa1a141c180330002201a0c1c2411209027602689fe800f001c4578249055a118433c80070d0a0e0c04e8e55041a27d40038893000e027441a820d049219e415684611caa060c34283831776035452486830da229a465189930942154a106c0071126060c00382ad096609f404ec09d04190aae2b28e51088908360038249055a1f9c3428383067621d477a841f1cd502760038249041a001c4498007013a0b341638c3d10ad02761558d7b01390aae00382ab13f10ab60038929011a253412486bb1cc20002155c00706920d3c6d988c884fb267441a4249800e254c5008007800e09246828182849309240c184b913ae001a124c6850ba6001c1568183000e34243428e8104922874204400784fa0aac0c18afd000e0b06600883c800f027420680070d6a0b0479b827d0556060c25c868a85ff077c3ef42c186920d3c28088c885570aac43d82ab107a001c35a82ab11220bfc21682c1081a396217fc09d058203dc1a4834f11920bfc19542c1881a001c35a82ab058220f44468891085b2e5404e42c1813a03dc1a4834f11920cac0798f248557060c13e84b9013a03dc155883f1cca001c35a818304fa12e40038a0f013a03dc0c1827d09720aac2068bab05822e4c45642c18692140408442ab860619945ed82ab0b5909f600385af030609f400384490cf21ad45ea82c11aea2e8c5bd886a85830234124865b128909f604e8007081a1a142d984090ba6112413e86b5172a0b02206c6b7000f001c44a8183081a12b4342838315b6001c0c1840d095a131c254892a883f15f40084007800e060c20684ad0d0a0e0c56d400783061034256841f0d8236dc5ea833f1de22244447881b000e363220fc183081a12b4360833f1296107c4ce8817059a364c5ea8a22883f1b044a5808d085910362068895175e10360c186850706103425c8adb013a03dc0c1841f1162143619a833d067e143220fc30317a62f6c1558bf8881b10342dc86851d5e092419e886b066a0cfc20f88c88b73027407b830317b6076c3d386851dae0922155cbdb010a0aac68944098d0a10222d9c6850c7d11262d9884c881b1a144958ebf0491060e22481831125087605980fc830716e422481831202027442b8041127e067454380bb0612079c2068233057e21d20c1c44903061aec4a6808d1252087424f851708ea398c6ae421d8892224c10e85b9889227aa2d3cedf1301087622485a703061a14609821d08c219e41c185b911920ccc1988e928b73112442b85a7127e060c04e819d126a24043428c13043a14cc2dc894d008219e41f48875182a17ec73585790a6624043f389470b7e357c45785650c0e10bc3228b1d06e60b722dcc09d033a112467589008b4f060c2248901126a1aec4a68cf9181d167623e8b67074d08762248183043a24a2224c1830b4e11242ce86b70d0a16e22cec5a70306)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaa40f282631d4a0fd212fc6a3115909763f288f109ce245c75b856284a70ca40f289ce841b2a8c2b18bc30a822cbc1068c20849f07ac0378c3f01f6091e22b846c841b0404063898483d307a41038a6682e301fc39b86fd0f1e1b8c3768103184205c42a0824f19d6001402241db8176074a0b8c6fd0f1e30840818c830a8215946758985003211bc32689a082d32c9c43b414b8b3e3c920a4c16104a5051e0b4816d1989050655e887c812705040498001066a2332049c3350292051c33081410cf20d2400083830f8222ec0a588c3033a13d42b38d290a5605b434f86d30c0e188446286570b2a080c14c831714e2036c0498100829705040b8814b053a0a443578d1f118d05c60a38141069205a40b68cc511821514357869f118e181c1c28d1e8297050445d87c102920d240008b41028e03dc538835d011206643a9870b0d5e231c168814b118205c4690869e82e31184295856d0ad2152466280b9010e036c4208217062d052e23f85450d3e181c31d8639012619fc123810082930cd40a08898828f05044df411d94da04720a1c659164105061a480d706920ca419e81e51385042e2298a5b1361035e526806995fe1eba016c1db0f3900562e88a6e8003001c32a8001011a18fc00a833b00d2035c01689670d7621ca06bc33304f900b603480150676001c32a8001011a1aec488887310aa00b41a48a4d13a500b600a80c51906063c081833b067e00b2034c0151626036c19f810b10b2035c03481e706920e141168ad71161042e00a833f067621dc4b3863e81af0054099863f08c203dc51d4069802a0cfc48c80c51906063c081833b005b02341c5822b057216241ce802d0cde19c42318584805b001c32a8589073a0e7c34986951c9e31ca00ac0070caa00040468015005a20cc40f83350d7620da016c0150c7e001c32a8001011a00b435d88c7066221cc03480bb197901a604680070caa000431f8015005a1aec463833110e6259c0038655000200b428f8679002a118407b8039030203f46418cb10aae0234216839f0d7624444638d850f86306c34a838b05722f82016c0150c7e14040168c2f00d2005428080070caa376406b802d05ce18fc3e686f5086d035e0348015005a001c31f846101ee216406b80b9027e0c2206bc0690c7e051c1844069800e195400a802d11960d3c3f585010c7e000403481fd01ae06044b2830101761f341088b6281af005428080070caa376431f806903fa34f4173802d000203dc3e68b5519c6143c0aa805f021622c2034c0070caa005401687eb0a02376431f800108c203dc42c806903f6035c05c81ab12ca0b7412a827f02960c2206bc50f0a3a131a034c7cd005b005428080070caa376431f8001066a01a406b81fd05ce00b40078143028205c20a1c1fd1a7a0b9c5aa83f5025210dc0a2828904fe175412a8ac515e222e4228811d809602a206bc069066a005428080070caa376431f800108c203dc420802d001e07ec08e80b90356050406b411d800e195400a833504f201a43338a2f116e1f0462b85011bb20004273898902922f0c34085c10bea0424144858102860acc5708693197617642d94069800e005419a86550a02376431f8001005a003c0fd806905ce2d544c48309023a052c0b8cde912c9047600386550c7e14040fd8dd905ce0cd407b815500be2264085c213046a08dc2db805080d307ec007846101ee21045028069017206ac0a580d792ca0b746f440698afa2622016c5ad002b001c32a8001011a005401686bb106500b631f80150cf2001c32a80010aae023435d8c8711de1f845a78873005a008e6b98854802b008c72f8023000e19546ec863f00d2005448c88f30fd221dc238802d800e19540008557057e07bc119803b005a32ec1c587c3030e237434985d917c100b600382bf0caa07bc119803b045a25ec13c835306a20e1c156802d19aa075c2f7865308ae2692016c35306a21be460380070caa347436d861701f90056093863f067a047405d810b1386003c016883b002a0ffc42f402d867a1ed410680070caa199c62b8387005a03f422c80d6823b0c1431f4069800e19540008557023a246447987e90fd601a40b880bb0f9a1f0c588825d06921a5463c825f0a3a05540c0896502060a2c3b5425f8fd6338c197850f0ba505c6490814e80d3008c08e87eb11e6246400386550002155c03480bb0f9a05343e1817100c20cac19782a7010e0dcc458417196222b24566825e82af35bc18440698fd6001c32a800100d21474030817102a501a63f580070caa000403481bb02a6143c1a28ce2823b008c08e85d5168e139c2de8605083605540038655000206ec19e89c3001e05c208ec33d0046001c32a8dd902ae20ec333863f0002074c05d89c3001e0cac1a486930c0e042c2548a6d06e6217a085c10b023a219a12fc4e507e90976588800f1ba60cb41fa825f0a3a30d20abc157067a270c05d87b506560d24106c5b90af621c20abc2230c7e0c240ff81dd065d035e00386550cce162c0164023804618fc23080f70f46035c5024143800e19543338a2f04f204241c2802d046608b4233803b0ca6301c0eb86da821308342c48d230b0500b61cf827906a60d441c380fd05c22cba011c0070caa376401685f50bfa39bc0a18ea1000e17545a384e70caa199c62b8a5d04ca) (ReplayFast.packedGroup 6 0x25242cb8209040e2f2a07cc0f900de3172131c00f1dd6259c2804031801e3bac1218501001a0cd43e088b7117609dc420826318f6230c0ce84f517062e4c6f58bc3057209ac13e810102be09cc37b8455153a1ddc018427d857213d45e1800d033a2e4c694822b00822c6c399846b0ef61de43bb839d0db61bdc66a85310bba1d42139c15f165d09ae19a800d17060ae427a8bc31a52067463d88bb152a09ac63c8b2e84c70cd4007813f1dd614041218277108204cc23080f704c606041c480b909ce26242e0827d0bc209ca13ecbc3117622dc3e08d570d02031c07d864d0cd601bc4b7846a84ef07f418080bb1376084c4f0817b01b627f401a80fe84c7003c19a8eeb04861404006826310822e4c139c6af118d09ae19a800d07160ae46f58c7b11760b8407e4263801a07f418080bb1376084c5b14243801e22c419a889880630e64399402f84d209aa007c641001e2974008802f0062392c3df400f935a003c4f387ea827f04fc350824284bb334443485f310e5090e1218857027e003435286a3127e2e544a6425394862e02121c13f0d4227b209fc13f04422ebc09fc24316d604fc464424391620cd4464813f0a1908867a085ae841b36f443c41e387ba10a41ea41a584860a7a0a5c19d1546139c5218ac48283217440d866d0281051e0f586d8827f366c1ba895d065104661ba830e81273474624402d9b162142006c00d0002225c00680010692024c181802d061d039607e8bc7165d024e0068001116501c67438682803719d4329400d801a01c46c3887d003611fc1a480f7065603cc508887a80e3003400d845504fa1a84449865900e2039443e4071869209f40498dd3003611fc19581270a9e003444683871ba60ca4038869f0d06174415481e504ee098a049c6a504f901a606281e2801b09f400d84550d4201a4006865901ca0d241c3811908aa09d40068bf710463284658814700020e1423080f7103a120c17680928233046419986a5105d046623f846101ee1a94264882f11860cec0628b1310de275408180db1152259c5268395006a392c42882210b361f742d083d911f501a613e801b000201a40a5813f0cb21154072834908fe1a9408c8659070e32847808147070a0ab4538829d0c72175434184e7117a158c29585cf0d3d052e32c845501ca1a9423f83490d46097c4638a491ba609ca09fc6590d4a11541a4813f01ca230a09fc6a508fe04661958dd3024e09ca034c27d0d4a1a8400d8387127e1a8c4a6806911920cc41a5887512ce215c47889151d9a046434185d5178a02ec1568deb152a335436e411989ce0974045c4410acd01a61a4827d0d42094a00dc069069209f4352888d070e04fc6c3881b10fa0cec06284f706560464351889116260524081813d13822f0c766801b01161c1a09fc069069209f43508893070e0e1409f832106960d3418c8b9911161a9444688810f72221435188911d9a0ab40a584cd0a9626943038c1c829722143dc80010d4a223415686e70f261be47668ea511022ffc2e08b1517c631cc1068d1d0af2313c32b888e827f01a41a4830d10f9024e1c38a7106ba110453087590ace175c5f1407189ce149c2b18bd917fd01a6034834904fa1a9407b813f00e224bc41683330676265c460886d0a560cac4b38a4d0d3e03cc110859f062d01c61a4827d00d204fc04986a50d462d041c180f7038e0e1c230848300e20c64199834b069a00e43d68827104620bc419881709ce159c2208deb17861b8c74b86da80e309f403480010d4a0e1c0a588c3103e031427b899700e203f20a5c13f069209f42418069070e09bc15381a5018a265c07e852b01b61a7c0a58316834b0e1c650834904fa09bc0008483070a118407b87ad055a0694176c817053208b40f38a3a834b069453842a780021a941c383850fb624344178851018a03f40a48deb073e29c414c822d03d632ac62e846e84df1a8c6488833067603144cb88730a562c7451b869f01fa18a406d82ed093904fe13e80010d4a01a4454881d018a13dc589899700e3319c6108bc301ce19f42a0400d906a0cec006406984fa1a941c3838500d20c6418e833106360d2c1a68093069237345a0813f00e221b4196836280e300046e68b41090609bc15382ad062601c44b9832d817603f400880db1e3101c6038804118fe32c437c8865065a0c240f3822d04060c5c06d8d4101f90cb64328cb10df23b3405d80fd1842004406d875119da21c432b86090e010c4e63f8cb10dce1e4c422883b041a3a942738be30d0617042ea83f50c72181c2a542a798fe32c4241885110de37ac0388ea50076010437b86e70eee1e8479e86070a960fd42e085f70c3e1a0c2738bc316de07ac10381d884df120c3518c910fc2244442a8deb00e200ec02086f70dce1ddc3c98cbf0176274c07e8c21039a317412dc54118c230e209fc6a108c203dc49a887509062f144e781fb04b61a0c01c8c45027e291a034c001069209f43528387070a0a9c3518069118622ec3e088c70906210415681a514e20a7414c8639045a17540f3826f0d060c24430825b137506960b68c670ac602ec23481a484e709cc7594069869237ec03442a7854e2262156c4411c862982153c34917cd0a165658f2484fb024c5da42778b9217fc5ff427588aa1a8c6488bf7106509ce1948dd30ba2)) (q (ReplayFast.packedGroup 6 0x39c441042458d12194a121c2cf057626920edc669151507263b0877a82e314cc24541678fea05961fb87f082b70984194414b87de0fcc301413f9ad223545e8411f8d221a5c1488cd28217084c4fe40af815e194a07cc4bb08f1024e0f7884280e3366c00880d503be0c22037c50111c6218c19b88b4807307040d6803280630584742402d8802160a011c4250f3e1872006c0230d4200b442c89bf005a21640068e75149d00b60068409100a00344b38cb88047224c16a800c80270abc7858236801f08645a1400d801a1a84007400d801a39f472f400f801a36fc43a400d801a1a8400088571252169c449400d9de20004007800d1075003e19e8470801b0c0c55b89b28003003c0008897001e0034000802d128606741c580230002003c0168943033a004c466833512ae0e0c19888790cc23bd427383331072124442d8563178637ac7528515123e1704368862d11ea24743f680f705660b2c15c803101760c240f3815b163604042358039073a3452018c001001e004c466833512ae0ccc41c849110b60ae4165802d12860e0c19888790046198477a84e7033a159c7528515123e10ac07c402d8002003c00988cd066a255c1998839001a118407b85570a3e32642488b7d10b5008e000800f0026233419a8957001a255424886b5154e35f45ca885a8027004c2308a3e8027003c000895b0002003c248885b001a0afc0098b831285004e000800f0026255c248885b057e04cc48e800d0aae01c464c85d51726061c31e8639005a0c240f38023046500b6000800f0026255c248885b0aae326415f813300e2175431e800d172606640c380bb08560afc1bf8ce51c2d008e2ec8b4a80270004007833d12b5003e01880131e2a00c4009800f0d461a945d58b7704ca0034011833310662e4c0e4402396ee099400688c717260392009c00f0026008c0ce86a51119008e01880131732003c01186a510fa2234006838b057a3b347698881110a1ee45c98ea5029600b434184e70a2a2f0c2b18bff0b8203e468a80c704e6040402289850dd614c43a8402d9d9a220444287b904ca17542fb8bff099a00b405f80c70b06161423487250ac6159c17d81d10c6601bc0af816702020c9402286751e0901be7088675134900b607e81030b06006402289850dd61bbc06e86d9187e047c17d81d11505008e007806f002700c40078679001a118407b86a5004606040cc819d071200b464888eb121a015427385270a2a0fd42e08013012602ec4ba409388da11cc7a48457159e314a009cbc30712172c0ce87db121a23ac0cc81870026093c5b74023801e1a94018800d00462e4c2c6802d01ca042c4b388450f620e2c76982bd03b6040c09f865105fa0bec23780190732024c654413f9d9a1ec442288491d4a003407e8103184203e41fa85150d06052c2ea8583003201144c286eb0dde059406e86d9187e047c716410b8f6e20ea072c86112ce2102011c00f006219e409f800d19221a8c46388ef12221f84011833101ca02ec0638309071631ec0f382b91c3a2c6c777815b0ac6159c235810102d60fe455840f9994217042fb8c731c8900c607c819d0062090a07cc031001e0c6407c86a311221a940068b931e1e000440d87b9110a2234062817081f300c455e800d006203e42c6885c81f300c4037800e8063003c01883750d4a03e40ce8dfb0f9d03e6007800100620dd424186a50632003407c810b172616340e480c510a221243d8817189ee2aac07e838b1da6057c15e817083933b8c40b410b801a003c018837501f21a8c13a826f126503e61ba8133090603e45c9858d04e103e61ba8dd30d46008c1c582bf10e6097452e8ea5163a2c943414031806203e40c7881c81f321ec006838b006203e418280bb057a0b4408588a1103a13dc07e8aab178609ca085c1c9115100c60078031033a042a121c88d03931a94007410b8d4a22a207cc25f001d01be3518890806339dc007825f001a0e2c163885e801f003c0188b89067e09ea018c00f001a00c441b818f018a0cec43b806f06ea0cac20488591726253c14283750c42042a037c00f116200c619f833d103234cc1ba8ee0801f003c01888cb0fd223cc48c8eeb04861404132813f001a0e0c07b806f1282067407c885917260e2c63d8deb05660ae407280bf02b6040401c84550cb2180436e8c710dee07ac66a86750f2a1f5c2f8415b817e08ac11480411636056c70e85630ace11ac29883f9088a16143bd890b0db6093417d81d882b71bdc37c87950db20bec66a824503b100e62308273165e139c234815b0072160c2c481c90baa079c4bf40e5833a00341c582b91bd631ec07e80e508aa196407086dd0dce047c63840e5833a03f4543800d07160ae46f58c7b172600041e280e5193e057c63c84f30aca11143bd87790db6327458a40e598422a1c07286fd0dee11643c7877704b503e60fe830101761f3456589e080df003c01888cb0a0204cc006846101ee155c13188591d222e4c1668181030e066402a84e70a3a143c67185c100de2aac54e80fb197608c42c0839d07323392037c00d172606640c382cd0aae1fa4479891904ca24dc2a280f901f632ec03782311a3a1d8c3bc86f90536082431c8f3d04370ed410d40f997861fa448c846d08e62b1c328864908ae324c07c8a791206129c24983ad076e) (ReplayFast.packedGroup 6 0xf7a047c08f0c0101ce0398184841f01cc107466380e630da121c0730485047e039811e8cbb01cc602410980e60422325c07312d919260398d108c8f01cc3e1464180e62cba31fc07319a518ce039892c8c5301cc3aa462780e62cc2311c073155d0b4e03982d28c4301cc6d2461780e6339a302c0730db9180e0398700854301cc150460180e631622fec073180d17d603989a48ba701cc65345d180e61dc22e7c073187d1536039854c87db01cc1f645c980e61b5a2dec0730dc1162e03987508aff01cc3ba442580e61b9a211c0730df9108603986f880ff01cc03f43e780e61bda1f2c0730edd0f7e03986e284a301cc5384249889a0f5203dc0cf00f61eac03ec0cf00f600045c5407b8fea0004431407380e6108448a407380e6241c2bf858b123101ce12483e707ca0f7c03e807b00e62214450807104a215fc48c84fd173d09262bf89190846109412485bd0b36247433385bf8caa1a422dec57f12320f9c1f283df00fa01ec03988d3110a2284038833f04a109262bf89150b3e16644698249123916ee1c48d3a8aff15fc210c4290cae10822bfc9150d422474003857e8b73034c28b84788b67196c5d245b18052343a280c65f1c7905c632e8170823b020408e41bf837e140201cc0830071155e2ab86ce8b5f155c36445ad8aae1b32294c5570a51132e2ab84ca8aef155c36844278aae109a0e3c557038d15462ab85508aa7155c2a945498aee15220e0c1c10a9107160e28548835706ac2a441af835e15220d8c1b10a91150e2a185488a1f143c2a441c38386152224fc49f0a9115ce2b98548895712ac2a444c1898215222bac5750a91113622685488897112c2a445478a8e15222a2c5450a91147628e85488b571abc2a445198a3215220dbc1b70a9106ee0dd85488a3f147c2a4456b8ad615222d4c6c70a9112de25b85488a2f145c2a445a78d7615222d0c6a50a91167e36285488b371acc2a444b5896a15220dec1bd0a91166635585488b1f1afc2a444b3896615222c6c041079912fe25f85488b1719842c5854909ea2e7a2c5c9150d561b1448e800711a515fe35c88d28843108421285928afb10c427c85668af715f40084579829235aa2b8c68f0ac515be50280108adb081c3b1862485b30b9416c80868ad3011c75c44438b6e35820fcc1f9042a0d7469f41c987f20e8c0e484428a9f07bc54f43b9837e0eaa007c00f081201341dc454b84322b9c1b38412813f0fbc289809e801b088c006454990162232293c4a107511456250847486c30d84195450d9ae62242280c2ef160d09a61178269046104be12c8a5d025d0aa666e8890854f0aa41534039855200e2272c2a91d75004e1548012823b0aa408e43ff85520ffa264c2a912c510a61548428835b0aa40d644098552102216fc2a905bd131e15489de89530aa46a943ab85520eaa253c2a914d912561548968891f0aa457b436785520d9a241c2a91615119e1548a3285bb0aa416e436185520d82043c2a9010d118e0138a6288a7226c6f3881c88a314dc62d856280230aa400841838b1e060a03cc58f091d003e0078078886f2bd403c442d9ace01e2151c2a300f110ae2c78f32885329ac03c441b8b1e3c9220bc69b00f11056747807888272ab403c440992c201e21fbcdfd00f10f1668c807885bf0b7c03c43bd8b1e37da1ddcd4900f10ede6ad80788757269c03c43a993f601e210fc21f00f1085610a807887130edc03c43858c4601e21bfc62700f10d8e2bd80788433086403c435d8b5601e21a2c5b100f10cb62c785be864316a403c43138b3201e2186c5a100f10bfe2c7857e85f715e403c42ed8b1e0ef2170c58f0b750b562c783ba85a3104c20b8474848f13bc12342bd8e960d0a048c22d012208ba15cc19b1e050abe2c280210b050ab60cd85668553366c3df407980f2223a153caf7146e06b214fc4a1092d065622082cf0c79061621d8d4d1a0214cc27d8565032a0614683811f0c750a362578b08850b0d7c194409f8256027a13bc66b09d61a02139c5031655060e19484831b8503ee000818280f30bfc18140338066238c13988d700f222d43368b5280f3238c13988d709ea00cc09988d3119e0c645a9864d0cd219ac2358731073a36e41a1403391c600cc2f688628067238c13988d709ea1f1446988cf006601e43fe82790cf62f0c13b407989ea04cc07b88f88067238c2f088e30bba01e42f5803280f309cc13c88d6806700cc4de887f019e2812019c0330d0a099413988d711c604cc3e288d3119e1ff427a8bc30212160413e8079050a0b5c119828d088a30143bb8c210dee03ec657428d8ace062414f42858e761cfc37b8765031226e203cc4f504fa2f0c03c8285051a0a3c117829f088a1dec3bc86db0e22076417d8342853f15842b380fb18422aac698428584fa2f0c1168233040a25b436d8c210ef603ec4dc403391c609cc46b84f50aae1f1446988cf11ca195433380330ffa2f0c13c8a2f03b6178413b81090b0209f414285d90d260a4471b428589ea2e145e481891a4d09f60cd803b0ace0264119427b8f8a234c46780bb184226f40e6896c84ef28bc1cc810884eb161c6868b4684e721fc038889a84e3138c55a426f882a0eaa135c0d108f5098e32c888a849f093c431425f88ea0e94263425d8cba28a212dc03d1a59093e2fb8c0a849b))) (q (q (ReplayFast.packedGroup 6 0x195c09b8e2107d607bc4bd82bf045a2dcc2c8803f078e16cc2b2818b00461a242fa43eb9c42195c09b857107d614c40c5819f004614bc344c6711c3514c637c8e210a621876017838a8a63195c38083eb026e1874395853100461a3c34485630aca13441e086530b2e075c11e45318cae14c42d885630aca134c26883c10ca6075c2cb461d8f3617f430e47019b5610f437ec4cf0ac915c671086570df20e3c1cb833d073204dc01785710b1616f43cc87070f1218741c585090df915c637c83990912195c1cb833d005e04dc2ef86150b0a07b413687010e521e2c383838b0b6210842a085708b6305b42d885648e0f062c0cf84208e03185409b87470a1236ac380818b0c660f7c3c9872b0a8216c42b047018ac60e2c0b684251cf516c61e0823c8ae310f469a809a89130cf432b8d0b075e164c14d8ae30df20e5c1cc838f026e38842b8897b0cae388409b86f9071e0e641cb83af0b262b8c685829b0ae2177c2c281ed073616c43a385091b5612222d8c29b199d15c62c585bd0afe1e643c486330c3a14242b88da28913195c1d78593053604dc11e85b10e5a117403f848902d638f237ecdab0c911be66d485888def13a423546af90b2213c3f988171d7a2132346c29d1e511a2e14c820a8b6704dc2cb859305362f2430e80230f3214c42c540c98bde177c1cc8b71019115a64a983c510b1136e0d5868c85930b2452f44a78a4a372a241c60f0ce61f8a239c6bd124d113e67880e2881310fc31e43db9842192a1e5c4fd1575012606980490d5d022e0cf808a868f10843a1858306170e8c00f801902050bce06986cc854718dc14982d28507076c34085eb0afd072e22c81cb0211026631c80990c6d011e22a84c1010601240238347022d09ae0b7808684ab0f9c6a540a784320d14053409981320b4a124c49f08e908f62c985970536082a11dc9ab00210836259847883ef14bc33884c51bbe0b5c228862683c702241b341c18cce36420d7c5e115f5054621d8ba7166a158208ec197154504562888474821711fc67c8414820f113c08e405980b2224a074c219068a104c053c36906ce131c57240858b6e029a023c0871d6a07041248115075a3cd201ac6d701d20c445828373119a0cc4106400f81ee00d422488971112003c2d585a11122225475c85e1095211fc2c18047072a0e6444184c1089a078a01ac035010a272408380e9021603447884107806a003c25b84db13ca045201ac0851392073444084a908fe088c01a804d008e041c4418eb9082e37cc44b83af0b6614e42cb85930796186430a839704160466397857e810b003c25b8119008e021404380e9035e0442042c119009a003c25b81511e22272404282d903ee0954141847a82a3013425b81b70a32044423b8987074e05446d783ef14f5046600784b71a8e045c0db89c902163c42053c04d09821a2a007c4a91b2a03a406d800f112e046404380470476029c10c8409047a0a8c1d68170847712a400788970a6609ac44986591b2a036c243864d0fc61a541a4823a823312a400788970a6609ac44986591b2a03a406d8119090e300c326887d0fc60dc411dc4130a52183c5fa8882823312a408c804d1106272429483628233085c11d823d03ce129c16c8f391121029e02384a90616365423f82ed014e220c6858203090608f442e82f31c55029e02384bb07b6272410980a6801f3654074800f009a27241098118801f12a413588930cb21a146ca80e901b61ee423f88830ad2224400784a71a160ebc1018dc9091614d475c8089008e11cc11a85c3167915a64418d951c42217475c848381d2011c08589c884d70c2c33084bd000e2b7444b88910d4222542f08583067e0e54135881a861736546cb830b1392120c02380f71b2a112444b80e90233042c08c8b98890703dc22488970906365a254cf3f0951136e02381c1022912a63d284db03be2364109811909522e4446044a989b615a40bd84a889b7077c46c893901ee222c22480d309b512a608587a483bf00440ef84a8862b0da418a44738b2e11cc6e446f5809a130408a44a993de12a411a804706ce2be2377c5170d051b9e25b851914311b8e0e081af010d1b861ba8dd2883b00ec20e81008dbb13045a446d781ee26642244245848a0ecc3f187630cde162a019c03310411b4e3af83e48da30bc41c646cf902e2adc42642a985521a0a16bc2d70ac51b3602684bb022d1b2606988e88d8f277400842d7812e1582134c23104d20b5a362c53301290c662738dab0a2d03fe18c80b8811f03f404780fe8d83375c43d46bf92ae2a9c35a89511782225c710820c8d7708646d846b78156039c384870301991ace0ed8cd50b0609e41ce864a8d5f06b408b45db9bf200421f8c5db05090d761f8835c8d5716dc22583dc851b11b40e684590c9500e614680ed00722792352c5ef0bbe1a92239c29b00450326235847308ae11640648b1b0d4b07b4325469b87022222346c1bb010d161e32e85668a5314cc2d943f38c720a7412842c38bca07bc16182330b0e18f469c8019078e07221aec3f30a5107f60fe821906ba0b9c11b46418c0a19020e2c1e71be906c60d881c5010d1a2e22583da8d0f012c11c4385870a191233ec0ed0386045433dc04906ce2a1212fc25f002119d61d1876107c9011648980448c03034c50241858db6) (ReplayFast.packedGroup 6 0x2aca12cc259156507fe13281fe850f0a1c559406580ca2aca031c063156517162ff8ab285030a04559428985122aca2d9c5fb156507ee0fd8ab285cb0b9455942e785ce2aca174c2e915650a3618188db0a1a0994711427f851a09fc4a745b1929e13d42c985ed11b5164e703815c8af311945c78a1e88cb13d459b8a1e851b143442a8465101e249c2bc82790a1a215447787e1144e0c1441988db0176274c27b897b18423b6c1464579924e163c64c80fb11bd1196493827f129e119428688550cae000446f87e106060c1435381e7017625442c2858915d6175420186830b1e139c13e8c2115562b1c2bc86030bb21712170c03b19b109fe28688550e62236a0d2c5d9056a082434681a484af284c559423784ae2aca11ac235046e0134170413584fe2aca090c4570a5e19c432a86910c26318c22883c518421bdc16b856307be1c4c00f8135015a1b6c63881208b2319bc50d456f81a615ba2b8c2a51025155e4cc869a89bf189c766407f80fe1d0215bc4250efd0a960eb87f881930e64064858283af01c440886a10d7220540c1c09f0ff9056e1ba818280e305943d487ff054a01c43fe815b100e075c40784df04da1fec2ab82b70ae220546268c5108260d241b38ea70112173c210457180e21a9c3fe42b780e21ff426f82b703ae203c03887fd09be09b43fd8da717d5137e0eb87f71716137a2abc1e706061fda0ebc0710d7a1ff20adc1d71566056c3f980710ffa1af45bd880e83af2e2c3fb415b8fee088c364830480e31fdc038833300e2027c40a87fb06ea035e19d807d81ae2aca038c9f30fe605943f8807d069201c43fd8d591566056c3ad825282b7056c3e440718fe201c4403838303ad137e3f9880f16f62aca0b2c5a10b1e20540b287fc854b195c5d6407d8fe20a943fd807d0609135e1ce8b03145d01f61c180d5100e01f45b680d5100e02ec610838300fa371404f88150f521ffc351880f058e0e2c0c58e2514861f541b142a58fe20e0c152880703af075c198807c83af0cc4795409f89ae204c0b28449000e1984342838303ae0994198833b0fee1fec3f880d5013e2634372857683af135c4098165000e1984224868507062acc26f87fb06661fc429281d689bf2acc26b881302ca001c33084490d0a0e0c3e4812f0a22075e34185fb0aed059626f8ab303ae204c19a833f02c9137e5b681d7975a112423085a7101e183c1f18ab309be12cc0eb8cf9100114d60f785888a63280c55944df8a2e1bbc66b85d50bee13661fa81158b060e5408a44d7867a132619a833f02cd0a4e31e82930c6d12fe32b8592897b003c43d44b98c1e10ec2208435007e12e46b486970d220824326866f0c7e164c2c583cf166512e6307843b088214cc29b8602896b132455944a78bd218e21e7c53509bd091619e887e82c314cc3f1803f0d2e193c32682450909047e2f185d70caa10ec02083cf0b022a7c3188def059e33ac34b8161023d128e2758ded04ed124627c85e68917127c31544639a06160a1e2cddf05ae108209fc0e708c61c3410387670c49042e1038b2c801b00342488890801b003408587f7027e0f1425e848a801b19840068897000e26da085c661001a225c00389b7027e042c245ce3f1111042e43d800d112e122c445813f01ee042c4e4448b89460f12244c4f507d504fe330800d112e001c4db813f110612e444484bf0cc2003444b800710fe199c5a985e10d8622421f5c39904f20faa1fbc27903950fae0e5846a801b00343fb83eb001a1fdc1fb86a1112a1aa471f889087ef220c261813e87d7222425e84a6801b1ab443f800111120f1425c8883001a12d2175c2eb15650f16330848b10f604fc24484a70fee003443f86ad112e22043dc8491112217841f58b2b09d613e41e2883d0082135c67581890336341c34b834907ee004226bc52b0a66222c2ad8e89092d003624484911122178433c86610706155c00684d8894f04fc43d8489092222442f084a709ae1ab443f800f09b3380c57d44d7827e12242488891094e38fc44485e1112e199c34084e709fa286440d44a78cc2122e2cf8599091507460e881f48923198436186a9091721fc00388968913225433086a1136e001c35f43eb912233c409fc661027e21fc00388970d4222546648661027e21fc00388970d420f365ae8894827f1b0c09f43c785ae377c5c243c389ea2f0c13b86b2827f21ec44886650e721ae444a86ad112e199c09f43c187320e7431142b78d4e124444b426d850a01e435d4267807a0f3404b810081c30ebc280848b08b603842fa41d7900e127c404419f8bbe17bc2c540238676008c15b819f03de0824116419f8cae1be41ca83990912008c15b868d0716067419e86af033e12a40d1419f9026201c3fb84a70fe1008e37c839707320e3c32b81370046164c1e083c307d2067c39487070ace0fac19e85090f1216f42ef858503da00bc136838b013616c4210419f8cae1be40118593078212241cb8399071e04dc1e381d70e561cbc133857f07d6062c0cf83de87d71bf42b341d78cae04dc37c838f07320e5c24480230b260f041e383c307d216540eb865307d6162c133c5df0b8e099c2c243c78e8e0f1c2c586690cde14242b38561031618cc73d43eb89ae13442b041d783ae082a1e3c4d909a6158201fc52f1935008e37c8397071e)) (q (ReplayFast.packedGroup 6 0x2ffc3188083070617e420780a9097a0bd2041c08708ce260a030c69b0002020c0308081024e0cac224846702c5020e34d8001010611240b184670af73d1c1944061810e018434d80010892058c2bd8bff0dc221ea2f8c2371449178e6c488888b4316840b1414982da38cc0a445df94c206741668b830c7a2bec1a6834b086a0d1a2e9c84d03aa2222119c23303ce0c2405d8c43073e0ada119ca9f046600ec15b45ab83ce08ac5af43a98b56058a1c4c4a1064216ec1c483a90a56036c2b28101085e2c7a2a2c025005208ba28cc54502c504862748120870b382c011415982b2008a15bc2b70889012625d804885bb0b741c2808684bf146412f45138a26008a135c6bb11c5087e1878311043e09aa2e8c1f30d4916c61ce83a10ba5164e2ef85848aff210c000884c801b0034449456984fe224229ac245112900ce4708033108514b600388e08a2b0d0405144d388fa0c240e2c3950389134635486ae81ab035401144cf93560c0c0ff84b4809301241d540399d9600e2258c0bb019e2a4c0114357801a1aa414681630cc2001c1ab86b9181910b62168010807319ec01c435782c6133c1ab800c836f06dc01143578cc2001c3e3859f096a17941ab84d1096a179433089370962134c481843b13b629142b444d38a2a12d2268c4b509a2134c28ac9d916f62162269c47f0a2a2efa267c4cf09a514564818cf9126d134e26981630cc2001c6b8450b99f210a2284c00718191416346816d0131134e00684d1896a289c1a08022899f266400644879432008a068c0d1004511ee0cd8d3902051196318802282c7058c44b442b8a32008a200c6e700450f461a4842a84cb02ec06a8a87031e008a0e5c4f508ca11ac0f881ca837b06f4011425f867e008a0b5c2650045058e4d5879c8217289c011c81b1772008c41985e51036292c5c088168047206c5dc80231036292c39888168047008c35e8836816b05ac080404981060122011c821016a20e45ef833d106e008c2148adf0b4e20ca011c7ad0e2e20d4085882108522f7c05a883904be1fc40b1819d004607bc5c082bf0a6a2e0c17085ef06161d842fe425f82161c3c40d40b597be208419e88370b26042c415882117be02d438b883507a20cf42148023104a208c5c085850b06206c40b81f3072a097c72485c1090e11ec41684a10801121e085882b0302067417987f088f7159c2b183f90a5a19d2200c10b105611ec05d80d30fe20674577425f8e2e20d4214882107a2160c1ca810b10562f7c01188250a2a208438b883517be10a41e88023104a206c5c08817021620ac40e825f002212ec55f43d197be208419e85a1106d02d605a8487099e139c5ef8717106a10a432b8821021620ac5c085850b060abc0f6839508020f441248505077e20b43c38f230e5608f2267cbdf0e2e20d421488210216008c2c2858303e60f4620083a30ec21e1c19e850884bf097c1e8448797be1794243883284bf034c183847703ce2f9205ac4cf106e042c415882108521c5c41a8bdf099a139c05a85a100462094250825e899f208419e8bde890f2f7c2f686a3106d02d626884d308521c5c41a86570ca6133c1f08bdf02161eb44168e3d0a1613ac41b8487016a15fc2c9c5e51d9d15fe2c2858303e607b436a450b87c22f7c410810b0b5620cc2f28585067a07cc28587871de6160a1fdc25700210c060698efe85f30be42e883fb1d3d07de32a8c4c82b702ec23481c50601042e214810b10420004230881d0afe1fc40fb8f0f02b6112441c457f904218945ef4047808e021a25cc081008d07de40d86d710720dd403e419386861d3c2bf410b832607dc08588370972199c5a981c30b5220cc3078bd1069231041c641938326206a0fbc10b106e07dc2f0883283ef206c0c985d5021620dc25c86670e2e20d440d83830cae208c3d680f70bda17742f582eb0f46073412b881f0b5213d42bc8c6d074207da25cc8390b36042c41b84f510361ac42d885e10b25042e08586bd1065043e2f883ed0f2d042e38b88350cae208c3d686a70b1e20e4307803f0bc6207c0878673102e31b425c810b04f21b6c3318a448bc71c5c41a858f0d4e20e441187ad0bc62dec114881d054e1fc22f1c81704da2072114c6570c1e35a425c803f041218ec52282cf0452175c2f18617006217d238bc717106e198435c86a11072001c4104717821e205c006873109691c3e4cc882a80ff10f465b8a9f051e01fa0fbc1f70c950ee61dc848e8e03025403f46c381be02f407e46b58942267a078c2d501e11aa635486c318191aa6354833d0d911aa63548661000e1ad44ab46fd867612d2364c4b500191afe19e84b48d77204c000892a8d67200400088f68d5f143442a468987320422060c459018211b2334c0010ff10f061d083c08ccb179c1fa464f81a61f222edc12f002101ee19c807b104115be2b78ab284cb176c559414b84ca052a31fccd7156518063008ab283fb07f4559412f825e2aca16cc2d9156510b62168ab2854f0a9c559406f84ca01ba009c013156500561328014813b0274559463384ca3bc2318ca5d156518ae5268ab285eb099417a42e385c62aca24ac4951565123e2478ab28c4b09945bb462395d22aca16ec2dd156517fe58e8ab28bf728c455945f7940a2aca2f4c9c71565017e02f8ab280d7099403545e78bee) (ReplayFast.packedGroup 6 0x12cc23082c3059a08cc0c783330716232c1a4816882f3204c23f890310b202ac259894f0896083c155838b0302063c06a842b093215240a9817906f10aae259881310b208cc19988cb057e12cc119818f056616ac2c285d507f508ce06a8496841f21641a4834f1162232c107847f065603cc11981ef00f908ce56b822c841f0d3c4658349057e01f2055c8f30fd20674205835106a602ac29985651ca2083c11982cb056d083e1a98351000e195411482cd0882307c5398ae30c9102ae00388f30fd202ac1148428815724dc1a9819d000e240c47987e90caa253c1c4820f073e358c16580ab0b9604fa107c35306a2001c32a83e7041e1ddc34782aa8817067448188f318f62e0c5c9840b126e12842d586b50b1202ec1ca89c515dd102e00386551d4e14cc2058bd687d303bc6ce88590dae204c1328d9d10b21b5c409804107d2136e6188308899b261c0ac44a58b4604ba142c28511950db619c88b486d70db41b5808688171594728866f0cb9015e2f784fb00ae0e5c205419f89ee03220a5c511099a0fbc0038661110627dc43d814b033e132c00782531079067e44087b9093e12943fb819d09b60d241a983510622036c07e825b0176108423e819f19dd136e0ce861c8297169c0a586ee89af237c2d388e289ab188c008415580be0552257c4110d050b760d581bb05b912662898478892f10ac23c446b81a210ac23b446782a2160a224c0d50609111e18681628847138c1be437b8d06175404c42d185a227da1b9c37306f5105620a8010838f12640be837c8153010426a8a868097012c226805f0151053e4ca8842826704cc0e3406b826601aa033c13300cd008e0a7802282ab0554011415382a6008a0d5c1ab004506ee0dd80228823147c011440f8a3a008a202c50f0045069e0d38022835306a4011405f80be008a0a6c14d004506e60dc8022836706cc01141b5836a008a1f0c5250045033e067802280cb019401143d78a46008a095c12b004505160a28022825304a40114127824e008a1e2c6850aed0eee34285ae87671a142d6437f8d0a1b2a1bec6850aa10dee342855286f31a142aa41638d3e058a1bbc59b02c50dd61bf816286df0de40b1436d86de058a1b5c36d02c50d961bd816286bb0df40b1435786ca058a1a6c36b02c50d2e34e8162861b0dd40b142ff8d62058a17bc6a302c50bd6353816285371a840b140e19e420382023c6e3008d098622883c4811f3024047420f826e180a102c4ff09ad062e32f8ab882db195c2ca4151871e19d2022c4570ded006600c80448287199c34940438086001a08ec4c10cf903ee2cc835681df03ec34d40cb8d5a0d5a050c4db004502360778547092d022e290863e81031a6c0008165003e2042031caa11205018633986551bb9007e34d80010fee12f4030887d0d362b0c44a80630086058c35185691c06007a021c6551855007e44a883d066602342b0843b05ae10143dc88810002007c66a863901021844306829b0142010c1f280cb0dd502062b0843b05ae158c0b680010e0e0f9c38186e90102022a00fc56108760b5c2b1840502da1ee444080010bae007c38385f501971c0c040401f8f72220400f86630dda02841048042803f115c33b8c21010211ac26e801f0e0a160405686df040a08b2050c8830fee1d7c1d9814311160eec43d408d82da20f43dc88810002139c274808d1726157c656408d86960e1c2b28ceb08822e841f385d70dd23354045c7d5041e010a031cac3112a20f434d80010a56018c2ad85590892058c35185691c0625e45c940639586225434d80630116380a031c06110fa0ccc41e869b15862254031856901171a8c07d816280c705b43dc888100020234045811d06922e4c2ae863b0c7a170c0318151084610942fa878f0e0a1e8433b8c210142187c00f80cb0cae31b20a8c5c3110217640a8878f0b02028654e80a108d505462de84570b0211aa031c08b011a018c201878b0f1e11ac38984230ca2193477682f6823b02340b1808b02da1ee408e815108461e3c031416d83160d341c5411d8a560d2c08e8b9282a302340b1808b00021fdc3dc83df0ebe21ec29587b911021a7c0a88607110618e42eb8d1511160ec425784bf0e2904762ae8b608103115c33b8c2108d6137400f80ad0195018e27983e1059a101421a85410c7a100c54e406180c2008c19d869b000211240b180610046265c0cb84f701822b0c44a87b911020bd404486a30ad2256403185d50b8a179c5ff84cd010220f47018b9304f2335431c816d18a9020603185d50d36018401184f701821ee444089c9044607342c282af0e49018e34d80010fee098417a808100c2008c27b8ac3112a11240b186a30ad204744418eb5032e159c341835d05fe2ffc031830d0566380c31189c8861b008c0cb838b06922b4217fc4e1141610bc1598e030c6a104451c825905fe16141a281e70d0e0c341eb42f58d360004224816308ce2b42130c69b00021124041c5f102c5018634d80010892058c03083770af5018634d80010892058c7028ac3112a1a6c00087f70892058c041808100c213946f18329139218c4130875b17fe103c2fc82f50ad23ad47108882881f1a6c000844902c62b0c44a86a30ad2179471088830b06111c60c42f58d362b0c44a80010fee139403083290892058c4e482611bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x6c660680630b423d020d5c13b1539018e03181b10fe620f4224857e80c706c403181ab057e1cc40b280010d3610ac15585a7112a03542a7820d12050aae0d581b100c61cc40b280010b420b0c4a741ab84ca1cc4031c3a9036206ac15585a10566059434d842b129e225406a8479061212cc0f3806282cb059440942b3836206ac155869b055f05ac11a42ab88c200040b2826b066a059a0d5c5a111c60ea40d5426f817616d20d5c1b103fe237c43f81ab0d3610ac108c0d509a506ae43f85e1119e11840c984e71ada079c10881ab0376021c04188b500f60c22108c24d017106c60d882110752168413781ef03622a444a7426f8362168444a80cf09b509962d088e28423168442c41ff896a00320d8c1ff067a06c434d84b708d608cc1ca83a91a5622420e9c0cf03a506c61d481b108c215a410881ff046b19e410fc9c908ca3baa108c0cf167e35b2107c08301ae021a0ffc1c9012607fa079c1b701e507fe1d48d6d11bd072643f80cf0b69064e2c1868103b60e74335866d032506c600684b501f60cf447041a786be0b8c6d781b0824f36bc09381b905de0e320c7c1b3034e063a011c1590046144c098418f8106021a079c42b096e034407940a786922fac053418787060d241b3808909be2d920bec66709d614bc06940cd81aa08cc215847d09661332005c3d700ca0562002c005001603320bdc0d5046610ac2598264811f023c62d80fc82f3183c253412786c2049c04341698372021a046c08d07fd052e1868310822f0d941874015861a111c1948015061d03d60d9808706ca087a075c11703fe3ad41b2878c8027005c008821302f6004a06bc36f024e0caa016c53d0a722cec21285eb005a0a0a069c451078d03262c68561076a14bc36940ab885e1574256409f8322158a04bc191131d01ae035809f129d01ae04b88e30f9a034c49580cf01760324035893708aa2aac23784e7072a02ac5478902815724dc0e181df0156130402686f501b603d4580817d075a15241ec842f06ee0d1430783268193073447987e909ee270423683c106c501ae04b88e31ade034c3e680cf013e0a3406484ab0386198402686f506c603ac26382350422021c22681bf00d609bc20c848d0a91027e04b88e305e2027a064c0d31256240c2f28ac48157196425488b0812f35bc04b409f9ade034c49580cf017623cc3f48443120603241cc84f10b1211bc22c85d11589025e19d838480af10c402b407980822a92021c0ab044202ac077804300f2025c2d9814b0dc9025e44181790b4e1ee4440819709da0cec00385a70caa19841c182ab0116139c28883190ac6159c1fa84310b820bec5e486491a860e2a03cc07901de025c1f080070706224444186610d060f142ea80d7025a222c04f84b701a206dc079c4cd08d5027e1638c1f000e0f8c30987b91102195404f8b79086610fc0798b3b1916126c324412d893e0b4206bc0ef07c21a0c04580d7025627dc2b58ad281e7001c32a8591058e0f8c5bc838b0c2610cc0c3864281af022c3324097800e0e0c448888301de198419d83c50a2e022c4fb849f111633e407140438156010c06b85a7112203bc28b84b3012e1a0c0c7808b0baa136204bc3bf08c20b1c16185e515be0f8c31e883d0c0e03cc1c580970b06161401081c881e70d2443d800f043210dc19583b701e5035e2d38079912221f45f480e2808703bc0558079013e035c43e834f0ce6010c5f883330a56222c1f08f1f0b7604b41de40d7800e22040ce83bf08c219841c180d702d2022c15584e70a220f841e2856707ea13b431685c11216160c157817787f205420b4c20f094211d41ca86f881af067400386610706222c4c784e710f60aac19d8683078a1b940958ad306e60caa03cc0ef000e02ac33083830976035c0b4819700f2222c299856306760aca03cc0ef08fe10a443d84a901da0a7c03c841b065e05dc211424981b6149a0b4c3e101a21264124868281af02ac077887d09760ccc1f08486815702ac0b480d70661099623e8479130e15cc0ac42498dca0f12096c5b30d05035e0b480ef01ae04b41a983331171063e2f386ee81af05a405580ef000e19841c180d70676022c1d3818f0d5e0f1428b8249002207541b1884719f2213a0c7c0ab01de0cec2d986830a22176a06bc33b02d202ac06b80ef002217dc300812f013e14440c78683172616cc13288fe81af05a4055830b06620d2406b834f01de22e44208353860a09960698265013d0d460208e4d196d0cc607780d507c21674341430b8c3603ba0b4c6c702d10ade1f082aa82d302ac0b480ef0dde175428b84b31aa905a600380ab02d2027c07786610706067415b898f09ce1a0c1e285d50b660cec165c0d50a7e0c2215bc00701de19841c182b706660f8419882aa856f10a40b483bf01de0adc04f8007033a32c423086550726213c460822912660b2c18481e70b0a16242ea840306161a0c3a184e70ef2159c13e84448597004406a833b025e16cc2888682856f12840b980bb01aa0cec04f819d000e19841c18aef0567139c155c6830b660f120b4c2ab02d203bc25d80d31946001c330838306760f8423b86831d3a17cc1e242ab81de12ec2dc420f86760f820bcc3e10d0505a62b780ee81571b5c1f489031b3a21640778813015605a40bc89370dfa03542158ad482d3) (ReplayFast.packedGroup 6 0x66c2af8293003d00660008081107a021c43d400b80de0204000800f00161fdc00c833910fa0d5c56840198446020c0da84e709ea0064444805f01a20dac0a9838d092a05d4088810d0976014a041c2ff112217840a086808033139c27a815901a22222005c00b0fee0204000883d01060ce4037400b81020004007813505fe1fdc0da883d11120b8c068801906d6002c213805f037d04d6037808100020e0c00784f505fe1abc2f088810325045e224892a80df020409a806f1865020e43e835705c6020c0d64087869a0b8c0d481b9022e021a09ac06f112904a64a986a9129d03ae0d4816881030004037808101d6000417f86af024f179466d40eb800201bc44a8e1f06820cdc0f7887d107a21ec1ab8126811713dc06280c107b502060f78b7b1c3e0bfc4a7406f85ea0002035c99904fd011e17f8890806b0bfc000401981a21b32000c0350002265443f800180020cec0234001981a02040358047006a088c00c82f70d5e179400083e10595007e12a858280031a6c00082a4803301bc007808100d6011c01a8223003e118417b86af0bca0b1c3fb87b9033a2de421d8441086a0e2c1f1829d068e00640184081806a02044ca887f010300d4709806f001e01ac02380350446007c1f080d101021abc71080f91105020617b806a80df00d4363800c80d7011c01a806f01020cf403586ba810300d40238e130a6901be01a804700de226c1868b0c808f03ac01a804703aa020200cc0190b05020643d820d1e25011e075800f008e00d4111829b00b204d40ea808107c2022c3fb868310f606742ea85e707ea16142c181e7072a29d405d801101fa084c0f280db02520c5c1a58ad2826b003c77d801f07c2034458c8682825304a40a282d9026903ee1cc843b008a2a941e4803d076a2dfc3af8663052503ae6ea8034808f011c44a8d9d0069011e075804700021a6c19f8449043d011e01a804701f6204c180889481f7003c01a81ff01d6075400f404781d600d402384c881d70b0c01a407d8bc209dc2c1858503b600840a88105086a066c0c482a30c7900d603e803501d6210c41e800106761b3a01ac07d108600d407581490fe603ec41e414985ee1aba07dc5e50676033c0ae40eb814601f601a807d01d62dec642800106761a6c1f0825281eb07bc0628589073a13dc5548191031a30842c9858681d700d407584b502a903ae03e800f01d600d46068001033a2e4c1668f450d36022c07a8149066603ec34185d514c20fca07dc34909ce144404f888707ea14ac1288163053a0a640b6837481eb00d403e8c0d00021a6c007819d01162e4c1a48f4502d60f8434185d50bce177c5ff80f510f903ae03e8c0d03fe0cec60680010d361124006407d81d601f419d803501f601f40a58b7b08920bdc2b4414b806a0a6c768881081f701f401a8b7b02a901f625a803501f61a6c075814b00fa055617b889080fb003c166819707160d2403e8f1282971fdc00783e101161a0c17b85d50bce224416680d115f62ffc44184bb093103ee25a846101f603ae01a80eb02672d5c43f40eb96f6321201ac03501d6210c42c857f107a04ae182833f01a903ae07588e302560cec0758131896a2252095c0eb006a03dc135810788922252082c2770ace076c0bb858281af13f40c8856703b6031455480d7040a091c0c6865c806b133c01a883c81eb04ac1954035981a00d4075881313320882075c0eb0d7e3032075cc0d1dd60cfc3988ba8806b03ac01a87f31086216419e833510820cfc0c74035820e30340758181001e041413580fb006a30cc15f833b071628d41e880f481f703ec0074105867a2b0c19a81050266059a082c13113ca04141824131867e06ca075cc0d14a6041c606800f01d6007c0988c33057e07bc1168203061e0c3451a41318d7e007a075c107181a1a6c00684b50d7e09ac4a980350d520a344ed890309860cec06780eb060d041e083889b0d7e22c2083c00f10fe03ee00f800c801f0ddc00740d984e2055206bc5030565018e19c887c8097178405c84e70325005636a8582801f1684031800f1b3a2252007c015067e012c00a82af001d01ae44a80d502ad003e2d0801500d61a6c0078001067a0592035c69b001e005403180d7009618cc03580d912061b7419d81b681af012c07d895280970cf400a400f80c6003c1d4850c801f012c00a869b0002018c00781070c5a052c00b82ab022e0b6404381b10142017c14481350b4617343e483f508ca103c09881548097018c00a840d008f0cfc77d8234801f1a6c1d4850d001e00040258164801f003c0ff8b2301ae24dc44a8efb066606ac46589030106011c3e6836f0c55035e19f8efb01ad052e00087f6820f19a434d404b867e00040b287f7002e012c286833505ce1fec10781bb00be041c1448b390d65012e00081650bc20cd456287fb0d66083c0dd82e50095003e00781d51e81003e77d800e81af178419a887d158a220c0db80d701060b64043805f089a2c1a00ac5a104ca226c177814b0a320054037414b80de0c3473f814a85570d745a6426590fe099403189d1121d099634d826500c60bbc1a082f111a20aac43f42f18bda2b12177c0630587075443f4117842e045a159c0c516510aae0db80cf0db90836186807c8363000419f816483570e640d58a8e80c706c460686fd00c5)) (q (ReplayFast.packedGroup 6 0x44c43f4013801e020c01e84b30026226c43d833f0465004e357803d0b6e12cc225800101061344296800705ce003c00b80131116220421480010caa199c17683d3072a16242c185d50bba17ac32286070286165434881cf0a72046434540178966001c0328017011901962db84b30896001c17385a710fe097c1e68f4101020d242ff806508ca1dca040c0010caa199c00381430d2a181c29585490142085c0434065896634ec1e985431d3900f60008083001e134429686af0b4e00f403284290002060c230889b025600b2032c081085100f6000808309a214b400780070d5e0b9c2d3803d000e07f4071403d8002060c230800700ca0754016c88b0002195409b866710fe22044418d8f075e062c30a8f4105f22d1c2f5803d0d1e14e401685bd0332296413386990e0a040c06f80050c4100f6000818b0c2a0ebc33386551b1e2b8428080e1070e117422d803d0d3216f4081839b1c690196000865505aa127c249852b0a862b8436380930692001c43f8f410bfe0fd403284d48127000443e834f10fd021e1b882370561020e2d486ae801f003c3574081893e03c200ec01d058101461cc8578803b001c02884f50002199c04083991dde2dc45468045017600741418eff0e4e31f40fa4081801a014404080830d5e001c04381d51105021e00382eb0b6e24c4043854b10f607e43d7408789ea0004333865516a617542ee85eb026e2dc40698a2d097e181c30c8645179210bc15640838102014435781df0106021c1cc857910f5021e00382eb0002199c4418017070a1e145a985d50672095c45c4083800e0bac04e85b7009a285a040c051001a1984000867907650146028869a80b72c5c0e3849280a31abc00080ef00a2016c42c40518d5e001c4e68083077e021c04086bd102622545628c5f002e17543e682890502078402f80510bd1021e0038dd50d7a22542588efe8107001c357808301021af42064081800e2734357800111c621fc0c185b3002e0a240408309029a1a0a041cdd50d7a240c04e889480d71af4357405b8d7a210a029cdaf142a0b8c0b78168805f08542fd4007885200040298007005e05e202bc1c305e5014e0298127000d014e02988950002010c43f858f000e1794227800080a70004021887f112a163c0038b7b1106014c0038001001a19542f287b9110220f443d826d03be21f43fb8c51189a0b241ef872b00ae07b40f9820b1ad20b7c539888b0c0a05c202bca91000d014e000804310fd003611d800c808f1d8c3b4858b084a19bc29b8c26806b0ed45bf87631a3a02a2003c0070bda336c0234007800e000402184d700a6001c007c001008616a426b4007808e001c01a827f08c21abc02b880f001e064404988ad060a02ec4e980fd01b6105a02bc035008e01ac003403580b60d04041805b000e021c04d8057006a10a4049c1ef0322000432a813709da030c2c4838f0159015e04d805b010e064400080430106233c3e280931086030c170897b09da226c05680b311a2153c02b8351056a10e41a48bc90d2d02ce000819109da030c34d83bf0712236404b84fb02a21622056c97b170216242f783e502a232dc54482071a35026e023809b0d7a367204dc0470002010c3e34087810e026c02380830aad021e023808300021a6c4cc81828107020c02d84f716e203d4040408380b60d042b8808300b613dc00380010caa011c36386bd0fd223cc42c819f120609044bd88b1007224dc2998c7501a60b5c338865c810303144e083a10101020e023800108c203bc02d84f7132a210c12080c104f225ec13d830480b7011c02d8083010e0c1402380d50e622132043c047060a011c04180d51439020e000808300b7011c043805b0d7a045a02dc4290166016c02380871736011c3e680070002010c100845311e6195409b830313ba077442c82e1015a0a12059c6bd010f0004021804711c62e6c043869b07c22fba043c0010086238c02d80471736021c18240ad8ce607a462881a518da0612043c5850bde02ec4de8c21039a1f1446785930402161432585d51b6a2f0a02dc08700b6026e35e8812810f0004023810b0305001e023828d000e0d043548047010e112449440878002001c041c6671bc9001e0008007181a1af4094405b8216011e023834100b502060c884f7018a3c22023c05b0bda2e0402d8245066e21f4448883d008e21ea03ec19b007a10f404d406f8c2a171a02dc8910002225402186bd10fd014e2c7894e808f0d7c6d780eb0da100d635e885880330f2c0c8897d09fa0ce40618a89178e03f40af81050bd611143bc86f30e26016c09e80b30249003e224827e8003020425a80008017035477f400180de0004007800b1102006427e8191006a030c06b82ff112217845518104806b01bc007801900161ee40408001070600d4448819109fa2a8c159807c8033003c037800b0102000402385e1003209dc43d834d00a601e421d81af072e18dc043843b0bc206240418350810f22043dc82430c12038a029c00d008e1ee444085e1078622244418e010bc233541e1866d09221a042738053031216140f88583072a1b5417e80dd01fa02ec05884770ca612841314083831218f42b2822b0169014e2f0866d0d0212440ca827719aa0f0c6b681f100a6007c15d811b0c72192c14b829d05fa0c94056821c80a7) (ReplayFast.packedGroup 6 0x2dc43d486670e322d1c2f585dd091200b40e5858108a2005c23080ef000e0d0c0308b85011202441b38c28809f003c00086670e3211842b4404b8a5e098201ec00108c203bc01e8c0c803b00043338461001e1c6400e403d8002003432a800f0cce13d45a385eb0bba175433c800707760bac01e8d1700960ce40268051009e3b0c12b87a4809f230401c88b8809b222c761887c8097003c00086550cce13d42288b710e3203dc23080ef000e06d41c6834906ce3a9c044805f0506172414487210eee079c0d08eef137100f600784f5000200b419c800705d62d1c2ea887b0126226201ac00f000238cc6a7852f16b21972016c00f0002199c38c846101de114a00bc00f09ea000423080ef0e961d342de871f0a5e131416b81a0801f003c006401196560002007c00f00221a6a009c1f10b020fdc08480af08dd00460098011007a000400780ef000e0722008c013000e0044000803d001e03bc1264011800200f40c18017001e195413c80ef0f8a233c00988b50ce600d4102802d0172139c20784050d02076c5e183eb07ea04242c0806105f600440278b1b0c961b6c329831b14a214ec29c83df027e1072016c03d0002003c0778035116a001c43f807b02ba00f4000800f01de005c46787c50306195413c8035040a060402588d100260284145802d0ad222d433980070baa17740268c6d02121604027864b0db6115c329831b14a214ec29c83df027e376a027c0010ce619541038c71189e024422b8c770a990136225832105b9012e34480bf150d00b6000800f01de00f446780170306195445a80350ce609e400980071ada07dc2f0804b03d6064c0c08d2b08d231dc016810318da00ec3204035807a000400780ef116a005c0c1822304f21f14467801309ae238c0fb841100aa06042b98575009e020c2ea8d7919aa013401a88d107aa0c4c1ee4035808201645ad81010c0a00d2041c013095d00f6007803d0b5215a201ec03d0002199c00b8a2f002606f400780ef0bc22d1c64a8cd509ce13bc03280ff002e000401e85e1168e139c0268013037a001c32a86c1010637c40de811d111612e41d54083819e056402f83aa80cb001c15e800700021cd418f85bc805f001c098402d8caa191c0474017802e000400780ef10fe020c0178017107a00b42f08001002606f4003801705c6069c43e80a71be100be00b887a805b021400bc001001e03bc0a78083000e004c0e98001001e03bc00b8667000e004c2f08b4709de13fc01683431bc22b140ad802f0fe61ea4400806501d100be0008655189a178464a86670026003c0778007181231dc047809901b623f40f18310805b325400380010e921d2c39185bd1846160c30585c70042074200bc58f08e1004e00780131112004c0078380802700b4007802f0b5209fc009802d000e005c017c08d005a004c017408d810a00b2043c14f10fd00b6000800f01de21fc007800101de1f1a009c2730001004655582470c96162c2b6400f800200442848007002600b44cc800f046a026a016c00f000219e400884610306021c24f84b3011a00b420a887a810f00440098233001e021c0038ba88137004443f808d82f6004e008800f0476004a033c65506aa18640a14013867e21fa007c0110002010c471851709ae003c4de868306c6175402640118022100400940118022004c4cc802e80af266443d401180262664046806300ae163c0468013096e17840008e410c5a00446b681e71392001c03383ef025d019e003825901360a1c0338280811b0274009405780ae001c009809d096a018a02bc013013a17840008e41000e004c04e84b7011a272412c8475038a015a04ec99901090046003801108ea07ec12c83a50136095c143806785d2019a04dc0070949024e12b87ae8027004c003802f0b52236a046c007002207ec12c8056805f16a44484013807a004c259802e809b000430782250b0900be2f0800108c62d1a009c03d009a00bc0094059859e1022026c03d001e01342f08001000e2d1c19c813902760164040c7f7060a14c4327405981fa2a1c06d8a15117101362f08001001e2d1c09c813b009a1fe202bc00708ea0b444c38286809b2a1c44f403d800e005c042402f837a033200bc3030b1e30c2007c001001e005c0178843008617845a3883d067e139c108402f802e163c42c8515037a033441e4017801e005c01e802f000e0c0425e887e805f013402b80070002272401783910bf500f6000803d0a1200f4007808100b1021e0438233049621f2043c33f06d9020633080010c5a19e41bf4059800200f400b84b3000e010c47185170d06175408a824e807b167c02c80070706003c0438081024600f2040c00f010e0e0c0404017801e000400b8043067e11240094017802e021c471851711a200040078683025a142c46c4087800e0754042c58f1129005e3638016807b00042f08667000e21fc0d38b4710fa139c19c81bd05c60d241b38bd101b2086401e849f1392152405285fa81031ef42148065800219542f08667000e183c6c68505184d00f66cc887a802f003c009c0e3110600043338cf90916222a007c013001e020c515884280271abc268800700020b9c041852d0caa004c25b80170b6e013404286ab075a0e54216858903ce29fc11c40178026003c00b833f01e5005e0418013096e))) (q (q (ReplayFast.packedGroup 6 0x19541f083830852183c25f8137000a14cc532825d09020f3c346837a800b000432a800f0c1e00fc09b816d097e1a0c2ea8cf1148a18e41d8843508820a3c0234003801a002400181071255000e0138005000e112400086550046003c11186670cc20e0c3dc800b04522244175801b0d02076c00985d50bd6019c00180d30ac615841df832d0155000e3dc800f000214bc5e4819b0005006e00384490046003c00086550f720e0c00582290cce002427584f900361724378801f15c2377c010805d0052054402080310bea025403e40298cfe160a010c00f000e00dc2e580310e01007e007855b0005006e00784f90002195433385dd0c2a00ac0378143052a0082001c001001e14dc29980090b7a17241f6870d0eba1cb4001801b00822a1c35b8100803700040078533111614ac32a8009145a220c1d18597053e162410482271d11002e3dc80010caa003c333801b00221a040ed84510bd6002c2df8ddf05ae08fa005c7b90002003c003852b0a6614bc00583e5008203243af821b00fd006e3dc80010caa003c333800909d613e401485dd19aa16140f8802515c2377c0108c510636006c00f8041005a1c6c36c845f04621b14210402d816e02c453c401f801e33540048015003e02dc6b14021800e0d0c3a280210dfe01040188358804b1ee4000800f0a5614cc2ad802500161d8c0208a871b9e1b62014c00f09f213ac3dc80010caa199c00385bd07ca162c3a5875f004a377c772803318a20d0a012c001001e14ac2998559076a1634005c88b0b76220a001c003006e0d6a002c025000e048c000800f0caa002c41e80e3005221f46288067005600145a385eb005a17d404483671b2d00b60078007000214bc753856306920604171400580021954007883d000e00a443e802b00ce314427584f9000900ae00086670caa177430a806f063a050a002c0010caa008c0078007001217d42de83ed0112066c382872d06ce0b8c0d48e9b01b603f412d82b9000a28b411e402986be014a012c00d005a22c401281a280171ec400587b8804300243a487610b06161401083a2804b00043338023001e19541c1800908a61ef443d85e10022128c24880d519aa065413a84e708fa01940f88395189a314403c801e802b002400a4023804a008c0eb8009021600a444440238012008c015880680470094003800f000206d4247803b01960344011403b800e00940da848f000210a432d83830012003c3e9892b117e003433083bb05d60e341a483670112017c5b488f700ce31440a18ae10c4e18542be8bc8804b1fe4012800900522292012c7f901960e0c0078025000100b600488a4805700ac06a87f680570c143fb402387760bac1c6836706d2017c011402987c206d406881590a3603441f080f8804f002434d402588a618b41dd40138002199c0078655000e2d1c0ed83430bd61d2c388804b0b790026003800108c203bc099800d08c200242b486bd002600ba004c00108c203bc003802d004a00241618842804b21140ea8880801300f401680250002003432a800f0012009c01580750f623c047868cfb05be03ec3e54009804a00040068655001e11840778121001213dc0c880c517ee27044438ac712b219441d084510076341c349862905320a4414a8c1f0c72022c2c081d8801300b400381230002003432a800f000e00b401e800918a219cc090802500523b6c01d8441033611ec2b280fd0cc614cc3858c6e807700040068655001e31446268121005a1184077800705a6307c2fa4029805a20f4000800d0caa003c003803d001231443398025018e02fc0148725039e31c46b4845501f6222c16f88828053009405f80010ce6003c00681210caa00a2004c03b0012039201ec00710f6075441f802d80020034007862d0cc20f140128039005a30244bb87b8807322045cd8d82805b00b4003803900760c0c1f88322807721f41af8ad0805b00940168c090f722e3c2a2402d90f600b46c18b8f190500b6000800d001e009413c8121007200b427b80c103220314034809f007a03f429b870901cd00e6000800d0caa003c0128229024209e46268c510066173c01e81eb0542116405f82fd032a006c76d854c80671ca4210803b059e141a016c007058900960038025005a24c43f9402d804a000423080ef010e0094360800703be028a012c6c1001a004c019800108c203bc00381330d8200b4000800d0caa001c1538045009e00ac0128f0116b600e43e5404f8002003432a800f18a2313413c84f7110e2dc40608121007a1082022c0070fdd00f60a385ce805b000423080ef000e04cc003802d179e1fda016c10b0f722204000800d0caa003c00386c1036a123c0168cc0806701c4409402d824231346288187071a0ba424a8315040635a41d5402998462c6c2d88588803b02245b240138026001c3644013803a088c33c800108c203bc007803d002600cc46780d70305004e01e801d001e13d460b8b710026035c007800109ea004c19c8007009e0bac5a385d50fee1fec00bc2570f91004e00784f5000200745b88b470bd61774333871908c203bc00b8013004a00a40368077045e09a42c0873d008a162a009c01d001e13d4000865516e22d1c2f585dd0cce1c6423080ef000e1224009817d01a609f41418bc90e9e01841a140178002003c27a8655003a) (ReplayFast.packedGroup 4 0x20400584b5001e00040018191018632c435e889112b208a400c8cd5002a33ac0128aa2802b003c00181911962220c00a80bd0d8603f4124888a803300040078003032232c411489590caa175408f8883003214cc0b0862f0ac9006600780011116107c250805b0d05002e0078007002202040018191000213b465880170caa048c41e86bd04da1abc43e895918a207dc00584130c1e02642ea85d70d062e847294017800e0204008802f002e0016000800f000613f41e58b4703b60ff400240178006001c0918895107a0ce443e8d651b610046008889a8027003c0018191000213b4003810f1216101c2b3401180220a94000800f034600440018191196210a411486bd11590046458889b0006003c27e80110002001c0d18339168e17542ee85eb000a203c3fb87fb05d6005a002c00f0002000c32a84fd0022199c0048007032200640618567196213b422880bd0c9607ac03f80348007000400185090012000c34d800f000e000433082b7001e000400186610765000e004800311ce11244404003800e000c00284b51369001600180230012003c00080050fa6004c214822908e5004e0048005000e174a002c023001e000400183e108921af400287b9085208a4154400b801e000432a834906ce3a9c00e40058002001c007800300d6)) (q (ReplayFast.packedGroup 3 0xc1df80490f72224444581f70a6638bc000800f0a6629cc1ef817119fe1212008c0ed082e3b52005c057000b002400385e3002219840078001001621fc002862d0789001600780010306000c0c88007000a238c0ea884309da030c33088df002a004c1df8a8900820b5405d8101061205cc06d81e709962fbc24e851106a205fc1be4013800e238c46f85b3001e000c0c880170032004c27d86fb0b0500660048007021e119a00bc5c10b4a1a0a00ac007000a238c000800f03aa210c0c18003002a09bc5444015800e16cc000800f00060644468838911b236d404b40058002060c003800503aa210a005c007002e) (q (ReplayFast.packedGroup 2 0x4400984831115004e00082db1aa100460038999002a00bc35e889100060a9c02287b9001e000432a80111116004c0398882802b26643dc800f00021954001866709fa005400b888b0a6614a45a381c10bba17ac06940179332000c23f833900990056001800713320ee40314013801e000432a8c5101ee) (ReplayFast.packedGroup 1 0x1a000401c800480030004001833f00850016004869b000a001c4cc887e800f002c00280071332003c0008015005e0a9c35e80451122)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294949 : (runProg 6 (evenMask 217) (s2294949,get4 s2294949 0) p2294949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h26 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h92 h113 h128 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2294949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3948,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z915 u66 66) u114 114),(R u37 Z1910 37),(R Z2800 u114 114)⟩,⟨⟨(R u71 Z320 71),(R Z4020 u26 26),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1124 u94 94),Z2185,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4111,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2347,Z3390⟩,⟨Z758,Z1604,(R u50 Z2560 50),Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z966,(R u37 (R u7 Z1971 7) 37),Z2837⟩,⟨⟨(R u71 Z365 71),(R Z4039 u27 27),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1158 71),Z2251,(R u128 Z3291 128)⟩,⟨⟨(R Z620 u5 5),Z4132,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u30 Z1451 30),Z2372,Z3475⟩,⟨Z779,(R u50 Z1732 50),(R u113 Z2636 113),Z3825⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,Z1023,Z2031,(R u128 Z2896 128)⟩,⟨⟨Z447,Z4057,Z447,Z447⟩,Z1194,Z2267,(R u128 Z3307 128)⟩,⟨⟨Z680,Z4151,Z680,Z680⟩,(R u30 Z1520 30),Z2408,Z3551⟩,⟨Z802,Z1819,Z2700,Z3907⟩⟩,⟨⟨⟨Z288,Z4001,Z288,Z288⟩,Z1067,Z2117,Z3052⟩,⟨⟨Z500,Z4076,Z500,Z500⟩,Z1215,(R u101 Z2311 101),Z3324⟩,⟨(R u7 Z713 7),Z1581,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u65 Z849 65),(R u37 Z1875 37),(R u50 Z2764 50),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3952,(R u1 Z10 1),(R u1 Z10 1)⟩,Z924,(R u37 Z1915 37),Z2807⟩,⟨⟨Z334,(R Z4025 u26 26),Z334,Z334⟩,(R Z1128 u94 94),(R (R Z2194 u44 44) u171 171),Z3226⟩,⟨⟨Z576,Z4115,Z576,Z576⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2354,Z3424⟩,⟨Z765,(R u30 Z1620 30),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3970,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z976,(R u101 (R u71 Z1997 71) 101),Z2855⟩,⟨⟨Z386,(R Z4043 u27 27),Z386,Z386⟩,(R u71 Z1171 71),Z2255,(R u128 Z3295 128)⟩,⟨⟨Z629,Z4137,Z629,Z629⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2377,Z3500⟩,⟨Z787,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2679,Z3895⟩⟩,⟨⟨⟨Z185,Z3988,Z185,Z185⟩,Z1032,Z2051,(R u57 Z2921 57)⟩,⟨⟨Z458,Z4062,Z458,Z458⟩,Z1198,Z2272,(R u128 Z3311 128)⟩,⟨⟨Z687,Z4160,Z687,Z687⟩,Z1553,Z2418,Z3601⟩,⟨Z809,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 Z2729 101),Z3913⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4007,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u30 Z1087 30),Z2135,(R u57 Z3110 57)⟩,⟨⟨Z525,Z4087,Z525,Z525⟩,Z1222,Z2330,Z3351⟩,⟨(R u7 Z722 7),Z1585,(R u128 Z2464 128),Z3651⟩,⟨Z865,(R u37 Z1883 37),Z2768,Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3957,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z944,(R u101 Z1936 101),Z2813⟩,⟨⟨(R u7 Z340 7),(R Z4030 u26 26),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),Z2214,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R Z595 u92 92),Z4124,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2361,Z3441⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),Z2613,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3975,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2022,Z2863⟩,⟨⟨(R u1 Z396 1),(R Z4048 u27 27),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1177,Z2259,(R u128 Z3299 128)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4142,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u30 Z1502 30),Z2386,Z3519⟩,⟨Z794,Z1787,Z2683,Z3899⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3992,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1046 u5 5),Z2057,(R u57 Z2928 57)⟩,⟨⟨Z479,Z4067,Z479,Z479⟩,Z1202,(R u37 Z2281 37),(R u128 Z3315 128)⟩,⟨⟨Z700,Z4164,Z700,Z700⟩,Z1562,Z2432,Z3606⟩,⟨(R u1 Z817 1),Z1848,(R u101 Z2742 101),Z3920⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4012,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1099 u150 150),(R (R Z2142 u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨(R Z540 u73 73),Z4097,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1226,Z2336,Z3372⟩,⟨(R u71 Z739 71),Z1590,(R u128 Z2477 128),Z3666⟩,⟨(R u50 Z880 50),(R u101 Z1892 101),Z2777,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3961,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,(R u101 Z1940 101),Z2824⟩,⟨⟨(R u7 Z344 7),(R Z4034 u27 27),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1146 7),(R (R Z2220 u105 105) u123 123),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,Z1447,Z2368,Z3449⟩,⟨Z775,(R u50 Z1726 50),(R u113 Z2623 113),Z3820⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,Z1019,Z2027,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z410 u137 137),Z4053,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1187,Z2263,(R u128 Z3303 128)⟩,⟨⟨(R u30 Z668 30),Z4146,(R u30 Z668 30),(R u30 Z668 30)⟩,(R u30 Z1510 30),Z2394,Z3525⟩,⟨Z798,(R Z1813 u97 97),Z2693,(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3997,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1054,(R u57 Z2074 57),(R u57 Z3002 57)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4071,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1209,(R u37 Z2290 37),Z3319⟩,⟨(R Z704 u94 94),(R Z1574 u27 27),Z2437,Z3612⟩,⟨(R (R Z833 u49 49) u145 145),Z1868,Z2755,Z3924⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4016,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1114,(R (R Z2166 u105 105) u122 122),Z3158⟩,⟨⟨Z551,Z4106,Z551,Z551⟩,Z1234,Z2343,Z3384⟩,⟨(R u71 Z746 71),Z1595,(R u121 (R u113 Z2525 113) 121),Z3690⟩,⟨Z892,(R u37 Z1906 37),Z2793,(R Z3943 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3949,(R u1 Z5 1),(R u1 Z5 1)⟩,Z917,(R u37 Z1911 37),(R Z2802 u114 114)⟩,⟨⟨(R u71 Z321 71),(R Z4022 u26 26),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1125,Z2188,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4112,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2348,Z3413⟩,⟨Z761,Z1606,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3742⟩⟩,⟨⟨⟨Z88,Z3966,Z88,Z88⟩,Z970,(R u37 (R u7 Z1973 7) 37),Z2839⟩,⟨⟨(R u71 Z366 71),(R Z4040 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2252,(R u128 Z3292 128)⟩,⟨⟨(R Z621 u5 5),Z4133,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u30 Z1452 30),Z2373,Z3491⟩,⟨Z780,Z1734,Z2639,Z3854⟩⟩,⟨⟨⟨Z163,Z3984,Z163,Z163⟩,Z1025,Z2033,(R u128 Z2900 128)⟩,⟨⟨Z451,Z4058,Z451,Z451⟩,Z1195,Z2269,(R u128 Z3308 128)⟩,⟨⟨Z682,Z4152,Z682,Z682⟩,(R u30 (R Z1521 u26 26) 30),Z2409,Z3560⟩,⟨Z803,Z1822,(R u37 Z2703 37),Z3908⟩⟩,⟨⟨⟨Z289,Z4002,Z289,Z289⟩,(R Z1072 u69 69),Z2122,(R u128 Z3095 128)⟩,⟨⟨(R Z514 u27 27),Z4077,(R Z514 u27 27),(R Z514 u27 27)⟩,Z1219,(R u101 Z2317 101),Z3325⟩,⟨(R u7 Z714 7),Z1582,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1876 37),(R u50 Z2765 50),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3953,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z938 u27 27),(R Z1931 u166 166),Z2808⟩,⟨⟨(R u7 Z335 7),(R Z4026 u26 26),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1129,(R (R Z2195 u44 44) u171 171),Z3227⟩,⟨⟨Z581,Z4116,Z581,Z581⟩,Z1384,Z2355,Z3425⟩,⟨Z768,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3971,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z982,(R u101 (R u71 Z1999 71) 101),Z2856⟩,⟨⟨(R u1 Z389 1),(R Z4045 u27 27),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1172 71),Z2256,(R u128 Z3296 128)⟩,⟨⟨Z635,Z4138,Z635,Z635⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2382,Z3501⟩,⟨Z788,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2680,Z3896⟩⟩,⟨⟨⟨Z186,Z3989,Z186,Z186⟩,Z1034,Z2054,(R u57 Z2922 57)⟩,⟨⟨(R Z461 u26 26),Z4063,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1199,Z2274,(R u128 Z3312 128)⟩,⟨⟨Z689,Z4161,Z689,Z689⟩,Z1555,Z2420,Z3602⟩,⟨Z810,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u113 (R u101 Z2732 101) 113),Z3915⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4008,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u30 Z1091 30),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨⟨Z526,Z4089,Z526,Z526⟩,Z1223,Z2332,Z3352⟩,⟨(R u7 Z723 7),Z1586,(R u128 Z2467 128),Z3661⟩,⟨(R u50 Z868 50),(R u37 Z1885 37),(R u50 Z2770 50),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3958,(R u1 Z36 1),(R u1 Z36 1)⟩,Z945,(R u101 Z1937 101),Z2815⟩,⟨⟨(R u7 Z341 7),(R Z4031 u26 26),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R Z596 u92 92),Z4125,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2362,Z3443⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2615 u49 49) u52 52) u179 179),Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3976,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2023,Z2869⟩,⟨⟨(R u1 Z398 1),(R Z4049 u27 27),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,Z2260,(R u128 Z3300 128)⟩,⟨⟨Z652,Z4143,Z652,Z652⟩,(R u30 Z1503 30),Z2388,Z3521⟩,⟨Z795,Z1788,Z2690,Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3994,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1049 u5 5),Z2058,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨Z482,Z4068,Z482,Z482⟩,Z1203,(R u37 Z2284 37),(R u128 Z3316 128)⟩,⟨⟨(R Z701 u94 94),Z4165,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1563,Z2433,Z3609⟩,⟨(R u1 Z819 1),Z1865,(R u113 (R u101 Z2745 101) 113),Z3921⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4013,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1105,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨⟨(R Z541 u73 73),Z4099,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1227,Z2340,Z3373⟩,⟨(R u71 Z740 71),Z1591,(R u128 Z2480 128),Z3668⟩,⟨(R u50 Z883 50),(R u101 Z1901 101),Z2781,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z3962 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,Z954,(R u101 Z1941 101),Z2829⟩,⟨⟨(R Z360 u136 136),(R Z4035 u27 27),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1148 7),(R Z2221 u123 123),(R u128 Z3246 128)⟩,⟨⟨Z602,Z4129,Z602,Z602⟩,(R u30 Z1448 30),Z2369,Z3469⟩,⟨Z776,(R u50 Z1728 50),(R u113 Z2624 113),Z3821⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,(R Z1020 u92 92),Z2028,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z440,Z4054,Z440,Z440⟩,Z1189,Z2264,(R u128 Z3304 128)⟩,⟨⟨(R u30 Z671 30),Z4148,(R u30 Z671 30),(R u30 Z671 30)⟩,(R u30 Z1514 30),Z2398,Z3545⟩,⟨Z799,(R Z1814 u97 97),(R Z2694 u114 114),(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3998,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1056,(R u57 Z2076 57),(R u57 Z3010 57)⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,Z1210,(R u37 Z2291 37),Z3321⟩,⟨Z705,(R Z1578 u27 27),Z2439,Z3613⟩,⟨(R u65 Z840 65),Z1869,Z2757,Z3925⟩⟩,⟨⟨⟨(R u7 Z315 7),(R (R Z4017 u26 26) u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1115,(R (R Z2167 u105 105) u122 122),(R u30 Z3167 30)⟩,⟨⟨Z557,Z4107,Z557,Z557⟩,(R u57 Z1253 57),Z2344,Z3385⟩,⟨(R u71 Z748 71),Z1597,(R u121 (R u113 Z2529 113) 121),Z3691⟩,⟨Z895,(R u37 Z1907 37),Z2794,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3950,(R u1 Z6 1),(R u1 Z6 1)⟩,Z918,(R u37 Z1912 37),(R Z2804 u114 114)⟩,⟨⟨(R u71 Z330 71),(R Z4023 u26 26),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1126 u94 94),(R (R Z2191 u44 44) u171 171),Z3211⟩,⟨⟨Z573,Z4113,Z573,Z573⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2351,Z3417⟩,⟨Z762,(R u30 Z1608 30),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3743⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3968,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z971,(R u37 (R u7 Z1974 7) 37),Z2841⟩,⟨⟨(R u71 Z367 71),(R Z4041 u27 27),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1167 71),Z2253,(R u128 Z3293 128)⟩,⟨⟨(R Z625 u5 5),Z4135,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1473 u157 157),Z2374,Z3495⟩,⟨Z782,Z1749,(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨Z164,Z3985,Z164,Z164⟩,Z1028,Z2034,Z2908⟩,⟨⟨Z453,Z4060,Z453,Z453⟩,Z1196,Z2270,(R u128 Z3309 128)⟩,⟨⟨Z683,Z4158,Z683,Z683⟩,(R u30 (R Z1525 u26 26) 30),Z2414,Z3598⟩,⟨Z804,Z1825,(R u37 Z2716 37),Z3909⟩⟩,⟨⟨⟨Z293,Z4003,Z293,Z293⟩,Z1076,Z2124,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R Z518 u27 27),Z4078,(R Z518 u27 27),(R Z518 u27 27)⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3327⟩,⟨(R u7 Z716 7),Z1583,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1879 37),(R u50 Z2766 50),Z3933⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z942 u27 27),(R u101 Z1932 101),Z2810⟩,⟨⟨(R u7 Z338 7),(R Z4027 u26 26),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1132 7),Z2203,Z3229⟩,⟨⟨(R Z593 u92 92),Z4118,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1388 u89 89) u92 92),Z2358,Z3427⟩,⟨Z769,(R (R Z1653 u92 92) u94 94),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3972,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 (R u71 Z2000 71) 101),Z2859⟩,⟨⟨(R u1 Z392 1),(R Z4046 u27 27),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1174 71),Z2257,(R u128 Z3297 128)⟩,⟨⟨Z641,Z4139,Z641,Z641⟩,(R (R Z1497 u94 94) u125 125),Z2383,Z3505⟩,⟨Z790,Z1765,Z2681,Z3897⟩⟩,⟨⟨⟨Z187,Z3990,Z187,Z187⟩,Z1041,Z2055,(R u57 Z2924 57)⟩,⟨⟨(R Z465 u26 26),Z4064,(R Z465 u26 26),(R Z465 u26 26)⟩,Z1200,Z2276,(R u128 Z3313 128)⟩,⟨⟨Z696,Z4162,Z696,Z696⟩,Z1556,Z2427,Z3603⟩,⟨Z811,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u101 Z2736 101),Z3916⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4009,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u30 Z1093 30),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨⟨Z529,Z4093,Z529,Z529⟩,Z1224,Z2333,Z3353⟩,⟨(R u7 Z725 7),Z1588,(R u128 Z2471 128),Z3663⟩,⟨(R u50 Z871 50),(R u37 (R Z1888 u5 5) 37),(R u50 Z2771 50),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3959,(R u1 Z37 1),(R u1 Z37 1)⟩,Z947,(R u101 Z1938 101),Z2817⟩,⟨⟨(R u7 Z342 7),(R Z4032 u26 26),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1143 7),(R Z2218 u105 105),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R Z597 u92 92),Z4126,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1392 u92 92) u123 123),Z2365,Z3445⟩,⟨Z773,Z1712,(R (R (R Z2616 u49 49) u52 52) u179 179),Z3810⟩⟩,⟨⟨⟨Z141,Z3977,Z141,Z141⟩,(R Z1017 u92 92),Z2025,Z2875⟩,⟨⟨(R u1 Z401 1),Z4050,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1183,Z2261,(R u128 Z3301 128)⟩,⟨⟨Z653,Z4144,Z653,Z653⟩,(R u30 Z1504 30),Z2389,Z3522⟩,⟨Z796,Z1791,Z2691,Z3901⟩⟩,⟨⟨⟨Z247,Z3995,Z247,Z247⟩,Z1050,(R u57 Z2067 57),(R u57 Z3000 57)⟩,⟨⟨Z485,Z4069,Z485,Z485⟩,Z1205,(R u37 Z2285 37),Z3317⟩,⟨⟨(R Z702 u94 94),Z4166,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1568,Z2434,Z3610⟩,⟨(R u1 Z823 1),Z1866,Z2753,Z3922⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4014,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1108,(R (R Z2164 u105 105) u122 122),(R u57 Z3123 57)⟩,⟨⟨(R Z545 u73 73),Z4101,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1230,Z2341,Z3375⟩,⟨(R u71 Z742 71),Z1592,(R u128 Z2481 128),Z3670⟩,⟨(R Z885 u26 26),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2783,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3963 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,Z1957,Z2830⟩,⟨⟨(R u71 Z361 71),(R Z4036 u27 27),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1149 7),(R (R Z2222 u105 105) u123 123),(R u128 Z3247 128)⟩,⟨⟨Z609,Z4130,Z609,Z609⟩,(R u30 Z1449 30),Z2370,Z3470⟩,⟨Z777,(R u50 Z1729 50),Z2630,Z3823⟩⟩,⟨⟨⟨Z159,(R Z3981 u26 26),Z159,Z159⟩,(R Z1021 u92 92),Z2029,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z441,Z4055,Z441,Z441⟩,Z1191,Z2265,(R u128 Z3305 128)⟩,⟨⟨(R Z674 u142 142),Z4149,(R Z674 u142 142),(R Z674 u142 142)⟩,(R u30 Z1515 30),Z2401,Z3546⟩,⟨Z800,(R Z1817 u97 97),(R Z2696 u114 114),(R Z3905 u27 27)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z3999 u26 26),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1058,(R u57 Z2080 57),(R u57 Z3011 57)⟩,⟨⟨Z494,Z4074,Z494,Z494⟩,Z1212,(R Z2299 u173 173),Z3322⟩,⟨(R u7 Z707 7),(R Z1579 u27 27),Z2444,Z3632⟩,⟨(R u65 Z843 65),Z1870,(R u50 Z2758 50),Z3926⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4018 u26 26),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1121,(R (R Z2168 u105 105) u122 122),(R u30 Z3168 30)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4109,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u57 Z1254 57),Z2345,Z3386⟩,⟨(R u71 Z749 71),Z1598,(R u121 (R u113 Z2532 113) 121),Z3694⟩,⟨Z901,(R u37 Z1908 37),Z2795,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,Z921,(R u37 Z1913 37),Z2806⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4024 u26 26),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1127 u94 94),(R (R Z2193 u44 44) u171 171),Z3225⟩,⟨⟨Z574,Z4114,Z574,Z574⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2353,Z3422⟩,⟨Z764,(R u30 Z1609 30),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3745⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3969,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z973,(R u101 (R u71 Z1988 71) 101),Z2843⟩,⟨⟨(R u71 Z370 71),(R Z4042 u27 27),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),Z2254,(R u128 Z3294 128)⟩,⟨⟨Z628,Z4136,Z628,Z628⟩,(R (R Z1494 u89 89) u94 94),Z2375,Z3496⟩,⟨Z785,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2678,Z3868⟩⟩,⟨⟨⟨Z184,Z3987,Z184,Z184⟩,Z1030,Z2050,(R u57 Z2919 57)⟩,⟨⟨Z455,Z4061,Z455,Z455⟩,Z1197,Z2271,(R u128 Z3310 128)⟩,⟨⟨Z685,Z4159,Z685,Z685⟩,(R u30 (R Z1526 u26 26) 30),Z2415,Z3599⟩,⟨Z807,Z1831,(R (R Z2722 u49 49) u181 181),Z3910⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4005,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u30 Z1081 30),Z2126,(R u57 Z3106 57)⟩,⟨⟨(R Z519 u27 27),Z4085,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1221,Z2329,Z3328⟩,⟨(R u7 Z720 7),Z1584,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3647⟩,⟨Z864,(R u37 Z1880 37),Z2767,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3956,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z943 u27 27),(R u101 Z1934 101),Z2811⟩,⟨⟨(R u7 Z339 7),(R Z4029 u26 26),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2205,Z3231⟩,⟨⟨Z594,Z4119,Z594,Z594⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2359,Z3430⟩,⟨Z770,(R u37 (R u1 Z1666 1) 37),Z2594,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3973,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2011,Z2862⟩,⟨⟨(R u1 Z395 1),(R Z4047 u27 27),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u71 Z1175 71),Z2258,(R u128 Z3298 128)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4140,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2385,Z3506⟩,⟨Z791,Z1773,Z2682,Z3898⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3991,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1044 u5 5),Z2056,(R u57 Z2925 57)⟩,⟨⟨Z478,Z4065,Z478,Z478⟩,Z1201,(R u37 Z2278 37),(R u128 Z3314 128)⟩,⟨⟨(R Z699 u94 94),Z4163,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1557,Z2430,Z3604⟩,⟨(R u1 Z814 1),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u113 (R u101 Z2738 101) 113),Z3919⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4010,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u30 Z1094 30),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨⟨Z538,Z4095,Z538,Z538⟩,Z1225,Z2335,Z3359⟩,⟨(R u71 Z736 71),Z1589,(R u128 Z2473 128),Z3665⟩,⟨(R u50 Z877 50),(R u101 Z1891 101),(R u50 Z2772 50),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3960,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,(R u101 Z1939 101),Z2821⟩,⟨⟨(R u7 Z343 7),(R Z4033 u26 26),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1145 7),(R (R Z2219 u105 105) u123 123),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R Z598 u92 92),Z4127,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1393 u89 89) u123 123),Z2367,Z3446⟩,⟨Z774,(R u50 Z1724 50),(R (R (R Z2618 u49 49) u52 52) u179 179),Z3816⟩⟩,⟨⟨⟨Z155,Z3978,Z155,Z155⟩,(R Z1018 u92 92),Z2026,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z402 1),Z4051,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1184,Z2262,(R u128 Z3302 128)⟩,⟨⟨(R u30 Z664 30),Z4145,(R u30 Z664 30),(R u30 Z664 30)⟩,(R u30 Z1509 30),Z2392,Z3524⟩,⟨Z797,Z1799,Z2692,Z3902⟩⟩,⟨⟨⟨Z267,Z3996,Z267,Z267⟩,Z1051,(R u57 Z2070 57),(R u57 Z3001 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4070,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1206,(R u37 Z2287 37),Z3318⟩,⟨⟨(R Z703 u94 94),Z4167,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1569,Z2435,Z3611⟩,⟨(R u1 Z825 1),Z1867,(R u50 Z2754 50),Z3923⟩⟩,⟨⟨⟨(R u7 Z312 7),Z4015,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1112,(R Z2165 u105 105),(R u57 Z3124 57)⟩,⟨⟨Z546,Z4105,Z546,Z546⟩,Z1233,Z2342,Z3382⟩,⟨(R u71 Z745 71),Z1594,Z2483,Z3689⟩,⟨Z891,Z1905,Z2788,(R Z3942 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,(R u37 (R u7 Z1962 7) 37),Z2832⟩,⟨⟨(R u71 Z362 71),(R Z4038 u27 27),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1151 u151 151),Z2250,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z618,Z4131,Z618,Z618⟩,(R u30 Z1450 30),Z2371,Z3473⟩,⟨Z778,Z1730,(R u113 Z2633 113),Z3824⟩⟩,⟨⟨⟨Z160,(R Z3982 u27 27),Z160,Z160⟩,(R Z1022 u92 92),Z2030,(R u128 Z2894 128)⟩,⟨⟨Z444,Z4056,Z444,Z444⟩,Z1193,Z2266,(R u128 Z3306 128)⟩,⟨⟨Z679,Z4150,Z679,Z679⟩,(R u30 Z1516 30),Z2404,Z3550⟩,⟨Z801,Z1818,(R Z2697 u114 114),(R Z3906 u27 27)⟩⟩,⟨⟨⟨Z287,(R Z4000 u27 27),Z287,Z287⟩,Z1060,Z2086,(R u57 Z3013 57)⟩,⟨⟨Z497,Z4075,Z497,Z497⟩,Z1213,(R u101 Z2304 101),Z3323⟩,⟨(R u7 Z710 7),Z1580,Z2450,Z3633⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1873 37),(R u50 Z2760 50),Z3930⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4019 u26 26),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1123 u94 94),Z2170,(R u30 Z3178 30)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4110,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R (R Z1256 u26 26) u27 27),Z2346,Z3388⟩,⟨(R u71 Z751 71),Z1603,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3696⟩,⟨(R (R Z913 u66 66) u114 114),(R u37 Z1909 37),Z2799,Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294949 ok2294949)
