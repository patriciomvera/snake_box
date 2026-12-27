import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 57349) (lf 57349)) (lf 59926672416781) (lf 101553901350691461298487312) (lf 110621361574202983892762670)) (node (node (lf 5435957257) (lf 105563585773596) (lf 5435957257) (lf 5435957257)) (lf 12282282134) (lf 1008925627905638600) (lf 16980484317)) (node (node (lf 119307280507017) (lf 116561118134336) (lf 119307280507017) (lf 119307280507017)) (lf 9371806279240076607646) (lf 123710025195735) (lf 3391773)) (node (node (lf 53328528793625) (lf 139652339056726) (lf 53328528793625) (lf 53328528793625)) (lf 114912455598217) (lf 131407143526567) (lf 3473749))) (node (node (node (lf 73735) (lf 12214919222) (lf 73735) (lf 73735)) (lf 12819243183) (lf 6107619411) (lf 62129722499121)) (node (node (lf 1812127763) (lf 12885426220) (lf 1812127763) (lf 1812127763)) (lf 11585104749883086422042) (lf 14967070931) (lf 140203706269886)) (node (node (lf 120407194820755) (lf 15033983072) (lf 120407194820755) (lf 120407194820755)) (lf 811075) (lf 12986944728738600452128) (lf 3178801)) (node (lf 123705863954585) (lf 876635) (lf 62129454227529) (lf 3375457))) (node (node (node (lf 110511187435657) (lf 15033491552) (lf 110511187435657) (lf 110511187435657)) (lf 62126769446929) (lf 12544200348022960848916) (lf 1007715)) (node (node (lf 30238247673875) (lf 12214362166) (lf 30238247673875) (lf 30238247673875)) (lf 69823350956091) (lf 123709890978005) (lf 3490053)) (node (node (lf 10478164982626875817996) (lf 13422592072) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 97926090784102505085681668) (lf 1013431976714698912) (lf 3440961)) (node (lf 6644097059) (lf 6241755205) (lf 15906726059) (lf 3457383))) (node (node (node (lf 647215) (lf 10201096216) (lf 647215) (lf 647215)) (lf 1499191) (lf 119311441649815) (lf 2056315)) (node (node (lf 118209782145171) (lf 109963645616186) (lf 118209782145171) (lf 118209782145171)) (lf 140200686117051) (lf 8265136760400524181660) (lf 3490065)) (node (node (lf 10805829787) (lf 2064463) (lf 10805829787) (lf 10805829787)) (lf 44535120453701) (lf 13134568226422340206660) (lf 3162443)) (node (lf 1908903) (lf 778319) (lf 139104396091597) (lf 3482023)))) (node (node (node (node (lf 286727) (lf 3408255) (lf 286727) (lf 286727)) (lf 1351139264859291660) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 82209907429036952849055752) (lf 10469629980) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362543159) (lf 1794139) (lf 69827243663423)) (node (node (lf 118757524684936) (lf 126456722931776) (lf 118757524684936) (lf 118757524684936)) (lf 11806208975238511067168) (lf 123710025162911) (lf 3277089)) (node (node (lf 53328528777241) (lf 16913268832) (lf 53328528777241) (lf 53328528777241)) (lf 8560262142083443769540) (lf 1071984270166999206) (lf 3408215))) (node (node (node (lf 1122439) (lf 12886007872) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 14698586323) (lf 13577312605488242360368)) (node (node (lf 14161207443) (lf 647212) (lf 14161207443) (lf 14161207443)) (lf 1581243) (lf 16846119067) (lf 3195139)) (node (node (lf 981886983818403986) (lf 15436636262) (lf 981886983818403986) (lf 981886983818403986)) (lf 1859779) (lf 123710025212113) (lf 3408183)) (node (lf 123705863938201) (lf 1794253) (lf 16175145191) (lf 3514795))) (node (node (node (lf 24740957921293) (lf 15436144742) (lf 24740957921293) (lf 24740957921293)) (lf 16174686383) (lf 120960776315090) (lf 811059)) (node (node (lf 47832447000599) (lf 13893025846) (lf 47832447000599) (lf 47832447000599)) (lf 69823350956079) (lf 121510733455517) (lf 3383707)) (node (node (lf 14832345243) (lf 139651399532616) (lf 14832345243) (lf 14832345243)) (lf 116561655931074) (lf 6913040483) (lf 3178821)) (node (lf 1368103) (lf 14027432133) (lf 15772442795) (lf 3457387))) (node (node (node (lf 1433745) (lf 13892780056) (lf 1433745) (lf 1433745)) (lf 31339772698647) (lf 999917878962077846) (lf 8255266875)) (node (node (lf 7896026205551489900678) (lf 117660227125306) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 140200686117039) (lf 53332690034775) (lf 3326229)) (node (node (lf 10671579287) (lf 117661971955796) (lf 10671579287) (lf 10671579287)) (lf 57729796874249) (lf 57731273482311) (lf 3342667)) (node (lf 127555161342088) (lf 1827023) (lf 138554573168844) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 132505178546321) (lf 140203773485231)) (node (node (lf 11879587985) (lf 123155772080156) (lf 11879587985) (lf 11879587985)) (lf 1531963) (lf 6241869851) (lf 1720444884831944766)) (node (node (lf 32437673631771) (lf 13422362691) (lf 32437673631771) (lf 32437673631771)) (lf 11806208975238511067168) (lf 8265145767599913156766) (lf 3522851)) (node (node (lf 35736342700049) (lf 2064484) (lf 35736342700049) (lf 35736342700049)) (lf 8560262142083443769480) (lf 1908841) (lf 3359067))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 14698569875) (lf 132507192074417)) (node (node (lf 46731190509587) (lf 15033172012) (lf 46731190509587) (lf 46731190509587)) (lf 2072769) (lf 53332555816989) (lf 3260675)) (node (node (lf 51129505521691) (lf 2064579) (lf 51129505521691) (lf 51129505521691)) (lf 42336097181701) (lf 123710025113761) (lf 3309881)) (node (lf 123708011454617) (lf 1794243) (lf 7449976939) (lf 3391845))) (node (node (node (lf 112710479126669) (lf 2064519) (lf 112710479126669) (lf 112710479126669)) (lf 16174686353) (lf 1761367) (lf 2056403)) (node (node (lf 84023517438318590189256710) (lf 12214632502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 69823216705591) (lf 123709890928797) (lf 3326217)) (node (node (lf 2214846491) (lf 15033172047) (lf 2214846491) (lf 2214846491)) (lf 98530627489893313900199942) (lf 6913024035) (lf 3227975)) (node (lf 10847144907794593103878) (lf 15906480325) (lf 62129722712109) (lf 3244399))) (node (node (node (lf 1695903) (lf 10201366552) (lf 1695903) (lf 1695903)) (lf 11437260579666835947542) (lf 119311441764505) (lf 16980599003)) (node (node (lf 13745439023113) (lf 131953878499386) (lf 13745439023113) (lf 13745439023113)) (lf 140200551866543) (lf 53332690001951) (lf 3293463)) (node (node (lf 14966579351) (lf 131955623329876) (lf 14966579351) (lf 14966579351)) (lf 12101532530700077006856) (lf 61029808365607) (lf 3211601)) (node (lf 58827831861283) (lf 62128917192781) (lf 69826572574823) (lf 3375481)))) (node (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (lf 4228243495) (lf 1728595) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 16912711708) (lf 1204243) (lf 1204243)) (lf 11584834533905444192282) (lf 6107586587) (lf 140203773386943)) (node (node (lf 10404368998033204142098) (lf 14228676692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115624206496) (lf 53332690051105) (lf 3326247)) (node (node (lf 87046200935750735069642768) (lf 139653412798566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 745549) (lf 7584161895) (lf 3211615))) (node (node (node (lf 40133852274697) (lf 14228185172) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446959) (lf 51132995510293) (lf 8892402629997261095088)) (node (node (lf 46731190509573) (lf 2064428) (lf 46731190509573) (lf 46731190509573)) (lf 1564735) (lf 53332555702301) (lf 3326211)) (node (node (lf 51129505521685) (lf 13893173320) (lf 51129505521685) (lf 51129505521685)) (lf 55531042086981) (lf 123709622460577) (lf 3522875)) (node (lf 8265006124671624773776) (lf 1679437) (lf 109412288176133265261609002) (lf 3539301))) (node (node (node (lf 385041) (lf 10200907800) (lf 385041) (lf 385041)) (lf 3691405347) (lf 1540278906820018198) (lf 25233784888)) (node (node (lf 100615985504407) (lf 139650191573046) (lf 100615985504407) (lf 100615985504407)) (lf 69823216672799) (lf 139103053717709) (lf 3244303)) (node (node (lf 6375596059) (lf 15435874383) (lf 6375596059) (lf 6375596059)) (lf 7896134315035445444742) (lf 128658297348290) (lf 3375433)) (node (lf 127005875364007) (lf 15906480269) (lf 62129722466349) (lf 3375473))) (node (node (node (lf 1140957193) (lf 139648178307096) (lf 1140957193) (lf 1140957193)) (lf 105015642742935) (lf 123709622493385) (lf 17114816699)) (node (node (lf 10330428896601853558792) (lf 13087801408) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 7084410014100092207262) (lf 69825364418591) (lf 3473689)) (node (node (lf 18144022470681) (lf 14362116182) (lf 18144022470681) (lf 18144022470681)) (lf 114912455614601) (lf 13208337187768711561254) (lf 3342675)) (node (lf 15704899755) (lf 62127843385361) (lf 69826438324271) (lf 3473785))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (lf 1351106279510458380) (lf 101553901350691461298454544) (lf 132507192090855)) (node (node (lf 3288604689) (lf 10469531676) (lf 3288604689) (lf 3288604689)) (lf 104465886920854) (lf 1008925627905638552) (lf 139105000063196)) (node (node (lf 119307817394313) (lf 117660629778496) (lf 119307817394313) (lf 119307817394313)) (lf 1581121) (lf 140202833862875) (lf 3440925)) (node (node (lf 53330676293663) (lf 15033204832) (lf 53330676293663) (lf 53330676293663)) (lf 128107668906181) (lf 127008828350631) (lf 3490133))) (node (node (node (lf 188423) (lf 12482723847) (lf 188423) (lf 188423)) (lf 16040468655) (lf 5839151123) (lf 13577312605488510992464)) (node (node (lf 3422740499) (lf 548908) (lf 3422740499) (lf 3422740499)) (lf 12819325099) (lf 16846151899) (lf 1148555359906676926)) (node (node (lf 837756402579759250) (lf 819267) (lf 837756402579759250) (lf 837756402579759250)) (lf 1614019) (lf 1585320401457250336) (lf 3260721)) (node (lf 123708011454623) (lf 12175328519692063703106) (lf 7047258185) (lf 3408225))) (node (node (node (lf 13490069641) (lf 819207) (lf 13490069641) (lf 13490069641)) (lf 11215908654132681342992) (lf 1531274456545656852) (lf 1007699)) (node (node (lf 47830433718291) (lf 13087719478) (lf 47830433718291) (lf 47830433718291)) (lf 35738356211759) (lf 139103322218715) (lf 3514795)) (node (node (lf 10478164982626875768844) (lf 126457259802696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 97926681079912863791333380) (lf 1013431976446263456) (lf 3506497)) (node (lf 3422904355) (lf 7315497029) (lf 16040943843) (lf 3506535))) (node (node (node (lf 9961593105864873607174) (lf 13087473688) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 31339772796951) (lf 999917878962176198) (lf 8523833451)) (node (node (lf 118209782210711) (lf 12482895930) (lf 118209782210711) (lf 118209782210711)) (lf 106115691372719) (lf 9298167940976811278492) (lf 3522835)) (node (node (lf 10805829783) (lf 2064591) (lf 10805829783) (lf 10805829783)) (lf 57729259987013) (lf 1603338648727339076) (lf 3195211)) (node (lf 1450121) (lf 909391) (lf 138554573168874) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (lf 1351139265060642828) (lf 123709085556881) (lf 132507192058031)) (node (node (lf 11879456909) (lf 13892812828) (lf 11879456909) (lf 11879456909)) (lf 3825655833) (lf 6376104027) (lf 69826438225983)) (node (node (lf 972865490711134344) (lf 131954281152576) (lf 972865490711134344) (lf 972865490711134344)) (lf 1441187619047669808) (lf 140202833862815) (lf 3359011)) (node (node (lf 35736342732817) (lf 139653010145376) (lf 35736342732817) (lf 35736342732817)) (lf 7969930299079227113608) (lf 1044962122311188646) (lf 3424599))) (node (node (node (lf 1237127) (lf 1105987) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 14295916691) (lf 13577312604388730732592)) (node (node (lf 115459056910483) (lf 1695788) (lf 115459056910483) (lf 115459056910483)) (lf 1532061) (lf 9224371956933029675162) (lf 3219847)) (node (node (lf 981886983952621714) (lf 16107044931) (lf 981886983952621714) (lf 981886983952621714)) (lf 1613893) (lf 123710025212065) (lf 3424567)) (node (lf 123705863938193) (lf 1925325) (lf 15638257865) (lf 3539297))) (node (node (node (lf 24740957888517) (lf 16107044871) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607919) (lf 118761551708356) (lf 679987)) (node (node (lf 47832446984211) (lf 116560447045686) (lf 47832446984211) (lf 47832446984211)) (lf 69823350956063) (lf 139103053766813) (lf 3178761)) (node (node (lf 14832378013) (lf 14227767375) (lf 14832378013) (lf 14832378013)) (lf 116561924366530) (lf 7181475939) (lf 3195205)) (node (lf 56628540137507) (lf 14832771277) (lf 9224444023324234498218) (lf 3178861))) (node (node (node (lf 1302663) (lf 116558433779736) (lf 1302663) (lf 1302663)) (lf 30239992635415) (lf 999917328870719638) (lf 8255135803)) (node (node (lf 7896026205551422750854) (lf 123157785346106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 140200686117023) (lf 69825498701915) (lf 3211543)) (node (node (lf 12819095707) (lf 123159530176596) (lf 12819095707) (lf 12819095707)) (lf 12101532530700077023300) (lf 57731273482279) (lf 3440973)) (node (lf 32438747504683) (lf 1958095) (lf 1957999) (lf 3506547)))) (node (node (node (node (lf 13020315782) (lf 10200743943) (lf 13020315782) (lf 13020315782)) (lf 4228259887) (lf 132506252353681) (lf 140203773452463)) (node (node (lf 14027071633) (lf 10469802012) (lf 14027071633) (lf 14027071633)) (lf 34638576115739) (lf 6376087635) (lf 1720444884026638398)) (node (node (lf 32437539397651) (lf 13423370312) (lf 32437539397651) (lf 32437539397651)) (lf 1441187618644951072) (lf 9371954918371161129118) (lf 3211559)) (node (node (lf 53328528744465) (lf 17046683748) (lf 53328528744465) (lf 53328528744465)) (lf 8560262142083443753096) (lf 62129454243941) (lf 3178845))) (node (node (node (lf 13745036271621) (lf 1105999) (lf 13745036271621) (lf 13745036271621)) (lf 1450033) (lf 8043744303020015894674) (lf 132507057660081)) (node (node (lf 15944596496389) (lf 819244) (lf 15944596496389) (lf 15944596496389)) (lf 16980123805) (lf 51133398294557) (lf 3285391)) (node (node (lf 15944730714125) (lf 17046683715) (lf 15944730714125) (lf 15944730714125)) (lf 55531042054213) (lf 123709890961617) (lf 3359035)) (node (lf 123708011454609) (lf 1925315) (lf 7315742763) (lf 3424613))) (node (node (node (lf 10470162573) (lf 17046683655) (lf 10470162573) (lf 10470162573)) (lf 132504104607889) (lf 52232641372183) (lf 1859795)) (node (node (lf 87421443301523) (lf 126456051843126) (lf 87421443301523) (lf 87421443301523)) (lf 69823216705583) (lf 139103322218701) (lf 3178765)) (node (node (lf 2214846487) (lf 15034081376) (lf 2214846487) (lf 2214846487)) (lf 98531217785703672605851654) (lf 7181459491) (lf 3260743)) (node (lf 12282355879) (lf 13758931085) (lf 59930565189677) (lf 3285391))) (node (node (node (lf 1695919) (lf 126454038577176) (lf 1695919) (lf 1695919)) (lf 11437233557518980268054) (lf 123709622509769) (lf 16980598971)) (node (node (lf 18143619768329) (lf 16912957498) (lf 18143619768329) (lf 18143619768329)) (lf 140200551866527) (lf 69825498701855) (lf 3375385)) (node (node (lf 14966841503) (lf 16913170516) (lf 14966841503) (lf 14966841503)) (lf 114912455614661) (lf 61029808136231) (lf 3342673)) (node (lf 10994736874783114616866) (lf 53331750395921) (lf 62129856897071) (lf 3408249)))) (node (node (node (node (lf 4630683653) (lf 360455) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 5839167571) (lf 1974385)) (node (node (lf 1543675923) (lf 139648446742556) (lf 1543675923) (lf 1543675923)) (lf 11585104751532957909034) (lf 104576584825608357357961242) (lf 140204511707358)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 565315) (lf 1585320401457348688) (lf 3195179)) (node (node (lf 88521357631641) (lf 16913399920) (lf 88521357631641) (lf 88521357631641)) (lf 745551) (lf 62129454243913) (lf 3277151))) (node (node (node (lf 9739988966106397196292) (lf 14362001415) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416605713) (lf 1531274456545771588) (lf 1085498367919390896)) (node (node (lf 10182728842672787832836) (lf 17046683692) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35738356244535) (lf 51132995575837) (lf 3350935)) (node (node (lf 51129237020685) (lf 116561655005256) (lf 51129237020685) (lf 51129237020685)) (lf 46734412128261) (lf 1013431976714764496) (lf 3350935)) (node (lf 8265006124671624741008) (lf 5436448837) (lf 16040960235) (lf 3359079))) (node (node (node (lf 647185) (lf 100065759117336) (lf 647185) (lf 647185)) (lf 3691405331) (lf 1540282755446259734) (lf 3080248)) (node (node (lf 118208171548823) (lf 105565599039546) (lf 118208171548823) (lf 118208171548823)) (lf 106115691405495) (lf 121510330736797) (lf 3260687)) (node (node (lf 4228112407) (lf 15436734566) (lf 4228112407) (lf 4228112407)) (lf 8486430125394151096454) (lf 57731139264581) (lf 3408201)) (node (lf 1035927981531652230) (lf 8707854109071898083468) (lf 59930162339885) (lf 3408241))) (node (node (node (lf 2214731789) (lf 10469343260) (lf 2214731789) (lf 2214731789)) (lf 104465886920854) (lf 123709622493337) (lf 16846250171)) (node (node (lf 10330428900450345598984) (lf 109964048269376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 9371810785588751548590) (lf 105784551419033653416149022) (lf 3490073)) (node (node (lf 35736342749213) (lf 126458199326806) (lf 35736342749213) (lf 35736342749213)) (lf 128107668906183) (lf 13208364209916567142438) (lf 3375445)) (node (lf 15704998059) (lf 62128917192721) (lf 69826438291503) (lf 3506553))))) (node (node (node (node (node (lf 286725) (lf 3359103) (lf 286725) (lf 286725)) (lf 1351139265060642858) (lf 123709085556937) (lf 140203907735787)) (node (node (lf 5436088337) (lf 13087506460) (lf 5436088337) (lf 5436088337)) (lf 104465886920854) (lf 977398781112287384) (lf 2089087)) (node (node (lf 87971199107208) (lf 123158187999296) (lf 87971199107208) (lf 87971199107208)) (lf 35738356228145) (lf 123710025195679) (lf 3522845)) (node (node (lf 18143888220177) (lf 126458870415456) (lf 18143888220177) (lf 18143888220177)) (lf 119310502109321) (lf 131407143297191) (lf 3539285))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (lf 11745452199) (lf 102157552558725185994768402) (lf 13577312605488510992432)) (node (node (lf 82814444134824463330082835) (lf 1597484) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819325083) (lf 14967070875) (lf 3162371)) (node (node (lf 981871590655615122) (lf 1597540) (lf 981871590655615122) (lf 981871590655615122)) (lf 1630403) (lf 1585320401323032608) (lf 3326257)) (node (lf 88521223381137) (lf 1695949) (lf 7584161865) (lf 3440993))) (node (node (node (lf 13490135177) (lf 1106020) (lf 13490135177) (lf 13490135177)) (lf 11216124826914795126800) (lf 121510599237843) (lf 1007667)) (node (node (lf 30238650343447) (lf 109963377180726) (lf 30238650343447) (lf 30238650343447)) (lf 35738356211743) (lf 123709890977949) (lf 3522821)) (node (node (lf 10805813403) (lf 131954818023496) (lf 10805813403) (lf 10805813403)) (lf 117111747322053) (lf 1013430876934635680) (lf 3522881)) (node (lf 6644129827) (lf 7315628109) (lf 16846282987) (lf 3539303))) (node (node (node (lf 1187975) (lf 109961363914776) (lf 1187975) (lf 1187975)) (lf 34638441930791) (lf 999917878962176150) (lf 8523833435)) (node (node (lf 6715326495144419672198) (lf 13893058618) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115691372703) (lf 9298154428528259072156) (lf 3195157)) (node (node (lf 12819112095) (lf 17046683727) (lf 12819112095) (lf 12819112095)) (lf 40136939708425) (lf 1603340847951945796) (lf 3244363)) (node (lf 1908913) (lf 1712335) (lf 131957302051020) (lf 3359091)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473791) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433647) (lf 132506252353737) (lf 140203907735727)) (node (node (lf 10805715081) (lf 116558702215196) (lf 10805715081) (lf 10805715081)) (lf 4362543129) (lf 6241869907) (lf 1720444884832075870)) (node (node (lf 118757994471560) (lf 16913006656) (lf 118757994471560) (lf 118757994471560)) (lf 1441187619047669792) (lf 140202699612375) (lf 3391779)) (node (node (lf 53328528777233) (lf 15435874404) (lf 53328528777233) (lf 53328528777233)) (lf 8560226109437932765320) (lf 1071984270166769830) (lf 3490135))) (node (node (node (lf 1368199) (lf 1597575) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 14698602707) (lf 132507192107241)) (node (node (lf 15944596496403) (lf 14227767340) (lf 15944596496403) (lf 15944596496403)) (lf 2072763) (lf 1810525) (lf 3227907)) (node (node (lf 1286173) (lf 16107724912) (lf 1286173) (lf 1286173)) (lf 46734412161093) (lf 123710025179345) (lf 3506487)) (node (lf 106113677861009) (lf 1794255) (lf 16175145161) (lf 3195235))) (node (node (node (lf 42334217805837) (lf 16107233392) (lf 42334217805837) (lf 42334217805837)) (lf 12953460881) (lf 120960574963908) (lf 1666398938913718322)) (node (node (lf 47832447049751) (lf 117659958689846) (lf 47832447049751) (lf 47832447049751)) (lf 34638576148527) (lf 123709890928845) (lf 3211529)) (node (node (lf 990879889489084556) (lf 14228774996) (lf 990879889489084556) (lf 990879889489084556)) (lf 1630279) (lf 6778806307) (lf 3227973)) (node (lf 56628540203047) (lf 15906513101) (lf 1941613) (lf 3162479))) (node (node (node (lf 1433735) (lf 117657945423896) (lf 1433735) (lf 1433735)) (lf 34638307581975) (lf 123709622509781) (lf 17114833147)) (node (node (lf 1253401) (lf 12483067962) (lf 1253401) (lf 1253401)) (lf 105015911309487) (lf 53332690034719) (lf 3227927)) (node (node (lf 14966579355) (lf 14227898452) (lf 14966579355) (lf 14966579355)) (lf 12101532526851584983048) (lf 61029942616135) (lf 3457357)) (node (lf 32438613270563) (lf 1712209) (lf 62129856929895) (lf 3539315)))) (node (node (node (node (lf 872488965) (lf 10201653272) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 8265082710607389065360) (lf 8855513644349823500462)) (node (node (lf 14027202705) (lf 126454307012636) (lf 14027202705) (lf 14027202705)) (lf 34638576050203) (lf 8255168603) (lf 14093884496544365527102)) (node (node (lf 50031738724379) (lf 1597519) (lf 50031738724379) (lf 50031738724379)) (lf 12953575601) (lf 9371950412022486253726) (lf 3227943)) (node (node (lf 53330676293657) (lf 131956831289446) (lf 53330676293657) (lf 53330676293657)) (lf 647245) (lf 7047274597) (lf 3195229))) (node (node (node (lf 40133315338245) (lf 1695879) (lf 40133315338245) (lf 40133315338245)) (lf 35737416622125) (lf 1744981) (lf 1085498367919587536)) (node (node (lf 46731190542357) (lf 15435874348) (lf 46731190542357) (lf 46731190542357)) (lf 2072733) (lf 53332555767885) (lf 3293443)) (node (node (lf 51129237069845) (lf 17047249022) (lf 51129237069845) (lf 51129237069845)) (lf 46734143692805) (lf 123709890961569) (lf 3391803)) (node (lf 7084274890716363292816) (lf 1925339) (lf 7449960547) (lf 3457381))) (node (node (node (lf 13691486349) (lf 17046757502) (lf 13691486349) (lf 13691486349)) (lf 1080969475564880016) (lf 1540282755446358086) (lf 16779067602)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (lf 69823216705567) (lf 123709890863261) (lf 3162383)) (node (node (lf 4228128799) (lf 819279) (lf 4228128799) (lf 4228128799)) (lf 98531217821735768159698950) (lf 106993846205060452603936802) (lf 3293511)) (node (lf 15503581351) (lf 15906611405) (lf 62129722662989) (lf 3309935))) (node (node (node (lf 927837191354318982) (lf 131951596797976) (lf 927837191354318982) (lf 927837191354318982)) (lf 11437260579666835849238) (lf 123709622509721) (lf 17114816747)) (node (node (lf 10330320810210796666888) (lf 139650460008506) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 140200551833775) (lf 69825364451415) (lf 3408153)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 119310502125765) (lf 13208364209916567371846) (lf 3227987)) (node (lf 10994736881380318601250) (lf 62128917192777) (lf 69826572574767) (lf 3424633)))) (node (node (node (node (lf 9592613174099549683717) (lf 1105964) (lf 9592613174099549683717) (lf 9592613174099549683717)) (lf 7449600047) (lf 6107603027) (lf 62129856946257)) (node (node (lf 1812111379) (lf 12214255660) (lf 1812111379) (lf 1812111379)) (lf 11585104751532957909018) (lf 14967087323) (lf 140204511707326)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 581699) (lf 12986944728738600452128) (lf 3440941)) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (lf 876623) (lf 7047274569) (lf 3318163))) (node (node (node (lf 9740205138888510980100) (lf 14362402902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 62126769446957) (lf 1531274456545771540) (lf 1085498367650955440)) (node (node (lf 10182981044251920580612) (lf 102266795671606) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 35738356244527) (lf 12839366271999406604316) (lf 3416479)) (node (node (lf 10477894764999764770828) (lf 117661166649416) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 55530505150469) (lf 8302034753247350751392) (lf 3375425)) (node (lf 2886000675) (lf 6241787981) (lf 15906726115) (lf 3408231))) (node (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (lf 3959840803) (lf 122610110881991) (lf 25233784888)) (node (node (lf 118209782161559) (lf 12482797626) (lf 118209782161559) (lf 118209782161559)) (lf 106115691405487) (lf 139103053717661) (lf 3293455)) (node (node (lf 6375596055) (lf 16107044943) (lf 6375596055) (lf 6375596055)) (lf 8486466157489704943750) (lf 13134568226422340206660) (lf 3457353)) (node (lf 1450151) (lf 663631) (lf 13429720636300764741676) (lf 3441009))) (node (node (node (lf 2214731785) (lf 100066027552796) (lf 2214731785) (lf 2214731785)) (lf 12752183462) (lf 119311307448473) (lf 16846119099)) (node (node (lf 10330428900450345582600) (lf 12885549120) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 9371810785588751548574) (lf 105785658228184424664121374) (lf 3522841)) (node (node (lf 53328528793629) (lf 131955757547606) (lf 53328528793629) (lf 53328528793629)) (lf 119310502125705) (lf 13208364209366475784230) (lf 3391829)) (node (lf 26941055131661) (lf 101553310987325458780586000) (lf 110620845065368920025317422) (lf 3539321))))) (node (node (node (node (node (lf 548869) (lf 3383707) (lf 548869) (lf 548869)) (lf 11068532859376786292748) (lf 132505178579145) (lf 132507192090799)) (node (node (lf 5436219409) (lf 109961632350236) (lf 5436219409) (lf 5436219409)) (lf 35737953558553) (lf 1008925627905540248) (lf 69827243663455)) (node (node (lf 118757994471574) (lf 12885721152) (lf 118757994471574) (lf 118757994471574)) (lf 35738356162593) (lf 140202833862871) (lf 3178785)) (node (node (lf 35736342732825) (lf 131956428636256) (lf 35736342732825) (lf 35736342732825)) (lf 119311039013001) (lf 1071984270166999238) (lf 3359063))) (node (node (node (lf 581639) (lf 12885426183) (lf 581639) (lf 581639)) (lf 12819226795) (lf 14430150867) (lf 111225344864161882050265136)) (node (node (lf 10403111059) (lf 13422362668) (lf 10403111059) (lf 10403111059)) (lf 1126004372998013082) (lf 14698569883) (lf 3187075)) (node (node (lf 981886983952629915) (lf 15435874371) (lf 981886983952629915) (lf 981886983952629915)) (lf 1728707) (lf 123710025212121) (lf 3359031)) (node (lf 106113677893785) (lf 1679555) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 900803498022609030) (lf 15435874311) (lf 900803498022609030) (lf 900803498022609030)) (lf 12953460911) (lf 990910679573217476) (lf 811091)) (node (node (lf 47830836387863) (lf 12214460470) (lf 47830836387863) (lf 47830836387863)) (lf 69823350956087) (lf 139103053766869) (lf 3547567)) (node (node (lf 10537361549) (lf 16913072200) (lf 10537361549) (lf 10537361549)) (lf 112163609419970) (lf 1859683) (lf 3547567)) (node (lf 10699552943005631823907) (lf 100344827939109294114897932) (lf 16040943787) (lf 3359083))) (node (node (node (lf 1302673) (lf 10201194520) (lf 1302673) (lf 1302673)) (lf 34638441930775) (lf 972895731106496662) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 116560715481146) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 140200686117047) (lf 1826911) (lf 3227925)) (node (node (lf 14966595743) (lf 17047347326) (lf 14966595743) (lf 14966595743)) (lf 44535120437257) (lf 1892455) (lf 3260747)) (node (lf 1908873) (lf 1695943) (lf 138554371817676) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3506559) (lf 1204359) (lf 1204359)) (lf 3288719403) (lf 123709085524113) (lf 140203773485287)) (node (node (lf 14026940553) (lf 117658213859356) (lf 14026940553) (lf 14026940553)) (lf 1405158271937331224) (lf 8255152219) (lf 1720444884832075838)) (node (node (lf 1269787) (lf 139650862661696) (lf 1269787) (lf 1269787)) (lf 1441187619047604256) (lf 140202699612319) (lf 3457315)) (node (node (lf 53330676293661) (lf 16107044964) (lf 53330676293661) (lf 53330676293661)) (lf 8560262138234951729288) (lf 1071983720075411622) (lf 3539287))) (node (node (node (lf 1630343) (lf 13422362631) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 14430134419) (lf 132507192107217)) (node (node (lf 46730922074131) (lf 14362001452) (lf 46730922074131) (lf 46730922074131)) (lf 1581213) (lf 53332555817045) (lf 3252619)) (node (node (lf 18143888236565) (lf 2064451) (lf 18143888236565) (lf 18143888236565)) (lf 55530505183301) (lf 123710025179297) (lf 3522871)) (node (lf 123705863905425) (lf 1925327) (lf 1925227) (lf 3375461))) (node (node (node (lf 9887797112474236461060) (lf 2064391) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16174817457) (lf 120960776315076) (lf 2056419)) (node (node (lf 84022336846697872777953286) (lf 123157516910646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 34638576148511) (lf 139103322218709) (lf 3227913)) (node (node (lf 1302559) (lf 14362001487) (lf 1302559) (lf 1302559)) (lf 56630687899719) (lf 7181492323) (lf 3211591)) (node (lf 10846928735012479320070) (lf 14832738501) (lf 62129722712165) (lf 3211631))) (node (node (node (lf 1433759) (lf 123155503644696) (lf 1433759) (lf 1433759)) (lf 11437260579666835947558) (lf 119311441764553) (lf 16980599019)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 140200551866551) (lf 69825498701911) (lf 3277079)) (node (node (lf 12819095703) (lf 126458065109076) (lf 12819095703) (lf 12819095703)) (lf 12101532530700077023240) (lf 61029942616103) (lf 3178833)) (node (lf 58827831877675) (lf 53331750395977) (lf 69826572574827) (lf 3252619)))) (node (node (node (node (lf 1409359877) (lf 10469212167) (lf 1409359877) (lf 1409359877)) (lf 7449468971) (lf 8855378520966094717072) (lf 9372026984762365821102)) (node (node (lf 7674638256168252833928) (lf 131951865233436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 67624193450011) (lf 6376087579) (lf 140204578824415)) (node (node (lf 10404224882845128286226) (lf 14227767363) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12953575585) (lf 1843297) (lf 3309863)) (node (node (lf 53330676293649) (lf 16913317990) (lf 53330676293649) (lf 53330676293649)) (lf 630851) (lf 57731273498697) (lf 3277149))) (node (node (node (lf 40133852209157) (lf 14227767303) (lf 40133852209157) (lf 40133852209157)) (lf 62125695688749) (lf 46734814781461) (lf 1085498367919587504)) (node (node (lf 46730922074117) (lf 16107044908) (lf 46730922074117) (lf 46730922074117)) (lf 138551351525532) (lf 53332555767837) (lf 3318163)) (node (node (lf 18143888187405) (lf 13422420040) (lf 18143888187405) (lf 18143888187405)) (lf 55530236715013) (lf 123709890896033) (lf 3440955)) (node (lf 8264866511433774596240) (lf 1053962173398220994) (lf 7449960491) (lf 3506533))) (node (node (node (lf 253969) (lf 85772107743256) (lf 253969) (lf 253969)) (lf 3959873587) (lf 1540282755446358038) (lf 3080296)) (node (node (lf 118207768879251) (lf 16912924726) (lf 118207768879251) (lf 118207768879251)) (lf 69823216672815) (lf 139103322218653) (lf 3211535)) (node (node (lf 6375612447) (lf 1695844) (lf 6375612447) (lf 6375612447)) (lf 127008023060679) (lf 15772475619) (lf 3342663)) (node (lf 15503646887) (lf 14832738445) (lf 62129722662957) (lf 3342703))) (node (node (node (lf 1187857) (lf 16912678936) (lf 1187857) (lf 1187857)) (lf 11437260579116744491030) (lf 119311441666201) (lf 17114816731)) (node (node (lf 10330428900450345598996) (lf 12885450816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 140200551833759) (lf 52232909938719) (lf 3424537)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 119311039013063) (lf 13208364209916567371814) (lf 3277139)) (node (lf 12483674283) (lf 53331750363153) (lf 69826438324327) (lf 3449251)))) (node (node (node (node (lf 1105927) (lf 12214255623) (lf 1105927) (lf 1105927)) (lf 11879702699) (lf 5704933395) (lf 62129856946225)) (node (node (lf 5570207763) (lf 12482723884) (lf 5570207763) (lf 5570207763)) (lf 11585104751532957843482) (lf 14832853203) (lf 140204511576254)) (node (node (lf 102815008776339) (lf 15033172035) (lf 102815008776339) (lf 102815008776339)) (lf 680003) (lf 1585320401457348640) (lf 3522861)) (node (node (lf 106113677910169) (lf 17047715966) (lf 106113677910169) (lf 106113677910169)) (lf 745539) (lf 7584161893) (lf 3342687))) (node (node (node (lf 10268844169) (lf 15033171975) (lf 10268844169) (lf 10268844169)) (lf 62125695672337) (lf 1531270608053633044) (lf 1085497268139327664)) (node (node (lf 1237015) (lf 105565330604086) (lf 1237015) (lf 1237015)) (lf 35738356244511) (lf 12839352759550854397980) (lf 3449251)) (node (node (lf 10478164982626875818004) (lf 123158724870216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 55531042021381) (lf 1013431976714764448) (lf 3408193)) (node (lf 3422871587) (lf 7315529805) (lf 16846266603) (lf 3424615))) (node (node (node (lf 647199) (lf 105563317338136) (lf 647199) (lf 647199)) (lf 3959840787) (lf 122610110881943) (lf 25233784888)) (node (node (lf 100615985488019) (lf 13087752250) (lf 100615985488019) (lf 100615985488019)) (lf 106115691405471) (lf 139103053652125) (lf 3326223)) (node (node (lf 6375858207) (lf 16107823216) (lf 6375858207) (lf 6375858207)) (lf 1646665) (lf 1603340847951945826) (lf 3490121)) (node (lf 1368201) (lf 647239) (lf 139104396091627) (lf 3457393))) (node (node (node (lf 3288473609) (lf 102265050841116) (lf 3288473609) (lf 3288473609)) (lf 12752183446) (lf 123709622395033) (lf 16980599005)) (node (node (lf 119307817394327) (lf 13893107776) (lf 119307817394327) (lf 119307817394327)) (lf 9371810785588751483038) (lf 105785658223678075989245982) (lf 3195163)) (node (node (lf 35736342749209) (lf 16913186902) (lf 35736342749209) (lf 35736342749209)) (lf 119311039013061) (lf 131407143526599) (lf 3424597)) (node (lf 59926672416811) (lf 101553901283135817486237712) (lf 110621361578709332567638062) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21bc431803510ca0c0c096807f00ee00c4555828910b60954206839315920f3c1a54ac98a7615140b381b484ab0c0c05f8875159209ec0f4822104a92b264348815017e075c0e9887300ea166456288790be218a43ee8ac78d7e1fd432b4ac585ee09fa555caab0ac12b0e1e883cf0d052b063368682957f182434e4abd88fe11dc4b5878312ed2aee4fd83129573152455ac56315672ad43d84919956616442b08303017e00d400c8919005a20c42d5884510922a5c3d886bd0fe6196414089a0956f02fc0188108956702fc040807d006a005c00c8031123220b40178831149220e45418a7508fe210248cc10f017e00d401889191226042452d893b1566229a55ac6bd0fe6195a559c561006a020403f807d0066015c00b8019002a000c0008a75127e11d449e841b087e1df43bf86bd0d7e1cfc381871d0286080c25d8059128e1aac37580cf055a0a244708ab185760c22557c679054d2ab61ab8466955701fc03e8aa29233158408780bf010201fc03e8077002e00640188a4912320422552c9ed0af1246623f8aa5123229d44904aa588fe2924181812d0026041405581b90832059413f8aa51553232c553c28915452a9653a843f119e1df414486bd13121cfc1568309057623aa551c31315431d0454fc6bf0fea196a54ec74506252a6e3bf87f70e051586019856114a92a661588876952f15242ca8562952b004c549c323064a0e3a16fc2df00e91ed63da87e10f012a360e98a8c95230884547c16500e92a36171827a94d7091c0e981e894d329a453e47058d8e1c122b0c035139602fc040807d006a005c00c80310ac229ac45049c193821ec2543c24700e929ae52788b114ea29aa2b0c0bf010201fc03e8077002e006400a80310ac129ce3ed8a7190061ec252bca7314f9290e522865a8ac3295c52185ad0b5629c44858561121129c61588a8c9487290c47c82b11261290e52b8a87005a20a40f48a710bae167c5218564951b265c2b0899a950f29245438a8b94da2a261588972950f043c0098109015611fc20c843f0efe1afc3818143096e2414542c2b11311295e5248a5714ea25b2378c42908911ade35b86f095070e441c783c9069529d653e84b714e92a062928a7f8d7e1e923c1c41b087d1d163a287830cb129f625b844294f7200437f4a798c8e10fa53bc2b1133529c61278247109a257c5384a758a4a28ae515877c94e7291432e4a7180ea067c0824a6f948a110a535ca6b114d29b6524890094d729244564a69896e1dfc35f870302851c6e400871a948b275c3f949fb93f61c02521c7b10d7a1f6c315405980b2001438d8a451485299e2ca865894cb24640094a6388361932530c40d0721297e2cc865894bb20e44a6807494b7004c52cc42b015515862a485d70b26082c2b0871d0f671fdc3d948df91be20940094a579306295c23f810a9397272c47d4a57920e06c44c14a5590ee294e158885e94a311ec2274a4f88fe06c40854a4d849e18da525c96d149311f40844a47849e18f2522c3a1022a07d2521c7630dfe016c02b80070006046c520c1ef074528fe50f87a0824b05b40924a3d900e1f6251dc2d10d211c9e13880f70e4e201c3794a3980c60e8c36b88010ec528de13e828102de039a51ac8311226004a519c30d13e209c2518c4d1089128be2678448945b147c3a187a78f521e9a515c8030f4528a62138466944f287c3ec4a07940e20123dfc7f70f7d1cbe363872e944b221c511c4b71443063c28f4a1f900e201250ec6730ca9286e3fb87f4943310ac32a4a1793aa1fc250ac4ef0a3d284e273868c8e571fdc3954a1183ae09f42c5858d0aae08bc30b4a0f88ae28364058a0b8fee1e2a504c4290ca9281e403873c940b109c2314a0388561122500c1af00e9132e265894693ff1f9432649fd80c600f436a87ff0d951b7e3ab86bb80c61aec36f47838d8e1ff2361c6c30f0527ee401873e93f3104c2a049f793de1fc24ecc28912730aec0c789ea8997276434d86091272244c302869f09961a0c2f083b71062244c2ac801313eb10c432a49f38aee27b63d789d5900e1eea265c913127218144ea893f0996221c15c82b111f6063c4f688c5051227aa4f8c73d13df201c39349ed8c0a0ae43048941122624e4265888713aa24fc15888fb055a238445389dd127612b44a185eb0a9227b405a88651062244c32b87f10d921eec2bb81c90502035400949ed831e195c3f887f30fea1b2435e86bf0e661c043be8741028610f418781fd0c86192c14d49eb8cba27a618689e78fea1fdc3a049e5801a018c35488010dad278e00686af0d5927863f087b493bf1b1c3a249dd898e13641db49db817e09c24ecc69b0c12274c4a149d790061df24eac4c309a60eda4e9c59512812746033806905f1273e2a4855e854700341d186ad0fde1d92113c227054607da4e6c4cf0d05272e1588946939315242ca89c78cb227163f989c38d7a1ec42af49c190061fca390c063048a1b543ff8720937f06ac0ce8074937b16a40eb81e89377238447688e713730ccc21d43b38766004a4dbc64904dd137e06484588997132c26f83b6936b07342f985769367033427882c51363115c3258270935f0fc44d6c4b90a4926ae25884e90a3d26a64d3898d0b32263a4d3c59f0b2a26524d2c8d10b3e23524d1c23d0615268641082891051) (q (ReplayFast.packedGroup 6 0x16542cf8999133a1d9c33682b1121e24d44b38acb0d5a252420385e10cb61fd435f8741061608cc31f467f8cda298c33f899c8ecf0ae415d8b208cff19b435689490b5a19743fa86bf0e820ac4487867311ea24d44b38acb080e178433782b50cfe226c31a863f044608cc30c8ad513161d9c184805905722c8646c8b1f83ae09f23b3c177030e1d9c43c4ad5831e2a72531c66d0cbe1fcc3fa86bd0d7e1ec43a087dd14c619b4158890f0d5a252433988f5139e26642d588bb0c9e08f41858625057617ac56a88d8963b195c4e089ce9637191c2af4b1988361974522843c8d5b19b44c985a30d592c2e58586bd162f1fcc32e4b1581c20a02356c3330cda24d44b38acb077224cc4298965056a226c32b87f30d7a1ab2589c28d051221e446c8b118cda215449a82b50ce619c4328801301aa09fc055877d82d6049a357c5910cbd1ab63d8877d1616158c05c80b10c8e152c2a6800d08761ab425986af0ecb1d941d14b0f8b522a5c4cc4b0d830e0c32585c77d0f6229e2584c41b08752c1e15a889a960b15242ae4a638bae22ea3f2c549083610fc531877b100e1f92581c3330b421592580c19501ed04ae053812a95ff12dc57c4a7994f2158a57ec4e70a392bee199878295f30ccc2214af7847a0c4a57ac2b904f92bce06e827e95e3167432e4acd849e18fa3b3c47f1599094e336893512ce2b2c337865104a51ace1d186b30ecd04ae0b4812a95df197c07b87fb15db1ea437d4a0183422802575c0dd05012ba6011802504e52b8e2638ae28f0f201c3c34ae7835a093418c4ae582ce024403a4ae388521132570c6050bbe18d256fc6030aae161a442c0d900e92066442881900252b76214844695b7092403a4ad98b3e224a56ac1d70b112b3e327869c84a727741294abf8cda2afa3b0c5ad0c7d094e1a284468497094c12580748d4f1a9c3b083a2957b17c42778692956309c413780cb039a072c4f24a9b87f618aa545c35d0b560d6253ac16b024529a62d885b50ab905b60b684a50a25296e20d8456949f0db4040836a948315242bb49cb8cce0a6a4a9c6450d21244e30682490c791dfe116822303d11c763fb877e8e070b44138405985122ac2019c41908c90006019800100b221da380c22b03d10166019800100b2294a37fc5f10c451b261ab846a80b300cc000805910ed1aae3b183a280b300040198017002a016403e86ab027a0ad442b46ab8e021af439f8033000201f403f80bf06260c3c14482b904fe216a001c6ff10ad000602c80bf00fa00d400b8019002a00c40008003020a069c3644003939629245458a490212000c5348ad48007293c55e8a9b0279000602c80bf010201f401a8077002e006400a803100022b3c41889130606221c09e87030d7e1dfc001893b14b60414084816108f606e2001ca750f0624fc49e84750211000605f807f00fa01dc00b8019006200040018521856a2142001c109020a066c524800314ba2aa4003c1d30501000e0cd800300ea0ad44b1400388ee2a9c15a897f11ae1e0c4a9877d05721af439f830e80032adc23b847f006202fc5248059010201fc03e803300b6015c00b8019002a001c00180010a422234448888f0f062264551877d0efe0a2435e86bf019e1e8c38e82ad0dd6148c292887f10f61aac24584b504061d8c5204521827a1c0438186bd0d7e1cfc3bf8ad90a420c3c14482b904fe232a56cca751579230e461801295af0bc4179807495a3141c34f4abb85a2243a536c4dd1497109c22442df8ce619e44cf42dd85ba0b7a51ec4ef0d21254e0e9827a90c7151c2b145b385de09fa176c1d305da09ea290cabb027907d6101820b0b6607d202cc0330a4201f405f810f00b2215c40a886300fe005452d886b147a1df43bf86bd0d7e1cfc38e82ab055e217442c885f04060a541874753902a218c00946ff856a21da290c03515a22b3c05f803115a204140d38a6d0a420a24364c2b5121914864a980bf0062042423b8a49003200d403e808100b200cc02d8057000e000c00080cf0dd61bbc35586b30dfe1d4c08c8499092e14843d087a30d921af43c3877d0f6228f44b4845506a62a5c5254953817e00c403b807d00fe2b4408281a7035229b4524819b12d624144a98841147a0a2403a877d119e1af40e9873f04f62b2615c830e94db02fc0188ad1020a069c03e807f15922a8c5364ad1806200d403e8081017e01640198057110e29244468a3d0efa1af43d18ac915a20a2456ac88115a70ac444c4ad1817e000c00080cf0dd61aac37f81190a42224423f8108959f0ad44a34acd880a1512565c66f0ce20eda290c49709221482527c881149e2242564ca4314792aae206847f0a8928f602c803300ae005c00c800300021e0c06886eb0d561bfc08c8499092211023ddca3d0f7524660e98074900b09240f44059806a00cc00c891910ca01642c885ab10e62ae443840598066246402c881510c6043c05f8a5a8ac3173412ac4ad0d050166019891910d62aac00b8019006a219403e80810ac229d4437847310da106c21f877f0d7e1c74381877d0d7a1fcc3bd86c9100a01fc03b8057002a00c4001800104aa103442c820b0406050c2e683c5095a18d402c88770bd61aac34186eb0cc219b40678879058e1a3a12ac65b0512095442d4aab923200cc00c801700fa02042b0886b14ea) (ReplayFast.packedGroup 6 0x1f023aec7e10eb916e640385b88937201c24d46dd900e1b72326c7eb0c991dae3f6864c8e231fa4326470f8fce19322dcc7c70b711c363e485b88aab1eb42aa449b8f22126a212c77508491c2e3bc84248dc71ddc21243c78ed60f1a370c76d078d071e38881c68dbb1c2c0e346d98e1e071a36ac70d038d029637180a481131b8404440638dba018a362c6d500c51b0636c8062803b1b1400e46b58d820072006c6b500191ac6358800c8d731ae40064b2b96a62d6a582c02316090e8e1f183a296470c845914a938b4a2caa541ca93150527f601089fc969716b45a54a8f88522a3a4e7c595139d2a2e1928a8a8e07095c38141cf804a073a067c023019d074601281d0884b0c7c2124555864215522ffc3e30bfd0ffe1ee83fe86870c6c1a145fd87c617f2300c3e30c0113fe1f084fe89f70f8427d44fd87c213f21a0c31b068100f6010803c8077008401d4355804e0d521a9c02706a50d46013835087fb0f741fe440187ba1002201c3dd0805034601180d095cb0fa457240478052011a20bc3e5082d10561f2841481cf00ac07340eb805603aa072c02b01c903a601580e88c2b0fac30a41db805a076a289c3e90a2510ce1938432868f0c8c1a3434986460d2230bc3eb0c2d156619485588a2b0fa428a451187d214421aec32506b90d6619283588c330fac30c435b864a0d6a114c229169905b61f4816c973b17c45204b9b91de16744704b998a0e14fa5cbc3570b0d2e5620d80c908ad2c9e1ab8b268db71b6c03146a98d52003239ac735100620225c9c4e70d452e463fc89e10ac91ce63a387388e67201c3994a9181222a425c7c64f0b112e36070827e97171fcc2ce865693ff141c20684730a751d8e40389fe85fb034c21880aa85f70bf403782fa87470e8c2fe876310021f3a391ca1f0fe11c2639187d30e112e26071827e970f074c13e4b8581ba11a2412c8e510492e0e022810c9703166432b4b7f86ae24225bec5a30cb92dee27c84f514712de621b843a8e0f1c1c0314b778a360d8422a47078daa1ffc3834b758bd618da5b9c60f0d392dc605f81068db71f4c36d4b6f8c122b3c59d4b6391d623d427788e896b72d6c5b1434b86460d2a5b6c5a70c1218f2272c12d09c92dae0188390967b106c59e865a886f191c21b856296d3035c2324b67883610f248cc27f04fa036448c4b6581aa04125b1c63d0c7e0f542dd83b6893f127c24e846296c301140854b5f879e0f2c1c44a138bd6284a5aec2e505c601d25adc323064a0e22543c24d150d1716350869f07d6171413e81d70c292d6617a82f700e92d5e3c387f096ab00fc04b4b5387d60f9431e4b518c8610ea5a7c41b08b120964128074969b171c0fc4b4b84a22d2602181e8968f108427484548d4b1ffc352800c8e9b1fbc3a64b45842209ba5a1c59f0cad2d060eb8b3f808a07a23fac7f50fee1f72367c7ef0d9d2cf6522843a967718242c34a7f86d611543c387588f1729fc3c5485588ce11a42168512800f001c4a4816502c605dc42a890f16760a2413f88d89677267c48781df055a09ec47a899311b2168c59cc2bb13d52156003808d10aa067c02347698ed20e8a4f8c76713e20c3259bc5bb0c792cd621587b0800f011459a80070df71bec3d487fb0cb52cd60b28163166a2cb446c4b358516011443c4b2f884e11bc2244a8f898e12aa49ac3f706dd06de140827f04562a3a003c08d02ee00c443c8855008e2cd407e80fb017e023443c8855126a259c00388d90192260459b8b39165e0aa4009889b036e10bc05a8473015625d409384c108912ce642a808d12ce24d405f8879000e23640648981166e06d4597c145165d2cde0b08b2f802610bc0554007811a001c5974b3590f20a34599c90f16630ac44cf4b2f80ea0594596c1df04f52cae1fa865f15032a043fa4b2988360ccc21f87b50ab92c9e022838e9647153c2a882a29643190c21e4b05818a03044f24acb86662c124eec4e708d51ec642a893500251d9e06482708dfb0d3c2bc46f78312149235ec7f70ded094e33689930cda259c33789350cfe25d44ee8651089219b433f89750ece262c49a896715962c844ce85e104a621e4158890f051a102433789dd10aa194423c846d12920d64591865d0fe61af43d8844d0656193c54b89990b52162c0ee863e8d8f1b1c37e4b11847a2c42590c66d04a621e459082b1121e22ec11e859f16230a3454e46d78dae018a3b3c66d12ce19bc49a867f12ea277456589930ece16442cf85a3133a25242f08345080e0ad41ed863f04a2014a3b3c66d12ce19bc49a867f12ea2774328876708992c3e146823d15a91d9e336899304a621e449a896715960cac1e883c905620ad4487889b11760a3456a865b046608f43f9899d0d7a18fc3d88b0e8d7f15242ba42538cda2c84158890f0cda19fc4ba865112ce19bc49a89dd089a264c12989491646195c3fa86bf0e821fcc35e87b1065619cc47a8a9713322c443b388d905120c32590c66d12ce19bc49a867f12ea27745658177164e21e4590898b056a226c0c782b1121d094e336867f12ea11f41294b278cda0ac44878b25830e2c1a591c66d0b46264a590c65108f615141e484469627277c187467f8cda19fc4c946ad81ae02aa33fc6ad0cfd298e4fb865c8d5b19b41588b13121d19fe33682b1121e19cc47a867f0b22))) (q (q (ReplayFast.packedGroup 6 0xa0415c80bf141e1a4a027c6c50da6013a515c4b5065a2ffc515843a9943198c6504ca988361152653c95304dd1d661b5857513aa1d625efc5cf17bd32962138446994717c45d186930cc61b72650c6651471327e5388562993b191c2ba4c9b8aae195264cc4c70891325e332868c924b0fec4924c9581921d9c3258456992727542ba42238c7e18d411186189923115c3218a3c8f771eec3144c8f8bae1892646c4ef0a351eee3dd85749917190c62b4c8993ae1e22643c55d190b1ed421d4c8382ce1452640c2b510fd26ee20d843513752eee22b8bbb01ed31fe0c480f698fb16ec3414c7b88920f3c1a34c7995860d1a62ccc590d3531de05f84e708c931d6162822583060c320fcc22503f10b3e3b382cf17292b6e1288ada98e7199c4794c71866615241a78b290f061dec3c089d50eba15d430e836a98df08f445c4c6d86560e2a635c1c915e931a61a88c678ea21d92632c40d07251f9e3f383cf10052216322868e83b32d7413e827f03b22212631c42108460a8a630c76509ee1b024f2c0c70186279262fc25904b61aa2531c0c914c609d262ec5071409316e308869c98b317ac2ba4c5789de1a3262ac44317aa0cb451c4c538aba191c21d42cf8eee1cb2166c2cf059a1b02628c11517e1313e3918690989b054c0ae851e82a30afc0a8830c989709742a6870e9893097c20f870e82a3054414e4c478a961572611c257018a308a622c6050cea1a6a621c7650a9a278a620c817110628e261fc25d05412f9e355891d17ce28e261ec2d10d1d17e62fc868e9877214c4998a389873212c4958a38986f0b9c13f4c35863e0c6c21d4ae995d2207a619c3dd07c6188a5e6cbcd17ee28e2618c9551246210c51c4c2f93ce0c2a616c187162130ae2f685749853095c1384c2783221b02612c6430cd219ac5fe876898470b3c1384be397ae2f8c2ea86aa9843258c00887ac983f139c348494d832a0c323f0c94d0fc1307654785e11215306e20485409833257c0088012969b263c4ab85e11699305e05f827e923b0b6416b86d690d321a43378671123930560c685249827063c1864bfb97fa2fea608c2150d1d303e257851e8043008c01080fa981b0ac415a8880981713b428f4c0987ba0f8c3144c07877a0eec2214c05856a21ea601c327065219523f4c7690d4e1ae43a4825d0fd20d0a600c3dd07c2148a5ffc3f1096a146a5fec43d078210fa5fdc6b30f2e12f23c9cbf30d8a1b6c3c9879b09f6106c3c1843d078212f25fcc41d022a12cc5f9849a97ef0c7c18d843e97eb05fc15f830c97e71074245843c97e3107425784eb09352f4e333815d17a52fbe0aa81570d212fb61f183e10d192fae33384f317a52fa633382d317cf17d43474be5867e1aa25f1cbd70aca0ce43554be18bd616225efc5d50ec92f76160869097b70b045d74bd98be21a325ebc5cf0a96157a5eac41d095e10f25e9c2d50d212f4608784e70955289e5138624979f0b045864a8f91fe2a3a5e6c023004203e25e5c2c905961b025e4c3ff0d4e1dba5e3ca710eb52f163dc85629787199c1608a3c978316ec30a4bbf832a061c4484bbd919200443e94bbb8f0e1bca5dcca730c492ede05a84b708792ed605486549767199c51e4bb1856a22525d7c66717452eb651e88cc97571a3450684549753088c30a4ba7895e12d43b44ba587ee0fbc36e4ba38be21a3a5d0c6c10ea20d4a5cfc5490af11b7627584f3147115460f685510db92d6e45588b70bc224825a6c0110f212abe20f843c951f00443d44a8b892e0462532c5d7160524c6327869a925b018c3ea85fc925302fc381492587e228e2490c0110f1924760088752922b004446f48f980222062461c1ef07452296273851e9083139c34f483983d6279236fc3df0dbe0d5241ac23d0c55022602483f7011120b63078586900f05a405380ea900719442244801923e254441f89e48fff104c2a247f78c1e155c2e5411f81aa047c08282ed007e01d23f7c2ef155d1fb61ea83d108991fae2a587628fd315343b1411f8856034c08f80aa8fcf194422547e180221f323efc3230899004e42680128f8321043e047ad90a21eb23e9c82111851ea641487a88f9b20e4532479d907a1e723cac8490f291e4642287908f1b20743c647c98ce22a3a3e3c3e715150ede41a83b68e7720cc39d4325805e0c921aec3e706b90d661f3835886b70f9c1ad435587be0d521a9c3df06a50d461ef835086ab0c741aa4353863a0d4a1a8c31d06a10ede41683b6802300441db4013925a004a3e0c92100251eb649880128f5323e4009479d923a004a3cac92900251e4649280128f1b2294009473b922a004a1d8c3b100250c961928012864f0c9c00943a7874e004a191c32300250ca619480128d731cec35c47258e761c9238cc73b0e311ba639d86e88da31cec36840638f3a018a006c79d00191d563ce87548d631f4c35844258fde109238ac7ef0e291bb63f786ec8dcf1fbc37347518fde1d422aac8010aa91aae40086aa8d532004354477990021e523a5c8010e951b9640086e48d8b1ffc36247478ffe1f320e3c747038d02963a380a4803b1d1c00e471f8e8e1c7a388c7f70e211c3e401870e8dab200c36a40898f52022235ac7a90d691dde3d4878c8ebf1ea43af470d8fc21c32370c7e10dc11b663f086d88eeb1f843ef476d8fc2) (ReplayFast.packedGroup 6 0x226426d84c918410e9626e84c709b2222a038c07112ae195a148c4ef0e5501c63fe89df074a367c47f80711192369c47288ab00e708f46d4407192c601c415688e480e3258c3f88a1f052201c44b3866d07d101c647288ff074a01cc038868517b60bfc58f895a9b530a2415d830a9b4f0ab44b1495792ae0e926d2c1951621368e195838c8e1b17bc3864da185161d9a6cfc2b112c5367669e8c7a92af167c4ab4d9b8b3e32426cac34f08a9257e20c845687d702fc22d43e581aa0a021d2c3eb07ca0e944af8d950c693666550830a9b2b0e944af83e507d636526cbc2bb182536560f2863a9b27065c35d4d85889a11241c1834697230ccc54b4b5384ae3612552c333172219721d6c549069e2a9456543a592be0e940f083ac875f0a340c38aa2875b07745a943a5875e0e941d685e69b230a3418543e78d5608d411d86d6875b257c1d683af169a0f9c4ad85cd1b1f165458e4d8d8fe6362e53889ce87cf16a41f34bb99772345226fc41b09bd19ee33d86790c2d36264e08a969b0f13d43484bad975a233a6c2c2d104dd2abe0578aae9b07271432b4bb98be22ee26c0c63d079a18da6bfc5950cad35f61998d009af71a4410e868c9af3018c3ea4b69885e2da2383c707033135de2138c7a8cfb1f9c33e4be183922f822e0c67b0b820a9a6bac25318d3131c3414c55807e0412531c28b14c5047e007811e945f0c7463445e9884e28ba1f3c3e707d616322f1c5e3075617a23f4c31b0fd12f9e5f68be68883110462a479387c21e4a675cc0119d52e961f08ba4995b0f8c656492587ba24924f2c02313c931861f08c6096f70f845bd4bf98cd62fe236ec3e10db931a61f08c689ae7194c2244cef863633ba5d5c6651755318e18f8c6298e3166c6384c3b92ca30ea61cc95d187131064448c408113063404441b79a7606da003c08d000d31463358c508aa309742a84acb8b2e2b2a5f8c66517e11b7e01386de99cf169c67347f78cea1fda416c557105924864558920922b239448a437d805e0df233ec67b0cf91f1e01787c686bb00bc1ae435b805e0d6a632c47f18c930ae20e841f0d721d5c3b48351185535c615a899e8ed71d9c397876a996b152420d834f066615e465a843e956f0d3c20d85490b2e0ccc2b187af0f6e1e1c3af8459156e0db26b7cced01d5001e00381b898ff032463f4d6d8a92165c2af4d6b8b360d3c64ec78713aa327422c4d69866610fa16dc2db04f90dee235837b08c931a627784eb18d1359e2eb82370c491efe3df880b175d28de69d8a3686b300bc1ac4d6580d2011c5354d6396ba2e2403a4d61816a2bfa5cfc597173d16e60f785b89abf156432a4a199432300a6aec42f01c20a0413f80ab03a605ac17f4c1f983e11aa6adc42f01c211aa6acc3f7032e14926abc3f70a451bf62cb85490df9355613485789aa713bc51e864308a93546140816f04f9353e0b9846a9a9b173431b4d4b84ae15240e581ed0af21b543de4d4988b21ddc3264d4781c21eb26a2c7770f6d350e2ac8a089a830ac44284283805600b41414d3f8d3a1a6c0b985109a7b10ac1934c7b98f6112a69dc02b005a0a0269cc1d305ea09f269bc5c30ca934d6215844c9a67075c1404d09814e3422509c357172e284c2314d31837a073a697c2c90bf61a3a696c0df158934ae0c788569a530b445d94a7394e6157a693c4b71a4b0ad443e4d238c7234861c68d1f87a20d2a68ec903047a22ba645c41b09de322c2f881c90da5346e480823d11593466484823d1169345e483823d1165322e2f88d0f19161efc05f880b04fe0ae455e491d923a1b5c27986909a2b15242c9855e84cf13bc3c38a1f14b6099c51e43e987d60fa434d4d138b761862645c4ef0be2343c3e187bf0eee202c64584569a23095c16882769a1f15242c985769a1b0d2c1c44d0b847a2162220c31f06361102684c16901cd28be2368a2e9a0f140c33b869e86fb0df41ac48f986c2158a445c88b11f134166428b02989f0a2432d82c7189d340e2d583570b1919f6339867d184103961db8011064e0c943ce850708d6118c23a80e49a0310fc323855c938f19244e34cff896213ac28f4cfd87ea146a621c54b188533ee126824716ba01d467cc0d9050533de06a8a4899eb03742388a2899e712c4275851a99e30ccc5854cef8d4a1d241a04ced821a058c0844ceb8426149428f808702be1b02674c7150d81339e3018557172d339630185570b11338e069810499c3103431e4cdf8b3e23b266ec5070d35336e304869b02e61a7203ec08100fa148a66cc5ad0c79335e2d68b2a99ab010c1c64cd3846607a2668c1950625333e36380fa8df3278437c4ccd8f3213f2665c4ad195d33263258458998f1a4451f851e998b2024538855c998703e4660c0af016e1aa2513cba30be2289a65fca1f17452f1e2ae8bc706d532f62f888f099770c2c1898c750586065c51c4cb9866629fa65bc17702091e2e3c5851a996b1db43c04cb3817e0a0262cc4e718b12eae21084f50be20d3c5d54cb185920b2c51c4caf86561132656c5f50bde28e22bdc1c90af52dde3d38b7708751e2e3c584549957164c2f886be973b164c5ce4c91851219625ffc38b06561572564c17715912b3e3048acf0b1d283e1fa85228e5b2e8c32085748e571cb439587771016324242ac46910aa05cc5c446d384fa)) (q (ReplayFast.packedGroup 6 0x240420d804509de0984076810502ee28fc44084b70a3e1e843d187a50ada1e1c4eb8a1b14b610f432d815b01620a3c06786b70e6128fe0228e089443240c47d859d069e2b1c32b87f10f0e27544838455173e190c0e48cfb0d21282e080890908e211dc13f890106b623ec15c8d4f0b3a220432b84b70fe21fcc50f89d7183e10ec19989068dd3040437480bf0056037406a8a2108fa28fc3ce87cd09de296c3c38a0b0f421fc44058a230cae225470b85951c8d28fe15a879d0f9a13bc52d87870fe2195c4cb859513212886240879d1c8a38ac2778657144228963d387fa8dd3040451286e908fa01145b1896f12f613bc72188ef1c122f0c51f889496c7011423e8101144a0d745cd84ef12d238fc5b182c1197a3824447818f096e384c16086670fe21ff43fd8a1f13be1e9c5ed868f061e14944be85eb04660fb46914e3f855a25fa709c6570b2a25e25cdc04508fa384c32b85951c8e38245cd889312da38a451fca3f14452e6e5cd88e91c7e1e82704ce090209391e15689909c271fc43fd8a1f0f4e391c7098b9b1c2e2f0c51188e69c270ad47094e4785560ab44b98e418ff61e9c5118898973725a4511888e8dd3289408080ed090210d47228e2b173639041f084eb09de246c49e88af0f3a25e44478099085629640c7810f0cae1ff43f9870514e22a5c6b6832b065e0cdc2e9844d0ed212b437480bd027d2e6e4bd86570fe2287c5e18b9a9c870ab44cb4e418202391432b8a250fe21e1c4ea8a1f1c82390c15c82c104f623a447088ed03921bf2720ca250fe20ab472082b904fd390650f8787128e39044bf4e2b856a0aac71586569c8b274c4a185a31319274e2ce89d2944b040423884771a7609fc1ad8d4f144a139c2358d5b064d289615c8a2512de24ec2ce86570fe2287c34889730cce38d615688e6944b289444a818f096e331c3338b9b932e0ab44774a259736203c40587a71436195c2ce8a2497371a44349866707c63914156887f11c22e6c41188dd1c69391634983e3125e213c4a388990b3a38d625b8e350cad358e3c389d508aa190c32386911ac615e2563c59d158d28863ef8819095a2882721c6910cce23844748e41869e354a3efc3270fbd379601f8de49c7f287c7054de9833637a271eca5b1c772d5c32d4cbd8b22195c3f88a1f0b5a32f42778b6317b625f26e3c2831b8e09ea65ec5910b5a195c3f88a1f0d221a4c3338cbc8adb1e843d28787143e286c22a86930ada195a60fc4190c86307a71cc1ff0abd382e3338bdc9a9f037469d827f0502382c0b6822b020a00fc1938d4f00e932162a48333190a158a563cac7101538de32d87231c2d0c7e1f7851a863b0c7418f891b09de115271ac7fb0f4e35643f88a1f0a3e146c348869303060fbc2fd8ca09c67008c013845a9c631c8c32d4dd980523762080cd3b03ae0a0413e8d5101ba03540808de30652375411783b30c2d38be0eb828101aa03746a8827d1a760ab417f8e2d865208bc6ea4e2b8fe2287c7094e29978623b2713c90309de075c3c38a1f15ea190c65984569c4b23ec711c5a3120d2bd60eb8af51479355e0c68d569c4305ec0c586c08eab1d5438b4e1f8596089270ec4ef19512e861ef8ba09c37287c3c3831d1aa6246a70cc023004e2d3c41d4c678ff61e9c3f88a1f0f0e13bc51e8d53167a146c331866506a60eec6334e17911e2f0c43f4e15898e13642228e070caa0edc00883289c2725fc5e188f296f3287c5e14af9866629c44eb8b7915f138460c1851e9c1f13bc5d98a0d14b538360eb82811aa204046f14b778836202440789d70eee2dda705c0ff1c11281e6098a07178538260d281b682db10bc07080ab02da356a703c66f1935381606e8cf506b6380e0228a489c03378c4854dff86da293c01d4dfd89b237b25b6c41116d937ee06c8ac49523075c5484b738cea2dca6fcc1ad033e01d26fbc3ed06e1022e045814c9beb19dc286869a9be705cc17c4df183aa01d26f7c2b9061937b600887529bd70b0c11c830a9bd3069403a4de780221e42006c601001a1f526f2c1a50209378e50089bc9bc318d404ac0950c6d377e03a89631711377669d89631231376e03481b89bb3010403a4dd79a3e18e2670c5ad19c12e3e30485a9171d37562c787c70b11370e2608dc299bb16a4304858c971f2e3c66e4dd38c1e155c2c7437588920dd42264dd189b236f26e7cdcd131e168c4a24dcd8b4a167c4a043e9886a0e941f44dcb8b9a15726e4c6750c0a1a8a6e3c1d300e9371621786549b8713342368011064a28126e0c4730a8536fe008879c9b7b00443e04dbb876e00441914db980221e526dbc411165536d63048cdc9b6710346d8c6090b4e18d26d7c5a7167536b633c8654983b242c2ef8c1c9b5700ac01784669b4f183403a4d9f92d6135c4464d63839233ee15c827a99a317345604b5d8cda1a6a5acc23d19a12b6e33a8c2095af13645474a878f3e13fa038c071150d2a460388cfa81cb01c40724a1180e2358a42ac07110a9076603881d8940301c456d401180e2004208fc071023d26fe0388b5c92cf01c4548496380e22d624adc07115ad24660388918836f01c40db424b80e2092a4abc07114010b7603882dc91ff01c4508407580e201d2472c071137d232663c84469157023c04a81e88e57128c32a43bd8a3e0ef429143e992e6) (ReplayFast.packedGroup 6 0x18c220871713ae2e2c0e846bf8b2a1afa12dc9ad1ca60a2415682b5058e39443698177031e02fc0858e37008a096a04dc2c70cb61fc450f89ef00461fec3d387f313ae1ff44ef892d1456281c609809a925b24b418d8b3c925b196c3f88a1f13de0b1c277892d194d026e137809b04e128ae2798e10925b0b1c32d87f1143e395c4f780230f0e13bc7258ae9136638743498197069e086c515892c940f065c18880870a4926b67298b51120220dc48b82c705120ad4156888d11ce22b40c7866704ae281c60989690e7a1d043a1847713de1ccc50f8a1b0f4e24ec5a989cb0d221a3c32f8cff043607bc2b785a507462e944d64b519ca62d4460682ad096e236c72d82d10cce1204481804509de383c66380bf196d396e23b88fb181a12dc4838af98b46195c57c87f29cb3168c32b4ba78b462be25a8ce5305122d42326c6c30c992d467298b5109020d7c163865b0ffa277c57482b51826223a574c65b0fe2287c3c389ef058e13bc5748e1d0d26254c2b9826e96a3394c23b825b88a20b1c07682b504b61b4e32d87f113de0b1c38182ad1ca2063c43f425b855a39440c7887f04b61464369425b858e196c3f88a1f1cae27bc01187fb0f4e1fcc4eb8c35189a2d4404d826f0c96096412d843b087a006c5d34b518ff61e9c3fe89df032e3564188823b114d026e72b809b087a190c716868f0dde086c36d409b9cae026c06886eb0dde1b9436d80bb0436006c5a84ba78d721ac435486ef01a2017402b8c4d123a198c5d34e5787c60f843494e55847a2272729c007117e232c72982ad1a4a0a3c45e818f096e199c66384e709de23343e9cb690fa5394e003889d000e22fc460881f1a4a063c25b82ad051e22f43338cc709de233423b88c511a2168c19986570fe21ff43f987fb143e277c53887a70d1e0c3c5348525046a2e92728c9e90cb5393e37680d098ef31dc3484e4d952e2422725c4ef05120b1c32d8c4f0fe21fec32286430cc619944f78787143e1e9c13789b308aa1a4c291821b0ae6249649285fd07461f5c1f986ba9c9305dc1874a2b8d261a442fa864314563282716c41b083e0342713c77b0875385e2ef87e09c27310c2b14e0984220854442826e98e731cc6274e018dd603426edc0810a4937462638dd0826b04d421d4d938306364a5a8cb510d1d008e011802504e9367619c8b3d078a15926a7c01114691df6041877c98cf17ac0e4858c95d3114432d87f10f0e287c70d8e1d147a0f7c1a986630cca319c3a784b50d5524b662789530d26198c57483e312592dc64598333114d1b4e3338c4e851f0b1c16088bc82032bc41998d88800f040442a86d312ea1b4c0808d711a9e01140038949051e167432b87f10f0e28844c0834f16e22d3a6a7c6d30202353a147c99903ae0a3c1404d4f9a461ec2645c23d154531b61f68c6c90ab303c6918abc8da71b4c48288290202215451081d71c4e35443f886571c4a241c0228b431c012156369890502022424645804511f60d6c5cd88551205322e369810115eb348c3d446d382021b4c014803f181e2bd451081d712320a046a880d51c5a01d2607c0450052367257ac6d3007e040457a80d5036e041a57ac1010da601141ad885500622bd44c2896b127e25dc4c18595069e0ccc32b836d0ebb1d743fc4af5808a303a369c1011a462af436981d71a7635446f18af50b560c9447f4af59a461f040eb8d511bc628841ac88ff0b220a0405f8d230f3a2bd43f88656957b042401583270646112a369cd4f0202348c709835d1c2e1f046ed84ef0da626344b789951c122d0a369c4ef0da6322c4b88b81157a1fc2645cc8b1352195c3f88a1f178638ae4788bd9855a266a369c96d131e26a420d85f117021b4c3f881c913aa287c2bb864117b1385e2d68a829c270c9442a4e098ff61e9c5118d869bb7348c3ce4d4f8202348c3e0810106b621546a74d87912a358e15a89969a9f348c607c79d0f2a1e446078a349a4703540844c9f993e1fca60fca5b183d15b62ce834f0ad932f628f8a250cad2bd62778787143e115c3218af498d700a40844b9b8b3a2e6a60fc45b069e24ea56bc5ad15ad303e2ca8b9b869e13bc2b6c6570fe20fae3c383eb0ad92d8e20c8454957b17c44ea8a1f1a1e31ac55e4ad788220e4242ac0dd10a928fe2638ad6877b0ef44d58a38944303740848107011a06da3bec0870a451cde1f685248e2313ac60743c38e221cda0b6c4b7113504060b68101051f03543d8410182da04044cc890f07861df4022810502da35c413f828f14170ab44cf477d9302262c4b28933129216741a788bb1326152432b87f10fe61e1c4ea8a71168e1bf42ba8563139e086c19785d70ba61aac398c7cf0bfd0f0e4cc898b08e211dc4ba835b1292167432b87fb0f4e353c44d8a2309ce356c3d8428f82ca376c17f416d851e05b406a87c082db0a3c080890502da11dc4bb847d12d6106c1af883f12a226143e088b1130602642ca86570fe21fcc50f8a71139e2a5c1e185d3067e262415688eb0cce0b046c387e882db26141ad893f0b3a05b44bb8481069e1f044c18a590cae1fc43f989d514e22e7c54b81c90656262413d82b5055a2b8c3be416d82da1f02374c30d0616020c11a87068d6f1aa438981ce8adb287c6b1428f8dd20a3c06a87a8851f1ba408089091416240c2778a2108fa)))) (q (q (q (ReplayFast.packedGroup 6 0x23fc1a6835710da2d0c5ab8b4e9933167c639c657189f1fcc5388a6497a721c40108bd310ea2f0c43b8ab910ca10342d685950cae1fc450f8d8f0b9a18d42f582ad0d1e199c42e4c159a7609f46a88a0100ea08bc31e4bd390b21664438823d17a52eae1998564957316542a7c33315710fe61a785f10b362eac31486250aea0efc1fc854f147130462cb8cb497870b1c5e18c0f851e2fee15688d697870b040108be105720a0c16082ed11be035413d81df03a62f0a176c283055a0bb43d64be190ba0ab443b4bd38bae2ee2176c0d504f60bb40ef8bc392ae04125d6c2ad11711cfe06a878c80431a14181873f004226225d2c1910dad2e2e4f78a1f16a62f8434743e7832a02d425b83e68e7f1a14181873e941b28344a94b21885e0384232473f80422c8439f4b61851a21da590c28d000e21da39fc00700421cfc15c82c70582235c479865b13f625fc27782ab1c8127ee6a3827e8e7f21dc39bc1951ca11c4639b863a804300845b0828d0cb61ff44ef82b5055a22445e788ea86cf2fec590402196c20a3415a82ad06ce02d40ca802105720a3c32d87fd0d8e305c07b4021896e02d40ca802086cf065443f828d05823942010cc130bf21d0c3d3819506ce00822fcc7410e861af43d38ddb01f90d9e2798a2b198e1e8c4eb8b2080431494388873d0e7e1d0450f89d70d7a008472b80fd08862c84603831b06cd0f9e18989fb027d0d9e1b383e70bf12dfe60887208bf30ffc3b8876f0d561b1433185f88df71bec01046d194fa03f400c86d096c32d84003886f0512216c156885d056a1d4c33382c110ae063c25b8cc709de35744364b61800e2d44003886f056a34ac7284b5185820ab442e4a279a160c2a48fc2190aed1b46221852501fa0204603836707fe00f436887728e8b29ec36b43e78d1e0f9c348413d840204f2396c41d083e04622d0c04902790f9e2798cac813731d41f38cba800f026c4cf809b000e2364487898b06630a2415a82ad113623d40fec2bb04b5070611d8aa68137026c4c480070136233c15688eb04ae24140e082c7051207f4607810d021205dc05f8a3283fb0a2415a82ad1162224447582c708e211f44bb8359127e07f44c28331130e01cc2d287448663199c2d4865b0fe227bc50f8b5318ce1a3a0fec28904ae199c163883f123e25442ce865f0fe21ff44f78733143e277c5a9870313960a740a88d2f0d1e0c2c18681cb017e032c2db81fd022a04bc11d8177020a200451c8031066200722aac5f113aa287c39641c1813625ac4828007119e0b1c14482ad11d607042d080450cb61fc43fe89ef13be2d4c185831f8392334a0e0c8cf055a23ac12b866705120b1c48f89510cb61fc43f989ef143e29c418f8b53189e1a3c228841b039213d42f5821b06b21c3c2b881c10b6a26140e8858d0e2616443558d9d0aa916862c885ab0b5a32444c289870fe2287c5ed43bd869e165c2a4870f1a921ef46aa431f919e0a2432d87fd13be1fc450f873313de0b1c41f895101da199c12b8b530e061a3c5e9821b056a2244186829d1c42044c727409b8b42243404d85a1105234f400388bf181a0ab446d88a105a2095c18f8a270e16112448184ad09b22a3c2d784ef0cce209c47b88fd176620444078cc70e721e9c0bb817d031a0a744e5851b021a04540f5804514720fbc47d431f8cce209c47b88fd08e211f448188fb09de2ecc408880f0e721e9c14e89cb1aae044408a81eb03de0ef451c8131063d1c2e2148c988d731ae438545a18136001c2d08b5116c12dde0a5810c96c3235c497884f12c225fc2778e4b031e22641558c7296a311c4213844b08921f4c1e7814b09c612745a84abd981e2af44d6c42b18f5168604d8007135a1684144809b055a26b451380070b420ad471b82c704b5289e2138449098e1f4c5138b5196d22ba66078abc944f059c2894a07851239423e9cc0f021916861568d25051e22f40c786670fa623345d684ef0b42203c663804514921ddc25680bf12bf257c22447d3884e112425682ad117a199c692818f051e1f4c66349ad8136001c238847d0b420b1c4d68a070512063c163830d0e7a27bc50f8e1b0046395c7254a07800e026c238847d0b420ad414482ad1c6d26b649e8289056a223c0c7830d0e82286c32f85a312f1168646688c5055a22f428ccbc30b42202a068c3471949026e04d80d112e5026e0688007121a03b446b8289058e39440c78899055623cc63982570a32026a496c109106b035c3d647d389ce1f4a2d0ca1b0cae168c468456f847a175c51344418b42175c1fa883481a303444808e5305120b1c15a833b911a096e5508c1281a326b4729825b181a0ab425b88db0cce0b4406884ef1c1e2ecc66380bf16ee05dc5b088fa81a30ab446d88a1181a240c06887f10cae388c19d88fa87e70ce42ed86e0867701142c88907150616545bf40d19206095c1688667104e23dc47e80ed13de1ccc50f8c51053a272c5f5868f022607ac0f681ef07e61e8c3d289d71436195c2208d1101a21bac35486ab01720cec53e44418bd607242b789091a0638921f9c11317d6240c1688667096e209c47b88fd01da110468880d10dd61bbc35586db07e63052220c68f0bd61a44414882711ee23f40e4844111f6011468189091746242c2d681e90da733b45004441896e2e94292818d025e) (ReplayFast.packedGroup 6 0xf0a4d1c25713de1ccc50f8b5313961a3c10d85b7177217f438c87d6910b075c14242399c1e08e4146865b0ffa277c64288851c6e268c6024885990a08e4146865b0ffa277c0c38bcf15ee227a39ac27f0506038460145c98b921562314c6cf00790fe64f78a1f110a1d9a1dfc2ad051d08e63698aa1190a0fe431480210a2e186c1df86d313460c2c18688a9113e206c44e82410472095c33387070e6a289a43dc9a310f52f6e0a98bef0c8a09c21fcc6d315420fe4642861b077e1b4c185830d1bd608f444f83f90c360efc3698bdb184f1fc432d4bdb93de1ccc50f80231cae388438a8bdb1773095c3338bb916a50fe6314861b077e1b4c1fc87fd13be395418543f98c52186c1fc4a279cae227c40d8a269683075c3278aeb1ba9289e3338c268e6b1cd40a846298c521d0450d8e408c53289c30d8629077e1b4c185823316821b4c32c87f1143e08f430d8e110d0a0c0c44f8bdb1c5e22d26edcddb0cb1309e348830d0616020c6134a279bb6186c1df8a26990b186c3144c2b883630aa2e7c0b30b9d17e602285f89887165c6424aa58b462a92593c5ab164d2ac60118ab08b9f0cdc2e7492587c624922fcc8551505064e0c985f886430c8462143ad8b2e0eb2593c477164d2e860138ba095af010c56b4e4b835a31526e8c4cf1ba10f4e1e98346968316444d48b411b9d3906369865a944f1b4c32c87fd13be289a1dfc3bf1c2218a471bc2c1190118a61568e10877f0b1c1608e11077e0ff615688bc87f31b4c4d28658877f0b2c16482c10572384436980210a2e0ab442e88e311ba208c3778b1f113e23a4477823d0cb6166454e87f10ff2062c4ea87750d8a1dbc2f883f90c4a18a41df83fc9c4b175c4e44e1b8c86386a711cc5f04e1386e5fe8ca09c27061c05a80f69c23266c707ce0f0da6196c3fe89df18de0c2a707c6d305720b0416388f311ae2c7c32d89970ff216643ba8b1f132e17c45d68687132133165d185491989376e2cf887086cf198c332864306cd1dae12b876a9b3b16f42ac4ba582fe2e92669c4c31115323e27c86c0984f055c3834bc582fe309a5dcc29b134f06f40e8492786360c842ae46d3851a04a233dcac30695187e31e863f0bbe18622eac5d70b262ee22e7c04b006e00745e242fb81be0474055417589a61a0a094cbc30cf6249c47f8289025104d60bb8957061e075466941298b9e36742d483031342008421a88d1025231b423f8045081a319468f86d30c7d04a62e78d9d0b522304463881f0606268401086850b460ccc32b87f10fe61ccc50f89d714e225641568d2505f622f409686670d1e1a4409a85eb09ce35542e68637134e280423a8b690342036c0ba8465094e04a22e7cc8f18da186c21a88c1118e207c01088d1134a25641568d25117a199c70789a71686376c3f887fd0b9e175450f89df0d1e1a445f4861f16f6062c1874e0f808a16ac23f83571505376e333841b16861fc43f98733143e275c538868f0d2204d42f784f506720cfc3f4825f02260a72647c8c1118e207c2b38959055a349445e88d10b4a195c3f88a1f0cce1a3c5f487fb0ebe1fcc53889d70ffa277c39983331aaa04d430f861d061e0dac5f7818b0dbd04d62ae8d010c92191c09a829c924f19ec5e18927191e342e14488d2991f323c6ce80210d0a10d46858d5718d9367614488d49aaf01142d6840d18ca347c1a583ab0445342e1448d0a9a33106c1de4d0b95722342647c959051217c430d88d1134a0ab445e8baf101a1dd4343889c98db0a2446249a7851223324acc28911ad249e33d88ff8512216a375c03f02191a1e11e8c8e87d719044ea868707d519ee47f80210d0a10d418186eb1aae1bbc42381d71a7609f41408d5101aa0ca46ea822f05fe01d401f8de30cf5211e18180210dde211c4ac892712860d744bd847f008a29844c689a7132a195c3f987f913ae29c43ba8997056a225445a8d191a16175c636862a96272c4c3fe4d5d88fe255c083810d01b237626abc35f00421a1421a83030dde0d646ab81d71a7609f41408d5101aa0ca46ea858b045e16a417f867b8c2e19ec1da84330ca9355e4238959124e26344bd89970666168c15a8657112a1fcc6aac9d714e2342e20d8783087602e405884bb0966384a375c8ff17861bac01085670dde0d7465d86671a1634ac23f80451a4629844d486570fe629c43c8878d002635262eb89ce9a8f17344e74d2b855a2382685c94708fe32fe0228d230f5932ee2b3802106ba248c15a8cb508fe01146918a611352195c3f88a1f1746004a65ac911105e250449e8887114e165420d86570fe21ff43f98a1f13be275c3478d2f0d2217dc60a8b7b194f12ec19c843a982b062c65349238ace0d744c889470b2a11fc022865714c21fc465f899a8dd723fc5e180210dde033e2ce86570fe227543c382611c3230542b6834f019e1904343c6870ae9033e27c84f5069e106c2ce86570fe21e1c22c8a1f1cae1fec3af87f314e21a3c69785f7069e16745c889230f22026437580ce994f08ec1874c158b3a195c3f98a7118291bbe23a8a208dd71bac37786ab0db60cb45274a618b5a298260acb9112f12f4e20d8d9491ff0084342830310ee21645e9887316ae21d447f887096af075c6a8827d1a7616a46f182ad05fe01a4023840d182923fe0eb8281017e186c64c88650b56)) (q (ReplayFast.packedGroup 6 0xc2c0ccc1ff1ad904d6473866707e625c441b894b04c21bbc4b4819912de0d742ca85f90cb224ec3f887fd026a287c4ef82ed0ad90fce2cf823d048b30bc32c4129906e252c14488cb0dde22b44b482ad11ce199c0cc896f06ba09144b881290bf21fc43fe893b143e277c09a869105db34bc60a8715191d09162ca856e833334cc09cc0d50f9904d650f89d51a5e32ec37e825d039d04a614488cb1cb224ec23f80451a461f32067c2831cbe145c09480cf026a23440cc81391165066609a88b3026a397c141812910e2033c46889910472263c4aa88430a2e1a1415688ed0b6a159c0cc8d5715e225020ccc2570cce04a43f887fd13de287c4ef830b061a08d40bd8e210dda1c0c5a9868f0ae2289a09ac13505da0a0c0948e5f0a2e091432d812904721fc43fe89ef143e277c0118e5706160c34041819917b619145a28706848b04d417682830252397c28b81398cb61fc44f78a1f0046395c3f887fd13de287c4ef830d17b61ba209ac2ed050604a411c81350cb61fc43fe89ef143e277c27d41358dbe0fcc1768283019e09140948e5f0a2e04e420181350e111f56206847f103d04d63428d57154216b4206847f008a0e44017830b026a08cc3ea4709825224dc4178d2b0b6b08e433382570b69100e09685950cb21ff44ef830b061a3054119823502ee05ec38485950cb21fc450f8e5713de008c3f98a710ace24441ad84030d2232d4273847508d224a46954139825208e42d18659185e1fc43fe87f30ff627bc50f89df13ae29c43af80231cae04e240fc30b061a08cc0bb87d59556130c59546df847222dc14180cf048a04a472f85170dbe383c022847f0cb61ff44ef830d02ee043236fc23912ba212c09485a30cb230bc3fe87f30ff6277c4eb8a710ebe04e618681390dbd0fce1768283019e09140948e5f1c220fcc09485170cb61ff44ef8129061a213c4b087f113de287c5ed86e911710666041868f17de08540cc43f387e616442ca85a315420c2c1198997128e11fc206804514c207a463285851bad0fce1f988b889f7395c011830b061a062c0bd8e090e410fce32c87f3125e1fc450f8e5713de008c53887fd13be08e460a830b061a08d40bd86db00c61b5c3cd87d508060fcc34744038c82328419c85db0ab90fce4978a1f0a2e1a4427383f30bfa0e842a58a6909f60cfc20d8c5f0ec50fce5c88947124611fc1f5cb690f590bb614180cf048a04a472f82ed0787349446b42ed91ae0ab445e866705da38c434742ed847223542f582ed0b22168c462840d008a18d468f8c6485db235c15688bd0cce227411c88d51182207c46385170d0a19643f887fd0fe6287c4ef8a71182a0c2c186821502f61b6c03186d70f361f5417685fd078629a412f825d17c90bb62b38b911aae2312122c85b025208e443b865b0fe629c43fe89df0fe21ccc156885d10b2199c12b89a3139615242ca8e390615033e18186851cbe0bb412283eb0472263c14186ef1c5e26346ab80cf12810fae12282ed02520a0c72f865b07e60fac3428303056a1bbc717889506ba033c2fc888687d71fec3af87fd13be1fc450f87870fe6395c094830b061a08cc0bb83eb08061c26555847f081a130c66b4403905e229c3778235127a34ac71086670ea22bdc1a98847169e02fc69943eb8b46395c53889d7025208e428b813907d61b7c37784028dbf05ec0c583330b462e4411a8e210dbe1b3c1b58dff199202e4603413986662bec09c8b3c88070ccc72b88a31aaa22ba1f9c2831cbe04a417682450cb61fc450f8e570fe6275c3fe89df0ff204a411c85170d0a0c0c15a8897116e3054185830d0dde08d41f98e2f13290fce0bd823910961b143b7892b019e2bdc2018e1b194204dc09c83f2848b0bb41418e5f10e208e443a81290d0a0c0c156885d0cce091432c87f10ffa1fcc50f89df14e21a3c18585eb04662d5c4398b9119c22192122c59516ae21ca0ccc2450e120662176c87705da265c69980d50f5926ee007875285070b045e18e3517860efc5e182c10572397c7308129056a0ab472d887f0cb61fcc4eb8a71050626ec47642838cb61ff44ef87f10f0e0ab411c88f105062bcc342840d08fe397426984c3122a177c6ae806f0c0e145431d8543046605dc1894e5d88fe08e415688f1081a14ec2738ca9069a17e24ddc82311c6397447089bb06662bec25d84b3016202e419085629cc32d445e14e5f8d0a0c0c003802110d539762ca85a3163e250a72dc85d15e623a25e1cbc312e5324e64987f09cab09bc13881cd03962c12729c593198939062d686348523032427782909c5b111c6ddc3451b7533162f88686992b164c6624a0d8cce0444279895305390a461488767141a3252707c93b047225125b1c78716c534c612b876699931b143b7840098cf03244f7878718cd31de50f89ef0cce31dc3814c6799921d9a1fcc0c913de0fe4633827499771ccc4ea8a1f05361bf46978d30990b011463d43eb8dde20ea176ce1100421b4c43b82ed0ace1bbc1ae897f0cb61fc42fc89470b3a0d3c1f545f988fe16b42fc42ed85da23cc1608af685db008457b82b905d92bde01086ef019e32ea013c027004a15e2513ce2d0ec516d64d1873d182a0c34185817b046a1aec031879f0fae1c5c1e188110e5e1ce45dc43c38d1e1a442fe83a10b6e16d427d89cb0836) (ReplayFast.packedGroup 6 0x14630d811901da005444c82ab11e622e403c8991083624bc4b08851109e008432d87f10ffa1fcc39989df13ae0c341858bf50322065411a8989038a014471e82ed12c602fc077834d08260a0421f8afb03c2077c19583b880f301e4050c99b047a0c2c3a08a1b0cbe167c4c8407990a234e44bf8ddf00f21cdc4c4407990a2239428389f900f202842628ada823322641558961109e235c497811911e5028605084c513f1014627d80508233095c00a865b0fe21ff43f989ef0e66277c4eb827104de308c186830b018203bc1088191174a1aec53d8c25053a046439684910879028634d8605023601e626a8c1a802b100c0508021051a267c33f82b90d2e061c05a82ad11ea22ec15d8c8b11b2267400a84ad096e262c34189930b9a114458f899906ba16542a4865d16521ff43f989490d8e275c20685ad01fa1e0c0188da2802b0af41468403083602d42b6818700420284499896510a62d9c3bd87850d8e1c1470980fd09fa050c14b81150526005403c804d0aa61d8a34bc0a100422c1c4cf44fd830e02d409f4403814200844cf82b90cfe100c39a898089d3103429d44978b4619744e08d7c8807008405088d90576282c47a43e780fe27f21dcc38d128d028614680a086d302d425b8b1886cf23ac15d88ce83f310645db413583f209f2057c2bb11ad02860508135015d0d8e2cf87f90eea1a1a09ac135004219fc35e4135826a0d8c15d82b508360ab447586df10fd0d8e20d88cf0cb61fcc4eb8bb71a4907c60648e3c82b70ab443f413580420ad433f82b90d3e1a7468384e7055a056c43e8135030e0f9a0adc2bb01922e5443f878f0d8e384a09ac8d50c0a0da45de411b876e100a057c0a108360ae408d80af0cb61fc43fe87f302b61ccc3638c171c2638f40f88195026907c60f88899125e2584427836700420af40e241f18322090455141c593ae1b5c35d879319821e7c12e84fd0cd6125c38781c5054104d66378aa2815f266c08d86db0c9e02bc44c80b5026a384c37986f515da1e1c4eb87fb169e1e0c32e834d06c6251c4c88daf0b2a265a057c6db0cea19dc61083b90ae20afc15e8661023624bc4b0884f057204b427d8989032a196c55187f10ffa04d439986c71c7a03dc07d84e9015e01fc51c86d714f607c227dc6750cee30844cd885109f6139c34b850b04fe02fc52d87870fe219742c88a011b011b7e32d8a45176d1b6e08d86bd857204d44208e3c897b0d3c4a341358572305a028c99b10a2114421a84bd00ce06ac209869d1a0e181461084d500a204d43ff411b91ae0aec47980c90cb6046c3fe45f991ae0e5e15d8367855623ca08dc6c71c260e5a050c2b90606046c050836712fa0ad444781871a3a2a8a1b3c0210cfe1a7c34e84e70c0a0ad444785f912ee0d9c51145f99a0e36fc1b4c5e109a62b02050c11b06d202822e3c41d08790f9e30d89a5162222721b4c2b905760f9c1b444038022300a1f3c0210cfe1cd21b4c0210cfe2b4446781950d3e349c27383670a3d064e44c84d51311046e05082bb057225fc4fd88d681430da42b882b9014223a456888eb032a337c588889e8143028471f857105721cd2050c369055a100c427896111ae262416182c5032a2eb41558b59047a22643a08743016a12dc1f386bd0f4e2c040c9851f0142125c3a2811a880715c415c8ad11c7d0da615c85c706d20ae42da84030ae223ac479869f09ce196c3fd82b50f4e288c43f4403855a0ae44fd43699c5616d420188f311c6208c1b480b51901100e15c85b50b8e17e42018369016a191615683968bf320fc0ca86fa86d30ae42e3857106d223ac47981950d3e1a7432d84e70a1a18143fd89150f4e178412a851e86d32fec1b48a4317ed0da616282c30bf2391c1b4865b096a0ce45374369832a0084553865b0ffa1fcc3fd86c713ae29c43d380fd17aa01fc36d86c514721c843cd876f0ba613fc29183ff06d235f22fcc2ad1311171e2b88ad10b6b25fc15688e88ae319b433c88f28adb057c2b6456f95f632245e9415b82b6057c71e45539472154c4f2456d82aa056c5dd4283929e0a0a27dc40909aa13ea0f8ccc1023207c461f44fb8d42150430688e4897b1a7c34e850b1b4d04d62428a010269100e4a8839f832a30041b3ca9f0f490bb671d8ca8824b12940924283923620ec51c41f98b8e07e20bfc89b1122225c44a8db5111d0086146865b0ffa277c1cf830d02fe061c185808306ce1fc450f82ed12c21fcc4eb87330042145c42788f3125e199c3478691042a0a0c5e28ba5015e02dc4f18a7b04ba2a2c14e439f86ce0bb416088f286cf0bb41b38397855622621b3c2ed051a196c3fe86c713be061c709830d017e0ae4163827f11ad0bb61768367056a205a1b3c28d0cb61ff44ef82ad05da38dc185823900421fc450f830d010605fc28b8367046a395c3f989d70e662e943bc828308060e5c1cf84bd1869100e6608c8107e709740f689ca8507395c5fb828286cf395c44f881b0cce2dfa176c2ad051a196c3fe86c713be061c709830d017e0ae413f828e85070d9c3c98690826b010c04b4129819e04a444682b5019e25ca094c0cf10d60a0c72f88ad12da25cc09483f312e21a1415688e70cce04d446582ed127616b43ea873d1346159c6ab42ed84ae199c1f985a30cb21fc43fe87f30e66268c4ef8a711396))) (q (q (ReplayFast.packedGroup 6 0xd6c09384a508d51d161ae838d0901128e28b88491bba381469e80670caa128c3a2855891472664439801512de022c44a88b5114626544d48b0e9147094c439801512de065414688a30bc2177c6a18db89147094c4cc88490d0635d425684d91a7a36e4622881f09fb139c15c84fc8fdf022c3ca842b056e16cc6d680a70b921fba43dc2b1132d0b5616a8a0c90a703546f28ddc908f0a2432d41518576095c14489df0e5e1ce46d4830d04de0a6c0a88211010633a44d3484380620dc21a1c01b0685210602280dd14911c3633381ef0e1920fe21780d708cd20e6333829d139604440898838903f19d469b869c900f19d462d434584a6201c26784790892113c1a287d5139a16ec34e869b0a1610ac15882ad103e0be403687de903f11e4224842b1a761f7a403c479099e2cd422447ff8cb227042ae43b7876e00441918327088d1f56385811a8f6b0b4463b479f8cce30f222ec45d06b11e6e3d28a148f27106c6214761882218f22b0c1670ac11cb62638dfc8e1309f45a589628deb02d463f421785a60a6c10b868e8bf30ea41da85e48b8b0ea4155c3b50bcd084e3da8afa8383115c22a80cd174105263468693042632820a3c1c1011625643d6842b028e11f40228b770891051e155808b023a052452c865b017e1fc44f788d711e6051c61441c1856a022c0e0828d11fd07060e088768ae316a459d411d823a2af226dcd6f021113260158c6a828f022c2fc411d88e211ec045814706560f4c1a383a9056a0abc26484db10a2047403786130a2224c46ea411d8fbe37a40a68807023a379403a44db805a077c0ea8de9029a201c08244c99c8a195c3f98a710dda1c241448d0b152e23420ddc8cf051224120a3c44d056a025e21587ac8117132469d808b1a7a1132045cd3b0992136c1a283231a7206ec69e82fb0892361403a846f08fa0e1423c837f0116075c0ee84a3012e051c52c857f04f200446e485c481170a040f48d090115136e15584c907a60d1c1d483c9037615c2264c4c91a7634f2264c14909b61324268812d0ec20bec0088a590cea0e0c07086550946170c351872d0de91d861f486750caa34ec194472d8292136c26484d11a761cb4191801114b219d4070865509461d162e1869a8deb0bdc215844d08961bd43a280e1029229623a2c4d10292296406a84868deb10ac22684db0992004433a86550b861344225846f0de91cd60b180e68e5b01ac17d83228e1326444cb86fb9b12196a376ce4d120d1b6654b88ec870719d464d41bb855e34e469d8145029637a44728d3d089211343ef8a5905f603840dd8487012202341c1834503d209e40eb84a30b8a15fc6e480108aff19dc25544a38a22128c1da8d5e8ae30534095827f050234ec4b181dd03be025a2a9c1af1bf2001a25ec34f0b3a15e21f3c5530df90e5e58f81d70de6258c58a8b4b06b109661f18d790bfd070636f82591172235c4c48195097a25fc0648c8b1336213c49789610382196c55187f10ffa08d44f7878713be1b1c4d9830d01f603dc36b82b9072e005c44c8c5f07ce02b4139835f0d520d640e589970b522dba25ecc8b1336394415c82bb0ae212f20e0c191038112f634e86050c12109c6af425991ae22e436f830301da15fc4bf80c9109e258432d87f10ffa27bc3c389df0db205dc0c3889909a20e5c1858c670ece09d44d8823504b2139c5e2853f0e2a11e425e81d08db325fc32d87fd0d8e277c3f8878713de0324427892f12c2322c18980fb01ee0c344cd823b046a005c15c82c50d821b5c1f38c5f06be09cc1ac81c9159e265c1a781cb08b2108c4f1467984ae0aec6d0457f8e1211b4283842708ca36ac36c8a310afe19e46e1867515a21a6c4e8816f045e01d233cc46d0a0e109c23286fb0a76058c376457f8a0e19e4568869b0caa0bc42e1857f0c291c262368507084e11946d586d9188a370c37d89ff0a76058c1ad84131be22e3a37dc46d17311bd6288869a8de7075c66e46ef83c22c52376c09303691ba612b8a328dbf00544b946db993a1eba36cc46d18b91af612b8da08d2f312c1a1456d8cba27dc6d041c588322772028cb5b0bbe22da00ac28d002900862d1865d0fe6275c53881c4802b0084028899f164a00522b0c4a10a29154e50b865c89fb28b41864051851a014227dc4110ec1135614081e1071901460288187002912464b3808d03d110fe195859107190dee6ad8122854b11ac1bd835a81df16b457040e595a2141c5ae822f188a36d40ba80e5052e0be4077816f06b611ac216811a81cb05d42838c4515a2114417980e5098610b415284aa82eb17840ba4015802a3942028c28d00a105fe1e6841680a305fc0288015177e3942201cdbd0bbe261a1dccb4d0bbe263a14bc16505f1014615a805082ff014415a80150cb61ff44ef817f10f6225a0bfc02100a20ad432d87f314e219fc21a817f110e0ee420685ad11262b8433d82971b6618fc1ae81e307190a5e2e685e1139e222c44a85030c122d720bfc021056a196c3f98a710cfe05fc20d865b0fe6275c4498333154a158421d417f8c36145c33f888f02fe141c62288931596173414b86828773141c4ff8c45052f134c6694293855a095c43f41c58b460ccc6be85610885046659185770b6e1b62077c40d0a0e3702050c2ef04f9014645c801500a2028203cc1e7012d) (ReplayFast.packedGroup 6 0x159c5d445718ace1722067c571019d0e5e1cb80ce8ddb159c37643838706033a43dc56717810a962b382a48de71bcc06748739716033a428cadf019d0fe61fc80ce8c3f159c30f484d910a033a422cb41019d20f62b38d9c906734cc0674831963e033a416ce0d019d20ae70a80ce9053381c06748259522033a410cb6d019d20766f180ce902b2dcc06747f79b62033a3f3cdd3019d1d9e6d780ce8eab2c9c06746c99baa033a30cc6c9019d185650980ce8c27340c06742238ace088a307cb97019d182e67380ce8c1333940674603957e033a2d5ccdb019d07660ec80ce8b531fdc06745a7905a033a2c7caad019d07560ea80ce8b0b1614067435786ae033a2c6c60b019d162e30980ce8b13183c06745878c06033a0ebc1d7019d160e2d480ce8b0316ac06745598b4e033a2abc5670c29076e2b381da8993163c067435d8b1a033a1adc589019d0ace2c580ce8423161c06741c58ace26a20d3c609019d051e2c180ce823b1604067406d8ace1562035c557019d01962b3835c805f159c30c402b8ace0d6a014c9bd019d007e3b187f0801f0194036806b001e297400f80290fce2052014c06500da01ac3b388210512196c014883d0fe227bc33c887a8053007c032806d00d6003c52e846d1169003e3b38015102a214441082890cb61ff44ef80290056003c15688df057632dc186402d948a396200fc02f005200ac00787c104220acc08e87cd028e12dc0d3832b038a00b432b87f30ff620744eb87a7099220f42408b670162006c422810502ee14944d5801f07da21342d6838c8993003c3e6847710620ccc42241c5828e04b4159806b00ca00a401581b90209069e007811d0f9a1f040a384b710420984017802b034e1ea44d0865b167a1fcc3fd883d13ae1e9c21d81c51445069e007811d0f9a1f040a384b7005a195c3f989d714e210ec32384c8805b00b4014859103d2093c44a414790a2208413081a71342003c3d4865b0ffa277c036806b00ca051c0bb830d05760ab44124147828e0aca0d3c00f10320acc0d38147805200ac082411d8566084423e806b00ca00a4015800f1a821ea400381050372047426e814685670acc41089bb0516196c3fe89df001e01b403580651a821ea4414830c803f1fec3d387f314e220cc00f85d7135e0c842af42b3801e1f0415989ba8a430d4c3aa81d0856706540c482b28993158c4224211842220f400787c1099226ec410828b0cb61fec3d38521005e00ac23484e70a3e06543b342118a42208426489bb0516196c3fd87a70ffa1b1c4ef87f10f0e27bc00787c1105620cc00f80c90ece06544d980f701f6149400b808110e609d4711831104221b5a439c82100da01ac0328829857621ea3b3cd411051148641084c913760a2c32d87f10f0e27bc00787c111a620f44398521107a2084036806b00ca1d9c12b887a90e712b4410800f10061f345ca885109de19fa290c00f0f8213244dd88210516196c469883d095a1ff436388730de21f3437a8521103121ce26489bb10420a2c32d88d3107a03243f889ef00d6144443982b91042003c46f87030d3e1ec2469c00f0f8222d43e68015096e0ace41488190566214245ac02f005628a20c0c4190891031614580c503022bba44ac8450b3e2132410cd3b104121ee4128873855a2142424c80b051a2a7a3f3c47b09911abe2d286568bd308bc30c44e98cda0b9c34f4149995a0524312434585a2268a0bac41100d216b431e8d1309f503be21384710891039620d89b8819f390c43d8909068a234c47782bb0512265c06789850cb61ff44ef8c131761033e47780cf132a22d44c640cf89d2173443d8909068a234c47789970512033c00a896f099e2734560866f1092102444a86af0445033e4cb84e90b9a263443980e5019e25ba072c9cd08f61f9c42440cf868a234c43d8909051210d406789990cfe2b04072817501de106c4bd44e990f624241a288d311de265c1448911130a17a44b7801510e6263406789990cfe22d44ca80e502ea25ec20d80ef1582177c6dc850309d22a944a144e988fe13a2077c4ad098636e4077865d0b22168c570840d128503be3f989d708760ccc4a1840d01dd22d643d8909068a234c6cd87fd13be22d244ac7fd13be1fc44f7887b12120d14469899705120aec12b8da1161a25ec44a846d14d917a643d8909068a234c4cb82890576095c2f4897b124621cc3b389ef184d248e267847b14062ba2488c87b12120d1446988ef05120aec12d8d86916b01cc45a48a38cce28ea0bcc0c502f203da109c21314c92126338866f1b711bde25b86f68fdf0a2c32d434590f60d123cdc71d0f351e5606a8045151a37e408244a38cf60e2a1a2c909068a25bc00a88731146128c4c288491a7237744ab803f16ca1e521a2c8a30fde2634451808b112a1a1425189851212212426783450cda1a0c4a185a3116a248c48885bd143124464888db89247133c1e885e1132a30b45288872922319b46a148a39212228c14689991ac622544cb82ad0cb623bc472c7fd13be2f3a451c999094626144848873114604a2460c015019d228e23d88548947265c48484a30d0a145c0038873051a0ad444a82ad11de1d16160825a8947242428b8999132e094c45182b509463774033803f0f2a035469182ad0502041433d81e101261d1421784770156)) (q (ReplayFast.packedGroup 6 0x259c2f0869b134e1434281894f096e265a176c59f139a175c5394283856223f400a8867073a0e6c1ca806100be016c329832705da0a0c1ab876712ba25544e687dd1436366c51088c6939b167c1f1868711510bb61f083df05d90c9e14488c71066035419345a792ca0ac447e89bf13ba1c2c2d389e7129d169e1ab84270b4e27324f3c2b111fa26fc1ce839b072a018402f805b07c20f7c1ee82b51882279c0c785230f421e1c22a845b083202fc642810893cf0ac447e89bf13cb133c46749dd92ca0e741cd839500c2017c02d8867056a310445482b111fa061c1468c8b06fe257415c8602939b36ec22549bf88fa11e4433828d073d26f626189a69377141c34d49b980ea092c2c6863c936711fc0d88544829330cc0a44119801604624d1c2d11771085e3338216931b05545ed46b7804a1ada4c4c47913190f9e2cb83e686cf16b44c4424d88ee0d9a0d6c1ad0499154e23c89a28a8701a42a94517899e367a240c5170901120e28b84828373145c0dc44e38a2e138a270c51709c1121e28b8486882b145c20a45138a2e144a288c5170a21001e2a180068a7b14f400345418a82001a29fc53f000d14ee29d80068a8b151400341af835e001a0d9c1b3000d06760ce80068343068400341a38346001a280c501000d131626280068987130c00344c18982001a29ac535000d06c60d880068a5f14bc003446d88da001a23ac475000d11ce239800688ff11fc003452d8a5a001a29bc537000d14ce29980068a7314e4003440b8816001a209c413000d14c62988006881f103c003440d881a001a295c52b000d14a629480068a131424003450b8a16001a282c505000d140e28180068a0f141c00344098812001a266c4cd000d134e2698006880b101400344d189a2001a0d4c1a9000d06ae0d5800689af135c00345278a4e001a23dc47b000d133e267800688f311e400349a99182252a4d3c0110e75268e328866f0ce226324d0c3570565262e4c588668ebb1d741b54999883632e24cbc41b0f151d661f183df07ba15242cb83330eb1261e3c389d508aa191c4c3498b802a252a4c4c24f167d261e1ef83e30ae9261668d897090e70b4443949838d16147a2bdc57b005125ae27d8d47104124fe06a85b2920b118c350802b034d19063208d8291d717ac26448cf92b6112245ac1ad0dd522c62388abc8c2b160430a4891951a392c4ab892b165a0412437c6f3103a01141ac480183ae2d2c49588308f8308742ff43cf879e0f2c1c94379834e1a721b3c357107d0d162388a208533069c34d400793122a1448282ad11d622c44c1886f119e001c03981bb93ce366a003ca85068a21bc4678007120a262415683670376260c3e088b111d622d44488299130e19b44c285830c06069c2d585e113a20be44a1822b122607a41ae837908290a6612b80990b2a19743f887f313de29c41378271152e07340e580bf053205dc0bd818b020a20040228337127d0a6612b85950cba1fc44f7826f039607343f98a71152e15242af87fd13be1ccc04c8309132e08ec0ff896b05320cfc088880090df260c1a287c1131222c4542890501aa20cc2ca80070cda3774140827f007e07740f082b9020a05dc04987d5130e2b8431f806d0bc2195421880108fab08f45898656868b22c41a289830b3e2a14482886f0faa22d615a89888fab2efc58844038b060d721cbc46f0b1d0dfe14688b4868b2a14482886f002a25ac4c482ad12b60e5c4678367150a2414437801512d6262415a8bbf112222c415688eb130e0a343e08983068a262c1298997130a160c0d385ab0706178420189430faa2b8c6fa863d06fe121a4cbc2570b2a19743f887fd0fe627bc39989df14e209c418489cf017e07fc52c810f05310d161468667179e1cf43a08345143616546484397950a24144c482b511220ab447589870f8226641cb899693332624542890510de00544b582b511220ab447589870f82256c4cb866d0caa01b441e83b50c0a259c3778d3e932f21bc146898b11cb239432d499594ea1a7a4c6cdd11c59172e337806b0b0e172a41cc3f310712106420802b19e92616336897692f70afc0bd830c92ef069c2c1896692df16444b3c69d0d3618dc6f081731232088449182f88af720c401f892a8aab27542f88599069e15ec2aa49638e46297a06cc0d900e924d61a78b4f1a8a2b2a01cc039126909361268b548f2b17344e4400f801e1e522a9c00f0aa50e5e00783968e13003c3844491801e12424adc00f1a7920b6007882c904b003c4124957801e37e240ec00f103901c6007807092a3003c50841d9801e07624a1c00f14010c8e00783228653003c19443b1801e0ec2498c00f15290ece00783b2864f003c19343a7801e0e9a495c00f137d24a600789669247003c4b14919801e256a48ac00f1231092e007824a9223003c57242dd801e0b7203ac00f00e924262798bef0a3d23be237846291a7003c60147df801e0c0c1d287530d0a001c1d383b10766234c09443a58f5a0a343ef83a50cb51f7e3d8800f0cda300a1d2c00f0f5a00543e687fd13be0c9c19483a707620ecc3ef83a5179e287448a48d38a2e11ec6e883b6916b2a8458648958b5a104466a4555869e16742f88d6b017e33ec2aa48858b06075c159469589ce1a522f4c60d05d21a822b3c5670bd105d62b381748b93) (ReplayFast.packedGroup 6 0x95c15d8059047623f209cca89120202844b4835f005625b42ca824512e627fc4ba8253056a0ab444681390d0612b40c58d5b0f99062e2738507031e32f209cc9990d02143421684ab1ab62652050c35f12da15240c589ff12ea02844808c3705ce02fc13e81c9097a1f0c3bb8c1f09ce13a44b940a1831627fc4b68549048a186c45680a1051a21ac09c81c9072a12f209cc139050102864ba834f06be16542a4883707ce2bc40e487f101420a0413e87330f0e275447380bf0572248c2ba8c1f08b201dc10d864b0c860a7414d815903de09624ffca89134f269c48049dd825226120c5c96d119616542a488ad13ba2bc43f887fd0fe627bc4ef8a71151224044b982ad11ce062c395c3370ac5062e48b8257057609c44b980cd056a1cac446818b047601624eec8cb051226165448900848b091447382ad12e5259618b810c848b2a244b2897112da167c4568901130a277412282bb1196389441849dd85120a34465886b027209fa4b2c97112da167c45682b9151224044c2896510d609144ee89fd970227e62eb8d8c93bb0a2446581391065259645689dd12ca1b7a4f3c113022a0a8a4eec59f185927362c681a705fd089615f8224937f157c2a38654937b068c0d9807493731c8c34643e187c2197a4d4c5010a75269e4b9896512e60ab447382c106fe04a24ccc5e11c2d265e20683908c0f102420980750fc2181c2ef8636873f16b41cf498b8a0e1a7a4c4c50b0d32261e4a1863c92c7258c5d14965856a22324b0c4c309a612a24aec4a50a2525560d981a31371254608980ad027d0bb621382ec929f03bc50184da9297278c360483980d200bc31d405b80b620e20a8c05b02a124de02d8bde923b016c5e4411980b60462151c05b0545244602d8cc891fb016c72a48ef80b632c2390c05b0e41026e02d809a91c7016c650432180b60c82463c05b1b251c1e02d87069153016c615488980b62472433c05b1945013e02d804e8fd3016c63142cd80b60b323ecc05b17951eee02d8a388f57016c3f4476980b62f8a3b2c05b17991a9e02d86a68d67016c35946ab80b61aaa3aec05b0ed11aee02d86ba8daf016c36b406380b6018a362c05b0d891d6602d87648d83016c360473b80b62c12395c05b15611b4e02d89fc8c8f019c20585410a8a11d428a460b8a1215022d3c4090a8915f61458b1889532a3c00887de894f103c1c5449f89421caa233c4a7095219521f1c859002a22821f0ca250a3d036e23980450362042c18c80db00e10f7e4a8892b170d0f7620781b3000d0e76488853a873711bc6b983570c16127c6dd439593aa1fc472c43278812133429d405b80b62582176c35711dd0a0e29f80930a75016e15888fd05da169c193895d00b6133c1f089a912ca017e2838c4480b70bb415888fd0b4e016c283896513520ac447e82ed0b4e016c280832712ba0f8c1418427194a119c1958061126e167402f40619312154c2ef868280bf0f7c1ee875d0cbd016e1f185a714960bb4193895d07c614ec206893705060e741cd839500c2017c02d875887c70ac447e82ed0b4e11d4236898a87c30bb426989bc864f0a0c15888fd073a0e6c1ca806100be016c1f183df07ba1664454823d064e1eea176c6470b4e0a0c1ce839b072a018402f805b07c20f8c1ef82ed05120a34463886710820ad4575894b1882072439d86d3144610bc33f87a10caa27542a3857c85db1eac3fd87a71802063c17647ab85060e741cd839500c2017c02d87d88b4f253c14187ab0b4e1fc432b87ab85060e741cd839500c2017c02d87aa8fb319743d5c59518611d664a5875918611e2e267853b0ecf18bc34d446785120a342334647856223f22d3c3e107be261a1cfc40d0c7d0c9e2a48c3085070e7c4b2878b12ba180c15c866d034e1a6c2d38867073a016c030805f072a0e6c15a8c41056223f41418507031e30043d087ab0f0e277c60982890ecd0a0e1418937073e25943c5895d0cda069c34d85ab0b4e219c1ef83dd129e25542d187d912960c9c20c86470fc60cac5e385cd0d0635d428884ce8fc72b8c225851108f50c9e14189370b4e219c4a7839f12ca1e2c4ae89550b461f644a5866d034e1a6c2d582b111fa0f841ef83dd14fe1154195878715c61fc4288865d08f6133c19384488fb30f841ef83dd13311e2e2d38867050624dc15688e3056223f4454823d0b4a30243ec87e30f0e277c6d48767918e0f841ef81d710662bac05f845b129d169e1ce805b00c2017c1ca839b050624dc15a8c41056223f445481870b4e25742d28b108b4f0a0c15888fd002a252c076839f12ca19b40d389770d361a042f085df134e10a42868503090e2322233c8c710aa219a1cfc283126e0e7c72c87f1143e2fb433382ad11c50e7e1ce839b072a018402f805b18610a0e2c0828308ce253c15888fd0b4e252c4df839f10ce1c2c3b3844b105236ea3b3c42b15d10e7e1f083df051a0e7c32d84cf0fe22d8c2244467856223f414185a7129626fc3428357084e119c50281710e16112428984ce8b4f0ac447e8383886a2302141c2b111fa0f841ef83dd0b4e252c00a8867050611fc23b894f08361e2c25b82ed856a2222141c9650b4e252c141866d070619542a389550b4e252c4b2866d056223f41ce839b072a018402f805b07c20f7c1ee82b511523104176895d034e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331c408877b031a1ce421e80b900b5018e022847d0219015e02b800505160a244c28a55000a10ac144868500f6241c48682ad11b6199c12b8d291022202c39c8a1b053a195c5a18e59021e1644485806311f501ee215868505520ac44c888f30cce095c694881110161ce450d829d0cae2d0c72c810f0b22266c4a380638156011423e80d3057d015e00282890516015c4058a1b0cae1ea4544895b0ea60c8c3c8844b0b4611f451a40579a521eb415688de800b00146134023856a266a002c29109de11444f78787143e008c18e89b1147a1a4c4a980cd0c86199433185eb04de196c22a81c904361fec1a685730ebe1e9c1ae89250b22146c02b86c500c6070447186cb0e2e0f041b8803b000a074202bc4ef143e28f432d87fb0f4e19944f7802308a21e1c18e86930cc626c4066895304de086c32184550ae6249428d8523039217ac1a6835d0b221fe43ba875f0ffa1c7c06580570efa01f40c6807b06e20f041d186b30d4e1d6431587970f9612fc19983350bba278c0de8202810b021428d405780ae13bc228865f0fe21fec3fc8787143e1e9c3ba831d147a1a4c3be86430cca198c22a892506a6146c3a787510d561f441e2862b0bf9201e0d883188efb13bc3be47c790ae1ec623d885486d71cec66186d68663161431c42bf900a239a0b6c16d13250806224844d08f20d1a0b6cb3302da21e400a8975133e0ad444d8187055a23d445d833112b60a342ca865d153a272437d837f0ffa08d411d85d30bb6080419582bf0e0a30ec2268115095a0502198c36b10620ae40b688791666267c15a83308cf30aec12b89f08c3b11b4525436b933e05b443c82b1121e236415682b511ea226c15d837e86630dfc44d415d869e152419987f10fe61fec3c389d514e21d7c5e98b4f0dfa15d45658a4f06d6057410d8a690c3a096212ac3ed0c3a2ffa0b6c255129201144c9816d13ae1fcc32b8b430cb616544ce889111b20a24599416d84aa252433c89130cae1ff44ef804502da0cac19887b1133a04340bb85430362243c4cf82ad11ea22ec03987d511b20ae448a47b18b5a10341c94331933e0cc44ba8255129219e44898d71113612dc0b6832b008a264c158890f055a063c45d88f50cae1fc43fe87fb13aa277c3d3852507da0e4c1c585ad0b020d343e3899d0a9215e403981c915d6236233cc2551292011423f8d711136267c33c88d90f6203540828543036d19e615882ad121e19e447a416d84aa25241988975100e244c23f84771302267c20d82b502da10ea489c0450b22264c2ca859f133a201467688e7821a150c03a480583aa2012448c1d71aa22072403c2551292201c4c9886f95661592403c045066225d4403843b0836260423b810901ae1ec2403c5cd066225d4256899f0cfe1a0a12ac33112ea264c19985a3100e1fcc538899f0cfe20dc2e68255086d20de2d18baa900f39644c947c38f0227845c847958b06075c304443793ae29c421d8437088516c64eb8a7118a50d162ae80b901620c82198c8bb0f62264c49983310c0e21541a280d5121e11ec23e8981106625242ca8549069e39643f887f30ff21e1c4ea8a710eea2d1c37e8575139e110410d85db0b621dfe35587308663256c46c8b31121e1dfc63d847b0662267a3bfcb310f620114524847d01a6280c086814b0a8606e4267899e8cf30aec144825a8c0f035444842fb81aa379417d80748c07133c34144e98b3a2bc41a78c92835706ac03a418b8b3a062a19dc50305310916007824512e60cec33c828d051221ac09488cb12ea37ec41980dd10dd0cee274833b13ba25d219dc60712e6003c122860305720ac415a833b1201181e2748973001e091415889010252181c4ba467985622402274c4e9048a003c4b9860712ea0ac44d346078b0619b430182990b56140c4c489430c0d13a64b9800f048a2a2448082b5055a2234473874512ea180c1f3c2b906fd088626184d30fc101660d18509000d003e4c282210d0a003c435896d0b2a091414686df04a613a432e81950ffa1fec4ef87a7061a0ae402c83ed0a4a148c25684e70d0618bc3504059801e21ac146824512da0f9c02c893b0b5a1e5431f44e98442003c435828d0dbe0f9c1228059127616b44b685950a9210341cf863d13321a0415685eb0a0614ec47384730cba25a43f889ef13aa19e42bb88cb03921c221f3c221001e21ac02c893b12da165412282331286093c480828d0dbe2a740bb8195030e103428585170a8105d61288174844327fc4ba400f80b224ec122800f08220f9c1108ddd12e90f9e465824500b224ec4b6822112ea2a24480828907ce13a44a143e7808a16b40f481db139218346a6422181da2772007c0ed00b224ec122822112ea04a448085ad008a093c1b3863d0f9a1dfc00781da8443088402c893b048a0f9c274c24f120208cc02287cd03ba338c384817715510f9e02285ad00de07a43e681db01aa2b12110c059127625b42ca8549048a16b40228943044218f40f480750bd607244f9896a844316b448940a18442201a02cc9850272232c4b688ad014221ac02c8972814302844b4896d0b2a04e4465828906be00ac32e87fd13be0f9c1448973056a0ab44468d9711cd0f9e23a883f0f990e5629f83cb000d01661448b7d0ffa277c3f889ef0b2a152448b82b5055a223447381870b9e) (ReplayFast.packedGroup 6 0x22c1f247098c4203b429e848718f5188645386210f1a34b40458b148c4319542a386cb08e220ac4598859089a168c14683e796fa0cac64f4225914209e44568573044a22e21c1cbcf113d0af62678382844b216414682ad180a227c0c3895b11660f9c2ca881b0cba1ff43f987fb13be29c43d38a97139e0cac225844d08f212b46098ad5044a149415e80870c421c821f3c3e710610e0e23c88ce84f3228421a83e30706230445d8dfb0e120bd44918dd90e2e09e43c68d23020a11dc459809303ae07840328595071a195c1958d888e2f0f8c1f2878c8e130f8c39f827e87070f8c21a88a1015611441c188bb1a72377401f878d1a460354240837102091b660eb87e68d97112426c84c7124201ac32a46c592b631ea33fc7c31ac10f2665280d107921512303c173074517f62638671085223222f9c4c715b916a626788c8844f1a0440a82270b5117b602580490bbb095c02d45b3937a0c622bdc175125514f632a883d0c05022e215808b0cda0ab432a806d076a049c52c8279103d05a60b484aa894b1fb4100445583ae160413e83bb85ca24ac0388b488763120455b438f8caa0ed403641118b5a04421a5c289055a0ad40fe838f0696167c44988b3031e322a1c7c2ad051208f468b8c05113e167c49c41fd8512225c0fe88f08697197c3fe89df1b522b5443f42fb8a06130c2a042db980a226213dc47b13c908c61a68cb3169d078e2a181b883bf103429e41dd835e1baa0c5cbfd17e61aac6664111808a11fc4cb40dd822a04443dd40ab83ba03741188477015600ac41940ab83ba078c0c58b1503a602aa0c5c1e303ba037413d846b02e608c423881ff0f9a0ec40c5851310323794491418b83ba08c423b80dd0316040c419418b83fe12dc0ef81dd046211c446080dd04f611ac419818b02d909ee0ee82558ca210bc4694231944207720ffc1e303ba037423a8aeb03a6075c08581b700ea0f140b9802b1709042e01f81af0215078e57981dc83bf077406e81d910660a0413f81d3144211dc01587a90157288423a80dd085e0bec0558d5b02d612944ae85b3024d07760f181dd07ca0c8a0eec1e30646078c0ef8ddd007e07fc1e483d100ee075c03281c9115e25e40ec890303c2077431f823112fa164c11e85d704aa2e020ffc34719ee0d2a0f1c1e303c207fa12ac35f0a92246c41d87f10fe61fec3fc89d514e21e9c3ba8d0f0af2157431585ed0be60d4412a83bb0e9e1d5c23e847f0d561aec4638969095e302a0f1c1e3046308c40ef8ddd00ce25e4457827b12fa250c01f879d01aa24fc6918853020a06bc04984810c7e296441e8467024d09ee01f893d03b2240c0fd879d035e2d920fdcb810fea11020f1c1df1bba078c4be897903b2240c0fd823183ae07fe1f2879c83f701dc022835f123620ec03285490b260e3c1c6847d08fe0fb44558b8112d207243f887f30ff6275453887a70aee15e42f983510e9e1d5c3b486bb118e13b429141e383be3774384889500ca075a0efc1df111e0ad44bf41df83b2240c4c080ed025225e442a847d08f61e7449e818f115e035452c85a31c7e20cc087865711d21fc43fe87f30cce0b0439989df14e20a7c18781ff139d051601f8074820728d40ec88fb13a603b40a2803f1bba2524094884110aa24f4081847b0cae047c3f88b7911c1051651a81d911f6274c0768145025225246ee893b01aa00ac691810510a6195c0bb81af110e1fec24084b70f4e22946ad414593a628d44a080d503b22964082810902c211ec32b87f314e205140dc8543152e24fc4a3832b15c6049a0ecc45503c609ec01f892b01ba035405f81df0af601d402281d90f3a0ecc51a859d069e195c3f88c9d0bd608c416d81fa88ab115406a82b10f5915ee1728cf88ae711f442a4569865e176c5e3455b878211ea22aca8d12ae041213dc1df007e24ac13d43c5808a11fc08543c18cae1c8c5d943a3893a14420ecc8250af6075c0ec80691062181c57582e707660ca430b86c886e306bc0d0807486cf005421a81290cfd0d0e23a898b0d360a0c1a1853e86a71a6c34f8343924624641178296866b134c2618c18863b06bc2078006857f08ec11a86c08523150429f840d0909099e28a854084c711e4206854483e30ea4204854102e614520e8c47b099e280a069c47f170503362068634810b0a2c0f8400580ae001416882c701a501f6042851e80af001416382d100f50016002828900ae199c03e807b855a0ac446d405780f6015c002828b051228f4408880910162b1c3978a711436195c2ca88710b2a25042ca8045038a25b4483836708fa29240e4895b089602fc1958d1105521b6203dc07b000a0a2406686570fe2287c69480d391e60aa448640cd80f60014144807d0836015c00284ef147a2024407877714b6387413185690e1d015e002828900ae034c03ec1d1121901ee00282890199015e03d8057000a0a2413387f1019a251c72c899080f70014144805700f601f413382b103a101f6002828900ae01ec1af841b09de11443bd87a10fe2195c06981d1147a20244078777063a296c70e826306a61c3c3a787510e9601f425784b50eb2152c4c841d18cce070615488f281a700141448057019b0ac403d407d887a10ec28d855b07760d0a03dc41b09de209c47b890d181a0ab425b88a111b6199c12b8d2904ce)) (q (ReplayFast.packedGroup 6 0x1fc44ea8003031e1ff44ef830f0f862a9c3e6832f0636009c3fd87a70fe629c438f81fb139e174c3da86ab0e261f3c10c81bd040601243dd88ef02be1f04291804f86c215d2001c5a30cae1ff44ef87cd0fea013c11a85490fe227543e18183032a017419b831b004e27bc276800301560f0c0e6827504de028c62f8e00830713b4188404f8f9a0cbc199831b0a92168c32b87f113aa009c3fd87a70fe629c4027857506c2060c40d852503ea12fc3cb880b0d65060e2d186570f9a1fc44ea8549009e15d41b0832f0636009c3fd87a7037e1c5438c882b0eba07d40c181970d8107d62458524837f168c32b87fb0f4e15243f889d5004e1f3418d8333065e1fd4027857506c207d42bb83370fe629c40df8763091a202c35541f58ef207d43558663097e149428d8183118e2a1a246c493091a146a0dfc1bf18be073a0fac495091e146a0e1c4eb192d013e0fd85a30cae1f3419787f5066e15243f889d5004e1fec3d387fd0e3e287c3f383a109da1a240c1819710360964027871b09d619943488307058227542a481f50406070c0de8763173e12341b0851a8d131f342d186570ffa277c0fd83e7061913b6144828d078602ac00143e78b46195c3fd87a710760e842a487f113aa009c3e8871509da09643458689058e147c291848d06c21d8c5cf81bf07cd13b62d186570ff61e9c3f889d50a9213b4412851f0a46123c24683610ec606fc5cf47d18fa21f642ff483b9ab20fdc245c48b0a4520ae32b87f314e2202a412c15f058a148c1b083e69037060c0cb86d6902b1aec54347e783f6168c32b87cd06360cbc19985490fe2275401387fb0f4e1ff44ef87e70ba620462d18b1c901f0a2463a47e78d561acc3f387cf0f2e08ec2ff84bf14561eea3fac5a30cae1fcc53881fb0fe21e1c50f87fb0f4e15244ea80270f9a0c6c199832f069e15d45a386fd04361fd4405c5d3139d1fd635586b30eba1f3c3cb88c70bfe12fc4c18d528fcf1aac359875d0f9e1e5c46385ff097e0c3c6ac88ee8f9b15242d18ab48f9712bc21d47c3843a247a10cc219039d1ed625885a30cae1fec3d38d590a921fc44ea87f314e207ec0c785250a3e1ed418d85628f6b176c2e985490b4623e43cec549004e2e7c2ba821b0dba17fc12c87cf09da1aaa3c6c5ab034e18dc12589668f1716ac0d3858312ee01c431b477d88da1ed2365c667053a0fcc4f34443883a12cc21d41ab86661f0c221419d833a06aa04ac0950829176655989be8b4b26fc53887f3168515e64ad89be87c708fc54d42d98be20d443ab875107c61bfc312808707e21aec16c886687c717442ec8a2f192e1d620eac1d5167d0d2e12b82d10cce0a745e888a285870a2c4e4423988e231ea112c42b084e03aa028c8b900a20d2a0bfc1b101a5014602888b880af27544f789b5039a0b0c4db40198682006c00c80fc80a31b2c112889d00a21d0450d884680a322e4112889d051201446cb8c0480a31694119830300ae12b426184d3099e248445683e3118222ec0bf88b3047222dc0288605081a18ea11cc225113a0aec12b82891b360c343f8817713de276c1e2417f915a089444e8289114e22cc5b885a30217197421b87f280af015c45d810b118222b2085c10b116e015c45d8225113a0aec14483030af2229c186817704c5042e02b88bb0cce089444e82bb05120c0c11c88ad0af2229c4b18239115a11e43338225113a0a242c08d731166366c43987f080af089444e8289060619b43be88ad07c6015c23f865b114e1fcc53886830b9a20dc459405786061df445683e300ae186c3368225113a0aec144830d02ee151429f84e70a0e22bc71e80bf0d060f14085817e8efb089444e82bb05123014586827b10b1180623d8ae880af19b445b88b3158201442818601115a015c3c58479114d180614c85950d0a089444e82890606206c1f18343115e019432e815d0222229a2d2c2251b52227202bc6cb00ae169442c457980ae2164112889d05a215e445045a5844a227415888a1057615e61bf8c0480af22e402b834b8562228202bc579116e089444e85a519221fe43ba8057117619b41af80ef06961df45608ac307ea17941da8600869715e4112889d0606113c1a5847a8c0319b42e686230bd61a6c34e81730a2115762ae8c470a92180202bc35f01de22bc112889d00ae1dda3bec47b100631e42274579916622e41af8225113a168c2bc82b1055a228460289d9113d15e630d847b100617f42bc477788f62af239fc15d15e1089639f8224808311fc020810c8e7f0ac445c43bb83ae16041dd45e98bd226f42a0472f839229040eb46218c4217fa391c5490be232ac2ae83610c451c262368ca48c43087410a8d908af3014430143e78aea15e410d81ce844b089445c4383865609e64ad844c844b08944538279115a22841c1866d0ce622ec459889f0b460b04602837f10b221542ad80aa870709e4456895b114209e445682250c4222ec45386550706216439180ab173609ea1c1c279115a228411286211176229c1f388a1051a0894453859d0cbe1ff44ef83828d970ab444f4383851a0ab41c18c0487cf0a3432a85470d9620ac459844d0b460f9a310c8a70caa151c31087090d9620ac459844d0b460cac3918859090e0a345be87f30c0629c46e5472386521c5e0eb83e48e131c2442c8dfb0f1a) (ReplayFast.packedGroup 6 0xa24231822702ba21c2231c8790cda12542318864892b2bc43c5446390f210343fb865d0b2a21c2189c7fd0ff6277c3d383130466118a249c28909261ff432d4493851221d424a84bf0925125614484950cb61ff425fc9df056a0ab442b8d9710b9125643885df0bc237b42e6821510f219b414483030a060a642ca865d0fe60ab4538885d106e0aec4328495081a05dc17d4495940e217a249c5df0bc237b443584290d020802247c1d715662a5c195838d072611cc032448b8986123a200c871011321dc044848b0562217c0018050811321dc245866d0112180c55c886a81130ac442f866d091616742ef85e100a237b428184c30d3617ac317854102ee195c04487f1069e1002245c87706be122c1ac86f2891f134c6f6448b834e37d424785df0915123e336878a891717846f6445b8ab2183a10ac877053e1a1415a8857042a21c21a5c5df0bc212a214fc87702520a7c32888690fda0a7c339885d10e204a42a988650b46195c16086610fe2287c34785eb0d22139c3f98a710ffa277c43484cf00a20d2c43a85d708b50d2e204863b0a8208cc724429f90e204a42678303053e122c43a86030bbe17842548429055a217433382c10b06123c43285fd0b4611b432b83590fe21ccc50f834b0d1e216c2f581d706b9123e09484cf091621d430183030bbe17842548429091b11e4224448b80a2175c2cf86570fe629c409484cf08b71d4c2b2842b195d0a7e2ca86570fe629c40948d470c05085643c81290606116c144885b055a085432b85910b2a167c2d181d7106221d443286091aa22734396835d12b60dd210ac303055a2174160866700a2063c094881310c21fc43fe87fb0e66287c4ef87a70d221a3c1878c1509ce17ac10a8233047a21d42458b750bbe178431e84a907da1f24292810f09720a7c0f786dc891716b42c1800310c9118e256871088b7063c32d87fd13be2d4418644218c560854311440193aa1afa13ac40d04e90d0e283834287fb136456043e79372195a1d0c4751aed064e262819286df10344d9436180220c9218dc01510e10c460d3835c860b26bc3dd4193860a134c0c943059842135c4454279881a14ea13ac371000d096612b82d1139508a620689a900c108661b9853a840735ec03e86d683ff0d3c3c389d518b22f4a02bcdeb00ae1cf20fdc54906660ce445441cf884e1df20dfc65b0fe606f65388b02824b1e1c2108763092a365201dc7cd024a0cdc197831b046a08f41a785490b4639643f887fd0fe61fec3c389d513be29c43af80270aea273c1b785d3037a00ec0638b7b0c4209643e784f7009d031e1a78d9508b6108406387ba837b174c197831b0d9a1b3c0278c6108423652092c003047a0cbc200876f0e8e1dc418d8235069e15242d18e590fe21fcc4ea8a1f14e2009c2ba89cf1222174c02785ff09ee19941658690801f168c54e823313d6022472c87f113aa1fcc53880bd001e1bf40e48549069e15d40018303139e2a5c2e6832b037a022472c85a3017a003c0018125099e09e20dec2b90bd618ec204813d04fa235a09ec6030cde19c42548252824b022472c85a3017a003c0928c8b133504960018289051a049446a87b110e904964fc8e58817b15243f889d5004e10d4460815c8113168c2a780030b460d7c05e8a9d13d608f4044812512fa25a409e8981058216d209ec2b9000604f434f869d0a0618146df897f0bc2180a09ec66d12fd049615c800306be00ac092850702721b7c336898a827311b45024125847a08cc0ac816d0572000c1af82c1024a04e44654125824a23cc267861c824b00ac5ec846d0cfa109c23685a911ae2814514850101c21124266852909a2308409285c1054e08a431d40898056022409e82b9037a06fc3bb8968837f11d428384630ca2262a0dec159181e23620acc2c702d904f615c885b10d621b409e8875058e109c43c8507120902f6144828d017a022604481ff027b21ac236886c817b216c46688b1119502260ff886b1aee21b2027c5d30bb61aaa005c5a30e55000e2d181fb0cae1fc43f987fb13aa29c43d387cd06360cbc001818f011208d411d800b009e028c1d081f506c21e72051c5490b46009c051404f8a92168c32b87f113aa009c197831b0ff61e9c3f98a710a3e12c4051400b8006063c2d186570ff61e9c00584b11815002e2d186570ffa277c001804f18260a341448089046a063c3e68337065e0ccc18d87fb0f4e1fcc53887050fe227542a481bd0aea15dc1b0852302b2202c35587590e261b9c0e7800b017a04f44e741bd8b46195c0018089046a063c3e6832f06361fec3d387f314e207ec0de83610a4613cc405877e837b07ec2d186570fe61f3418d832f011208d43fe89df0006013c609828d051229c43f88a1f0f0e1ccc40586ab0f9e17fc16a8d53030602ac5f0418387fa235a027c089046a000c0c785a30cae1ff44ef87cd065e0c6c3fd87a70fe629c43f889d503f61524182804f0306387c0af852306c215d44e785d30d561f3c3e0404f8b46195c3fd87a70fe227542a481f507ce013a0c1c5490b46195c3f889d5004e1f3418d8089046a08ec19787f314e2028e40587ba8113000c0c785a30cae1ff44ef87cd0a921fc44ea80270ff61e9c0fd830f0f86028c5cf86fd0aee0d841b283e70a4602240af868b1029028e2d185490cae))) (q (q (ReplayFast.packedGroup 6 0x65c02f861b025e0a2432d87fd13be203c40b81cd103602ec390405f95a6220409782890cb61ff44ef889709e601cc028405795a6220409782891132005402f88970b32015c0ad82890cb61ff44ef87f113de205c15d82571b5209c4503824102a61c1a02fc05f0b9a2b4c440812f0512196c3f98a71086a230444d8899002a215c2ef85e11126222c56584c30a06221c23f827880bf22645698881086a230444d812f0512196c3fe89df06ce005442b80510d060ab426184d310fe222c039889700be1814449888f00ca25bc05e8111110d04be5698881086a230444d812f113221f45698881002a215c1b38d391bba0dc401f8b6511a504be43e8ad31102005442b84351182226c055805108a23774032803f112620642ca8549000603541f28887020a078409740bb8dca196c3f98a7113ae2b4c44080151106224c40c89c9152e0264027833f01762f5227bc22f06e113ce43f84ed855a226224ac46d0e1215141958df6888f030c05680f68847111c1a383a908120c9c6418544882f02ac46643fd8d0a35d41fe81fe87cf1b7c43b43d190ca005449d41db83b607a21e5c4fb1a3e225204fc09f0dc50e2e643832b066623ec23f80450716034a1d2c4ad08a2019420d88270cba1fcc0ae89d711f610ec23f804501a60cac1c5c53707150d0e145856c866b107c058843c865b1e6c5b3431b917e232c00a885a838b07144b641fb867e07ea05bc33f016e29e20ffc011074a1d4a0fec41b0a920ccc0ff8e26838b0c6c483417b87a20f542234151882e001a009c99b055a004a098c47b0fa5022e23a853e808308bc2ab4023816a15f2009ca771216008c02088f10262004c0fe88d48027263c011889702a221d4146899b00261d144ce40138046225c0098d2d06fe0ae4418808b04f9054642a847d0026251402880d5000620ca098c98f1216008c44b804112e2005425b88c110ea26740fe88d501563774228803f00262be406a83e5128a20cc08281e100ca07142a4812f81262acc6d185628083242c1e58971002a230443a899d008234e46ee8371007e2d94009404191e20f2c4b8890b118226741f3801510ea0d9c09888d504ae242c097866b0cd20102098c97d015611d4283898b06861a6c4e884d3045e0d4c03a800702de0f1420b4041802a21d40288023112e010446a82890576211c61787f10ffa08d411d89ef13be09c44bd830d017e30e40bb83c5097625141968b3c808311444ce82611a72108c020412f9216005443a8051133a008c44b884b02a204bc46a80ab1a721144020cddd06e2195c3f98a71008225141ac81310db2263c19a8cd1106d04c646a80ab109605744c7412f802a0a2412b82bb192227ac3f887fd0fe605ec4f7873313be275c138829d1b5204c4089812f057e2d9c72741519216005443a884b084623540a8897d08ea141c5b4801282a30aec12b82890836211c3f887fd13de1d8c0a8856b04dd108e6ee803f0026348c23f8dce87cf008c15b43cb87ce0f2c43a43e7804611ec4ad8449099e0ada1e5c023056e0f2c267899d0cda125456043cb9216008c44b828d11ca23c2052c25f022602b421180a50f1e11621ccc007040714fc1e58416822f1efc5ce409d849a01142c0893080fb02ac45f401b883a13ac332839907ce195c2fa87f10fe61fec50f8bf113ae1e9c484820317aa1f2c67e807d0a3e1b043a58a7b003604bc04e89e30d2e045a26bc90d0cda307430144c590ae032444743fb85762aea1a8c40d08fe133c131853b0e16068428a42d9802a10f405a8c0c8453133c213822884871aec3b941c38a9217c43f887f913aa287c3ba8cab136a070c1a882d90eae1d4439289370c4618941fd8242897f27bc50f8b530d1e07244754493842a217a247c3ef0ad108161028a52880308f42cf8a9c840b085443c820512460bdc2478875128610044328871104225ac2ca8ab2891f028410282b900a20ad443888570b3e063c3ea4205842a21e4418827f1a7219b4050869d0d3e0ad40b882050c0a123c288806d093d123e5c68752840b19b434f869d0aae21ec1d583b5103e1a0c27084270a210286050808d10f2094c102869d13161a7c285848f10b609fc69c883101ce155c054881e891f0ac442f82ad10ba0a2415d8492840b0ac415c849310be0a2442d84bf10d6023443c8923014221d40288871040a167c3a98c9901522194140840f00860784247420580a2028443a88710bae167c04688790562217c15c84930512216c4918077047a0ab442e82b510ae094c40988610ea626fc04c87b913be1c7c1878205041605ec0f581ed0096252a25fc08d04a60284301849592b619542de87ed0bc9124e050887500a20ac442f823d06161d0450d8dda8917095c3b143bb8a0214fa14fc40d0ab22552113c57b077502860448879011b0a7c529408990261a1433682270112133c245886b0bbe181402f8ae10f1a18dc6f0886d081a14a4050807510ca1a8417582f710be216c2ce82890e7e21c2044cac10bc2177c6f68503092a17a442f853b05f619b414c8871044e186c249885b01121a7c432892308f211cc04680651a4112562f085df1bda140c336876688c717845604227844e19b456085e10bbe18b46f685030d35089e2d68865044e100442d42278b22133c435848b0bbe017c43685ad10ca0ac442f86851026) (ReplayFast.packedGroup 6 0x1b2c16987ba811302d4333882711ee152420d8b670ef61e043b189e104be0974376841b0cce0ce419f8089035d0886050822100ca0442110c47f073e09244a1850904e904062a98602806b0ac401b816d006a12a42f08101048a180c32884090446258415a81e50c7600bc034806f044203bc236829284430ac401b842308f606d41334101856200dc0b68035095217842048961005610d4460808711f60ad4080845104420d241ed80530a86191a110c485052504062f0803702da258415a840912060884046829304d61504284845f128618ec0178567045a0a1445f828b020109ae01b816d12c21a0c32882b5044614bc152816304d50a4e20485e1006e05b44b085a70a76059c135c943107206d2110c90308ea20fc3d44035806e05b41d585af0bbe19bc09e8087048a230447b882711f6014434184ad00f630341ad80b501421e4c03e8b910f5e1ee43db87b30e661c7c01a408993ce13d424d4087920e23044b6403584ae0b442f682210666199c10580350bba1b2c04384bb078d00d619980b90d6a06ac01a84bb0111088619986670bb61b2c04480b9006a1ad200fc01f0cb907f605a8b66835f0ccc19c833f0f550376127839e819f152c2e9855e817b02d45fc408985360a740f580dc806f0ac4044803709a62b02044c5e1006f00dc188866d0236140c261853f05060d4a01bc3110c3600dc28180890bc2307400881ff06520c9423f847b1a9e266405e80ce811300dc2938ac0806f19b401b853301121a6a05ecab91bcd02263178ac0806f19b434f866d05320c4430d80bd00d207f41bc854102ee06bc494819d006e24041be84d6806f015c044866d0532241c2ca854911ee01dc15c8435016a0884177831b051619743f887fd13de275436380f701fa032419d89030bd611cc2bb88fb04d600dc47e4221886a19b414c831106f2019c30d89d1158230741108473085a00ac1bd857e844301941e5848483fb02f433682990622088400a80a108fe11d40d784cb0a820bec25684d3052616740fe8de6844302f4188838908f606bc110854087130c441c483fd04890e263368299062217840ff837d8cda0914214853c817b02f412284cf08f615040b282b5036902f6491866d05320c441c48015014211fc23a84cb06fa130c2698293177a1674144865d017a379a1bec66d06f90e26336831106f20df61a9854086f3130c2698a8e86230c4433686050d350d9e0b781068623177c302831086b706ac483433b96ba140c33689bb06760a4c2318dbe8677177c188cac10bbe142c29482db928618ea149c4c309a636fa0c9c12d032509e62a083cd0bc9090633d838883c7092c40341bb8e3a286c21d843f0cad06a619d816c832f151c2a48884832306a402b40f98da603e20adc4c30775055e23b809c82a7134402b40d986e20434083803f01b103ce43b897f1a6223ca051c5ad0ec101ce2368b2080af2b4c44081bb01e6054c44d81971132078c3f88a1f00ae1a44333815a80af01cc0a9889b04f217ec0dd824102ee22044498051032e1fcc44c85950ff21dd4662889700ae145c4468263110e29c43f889d51106139c0ab853f08da11ec44788570f9a13d40c8832f014509e60dd824102ee22044498153113601440cb889900e616543fc8775198a225c02b8517111a098c44381e30fe2287c2a4869309d2139c447846d0a7d078e44081531136078c44c42419102224c0a9889b113201cc2ca89eb03c70b040ad41bb832e1fcc538889300e615242ca855f1102078c42b819500a2224c0398003110e06ec0cb87f314e21ff436380570bb6090400c8a968483224c02885d30bb622040a9889b032e22643f88a1f11061d24353866509d62f740ad41e3912601cc440805100ae000c443888d02a611f4031804519da078a0a9c051112601cc4408057111a09e40018197110e09042e685d702a6225c1f486050526215c23e85ad00c601146f08ced03710a4e1468195062509e644980730a92165402b81970fe629c444c851702a6157a120c89300e615242ca89c5032d06ee02b888d051a0a2442b857310f9065e4498d7f00e5054e2e68ac1113103ce144887d00ae223414687c680e713b44408057111a01cc44b858310fe03cc43e883103ae20cc3ca889102de27341f4835b06ba35cc230837c81e7224c02b888d05120aec12b865b0fe227bc13880bf01e6168c4438e03098a04be213839681e7015c446858305120aec12b865b0fe227bc13781c90c120fa4079895b01de1124447847d0ab60d64188889a81e70a2415d82570cb61fc44f78271017e1fec3af87fd13be015c4468857098a109c1cb8887061a05dc0798195092901ce4498ad91102226416d82ad0bae08f443f805f10fa20c40eb82b900e61d043ee8d910c4a08142f583e515d60ca43644073906605bc02b888d11021ecc50d85790cb619b414682ff040a08bc422405f837636a202bc899055a015c606801510ae01cc144805f10f901ce21a8c0d1182226c00a885706ce0b6c158887f00ae196c3fe89df025e21f4039889706f216ac17c80571126160c3c588050b9a01145528886825f303400a885700ae017a05dc6690fd5017e0eb83e51031015e02b8ad31102226409782bb02b5015e5698881025e0a2432d87fd13be1fc44f788991ca20c2c02b829304dd015e569888100ae)) (q (ReplayFast.packedGroup 6 0x137402b42b5856a015a157c2af00ad0bfe34282fe86031a14180437d8d0a144a017c685005d0dee342861686a71a1428a416d8d4605b21a8c69b02d90d2e34f816c86931a740b6433b8d4205b2192c50b02d90c8e2c4816c863b143c0b643158c2205b2178c2f102d90bce179816c85d70bac0b642e985d205b217ac2f502d90bde17b816c862714340b643118b1605b2170c2e102d90b9e173816c85f718340b642ef8c0a05b20d3c1a702d90b6634c816c85a70bbc0b642b38cee05b2152c67502d9031e71980c68233165c3ce40098012046214dc3130069062e5fb818a84a309441e540c385ae3822052c0c3014900ee11d803a850f0a1c33c4221896e088210fc257043d053e334814e853310743e5422785ce089a149c2891b2d080621582008523174438640a384a2028a142c47f063909d62c1880484df094427d426b83b23592126c28d0499099e460824484bf2da43d4424384862432126c28b117d05760ae8e5881d72ed407542498a9212b41c54243806a004a0cec19d00ad08b62f58229972605b20a1c50302d904fe09f81430096279a110c0b50312050a10fc2bb04dd07de126832908b507c64db855e832f11bc213855905da0d5c2c784e7017e148c07d83ed16d5064e283816c813b11f404e401b895e006a0bac28b0fde0fe43f84095812a18d20b0c3330fc9056e2c6822b06b9056612183fe829f174c2dc414792560c54209863e827b0384243413b81aa1e42094c32312b6112a091c19300ad04063298667097d038e29d8405076e1f82045c3e7121901be280808a806b0ac401a405385a21af201bc64904be09742e789e2806b00dc0b68035098619c41da82b5055a04040298501085a12ac03784670252048c0b080e302d6056c14284730056051a091c2ad024603840368832825311ac6ad80e3024501be26185010ce210b425580ed056a015c1d4812902b611b42398087048a0c6c46080b5051601ba094c0ed00ae058410081b5010e091418d8283118202d4145847300df008447d4053820203b401a84c3056a015c01b816d0252091446080b500f6240c09d84e7052205dc029814f0635014e01a867109860404076813b09ce04a4148813d006e05b412288c112060ad402b80b5010e1a0c2e68053106616542a48b2900dd04ee0948035098600dc0b682451182240c338807b02020ad402b80b5010e03b4029821f117e04ec148813d106615bc037c06f11f504f639a8d09086212aa037c40d0b5a20cc30f817500dd04ee01b803502da04a40438245118214141568053027616442ca85a3106223ec4e6840d0c7904ee01b80350ce2130c0b686830b9a04040948087048a230448184a10a0a0ad402b80b500a60ed409d87891952296c1a680bf032e20cc59488fb081a16b40ba863d0ace371a09dca71137d04a60808035098619c434185cd056a015c1568051006e10a4246816d0252241c47682c106fd04a60b68129051a196c0c387fd13be0c345e7815905720a3c470800f106104a6214867111f6168c2ec411183ae28da080c035098600dc0508101085211ec30e83510845040605080350ce2130c15a82ad006e05b40438129048a0404280842d08ea2da4255853f02c2048a080c035098619c403d86830b9a0ad402b805100a61224481813b11f6044403281008277209c47b85a3011904062c1840d0222011431e858503d1023620d83330aca1ee43db871f0d861e0c653843b017202c409d8209011307b40f782a280a700d4261867100a61a0c31985410a0a250a029c091125200dc0b68035098619c415a805700a602340da816102c6059c25587c9083210b40438245118202d403d890303ee1524044827f117d02260b6866705160fec3b5405384920dc201ac03702da0ac41a58053099e180c3288089020200d409e80e9056a02440da8161089a2964191413d806e05b4158834b00a6180c267847b100500d60448101006a24a44a18163109901be03781b48203022401b816d05620d2c02986030ce6198432784cf027a102408080350a8a150423d846d09ce1174046888503e2160c31a41f182da17ac31882b3039207c4424868c83e3241c47d88db120622fc2d183fb14c5022601b816d05620d2c029813d081200d404440e982c61874074406184ae0d0a029c03702da0ac401a80610952102402980898b0618fa029c03702da0ac404380610952258412288c103e2028415a840904a20924029808907b611fc1a441f1856a015c15882ad11b6102401a80b5044223ec2c1863f0452250c30581f084530ccc15885a300ae02d40768035012206d40b18833117e088e1458b0a84430ad402b80b505620ab446d8409006a156431a863f0b1a022423981f18562240c01b8409006a07dc2a081f109ce20c445f821f87f6095c14582ce83ef05dc4948831117e053e06483fb04ae0a2c393408988120e742d34061806a160c01a85870b9618dc10f82ad03ed00d601b8035081a0224267826308f2018429d82290ac1022601a840d006e05b4158861b048a230460e80890b5a088a044c03702da0914460882711ee021c2a4859500a216bc3378683095a01ec60682210112240c23980b50d0612b4206803702da0e7c2d689430c6a053c2f585090482001c1a681770aea1f143de87390e0a275c0a182d90b8e0134024804b0c96) (ReplayFast.packedGroup 6 0x1bea041c2670606020c5b0848d03fa0e84055847b128e1eb45cd871681070d9c4c881df128e020c32c87f90eea1ff44ef8a9d06160b0412588f300a2000c729899b03ba21dc0c386448107077c4a3899101060b1c1258307001e0142041c1df128e0d9c32c87f314e21fc450f873313de2644427826713d605dc0418361023e235c061898d0d821b5c38a871b033223cc3628645031e11ea0cccb5304b21e7c4d181cb0b6e06640f9411f90aa02ac3d6855b023e23ca1b0c26713220d9c0ef89eb02ee251c32c87fd13be1fc44f78877129a061c0a980970c3a11344bf83d300ae3424322805101e600ec41988d683bf0d9c4c8826706be19643fe86c7109e10d41ea81df06c227ac54e82cb058e235c02882bf0e9a15cc43b80198df627242ed801883bf077c23e885500c60f0c0bb82c713d5077e1ea86590ffa277c3f88a1f10ee191447982c11c162ebc4f5894d09ce266c0bb847902a6077a1eac24b13d605dc1b0842c86cf264413385950b46251c1d083d506ce05dc216c06310ee065423c8153119d0f561d0836106cd0e865b0847d03f90d9e1258e5086c305dc0c3806310ed092e15c82c703c720c446b41dd806a264401a826708f607f40ee842b1406112c19581e283fb0c0c42a848c83c71bec0f841dd8c02099a072c0e5049600d44c887bd03c61d6c08380dd128e168c0d8824f06320e840fe897303ba0ccc1f682dd90862592125c03513221ef40f1810701ba092a0f1c035020e03744a3824f0a6611d431d842d12fe17ac1a786be81cb00d44c8810701ba251c25689d703c611ec23a897301ca25fa0f1c10701ba078c125c1fd05b9078e0fe80350362093c18c810701ba0774294841300ea08bc31b8583005620d423441dd83c6092c083863b045e077403a42dd8362092c18c803506ce0b741b088d686cf041c003863b093a0d4c16c42dd849606c418c841300ea08bc174803505ba23cc3338257045625fc1ac84ad080626444a38abd12e6346408541fd8362093c1b38318824700d40838435024611fc06e808a824700d421a812307560ed4272840d03e2041c2d6846300ca037401a890d0116099c0c88193000d048e21a840d03e200d42ca84ad024619743f887f313aa275c1ea85eb0d7e0d340fe85ad08c507f623f847310ee07f44bf446396be34321eac107081a39020f8c035020e12b40f8897307aa069c133890d021603744a343d5806a07c44b98107095a03344a3810b8b460ccc08541f1806a13342608c210b0e07c4152846283e300d426684c11842161c08381f1121a160c52641f1806a13342608c210b0e160c3ca88d7058e07c41198d9883e318dc083c0350b9a0f54083849b092e30844c882ab121a099c0a981f10926061c4e4879511ae0b1c72841f183e200d42e6810709362644155890d04ce16b423c840d008a0e4c19584ab0b2a15243ff41f1806a0f5424b8c211322126c08385cd055600d44a385a3121a19643f887f313de29c425781c903e2235c4e7879483e30b1c0f844af806a251c2d186590fe629c44e785830c1112ae022806304ea0dc2254c947132225cc2d183330b622c5a250c19306a1126e01a8991006a0f542f385bb0b7e041c2e689c908c504e60c98138892f0ed422e42ab806a041c15585cd1392264224ac8771322251c32f80b50fe6275c24b446b888a119a155c46b07aa00d415782ab09c911ae2228583049e119c36285330c7904a6260847b002204a2232cdef069511162dd845c820f0f5401a81070b76179a083c45d020e0f5401a83b50b7e16f4235824d055e139423284450ca911960838465135a0eca235c3d5076a041c232846b006a12364ac890c88d700d4157846b08f61392174c2eb05d201d2235c2af157a1392232c5ad08ce093423280d288cf16b42068a46849b093447f885e88cb068429b898688c7160c1a883490a5205cc4c3445d806a0f542f3443b90e20a34483437796c22432083c3d5006a179c08383d5006a0ed41bb84e5055d0dde2de85bf12b61952083c10707aa00d41bb84c1087e10ec486828d042910fe0ff8a8e887716fc2dd834906a20bdc294852707161b121bbc10707aa173401a85e7038a363c3ca410787aa00d41bb843b0bce17141d984e501aa0644083443b90aa0dde05581d907aa12b401a852708f611fc122841b105a040c1228c430bce021c2df83738b760d421b0c1b105ce24ac1728413000e1274510835285fb193c15982a506c208420b8c37306ee17ca0b4c17102d10486008812105f910c6540865a865f176c25c804d065e1b82016c02d15fd10b62c18acc884715643b044198b3e1a1a1ffc7a903ae2c521fec1a708050fee213846d032611921fcc47700c90fa627380bf0c3103362ac80cc87b71304378437d85a60d220bdc9ad0f510346213817b01a10bb609782ed02e21c2c1be43cb8bd6139c1a843bb89ce0d2a1dbc2d305be0d2a1cfc41b17421162020c35100820d2a1cbcc0d121903c62eb8acb0f6e1d7c199859b069e31c41cb80f106d90e761a6835709be240a1cbc5d712690e2e4a18cd8856f17ac0d3854909d1050e20682630b5a14ec0b3814312862cdc6dd412d825a0ada0dcc12d03710e2609684e0836b04b4271414d825a06d202ac12d00a9049e096812680af053402b419b8336015a0a5c14b00ad06960d2805686ff)))) (q (q (q (ReplayFast.packedGroup 6 0x2a3a0d0c5d71b161e22075c04108fe243412980eb06a20c44191837106f214fa075c245121a094c02082ad04b6240c01480350026167c45085d7064a0a6c07587890a8e270a020c029121a00d40098245104e23ec02080ab02ba075c1f287a882bb167c0ae404191f600a448680350026167c45085d704a6010412288f7104e22fc15a82ad00f6054448181bf04d203ac0d0832506a20c8c1bc82790d0503ae075828306220dc462a807485070d24364822b05f109a620d83330a8e321c259808c82a300d4129819308ea0a3c250834b09a608bc14b89d102a1097e481819304bd06fe49a82690759010612288a100520b24055890d04a600d400985d70b3e06fc32e88fb0fe21e1c14d828305760d4463e8040859309144508029121a094c01a80130bae167c0df88fb08fe0ab412d89030cba1fc43c3829b05761a0c29d83cd06e6179215dc0350026167c1298379074a0c8c1a8429b8836011423f84e71952115c1a680bf078a14c4251425b832612841a5822f052e0be40b783c483a7074c12d429383ae0ff20c8c19101a507fe23c83db03fe36ec266844e825313340944285880a1792141c35106960a14188827385ee01d209ac2df04e60b4c09a82a682d3064c1fd842708da0c9c149843f056613040b4853f05060532149c2a505de1282019c7fd0fe61b1c4eb80f7087a02fc019428f84a6064c250853f09ee0d2a143c0a110ed09ce16f837c842b0bcc03a41d58ab2108c6c08224838b0b9c5c389bc83770c641278071064a0d2c19d82a50b9220c20b5c1cb0aa1052e3388c68805300a448382b1132104ee173883081df0a2c064865d13ee09ca043c1a70c7a360420982248053264401482ad11d900a614780510052234414482bb029500a61818029038a04ec0148303038a021c17b82f500ea00fc077837116ca1e42077c28f0052091418181c5010e0bd417b807501de1d0401f82b901561144028818f061e08f44c7889100ca09442408d230f2103be01f80ab0836114450d86570f2203545b2883306e2024c03289d3096e06ea014c051051e0a6c0778871030e322c0b58979051e03bc4388187005223441438e4711d900a64c7802902d603bc00781d5051e0c0c4ad8449089a0a4c2438991070a094c10a838f11210a4e4c78035076e04b2014c29300522642163c65506920bbc036402982d625e414780ef10e2061c00781d5131e085401a83b508520c74156894311da0a1c468849f089201b42268487070a00a2149c28f01de21c40c3829b191601420b5c0ef10e2003c0ea828f00a205ac1898991165e08546e68c2c842b094c1dc868282d7003c14780ef10e2061c14d81d5165e2644129816b0cbe1ff44ef846482d7094c4e982151b9d03be0ea80ef0536003c147895b089a112423e847b06b205ac4688991055a23b4149873d0e8227bc50d821f0cbe07244e983fd1b9d0a6e00781d5051e0c0c144843b11a2256c2b9844d02d70d1c3c883a901aa2964160816b04fd07560ea84cf132107561478303031e0a6c21d8991001e131c26c8de704a612b44ad86550b860752160c2d304fd0a6e1478991001e0b04468828905350b0626384d91bce0ab4129895b0caa1e442e180d514b20d240b5c16b024d0a6e4c884c709b2379c0078253051e063c25680510536263c11e8a93153a25042cc8573008a11f404e806b149233b4075429b89b2177c177829b0cbe164404a8637008a11f4676894281ff03fc5b2428f856a264212dc2f504f904ee09d827e849706241f04225834e0ba417e80d681ff03fc0d281b6818701142b98063149211f41d081631322089406140df928e0ae443b83e716c2065406f88d7015e0b1c16f87ad0856264432a86fb00da0cac1d583b5089a06d432240df84fa09fc0e987ad01c2037c028899100ca01d437d8c8b065622544cd4215834e0d420fec3ef065d07ce15189e70cd60a720efc1070bc507561a484fd06a102be05788f283a327441a5418385de10fa084c0f311e60aec48640d7834e0d22068c1d512ad020e23680d0801f099c1818083001e0a241468493055a0ad44ad818308fa018c022857308920424676828f117a133c3408ae90372035c13788cd134a0f020c1c26706060a342498abd04ce0ad4156805103a2133c0c784ad06060a342498471030602ac27787df0a3e03543d08833143e040c0018e2883a3099c181828d0926256c077844d08920cac23d818301560d1c1d380d51066040c3e68ac71c51060e1448c6d117a1464466400f81060ad4041800f00a2052e550811f98260c2c01a823d0025003e04182b505820b1c08f808303060b0416382b900a220c415689d311c223b4001800f0cb200d40c387f10026155472d411f8106099c08f814b03a201442b98215055a0ad40ca825b05920b2c16088ed104623745338aa30ff608ec3d386d719fe013c4e441d18106052c08f826703a2165453387fd13be0efc18189eb129a05dc031849283a3047c13388d1058e00144bc81d103be063c02282ad149223b405f86e883bf23441638737042907461bf8b2e8297047c13381d102962344002897903bb11bc176414b86060774249847d00c601144ad844902ee052c67680510d0206e4200826f002507761df873683a3047c41882b904b60ad20ccc479008a074426d411f857a099a061c44b0656) (ReplayFast.packedGroup 6 0xd4202bc1a701ae181c1a840219216177c60e806d1411001e01082b1000d00ee014859f0025001e010800705ce07140dd40078052008446b808d00a20abc02c88770516001c4bf819306960cec15982a5184200ec02b897300520c641ca824f08e6004c6e785d70929001e14580c900e20cec0038057937a0c4417d8e250025001e14580c900e20cec2f583190466093c009859f0bae19743f887f90eea189c1f680070a8212b4011897308f21334260894700ae3082038c4e7064a01c418c80870a5614bc32e87f10f0e296c22b818112e5016615781b115ce0c64119824f00e2004c192805912fe034c19d85eb0bae167c4278947073211ec4b9841b01ee0ccc3ed862707da15042568d04811b00a401088d705720b8417582e911e601c412b8087055e02340c980a710ee0a2c32e87f113de09c405f83fb0142033643b8973016a00a46788946814f00fc23a8964811b0ba402882af05d601c404388d705c223cc12b81b3057225fc1a1828701a61bac053894706b225cc06680e3081602342098012811b25fc497884f0bae057406d83231842122404640e3836606b42a083d700a9036e1a8864f0d92078410840cd92fe25cc20d805105d601c404382e90366213c27382d90a5a033431d80130bae03dc3c48457017e392a043c59f010e004a066c07116aa0f6402a40a7836611ec37540579ad6015a01dc46d099a00ea02cc1b10632093c573847500b2036c10140878b22165404340a188e60f7202bc2a506460d2201dc19307f603a429f402180520084071803b006a004c2cf82b500a209ec61680a08077038c01d88d712b6074c02b812d05be0b4c1608655106215c419480a7054d015e4ad802902a604a4322819d089a11e419583d3068e251c3e68057075204ac419403b8042046c14680ed0052038c0288135030e04e40b4897f019200ec23c85ad081a03342ca80650cba0e443fe8031199d00ee4bf828d027203b44a3835916fa0adc3f887fd13de277c08482df00760444184403b846600ec07841398802004a09ac05101c6008408d80ed0052054c09a80130272251c23c81ff0b5a103422782ef028618d209cc0290042038c08d80ed051a054c30e8b7d0fe227bc3228108826b175c2cf8d9b0fe629c41c18564819b10340d380cd0716077c192853a8237046c43b412982a6112208dc0e308f6256c6428449021a04a41b8852b054a0c541a840f18352069c2c188511b02046a071c021048a00540718253014204d422880ab01e104d60718035002600a42cf8051004208f42eb8245002a02841298135082e2d0c3f887fd0fe61fe43c389df0eea3864315868707da17ac09c829b08fe001c564833a8273106c09c835109ce296c05f88331b2a040a09cc3c301ee231209ac0350026094c2cf8d9b0ff21dd434385eb051208f46cc811185720d2207bc3330836275c5388afb0886329c1a240f1855a096c0a840e38042091400a828700a20914071819308ea0faa071c0290042038c075894708fe32fa075c35f06660d643e681d707ca0ca444284c9002617ac1b18b4281c7123406c894708fe01140698ced02ee0dc46458013081a0bec1c540d992fe0d7c2d1833306b219743e687f314e2036400982b70b06218c10840d98b46313c32e408386b2040c1494041834e160c31e402181b200841298603099e256c3f682010f51008606c80210082064c03987a880830e5c0108041010604b206cc021121a094c01a80d9032612841a5822f01c61a0c43d83fe81c7243412980d909420de42e18dc50f51036601488a1008200841cb8245121a00d4009859f0bae094c42f80b51206074c06c86830bf2084c47d80e306960d4417b887b00ea16040eb840f09221502071c1d30052139c19280750086103c0718065107a195421980a91a3e1352071c833022202fc0548a5b1a8a26fa06cc90310be00d4009859f04a612b41bc8b670ef61e1c4ea80d906a217ac2e1872f0caa0a040548a3681b312b40e9841b0b3e175c27383250a4e296c6548075017e0d34419854901e2321c47d832b0086129a041c1351a120b02019c2f7171100860108041005224341298035099e180c2fc803308f2020c0c9813904321c22041c479006a004c2cf82530c06133c21a88bf049a217c481807b04ae19741a187f105721e1c041833b0b76038a041c85f117e240c0648479099e139c4af40338052243401a80130b3e094c01086030b9a133c45f8041049a217c47d808316fa240c3f887f300f629c412b834305720eec3c380c91636115a010c245121a00d400983970052010442f80b50b3e093445f865d0fe6275c45085d714e2340419f83390ffa1b1c0bc87f10f0e00d4129802111f600cc48180c908362e5458c80f709ce062c25681770b5e1a0c14285408067094c45f819308e612841a5822f00660ab414b853e8067064c05a859f0cba1ff436381790fe6275c3f889d5104e12b41bc8aaf0b8e00cc2d78323064206144da8764804324341298021016a0ad2020c04108f603ac06c806905ea2452075c041034203ac2288191008a11ec0cc8063129e04b41b881290a560bc418a833a83431ddc02040eb808211ec12f4041808211fc0228af5008211fc014890d006a004c2cf88a10bae094c12282ad04b6240c20d80eb00ca092434185f903420a6c29d840506e6)) (q (ReplayFast.packedGroup 6 0x22fc008805f120600542e686830ba6176c20d8257096e152402285ad00da1dec3c287810ec61c144f0866b0dda1d6419f816b13c602c409f406d8ba6176c12b84b70b2a152419a8b67161202e419580db07da101c1c48489009e0a8c3e781ed0396352c36a87290f7a1e8c2bb851d0f82114c13b4015883612dc2a48595190e0cfc19c8257139e1ebc3db80bb0ec61b0c33583350029017e12980450b5a017c0628943037201a40ed4011800601ec45f8245002e001c12980290b2a01142d688f7104e01446c78657096e1fcc00889d70669017e022847702190166022801300c611f43858ced183a037a00cc45100ca234c12880d5036e2d9200ac16b054500460c6817d096e10d43f987f10b9a176c2e98683086e0cac19f80db080e0e2424487bb054607342a84003802e01440038029031e004400a859f161e01b42cf818f000600641448059118a11043ee8a1b0d5d016641882b90fa9006611e859f15a9000e001810318da100200ac011000e005c028818f0052004c00a8019128e168c0018583034e01642e685db0ba6213c49783770cbe2b543fe87fb046608d411d89df0f4e18e460983ed0a4607d40af87ba80b30ddc00185a3031e197c3fe87f30ff61fe44ef8a710f4e07f460989270572213c41880af11ae0b7c0b684e70a3e12c4067809a8033004c00a8011000e00a400b8051031e094c02c805f0006165453389c9105e0f444328a9d13d61ff43fd85cd086a1b1c3d38683003212b43a68cea80bf004c00a805904a6001c00b818f00a2069c06b83510572139c0b9811f12861d0c02087a707da148a00ac011000e00a400b8051031e005402f8583034e022c04185cd0bb6174c427892f128e235c2468e59154e1ff43fd823313be1e9c31c809b07da07d2045c8911062074c17b8144810700a40038051002e063c008801501060914246895b128e168c32f87fd0fe6277c5388c13015e0b7c4df40838052001c0288017031e004400a848d002e001c25b8435005201440c78011002a12a202fc003128d00561298015007f160c0d380d706a20ab40b989430082360420a803f00be274200ac0030b2a040c695808318da2ce2008c0070052005c028818f002a167c587801100db21dc02c84008023005400b8051000e00a4022801113fa1604036824500c615cc23e809d19da253c1e784db074606e40da8091056627d40f4811d06a101b603682df025900460228015002e0144003802904a6015c2c0806d048a15cc23e809d12b61c2c4a783cf09b620a4008406d831e12dc2cf87d50cae0ae43fd87f90f4e1dd428f822d0831015e4fe8028802b001c014801700a2004c00a805706be063c045824500da069c0468043109e21dc4bf83af0cb608ec3fe89df0d8e304c15c883111ae0b140648c7f057e03ec0598628808709340e9804280db022c122818f0b2a0d7c1d080d280af00a40038051002e005400985ad06be063c02280eb048a12dc02b85db109e03c4448848d11ae10c45518a07058a01b2075c0450b5a018c2b9847d19da253c1e78943037206d40f4806908222b5c2e281db0661015e0228015002616b40c784b701d6069c448848d00ad01b611a823b02b1015e32d8aa10ff6304c3d382b9015e288c16f8228802b004c2d6818f04a6015c00a824500b201b42ca89c9153a1734119814b0d0618dc26c818280db094c2d681a701ae0d44051817300ea02341c5815b02e2144202cc28d040a093200ac253031e10d400a84b71026081418d824d140e2a9c21882b904660fb406b863f0b2a173403640578b5a011402b824500c611f44ad870b089233b44a18db70371015e02282530b5a12dc02c85cd0d0603c40d381f700ad03c625b85950cae1fcc3fd87a70a4a10dc1f6832b01b5016602282530b5a01644a180eb034e035c0b9835081d7165432b87f30ff616c43d3832b0a4a0fb406d4059808a094c2d681e91b1e069c0eb80eb01ae09d402c408b886a022a075c2df034e035c13a80a3042903a612982c681c705bc0b2810481bf09bc0dc40db87260fe41c640d98e02076a062c16702ca0d2a061c6d306d5029e06280f880bf035c17b881c802f0ad402880070052017c009890d002e21dc1bb81950186251c05388d703a6010c2ca80d381be27aa053c1950fde029c4f440c3832a168c001865f0ffa277c18682b903c6029e1308645015d010e4488831008609ca046c42708de116c1cd844a802f001c486805f002601440148017011a251c45880a700060d6414988d6811b0114061806304ea0232053c90d051200a4003805100be004c00b864511e6251c45880031cb20d643f883fd13de072410f40178052001c028805f00262434122801711ae02ac22880eb128e01142d6889100ca1eb407f8a82802f0a2432d87f10ffa27bc4ef8017128e01142d6864511e636a418f821e802f0a2432d87fb0ebe1fcc4eb892f01da168c199800301b20a6422880a7009e1d3c366835516160db400b8dfe814f0a245524083918a020c22880aa80bf00a402880070b3e017c4868da510ed017e02880290bae243411e864511e6017c46b8b4313821eb468a8716814331342788a5a811b06940cd8074810f0ce42d8407187ea283c1e5862280db063c32f8ad50ffa1fcc3fd82350476277c5d385b10f4e047c19c8a230a4a057c0ac40599be6) (ReplayFast.packedGroup 6 0x1594067855f01320cdc00640398b02018c4ab824701a100462eb84b70cae1fc43fe87f30ff61e1c38f89d714e22e9c2d887a7066a251c195833f06721d544bf8b67128e01144278010802b000c00481a70b06093c6c0863d044a024c00a4033855e000a010c28b0fde1fc43fe87f30ff61fe44f786c713ae29c43d38775004100ae32f87f314e21ff43638aef01f602cc056803d0abe1b342a686a88043175c1f189c7154a15942af80b70a9a00846b3821b043a26da010c73b0186029c13881550872057c28f400d8a9a003200ac0090006001c2c181a7049e01046c081d50c6e0c6420a82fd0b8a0bac72588b506a2117c2884009800e00a40018009004600ac15788770042235c00a81c08043093c173827d04fe074c18c816300ea024c019826f0b9a0082019c9470cfe09143d689ad171a121a010c595071617ac4e789ed0e5d0056157859510ee093c497884f0c36098414582570cba1fc43f98a71002a091416185cd0042251c01c897f084e00cc2568caf152d00ce2ed85950a92173c145865d0ff61e9c3fe87050d8e1fc437d816b0065008604b8020806727bc0c489510066278c2f5803f00ee0fdc1748042802b0a2c2ca865d0fe227bc61187fb0f4e1fcc4eb87fd0d8e00544e4404395fa0cea01fc257059a23f2019c59713aa1ccc12b8549029e15dc2ba81f306ca09b407d40218b5a18dc31f82fb03b60e1c1c0844a802b062425b8d610dea02d453e80bd01fa0cfc02780148013002402b80128013000c0ec80290b2a008c0048549000e186c15782a9128e213c49788d711e6008412b8245116225fc1a7848f1a9600cc2e980390f5e1fc4005865d0fd20ef433582a301321eb201cc5d3069e15244ea8125097a1afc02781cd0e6100ce6c7802880470ac4001402184ae16542a484b70666008c01085db0ba606ac05880b9054602245c881cb038e1ee2004c029001200ae4fe80128013001c001804503b2093c2d6800901b2076c0cf82fb0c6e360419d883d056217142f38511054a005e6e283b28013093c2d680d90631000e003802900a2005c001800911f600ac1fa85d70b46209c35787f30ff61fe44868a710f4e1dd4129883707c6188c21082450bd6256c038835102fa139c35d851b0fae12b4657855c8057001c00180090056243400981a70b06094c06b835102e6250c0208d81082a023c0348891055a0be2015c0030052005c00488fb007e217c003867f048a00ac243817a8057004c0018029000e005c00488fb121a00ac2e6803f10be19fc12282530d06136451f82ef012a0ab41a4835102e60b6c20a89d10dde234a015c0030052014400b800911f600fc00385a3121a094c42f867f048a152401588f70066240c243834f0bfa123c60e8683147e16bc4e787af0f6e1e1c4ea875f0dfa1afc01c821b0232031a019c2ad139e29c43f98b7d049a00cc3d480e11ab629641898126807f004c003800300122434129803f0026001c001800911f600a41298043048a0ab44ad88b11022173434184d9147e0bbc04a83470f5207940f3863b082a019c04987e316ca274419d40438006002447d801700a2001c0148435008601f422883b0808701ec47b8029104e12dc19985490b46095c01085db0ba60d6c05c80b100461bb4151816b0f5d008e20e84430cd61932010c333096e15245658c870f5e1ee43db87b30c86107420f87330e3e1b0c57f80b9004602240104023809a0fbc1e34021841204cc15040098006005c028800700520024486859f0bae094c010824516861fcc53885788043008442f825313fa167c2eb8023049a20cc3d480a90b49008e05a84b703120da4125865f15de240c27387f3017e18644eb81f88043094c4fe859f0bae011400c824508fa02740318573055a1c2c67681b90a22074200cc04506be209c25b86570fe21ff43f987fb0f0e1c7c4eb8a710b621e9c19a832b06720cfc3aa890316ce004625b80a10abe00644d583208013000c009801110be0024021890d0026069c2d6825301ae028c1a882b902e6139c4a18075071618dc17a82f10456056c60e88bf11b6184c0b8825712060b3c122400980062434001801304a60024122802312b600840e980e904de09ca011c00300a2005c1af801110be001c0098009048a01ec45f824d00be008c481405f8052165432e87f113de308c3f98a710ffa1b1c4ea82570a92062447b88270192018463f80ef088e03ec3e180b303961b4c352804900fe1d2402f84b906821bb202fc7f314e21ff438f87050312209c0148141052a1bb410385db19dd008e12985ad084e2cbc32a8a3f0d02170c1a483510c6e05cc4a140098026000c014801706be004442f800704a606242d68435096e02d400481d30046240c241806516ce090456b871d07da01d43d2851d05ee0eea011c1d304a6000c01980750f5209bc41e8dc48013217c05a84b70b2a062447b8827117e0934011865d14ae1fc43fe87f30ff61fe419c833f13aa1b1c4eb87a701fa05e419a843d17aa192c00a86a90d56072c00440158d9a1e6401e84ff01021472008c01300060114008808b04ea0054486401982ee063409b81050416082405f820f073d005612982ad01ae038c17c40118006243400180450026005c003825300b2004400c80aa8023004c1298029000e014400b8003104e23dc03d8059048a))) (q (q (ReplayFast.packedGroup 6 0x2ebc08b8c95101220340e5870f0eda07ea006c33310dd002e3bb82448013004c00480350006003c121800d048a007c2c1800b11ae256c4188795028e1174252400b8012000c0078243003e00a401a800d048a00544a385a3055223cc005828b04ae0b440f883430c3a25fa00fc009006a000c0078243001a091400a894700160aa415788f301da24bc42780290a9216542e7801f11ae256c010897f069e008c0d189bd151a09ac05f80e7135a14d429c8d851a6a1fb419582db152e17ac36d40238012093c157803500060c6449582e505c6104c01183530a820aac266814700aa01e2011c003076a171401782da804300d423689ad0f59007e333828b04ae0b4432e83430fe227bc399802d0e060fcc14e849901821ae200ac009006a000c206846701ba11ac23c85c50b76098c29d8dbb03461c241a9400d8012000c0078243006a0abc00580ed086a00342c18015003e235c418879510660c5c0a385e70f5a041c2d380e10909007e01489470666168c05a8222802b0aa4127840d053e119c06e8801063211142c6854102e60c02006c0090006003c121824f055e002c05a8035055223cc333892f109e00a42a48595001a235c00a89470b9e007c1ef892b12fe16cc1a7816118220834052825d0d6d007e014833300ee01a42d982b9003e000c01487af0f6e1ccc361805b0c9635a200fca970051005612782af016a03742d682270b9a16cc18c8a8d14d605dc05f803101ea1be44e7400d8052165421a80030cce03b401a828b04ae0b4432e83430fe225fc50f80cd081a119c09184730bd61a5429d400b8012000c0078243050e06c400581310489002e0018009001e090c1438003006a0aa44798667036200a4072824f03b20abc1b788070016160c006835902b60c040b9854108121eb44288120801b11d4037853f0a121eb4093842f0d59002e01a80e506de251c2d182a911e6076446b82570a92002c4bf841b077a007a005c0e506de00d44a383330b46093c40381b108ea15141f68b910f6e1d7c16e40098026002c0768021002a00340118009056225cc46b880110661eb409e89ac8013008c0c48003005215242ca86570fe21ff43fd87f913aa287c38287a7004e33fc158892f12e6235c15488f317d600cc00489468067256c00180290b2a195c3fd87a70fe629c43d68227171a25fc54b8ccb1429008e001828b0fde1fc44f78733056225cc15488f30cce095c1688703053a02fc0878a590f59003600580ed0042000c0078015048a243400688bf12b60ab403d80231062075c3ca88911aa228fc4e682ff080601a41ba80468047209c47b8189000600a42a485950cae1fc43fe87fb0ff2287c38287a717d633fc011800911f5008e00180290b2a195c3fd87a70fe629c43f88a1f0a92199c12281890b5a008c48184ef18ae148c2f583ed0c6a17342af402392b611bc225832b0dd90036001800f121a23dc0108245002a002c0c48029051600143f789030fe21ff43fd87f90e66287c36387a70046065c47d81fd001a01ea011c00303121fbc3fd87a719fe1fcc53887f1000a008a016c6670915008e01485490e6627bc145882711ee000c03d866704ae0b4438182590ec60fcc06081ef084a1b8c3768759067a1ac2005c021048a002c15880228057256c002823912fd008e001887703b2235c4ad800512fe11c4642892c8017000c0078021048a005401488f7121a124c03d805911f639643f887f90e66287c0fe800b001a22fc4168854801b228c12b82590f3e13ac10b88c2801700a40018e590ff207f43f98a710fe2287c399882711ee1524005800d117e2e6c03e400d84ae0b4412c800d0f3d008601480150006008c05a802d00420ac44a38189096e02d419682b112fe00ac14588d7044e27ea011c0211532008400a81d9000600a415888d7004600144a3897f008a11dc4964021800610d41338021121900ae05a8189096e196c3fe87f30ff61b1c4eb87a70da10086001843504ce00a400a802311f616b40158189096e02d4196890301da0ab403d803306ae0084419883102de056c17f4021886a0934010831a806706240148003086a099c47b8827004612dc2a485950cae1fc43fe87f30ff61ccc628870513ae001c3d38221176e1bdc28f804b0092192c02d891d0d16053a015c0030926000c21a8267002a01ec001843504ce00a401188fb0b5a011401581571206001444888be8057000c333843504ce00a447b8827004623ec25b85490b2a195c3f887f30ff61ccc6288a71000e31243d386ed06560cfc06d808907da0964646807c804712dc57c4021800610d41338005120612dc014810b0cb623ec00bc7f106ae004200ac2af0006003c1cb4011943e27bc16888a30e0604041f44009973607f400480030cce287c39980290eb21acc01b8763042e109404f87bb02261682006c5b70d9500262fb814e800f12d42ed8086800701440148023002a004c01d80330006002400380110bae04ec43b88d70fde1fcc3fc8a710eea005c4a383f50019005e2eb87ef0ff21dd41f18189051624bc427835f004225cc01580bf019204bc4bf4015800600240d38583049e075431b8d810bce0bf4428806b002e0d62008c033000600240148023000e0054009803b0bae00441228039128e0fd432b87f30ff229c43ba800d8842188c497884f0f5a) (ReplayFast.packedGroup 5 0x1a426486c9029a11841e44013800600a4004861b0076000400780050bae243400382870cae002c12287f1117e09340098014802f0024001861b007600b40144015855a236a009c9ef00a6073c48140118ff21dd43f98a710fe2275400480030c3600ec01485d70e45002e01480090c3600ec6398000800f0d7c006800a800b0024001861b007600041fa80290bae39643fc87750c4617bc21083e30ff61e9c3f88a1f0e66003c41388f7121a303403d81fd19e60b5436e8148800300140008007128e235c0108454800b000400280090006186c01d8007128e0aa4479866704ae0b440bf828705160d0c32c8963002e25fa003c2b100030014001800f121a23ec00088bf000e000c007890d0012186c0148b430fe21fcc3c38a71002220c4419858103ae05bc009890304620ab41ae822f05fd004e2c089a10c2601ac117837a802300246a480288003000c007890d11f600140008007857a0912000c0290012000c30d803b04c2000412686590ff21dd43f88787000a0a1c00788fb0bae00842c0839d000e240c04280c902ea13e43458b4f05ae189411f8ba0800f002430d803b0cb21fcc53887f1143e0024001861b007600a42eb855f0c82151c011400184c2000c007890d11f6001423f804500020914267894e8003000c007890d00f60b4412b866711f60114002847f0322209c47b80090c3600ec0148435002616040ab890308362a0c32b834d0fe21ff43f987330f0e287c00a80bb13ae312c14e82170bda32a40658ca7022a279c5bd81af0172000400e40058006003c0048029000a001c486894711ae27f422a400785620014001800f0012186c01d80290bae23dc41388fb117e001c24986570fe21fec3fc8733143e1e9c3ba83e3181a01ec0c482d5003e2fa467f8304800f175c2b98245181a27f400c40058006003c004861b007600a40028007004e213c497894712fe006c43b87ef05161fc40e183570022070200dc003000a25fc497884f003500b62fa8d66804f0ac4003401b8036055a003c003000a003c004861b007600a448688f7104e23ec481802709261fbc0e181dd000e0912013c5d7181a27f404e801904890096004861b007631cc014402388e6095430a402180ae002200fc009000600a42a5829080370024001861b007600a42eb89c90baa345411b823f0f5e1ecc4ea8a1f0fba2e7437f826507e2219a003c0290012175c30d803b0006195c3f98a71124e006c3fc877507c6001c3f88a1f0c822f5c3b48be700ba2222009c0290012000c1688117004a004a00ac9ef0e661e1c688825907e611640f58520802700a400485930a92095c00186670bae)) (q (ReplayFast.packedGroup 3 0x287c538800d037a25cc15488f30cce003c46b883103ae15e415c864f0d1e1a442f584e70d9201cc3d6400f91e627bc43b828b05a2073c079400d8006002430d803b0002001c32b87f1143e24bc4278005055223cc5f582af0012000c30d803b0052195c3fc87750bae0fd431185ef07c6005c3fd87a719e607f43dd400b80020d7c004861b007600a42eb800b000e00343bb897280170014000835f0006001c01281d9048a00ac46b400785620016000835f0006003c004861b007600a42eb890d000a001c32b87f10fe6287c538800b048a133c0088013106220cc0eb8579057205bc32786610ce6303434782ff0bd6) (ReplayFast.packedGroup 0 0x2880010012000c30d803b0052175c002800b000e195c3f887f30022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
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
  intro h44 h58 h59 h60 h62 h64 h82 h84 h90 h92 h94 h122 h123 h128
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1092,Z2035,Z2832⟩,⟨⟨(R u7 Z341 7),Z3965,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2270 u124 124),(R u94 Z3204 94)⟩,⟨⟨Z581,Z4070,Z581,Z581⟩,Z1605,Z2409,Z3452⟩,⟨⟨Z765,Z4146,Z765,Z765⟩,Z1857,Z2633,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3906,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1163 71),(R u57 Z2076 57),Z2875⟩,⟨⟨(R u1 Z398 1),(R Z4002 u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1472 u30 30),(R u101 Z2313 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z638,Z4090,Z638,Z638⟩,(R u37 (R u1 Z1678 1) 37),(R Z2459 u64 64),Z3545⟩,⟨Z791,(R u37 Z1885 37),Z2659,Z3758⟩⟩,⟨⟨⟨Z185,Z3926,Z185,Z185⟩,Z1202,(R Z2142 u58 58),(R u57 Z2923 57)⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,Z1557,Z2356,Z3336⟩,⟨⟨(R Z676 u30 30),(R Z4108 u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1734,(R Z2485 u128 128),Z3616⟩,⟨(R u1 Z827 1),(R u37 Z1910 37),(R u101 Z2736 101),Z3789⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3946,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1341,Z2205,Z3105⟩,⟨⟨Z535,Z4053,Z535,Z535⟩,Z1583,Z2377,Z3397⟩,⟨⟨(R u71 Z733 71),(R Z4128 u62 62),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1819,(R Z2564 u18 18),Z3661⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u37 (R u7 Z1973 7) 37),Z2793,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3882,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1101 u18 18) u30 30),Z2051,Z2837⟩,⟨⟨Z360,Z3969,Z360,Z360⟩,(R u60 Z1401 60),Z2276,Z3226⟩,⟨⟨(R (R Z596 u74 74) u92 92),Z4074,(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,(R Z1627 u30 30),Z2415,Z3472⟩,⟨⟨Z771,(R Z4151 u62 62),Z771,Z771⟩,Z1865,(R Z2642 u123 123),Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3910,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R Z2884 u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4006 u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 (R u90 Z1527 90) 94),(R u101 Z2322 101),Z3319⟩,⟨⟨(R Z650 u69 69),Z4094,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2463,Z3574⟩,⟨Z797,(R u101 Z1891 101),(R u84 Z2680 84),Z3763⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,(R u84 Z1215 84),(R (R Z2166 u74 74) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z503,Z4040,Z503,Z503⟩,Z1562,Z2362,Z3341⟩,⟨⟨(R u94 Z688 94),Z4113,(R u94 Z688 94),(R u94 Z688 94)⟩,(R (R Z1762 u66 66) u114 114),(R u57 Z2490 57),Z3632⟩,⟨Z917,(R u101 Z1932 101),(R u101 Z2745 101),Z3806⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3950,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1349,(R Z2221 u123 123),(R u57 Z3123 57)⟩,⟨⟨Z544,Z4057,Z544,Z544⟩,Z1588,Z2383,Z3420⟩,⟨⟨(R u71 Z742 71),Z4132,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1837,Z2597,Z3670⟩,⟨(R (R u84 Z1021 84) u92 92),(R u101 (R u71 Z1999 71) 101),(R (R Z2805 u86 86) u114 114),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2056,Z2847⟩,⟨⟨(R u71 Z368 71),Z3973,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1447,(R u37 Z2285 37),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z602,Z4079,Z602,Z602⟩,(R Z1631 u64 64),Z2430,Z3486⟩,⟨⟨Z775,(R (R Z4156 u62 62) u114 114),Z775,Z775⟩,Z1869,Z2647,Z3733⟩⟩,⟨⟨⟨Z141,Z3916,Z141,Z141⟩,Z1177,(R u121 Z2109 121),Z2892⟩,⟨⟨Z447,(R Z4010 u86 86),Z447,Z447⟩,(R u94 (R u90 Z1539 90) 94),Z2333,Z3323⟩,⟨⟨Z656,(R Z4100 u62 62),Z656,Z656⟩,Z1725,Z2470,Z3586⟩,⟨Z803,(R u101 Z1898 101),(R u37 Z2703 37),Z3776⟩⟩,⟨⟨⟨Z288,(R Z3936 u62 62),Z288,Z288⟩,(R u84 Z1227 84),Z2170,(R u121 Z2940 121)⟩,⟨⟨Z515,(R Z4044 u114 114),Z515,Z515⟩,Z1566,Z2368,Z3359⟩,⟨⟨(R u7 Z707 7),Z4118,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1787,(R u57 Z2503 57),Z3645⟩,⟨(R Z940 u20 20),(R u101 Z1937 101),Z2757,Z3821⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z3954 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1364 u59 59),Z2253,(R u121 Z3137 121)⟩,⟨⟨Z548,Z4061,Z548,Z548⟩,Z1594,Z2389,Z3428⟩,⟨⟨(R u71 Z749 71),Z4136,(R u71 Z749 71),(R u71 Z749 71)⟩,(R Z1844 u44 44),Z2607,Z3690⟩,⟨Z1041,Z2025,Z2811,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3898,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1146 7),Z2064,Z2858⟩,⟨⟨Z387,(R Z3978 u62 62),Z387,Z387⟩,(R Z1468 u30 30),(R u37 Z2294 37),Z3257⟩,⟨⟨(R Z621 u5 5),Z4086,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1657 u92 92) u128 128),Z2439,Z3506⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,(R u37 Z1875 37),(R u60 Z2652 60),Z3752⟩⟩,⟨⟨⟨Z159,Z3922,Z159,Z159⟩,Z1191,Z2135,Z2908⟩,⟨⟨Z458,(R (R Z4015 u62 62) u86 86),Z458,Z458⟩,Z1553,Z2344,Z3327⟩,⟨⟨Z665,Z4104,Z665,Z665⟩,Z1729,Z2479,Z3596⟩,⟨Z808,Z1905,Z2722,Z3783⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3941 u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,(R u57 Z1250 57),(R (R Z2194 u44 44) u59 59),(R (R u60 (R (R Z3074 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z525,Z4049,Z525,Z525⟩,Z1572,Z2372,Z3385⟩,⟨⟨(R u7 Z720 7),Z4122,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1813,(R (R Z2537 u81 81) u114 114),Z3652⟩,⟨Z961,(R u101 Z1941 101),Z2769,Z3826⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3959,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1384,Z2260,(R u121 Z3144 121)⟩,⟨⟨(R Z570 u44 44),Z4066,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1600,Z2401,Z3436⟩,⟨⟨Z759,(R Z4141 u114 114),Z759,Z759⟩,Z1851,(R Z2618 u59 59),Z3706⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2030,Z2821,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1097 u18 18) u30 30),Z2036,Z2833⟩,⟨⟨(R u7 Z342 7),Z3966,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1392 u92 92) u123 123),(R Z2272 u124 124),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z590,Z4071,Z590,Z590⟩,Z1606,Z2411,Z3454⟩,⟨⟨Z768,(R Z4147 u114 114),Z768,Z768⟩,Z1858,Z2636,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3907,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1165 71),(R u57 Z2080 57),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z401 1),(R Z4003 u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u94 Z1475 94),(R u101 Z2316 101),(R Z3263 u123 123)⟩,⟨⟨(R Z646 u69 69),(R Z4091 u114 114),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2460 u44 44) u64 64),Z3548⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),(R u60 Z2661 60),Z3759⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z3927 u114 114),(R u84 Z186 84),(R u84 Z186 84)⟩,(R Z1203 u20 20),(R (R Z2143 u44 44) u58 58),(R u57 Z2924 57)⟩,⟨⟨Z497,Z4037,Z497,Z497⟩,Z1558,Z2358,Z3337⟩,⟨⟨(R Z678 u30 30),Z4109,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1735,(R Z2486 u128 128),Z3618⟩,⟨(R u1 Z828 1),(R u37 Z1911 37),(R u101 Z2738 101),Z3791⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3947,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1344,(R Z2217 u123 123),(R u57 Z3116 57)⟩,⟨⟨Z538,Z4054,Z538,Z538⟩,Z1584,Z2379,Z3410⟩,⟨⟨(R u71 Z736 71),(R Z4129 u62 62),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1821,(R (R Z2565 u18 18) u58 58),Z3663⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u37 (R u7 Z1974 7) 37),(R (R Z2801 u86 86) u114 114),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1102 u18 18) u30 30),Z2052,Z2839⟩,⟨⟨(R u71 Z363 71),Z3970,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u60 Z1404 60),(R u37 Z2278 37),Z3231⟩,⟨⟨(R Z597 u92 92),Z4075,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1628 u30 30) u64 64),Z2418,Z3477⟩,⟨⟨Z772,Z4152,Z772,Z772⟩,Z1866,(R Z2644 u123 123),Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3913,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R Z2885 u64 64)⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z4007 u86 86),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,(R u94 (R u90 Z1532 90) 94),Z2325,Z3320⟩,⟨⟨(R Z651 u69 69),Z4095,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1712,Z2465,Z3575⟩,⟨Z799,(R u101 Z1892 101),(R u84 Z2683 84),Z3764⟩⟩,⟨⟨⟨Z264,Z3931,Z264,Z264⟩,Z1217,(R (R Z2167 u74 74) u122 122),(R u57 Z2928 57)⟩,⟨⟨Z509,Z4041,Z509,Z509⟩,Z1563,Z2365,Z3351⟩,⟨⟨(R u94 Z694 94),Z4114,(R u94 Z694 94),(R u94 Z694 94)⟩,(R (R Z1763 u66 66) u114 114),(R u57 Z2493 57),Z3633⟩,⟨Z932,(R u101 Z1933 101),Z2748,Z3810⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3951,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1355,(R Z2222 u123 123),(R u57 Z3124 57)⟩,⟨⟨Z545,Z4058,Z545,Z545⟩,Z1589,Z2385,Z3424⟩,⟨⟨(R u71 Z745 71),Z4133,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1839 u44 44),Z2598,Z3674⟩,⟨Z1025,(R u101 (R u71 Z2000 71) 101),Z2806,Z3840⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3895,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u7 Z1137 7),Z2057,Z2850⟩,⟨⟨(R u71 Z369 71),(R Z3974 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1459,(R u37 Z2287 37),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z605,Z4080,Z605,Z605⟩,(R (R Z1632 u30 30) u64 64),Z2432,Z3500⟩,⟨⟨Z776,(R Z4157 u114 114),Z776,Z776⟩,Z1870,Z2648,Z3742⟩⟩,⟨⟨⟨Z152,Z3919,Z152,Z152⟩,Z1182,Z2112,Z2901⟩,⟨⟨Z451,(R (R Z4011 u86 86) u114 114),Z451,Z451⟩,(R u94 Z1542 94),Z2336,Z3324⟩,⟨⟨Z657,Z4101,Z657,Z657⟩,Z1726,Z2472,Z3589⟩,⟨Z804,(R u101 Z1899 101),(R u37 Z2710 37),Z3778⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),Z3937,(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,Z1228,Z2188,(R u121 Z2942 121)⟩,⟨⟨Z520,Z4045,Z520,Z520⟩,Z1568,Z2369,Z3372⟩,⟨⟨(R u7 Z710 7),Z4119,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1788,(R u57 Z2506 57),Z3647⟩,⟨(R u84 Z948 84),(R u101 Z1938 101),Z2760,Z3823⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3955,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1365 u59 59),Z2254,(R u121 Z3138 121)⟩,⟨⟨Z551,(R Z4063 u62 62),Z551,Z551⟩,Z1595,Z2392,Z3432⟩,⟨⟨(R u71 Z751 71),(R Z4138 u62 62),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1845,Z2613,Z3696⟩,⟨(R Z1046 u5 5),Z2026,Z2813,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3901 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1148 7),(R u57 Z2067 57),Z2859⟩,⟨⟨(R u1 Z389 1),Z3979,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1469 u30 30),Z2299,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z625 u5 5),Z4087,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2456 u44 44) u64 64),Z3519⟩,⟨⟨Z785,(R Z4163 u62 62),Z785,Z785⟩,(R u37 Z1879 37),Z2653,Z3754⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3923,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1196,(R (R Z2138 u44 44) u58 58),(R Z2909 u128 128)⟩,⟨⟨(R Z461 u26 26),(R Z4016 u86 86),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1554,Z2347,Z3328⟩,⟨⟨Z670,Z4105,Z670,Z670⟩,Z1730,(R Z2482 u128 128),Z3613⟩,⟨Z809,(R u37 Z1906 37),(R u101 Z2729 101),Z3784⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3943,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1251 57),(R (R Z2195 u44 44) u59 59),(R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z526,Z4050,Z526,Z526⟩,Z1580,Z2373,Z3386⟩,⟨⟨(R u7 Z722 7),Z4123,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1814,Z2544,Z3653⟩,⟨(R Z969 u81 81),Z1957,Z2772,Z3827⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z3961 u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1388 u89 89) u92 92),Z2262,(R u121 Z3149 121)⟩,⟨⟨(R Z571 u44 44),Z4067,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1601,Z2404,Z3437⟩,⟨⟨Z761,Z4142,Z761,Z761⟩,Z1852,(R Z2619 u59 59),Z3707⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2031,Z2824,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3880,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1098 u18 18) u30 30),Z2048,Z2834⟩,⟨⟨(R u7 Z343 7),Z3967,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1393 u89 89) u123 123),(R Z2273 u124 124),Z3211⟩,⟨⟨(R (R Z593 u74 74) u92 92),Z4072,(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,Z1611,Z2412,Z3458⟩,⟨⟨Z769,Z4148,Z769,Z769⟩,Z1859,Z2639,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),Z2086,(R Z2881 u64 64)⟩,⟨⟨Z410,(R Z4004 u86 86),Z410,Z410⟩,(R u94 Z1476 94),(R u101 Z2317 101),Z3317⟩,⟨⟨(R Z647 u69 69),(R Z4092 u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2461 u44 44) u64 64),Z3551⟩,⟨Z795,(R u101 Z1889 101),(R u60 Z2664 60),Z3760⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z3928 u114 114),(R u84 Z187 84),(R u84 Z187 84)⟩,(R Z1205 u20 20),Z2144,(R u57 Z2925 57)⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,Z1559,Z2359,Z3338⟩,⟨⟨(R u94 Z681 94),Z4110,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1749,(R Z2487 u128 128),Z3619⟩,⟨(R u1 Z830 1),(R u37 Z1913 37),(R u101 Z2740 101),Z3792⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3948,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1346,(R Z2219 u123 123),(R u57 Z3117 57)⟩,⟨⟨Z540,Z4055,Z540,Z540⟩,Z1585,Z2380,Z3413⟩,⟨⟨(R u71 Z739 71),Z4130,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1822,(R (R Z2567 u18 18) u58 58),Z3665⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u101 (R u71 Z1988 71) 101),(R (R Z2802 u86 86) u114 114),Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3884,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1129,Z2054,Z2841⟩,⟨⟨(R u71 Z365 71),Z3971,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u60 Z1413 60),(R u37 Z2281 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R (R Z598 u74 74) u92 92),(R Z4077 u62 62),(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,(R (R Z1629 u30 30) u64 64),Z2420,Z3479⟩,⟨⟨Z773,(R Z4153 u114 114),Z773,Z773⟩,Z1867,(R Z2645 u123 123),Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3914,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),(R u121 Z2102 121),Z2886⟩,⟨⟨Z441,(R Z4008 u86 86),Z441,Z441⟩,(R u94 (R u90 Z1533 90) 94),Z2329,Z3321⟩,⟨⟨Z652,Z4096,Z652,Z652⟩,Z1723,Z2466,Z3578⟩,⟨Z801,(R u101 Z1895 101),(R u84 Z2692 84),Z3767⟩⟩,⟨⟨⟨Z267,Z3932,Z267,Z267⟩,(R u84 Z1225 84),(R (R Z2168 u74 74) u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z512,Z4042,Z512,Z512⟩,Z1564,Z2366,Z3352⟩,⟨⟨(R Z700 u74 74),Z4115,(R Z700 u74 74),(R Z700 u74 74)⟩,Z1765,(R u57 Z2497 57),Z3635⟩,⟨Z935,(R u101 Z1934 101),Z2753,Z3818⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3952,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1358,Z2250,(R u121 Z3132 121)⟩,⟨⟨Z546,(R Z4059 u114 114),Z546,Z546⟩,Z1590,Z2386,Z3425⟩,⟨⟨(R u71 Z746 71),(R Z4134 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1842 u44 44),Z2600,Z3675⟩,⟨Z1028,Z2011,Z2807,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3896,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1139 7),Z2059,Z2855⟩,⟨⟨(R u71 Z370 71),Z3975,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1461,(R u37 Z2290 37),(R Z3237 u59 59)⟩,⟨⟨Z609,Z4083,Z609,Z609⟩,(R u94 Z1634 94),Z2434,Z3501⟩,⟨⟨Z777,Z4158,Z777,Z777⟩,(R u37 Z1873 37),(R u60 Z2649 60),Z3743⟩⟩,⟨⟨⟨Z154,Z3920,Z154,Z154⟩,Z1184,Z2117,(R Z2906 u128 128)⟩,⟨⟨Z453,(R Z4012 u86 86),Z453,Z453⟩,(R u94 (R u90 Z1545 90) 94),Z2340,Z3325⟩,⟨⟨Z659,Z4102,Z659,Z659⟩,Z1727,Z2474,Z3591⟩,⟨Z805,(R u101 Z1901 101),(R u37 Z2712 37),Z3780⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3938,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,(R Z1232 u86 86),(R (R Z2191 u44 44) u59 59),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨Z522,Z4046,Z522,Z522⟩,Z1569,Z2370,Z3382⟩,⟨⟨(R u7 Z713 7),(R Z4120 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1791,Z2511,Z3649⟩,⟨(R u84 Z950 84),(R u101 Z1939 101),Z2765,Z3824⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3956,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1366 u59 59),Z2256,(R u121 Z3142 121)⟩,⟨⟨(R Z568 u44 44),Z4064,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1597,Z2394,Z3433⟩,⟨⟨Z754,Z4139,Z754,Z754⟩,Z1846,(R Z2615 u59 59),Z3701⟩,⟨(R Z1049 u5 5),Z2028,Z2815,Z3860⟩⟩⟩,⟨⟨⟨⟨(R Z61 u18 18),(R Z3902 u86 86),(R Z61 u18 18),(R Z61 u18 18)⟩,(R u7 Z1149 7),(R u57 Z2070 57),Z2862⟩,⟨⟨(R u1 Z392 1),(R Z4000 u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1470 u30 30),(R u101 Z2304 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z626,Z4088,Z626,Z626⟩,(R u37 (R u1 Z1672 1) 37),(R Z2457 u44 44),Z3530⟩,⟨⟨Z788,Z4164,Z788,Z788⟩,(R u37 Z1880 37),(R u60 Z2655 60),Z3756⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3924,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1197,(R (R Z2140 u44 44) u58 58),(R Z2910 u128 128)⟩,⟨⟨(R Z464 u26 26),Z4034,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1555,(R Z2353 u62 62),Z3331⟩,⟨⟨(R Z673 u30 30),Z4106,(R Z673 u30 30),(R Z673 u30 30)⟩,Z1731,Z2483,Z3614⟩,⟨(R u1 Z823 1),(R u37 Z1907 37),(R u101 Z2732 101),Z3786⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3944,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1253 57),Z2201,(R u60 (R (R (R Z3076 u44 44) u58 58) u59 59) 60)⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,Z1581,Z2374,Z3388⟩,⟨⟨(R u7 Z723 7),Z4124,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1817,(R Z2562 u58 58),Z3656⟩,⟨(R u84 (R u82 Z997 82) 84),(R u37 (R u7 Z1962 7) 37),(R Z2778 u62 62),Z3828⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3963,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2264,(R u121 Z3150 121)⟩,⟨⟨(R Z572 u44 44),Z4068,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1602,Z2406,Z3439⟩,⟨⟨Z762,Z4143,Z762,Z762⟩,Z1853,(R Z2620 u59 59),Z3708⟩,⟨Z1079,Z2033,Z2829,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3881,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1100 u30 30),Z2049,Z2836⟩,⟨⟨(R u7 Z344 7),Z3968,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1400,(R Z2274 u124 124),Z3225⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R Z4073 u114 114),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,Z1614,Z2414,Z3469⟩,⟨⟨Z770,Z4149,Z770,Z770⟩,Z1862,(R Z2641 u123 123),Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3909,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),(R u121 Z2093 121),Z2882⟩,⟨⟨(R u65 Z424 65),(R Z4005 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1499 u89 89),(R u101 Z2320 101),Z3318⟩,⟨⟨(R Z649 u69 69),Z4093,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),Z2462,Z3572⟩,⟨Z796,(R u101 Z1890 101),Z2679,Z3762⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3929,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u84 Z1213 84),(R Z2164 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z500,Z4039,Z500,Z500⟩,Z1560,Z2361,Z3339⟩,⟨⟨(R u94 Z686 94),(R Z4112 u62 62),(R u94 Z686 94),(R u94 Z686 94)⟩,(R (R Z1761 u66 66) u114 114),Z2488,Z3620⟩,⟨(R Z833 u18 18),Z1931,(R u101 Z2742 101),Z3801⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3949,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1347,(R Z2220 u123 123),(R u57 Z3118 57)⟩,⟨⟨Z541,Z4056,Z541,Z541⟩,Z1586,Z2382,Z3415⟩,⟨⟨(R u71 Z740 71),Z4131,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1831,Z2594,Z3666⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u101 (R u71 Z1997 71) 101),(R (R Z2804 u86 86) u114 114),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3885,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1132 7),Z2055,Z2843⟩,⟨⟨(R u71 Z367 71),Z3972,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1415 u20 20) u26 26),(R u37 Z2284 37),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z599,Z4078,Z599,Z599⟩,(R (R Z1630 u30 30) u64 64),Z2424,Z3483⟩,⟨⟨Z774,(R Z4154 u114 114),Z774,Z774⟩,Z1868,(R Z2646 u123 123),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3915,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),(R u121 Z2106 121),Z2888⟩,⟨⟨Z444,(R Z4009 u86 86),Z444,Z444⟩,(R u94 (R u90 Z1538 90) 94),Z2330,Z3322⟩,⟨⟨Z653,(R Z4099 u62 62),Z653,Z653⟩,Z1724,Z2468,Z3579⟩,⟨Z802,(R u101 Z1896 101),Z2700,Z3775⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z3935 u62 62),(R Z269 u5 5),(R Z269 u5 5)⟩,(R u84 Z1226 84),(R (R Z2169 u74 74) u122 122),(R u121 Z2939 121)⟩,⟨⟨Z514,Z4043,Z514,Z514⟩,Z1565,Z2367,Z3353⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,Z1773,(R u57 Z2499 57),Z3644⟩,⟨(R Z938 u20 20),(R u101 Z1936 101),Z2754,Z3820⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3953,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1363 u59 59),Z2251,(R u121 Z3136 121)⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,Z1592,Z2388,Z3427⟩,⟨⟨(R u71 Z748 71),Z4135,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1843 u44 44),Z2601,Z3689⟩,⟨Z1032,Z2022,Z2808,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3897,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1145 7),Z2060,Z2856⟩,⟨⟨Z386,Z3976,Z386,Z386⟩,Z1463,(R u37 Z2291 37),Z3251⟩,⟨⟨(R Z620 u5 5),Z4085,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u94 Z1635 94),Z2435,Z3505⟩,⟨⟨Z778,(R Z4160 u62 62),Z778,Z778⟩,(R u37 Z1874 37),Z2650,Z3746⟩⟩,⟨⟨⟨Z156,Z3921,Z156,Z156⟩,Z1186,Z2126,(R Z2907 u128 128)⟩,⟨⟨Z455,(R Z4013 u86 86),Z455,Z455⟩,(R u94 (R Z1550 u86 86) 94),Z2342,Z3326⟩,⟨⟨Z663,Z4103,Z663,Z663⟩,Z1728,Z2476,Z3593⟩,⟨Z806,(R u101 (R Z1904 u69 69) 101),(R u37 Z2716 37),Z3782⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3939,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1248 57),(R (R Z2193 u44 44) u59 59),(R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z523,(R Z4048 u62 62),Z523,Z523⟩,Z1571,Z2371,Z3384⟩,⟨⟨(R u7 Z714 7),(R Z4121 u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1799,(R u121 Z2525 121),Z3651⟩,⟨(R u84 Z952 84),(R u101 Z1940 101),Z2766,Z3825⟩⟩,⟨⟨⟨Z334,(R Z3958 u62 62),Z334,Z334⟩,(R Z1367 u59 59),Z2258,(R u121 Z3143 121)⟩,⟨⟨(R Z569 u44 44),Z4065,(R Z569 u44 44),(R Z569 u44 44)⟩,Z1598,Z2395,Z3434⟩,⟨⟨Z758,Z4140,Z758,Z758⟩,Z1849,(R Z2616 u59 59),Z3703⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2029,Z2817,Z3861⟩⟩⟩,⟨⟨⟨⟨Z88,Z3905,Z88,Z88⟩,(R u71 Z1158 71),(R u57 Z2074 57),Z2863⟩,⟨⟨(R u1 Z396 1),(R Z4001 u86 86),(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1471 u30 30),(R u101 Z2307 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z637,Z4089,Z637,Z637⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2458 u44 44) u64 64),Z3534⟩,⟨⟨Z790,(R Z4167 u62 62),Z790,Z790⟩,(R u37 Z1882 37),(R u60 Z2658 60),Z3757⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3925,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1198,(R (R Z2141 u44 44) u58 58),(R Z2911 u128 128)⟩,⟨⟨Z493,Z4035,Z493,Z493⟩,Z1556,(R Z2354 u62 62),Z3333⟩,⟨⟨(R Z675 u30 30),Z4107,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1732,(R Z2484 u128 128),Z3615⟩,⟨(R u1 Z825 1),(R u37 Z1908 37),(R u101 Z2734 101),Z3787⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3945,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1254 57),Z2203,(R (R u60 (R (R Z3078 u44 44) u58 58) 60) u64 64)⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,Z1582,Z2375,Z3390⟩,⟨⟨(R u7 Z725 7),Z4125,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1818,(R (R Z2563 u18 18) u58 58),Z3658⟩,⟨(R u84 (R u82 Z999 82) 84),(R u37 (R u7 Z1971 7) 37),Z2781,Z3829⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3964,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2267,(R u94 Z3194 94)⟩,⟨⟨Z579,Z4069,Z579,Z579⟩,Z1603,Z2408,Z3443⟩,⟨⟨Z764,(R Z4145 u62 62),Z764,Z764⟩,Z1855,Z2632,Z3710⟩,⟨Z1080,Z2034,Z2830,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
