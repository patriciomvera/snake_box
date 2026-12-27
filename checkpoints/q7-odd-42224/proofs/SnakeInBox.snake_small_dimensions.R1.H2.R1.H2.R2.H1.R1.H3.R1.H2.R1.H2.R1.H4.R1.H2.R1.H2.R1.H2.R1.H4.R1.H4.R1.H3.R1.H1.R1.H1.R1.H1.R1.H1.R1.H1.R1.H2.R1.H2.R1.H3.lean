import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2445857 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473689) (lf 286725) (lf 286725)) (node (lf 123705863954585) (lf 116560715481146) (lf 123705863954585) (lf 123705863954585)) (lf 140750240579744) (lf 59930162520101)) (node (node (lf 918828892453707908) (lf 3457357) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8486322024707295297670) (lf 131956831289446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5436448781) (lf 1941613)) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 990910679573217476) (lf 13577312605488242360368)) (node (node (lf 120407194837147) (lf 16644243480) (lf 120407194837147) (lf 120407194837147)) (lf 100617260679318) (lf 123709890978005) (lf 141304224768237))) (node (node (node (lf 4630814725) (lf 3178789) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 15301640259) (lf 11208532131) (lf 11208532131)) (lf 55531042054213) (lf 8707908163813707907236)) (node (node (lf 1187857) (lf 3244383) (lf 1187857) (lf 1187857)) (lf 1400875) (lf 778319) (lf 68726792233005)) (node (node (lf 6641530511650192507012) (lf 10201653272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16174686383) (lf 53332287332377) (lf 9445818463007429755056)) (node (node (lf 10478164982626875818004) (lf 138548935098396) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 9224227824150619963546) (lf 8265136760400524181660) (lf 1720442135247568958))) (node (node (node (lf 319495) (lf 3359031) (lf 319495) (lf 319495)) (node (lf 10773348923200854310916) (lf 16107044936) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12027736546106338197510) (lf 1071984270166999238)) (node (node (lf 7674638256168252833928) (lf 3506533) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1053944579064422562) (lf 101553310987325458780586000) (lf 130307497500845)) (node (node (lf 100615985488019) (lf 1695751) (lf 100615985488019) (lf 100615985488019)) (lf 3959873587) (lf 6376104027) (lf 1859763)) (node (node (lf 1302559) (lf 100067638165556) (lf 1302559) (lf 1302559)) (lf 12684992669) (lf 12986944728738600517664) (lf 3195139))) (node (node (node (lf 684626317392527492) (lf 3211591) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229436549) (lf 16913129596) (lf 125906229436549) (lf 125906229436549)) (lf 745551) (lf 136905372803301)) (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 8707709976289488486564) (lf 14698569875) (lf 110620845065368920025317422)) (node (node (lf 119307280507017) (lf 16912539772) (lf 119307280507017) (lf 119307280507017)) (lf 3557072917) (lf 1810525) (lf 1007723)) (node (node (lf 14966579351) (lf 13087719478) (lf 14966579351) (lf 14966579351)) (lf 12819325103) (lf 1859683) (lf 3383707)))) (node (node (node (node (lf 1335429) (lf 3195163) (lf 1335429) (lf 1335429)) (node (lf 123705863938201) (lf 131953878499386) (lf 123705863938201) (lf 123705863938201)) (lf 1597507) (lf 107598382910851810972958756)) (node (node (lf 647215) (lf 3227987) (lf 647215) (lf 647215)) (node (lf 11879637129) (lf 138554572243056) (lf 11879637129) (lf 11879637129)) (lf 14027432133) (lf 68726792478821)) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 990910679573102740) (lf 132507192107217)) (node (node (lf 102815008776339) (lf 100066027552796) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 121510733455517) (lf 139105067180221))) (node (node (node (lf 11074084997) (lf 3326247) (lf 11074084997) (lf 11074084997)) (node (lf 15235080355) (lf 16107044931) (lf 15235080355) (lf 15235080355)) (lf 55530505150469) (lf 1892455)) (node (node (lf 3288604689) (lf 3375457) (lf 3288604689) (lf 3288604689)) (lf 58826892337187) (lf 1827023) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 11543830572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16174686381) (lf 15101272277) (lf 974899)) (node (node (lf 121506572230805) (lf 11543273516) (lf 121506572230805) (lf 121506572230805)) (lf 12685107373) (lf 9298167940976408625308) (lf 141304224751841))) (node (node (node (lf 1368199) (lf 3522871) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 14228774996) (lf 99517413499043) (lf 99517413499043)) (lf 40136939708425) (lf 1071983720075411622)) (node (node (lf 1812127763) (lf 3424615) (lf 1812127763) (lf 1812127763)) (lf 24741897609229) (lf 1080987069898670284) (lf 8855504637150434525356)) (node (node (lf 1253401) (lf 14228185172) (lf 1253401) (lf 1253401)) (lf 12282405043) (lf 6107586587) (lf 974903)) (node (node (lf 2080595991) (lf 12080185396) (lf 2080595991) (lf 2080595991)) (lf 139100905971885) (lf 123710025212065) (lf 3285391))) (node (node (node (lf 24740957888517) (lf 3408201) (lf 24740957888517) (lf 24740957888517)) (node (lf 56628540137507) (lf 131955623329876) (lf 56628540137507) (lf 56628540137507)) (lf 1679555) (lf 1117024664621465828)) (node (node (lf 29139004465171) (lf 3441009) (lf 29139004465171) (lf 29139004465171)) (lf 8707709976289488437388) (lf 51132995624981) (lf 131407411994799)) (node (node (lf 972865490711134356) (lf 100065759117336) (lf 972865490711134356) (lf 972865490711134356)) (lf 99517749035156) (lf 68725718605909) (lf 16980599019)) (node (node (lf 18144022470681) (lf 116560447045686) (lf 18144022470681) (lf 18144022470681)) (lf 105015911309487) (lf 7181492323) (lf 3211535)))) (node (node (node (node (lf 1335443) (lf 3391773) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 1597512) (lf 123705863905425) (lf 123705863905425)) (lf 811075) (lf 130307766132963)) (node (node (lf 1433745) (lf 3391829) (lf 1433745) (lf 1433745)) (lf 15637815461) (lf 15906480325) (lf 62129722662989)) (node (node (lf 117108525703317) (lf 3359103) (lf 117108525703317) (lf 117108525703317)) (lf 1450033) (lf 14966907031) (lf 132507057856721)) (node (node (lf 837756402579759250) (lf 10469572636) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124557991190806554) (lf 123709890928797) (lf 1153060609606910172))) (node (node (node (lf 13221601413) (lf 3522861) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 16912449603) (lf 29140078338083) (lf 29140078338083)) (lf 125908377247941) (lf 108203214755541699262988326)) (node (node (lf 9731940489) (lf 3490145) (lf 9731940489) (lf 9731940489)) (lf 102815948431523) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 10256524826167014998022) (lf 12214919222) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1450129) (lf 15101272217) (lf 811091)) (node (node (lf 121506572181645) (lf 13892943916) (lf 121506572181645) (lf 121506572181645)) (lf 103916399665309) (lf 12913153249393756454942) (lf 17249050849))) (node (node (node (lf 40133315338245) (lf 3440955) (lf 40133315338245) (lf 40133315338245)) (node (lf 11611185285) (lf 15302516836) (lf 11611185285) (lf 11611185285)) (lf 44535120437257) (lf 62129454243913)) (node (node (lf 10403094675) (lf 3359083) (lf 10403094675) (lf 10403094675)) (lf 11068532859376786243596) (lf 6107603027) (lf 1957999)) (node (node (lf 1677893641) (lf 15301927012) (lf 1677893641) (lf 1677893641)) (lf 12550856883) (lf 16846135515) (lf 17181909208)) (node (node (lf 10805829787) (lf 123157382692916) (lf 10805829787) (lf 10805829787)) (lf 1564735) (lf 141302345474257) (lf 3424517))) (node (node (node (lf 95117487743109) (lf 3539273) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419427) (lf 126458870415456) (lf 11745419427) (lf 11745419427)) (lf 1925327) (lf 16040960235)) (node (node (lf 29139004497941) (lf 3539313) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 12544182333624451366932) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 10201137176) (lf 1269787) (lf 1269787)) (lf 4228309015) (lf 53332555767837) (lf 16846119099)) (node (node (lf 53328528777233) (lf 131953610063926) (lf 53328528777233) (lf 53328528777233)) (lf 17248542909) (lf 15772459235) (lf 3326223)))) (node (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 14227767363) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 130307766132901)) (node (node (lf 1433759) (lf 3539285) (lf 1433759) (lf 1433759)) (lf 1044931881714614408) (lf 15906480269) (lf 62129722466349)) (node (node (lf 99516339626117) (lf 3473791) (lf 99516339626117) (lf 99516339626117)) (lf 11879702701) (lf 122060287819926) (lf 9445818464107210014896)) (node (node (lf 18143888236565) (lf 125354795368476) (lf 18143888236565) (lf 18143888236565)) (lf 102816351084699) (lf 121510330736797) (lf 1153060608667254972))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 55528894341157) (lf 14227767368) (lf 55528894341157) (lf 55528894341157)) (lf 1026932878448541828) (lf 128108608413863)) (node (node (lf 14026940553) (lf 3375461) (lf 14026940553) (lf 14026940553)) (lf 129205167022243) (lf 62128917192777) (lf 139104396091565)) (node (node (lf 10268893331) (lf 1105987) (lf 10268893331) (lf 10268893331)) (lf 3691421747) (lf 136903762026649) (lf 2056419)) (node (node (lf 8117414157133615939732) (lf 126455380754476) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021021) (lf 1008928926708908190) (lf 17248952545))) (node (node (node (lf 84122371432581) (lf 3350935) (lf 84122371432581) (lf 84122371432581)) (node (lf 15369281669) (lf 16107823216) (lf 15369281669) (lf 15369281669)) (lf 99135164195684672269221896) (lf 15638257893)) (node (node (lf 14161207443) (lf 3309933) (lf 14161207443) (lf 14161207443)) (lf 130304812884139) (lf 14698586323) (lf 62129856897071)) (node (node (lf 88520954929301) (lf 16107233392) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 14967070875) (lf 1024123)) (node (node (lf 10671579287) (lf 16644472884) (lf 10671579287) (lf 10671579287)) (lf 4228309039) (lf 9445746397716005191840) (lf 3490053))) (node (node (node (lf 95118293049477) (lf 3260747) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503581351) (lf 126459138850916) (lf 15503581351) (lf 15503581351)) (lf 1053962173398220994) (lf 16040943843)) (node (node (lf 46732801155093) (lf 3539315) (lf 46732801155093) (lf 46732801155093)) (lf 7449600047) (lf 119311307530437) (lf 13577312605488510992464)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 100617327796375) (lf 68725718556749) (lf 208915598884972)) (node (node (lf 88521357631641) (lf 13087752250) (lf 88521357631641) (lf 88521357631641)) (lf 17248526497) (lf 15772442787) (lf 3424531))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15100813471) (lf 123157785346106) (lf 15100813471) (lf 15100813471)) (lf 1153025970829394080) (lf 59930162274341)) (node (node (lf 647185) (lf 3490125) (lf 647185) (lf 647185)) (node (lf 11879637157) (lf 16644882534) (lf 11879637157) (lf 11879637157)) (lf 7315497029) (lf 62129722712165)) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (lf 11745452199) (lf 990910679573217428) (lf 13577312604388730732592)) (node (node (lf 102814874558611) (lf 138548666662936) (lf 102814874558611) (lf 102814874558611)) (lf 104465886920854) (lf 139103322218715) (lf 141304224768221))) (node (node (node (lf 78582687194285503361908741) (lf 3309861) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11476967587) (lf 15302418532) (lf 11476967587) (lf 11476967587)) (lf 46734143692805) (lf 1044961022799544484)) (node (node (lf 2214731789) (lf 3277151) (lf 2214731789) (lf 2214731789)) (lf 32438747504683) (lf 909391) (lf 110016382146554406048989228)) (node (node (lf 7822122132367603810436) (lf 10469212167) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16174686383) (lf 48933972287513) (lf 1007735)) (node (node (lf 10478164980977407000588) (lf 98967589650476) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 9224218816401005428890) (lf 9298167940976811344028) (lf 1720439936224313406))) (node (node (node (lf 581639) (lf 3408183) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 2031688) (lf 11611185315) (lf 11611185315)) (lf 1035941177349128326) (lf 1071984270166999206)) (node (node (lf 1204243) (lf 3539301) (lf 1204243) (lf 1204243)) (lf 1417261) (lf 101553901283135817486237712) (lf 139104127393965)) (node (node (lf 12282159251) (lf 1105999) (lf 12282159251) (lf 12282159251)) (lf 3691405331) (lf 6241869907) (lf 1728691)) (node (node (lf 2214846491) (lf 102266661453876) (lf 2214846491) (lf 2214846491)) (lf 16980091053) (lf 12986944728738332016672) (lf 3227907))) (node (node (node (lf 1155085) (lf 3227975) (lf 1155085) (lf 1155085)) (node (lf 8412526040113556504708) (lf 123159530176596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 876623) (lf 16175145189)) (node (node (lf 15944596496403) (lf 3342703) (lf 15944596496403) (lf 15944596496403)) (lf 8707655931444491223180) (lf 1744981) (lf 132507192090855)) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (lf 1387137825643986964) (lf 53332555817045) (lf 1007707)) (node (node (lf 14966841503) (lf 12214403126) (lf 14966841503) (lf 14966841503)) (lf 12819325087) (lf 6913040483) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3244315) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 16644522042) (lf 10805813393) (lf 10805813393)) (lf 565315) (lf 13134550210374361710628)) (node (node (lf 9961593105864873607174) (lf 3277139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15637815463) (lf 16913465468) (lf 15637815463) (lf 15637815463)) (lf 14832771277) (lf 59930565189677)) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (lf 16040452263) (lf 14564352199) (lf 132507192107185)) (node (node (lf 120407194820755) (lf 102265050841116) (lf 120407194820755) (lf 120407194820755)) (lf 11585104751532957909034) (lf 139103053766813) (lf 141304224653533))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 16107724912) (lf 15235113123) (lf 15235113123)) (lf 55531042021381) (lf 61029942616103)) (node (node (lf 5436088337) (lf 3408225) (lf 5436088337) (lf 5436088337)) (lf 58827831877675) (lf 1958095) (lf 139104127639781)) (node (node (lf 7822230220957885309060) (lf 12080021511) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879686289) (lf 16711885013) (lf 1007715)) (node (node (lf 103914654638229) (lf 13087637548) (lf 103914654638229) (lf 103914654638229)) (lf 12685107357) (lf 1826911) (lf 17249050873))) (node (node (node (lf 1630343) (lf 3211577) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 15033172047) (lf 125905692565667) (lf 125905692565667)) (lf 48933703852103) (lf 1908841)) (node (node (lf 5570256915) (lf 3457383) (lf 5570256915) (lf 5570256915)) (lf 59926403964941) (lf 1008921229322190992) (lf 9298240007368015970476)) (node (node (lf 1677910037) (lf 15033171975) (lf 1677910037) (lf 1677910037)) (lf 12550840499) (lf 104576584825608357357961242) (lf 7986798647)) (node (node (lf 4228112411) (lf 12080242740) (lf 4228112411) (lf 4228112411)) (lf 139100905971869) (lf 123709890961617) (lf 3293443))) (node (node (node (lf 42334217805837) (lf 3424585) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540203047) (lf 16644735060) (lf 56628540203047) (lf 56628540203047)) (lf 1794253) (lf 1925227)) (node (node (lf 46731190509587) (lf 3457393) (lf 46731190509587) (lf 46731190509587)) (lf 1433647) (lf 51132995510293) (lf 1080995317913796814)) (node (node (lf 972861642219094152) (lf 102264782405656) (lf 972861642219094152) (lf 972861642219094152)) (lf 103366241058964) (lf 68725718605853) (lf 16980599003)) (node (node (lf 53328528793625) (lf 123157516910646) (lf 53328528793625) (lf 53328528793625)) (lf 860289795624386718) (lf 6913024035) (lf 3244303)))) (node (node (node (node (lf 1597587) (lf 3490077) (lf 1597587) (lf 1597587)) (node (lf 15100813465) (lf 1695811) (lf 15100813465) (lf 15100813465)) (lf 1614019) (lf 128108474425541)) (node (node (lf 1695889) (lf 3424597) (lf 1695889) (lf 1695889)) (lf 15637717129) (lf 13758931085) (lf 62129722662957)) (node (node (lf 99516071190661) (lf 3383707) (lf 99516071190661) (lf 99516071190661)) (lf 62125695688749) (lf 122060287918278) (lf 132507057856689)) (node (node (lf 981871590655615122) (lf 13892812828) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276715) (lf 139103322218701) (lf 1153060609606910140))) (node (node (node (lf 11074183301) (lf 3178801) (lf 11074183301) (lf 11074183301)) (node (lf 55528357404707) (lf 16913031292) (lf 55528357404707) (lf 55528357404707)) (lf 125907840311429) (lf 108203214782563847118569510)) (node (node (lf 10805715085) (lf 3514795) (lf 10805715085) (lf 10805715085)) (lf 129204227498147) (lf 62128917192781) (lf 132507057823949)) (node (node (lf 10256632915856606773254) (lf 12482723847) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1974449) (lf 16711884953) (lf 811059)) (node (node (lf 121508719730837) (lf 116559775957036) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021045) (lf 15101321435) (lf 141303956250849))) (node (node (node (lf 40133852209157) (lf 3522875) (lf 40133852209157) (lf 40133852209157)) (node (lf 15369347237) (lf 15435874383) (lf 15369347237) (lf 15369347237)) (lf 57730333745221) (lf 62129454227529)) (node (node (lf 14161191059) (lf 3391851) (lf 14161191059) (lf 14161191059)) (lf 97318390292645) (lf 5704933395) (lf 62129856929895)) (node (node (lf 2214797321) (lf 15435874311) (lf 2214797321) (lf 2214797321)) (lf 12282388643) (lf 14832853147) (lf 16712007896)) (node (node (lf 10805829783) (lf 125356405981236) (lf 10805829783) (lf 10805829783)) (lf 4228341815) (lf 123709890896033) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 3162443) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282290339) (lf 131956428636256) (lf 12282290339) (lf 12282290339)) (lf 1794243) (lf 15906726115)) (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 3154468903) (lf 12544200348022960848916) (lf 1974385)) (node (node (lf 32437673631771) (lf 10201194520) (lf 32437673631771) (lf 32437673631771)) (lf 93696104730988573316399126) (lf 68725987057741) (lf 1135045110511911098)) (node (node (lf 53328528744465) (lf 16644489270) (lf 53328528744465) (lf 53328528744465)) (lf 17248542897) (lf 15369789603) (lf 3440913)))) (node (node (node (node (lf 4630585349) (lf 3359011) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 14228676692) (lf 2617548835) (lf 2617548835)) (lf 1613893) (lf 128108474179749)) (node (node (lf 1695903) (lf 3227993) (lf 1695903) (lf 1695903)) (lf 127554490237064) (lf 1695823) (lf 68726792429645)) (node (node (lf 117108525670533) (lf 3506559) (lf 117108525670533) (lf 117108525670533)) (lf 11879702701) (lf 122059885166742) (lf 8892402629997261095088)) (node (node (lf 18143888236557) (lf 126454307012636) (lf 18143888236557) (lf 18143888236557)) (lf 7010609527555859234970) (lf 139103053717661) (lf 1720442135784570974))) (node (node (node (lf 1105927) (lf 3473717) (lf 1105927) (lf 1105927)) (node (lf 55528357404677) (lf 15033172040) (lf 55528357404677) (lf 55528357404677)) (lf 1026937276495052932) (lf 131407143526599)) (node (node (lf 11879587985) (lf 3391845) (lf 11879587985) (lf 11879587985)) (lf 1053937981860438178) (lf 53331750363153) (lf 132507057627309)) (node (node (lf 100615985504407) (lf 1597575) (lf 100615985504407) (lf 100615985504407)) (lf 3959857203) (lf 136904298930329) (lf 2056403)) (node (node (lf 8117414157133615939724) (lf 131952938975276) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12685058221) (lf 1843297) (lf 1157563659344281824))) (node (node (node (lf 9731907717) (lf 3547567) (lf 9731907717) (lf 9731907717)) (node (lf 99517413499013) (lf 2031695) (lf 99517413499013) (lf 99517413499013)) (lf 99135754527527676485877768) (lf 136905372803303)) (node (node (lf 12013756563) (lf 3211631) (lf 12013756563) (lf 12013756563)) (lf 130304812884133) (lf 14295916691) (lf 7584210991)) (node (node (lf 84122774184073) (lf 2031623) (lf 84122774184073) (lf 84122774184073)) (lf 6863008549520194945170) (lf 14698569883) (lf 8389615723)) (node (node (lf 12819095707) (lf 138550545711156) (lf 12819095707) (lf 12819095707)) (lf 4228309023) (lf 9445746397716005126304) (lf 3514795))) (node (node (node (lf 112711552966797) (lf 3293515) (lf 112711552966797) (lf 112711552966797)) (node (lf 15503646887) (lf 131956697071716) (lf 15503646887) (lf 15503646887)) (lf 1679437) (lf 16846282987)) (node (node (lf 29139004465157) (lf 3252619) (lf 29139004465157) (lf 29139004465157)) (lf 11879702699) (lf 121510599237829) (lf 13577312605488510992432)) (node (node (lf 10404369013426501148690) (lf 125354526933016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 105015642742935) (lf 51132995575837) (lf 208915598884956)) (node (node (lf 10805829789) (lf 12482838586) (lf 10805829789) (lf 10805829789)) (lf 17248428193) (lf 8634112179769926238370) (lf 3211543))))) (node (node (node (node (node (lf 1106053) (lf 3522841) (lf 1106053) (lf 1106053)) (node (lf 88521223381137) (lf 125356808634426) (lf 88521223381137) (lf 88521223381137)) (lf 140750240481440) (lf 13134568226422340206660)) (node (node (lf 385055) (lf 3178833) (lf 385055) (lf 385055)) (node (lf 11208532105) (lf 138553901154406) (lf 11208532105) (lf 11208532105)) (lf 5167947789) (lf 68727060930667)) (node (node (lf 117108257235091) (lf 3391869) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 972894631594852500) (lf 132507192107241)) (node (node (lf 120407060603027) (lf 94568469331996) (lf 120407060603027) (lf 120407060603027)) (lf 3691421721) (lf 123709890977949) (lf 141304224768189))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9463472261) (lf 9463472261)) (node (lf 15235063971) (lf 15435874371) (lf 15235063971) (lf 15235063971)) (lf 55530236715013) (lf 1062975421309026468)) (node (node (lf 5435957261) (lf 3318163) (lf 5435957261) (lf 5435957261)) (lf 58827026571307) (lf 1712335) (lf 132507057873125)) (node (node (lf 7822230220957885309074) (lf 10470088732) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 1450157) (lf 53332287234073) (lf 974947)) (node (node (lf 10478164982626875768844) (lf 100067101294636) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 9224227823600260169882) (lf 9298167940976811278492) (lf 14093861976347205419070))) (node (node (node (lf 1122439) (lf 3424567) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 16912449608) (lf 12148056227) (lf 12148056227)) (lf 44535120453701) (lf 1044962122311188646)) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (lf 26941055131685) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 12282224791) (lf 1695879) (lf 12282224791) (lf 12282224791)) (lf 3959840803) (lf 6376087635) (lf 137454121795762)) (node (node (lf 4228128799) (lf 12080144436) (lf 4228128799) (lf 4228128799)) (lf 16980091037) (lf 12986944727638820388896) (lf 3252619))) (node (node (node (lf 24740152582149) (lf 3342663) (lf 24740152582149) (lf 24740152582149)) (node (lf 1368103) (lf 125358553464916) (lf 1368103) (lf 1368103)) (lf 12175328519692063703106) (lf 16712016101)) (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 8707709976289488486540) (lf 48933972369477) (lf 132507192090799)) (node (node (lf 119307280490633) (lf 94568200896536) (lf 119307280490633) (lf 119307280490633)) (lf 103366241173668) (lf 68725987057755) (lf 1007675)) (node (node (lf 8191210140627843104918) (lf 12214460470) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819292335) (lf 7181475939) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 138550948364346) (lf 15100813469) (lf 15100813469)) (lf 581699) (lf 13134568224772871192612)) (node (node (lf 1187975) (lf 3342675) (lf 1187975) (lf 1187975)) (lf 15637733513) (lf 15906513101) (lf 68726792478765)) (node (node (lf 86321931657349) (lf 3506557) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 14564253847) (lf 141303419363505)) (node (node (lf 120409073901723) (lf 10469531676) (lf 120409073901723) (lf 120409073901723)) (lf 11585104751532957909018) (lf 123709890928845) (lf 141304224653501))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 2031683) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97926090784102505085681668) (lf 108203214782563847118798918)) (node (node (lf 5436219409) (lf 3440993) (lf 5436219409) (lf 5436219409)) (lf 10994736874783114616866) (lf 1712209) (lf 130307900350637)) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (lf 16174686381) (lf 14564368537) (lf 1007699)) (node (node (lf 121506840682645) (lf 11543314476) (lf 121506840682645) (lf 121506840682645)) (lf 16980091067) (lf 6510338139) (lf 141304224686305))) (node (node (node (lf 1122313) (lf 3359035) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 15034081376) (lf 125906229436579) (lf 125906229436579)) (lf 44535120453641) (lf 62129454243941)) (node (node (lf 82814444134824463330082835) (lf 3506535) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 59926672416781) (lf 1080978823360118928) (lf 9298226494919463764140)) (node (node (lf 18143619751945) (lf 15033491552) (lf 18143619751945) (lf 18143619751945)) (lf 12148170915) (lf 14967087323) (lf 141303956185305)) (node (node (lf 6375596059) (lf 13893009460) (lf 6375596059) (lf 6375596059)) (lf 139100905906333) (lf 141302345474265) (lf 3326211))) (node (node (node (lf 9887797112474236461060) (lf 3457353) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 10846928735012479320070) (lf 138552693194836) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1925325) (lf 7449960491)) (node (node (lf 46732801122323) (lf 3482023) (lf 46732801122323) (lf 46732801122323)) (lf 3288719399) (lf 12544200349672429731908) (lf 1080995317913600174)) (node (node (lf 972865490711134344) (lf 10201096216) (lf 972865490711134344) (lf 972865490711134344)) (lf 1499191) (lf 53332555767885) (lf 16980598971)) (node (node (lf 18143888220177) (lf 125356540198966) (lf 18143888220177) (lf 18143888220177)) (lf 12819341489) (lf 106993846205060452603936802) (lf 3260687)))) (node (node (node (node (lf 1597603) (lf 3522845) (lf 1597603) (lf 1597603)) (node (lf 15100813457) (lf 1597519) (lf 15100813457) (lf 15100813457)) (lf 1630403) (lf 130307497681061)) (node (node (lf 1302663) (lf 3473749) (lf 1302663) (lf 1302663)) (lf 96768164659336) (lf 15906611405) (lf 68727060930637)) (node (node (lf 117108257235077) (lf 3408255) (lf 117108257235077) (lf 117108257235077)) (lf 62125695672337) (lf 122060287918230) (lf 132507057660081)) (node (node (lf 981886983952621714) (lf 116558702215196) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911211163) (lf 139103322218653) (lf 1153060609606779068))) (node (node (node (lf 13221666949) (lf 3375413) (lf 13221666949) (lf 13221666949)) (node (lf 55528894275619) (lf 647240) (lf 55528894275619) (lf 55528894275619)) (lf 125908377182341) (lf 108203214782563297027211302)) (node (node (lf 10805715081) (lf 3539297) (lf 10805715081) (lf 10805715081)) (lf 102816082649251) (lf 53331750395921) (lf 132507057823917)) (node (node (lf 87421443301523) (lf 12483354682) (lf 87421443301523) (lf 87421443301523)) (lf 16174686353) (lf 136904298930389) (lf 679987)) (node (node (lf 6936696433977169445004) (lf 123156845821996) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399599773) (lf 15101321375) (lf 17249018097))) (node (node (node (lf 40133852274697) (lf 3211583) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148056197) (lf 15436734566) (lf 12148056197) (lf 12148056197)) (lf 48933703852041) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3457387) (lf 10403111059) (lf 10403111059)) (lf 130304007577771) (lf 12470404363979179180050) (lf 7584211051)) (node (node (lf 48930482233353) (lf 15436144742) (lf 48930482233353) (lf 48930482233353)) (lf 12282388627) (lf 14967070931) (lf 140754200363224)) (node (node (lf 12819112095) (lf 126455917625396) (lf 12819112095) (lf 12819112095)) (lf 4228341807) (lf 9445746397716005191888) (lf 3457285))) (node (node (node (lf 112710479126669) (lf 3195211) (lf 112710479126669) (lf 112710479126669)) (node (lf 15503515811) (lf 16644833376) (lf 15503515811) (lf 15503515811)) (lf 1925315) (lf 16846266603)) (node (node (lf 29138736029701) (lf 3391859) (lf 29138736029701) (lf 29138736029701)) (lf 7449468971) (lf 12544200349672429617172) (lf 62129856716849)) (node (node (lf 32437539397651) (lf 13892780056) (lf 32437539397651) (lf 32437539397651)) (lf 105015642841255) (lf 53332555702301) (lf 2072701)) (node (node (lf 10625473221738958618640) (lf 138550679928886) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 17248542881) (lf 15772475619) (lf 3490065)))) (node (node (node (node (lf 1409392645) (lf 3457315) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 15033172035) (lf 2886000675) (lf 2886000675)) (lf 46734412161093) (lf 1062977070778040516)) (node (node (lf 1695919) (lf 3359067) (lf 1695919) (lf 1695919)) (lf 127555161342088) (lf 663631) (lf 68726792429613)) (node (node (lf 117110136348821) (lf 3539327) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849709) (lf 1777753) (lf 9445818464107209818288)) (node (node (lf 51129237069845) (lf 131951865233436) (lf 51129237069845) (lf 51129237069845)) (lf 9224227824150620029098) (lf 139103053652125) (lf 1720442135784570942))) (node (node (node (lf 73735) (lf 3506485) (lf 73735) (lf 73735)) (node (lf 55528894275589) (lf 15301640264) (lf 55528894275589) (lf 55528894275589)) (lf 1630279) (lf 131407143526567)) (node (node (lf 14027071633) (lf 3424613) (lf 14027071633) (lf 14027071633)) (lf 1053944579064430763) (lf 62127843385361) (lf 139104127590605)) (node (node (lf 10671562903) (lf 589831) (lf 10671562903) (lf 10671562903)) (lf 3557187619) (lf 1117015867454554264) (lf 2056371)) (node (node (lf 8117414155484147122316) (lf 16644407340) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12685058205) (lf 53332690051105) (lf 3162371))) (node (node (node (lf 10268778629) (lf 3178821) (lf 10268778629) (lf 10268778629)) (node (lf 125906229502117) (lf 2031823) (lf 125906229502117) (lf 125906229502117)) (lf 99135754527527676485861384) (lf 16175145191)) (node (node (lf 14161240211) (lf 3244399) (lf 14161240211) (lf 14161240211)) (lf 130304812884109) (lf 1794259) (lf 7449960551)) (node (node (lf 88520954929289) (lf 2031751) (lf 88520954929289) (lf 88520954929289)) (lf 1482805) (lf 16846119067) (lf 8389615707)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (lf 11732412989545260630046) (lf 9445746397715736690848) (lf 3522821))) (node (node (node (lf 918820095555379332) (lf 3342667) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 127005875298467) (lf 16644866148) (lf 127005875298467) (lf 127005875298467)) (lf 5436448837) (lf 16846250155)) (node (node (lf 46732801187861) (lf 3449251) (lf 46732801187861) (lf 46732801187861)) (lf 11879702695) (lf 121510599237781) (lf 111225344864161882050265136)) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (lf 104465887019174) (lf 68725718556701) (lf 1711436586065690716)) (node (node (lf 123705863954589) (lf 12482895930) (lf 123705863954589) (lf 123705863954589)) (lf 104466222547104) (lf 1876069) (lf 3326231))))) (node (node (node (node (node (lf 1204357) (lf 3162395) (lf 1204357) (lf 1204357)) (node (lf 10805813401) (lf 126456320278586) (lf 10805813401) (lf 10805813401)) (lf 140750106263712) (lf 13134568226422340206628)) (node (node (lf 647199) (lf 3244369) (lf 647199) (lf 647199)) (node (lf 15637733541) (lf 16644964464) (lf 15637733541) (lf 15637733541)) (lf 100344827939109294114897932) (lf 62129722712109)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 16040452267) (lf 990909030104334484) (lf 141303419363565)) (node (node (lf 120409073885339) (lf 98966515908636) (lf 120409073885339) (lf 120409073885339)) (lf 20938407988) (lf 139103053766869) (lf 139105067180253))) (node (node (node (lf 10000343173) (lf 3227943) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 15436636262) (lf 11476983971) (lf 11476983971)) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 2214731785) (lf 3342687) (lf 2214731785) (lf 2214731785)) (lf 32438613270563) (lf 1695943) (lf 139104396091627)) (node (node (lf 7822230218758660702340) (lf 11543085063) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 11879686289) (lf 1549291054346960920) (lf 974931)) (node (node (lf 121506840682651) (lf 102266124582956) (lf 121506840682651) (lf 121506840682651)) (lf 12685107381) (lf 9298154428528259072156) (lf 141304224751857))) (node (node (node (lf 1237127) (lf 3506487) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 14227767375) (lf 15369281699) (lf 15369281699)) (lf 57729259987013) (lf 1071984270166769830)) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (lf 59926672416811) (lf 132506252353681) (lf 9298240007368016167084)) (node (node (lf 6715326495144419672198) (lf 14227767303) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 6376087579) (lf 974951)) (node (node (lf 6375612447) (lf 13087703092) (lf 6375612447) (lf 6375612447)) (lf 103915996946589) (lf 123710025212113) (lf 3260675))) (node (node (node (lf 24740957921293) (lf 3375433) (lf 24740957921293) (lf 24740957921293)) (node (lf 30239724199971) (lf 126458065109076) (lf 30239724199971) (lf 30239724199971)) (lf 1695949) (lf 16712081641)) (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (lf 8707709974640019669132) (lf 48933972369429) (lf 132507192058031)) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (lf 103366241173652) (lf 53332555816989) (lf 8255266875)) (node (node (lf 1318945) (lf 13893025846) (lf 1318945) (lf 1318945)) (lf 12819292319) (lf 6778806307) (lf 3162383)))) (node (node (node (node (lf 1335431) (lf 3293467) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 589891) (lf 10805780625) (lf 10805780625)) (lf 680003) (lf 13134568226422339960868)) (node (node (lf 1302673) (lf 3375445) (lf 1302673) (lf 1302673)) (lf 11879620745) (lf 14832738501) (lf 68727060930661)) (node (node (lf 99516339658901) (lf 3539325) (lf 99516339658901) (lf 99516339658901)) (lf 8781505959783715651750) (lf 14161600663) (lf 141303419347177)) (node (node (lf 120409073868947) (lf 13087506460) (lf 120409073868947) (lf 120409073868947)) (lf 11585104749883086422042) (lf 139103322218709) (lf 141304224522429))) (node (node (node (lf 11074117765) (lf 3457325) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 2031811) (lf 1351717) (lf 1351717)) (lf 97926681079912863791333380) (lf 108203214782563847118798886)) (node (node (lf 82209907429036952849055752) (lf 3473761) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 102816082665643) (lf 53331750395977) (lf 139104127639725)) (node (node (lf 30238247673875) (lf 12214255623) (lf 30238247673875) (lf 30238247673875)) (lf 132503030833297) (lf 16711950553) (lf 1007667)) (node (node (lf 121506840682637) (lf 11543371820) (lf 121506840682637) (lf 121506840682637)) (lf 103916399665325) (lf 6510338079) (lf 17249050865))) (node (node (node (lf 13745036271621) (lf 3391803) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148121765) (lf 15301640271) (lf 12148121765) (lf 12148121765)) (lf 57729796874309) (lf 57731273498697)) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (lf 11068532859376786292772) (lf 1728595) (lf 9298240007367613317292)) (node (node (lf 2214797333) (lf 15301640199) (lf 2214797333) (lf 2214797333)) (lf 12148170899) (lf 14832853203) (lf 17181909224)) (node (node (lf 6375858207) (lf 116560312827956) (lf 6375858207) (lf 6375858207)) (lf 9298010295745849426076) (lf 123709890961569) (lf 3350935))) (node (node (node (lf 86321394720901) (lf 3490121) (lf 86321394720901) (lf 86321394720901)) (node (lf 10847144907794593103878) (lf 125359358771296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1794255) (lf 109412288176133265261609002)) (node (node (lf 15944596496389) (lf 3506545) (lf 15944596496389) (lf 15944596496389)) (lf 4228259887) (lf 12544200349672429731860) (lf 1080995317645164718)) (node (node (lf 972865490711117960) (lf 13087473688) (lf 972865490711117960) (lf 972865490711117960)) (lf 4228309031) (lf 68725987057749) (lf 16846250171)) (node (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 12819341473) (lf 15504023779) (lf 3293455)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8264866511433774596240) (lf 1695939) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1728707) (lf 130307766132933)) (node (node (lf 1433735) (lf 3490133) (lf 1433735) (lf 1433735)) (lf 127555161342116) (lf 14832738445) (lf 68727060930605)) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (lf 1369121227842879504) (lf 118761350283414) (lf 9445818464107210014928)) (node (node (lf 1286173) (lf 123155772080156) (lf 1286173) (lf 1286173)) (lf 138001528610971) (lf 139103053717709) (lf 1139548160517701820))) (node (node (node (lf 13221798021) (lf 3391797) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338053) (lf 1695816) (lf 29140078338053) (lf 29140078338053)) (lf 954875284410613892) (lf 128108608643239)) (node (node (lf 11879456905) (lf 3342691) (lf 11879456905) (lf 11879456905)) (lf 129204361715875) (lf 62127843418129) (lf 139104396091597)) (node (node (lf 100615582834835) (lf 1597447) (lf 100615582834835) (lf 100615582834835)) (lf 1466419) (lf 123709622493337) (lf 13651140118577370775602)) (node (node (lf 8117288054694580748428) (lf 125355869110316) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 139100906021037) (lf 14967070879) (lf 17249018081))) (node (node (node (lf 9740205138888510980100) (lf 3309887) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15369412773) (lf 16107044943) (lf 15369412773) (lf 15369412773)) (lf 99135754527527676485877828) (lf 136904835916005)) (node (node (lf 12013723795) (lf 3539307) (lf 12013723795) (lf 12013723795)) (lf 130303739125925) (lf 1745107) (lf 7584211047)) (node (node (lf 84628054144109948558278664) (lf 16107044871) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 12550824099) (lf 16846151899) (lf 2056315)) (node (node (lf 14966595743) (lf 131953475846196) (lf 14966595743) (lf 14966595743)) (lf 4228341791) (lf 8302034753247350751392) (lf 3482023))) (node (node (node (lf 112711552868493) (lf 3244363) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282355879) (lf 138553498501216) (lf 12282355879) (lf 12282355879)) (lf 1925339) (lf 15906726059)) (node (node (lf 46730922074117) (lf 3424627) (lf 46730922074117) (lf 46730922074117)) (lf 4228243495) (lf 121510599237843) (lf 62129722499121)) (node (node (lf 50031738724379) (lf 116558433779736) (lf 50031738724379) (lf 50031738724379)) (lf 105015642841239) (lf 68725987057693) (lf 1711436586065690716)) (node (node (lf 10625756950164884619280) (lf 12482797626) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 17248526513) (lf 15504007331) (lf 3358995)))) (node (node (node (node (lf 4630618117) (lf 3522851) (lf 4630618117) (lf 4630618117)) (node (lf 87650737709102135901454371) (lf 15033983072) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55530505183301) (lf 1062977070778040484)) (node (node (lf 927837191354318982) (lf 3211615) (lf 927837191354318982) (lf 927837191354318982)) (lf 127555161325704) (lf 647239) (lf 59930162339885)) (node (node (lf 117110136283269) (lf 10200743943) (lf 117110136283269) (lf 117110136283269)) (lf 1450159) (lf 53332287332425) (lf 9445818464106941382832)) (node (node (lf 10477894764999764770828) (lf 16644276252) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 9224227824150620029082) (lf 9298167940976811344076) (lf 1720442135784439870))) (node (node (node (lf 188423) (lf 3522869) (lf 188423) (lf 188423)) (node (lf 10773132750418740527108) (lf 15435874376) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 12027628456416746422278) (lf 127008828350631)) (node (node (lf 14027202705) (lf 3457381) (lf 14027202705) (lf 14027202705)) (lf 1053944578930204834) (lf 62128917192721) (lf 139104127590573)) (node (node (lf 12282175639) (lf 1105992) (lf 12282175639) (lf 12282175639)) (lf 3557187603) (lf 1794139) (lf 1859795)) (node (node (lf 8117414157133615890572) (lf 138550008840236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 16980091061) (lf 12986944728738600517712) (lf 3187075))) (node (node (node (lf 10268844169) (lf 3227973) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565637) (lf 16912449615) (lf 125905692565637) (lf 125905692565637)) (lf 647245) (lf 16712016103)) (node (node (lf 7748434236364146507923) (lf 3285391) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 6936768500368374268044) (lf 1728659) (lf 7449927727)) (node (node (lf 119307817394327) (lf 16912449543) (lf 119307817394327) (lf 119307817394327)) (lf 3557187605) (lf 9224371956933029675162) (lf 8389615675)) (node (node (lf 12819095703) (lf 12214362166) (lf 12819095703) (lf 12819095703)) (lf 12819325111) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 918828891648401540) (lf 3440973) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 6241787981) (lf 9224444023324234498218)) (node (node (lf 46732801122309) (lf 3187075) (lf 46732801122309) (lf 46732801122309)) (lf 12819243183) (lf 119311307415701) (lf 13577312605488510795824)) (node (node (lf 102815008792731) (lf 131951596797976) (lf 102815008792731) (lf 102815008792731)) (lf 104465887019158) (lf 68725718491165) (lf 208915598770268)) (node (node (lf 10805829785) (lf 13893058618) (lf 10805829785) (lf 10805829785)) (lf 140750240579760) (lf 57731139264581) (lf 3408153))))))
set_option maxRecDepth 524288 in
private def p2445857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ec42f4c538eb21dda5e0c73b082e1e543c9854f1781314628b851909ba16e2627c32507fd313605a802702c60182625c59b1893135c2834c478ebe15dc3bd487d90fa1192622c5870abd2ce61c0837f06122ce2621c4df01bd31066178b9b0ef530fe3b78bc2987b0da43a1850498770ef41b54c398056018261bc04d045e0a5261ac8bf0c0d30ce5a08604986317a42f58a98985f15bc2774c2d8e5a13ba5fcc42117f130ae2d5851a98531df4613cb9b09dd30963db8c238a5e1d42610c7b51549307e3bc8c1d95d21c0a60dc6650c450c661958318952b0c5c54a808a983322fc3024b5183de171245fcb51117d2ffe2928bfe967b0eec1b24803967a200a402c68f0ef11f7e3ef88048fd31fa40454c178fae181a60ac5e30c59304e39d85df09121402608c13901bd303e13d837c981b1234245879898171cf41b24c098e7a301e12b8364980b124c3124c038caa187a600c7a715492ffe25c85c497fb158427a4bfb82860e0243bc87708c922464488be897f3178c3024bf7827e145a5fac4210ca6183a5e8c0d517a12fce299875297e303f45f7c57117d12fb6163838a97d7182c39884f097d3147c21084f497cf14cc3a84be584a6187a5f1c53b0ea12f861e187ab0f312f7e10381be97bb04fc1bf4bdb8cb2187a5ecc0f909e12f5e199872082bb057414a4bd584e60df243cc4310c491f2623287c910f12f4e181822705812f460ec8194979f22cc4014bcd975e096414d861f0c4612440158436979704fc1c04b798ebe0f4c3a48b790ef12f2632c8296978f181c39587788cc319845e2c7b50e9d2ece2c38bb297870d441ef839e9783125433b847881a303445dfc55303252ef6107833108092eee1d38b169773199412c829a976f02ec04f4bb5886214025d9c4d90a0d2ec61df8794975f096421a8622975b04ec04f4acb95962132488c911122620d233dc67b0e892eae35285f10c392ea608a850490e70cd4191809e8f7f1efc4398464974f12fc3814ba58eb21de25d1c33b06c62ad43bc41dd83ba15642dc47a384ca09ec54185e30e8e18ba3d0c7a30e461e825d0c76507152e7e394872f0f3d2e76185830105392e6e484889391fa224a409c325170d0abe157881297330ccc14f4b9786120a725cac6d70df12e4e39c8796972321d4232481387d20e723edc7db10252e3e12b8368971b0d241b34b8b82fe07925c4c76d0f752e1e12182948fc31f84426838c970b0ac41d14b83856a0e725a1c3e116852d9e0e8839f074607545b343198632027a569c95d145e2b4c1b34b8186720d8a5bfc53314852df61f383fc96f72dd457e898296f31e7c5bbcadf1205088614e8221053d2dd62b785c495fb1eac3a748c595fa23125b9c33706720cec4b4896b16e30f7c1bf4b6f84ee027a54fc5e3153d2db656484f096d70c8414e4b6995920d8a5b3c305013d2d962f7861c96c71afc30f4b6184922d62408c90710212d7e358861e96bb15843c84b5b8922123c3c84b5987920d925abc7590d3a1de25aac57d16a71d7c3bd4b3585a22cd43bc4b5191da242a5a7c325049e0a7a5a6c27306a60e025a5c27105292d263d58750968f182c3ebc8bf0fae20ec1b14a9f953e182a5a2c2df05c2126403e4b4387c6027a5a0c8bf11da225259fc27707ca0e0a59ec8b312192cee17f8b3983aa027a59bc31f04ee0a7240ac7df10292cd6485882f91da20ba599c31f013d2cc647388bb920e22ea597c29f053a08841314b2d848a0d92595c34d06c92ca635c8792964f15f43be47fb8ff62026480880895db0efc1b348918b8a2bb44484b25869e040c1b34b23864a0ccc4dd4b21864a093c14a4b1f8d7e1e4a58ec25305292c6e12989a29633093c4db4b1786960d9250dca1b002d2c563d5875496272524524809e917b23f445e49f993f224d400b4b1184ae0daa587c3330e312c36199829c9617276c3d589d8961319943aa4b078f362c1656f88a896070d3c1b34b018e82188a57fc52b0ea12bf648988e495f70f4c3cf4af9811611943f4890110e913e639f84f90c452bde2c8850295eb163c2814af38cae1d3a458c8b31161186e3a6861b0a092bc629c875295df1704482c90515db241c4554aeb89ae145a574cab111cd2b9e3cd8ae595be2392571c34f02160d9a464c8fd119121263ef884895c3199430f4adf9226244256ec11f06d52b6e1a4837e95b31db43a24ad7918a18ba56ac5ef0cb2190a569c34f069a005a422c8fd10892b462958752959f13643a2483f8fbe20fa566c4d70a2523ce39b877b11e62b2e48989029593225c41e4ac7820a136c2814ac58afa1dea561c22f053d2b0647987368fc708bc30f40578116015c3f388ff0fc52afe03982e88fe321943e7c08b0f9e1fc255ec5770b812aee11382809573080c10a809e956f106c2784ab58fa6242244bc7db112d2ace17482e504460b02558c90712092abe29c8750955b13843a24aab91722aa648988c49083244c4204aa7819e0e02552c6670e9d2a8e0d281a100d205d40b98aa18006022c3e089010fd11f1600187c38f8a1f0a54fc83b153b23b445f4a9b920e224254cc00308ca1f0c47d887690730efc3c947d38fa620e254bc75f0ef120de4838836952b1f9c47f88329527197413d829c952327ec5028a01084213b223ac475002d2a3e13586d90c5d2a3625985750b89) (ReplayFast.packedGroup 6 0x331e2598af8998b146428a804b09ba137c00a8416998719b4660c00310560ab265fc7950f321da43b586c3001532f61558a989977196c3a747fb819205e43fd813099731e543cc87690ed61b0c5d14c83802a004c46b4c5f8f2a1e643b4876b0d86005400989f898ab005400988b6989b1e543cc87690ed61b0c410c015104131162978a769823151c3e14ba3802a004c46a4b9185462a825b3c42309e91fc624f87f1088128ce32b85ef145f188c30f8a2b892210da513c2a717411f9e03384bb0fcd288e1da807305bd287e1a8824304e60e041be813b07d2027c02f83270529286e19283fc942f0ac46538014942b0f8c2dc4a118ee2157a4f0c3a9072a0fcc17249c78be21d124d5c35906ae11ca4c7c10518210cf619e833f0f8925be24a84910a0d23ee3b888fb073d253602d80c0927716b443e87c90ff21f342f3832e83130d6426d81350312037a49bcb43013e05fc1cd49258efe1de42b5857f0eb621da47ec5530ee223f4489c3570745241e39d8504920314b40b748ff8e86141a47ec77108e623ec1ac83a291f7063c2394821802623d2120cc550f8a208443b869b048123e63af8ba291ef02545b3401792b2005a475c94d11d5237e4b088de91af248446b48d592ba2352469c93111a5234649688d091eb252450d48cb92aa232a45bc925116d22ce4a888b2914b24a4452489d927e2272370c76b0dc111e64a28478911b250c44648598076216220ac04b0829102649c840891db0c34622430380920c0a221c4a70885226e4a2889a8883127c220443f893e10fa220c40d088110fe206843e88f324ec23c4015802a11e2005c00b08f1004e0098478802f28ac00b48eb943e005a46fca33002d235e4b7801691ab28bc00b48d393c2005a468c9c7002d232e5138016916f263c00b48b39446005a452c9ab002d227650880169137285c00b488d942a005a42cc937002d11ce2398016882b105400b44098812005a20bc417002d11a623480168827104c00b44198832005a3e6c8590f9920a642c88288ffb21643fe4465914a1192045c8a50115000e4528002901f229440747c791be1f1a26ac8fb09a9222e47d889a904f23ec413486391f6218a42dc90117211f0648087c08fbb23fc3ee480791fe201a10fc85b043d008e42d80229063216c418488191fa22023f5c8fd0fd51f4647e87d090d723f4435487f920e21fa40ec9071039213e483884e8feb22cc3fa47e791661f9a3e5c8b30f9521be459886e903f23b440f47f791da1fda3f7c8ed0fdd1f5647687d4911323b4475488391da232a436c8ed10d919be489866e8a97244c2a547f392261fca066c91301991cde47c8736910323dc39b487f91ea1cda337c8d10cdd21ee46b866e903f2354337481d91a619ba2f6c8b70bd9152e44e854a89ab222426a481b911a13523fcc88b09a9121e43f84868fef220424347f59106121a232c87b08c9087e40f821e8fe7206c10f47ef903a087a066c7f701991fae3fc80cc815f1fcc05747e78fea02ba045c7ef01151f763f3808a8fb31fac04540238fba008a3e8c7d100451f563ea80228f971f6401140038f96000a3e3c7c700051f363e68002988b19c438386ec979b002c5e64875894621d2618c41118612d9e04d8b6680af00f402b4c138b1a304a547c74b151d30e60fc8c828c43196431046e189b23112157c351055d09b6020826c84df010413744d5881e13522f6c4110bd9130e24e84c2885f102c21745b189461b82260c4a10b6110b6205842c8883010c220443f808610fa099c49d098100fe01f8132826300fc0984b618956317a55dc045187120b61a68b60886f104c21b4061808a0182266c4a50999132e25284ca899312942644147808e051a181c30315750a0602482808b7312a42dc4439882610e221dc41308751bae25586ea8ddb12ac37646ef89561bba2fdc4190bf51bc625586f08887105422141a9808a3132068c1a901a1077625481dc902f128415685b1102e20b265bc6d7196b178c3174cb3985a1dea1d0c3a1011532c613c830e8f831f040014caf80b60a52656c05f102532ae487838d10a7216c429484d9226213259dc0bb167532a62f9822c9583050c1bf47bd800609043de88ff10410cbe4898ac0863b0cbc18e809e994f1dbc1ce4ca5826a138406f4ca3856608b2650c0ff0f8705e400187c3101521d623286e110ea240446d4c9f80be31b40b78497005a020264ec79b193716ac2894c99828a0dfa64bc495092e0b92613cc270ef5325609f85189927122c24a871c99231ad43134c8f83260e7a646c25305d1205e42c88a683eb022c0fa87e711fe205a645c6b504a6189a644c091011e0faa643c4a9094a17723f6c7590ef50e8646f87ec87370e8439e839a990b01cc0da4ad792262b5a2d3c1970b4d320e0808c81826a05a263fc1390a29188612985ef0c4131f6015862298d331a41c64c7b8956129c3234b6f86fe0df409d8b6e98f309dc1be4c7787a21b443ce4c7583be027a639c54f0a9a144a638c3e707ca027a637c331166531b602f80c098d71c943034c6982e206d2633c77b0e5a13b2632c69d0d2e29ea631c02902cd318625c87028b5317bc32045a38b5211ac2d14c5f8bde17c4378435f8e6a0d7c2784c5d84860ac416f4c5b856208b262cc33b06c5315e3ac879e98ab23fc3de800290bf)) (q (ReplayFast.packedGroup 6 0x149428f896b140204fc6e586390705384e29289fa998f12fc6634ac39586182a708c7310c19383e01b84369c1b197c3a74e0b8ed6161c3ca4c5f98be269a6fecb95118a18b2448c7ab11222f9c4b5489195fa1eac57f8a011bfa1a047018a050cce224450489dd0d260e144d389c30776093c704cc0b0f25380e3328afc9bfb1eac4fd8aff14022bf43258665140a199c32f8a09140e37f445e8bf89bfb23a44fd8dfd140612e457e864b172936363028cff917a23a45ca4aa78a4a12e4095c0f30255224657e8665140a27ec210865f140e178c3258dfd1406380c55389c311220f141e1898b134e15c411c8cff17d122467018afd0cca28144fd8dfd140614943338a0909721eac4ff89351666262c095c1ef0ae22242092c125000e04aa599ce071b1a31c40fd8b3307fd381e1058e058662101a553c3bf19e20d245c68287154e37ca701c0e101f2270c700c3bf171937fe5a084ec9bfb1ea46114dfb8a6a1d426fcc3bf180d327626b8c9c9bef0a5c14d80b700c137d631384ff0ea537ce12a824513f137b61b48c3d069e0d346f64df18bde19126f7c7430a052d7e3318b5e9bdb10d42094deb874a0e741d581929bd322044844de78a562b326f2c72709a618c43e08861087d37862e685a29a3f347c6f08c229bc7077c0a34de18f6e347a6efc24f06960ebc1b24ddd849e33c26edc033024537661a4837c9baf0d445b84dd58cca29fa68fca770ae207bc07985211a3d374e317873119ed347e33386651512291468f8a7e9ba3074c0a34dcf8a02140c6e6c03508712eb6638837d06fe09fc5d64dcb827e2baa6e4c2b90459371e1a983550825371659e825d07760dac3a0834f069a189401a89f89b870ef44c54dc18f3636fe57286f89a972e9457486fa960727e46a58b029b7b2a7448587789b771de457486f89b73147c27a8d11083a2be26c2c0f30afa36145aa4db7865a0eec2034db5877a0d9a6d9c6050e6213b26d8c4d10ad2360c3bd4daf828e1d340ef8400945733d45158622960f2c1c2df4dad936a0f044cb4b0184ba2c0459e4dab984a29c26d4cc251369359e6b68d669b4f261466488a49b03266c08c8d809b4b262408c88d29b47046444e4da18a4215bc6cfcd850eed36761a483689b3721b444a4d9996aa24146c94d97869e0d3446a4d958a4212fc0f98b7483d305cc0f481a09b27148c25c81ef16e9363e2b787771212224c45e8d8e9b2315bc25c877708ba21ac4844d8f869233c41b3822f01c2181c3988c2e9b1b31c42004d8b912622f43078605045e1cc41b580e109e136262908c2e89c313846c3c34f0e893616484889309e9360e484889309d936064cd810711952afe1958abe9aff134c27848db91b616c26bec119020e23d21a3c34709a621fa6bdc2f110e935e62f286049aef21dc2f387c49a5b216c6a68d2d15f135d643b8863087d35ce2fb827d0c8535261b2836b069e0d346a44b3d84ba2cf26afcd5f07f935c61a788d691b30f4c3ce46a38d46119446c41cb871e0e2c0e581789adf1b543ce4d6d877a0eec4c24d6b932e041c08c88ea9ad315e434a87769acf0d245c6836504c2097412688a5020e26126b2c49d094216fa6b1c34f11a535865278a21129e2be2369c6d30c59357e55f8c709abb17cc3124d2b9a2634ac348885a9ab71a44341860310fa1f3426980e709e1356653080150016004c46f4d578b561e7a410ca491041320e3b5876912ea002c6414d55883618926a9c6b10f21335e66b86b10d7a354652c80150016004c00b4cd794f6294435b80150016335a6a7c2650c5d35361ed83d90fd1352e0838d49823227e2641c9750ed21dac6414d4783e217126a2c1070232235a6a1c5630b8111fe23f847d09e935061e483cb130934fe20b84190e8934f6259856d0b7d34ee3e088248a8315042604d39881e102c2784d378d7e1e5a2a0c4d10a8213ba69ac1c5038e1e7a699c4a309421e6a698c40f08220cba686c7650b5e3432697c76507aa34b636d879c9a57344c307842710b52e4e5c986248073069427a8063083600e2694c1191a4f096c1b54d258d2221da691c765065d2a7e2108a9f06c5340e2108d0306c534861e18d0699cf07bc2b884b919cd347e25c88909a3b338c1e883fc9a3712e45224d198e8e2a0a68bc5ab1a2b1b5c3a3879a9a271a0c2f286069a2313442b184ee9a1f1b5434186fa9a1b0f5c3cf407780ee2aca685cae50df534263b486ab0f2d208600588209a0f101c20083e7063134161e88cf298ab002c62a4d03907a225c5ec4cf999f2145a66fc68719bd1efe26187bf1109340645d886899ff225454e860a99fb230c3054cfb96621bea67cc1450b72144a673cce70e0133de29080f30ae213ba67ac5ef0cae187a679c76519c533c61a4836499df1904322830b0dd933b6210860a99d7158c2b6887c99d312ec25787f299cf23bc45885c499cb12e44b84ce38e8e1b5c3ce4ce18bc618c266fc6990fe5337652e87990d4e1adc5d1876b0f29336e0ed81e30abd33661e186b90f312e8e0058ba29973297465f8cb88fe716b42d78af8825f0a9c2f587f2819b134c09780cc989b29241e18cbf1899335e00988b299ab134c2774cd38a8e05e2668c119020e235262fc9ff18bd333e3498bf4999b0d34124836499970d3446f480190da200262fccbf18bd33261a7810706cd) (ReplayFast.packedGroup 6 0x1a5c6038779140a2ac448a845113ba1edc501874911222834739851d0a5627ec5488a00829711444ee8749112228343ac814b051f39c46e58b770f39052e22889dd17c60e144e1814b03823a84147828907ee0dac1b28e5b13f1070622889dd17c60e144e18891141a0704581cba5126b32746108a08838311444ee8749112228343ac8903121a2b7c4588c570f3a39cc0e08e9b1405070628e845113ba2f8c1c289c31122283449989f713fa16bc2d6852b0e9e28044fd87b50ade2c0c50485c50db63a520a5c45113ba1d244488a0d0eb22f8c1c289c31cee2e6442188ab122a1de43ce8e731212224c0e0829d053e099412b8373140a052c612852b1d4a280a0e0c45113ba2f8c1c289c3112228344ff8935126627dc4fe831f06620ccc750809f14121edc0e086db0daa3a5c5018a0113f615bc6f98d951b7139de4488a0d0eb22ac46e58779173311444ee8be3070a270c64e8e7717322822752ca0113f610846d04e779122283412b824f1ced3a8e19487189b97224450687591b961de2750ce0d140e224450683110666282464e86d71a96192c3a74e9f89ae14ac2814e9d956215bc3f64e9b8a5e3a1a74cc1e7080938ae71585c49d2f24d42288be302921edc7444e958daa331a749c64d1c793a4614b829d00520182747c7b7041a101a746c68f174939de4d3869d14092c0e5f18891141a079c0f7898b077a2c0c2038a050f6a39dc5044df397c60384079898b077a30ec1b3834f1be53a2e4818ba49d1314ac3a9865f08863a02743c7b70ea93a160f081469c270cb435a861d0c3e1c8412f8489086d35267098be296070ef46a4824d04c22c0a4fcc34d069e27e2741c79f160a1702740c4d70a56379c5758e3303c2140c73fc54d0b71342e685879c9cfb245445d86049c7b338c36b8d0a97c727ec4b58e3d14061edc5f14e7b96ee338a71ece3d140e2fce32f8bf29c7b38f473cc66517e538f65028bf30cce372c504853309722244506864f1c7934063028d0108ad39de329868f084215bc28f8a9118331dfc3988c189b97224450686670cca372c5044e3d9c7a39b273ac5ef0be60a02739c891141a1d643ce87531ce3197c3338a070dae2822737c75d0ef539b63ac877715d22e5271ec56f1402135c71e4e638cae1d4a228c451154a398c5044c1d897215dc60e4e639cc6270c2288e0d140e1d3c4fd8e6b140a2244506868f0c9639b45008bf91182225c2108751069239a40708d9d050e2fec6f94e639cc62804736c45115fd38e610581fb18e238e2731c4511cc62814735c6650e9d307660e877e9cc7398c4fd4e679212314a731c891141a399c504868f1cc6147421085330a5e25ac50180f915221cb46d04a918842194c34785fd09c615bc548889511262a7448486050e561dda733c6671ccd39a628e8891141a13d42b7852f1405399e228874e9ccb15843f64e6388a21d42730c8bd12122e926dac3491b691d6e342875b0ef1397e36d86d515f131062b78c4095df2bbc3bd4e5d8bea1bb2482c9050ef5396e01380330535395e0158037053538ee3328253052d386e25c8dc58ca22e5255ec1ef157932764488a0d0d021a5c34789a71b8a2812573c65f0c8d114657387b514110546228815109e92b9e5738a0113f622445068c9d1c7625ac3db8a030eb236445028e570ea6396c3288a070bde09ec5e686450a1a386c1c04e5b912228343ac8d91140a12e42b7893313ee27f472c86810d2e269c6e2832504a6270c313829f01f2106c02684f51b37366c22e4e59897215bc3ac87771212242c4868893111222c437c8d950b8a1b6c36a814f03d636e26c8c68f0842194c6d081511b21395e25c8891141a1d6432586650cbe2814503868f1cab1b5c6dd4ae7912228343ac87b7140624d429587530c9627ec25c86650cbe281450384430d1e1b5c3a38acd172a16ac5734e538cca0c94129829f157e2aec3134e518d1e194c60f4e4f920a1dfa726cab1174938ee3db853313fe24d43a9813f0cbe38ea724c777120a16fa71ec5610aee140c088898a982b19343a386d7182932de3268cb69c370d541a989f89b971a3c5024c9d8f6e280c64e896b0a3a27ec28f8a0109ae04fc6e587530a2a38f470d83e70b72195c235854d0872140264ece49141214744488a0d193a1a3c5028e4b8cca1d4a64ece49141214744488a0d174a1d4c4818adf193939263d98e13140532764488a0d0eb2147449a865f13f6110c50385230e8e1b5c64e8a009c8f16ac5664dcb8a3a280c4ff8935027e38c43a98dcb0885391645f877e9c8715dc3f64e418dae352a71fc3bb19e138f629989ff126a309471dc4431c611cde39b832f107e223c481836309e6180c3be4e3986320ffa71bc4370d7a123c3cb87390c3d38d62f986230c3e1af421b45c38972170a719c5170a26078406781469c63146428b8c510e86078c64c4b59849e2d62717ccf51c1f383c30e47e58cbe1d4a036c7dd0fca01b2716c50d0c8938ae25c89fa9c471d847114e2988ae18b455488669a4b1a0c6924e2789ae1402712c6d719c61e843b087f29b1b12e42f18691083e3632711c76315f138863f987f1083e115a70fc9151236246445d886f1112182c22e8701045e013418882949c3b17d43a24e1b822a1414015816a9c33161c2814e178ec61e6a70ac8c9122e1e6a6e5c51d13f6))) (q (q (ReplayFast.packedGroup 6 0x27b439a841b0bde188c11783629eb30e1449881491d622bf47a585bb0ade3a227abc1f31cbd3a267448eca9eab1a3c4f686810d2e33d412989a49ea31d646718e9d9d3a2452758c4b90a4a3ac40a485bb0c96199432f8f290e8e1b5c7a88385126227b47448ecb1e9a10840958f4b1c3e26243d583c51c0e3d3c1e88b431ea733cc00d4f518cbe3ca436b87470cca192c25c852502923ac42dd892d13a63a247658f4d084204ac5858f4b130e0f147038f4f07a22d0c00d8f0199e6387e2f189191c3e220c7804f4f87fe100418f81fa9e9b14943ac8d909e973cb44ed42fd8012009c72d8035053e188c17e85ef05013d260798bee9e8f2ddc6794f4596822fd27a1c5f704ea190a515c5ef145533863278ce09e830aac3374f3f8872141a79ec5ab1d053cee48285c49e73137c0a1851a9e6f09546ce8027053d33b632785e319d939c673887529e6b107c2128a989e670e040ef837c9e6300d421b4f2d9e5a260a797c7590f353cb61c289f49ddb266408c8eec9df30ec477c4f2b93c60e144e44f2993aa0e144f74f27884212e46cd8be89e4b00ac14a4f238d2608e43eb8ebc9e43149425c8e4e9b671df44848893117a36ca78fc23906c50d863298421112622f465a836117e93c762b78e4517f13c6e26d8f190e860da278cc24504aa105a633ca9b1562319a78bc5990b12002a77ccef90ef13c5628285030836158472286049e271414281848f08713c4602380490701393e0f785771c9e1712787c68f1b7a3b02786c29700520a72785c32700b63c26128829e97ab0d4c5ea4f0784f60e02770cee1184d3c16290833b187d3c0e1ba83f305393b6634b8ba4987f03e42b78ed8926f0d441ef83ab06fe0df413b82731dc60c94198809f126e076461f82ba9e0309947544ae98d1e15bc37d8ae90eed3bfe12c829e9dfb15bc1b0877f173630ba77dc4910e413a4e3ac868f1d2535c61b58367048a09546b84ef98ebe006a77bc3bd1deb332477988eb165b0d345964ef382323baa778c68f1a953b0e079857d1d853bbe079857d184d3bb6459810713313ba64c483cb11a73324774834d11a63694775c25506d53ba64c48cc906ca0d9c1228da49dcf1a3c76088c1117a3b9644b89091a91215e3478e611d810cfe36b87470eb207bc2bb877b1206243c56f883f102a338c3cd836303420bbc0e785ad067e05ec1ee880f10ad3b8e1d581fb07f93b8639a8ed89d373a6c62c4edf8f6a1eac5444edd8f6a29ea76dc7b515013b6674d83629daf1eac5364ed587a633ca769c7b5002d3b4628185010216104a767c7ab14ed3b3618282ba9d9727a41c289ce9d9327441c289ea9d8f0114024829c9d8b0f7c1ff4ec38eb230a2760c68f1d793afe3a48d4d0fd216bc3cf4ebd8bc619343034ebb8d021c82759c68f0eb23aca65bc747196d3ae63da8a729d6f1ed45344eb5809229844ed838513ea09cc13b88df02830d540a04eb38eee3ab63a38eac9d6327341c289e6828331c40a0809e9007200c0ab4eaf93e20e144eb4ead8dae240c5548ea89d570d041e983729d53178c326862e828305041bf4ea7881e102c27946f5998e1bd43374af58a522bd2752c169004e05b2750c63908853a6e41e87d3112e24246594e9786a6105274ac297016e0a6a386c0fd01e225da31dce0d04f6197c31d8e5d18aa1c3414e4e778eb215dc57740d986aa0df4186838101b2397433dc67b0dd939a613d8e6917f70d545fd4e698cbe1d4c7388e0d04f639a414e8b9d0e1a09ec72e86450a1a39ce1f983829ce309ec32f8ae70c8614343a083809cdf17bc12c8247082a1912734c65f0ea609ec63d804518aa14341c0838306a61054715c05b18e13156022827b0cbe31ec57386450e721d042fb838106fa34fc0ef830d00b6027a4c9c99318a937ce26b85290b1e373a6e5ca5d0d561af45d14bb783a22eda6bbca5d0d6e1a9c5d14d598eda1dc46ac4c05893230126adc24d165535266168776996b13c439886048c07180c6ad84d109e1159e2b385ad0b81327625c85be986b17946bb4be586620c7c638809f17c704ec1c14b99827e14b45754b0381c20d8a548cc3516ad15ae2b58e6e9413159c2d685be93fb04ec0b649f9904e1f624fbc2350f8924d607487c0926719545b248918b3a1adc3cb47ff85d20b7c35482c083f7082c0fd445186660a5a1b8c6e30bea190a147c01b141507ee0fd809e82fb05f40dc81b5092e01fa0e0c5ef0d6a2f920a5c207080d006e4488a0d0eb211444ee8be3070a270c49989f713fa052c1ed83d900360c4419283331d42269c50487b70d2e280c3bc890912162434449888911623a5c500856f1be636544fd84b91b72015e36a86fe803711444ee814b06de1d240e088c70036192c32f86651ce2281c65a8a0480371d4c22889dd17c6052c1e881c111562244506874f0f6e280c6a487b514120e144e1801b07fa0ef44c581ef0aee38aa00dc45113ba2f8c0a581c1115622445068759051e1de448488930e9e1edc5018d490f6a28243ff83d907b60dc41c289c313fa079c2958a011be639a46ca8b7502ae006c25c8056851f11444ee8be3070a24d44e141c188a227745f18385138622445068ab11605052e22889dd0e922244506875902960a3c0e0414b82961cd419b8891141a1d6422889dd17c60e144e1832506663a844d38a0907ee) (ReplayFast.packedGroup 6 0x144c59b88b314ca3c343a6840503ce2dd42e28b5d14fd2cde3328bcd0826187255bc5e10e622adc3114ad78ae233dc2e2873115ae22a219fc33f00ae2ee473585bb00922c6c76b866504f6110c57e8a61166d2ee649780d90ca21b5c3a3833f0092099425c852500ae16ec5dc8a5114fe34ac58d899914ca07bc2b885c5115222ac5548a9b1ba52ee606c833f00ae09ec4978049088609941c38b9d8ca612e429285bb0e8e1b5c67f8ea9118e23345548a9b117621bc45888e5172a180c50981ef163628ae5368a491a562652509c4b90b8a170c2b085ab1bce29b476b8941989a26ca301c5e30ca603e42108d391c5211745f58043093e014c11a860290973c2c4e247e38972299c53286511e550cfe19f875900ae09ec4978049088609cc13b84b90a4a16ec77380d916361d1c36b8f2b14ca2944510894f149e15bc7a88e59160e1a0434286950d2e16ac4db8f39064a22cc128849b138a028403887f305d20f541d4801a89371d0c1bc851a867f0e1c02b827b125e012422182730a4a199477380d915a20cfc254849b1282284c5248f391cb2226c340869704b226c4313832510950cfe36b87470b7639ac3328ad10eb209ec024844304e609dc25c852502922e7419f833b1b761a0434b87e311ea26cc0a082531456187a3f1ce6b0cca16ec0a480f90ade30fc76587e2867f12e43a386d704f60124221866504ee1d645ce8ad104e614941b6801b126e375c0a188b711ea104c20c80f119ce188c117833e966f052402b8665134a2bf406c86d70e8e3b9c59b826517721cac39687650c5e006c4638937153633dc4d04bb980ae24bc0a48665134a2cdc139826515fa036436b87471dce12e42dd8b9d1d6a237c04783551e72137c2d585b90f36155c48c8745110617843174b9d84b234ec4e287410e860de430f851b0d0216ac6e04b378cca2bf47358bfb16e2237c59b8bb896e32f5412383f3052d2cde5e6805b0e8227124d2cb3704ee0c7c5b88029052d036606c8387125e149402b85bb0de6255458d8a67173a29e433289a4973b29544aa84b90a4a3d340958a851a56266a06cc0570de6197c13d8e0d18f639c43a980d91c56191462a8b9d1cb938ae025850d07020e0c1a984151c563c0a67fc69319fe2ba2795c6d70eb23ca63478dba9dfb15dc79d4ee7925e015c32886531dce39a453c4e2f8bde1904677846d0ce238ba773c92f0ca2192c1c3852500ae1bcc4d24b718122018459b49a58e9e16ec0a48ad1134a012413d827704e6110c52a8a6715fa03e454287590ade3b2c5b886230c3e106c3408da096e308bc12c8e9b1196006c1aa8b709d972b443a089c5145608bc12c8e9b0832006c5b8c14316e128ae198808f0e821cfc69d829f083202d405881431e720dfc0ee85b907e2037c2a681bb024927166388c99013d2696568874f029226945338afd01f22a142b789c504b22f3414b874107e60df24e2cafd150a37dc11782471d36232c00d835507be0df24d2cad113490e1e49780570de60e1c32586510ca62b444ea89d304f626962f78e71179a03647378a2a870f0e1c4e98057125e273449684b90a4a16ec58d89cf1e9a04ac4ed8d2b130d0fa61a8827707d20df21c3ce6b070e1d64585484b80560a7a1c3c66515a2273c7358b0b00ae24ac4e289cb125e12e4292836d0ade39643428695134a0e1c4ea884b0e8e1b5c42d85ad160d366e6cd84ec9d130f142ce8798982f0df4555c7430a2524be02b85bb127e27244978a4515562c6c51c4ae984721a4c75e4aab946e24fc695899115fa199451e865f147e178c36b87470f561d4428e864b141e24f451a80f90ae22ba46278c17135a099411c86931d522aac3034d2b8f560f145994c1795fa199451e865f147e178c32587ab06fa0cdc62789ad04721a4c60b4c4f8786313a574c5e30e8e0f441ef801b0eca33cc48a8919153622ec1a3888309ea344460a842b087e21843e082351a5524be73481490b7624fc58d8a3901f21484507893d06da110c51f8ae9147a19947448697125e26b41398eb1864a38ea744c6d70e8e15bc2908759127e28dc6d087770836240c4848adf11263cbc67184ef0b560f442678f390a362f540a2889d04b2188c3a0837d04ee027c69dc33100b60a7a574c6d70ade1d64326868f1d663b9c57482ed043608f477e826d09a634ea58dcad109ae14ac332865f08862a866f38cf913cb11ac2a68e9f1b9a1402497c6810d1e1a5c51e89ad0cca0c941298e3b053e187c3138277005601842f880b105d20b8c1d482c080af08a402b8f2a845327641c289f280af05242dd8eb115fa3d2c49789c1125a08a47448749125627144e58759097214947a6856f13a617bc4d2877712062424485890d15be224c44488b10b7e17146ca85ad0b5e053c27a84ef0836108c20e873109a6188c6968e5f04a6015c337879d13460bbc1548aa0934b1a0434b8b1b19e908a6497892b138a272c0a48eb115fa3d2c2928f290ca22b447658f4d1cb2274c34086970452268a497c1491d622bf47a58525070a279449789df1eaa3ca43288ad11d963d3472c89ed0d021a5c4d28229864a094c71d861f0c4e0a7c114802b00c202441404f559eb205247588afd1e960e147aa87590eee05247588afd1e960e1425c8525121e2424486883f112622c42e2814f15a23b2c7a684ef09ea)) (q (ReplayFast.packedGroup 6 0xafe12c831f07ca0c3c14a802b0c4a19dc15f86bf05b21eec1ff42af84b21bbc375831f0ce20a540158624829f29744ae827b0bde19643018bfb134a190c46a8e6f0dda395c338862681ab296c4ad8a2d0292290c25c8653029e16ac157862904f622d450585bd137a0c9406a45bd8d2608e42d785ad0ca612e4292833b0f46212c37c87030db60c5471087f310d216f420f88bb0bce1822425c8f111ce20fc45d83630c0e183c07285e71e691e8e3b286930daa179468982ab0cde22e22dec6930472194c4388869107e22ec1b18d130c1e039479a40d5829212e432985ab055e09ec5fd85250bfa16ec37988cd01aa282c3b2833b0b7a23541a98bd50bee090c40983d107ca08b402682a105661bb4324843d159d16f613d88cd028a04b432984b90a4a29744ae825110aa0a54638809f009a00ac013802506fa1d043a18b5d0c9210f4286845b0a0a21c453587df01f23c9c2de8156855f17f452e895d0de62a0c221866919fe3ce44d289bd064a2004139849b109623520a7ca430ca612e42fe86f3029e24644418889055e2a0c33486d719fe1e8c38089bd06220dde5fd8800855f1494329891b10de12e445885c302a611742108a6b08b610f420d81ef133e29744ae85bb0de624dc505833b055e2ccc3dd8c4b02120ddc33dc11b11a90dde13d835317aa17dc1f284d70cf61922157c525123622c42e181ef133e0f0450982391379053e4978a430ca612e429285fd14ba25742dd86f3029e26f419280d514161d9419d8d15150609ec15783d118e20ddc3d086d117f6215446a85f70486204c324822d009a10f41508acf88b6219c4268ba0855f1bcc2dd85fd01aa282c3b28d15150609ec19286530972149452e895d06fa2f543a0874306aa23541288295009a016c0158027004a0abc3938145013e2b3c3248b5d8da20c1c16f82e307861a0456bcdbb15152b3e21e850d08b614144348a6b153628ae07c8949884213c2157c7651a2a2a0c25c852514b6256c516879b1a1a1b44324843d0a1a116c282886910d629ac54d88ad01f234f46888f570b8503561928a5d12ba0f7c1a883a907fa0ffc0e98b8917860e7415780d50562027c46a8f0b06fa09ec334414f9486194c25c8cff150609ec0a78a0b116b0f7c1a8837c829f1a4c11c8653097214943b2833b116a170c0a7894906c60f4441d879f153a31aa45ac33b0d2608e432988b5115622b441f88bb15620d841b1860f16ae29ac07080f108362a2c625899e92930cec0f381ef029e267c47c8363151620ec1e2888907fa0c44381492f9486194c25c852514ba257449789bd04721a4c67f8a8304f60e0c1c08dd707a231c43a0833706a60d54505833111aa1d9402d8295006600dc4a486d10c9210f4509879f0e4a34043038421118229ac4588c490ac216fa509c525123a246c41f88b106c6053c2e149499b7e1e82497cdd714161d94466826504f62a0c3a386d71c2a3aa2466c32514ba25745fd8383070231c41a988d510ab094465748019e1a0a5c12188d48fc700fc4ec46858b5a35d2301cbd5048e3a546384387886a18945c985f10b0e165c005433f8cb237c20f9cde703e6153467c41f395a214ac26b8de719f214042ab8613086a371c56740d98ca612e429287590d1e1ddc7248909121624342d7886b111222c437c85c50daa1b6c0f98e20807f036419f8387125e015c2dd88cd15ae00fc295844996360f76023894500960254628403f8ca218a425c8525007e252453287e31dae29b4515844319fe07bc4d98a13189e22a41e883df15be3d4a01fc0410ca21b5c3a384b90a4a0db407c8b5d1a720f742f18d8d0842180c5f48e1f09e238a45ca87010e5a134c24f868305da1e6c67587f30b5e16f43fe8055007e1174400815687bb03e432886d70e8e18a425c852506da25445288a4f189a110c267872d0e62134c1ee8a7f1a5626640f785710b8a13d458388a9116a16ac55487df0a3618b4096844902ad0f7629280f91a72344402086510dae1d1c25c856f1ea23964342869509ea2c1c17b885b10fa108c2d788550f9a0f7410d8e9a96bb010432886d70972149444a889310da2a7444488ad172a1c0418882ed16ba25445288a4f177207ac0f781f30fba26644198d2b062e1a5c53f4bb994a225445ba85c514fe15c45dc4b5d8bc6108422e8c370c15180e47388e9153622ec435860306c12b5e4978651067e2b5c02b48cd925e194419f838700ae2d744668ad78cca39ac5688bfb15ae2dc60238e731d8d2b5e735866515fa2dc456b874108320df459bc3f31e192b5e3328525179a2cdc204888d10b223d446f86811cb12336328852518aa2b5c4668a21129e293c5688afd17f6299453f8f511cb20f4434b8bd5136e22cc1928f0c98ab1b5c3a3804712a20e0c6eb8ea907a2006c61fc8c9122e33ca466c6510972149456b8a51119a0cc418f8c71013e2e760a2838295af18a4221865109723cac5ce48cd8c52110c2dd8b1b14a21b5c3a38a6501f23134267872d0e6218bc46688c91162245c3cd879d0b560f44289874d080a079c5ba8ad7187d31365288d8919ee30fe53f8bb99a5626625aec92f0ca21b5c3a3833f0972149402b85bb111e22544498aa915be22244568ea90c6618bc5ca8701087a1784395868106221e6c3ce85ab07a22f541be83830e7a1d0c1aa80471636) (q (ReplayFast.packedGroup 6 0x2e5203ac0090022212c1cb8075037606d42cc848b18da049a71ac3ab06ae003c7718271056a0e74187876f0dd538863288a4497070eac7038b431e9d285636b8b2d13b626fc6858a6106ae1bcc00786fb11ce22ec5748a7f048e199473586230c3e1edc24886cb14ee11dc6538a1507a22d0c0508b829a171a043498a7f15c3091c5704b838dae1d2c5188a5f12be002437d8d0b11ca239c3958aa915be22ec3168a8f1c4a2ba421e847b14fe379c1238665086e188a50bc3ab14c2244c4df8357001e0c4418a8e8f14ee285c5c18ee2942f28c452f895f07a22e542598e248a171bcc28549ab97ea194c45e88e909721be2285c5f704ea197c322864306ae1d4c299850b0e8a1dbc71b830101223a42489c913076a003c1588a171356317459d82431c420b9c0bf8e5293570ed41588a171c6a0e6a489c3b5142e0ac400780091356005471a8912978f20ec3e98a9d12122f1a729c495037538e65548adf182a345421e8c9a9c6f1dbc376430186021bb26fdc0f91301285e007800913560ed403d8dfb142d316e13a8c5a9c6b05fc7104e2b8dae3bc2710c00f0632317270fc2e505be1a0411786069c2b29f4543868f151521e612586c110f137963568de49bf7003c0398b429be31b0c35780149bd712342644de58d8200526e9c68f0c1d37263c984950f292e161a5836693570ed40c3877113562e126dfc0f909dd36e60738cd491a7065c4694db18572244a6c6c56f09e935f619983fc9aeb0cec78f4d638d4e1e626afc07905d135661a68d629aab1e7c17c879a8fc305c43f04d458d3a10846d94d3995362ac46a44d2d9a5a1ed44f94d2d954a27ca67cc51d0ea133ae34e823919cd244e3b7891298a71a746294ce98d4a187a673c75f18b22ad43be4ca78cee329a63ac6a70f250bfe022840708020bfc05b8c7498ff137c63f47739a7e11d4239877299bf1edc6fd4cd98492096c46f4c5b86ae17dc1218c5a998f140c78b8f12995f135c5668e3303c23c4c003814698ab017c0b3493b9a6224ea625c74918a9103e2078c4a98d70f047294c038a3e300a22ac40d08a9287e0078a1e95eb197c73840cd81ce03320a7c00d029d2afe26b8af48d9f17e455f46c78d8e11b4367493b894224ea62acd331a59182624e8608989b3a9c6dc4c4b8e623792624c52319cd30de2058f349807194c7934bf9894233a25dfc64f1e3910ee71b843a97730f0471c4ba38946397a3f9c49d198d1a1625087f288ab1284342412b8a4604aa0a0c00d0281054622a8150838319540e04b89801238d23f3c1f10fcd285e1ab8a1696733c4459c4b5d8cb239ba594c75d1b6104be1a2812e819b0d0c066414f8ee2053a42ac32710a92c0e3278bf895af1d247554acf8bde300a55fc3571b912a361e08abe8fe3010c3f8498f89be263a47bc08f11ed284e3db8eb892671ac44994a0b823a35f2497c10f1a8923ee3d78cd890e329745d14189820a0622425c76f1ab1110e02584428da7134426987cd10ca21f421f86d290671e9c59447eb865e22e23f1c11304aa0da23d9c6af0f251e8e0ed80d08def199c3d987548deb109411e860a8c131bdc37a43e9891213321d2c4d714d5088e2f1864f0c0d063e1d281d91bd5054e1f083a304460aea0a7c18f06b20044003847711f63b341d140a9815602a437f40d58782357a02bc6f30292015c01f87e312ba297406a8a7d02a6282c1ef8351029e32645ea837d06fe24dc1f48a83013e09940968143133e23540f780f10032096469d864b1486149425c86090f462a2c3ac8efc8f470eb43b6839f177e1e5a304c4b90dae1d1c52d895b0d022e5447288e911de2aa4458862f0b86159c54685c50e661cc42d58c310aee15c43f58a8b14d605c43708dca862f04244cf42af86aa23520a9c3170eca00fc3f1805701aa29f42dd86f30292053c54182af0e8e1b5c68a826504e6247448d8919107e214c43788b1110622243048a430a4a12e432885c3172a18bc0a986810bc2355422e4609867608bc12c88d506aa050c26f837f07a20e340b88b0301bd0c5e3f1803f00ae035453e895d0b761bcc0a485ab029e0abc139831704b2182218bc03f00ae16ec3f180d514fa0524379814f055e09dc2d58a5d12ba0c5c4e2844309350c5e01f80570b761f8c06a8a7d02921bcc0a782af04e6099454186d70e8e16bc2d58a5b12b628b405083310f460a7c3258a430972212c2f0862f155223244728917172a1c0469787dd1066337c18b484b829216ec02b803f0fc629742d580d514fa0cc4379814f055e09cc3d1829f12ba3a8479c88d50936290c25c864b0142099454186d70e8e1d9452d895b145a212c26b84350e8a18943408675172a23945548adf0c5e34bc2f487f308f62e8c3b58ad6909700fc02b85bb0fc6035453e81490de6053c15782730b560cc43d1829f12ba3a8479c88d5148612e4292864b014209dc541874714ba296c4ad8a2d14d614f428984cf09ba212c312841b006210cc5ec84c91746223c44980c10cd62b7c45681e703f634bc2e2899f0aea1fca425c52514b6256c51686811b96396454547a392ba016c304c4431e722352157ca8306760e2437982af06a62f5412385f307a208b467982a1123a180e4298ba0857f1afc17442af97f629744ae88d504b216f46388383028a0df404f8741055e0afa2dec331195d) (ReplayFast.packedGroup 6 0x1d1c541827b02921c9c3948a750a422fec5248a870cba0ccc14b8a430dee08bc6818a7c83571d2422489f30e8e2a0c13d814906ba29ac1d28a170a52163c28089ff17f623541a985f70e8a1da43b5887108621ec40d54a178e8e1d2422489f3150605241ae8a17149a29245434a4d84f62fec32e83330dee0a5c4008f0d04c60d4c2fb846e9493112444d8a74946f11243a489f30e8e2a0c13d88b4942f112453a84490e9227cc3a38a8304f629ac5fd83a502920d7444d8a870cba1ebc19986f715263c340308f13016a048450ac3c5080d27fe28080350a0525d62c3859710e11ea6280850316b63732224c74912ea11243d489f488931d244ba84490a5627a407c852f13d614744ff47a992ea1d243a387a913dd273654e860492eb112428e874712ea14ac2978a6714e203e44ff89cd150927fe3938723188127363a38975089214bc538835d15fa015c04e497584f6197c22481491c1a2bd45b88c2104f62fec4d28e5d0dda1914237850d06a60e0c59b84748f53197c57e46f78bde2d745e68df6889311243a387270e4a1f9453384a7139a1bdc54087a9150a1a3c7438a3f0c96148c4ba49cd8e8e1f944e68c211501279e6ed8d88939b1d1c3f2889b14e126c605c80bf053925d651584211865226e1ae805688931d1c3a48449095227ba224ccdf0891212e5758047163512a632f8ad0894f392c53c44a58aae1d12238c7690ed621c2237ce2d0701119e4de83c31972164c2c188710ed21eca0d5cabf1be600d42488b5b182604840d587988877311454542d58a46290a115ce9f14cd069e535899f0b362a2a06ec59b0b0e165c4c9409d9506199c540403f807e29743a3874914aa31ec4f3403f807e2972049c65f15e101d65818b310df100fe01f8a61142a129c25487ab1c1a295403a89ff1bce30945f38a491cd62bf451b8a4d12ea1484528864b0972024c1e883d3189e279c4d88a1719fe273204dc8bb15d1024e03a89ff142a00fc53087ab1c1a295436b84a70952379c6128a49149a108425c8f0080eb01d401f8a610f5638341d68d911bea119c4258db5142a1bcc238835706b239ac44d86c9064a313c12882950726009416f4075807e29843d58e0d075a36446fa8467109636d43ca8561142a1bcc23884a5095201d4049889b0136069c2cd8a4d149239ac3a88afd14a21b2428e864b013a0c941288a37099e0a5425c8421009a366a049c075007e2984233884b075a1eac706800701260e8c06e8afd013b11c433285fb0e89024e01f8a610f5638341d68d911bea119c4258db5013a024c23882bb05ae0b5414a8be700c1026e03a803f14c21eac70683ad1b2237d4233884b1b6a11bc04e809b012611c444d819307460aec16b82d5080e0a5402e8c23042d01d601f8a610f560eb4233884b0f2a36d450a86f308de026c2388011001201d41d8819307460ac411586c90cca188c58a84fb087537d601f846710962854237809d01360a04181801100ea0d5c0c983a29b6b1eac1d687928f531ea43a84d91807e29843d583ad116a0f7c57e828b07fd351e36a881e95b712fc6a34a17807e29841df8b2d094e12a479c8b8d142e33c252ccb590d9125161038a1a9047095471b45a981ca03d43e6403f807e2972255c4b90ca215bc736403f807e208c52882570cca28543ac85a914aa119c2558e6b128a338c48a8ab10ef21a043138df51e6125165dd89ff0eea25141e883d313ce2b6c5ea834919e2033c1fb8f370ee5208e50a85a914aa1b5c3a38759007e1a3c42b8ba5045e240c5dd8aa915be27fc7548ce307a609941e88dd913cd00fe01f85a914aa28543ac8ce3104624541328ab10ef21a3c34b8a511d6226c201fcdb510460dbc4f38a15007e395c4ba48238b52295450a882312ea00fc6da4823904629343db8a589047285425384a91bce14cc5248e4b0ade3acc52845a9894e197c70687b7149a1d643a9851d0b52294450a84a91bce14cc5248a371b2225d211fc64d1c55000e0018823047d12ae12b866506d21d041a6834f09562f3444d4c7b84f6197c63d4e6f8d2a15fc3bf4e5f8d2e1de20a9c153073d396610383fc9caf129c25485331929186e08b853915e237b430d824d04c2394e26d84169c6f044c1b54e3588421a3c710c4ed1bb72e6c3bb45a98cae16a252cc53b14b136d66128a4c9abf0ecc1b34d1b84a2357a685c24f06d533ee2968acc990f04746da4ae1877e33c46ed8b8c94b3084c6434a178066226a50aca5918422972255c4a7013a12ac3a08349069a190414045a9894e12ac2d443b98cc6095c22841a78f6208342ca85da80eb0d5c37980750eda0ee450a846708e21eac3c987951cd61b2415883250746069c2034a15801e1eac5c1450b8be62b821d8c24704861b221cbcb03135901d61d58074824f1a4c0934075872e276c5308913137e142c5428a3112be0d5c00780750bc21ce42f9822b0bf229fc1ce83a315d219341e8818702fe22e400a8aa915be11ec1ef8b4318de27d40508e8f0dae338c3d08a8f14ee1d84342439787622cb2093cae90c9a33ea03aca61122626fc685850b150a28c452f895f0de6003c1d58937165a27d44ed874b17061edc53b86d71c4228541888315062638d41e88b4307ea01d40938a171c4a1e7447284b30e562aa467f862f14fe099412386651d29049e48c88891a36))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3a13ec4351751016651b80591a3106ae1d5828e816f09ec5b74059946e02dc54581ab1302257439387230e521d244f9813f1d4e09fc14783f50a3a14b42988a6b14ea15bc5a98c2712060384426816718c60f4455f838d00b205c4157838104fa310c46a41dd8066235205bc1dd035628dc4c0895d0e4e1ca43a489f3027e09fc58d8639137a29f411c83f50a3a14b45358a43084237cc55f80b716da0d8a1fac1ab146e26043a489f3027e09fc4ae83f484ff25741078abf04fe37c231cca37035626043a489f312ba37cc55f865900be18e205bc0e101fa059c4cf80b71429077651b81dd1a3118e613d8b6f053909fe10781ff02be027c13f8382894b10d412f862483bb06ac51b898112ba1d244f9813f03ba14c410983f59be205b402f8abe83bb06ac51b89810e9227cc753828f027e257439387230e5229d4252851d0a5a29ac52181dd15161eec2b787ed184e240c48480e101fa2134449899f1cae081c53e81670bde19541fa8b3106fe02c41e883f118d10fd659c82ae83bb28dc0d58981094a290c2968a6b0a3a29d43a489f3027e25743d78a8709721c942f788ed03ba0f9c55f83f507e618e4157805902ce00d40168033018237ac31246398bde04fc1c0863904fa18fc3a2851b0ed616e231fc95d09ba137c20b8dcb00b2059c01a80330c49077651b8a75035626043a489f3027e25741bf83830e860abc13f86390a3616ac0ee8dcd035628dc4c0874913e604fc393863f0b7e22ac54d84ef01c203f40b3899f004a0f140da4725946e1ebc54384b9035626043a489f3027e1c9453e84210ca637cc1fa8eb31182181434989bd04f62332759c72710de225c22e84f1009a03840b34df3946e06ac6f9898091db1d244f9813f1be623b439e8f069be71d244f9813f18c709ec1c148ed8bde04fc4ae8abf07ea318c157837500b2190c0b388ed006a2d92631c5ef027e25741c0874504fa137426f84171b9601645b2803502cd2ce639384ed09de106c0708c630c4518fe2b08571133e0f1408681bf004a059a252ca37035626043a489f3027e2ce46f883e707ea3a9415783810c7e09f446a84df0a2a12942dc4df192ba0dfc1c182af04fe3a946e6c20f03fe027a51bc1ab146e38345f38df0946f06ac3db8a371be237cc7184a3783561eac3da87b71b9a1f94299852b12fe260c4bd897912ee28dc4b84eb18a0a3aae0158f129d4f04fc6eb4e2d8d1e39826e6c1ab1cc614cc6e68e2c9d47197475146bb937a1aec750c6a910e13a6e35986a510e134ae695899e9d2f096412388d496c7094c5b146c18d821ab44384e918a661d52747c01311ad3a1e0b4816f027a017c04f4e85876e1e4a739c20502ce39c60868d01820223525c3c4b91a010c9e42a8327170e2352736c717017f02fc38c4e5d84fa191251bc51f146d395e39384210a3e13b2718c7470e9227ba716c74912d138ae32c8bcc9beb197c2214d839b061fb26f9c533027e110c59c4df18e8e25f26f2c2af158223526edc27b06fa0d5437b4dcd84f62fec37b467b821219ea6cdc6af10e136461e28b329a57162c2ce8870926f24dc02488b49a431aac3124d078e8209ec3228f0d198d0cfe13d8cc7067d340e13b809e99eb33143114cc786aa3a5a662c435086211e40098015082532fe00980150016232a657c3c5133d31ee21886c10c4d31c63ca8dc90b0e21c2157c353055d279e2b789e698df011c025851698a3011c024838296772cec59b4c4594de2c0c5384c418f2a1abc2c58820986717bc12986229847135c6578516829b053422c4c138d021a5c67a825313692f967428512970719f4116403f807e2e0a489c03f12250bfe01f82fe978300fc6374bb9807e37c25dbc03f1bc9035601f80d4975b00fc7714b71807e2eda1c3c03f070d2dbe01f8be496bb00fc7a74b43807e34aa49bc03f126d050601f8140938b00fc4e24b33807e2cca59dc03f17712ce601f8e3083f700fc0fd4b37807e341a598c03f17592c6e01f8d20801700fc0054013807e004a58ac03f197d0c6601f8318943f00fc50f4af7807e331200ac03f00292afe01f8c70957300fc59d4a93807e2dba18ec03f0639298601f8b3894bb00fc6284a55807e2f02439c03f10e5294601f8ab8949300fc5a1409f807e027a51bc7270e4615bc71a4a2b836a06fc2a9819488932d745e441ab8e9211244f98747150609ec0a487270e4a1ca40d58a4317f61bdc53e8a3701f2148c51584211132225441f8a9d1e3e26f419288010c96197470a8604946f11243a489f30e8e2a0c13d81ab1516052451b8bfb0dee29f41ae87250e5229ac1d2852914a229244878909107e22f41b18f1f045e26f41928801052a192c32e8e151e2a1814013841b024216442804a5181c203c457b899e949b0f443d04a37889206ac54587270e4629d451b80f90ade14846134a37807e11240d58a75146e0a3c3a489f30e8e2a0c13d8bfb02920d7453583a51492243c41f8a5101c203c44cf8057150e19741b886f7149a331a528c35d18b2015c1178a870cba1142524c74913e61d1c541827b17f62a2c5d286f714fa38545ab865d0666285e40089bc88cf00ac21c41ab8e9211244f98747150609ec0a487270e5206ac07c8a171486148c5fd86f714fa28ac44c883f0f620d8c11c84668def196437b4a17835603e43a4844913e6) (ReplayFast.packedGroup 6 0x3d9e2b68f6693bb0ce419d89dc96b72d6c35e8b649fdb13442774feb8ae206827f4ca2d12b6296c438847b15f13f9e36089bc9a6734cc3ac8a5e944f30d43054345868a289a7f2c6b10f253f8e3b580129fc309c41164fd98ede3f62018c4930061383e707861e9fbf244c4654fd584b62c947ea4fdd801a001446b47338e66183240fc2ab0dba207a7eac017049226ea73ec64d1cf92e7e3b281730b5e2e7c1c64ad986923f5243ac87515b13f6e7798cc9165a23d27ecc67707453eee39d87690ed63eea56ccad906b21052350c11f02162352346c6a10d1a21f27ebc56909a2309a7e4c11d1f913f5657181dc9fa708e45484c6f8d6618720f9c4d718de07ca7e8c5ab1bcd3f3e1328cb688b7136c789403d808600f422d4cd999b226fa7e5cb2d1f953f3677185089f972b8c08f88de9da327fc76844a99f8e12a42214fc99e3628527e3c52b18452a8629584d715413f161b58365069a282a548c69d152133a62f88ce89d6704147594fc39f822b1c46a4fc1886a04542844fbf806e104a309c5010c261d127dec73b0ede1dc47ddccc50a013ee6084811b11ad3ede34b877e9f6b01747894e538a72394a7d9c11304c20da27c3c2551f0d3ec602180410c610f2e1e58cc903b93cd65968d808c7318e451740e78d1e148c71a857901cd3ba679a898096c719645b14283850e0a0a011c0ef004537ce3278df28da71c9c3694e238f42388a39bc0590e6d0a0e13d82828047109401144b5894612d26abc7271aad01d632880749d731d1c75c4d419a823ba261ac411186932161da8c8485fb096417e4cff8c9a33fa7aec3cd1eb91f8e2f787e29867196461948d3877a234a62ac20f18a921e62f988789f5f0efc5964d0b8776342a6dac76d1b693b8e2498ee29ab30d246ac4b638bde2d8a7d6c047028a027a7d5c651148539f667185e31cf93d462bc869b0eed396e33282571bee396c7a88bcc9f53095c6784fa78d7237c22fdc6730bf5039e29184210ca632d430280e701ee30d2562cac50d1e3e327d0c76d1f413b2e4d68bb91d953e963b4876b13253e8e2c986c30f313e8672e83b31d993dd64d081071ee909be10e826e9f3f130468a4f9d89de1cc43174ee786963b9a141c277050633f638f87210d4e1bc2011c0690476014c0118cfc9f37009c14a4f99852e3e5e5fd8a369f2b2f546f24e5b9cb637da6dec6531b793e4e34784210ef2242444988bd19693e4609c81689f1f194c1178dbc9f1b242445e8b029f17017c0b74d019a02267a6dec4210d1e36f46e94f89965a22727c3c24511bd18b620684110c593e1606781229f0715f44cf4c8f88ee1dbc6474f8184aa22da2a4c54909a605ea7bfc24f048a09544524f759eea268272ec34b1cb900c601884369efb33444cf4ee7875e3b9a7bdcc2113753de65968da69eef1ad43904f758232237a79bc4211e6e1dda649cc97092e324c1838ab29ee7095412280169dd33ba47b88b2d19e228840198da69ee32cb41b5836704aa093c1a788a498bf1e543b68c5e94430d245ac48918822102c3068a208f4f0f2c3d388911906167435b87989ae30f2c6b883cb165a24ba7b7c2f70c5d3db6368871a867b0cf426a832e9ed7134c1974f69984225fa634cd5318d224ca7b3c42709e93d962b684b30b893d8e32f827b052d3d7e3ce85af174509fe2ce858b04fd22463d388910f2a1e4c2c58f5e9ec317c430f4f5f8d4e09fa7aec59d1eb71b0c3cb4f5997d2290a7abc7cd114d3d563b185ad0f3d3d4e2be89969ea31d041b44f4f869e040c1b44f4d965a208c59288ea9a4317c46904e1989b238623f1c6590c4505ae08b87e302d6136c50a4f4b83ae16e250ac36904ae285279dc12d15ad3cde4848e11917a224c70884ec9e6b3cac4ec4ac9959213d271bcb2d164a23d470e8e369e630aac5fc4f2b965a310c793c36b06ce0d3c51b4f1d946e0daa6bfc0ed1afd1e8625184a10f41049e36b81269e333a7c2218de70a2e078473f4d3194621d646984f178c52110a0c9c39d03260e8a785c91d0f3921d62fb835715b112d63f985b110ea238c25a87ce9e07161c6624eb98dae3ae2711cba31c461e7266ac0ed19a9064e0ed81929e03044c6934aad86b22ab277ec765051d3bc6126826111953b9e12e83649dc700c421c4d5f8696357a766c6190f253b2e3578013001622724e6c8950e562732763c261049a235275acf13006e1412729c3490fc63ad40b547e380ba011408b8369048a095c7298f1282d7045c0b583690fc6011c1228f190826141275ccaa915be18bc3958d149d6b040c09b816a9d67045446a4e8f8be219fa742c219055939761d983649a8716b46a14e578e86331c5fb4e2f848a09544754e2b821a38aa412c7c1104a09b2715c10111d53876122825511e9340e0898368840b017c102816698a3314468183829aaf133c3968d570a3537fe36e86849be7178c2108dff0c1537c63b68e849bd7267c29c8994990b00340c18c85013d28ae51581db036931a62478c689a3316e428d4c6992661ac421b8037159d310e081811311a92ea63b6879296db22fc3074b398cae38ba51bc24504aa235250ac36904aa3c4a0eecb2d06ce07741b248ed8ed23872466c5f71cb91ca62218b988e4b08e44da433f8e8209ec715833e8c7f26fc1e089a08c7300d431143f587862c7a13fc00b002a)) (q (ReplayFast.packedGroup 6 0x1004203833514911f361d68ec48c730eac1ef8e588bf7017477f456789ae14b4281433d80b20cf225bc76515f503360ba80cc833301443ea409d813a0eec4dc83bf150a02ec54083a7140e1d7c72989ef06820ef44cd8a2512a638c41e990412062240c4268adf173e2e8480a838d18ae1e7415581770b5612d45418a81206224344588909112615dc529895305f6299c51f851f0b8a07c40cc8c4c85f72b446fa8de680430f4c34b875f06822e945bc8acb1206243c486817302ea05dc4268adf106213045d08345202a227c45188a705561f3442d83a100d215fc18a84b70fea0084168409d813a29e412b809d14f2356c1b583650e820d3c46580351de2188a0a9c36b06ca1d0431c409d950636ac04e8a8101773084541409d813a26e43498153150a16ec54185fd05f6052405d8e53209e299c81e899b0ace0d941178a3f1e8a3d222b3cfaf0e7a17ea0a9c56715060bec0a98aa51501159e5418edb0f562a143db8a7105f6054e8248c75147d027654182fb01760f447298a2512a6349c5a58a6701e6414c0a98a850eb215f404e8edb1c621edc3478a711a7236840f788ab122a109c7418d950ace3d7a04ecb4b14ce2a0c6938153150a0bec6128a8314e21d3c51f8f49112622b46c9809c82a72a0c17d8b4b1a4e065c66685fd029202ec72987ab02a617ec39e8b588bf71eac5d887931b9216842fd854d0a9e1d147f9834f1bc5054e7d1815317621e4c2c186af197d054e3b58769197d03461a58d5f1cba0f8c0688fd902a535760f681a496972b8c6ae8ccd1f920daa17dc97d164a0bea528d0510ea10bee5968823119502ee17d8a79017625f4592903a81772a0c6d582fb14f236048278a6701763b6c3d58a85147e366450383fb8696301a05dc2fb1b0216ec0a4819714f2356c8258e5307fe02ec10b80990502052472d42fba09e299c8258955169625f417d83fb06662f045ae8a810406266c5388aa7147d0bee5a5897d209625541ff8f3503f629444cd82fb13722a0c5388edb0f561a4c8228a8485f72d2c4be904f14ce412c4aa8f3503f6266c5288a7107fe394c1278d0b02b22a0c3d58365150a1d0c3ac82fa9e6b0ffc82b836b1696412c82a81971e69415e5a5904b04aa09144658cc920ab026404882170f6e2a0a5a5d04b12aa373418f8b4b04aa091459288ca96970dac089810302c62d2c46550538a4236aa693cd27133541462998a82a097412c827cae3165a232c826c25515b9412e1fe8e53209629e46ad8c07063e1d041a7828111962f34778c6651505360653c899b1b023324778504b94ce10041fe8aef150a4124541857d0f6e3b6c5388759064a26e451f851f0ca63512824c99b207b3324779903ca0773bc46ad903aa08f15c45a850419b562a0a17dc1ef05f52bbe3d58a8285f714842b88aef0b563fca169c2d305f60aea81fc40708020f9c5e04fc9823e232a729ca831ca61edc81f8a709ca73f241a48e5306ca0d9c019874f2082411c0cb8123019e0a1c1c050479ca62554599899aa07f0d2472983671e6a0d247298365207e065c3d58a851db63f2453383491ca60d941b3803312fa048c0678dd7140e366451f4fc98692394c1b2836700662b8c81e4e539ca629c43db87511ca614bc5384e539ca6299c1d383bd077e0eec503899b150a26e43af857118422a047e48a3f1b3214cc4be4fc98ea6129c3258a3f0a3e3512729c3bf150a14ac729897d147e0d244aa8753094e027463a8fc9133541167908a3ea08722f481c504186920d9481fc367164a00cc81ecb2d119540ee1b58113119536061b58365069a36026aec25b0492232a693ccc9199a360469388ca95970e345658778976f2edc6ae50398d1e194c3024bdb8bde2f6a6a3c7650556351a691c0590676348a81bc2591a7540d632e8d07181d40ce26f81390a2d40c62bb8fb698e33374638876912e940be20383ff041e29225c8c765071a2e840b9817517213f564dd83bb1faa0daa815d02b205b14e457f87b71cf22b4426b8df515d6144c09e89e593ca16e2815ceb714d237463338e90942b0d3c0858a1482b305640678dd0a05311e400a800b0026104c20b8500890b1a7c16884850c1d409e2998bcb0e862fda46cc76511b140962be8777121a03cc44b84f496cf1d7c19740f781ee2d9a811c1ef1ced186e30d8aaea043224c4848e42a03f217c4434cb395362ac4659501d9416265280dc91312c940661eb838d039a1e7a5d4c3ad17513cde34e8f36994f2924653501786922e3a1cec2b9073940561ea838b05ea1e725dcc7990f2a1dac5dc50138cca2b42808c64b15a1403e23584770d9140363b68794a01714ac71350098e761402803c7ab0f25305e5548adf196e30546718d1504ca10f41e885ab182d3dde3318f76a00b1eac4de4ac186922b02801c261049a105a7b0c2570cc60a7a7aec4b1097a388a359c6b30e4131061e68f5d18821e4a356c6ad1ec140062958ad11c9637d46114fff86aa2b027fec68f14c934861298d209b371b0c6cd4c758d1e3c82637ccc518dd31c663a8c709ff712543654ff98a56298a7fbc69d1feb08e411149f7847a27da2b6c4230f9513ae2b6856309d6289a073c68f0a4610843298b290c0a1cac39888051736039a765c9ad0d863b2a7f9c4430a350f2e4ec899f06920f2a7f8c9b5147629bc7f7c23917e9) (ReplayFast.packedGroup 6 0x2afa397c005157119e60028a92863b001418e4479800a21ca221c0051491027e002809e87bb395c09f8ea487b317bc32b862287673ff453440979a5a27c204ac5af1a6a1702046c52b008d012e1d9900c80932fdc09f85311a31011e5f28516808b0efc203403b8afa03f40078363107a1f4c772400f8e5e1cd4614400d8ade194c210868f1832254a002c04512ba003c0068005008e229c475892d0076227425c8665116619e4221836d012e0254046804b0e9a1b5c7408b1300ea1a04347869311be22945d483eb189d011e4ae8533008b229c1ee403b914e257404a804b008e2974007800d000a235c024804512ba0a7419288a5114e23ac49686790dae0c44221874b1242025c04a808d1272250c01d8afd11be1d6434b889d0972194470d87f51c7a370447388ef08f22b441ed83d90b5a2ac4458866b162635a46ca8af88feb003c002800d114e23ac49686790dae110c3a5804b008e12e43288dc109ba30aa33cc7f512ba025c02580490cbe26e432286790dd929762998a5c8c530e9c14740bb8c5202ea04eccbb01392cc65ed809c961b40d404e4afb8c523fca57acb5b013921d643a809c95e718a467e4af19e860272577cbf301392b9e783809c95ab303c04e4acf96c60272566cf6301391f8e3f1809c955f31a404e46eb8c521baa542cb39013923b6476809c816f02dc04e4a8395aa027219fc33f01392a066ed809c94f3304c04e4a718c523112533cd070139294e751809c94a3318c04e4a3f98660272466c8cd0139024e049809c8893112404e47e58fca0272237c46f01391bde37b809c9467316c04e463b8c760272512caf50139287e519809c940f39a404e41c1838202724f7ccef013927565b2809c86e30dc404e49cd959e0272499c933013926e6573809c9337383404e49619cc602724accb31013925466b9809c927f32c404e46218c420272498cbc9013909e613c809c84eb09d404e46e78dce0272371c6e301391ba6374809c8bef17dc04e427b84f6027232bc6570139197632e809c8cb3196404e465f8cbe0272181c62906050a0631482808c93192404e46478c8e0272321c64301391916322809c8c83190404e46ef8c521bba31ec63d013918de31b809c8beb17d404e45ef8bde0272378c6290de119a631486688cab195404e465b8cb60272494caf301392486490895d0a5e24844ae87b70ea1248649f8929092212544ae8097012a0234490900b16252486490892d8fea2562490c929001e001400688eb124224c4496896112ba1eac4a884b90d02383404e89558dae01d2496c9510842194c3798681009201143ba89530d8e1cb45908da101f224b2498c921029225742218049070a396c496492192ba2484299893092a7108428f856f1c6a2734276493188d6025402580470b721462494c95d001e001400688a711d61fd44ac846d08d6025c04a804b0092011402386ed0b7229745738de70a66027447a8fdd127e194436b84b912621eac3a68961053a0c4419287011252239c34b8e4c9263003c002800d114e23ac3fa8959097225747358951025601d445b868f1d122582453cc2512b91fd64ae86670092011458647b38666198c39044439262012c02484431242409c4ae44438886003c002800d12ba3084612895900ae23aa221c931000a356478842c1802a0b02115c3ad205e10041988a48813b0274541411b8ebe397a05dc30d0de102766d587f5150628fc2218a6704562a144a980bb1502147c08d8561013a275434783611ccd110e2218a830a72046c2dd8de715d604f473f46eb89ae3c62115c6eb150505061e187b282371fd45418141023608aa0a0ca8302822a14375c7ab14a1050637589ef02360502375ca83013a2754453899b01fa1baa4a9ce7914f1229e54180bb1502254c45383ab0782281c4dc897d0d2e242404e89d51cf228fc1b08a78914f081c04e89d502362a0c19c856f12aa06e40b888a707a21d643bd890f10a60e3450383e10a663a1a453c20702362a0c4aa88a70a6605a24bec56f16a5254e51f8a830236147c115415f9b9a057c59f48cb878634da453c1b907fa07645e0414192aa04fc62a8b4d167e37340a0816700ba232a08dc11b15051d764fb88768237046c3fa4729880e10041958a488237294408d8a670fea1eac54280e10dd71d642b78a3f0a3e02ec54084b9196622ac2df85ab0886309c26785330a25142e3ae8fd682371fd408d8a0715060444557899b15e21eac5428c4712062b7c295809d13aa01643948df513de2b342d584b68237046c3fa44a78eda0eb43d587948237045408288cb0222046c07084a713de09cc45a44a79196266c4dc80bb150202744ea895506722a0c29c88a70a160eb45429031121e20fc78f84a68a170d5c4dc809d13aa266c05d8a8112aa1bac5e0833103fe10043d58a852062243c41f8f1f06c629e411785f30cca142c3118ca709221b2a375c35707fa37340ff8271056a323c375830e914f0f845248dcd066239e4805843909123b8c636411b813a275402c811b1336254c45388cb02420ac44be8a85150614e450f89ef06720ea4192824318ba2d1405980b11c8632b450d816d120609941e8812d10820dca4bec2c307120edc5778c5e92a700d48058a82914f04143fac97d01762a0404e80568237046c0848fde8fab03f45b48bf0866b))) (q (q (ReplayFast.packedGroup 6 0xdfe2f187eb04450d7e01d83f9136a00ec51d823905221d6442b8dbd0126298a01dc9b514ea27e401d835f14de08e45378a730522215c3f2435f9c9629d201dc9b513f229d401d8a3b06be1994537435f8e9a0a44539869706be3fd44cd435f85221a5c730403b8a3a26d44fc8a7314ea25e4148803b14de28ec1bf852b14c62e7c07c842111823c7c44b835e86ff29cc51d865304720a4434b8bc6807729d44da837f13f225e44f58a3b007617bc1488a730d2e3fe429580f9174a2a14487850d107e375c5018c59045e287c13d8bcc807729d428e8291136a0dfc4fc8a730d2e25e44f580590ca200ec1178ba50dae3904481890906223fe45548893052e03e455b8d4e807729d4539851d05221a5c4bc8ff901f200ec47c8997126e280a4fcca750cce29d43798a130e9d0dfe4fc8a7506fe1bcc5098dd093f30dfc4fc8a74944717cc20c49f9936a27e41fc49618a6625824fcc239052229cc42b809314c629cc148875902d514e63ac8ba512062b7c6718aee872b265c221820b07c60f841d5891300e614e40da8c85072a23ac1288a228a73265c48983df13d635ac71589d106ff0e144bc424d8bde1d12087c291142620144818aa915be338c1b78cb6804300844bc810f1e9905ae6de8a3a821f00844bc837f069a043c531853902d5043e5d6837f0012138c0878a6f049a287a087c291175a07cc010897914760dfc1a6868f0842194c4fc8909112622f45fa8605045e1cc41b480e1021e3d4c2794bad975a302e5398a1315492eb6010897906fe0d340088e2f06d2045c5318291021e265c2be8009181617cc5d64c0b94c60a44537868f147639145814a7982ee06824fcc29114f21dfa1bfc02112f20b04010897914760dfc1fcce7914dd0dfe010897906fe3d3c475811313f21d441fc8b3780ba05ba4fcc65305221a3c010897906fe3d3c4758d030696006c3af851d0a72298c2108db30afa0ef44cb437f804225e4148822f04ae29bc1bf868f13f228ec04987e514c614745fa84211b7a230445e872d112e24242768a799df23d4a4fcc25714de0a441bf822f10ad0dfe01089790583284c5f341f394e6284c04e402183e600844fc8a6e80430a440f98a630042266c3ac8a130fca147477b899704ae29e41ec841b204900860f98ef702922cdc537866504ae0b040108e6b0692405c1fb83f1053e0dfc0138f8480430b041dd89b505223bdc4cb82571776006c3a3894b143a292c4f58c21004229ca5d6c665145d0b063328c0716223ea417e82c0966f07cc4fcca63052228ec61089e514e527162be8d4483e729dc0f98a6f166e1b5c148868f0e8e1d644a58a4b138a0e9c1dd823f174a3c3c00d89b5062a0c4c481823315522b7c65b8ce311b2345413681cf13f1271659689c4966f284c5d64a778a561f9227cc4db166e13e227fc4ff06d107ce2718ff912c23c5c0f942c1869a0d3c475429194ea29dc3d58be714ea29dc3d587511832265c4bc8c2514c603cc28e82910ac20b044e88a7514ee0efc3d58a3b0e9e192c332865f14de178c21084f5112a2a74581860b0d0208bc6059006984b14ac53a429198320b044e88a7514ee0efc3d587950e7a1cec3b58afd15da0d94612829115c638ba148c0330f56048c067865f052201147a58afa984b29dc53a8c238f562f9a60cc2c113a229dc1df8ef497870d247d949c595c623ac7178adc85830b0453a47cd8eda0eb43e683df1786100418f89c498272ccc7924c118cba1ebc19986a70dc61c62607c34517212fde02f816c8f1f0ff43c7840497e71f4c33c4be5957205b25edc5f706a61d125e4cf1717310e7e221839e97830eb458d4a718fa610121c8c33b01fe03f40768cc118220e42392c3f317c62972160ca770f562f2453b8a631cd62f9c4bc8a3b01f229bc21085231336178c32787250ac213d444a8a9d14e2182c340822f047236d44da83c3064a313c80382e905c21dac3b48497060a0b02392c64f0bc61084253801b06761c943cc87950d021da45818bc1118626d441f8f1e8e4b0f0c3928b4697933b3c5d64bc187862ee458a8be10f2a23ac3618fe2975b138c7fc87508137026c4634b9f85861a3c2fe8ff096e331dc1be4b6f84f2027a4f2c94b14962874073ce2d01cd1bae61289d08c37186c5688df50a56392c57f87b71541186e29584d715a22bfc30d8e4b1bea308c6f3813d0f6e279230dc52b15a237d457541f38a56135c0f986eb0c3638ca5b4c729163607fc18c4b658a3a1484509875096c7044c5928016856b0d5c15a8fe096bb0cc4636419380220ac4489819296b7135c3a24b4b950e40ac4bf4b45957231b42218a1a9687110c04f88f707f90016002903e967700146c8422b800a08aa0afc00502bd1ca600287289673001459d4335800a0cd230dc0050c352cde0029002966700147df4b1b800a40ba589c0051da12afe0028f1a816f001405b4ab9800a3732549c0051d0d00fe002803e94bb00145e04773800a1dca06ac00501a929260028bac938b00145b849b9800a2dba4aec00516b925660028b4292a700144e24943800a2cca0fdc00503f524e60028dc6925b001459b4921800a256247ec0051bd9229e0028d3e90e7001458d4319800a0c62209c00508251066002841888e700142394475800a11d220bc005082d1fd600288fc88d3001423447d3800a) (ReplayFast.packedGroup 6 0x19943b48259048e0a1c12b846112ea0ec2230c76912ea1da43b58cc50e76141c39e898111aa033c1c08228876314b47dd40dd8ed21dac662873901ba3e9435e861d0cca267a06ec7690ed6331439c84610de61cec06e850708c6187431186bd0f020ec4735867a88c71da43b58cc50e76037428387390cca118c24ecdcb0c49118e123867a88c31da43b58cc50e76037428387390bfa335c312861d0066198c123899d1aa20424234445f8d02386a1cac55b0aba1d12113c2571631081636c83130e0104ae4588bfe8107020c52d40898406027a043c2571e9d020e0418a470256297c51a8089010e212c2b7851f0729021e67c8089010e28d2044c089109607ca044c723146a04ac52f8083148e15bc28f89051ac9021e0418a47133639ac113408394b614ac041812b14be08143a9408394b6118c230845f0112021c041849d1ac21d1c32b84a2893b1d1c52d849d09472b4452d449d8e4604ac52f84a3093a192c32d8f2914ad212e2978a5a904b084c0b4482389ae373a279c4f30ea117562ec80bd0ba904ae09584a114b607ce293875082d7164c3cc412b904625cc41281f31396128c24e8a5b0f563084735875115fe295c51a8a4f0a3a291c0b5807502561d2c3498d40904720940f989cb1f5e0efc59288231119209652d87bb8f56266a0ebc5d50bbe075c10a87b9813e11e4373871e8f6f194c7c947b18ebe2b2a3d6c76520291e863b290188eff0104412475d88d631ba102c2050cbd1cae3498fee8d47083c5ae46398e92236225bc749096d17763318c8a8b7716ec3dd453d8b7614f210bc5bb042d16962dd85a48b4316ec2d0459f8b76167a265c5bb099513262dd84c88b7316ec2dc45a38b76168a010c5dd0041175e2eb80208bb7176c01045d98bb200822eac5d50041177e2ef8020842308440104215842a00820fec1fd0041080610080208407080c01045b38b6600822c2c5850041160e2c180208b03160401045cf8b9e0082109c213004114a629480208a6314c401045d18ba200822e9c5d30041172e2e58020898f131c01045c98b9200822e3c5c7004116d62da8020898b1314010458d8b1a00822c9c593004116462c880208413082401045958b2a00822e6c7b90041163e2e680208a6f14dc010453b8b1e008229cc53b004114d63d680208a5f1edc01045278a5e0082279c53500410836106802089431ec4010449f875a1ebc1fcc33316350e566b288a915be34ca0f9c1f307f2293c52d849f00b20e5452b8c15118e232445d891715d226bc25084a31e5e297c3d087ab07a2313a0f9c3f9149e296c02c835d12e6308452b8a3500ae008466f81f3148d0fe652d835d07f225cc6108e6b14ae103e3db805700410fe673c8a5a872b199c148c7b51d21089e0b58a4e840b128c24f849d0c96199c3328a57149e1a3c2f18dfc83e7148c0b5c4a3093e12742f1864f084238a209bc13d03c9043e3ae86a281cf0ea45b44021804229d201dc70f01a90086073810f12f200ec148802118423b2451d8a73064a38ec53789e514c629dc78b8aa081cf00ec53a8325021e25e4073899700760b0c0108c211d9229cc13b827b1b5a07ec49b83fd14060f443e98cf300e624545588b9e821f039c4cb803b058607cc09b8a75040e36b41fe8395191227e410288eb021e0c2404f85331871043e14880e7132e00ec0f9813713d6081c1618dad080e29d43ac8a131c7629bc08780930cbe298c14b822f02d508160738997007607cc09b89eb040e0b0c6d6840714ea090c10282971c76197c0878a6e840b00ec121829101ce265c0f98207058636b41fe840707a229d4509822705c21a0429c413781ce265c01d83f9026e07cc1618dad040e18e41fe89f90fa623ac1398cac826f04dc0808205013e0f9462843f983e6039c4cb803b058607e46d68b7c83e70c9401d40e794ea039c6058a6f03e629d45038f17081e2a8453140e794ea39e4073415d957209dc0ae8b3e83e729d407383f90126298c4b08a6f03e6103e01089d101fa0a442be84f30d1e28ec210865309ea36cc44a872b153a40e21fcc9eb01ce0fe408780e7147613cc2078dd114e5103e01089d105221a3c746890915fe0d84531410f85221d6408740e792f2039c2078ec881cf25e453a8c21140e28ec78b8a7301ce298c5508ff91c95039e14887590dae194401d8021064a2744078805909e6292c50e894b0afa039c7778cb314de1cc44638d4f1c7513ce4da8a7509e6298c1ae851d0fca3c5c293897910963b22293cbe7142614743bf814909e6298c3f282911496287429384d71cf2222c537892512061d6471c477f85221a3c7258a6e89e7147453a80fd052215f47258a6f0efe2b143aa872b0e5a199c51d8a73084213cc5a090388eff392c537829114261a3c3bf8909112622f451d8bf5884213cc3989038958b0a443aa865f0cca199c51d8a6f158a29ca5d6c32507760ffa5cfc03b05223a345d28a6f0d0232325b3c25305c12ade13487c294570cec3af81bf036a15840b88cab16a527e6003810d00f228aa01dc03b136b2744207c02114e9087e2f1869d0ebe15f43f58db31a8a30a43be800f118e10ac487840f054e08cc10f47eb95622a6c2be8d4888a3091413a865d08a110b61a6824506d104ce23e842d203e04ca1afc34116cd0b061078f8a807729d401d835f0581)) (q (ReplayFast.packedGroup 6 0x1b9c13c8a82872714bc4bc40b387521ca43b683250f9a313c22180b3016a0b7c14a829f14aa0e4c18186370e89291e2f7864294771d0c1a7804691ef001c0858f3e91e31f4c63c89529063322410b46fd8b9a36da190c27916d50a6e12b800900ba17ec5e1829b06420a02242c53b0f2102965358e6b0149120630f871906162d82052c0a514d511f62c1859310410cae10185b500410b4e2c1853d18e504ce2c98790814b30840998a6d077e029450082d303a102960998a6d077e29ac5348a6508fa266c326832b13661a4c052831107fe0f440f982cf097228e2167cb9515ca33ca052c76513361b5c19589b31fb626543268693128e286405286fd11ca23c44738adf106222ec16782d1090a0aac1518067147502964cd86d70c9a0cac4d98693014a23c437d40a58eca266c19589b30d26251c50c8831059e0b4415582a30902029447b8adf147707cc3428d1491ef1b5c326869311ca1bea23ec13314da0efc5358fdb065608bc1b2873d17621e4c6e486c908ee16840f9413394d6299419589b314d21a4c3ac88f71402046c481890912162aa456f88bd1336178c32686d710ae390460a8d150c0a351c6dd823b062a111423e8455026523de5348a6b14ca2eec117885713350b4e1958a6d0eda2ea40688bb083a30d2c1ff840114ba23dc0e8876f07362eec59682d2946b29742024a278fa608540024a13909a22324e8c17502ee21da47ac3ff0802080c52e482d8d9211dc2d0432b94d630844168681077633344e889f914160cac53683b304ba2cf43a0834f0c4a00d4091432b877633344e88a0b132a27e44bb8a69105a1a046ef8a010f321e4c3b4876b0ac21cf441083650b26096c0f78a1311ea27a4067892d00ee0cac530482d905a0eec1278bad064a28764f5840693a333341b589d106cd27ae17482e1016601b203bc46d07fe0f9403b87d280db075403649d184b60d3c47a482d93a229b44f589770d861abc41083c90ed61e542c186b9105a287447a834f16b12876620899503de29ac1e487950ac229a46ef8a0104b633c44f48a1387a628e45ff88a915be33cc4cd49eb94da0f2441689ea93a329ac4e886b514d2284c4bb83bb1ab627e2509c25d07763f144ca87510a4e280e7908a3893a329944e88a69077629ac6668a0311ea096c67889e91bbe28043af8e8d07a6240c56f8ce31335280e1dd834f049e0d924fcc3bb13d73c0459288f493cb11ac23b86c493a33084535431d863a1c724e5c203042a027a06ec0dd1aa526d62f782570cb22f3451749af877e03747f249978e3e1c8433886f080db0c1404f401d8ebe1a4c11c88f91ca22cd400e84b1097a01b24bcc3a90e520ffc10a844291bb23742d84973822e3ad40b78eab187915662ac85b88f73173410a82030f7125866748cf481c705d407181a092970ef4664492586921d12482c0b1052923ae1df836a85670acc35782e091b31f14251410f9c060372041c083021d22360418c0e9117020c692487d81062e423dfc0830f7d13ae04184ea8d1b020c346487781062a6242dc083144d212e0418c3483eb020c0fa46d381061b4a3fec08315291fa60418c3681b3020c06c47dd81063afa3ecc0831c4901b6041806c8f9f020c62647c9810635323c4c08315f1119604184648f0b020c3e447398106216a391c0830f9d0e8604183a08db3020c3f4408b8106022a32dc0830fb9187604188768947020c3ec424181060902249c0831861118e0418aa2886737ec5354121898a177a06ec4a308e204841e183c508f60374219822f0ed61da43b6875704b2091c23480c3051e29ac4de89d9133e290c19d80fd06c620d441d884d08c60f441e98de513e5118e041895b145a0e341c5834502e605dc15182ab1fd22a6403384230331118613d8bfa826309ec54141218946118c219876d0eae05ac12c824704a611a414789bd13b20cec090864b0cb2198c1438a43150e12e436b8bfb13e60f4c31c891d1232214c444838b1c360b1c38041218946276402c876d051e10cc12989bd067628b406e8a6b04b2091c23480c308c605ac23d822f0eae1ce430e8493091e12243cc87af150e04844f98057130211841b181311069118607080fd08c104c604183d31082213456f838d0716343425b863919c6151c15586d1150621f413287fd02620dca090c1210caf226c4c0416b894205aa2aec6d10c71156e10a87d28947095c21944638ed61e047358dca88c32f7c4cf443388c201643b6828f01ba1dac3ab873916be380c5358dcb08e228b44ad8a870c4a187c598847b180a106c244848f0866192c36b84631d121e644cf83c301fa26f425189f307a63c2c041833b107e214c1b1838d07160d1411b817702ea32f2251ca6b01fa1b5c521895b145a01643ab81211302148c25189150f3a0f447ca44a381060cec41b8a9b06c635fc5ec823704621cc42688a9905561a1c40e44639e2e290c3b6828f0ed61d5c39d87850942118c4f981210a7a3e5428983e70b71118e25c86d706760f4c31c891d1232214c44487011c360c441748bed1379118639e87751bf22c2c73589d887630efc67841218d461cf45f940dd8ed21dac662873b0e72048430e8623175e1af43c382570026141c1d880dc82431da43b58cc50e761ce423086250d7a1e243c380130016141c1d88c0901bb04840cb80dc88c3) (q (ReplayFast.packedGroup 6 0x26045358523038606f44de8a55051e09ec10889d90eca0c1c07080f3133e0f2c61d8f8f15150c1e4ec8349060e22f44848e8d15162fec1df81dc860f10843298693199e32d411788930762242457242ff907a20ec44b8a9d19690846535833b047210cc3eb872a837b1bcc13d8981064a084432c8a4314fa0bfc3e98dd915aa0e0c4ec87410e860abc12882951576009c01281bd05c60ba41e18a8b1c2a3eb41838649174a1434484850506c106f617f87d315aa0abc192827b04a20a5401280270de6084432c8a7d1bb227641c187431486295414789810d020ddc54589e517a206f416c8fad127e1ba45d2800b121225bc1b0ca6b0a460d820dec68105be19dc54b800b121212544b78893117a06f453584331f062fd21bbc27b1bb20ca61e1832780ae29ba17fc6f30422290c32c832504f626040488855055e0e041be8bfb11aa0c9c12185f7194602d405880b9045a1bb4324850f0a22143419482d905fe0ddc6cd87810f160e542af43778d8a16ec24a85d686531bcc54682e9133e0f0c1f88a8b1c2a3c84010422594fa1bcc5458e150c0e22fc54b4211864a09ec1bb41c384f62a1c32e81c306520dda0e1ca870cba09ec0e183491e6611e47cc41c3937a2a1c32e827b009226044ad8a2d13b201640e18a5506660a3c5218a67053a0a5c7868b0d0676013403083d1014208bc26b8bfb04223a5c46a852514fa0894466895108de10f436883ed06c6038475a43ed8eca20d441e884d15be21bc5d087a505460aac3428bf9083e1162108c5290cba09ec19985cd14c62fec5338f0d161a0fbc46a838111e223344d885110041070e4ec8059150e197413d898112b629ac2198a5506660a3c5218a67053a0a5c7868b0d0676148c1c0804d045e01841e8812d06c6028441a883d0eca213456f8bcf071a0e2c0ab81c305460aac39188e30b621e720d8c08f14c102de108805f018205bc05b81b10bbd0e5e0bb81730f110a4e1a48ae682db017c108816c82c30174784415f898e19a209fc7591dc104ee19d8f22816f327c2ef409b842614dc0b74049809202dc04d8293027605843a940b7809204fc2998b3f17c90126521809b045e02dc78b8bc9027e3a9c59f813b169a0a3c55c816d02ce1474299853101c200cc516895b14d6310c73882af11aa3e544ec899f11e2034c79c83d107ce016419d8571014201242d583630eca14fc41a883d109a2b7c44b838d0f4a13d40b986dd0dbe10743c4415d88ea11cc23485a5205104ee04d828500be1f4c1c1409b827605741cb816d16fe057c0b380e10a3a0fb41398265013602dc75388f10a6614c45ee828f0e8e249c5438e7307a233cc36b8651133e245448c85711536220c7ce415f82ba04ec1cb816702da0fb4139815f000a02dc1998405053e1f4c1ef864b0cc6199c07089271486310c739828f133e29f44ec85310bc6108419d8bef168e224c11c8909137a390c1e18a8a82770fb413b815f02750fb60af815d000a29c452e83ed17c504ee09d837b177a027a0aec5c102b9057e0af848d04ee026c55c813f17ee23c2246c725052a0e5e02f87d3013619e2144c5cd150d057e0af851d016e3c5c298839707a21f4c1ef83f307e2017c1478295053e09cc1bd874d1ce631543a3899f01c2249c3b2857105122a2c4908c2707bb24546ab428994863c5c3d78a870cd212e436b8289160e23542d58f38872f026c5ee4289806a00b44a684c9091a122c5c9409b8e820a2404d8295053e0574132837906ea10141fe816d02ce1d3410f83970cc60f7431249279d6629aa1eec3dd0a6124862be8cb287bb1e342dd439781c21d341a98351069202dc3a383dd13b20a3c53e8eb314d639c44cf89210b762a1c1e1839692431ebc5218a8b17e22e6c4be43dd94e619a210fc0351271026e52e81ff051204ec0b380e113fa26e41458741016e026c08a810d006a188c3a383490a3a26e41458265064a0ccc1a880b707ba275c4e1892b13a6268c4e789870c9a087c4ed8afd13b10f764dc8265064a0ccc19b83dd164629a44ce8a7b04720d8c41e88970a6223465f78a4087bb0e5c2998a7c872f02dc36b8351066e3aa42f188cf118e20fc45d8ae9124e26a44d389b30eca0d1c43f836309a227dc4458396813726e41458265064a0ccc1a9835506921d0405b893911a2005c452862300b21b5c459809b1d510a261ee828913710f760ae805d07ba14cc15740b784f602dc5288acd052a017402f82af1241294605b8a5100be0a4c533892095cb3a345454acb93b20a3c5458e1511f1294613d8bcb14a2083c047874306aa0d4c09f81670066331c239804894a31f4c09f8a5094e30a540ae805f14e10fa628483e9017205ba100c2110402027a523c4db082d18ae132864b0da218ac5234ac5877e2c947d788b71f02044c4754aa38582110a1cdc18d07352a86191865d04f20a5a54cc96b12c6406c7dc4a95874e370a2e0c31f157102ae05585c094eb043c6a949af8f5e26ba506c7590eca260c5068a75074e2c9253acf8717762832055c0ab0b7d29ce2e68213080929be2508005144e080c52e83fe94c70ccc53185cd07fd298e2e68a2694bf0eec6ee47ff865a1ffc16f809101320c141ff83fd042e173252dc9c111a6262204ec7b50139295e2e68b0e94ab09ec45a4a4f81821c8424c808094970854101809f0c6f) (ReplayFast.packedGroup 6 0xd441a982af051e3c34609864b1486148c0d387d3070603d41bb8e970cc60a543128a87009a009c012821b058606546e58327078a1e3420281d3042e06442d9855e832b1a04096828f15162a5c48787df02ae079c1fe83cf036e07640ca846b08ee1b2a10dc12b06aa0d4c1578c13003a00444ec803b14d60124219833706a20a3c78689811486148c32581a70fa603d41bb87411d2e18943408295004a009c02685fd070604b400c805912b628b44de86bf15161d7c1bc8ce70efa30a448689030e62134c5e78aa90f7a055c7d6821b03ce18bc1fe86d105b20c3a1bcc56f0afa267c10683c1037d0dde521864b14fa19a42f18421044a26f447d8a8b028a15bc2be8a6305a70f044cf422584722d1a0d3c2af066e0ddc2de8a7d045e2a7a07ac561130229ac2198a430a463c5c1aa8353055e304c786801906a20a3c19b874112b628b41c1812d01ea2a2c3af81451d2e198c14a8625009a1a04673877d1852243c48484d109a61f7c449815709ea079c20e840507fa069c4de8ffb046219ac43b41a78d820f046f08c72828b1d7c521864b12b628b453e86690bc633ac21086f30e6e36cc5a384d109a61a2434d808281eb0e0c78b87430f1e074c07a853d05a616e428940f58b9e172478b851280770044095801d0092260401d8a8b01ea0e0c0d388f106aa0d4c1578145182608943c7859b042e14ea0d3c98101ea276454580a109c626044ad8a2d14860de453e85e30c9e22d41be828f066e0abc42a85bd006e26f411782250ac21e3c4ba81a703ce19ac0788363168e057c41e841f07aa0f5c3ed8a790f110de61be837786aa0abc74b85bc86c308542508404867b1ebc19e40f5951627644ad8a2d07a21f4c1ef80a1051e03d408487af167631c4521899f078626f40af8a7d067b198c35889b10e41057e078833b0bc608e432783630046284c41a410980ae2a1a07ac3df051e1f4c5378215094214ec1e283c3133e26f407880e5052a0a7407a8a87027629f40878619090903d6263815e81cb14ec05c815e807700444ec812b003a012407289bd01ea0f443e983df051e0cec19e803b042a022c084815f8a52177a084c9b101722c740af408b8eb20f7c14783d10eea0fc42e68a871a0a247448a885315620e2c3bc82a10d022d9c70a403b937a1dd40458577133e0f0459c820b00e616ec0df81090cf62004121803a811726f442a80a101150cf61ef89bd0fa6215405083d10ac2022e147833b0eb20abc3ba805912b62d4c481884d15be1e841c587ad0f3a19b40458bfb10563a143b940f581ca26f44ec8981070604b41be8743055e094414a804d004e00ac11285050a3a03d43ba828b133e0f0459c85990b12346c75085ba851703c414540f58b1e173c20240e581ca03d453e40bb8b9a02ea0e5cf47023502ee33184c70e3e1c8433880ba81eb0b0c3ba8bfb09ae22d474b828f052e0a543318a870d2e2a5c4818adf1a0a0e0c7ca837d028a009c21a85bd0e82027c31285071ff619dc338830e81cb276427180591302256c51685e30d3a22d4147833b0ebe0d8445c88c3117a2134197883f121235d43be80f101ea03942a1833d1036202c2d482a703950d864ec8ff514850c1e2e68857150d00467cb8010857b2a2c1df8a6e80230d240958049052a00441b4810b19a2009c5fd8122802304ac00e80490012004414a804d07620a5c1a48981116a37641c0806107ca04b405c8a5f16560fc41de899f06c232a415e8369060e135c0914361937a290c54587590c960d2453e8669042229ac1d28d9d01c20c1c05d871d0d9a125424885010a3a0a2c29443078bf22e0c3a2428b83de200c72142118a462712095c12b148506f651b83b0825700740248a5d07ce04ac4ec8b9d06660c944de8a5d051606f43a08743055e0de45438f170a2e146c2da84b90a7a33fc5d78a7c837b0f9c64c412b94ba0f9c1a48c9882171a846ce401d83861bcc13d8049130206f44de8a43060e007453e86c70422042c5fd84d7025625d4364849112de0894280838106fa23c428683e50dda19242fb8419006616f2095c10b14aa09ec3b4867311da249419b82af0256089401b8f24825729f44ec82390255089615788ff00663e6a085c27b14ba0f9c5ce401d8092070c0de8a5504f60c1c53e8211044a00741a48ad51b3a0ec41f2811f02161dcc26b85f7045a2f6c33e82bc803b06f44de830714aa26041b08a8b051e276453e823906761a4c00e436194fa276411c836115aa1cf41bb879100ae12821bbca7d13b208e452a828f067604aa112c049060e29f410881c3037a26f452a827b130208bc1ca8dd915aa2f5419b874306aa0abc59980330a0e04ae1478a7d0d2604ac545801d803a3a2a095c56109c61dd41bb853b034e20f40f7812a803b2b7c426828f13b229f402c86530d26256c5458225178e3c7c3d687a1062a03c400e4395845e01241838a7d0422070c0de89bd04f626047cb836194aa0a3c3e980a107a229f4329869313b2016419d822506ee0d8441a437793b20cec1b1805701e232bc53743618eca213456f838b071a1eb43d0879d0f3e0a8415581710da216ac2a386e11fd21da42fa867e844b29f44ec828f06760164379895b145a2a2c1128ba51596179c48180f501ca213456f87c50f5a1e84251430784f62a0432c84610fa63a5c74a42118092)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x240c4848adf025e22f46868c570f3a18342d686df0dba128c3c484290f8900e61a488f1021629ac2b787ed12062b7c01c88d51f2a0f4462b85ab1e2e3ce201cc56f0fda243445889091126240c56f8aa9109a14843b280a112b628b402d8d3b0072192c0708f7d184e2af482387350e6211fc3d68dff0c5d00ee012834907be0e9c56081dc80732424449890f102a148461d899f01e607bc01c4025809200740958011007629ac4c08025010a198c05d80df1f2a23c43a08bae81bf198c81b8f948177260401d80851e2e290c3318a6b04e60f9c1ba837b0fa602ec81b852511aa136c0728a8b0a3616ac2ac9023062e037a072c7af021e03744e38974810b2764132895b145a29f40a2808515161ebc1e283c3075a267c4de828f01e208e43b28c59106a04bc52180f10472316441d8a9d107a1f6c41a884d0676178c3278ff500460894345848313a20e3c1c682cb07a23a640cf40858bc629ac13b826514863c5c08480e501ea0212084c5cd139610141bd810882af17344e58404828b276453e8a6b04e609dc1328a6301162a2c2f18a6b148603d44de80e5133e07ec33d83fd07a21f4c1ef807314560a3a072ca430a4a3c5c02c80f10aee07bc73b8e43074a16ac481890f121a146c55487df116204b46708157089a1712045c7af18e10096024801d0256004401d827304ee0994543808b15160094024832913010096132827704e600ec0458a8b150e29ac4ec8981137a009406ac0571301009613b8a6f094214ec01289cb078a0eb41ba87d3133e0a3c078813b01ca29f408787911b9613643a286110c2a0a7a045ca8713021dd404583df1492267c06a83a9137a290c3ac86970ef2240c53586511e2e3c841d2852919363ae206ac3fd07fe16ec4e5408b950e276402c8981051e0cec06a899f028a240c02b89cb14863c5c0454145950e1d643bc811b1c861d6c737856b0d0226f45218a2d0e72227c543805314fa1d6436b8a6b0ca2051446788c910a6245c3d08f9e828b3c5c31785e1094a23540a181098a522baa06aca8700a629f43ac81fb14863c5c04589030ef2046c34089bd04a60352045ca870ca21dd45358adf1d7234142d58405074a16ec294851280a73ab4746403b93b209dc132898100762a2c0298a870212272c04582d501f2256c516850b028a267c1e089bd03561a5c3ac86d701f2072c09d811b07aa0f5c47c89031212242c11b823115be224c4448d1502be15e40c8861d0f1221dc42f83151afe10bc32886fa832317a46a3415f9b723d5c2a041458eb21b5c07c805912423bbc46387311f5618ba045c3fd144e0f441ef828f0676072c04589bc824b16ac724405380762a2c4c089d901f21d6402985cd0a4215bc0a2803b1516014c2e6856f130214843ac89d901f2138c13b8c270fda04fc267890f121208bc7ca8815112604944cf81fb14920ff414783c1137a057c69d8fad1e2e14f428b41258ade148407c84e3032e07bc81181250b5600e402d8f17093623c2029c03b151626044ec80f909c609dc02985210ade064420281e703f61fb4659813f133e04944878909115608bc7ca88151126411c01c84ad051a265a0c8c56f0eb205161e8837b1e2e309c65983dc80a71d6407c8a63139610143e983df0176131c1478a7d14860cec2f185230c9e108402982250afa021616989bc80a729f452184210c9e0cec0a28ebb1b6500ee27189d904ee260401d87af00a626f40c880850049064607c87af0f9a0a3c02989bd02be2cec4cf84e304ee02145798405017a027c0e9819114fa1ac42408e9706aa06c20c8c5710472316441e88971eb1057e19d864b0cc6290c044ca7d0bc6108411240858f5e1f341478b3b133e256c51683d10fa60284521815f14fa198c06e86b115e639b42458b611c1d014e1e18c4f0d7221cc3e989eb017a0a0a01dc98104ee2a1c029828f07be00ea029ca87130209dc02983d10075014e54386d713b20cec4c080f909c6016413b826512b628b40d38a7d021e290c2918651010a0f9c1ba837b0fa602840448a6f078a0f0c4cf89bd00a608bc11b823110fa214444988c90c5e1784398874509e2137420d849c81133c5c29e85170a3215542dc4085950e00ee02b802589420d8404484048023290c0958049003a004401d8a6b13b210cc012837d0fa626040c883d107be0a3c0ca81a714fa086c4de80a1010a014a10dc253120a0762029ca8713b20cec4ad8a2d00ae0d8c5378835107a0f14426899f111a01a421180530f95021600e812b0022276401d8a6b009210cc012837d130206440ca8a870ca2148c1e883df051e069c53e86d70eca0cec3e980a100b20db44ad8a2d045e0a5405a80b1017207644de82370462015c53784a1078a267c4468851109e224c48a87a50b56176c04285610e6236fa042c8c9110218bc26884d30f8a1dfc4508085098107661e182be834f2a1c4ec813b065226f20cac3df051e0cec3e9833d0f5e29f452185e30c9e108411289bd168e21cc1e186b9045e27aa0c8c9d907be0a3c19d87d307a22a2c52185230322065453e85e30c9e10845a3822f052e0ddc2b08144832b198c05d8297045e3c120c8ca8b0eca2a1c0e58cf30f6e26f448a8a7d156224841298779133e1a0454640f58c9e3f4a012c01100762764024843314d604ac00e89810e820cdc39e874306aa) (ReplayFast.packedGroup 6 0x28fc129829f0056287a1c4c56f0eed0e0e21087590d1e38d43bb8731208624221c0c32d01090df61d4808486f70dec5858be686f7274c4e48be70a5e1ed44eb87590d1e00344e787e513ae27241bcce1b11ca135c71c43778d021a4c6f8808485ef2ea4147426d8f821f220dec4130c4502b6347875f0bc6193405688051206242c5548adf11121b5c3a3879d1a5e3ec41eb80e4837714bc279415f8a5e057a056c64d0bc61a3c3af86d71fa6072c548823f00a636ec49582f707a60f5c11980ad01ef06f41364003866e1bcc1de8ef312962cb420c88b3082a11d40dd800311be03dc32f89ee81ef1d7c3478ef3081221642f1864d0dae1d1c07b8a970396240c4858dbb00a60bdc1eb8adf1a8e0c3c3f940f78ebe02147b88ddd01c2282c4978da513ce36842b784e50c7234e448a4003877a3bcc596894b08d211d445986f30f56000c5d887990e7a2962001c95911a61eac4cd83bd12ba1d941e881bb19c624644418cb704d2222448a88bb15361d2c2f1894b165a3bcc204885906ba15842cd8fdb068e2f9c6b8889d0a4203dc70d8ced0d26000a0ddc3bd1de62cb44a584690a5e083447a8e071336101c1e88311064a2974749807f03b6237c2ca81ba866f267c19b833d8a5e07ca19bc389067a0ddc4d08999133e0de419b8d6d0ebe20144818aa906f60f441e989890692037a1bdc1cb14ed0cde596833686f326644ca800d13210dde4cf89990f563ebc1df899b066e02941bb87990f261cf47d286d716b20d942c98085045e264434989aa86ef1eac0f986810f56266c1df89990de60ddc5d8873d0dae0d9411789ab13210dde7d783bf066e12543c385a1201e1eac1df8dc917622b141928a21189e050402281d51912264c10b8582867b267c19e899886eb1a04349879306a70f0c042433d867a26841a983558a4e2d221a9c7ab17ce015c4b1433d867a261a1a1c5e30842109c369433d867a194c4c8433d8d1e2a5c48488bd067a02145748a0713120e144b18093132a1cac4c8433d864a0b0c3478a971216222448488bd12062b7c426875f067601644c689230f4234bc07286d10dae1b54503865f13122bc41e984b7070a0e342a38963012605844ca88b7018605e4405880d13ee1e142138dd2866f2b8c7c08add116d0ca63e687ab00090c9e345869f0e710c5e2a285430b7d0c3e2d68e16860f158c27642f989da0b6626984d110ed0b5617c8f6e8387070c4f942d38fca2a2a165c765071a0d144e840bf817e132a15fc315174d0af636b843f10ca218c15e8b950df602b4259872307b61f6215ec6870d32115470b861c855f0014148c35d050b08a44c042838a4a260213bc279052909ce1f583fc849b00144f9422b8472183a113c4bd0e0507ee3b78357073907864758367069e3dfa0eec5c10455074e2bb8b50837b209c25141b18be60d5c3a241ab8bde188c31286550d95039637d80e50df1067e1a18f6a82bf08342034145821e0932095c5cd08020ffc101847881cb02b43fe40df95aa3f3c1be40bb8a52389a055c5ad0ec6350c6aa80ab012a07d2042c9bd028a057c07280df137602144df812b017605244d6819f035640044d941ab801a366411381a797760a3a0cfc145130a35b47798f78832307842dc415f82be26cc0c88c87028906464de815f1366039406f89bb010a26fc09580bb130a15dc0f789ad17fe22a456f8a07010a26fc07289bd0eb2037c4dd8f171fa234520afc085137e1d64095856f0ef624344588145135a039406f89bb010a26fc09580bb001a364c6b389b6828b039406f89bb0256015c05d40e5937a3dec4d68085137e04ac4de8145136e003407241459cd626f2072caff136502163ba80e5137a04ac05d8145136e02144d183bf02be26144cd8faf1ee206444d989ad032b0efc7a48895153a33b4581822f0d0238220c8cae3023e22920afc0851346065c1df8faf1de6369a042c9bd0eea039404280ba828b380c4de412f821e0efc76683b0825736a44de410b894e36d424a882c8213161c3b584d90f5102ee05d896481cb40144df40df8f6a26f205dc0df137a02ec33289b70cce37d432580e501eb14bc5f340e593761b5c3a389ad097214cc5a489bf0d1e00343ac89b31c8e370205dc9bd0176401474840bb937a02ec4df80e501ea2b444d940f581ea0a444dd40f5801a26b2072c9b71cf226f206fcaef137902ee4de85390a5e1d52042cc210ea226ec44d8526807714dc412403980d2019c1a0888c804b2b8c5968a370d420daa00ec3d107a618a41fe40118dba0aac301887a800b0074095801104ee009401c89cb007608bc1278285050e095c12a8a7d057a0c1c42b8405000a2a1c3e983bd098e293a01dc011007200941a4827304ca0074024898107622a2c01d828f010a301c5318a7d00a62a1a042c3b115160d2447880a10eb2042c535874712b628b41dd83bd137a267c079857d16aa240c487890b109a2b7c40a81e91486148c7778d850a161cd4398841d0f5a1c8c3c4868d103d016e34e8b03148500e6012835d003a01244c0803b051e1d9401c8a8b07960efc0de81ef15b22b0453583d10ae2260453585210286137c3a38e830b5614f428a403980760a3c3b28025069223c4050801d0e8e00441398265009226044ad8a2d007208bc1278257146e26f453e80c315822d5c2f1869d07a2)) (q (ReplayFast.packedGroup 6 0x2264449883f12120b6462c403f802e0cec2ac814902a2290401f8a890a4e139a01fc5590292005c0a880f909da266c2a18a7a802f15644ce80170a5e00fc520828f0676057c2938b4909ce2a220afc08516460f040af45438bc610843278224802f156407c835d029214842af828f1d5e25645208a890ade25f47828909045e224c6c68be9083629ec3328c1b134a1d042f98953066240dc2a180168abf0d7449b8eae8ab3186c1ee45399ee623aa0a5cb4b02960eac14783c5151225fc02489f1088a275c0cb85390ab214ba29cc14b07560a3c1e28a89088a275c1e0808512fe01244f88339032e290427385590a71139e3af805916121d5453d8c650c96197c11c84210bc60dfc11284e709d235120a5c97f01ea052c76f8be682971d6422289d71696052c4bf804913e20ce410381970ade1564147855f0ef6243c2998e79107e29ec78f80e1094a0b0452e844307f9157e01f80851646244c4a28017088604340b0874d058115662b78759067225fc02c8a2912ae0f4c4be8903121221044268adf112639e41c683d50f423d5453d87fb15ae08742aa8be9148115560768ca082fb39e453d414b800e1554703855912fe052c1038101064a05f452e45598aaa250c1ae8eae8aab0d7476f852f0aaa25fc2a18eaf07e63ffa2aac207020214cc7c845438ade1fb4484889312062b7c1ae80f90a42362409f8eaf045e2b347ff81431e2e0f446ab4445877a33245968ef3002d05465438edf0a5e05444eb90210889143e6ef8084888b25fc079852f0a423b7c2b78cf709ea1c9c398841b14822fbc53d866504ae396c31383d904ca1a043f58e4f118e113c222863082a325fc0798a870a5e3b7c7218909112629040a88bef14f50a2e543850f0aaa150c484889302a20a2c53d455597ce2a1a05cc0b901090b6616c8601164d150e7218ede8a1f03d4543428b97e229020a8c50f150e03f41ae857d1cf225fc7358b650a5e29042778cb320463abc0f784cf115616ac50385c51e2e054428d812d0515143e2768a88865f0c94721839285b3224c484888f046a08f402c875f06762c9c19786890d360b62078c4ed14f62a1c3d58895153a226441f80f1070a27c43e6899b051e290462c8b03045e08e4340808516460f0c62789eb125913b67018a8687eb043c1fa44e59e922902260cc3f196d0ade2fc8271056e08b2252c09903fe2a4a24ec52d09ae389c56389ff082507760ee8bc0893708d411e8cc085bf0b7c042448d8ec235ba241c21309031bf4042447f976e021223ccd7112e201dc3a78479077e118423f8fa1021511fe03b896912d60f4c230897f0e9e192c13f83bf0f261a0425c82cf133511e613f83bf0f262ec423088330f4e1c4c1ff840703aa0344418410b962e042c6da84a704b61b0c16b87f50b4109fe4c0847f12fe043c4bd827f010a1a4c230807712d21db44b583d308f111fe610898088f31eac4cd864d19ca0b3a13fcc830d860c9413f8be1130109fe64186c307861db43b484610f0609fc24b8c971566024404c8305042e100a196c6c307861ebc1968c9311f50f261e4808480ef2604600897f08c21eac5a48e030652266c4bd86d712e212e4295897700ea1a043498375010a320c1e1832500ed11be465808488c30d544c044558b661762113c315044d11363318e0e844b0cec11244298d021a5c312825d84ba021220ccd3701090fde35a808485e31c0c17886f883ef0e8440c81f687370f8c1cd43f18a62084c1f7c4d712e50fb649980dd1e060ec21f3c28f152a2e121eecc2114d10ea61e883d307fe0ea414743958b06164c438424b849602121c7c0150016004c20a4253877e356c5928c431d8e0daa098ca390ade291205cc10f163d02a61298084814f132c4d880910172028e110828081433da42b7875901421dec4818909121a213456f889301520dec053896307820eac042801b12e20164686833b0d2e22c42b78759123e003428f84b9095625ec66a80ab16ea04c40518968835b0cfc4bd40a18142259c054c971001a25ec27182570cca1984735897102a625fc1dd83f7010a0a7c34b84ab143e00ac1ec40a189c6029c0508962814f15bc27187590e1a1dec4848893014e25ec5f48970814f15bc3ac877b12162224484889309c61c3433286611c9625c44bf851d097204fc27a822f0836189c1ec86811b89028602c875912ee15bc48f8197035a19943308e4b12e225fc28e84b9072a392425587770b5616bc2d6838f150a240c484890b121a0214286884d15be224c44488b116e604c466a8b7b12d2028c14780a10dfe02a418981f48143079c0cb86d10db62a0c0fa82790142110c5c5809e814701644b6891f07a634bc1a287b103ea1f0c05180a7046e03fc2b641ad92f606b44a187b512fe0cfe0068970835b25ec610897f12e20034254897682bb0b0c1dd8ccd035a14bc19f8ae31efe2b8c271836b1f8a057219fc3bb199a168c4a58d2907b906b619f8aff035a168c2e78750835b0eec666820d129606b41b5825b07b9057608f84fd02b90f7623484730b3d0cfe1dd8325080d04c6098827b067e2dc21ebc37b13b10f561a083d317410dee1bd89d70cce0dec5e289d68797324404243b1821e2aba1bdc6eb00ae259c2998e4b06f50e76230827b0ded0e56340869718d602120a6c523029a36321c7c665064a) (ReplayFast.packedGroup 6 0x10561a1834f0b1d0d0e19e800304ba290449e8a0f008e1d3c32580b902ba02942908149029618c42de80e10d8604c43ac868f13ce34e46d08d8f0e4e134445588e7122a109c4f180951b2a312c687848d06220ea212ec0471549000e023874f017205240a5863102ba02942de80e1067a069c363873d04b62fa40018895013a0e042b68a9d16060ffc340867a84b715842b787950d85000e0d38bbb051e011c05c85fd067a05740528017154e000a05cc047154a1ae40ae8047014a02e451e833d0b7a052c3188eed0ae229ec0f78bff11522b7c3a78d9914fe197c67983d10b3d02e619e814902ba011c3a8874f014a052c31885bd04ba19842b180b90bb624a42d18743069e1b0c00b828f02b21d7c57d85ab1d3a34520d6c94b1b45011e0ae8047029606b42fc89e8835b1eac3da8017035a011c19e835d0d8227d452d825b0d9a0a3c6cc89e284b70cf412e89ed001a278a0d6c25b02ba011c19e896912ee1eac0a889830692158c0d6425b8f56011c2de810304b627d466c85a284b7011c2de81131ab2040c0ae833d0296158c0a8863106861aa2023c15d067a011c20a828f04b6176c3668631049e1ed43d58017082e2c9435488df06870d0c459441792ee06b44c1441589d6011c2de815d02961ed43d58631002e24bc36286a9164a237c20a8417116e2d544818adf0a661b2664d84b68d8b052c318815d11ae25dc4c1834f0eb21b1c2b1822f12f636f44b844eb808e16f40ae833d022625dc3d580a11305011e2758047049e1b3414781510d920cf436285210b7a13ac023800901c21eac369856f0ebe1a3c00686cb1b4234e4507893d0e4e134421388ab122a0f4c6ca80951a5e388a369c56b154e3dd2365c75f0d1e279a364c36d09d6011c36286c9049e00242de833d1dda3b740a587ab162e29fc1478d9914791b2612786c70b7a00d412783d902921b22362c5bd09d6011c127803502920db40ae86c514ca158c1ec86c98e82188c3a68f1714751b160ae85bd09d6011c08c8995067a17f43da83dd1dae0ecc501456b8f562912275c34f0707069c36341518f6a005a023c14906da16f40ae833d024605443188a0b0826105420b85211da61eac46f856f008e1d342b5889d070622ca1a1c00d11390be621583428493344c3078beb0c161a4427585e705f105760ae87ab15fd057636482490d8a057436546cd8696096c1b246c98d92057436387430d9714ac58946c9869a1b1e0a583648d8b093c1248a468d87260c68f8f748d83052c2fc46bf8ed2050235cc50f051d0fd624884950a0105660ac8dae810b0fd4042432d865a02121d4c3a9010905760ae808482c30584042421b84360212161c2c3201d02de16180b683570b0c0d541d983b2021235acc9301090c7618e80848d5f3d6c042439387260212356c97901090ace15980848d5327e404240b38166021233fcfa7010919f63ff80848cf727ac04240e781ce021233ccf010109064e0c9808486330c640424667968a0212324cbad0109188631080848c633334042461b94660212068c2c301a105060a080848c33294c04246158e520212308cf770109180e5dc80848c03348404245f99bba02122fac6ad010917762ee80848bd32b3c04245db9dce02122e0cc7b010907060e080848b7b342c04245b59c3e02122d4c8790109053e161814e8b4738fc042459f989e02122c7cb590109161e70980848af324b4042456d9b6e02122b5cb010109158e59e80848abf2c540424559943602122a1c8fb010914e665c808489db278404244e798ba0212272cbe1010911164098084879f2d3c04243cd964202121e3c2c3165d01ce039808480e301c4042431b86360212040c2c301010f0e16186ca85bb0b7404243c18d5e02121ddc2c30d990b5e16b808480f301e404242b1856202121dbc3cd01090c96192808480ff0b0c03f42bb85860aea173c2e701090b8e171808485cb0b94042407b80f602121dac6c30109098e161826285c30b8404242e985d202121d7c2c3079d0cbe354808485b71ae404242d98d7e0212145c2db0109097e1db808484b70ebc042425184a20212121c243010909261248084849f096c04241f384be02120d3c24f010906561e0808482fb0ed40424151878e02120a5c3bb010903e619e8a8681e3095c47e403f8a62176200bca870ab2005c4bf814b133a0a2c4eb803f15120efc7d78b2516c614e201fc33d01e21dd42ac801712fe052c4ce828b13ae2834520851f007e05f2078c01715de25fa01fc4210afa0a2c4eb864f007e13d40708d451fa900fe44a8893153a24246768b55045e069a00bc5590292005c4eb8445133a054401f8e6b14f500fe00b89d70ab20524222899d02a207cc01f8a890bfa005c4eb8559029211144ce8151133629047a48895153a33b4581822f0d0231940428b23175a0eec50e403f802e275c2ac8149088a26740a8899b03e6065452040178ab2005c16c8a7b007e03e454480f109c903e616c8a7b007e156400b80f911a2005c16c8a7b204200fa16cc5590292005c0a88e6a807f00fc1478559002e290429180f908420b64544857d09ea22544498a9d12120e1419789f1010a3fdc52a42d981f203c45fe84a6807f15640a4801702a2290429180f906ba28a44ab803f010a39ac53d842102be2a241e18a6f1d5d057e3af857d09ea))) (q (q (ReplayFast.packedGroup 6 0x93e2c4814c82570e9c09541e1849e0efc0f08027005a0f341928bd305bd0ab624286bd0d5611e20b5c58d176903d61c5838d055a05dc07a403f8b6600fa044c53501121dac2c18bb102d613c217fc2ff107a20ec44b8a9d057a1832100c6e70e3105ae29885350112084c1ef415d854e0aac43b414184ea08b206ec2010a622a4a044c535184202243258d7706661c8452184c510e211c4608815d0c9e05ac53e408981ba0504044814c85ef01443e542718426101a0a0c5350b2a0f146b140898a6a0374353876910720f5c0ae8c2114d603f40a0800513e60ccc60883391486148c2308213080e0d4c044816b8d4e11b42f8844c828314d406e86a705ee14d406e86a70ed220e41eb833b02ba308453580fd0f2205042b0827102d629f2138c33b01fa17c427f827106c513fe1178b5e84e320f444b84f50836198c5d5416b847209c452140dd8a6a30846bb88710b2605ac74480dd0a860eb41df814d14fa0a3c1eb8239067613fc10981211486147429b8a6b01fa09c227fc16b077e13c623084eb984203ac11444a98bca1a2c303447d8a7611f21cbc38b071a0a8c1cb449385560b2a23cc53b0a6e40a218fc31f07f900a63a0802918f9119602c8749138110a6373874104f21974321411d823a053212dc75f10a224241c5838d0efa0a8c0bb817304b50af639885ff09e109c62108363168e20f439888971291092e6aa88dc83e7290c085c56f021504a654380939842024c00b40f588ca20aa049cc2303e6024c15e837b00b203d409487590d1e0e24481890912162aa456f88bd11122bbc2f1864d0dae2ba47d88d1519c62e5437d85af05aa12fc3fe412981ea024c0f9824b1462257c07a809303e60af41bd805915de178c32686d70a661d4c6fa8a450a3e12e4210807520661a0434186910252013402e845d11be219c434821915be2a6c45d830f1afe065637a887682530c94024805909c604a4128829504ca0c0c75482e1118e18fc54d8bf082530c9402488df04861114181827105c22ae4549819502510c061808296841308240a642bd857a03d2169c2c50b5e182215ec0030d260b4c3ac838912162224481800d16fe1d4c325865f127a283c56f8aa90e8e178c60b8c1519c60b5415e89e285a7000c125c6930a66291425c895505a507ce29980f50fca024c23c8f1708fe10a436b90330e8e15bc3ac851f095612e434086970d2a2c1c00185ab0b5a0dec2898aab192a1cfc267873b09ba07cc4a789ed06721d1c3ac8d83184e23cc21180ed092507ce2b78d830836189412581f3114d11fe610801688f32d2473c8a7e8127024c81684559dae2f9a17dc32502230d4c20340938a66024a056c1cf01c9024e07a8be7012602b41478e791d6e044402489e9128e30843ac8a6507663a34481890912162aa456f88bd11121f9436b864d0bc634545748a8f0b5e0392088c37b074e38da056c0931d6e02b41bd80031c6e01243f283bd13d21b5c0a686390aee2ddc7db40ad81263adc1ae87e5015a39e4532409398421d6400b80930e8e1b5c08887ed12062b7c3cd85ab05f510a673c8a3c822315842bb814d02223a7a20cc111029910560ca814c881f043c20c43df8b0611521bcc59102990836106814c869719fc1a543518d2e3c820a6c14d133d05762508484825717340ae812a866f044c59b432986120a02177c2a105c105360a6833c83d70c941c9414d829a30844ce8337131626640f589a10f5607743b6832913360dd478b8c21133a264425c89990dae3f1c03a899483d726440a68c21133a0cdc4c589990d1e07ac4c48a0707be0d4406f88c51c3507ae4c8814d133230844ce800d132a1a3c3ac81eb12c637ac1bc809283d70db40a68c21133a26444cc800d132a0524254414d83d6053470189a083d714bc735414da0262654610899d081e248c271856f0fda39e44c889031212242c486896309722b7c4358893111222c45ff8d9503d60bbc54283d9087a106c0a642ef89721d6436b86510956338c380869705de1ff2207c66504ae30844ce8415131201243a7840f12c5105612b837b070a39e44b143c9822a09f42828eb51dc60ba21a5c2db07921e4c3b48c21065a11c21a1cc2118e1092e125847e84cf099c3f7433f898a1aca19ac5290b02208a14ec17910121b6212ec339012d096e391868c835b13fc311415f84721a7444c8895107e2a743998f1e82bb110c10a833482b326441de894b1de63e22092c3090809042e28f8f368147028c14e410381fa057a063c0c70ff103ae6108004813b198c674404789a603ac2774003808e2f9c08185bd029618c4001892f02ba011c05280e1067a258c08588d7069e1b1c117897117de225454e8ced013a11e44bf800d1305042e2de814b0c62000c497810302ba011c052833d049e00b45dd867d12fe11e419f89828207000c0a5863102ba011c05285bd067a040c3a0873d0e860d3c1a583490ea21d3c147851d021611e44bd815911ae096c4c18661125200d43af897f12e210a425c812515f5042e0238be68207000c0a586310b7a1b1c2b1824f12f6040c4594003808e052c00180b9864a101a001c0b90bfa0cf412e815d0686052c2de8631000606b4085828f0eca011c05289910ae21d3c0a487510a42079c20a8ae102b222744f1824f0e920f4c3638e830e8616ac20bcafb0cbd) (ReplayFast.packedGroup 6 0x101c20282bb050200cc00480eb05021a9423b84950112308414542bb8d4a11dc075849501123084184803305170a141de82550b4e0a5408f8abf0a523ac2019c05d052a00cc298816e824b002413180eb0b9a0ccc38f8f0d0ba6049414042638b9a0a2c1978477058e197407584950112308415d87150ba6131c2e58af1080e101422182d108ea0c841428263036a2a840808c81013d0c861de86a90b4d0b467868279013e077c7528285077a09542d3829f023e2afc75842bb8cba0ccc38f428b858e022424a83bb07021974075828b052e09e42e686ad02ae1c7c1f585c70b96077c15d8518851703ac610828b034e09c414242c78cba12540448c2107ee1a9416382570b9a0ccc5258407080a1c7c2638443036a161443842c7892a1a9419985cd0cba0a5c13c85ef0e3e171c2e984c70b96101404f81df0c820aee1c7854f0a29080638f829f098e01820e1c3b9077616f40d483cc83330ef420341738026062c65240bf80120d6a05ec3230401026623b809905760e6a01bc0bd006e02fa084c69f0aea01ac20f87f6817f1ebc1eb83bf068500de3d780bf017a022461086f300b228b44ad8a7d1486022c1d68353078a0a3c11c833b058e192c0e18333182225d40848321033211ac3b587910d0205cc1b180e1176610e40158037053d05ce29f83d30eca20d441d884d15be20bc1ea838d00720d1415582a302e205d40b982d10fd21b842d587a51af612d42ba87f683333084608897501160eb414783d306660cec3b2835304720f144ad8a2d00b202243d7867910e20fe438c847b09121b4428380e106c620d441d884d15be0f541c68039068a1e9415582a302ea05dc4e886850fd20662084cc21182225d43d780bf021219e443883f90f22122480442c7817a1ebc05f8c2114fa290c37982c703850c8639d84d909ee19e43c842c781160eb4147833b06a608e41e28c2112b628b4044836d00a20d8c0708c1112ea159c148425f87a61d944268adf07aa0d143d282ab0546097a028c3d30eca20d441e883b109a2a741ea838d068a12a4151817502e605dc3f4860f0d3e0b1c42d832700a21f9a17fc3d3109a2b7c3d683d5068a18e4155825f8f82236a05fc089021e0fb4358865515ea1b8c05f411186661ad205ec25f065a0c842358c210f5e0ec404486f314fa29ac0e1833306720b6c1fc86b709960d2c05e811085b70ce41998089184229ac28f84210f5e0b6c1a583c505fe1ad421942ff85b608e434082ff17010d2e11c87d48643097c3b587af18420f5c00283bf06962ec441c8333085201140d483ff03aa0c8406883ea8d730f5c1df8ee88d6f0f141ef87988d6b081c203442986661ebc1df8e011abe011457683ff085207541f5425f9822308412f88710f5e0efc35b8c0d07f319745eb432d8de6190a12fc6f30c860f5c6108a6b18421ebc1d88a7d184221c43d786b707f20cb412f8381181a197439043f981121ebc35b86b517e2226441f80fd047231643d786f3051e0eb41fc84eb0c611ad61e2859d0f310c9e36c8789064e35e230fc7af14e9175620c85668b4b1a0434b80a90c3d0e8e20c83790a1102b636b890312162aa456f8889151e34540568ce282fb05f41588193030e0e8a28bc11b206204741f342179c3216e20c8c1910a2d072e1e981ca83fb17642ea81fd013d065e0cb82168b43065c2d043af832e16920dac197075d048e0cb81228103065c040407d832e01f20a6c1b5029906de0db814c837306e40a643b7876e05320fec1fd029916562ca814c8b0b16140a641f983f20532039c073029906be0d7814c80f301e40a6406f80de0532086c10d0299046608c814c836706cc0a6420b84160532103c2070299166e2cd814c87570eac0a643c5878a05321dec3bd02990406080814c820f041c0a6407b80f605322ccc599029916762ce814c830f061c0a64181830205320bfc17f029906160c2814c8307060c0a640118ece0042068c3ad01a1155607e8554893708e424d46b388da1ad2333c3250ccd0e76024839c84370c9410d45a38ae2168a242c76709090ab608782ac87db30841f6430789a20c1a14dc66305351abe26d88f68d57148482346a989b62852353cc2119b91a563b88aac85bf069c16f432d88da0cb20c9c3570325022e610808a83a30e9c0e843218cba0c8233dc72f0cf518561be86148c230e0430846478ed2191a2edc5830bb51a3661086ba89d70d7427543fb874e0fea33fcc211d3511be087846e85e730844d7426f85e609ba33ec34915a919e66108d768cc3000c23c46478d563a3a17ac2f51985190e5218c21148118fe4ad8c2112ad18c67b489808c1328b46108a288bff165c35745f9898a3bea2f8c29f06d200ac6cb449386820f4c484885102960ef462983d5029a15fc24945db89421dac5d845b3957214b47598a928b4703cc0f781a4863311b43ae4071811e0c64038825105d1164e18182e282fb05f40a64591870219740b04329853e0a54194865e8b17122c26441c983921fea2c4cde90ef115b60498a7c84e30ccc2e68270853b1eb414e838c8ac70d0401c8d5d11190b7e0a5832505bd02fe05f87168a6b136429b85810a0511e623c8c43029619e456941bf837e053227fc6e70612191a278c56118a512163458f4088f3052c3184471990e0532226c1170a6e23f21efc58b0299)) (q (ReplayFast.packedGroup 6 0x3c7a035c47f0686048407683ad051e29ac0028285049a0f4c54383d706761d9405a80370bc60224062823900b218fc30486430c9e01445c080e101f601ac34f868b0596214445e88810c16133c20d852d0a0901ae3b280b50bc6004411188b9117a21341c682cb033a107c0354121868611fc05a8a8701120f5c06280370546290a076ca87011629aa062c47f002e001406285cd041a03b45358379050a14dc20c828d0a12119c0b740ed818a083400b85cd07ae0e6c1a18759016a1a7423f824d06720ccc002863f0c120a14203840507560f4414781210c8605e40af88b9118622f4426883f12122e841a28f1f1ea21df415580ed01fe15a443b415f816a083432184210b9a0ccc20383ab051e10141e887590d3a0ce411c80590c7e182430685e50bce057c07680ff0f8a202c0f989031ea21df42b4861c83e7213412f838d039a334a0afc23908421a74306822b0cba1734673815f057a158428e85d902d22a4c28884fe82f302d421083d7047201642f181470c9e0dfc2748224824317341068333080e0a141eb80e10366043478f883b0c862a747fb865d04ea0dc4298803f024221c2062c3d707360d0c3ac847f049a0ce400b8333000a02d411c805916ae0a14481890f1212081c4268adf107e22f478f81f314d6190c7fb865d018a0a3c1d58d7d0886017c19483c6818b0f4c1ea87a10c721eb41c68f55055616c40628179101e23820f9c75903e602d21cdc47f002e0ccc00287af078a1ad414241e18006069c2c78bbb03c2365a1cbc415064a1ad21a5c3df10410d0e5458c21151109de2968eb51f6a12940b78a5d04ee2ae2196c0c50a950ca608a8900864f041c08c847486470014142432192e20e144f1431b8f261a9c1ef8678854708e42b8834b0e6a0a8a178cfb51d6a0a7a172c09304990b762cd8794858704b4161406b80d612bc24342d78de6080c5218c1d15150b460ef81d502cd0b1e5cb80a2858709941b941f983f206040dc410d821a340215bc7f110c6222c17842a780f22352151c51f1be5096e19282b683fb0fd46e741e98a6203740d981fc833709d4350415581e615f429184211b3d033634e83410ebe03cc2be825b0efa224c481890f121a2134066881507160e340f482a705560a8c23183970db2066c21387c109ea08ec0aa87ca8577052c01242b7841a1054201428d8b1a0482145c0030cc22602140c46113050946184809e816b02d4128833d14f9020629b808084c7015c23f425194fa30840498a7b00ae25ea075c3790a6e1064075417d86ae05f2122c8891c3502ce1a980b305ae09443fa40d18b06084c01f404b8eda012c0688ba8823f15e42ad811e842b081c0df8167029a0f7c5e840b5816a29f20bfc39f02fe027a08fc3ff08020c6c4e540d3842a381205ac0b514fe000c122811f077a024c069897a823f09146108003016a29fc632856d165a098c4bd88b31dd6047c08c4245848a308400180b514fe319453d852f133628f43288e40848b0c44140824481a7308463280d2850302d453f83bd1842000c632833d023e024c4bd42459842000c05a8a7f14f62cb41318245116633c45dd836b004e27b4502829f0396197a131cc210ada25ec00180b514fe31941a78367020e0cf408fcc2101a729ec7908a3c816b0efc3d5833d04c615b408f831107fe101c0ea81971f5e02d41458245069e2b8c576828101a6033c3b58afd0b72105a145ccf10651047e1df8faf05162b8c12288b3023e23aa145c7ab133615b44bd8263067a308453d80a515fa1b5c3258c4914790a063d583bf000630845d887931b920b0c2d04263877e098c1a7834d1dda3bac4594263877e2bb41b28107048b095412288b2805f0b94170802f00f909661a78cca821312bc0844203950e29f43298a428387024c54541ab874e3f2a0ccc05f088504967e681be81d70e8c77181be8183001c22d40b780121c642e8871a810329cc0da8443098e02da019c3d3072d00860da80810886131c3514009801212543388021184221c42a88c210ce221c4382870b0112030414b830b053e1c2437887b908a218f424083bb03561384015841280430024384870b0ce21c14075849501123084142827114e621c42c28a4300421a8c02f82dd053e0eec12c808080430f5c610895b145a0224545830d04261c243838443013e078c010851d0a6e06d41fb828f14d629f421081028013098c78b8c2101d600241428495006621c42988c728013022424a8033018200240cc84830776198c22685fb010e04920ccc089092a00cc060800904c60e0438983bb0536021c5118623089a10da092ca23145d030612b83bb034d0026019826301d6125404485cd066600244e585d30e3e198c0e183bb06121922004c3330b9a022420284810776198c12b83b904020c240048280806703ac24a8089184211dc33a86730066049414285cd0666055c2d380c109fa13dc2168d8708e9055e10681988183308407581250666173414280330cee19cc197849506f21aa40408475069a0914100822d056e1c4414681571396030401081e3013d049624a84770d4a098c1978203011209c410983bd024a14dc2d342038ac2022461081479516290c53e83d718a622fc7fb4125877a0fbc2d3403384c63c5c09287130e1e001c0758033040617242e78213028e1462019c00901d6) (q (ReplayFast.packedGroup 6 0x1cc42f285e71206242478f8313062a2b7c45e87dd0c1e107c21286850e721f042b2832c8073008c545800f016a0934002815d07ae00e411c82850a76128419c86f3042614dc0ee85df0bb20a3c2d5805106c603841f44051906a2b7c25b40399486003c25c802315161bcc10180b50d260f5c11c8cff01f2260401c8051051e1db405786070bc20154759835716b502be1268339118620fc057836280a302d4521800f097233fc12683390472008c379820312b628b40288c59015f038402ac4e3074a09da01cc0231516166c2ea8980804702d40078a4314d6008c3ac803907ae0034379820312b628b4349824d00aa15f41088ba51b7a057c4c08903121208bc10980e9109a224c45e834d0bee09d45fa822d01c20a841b583d50c51015601180b5001e290c5358759007204841eb4039847236f2011ca8b016a290c5358421001e1bcc101895b145a1a4c1268023094204ec1ae80c7077e02ec06988f50a46110c1e88d8b051e21443b2834100720e2c155816f006607b418a8055097a02ba0b7c57b0962121a09dc4a1000a09345358a43001e02d41eb82390e560ce445c88c3109a20fc142821303ba0a3c3b283d306c60e3407080fd02e20f142ca81b8804729ac521800f016a008c1ae80c7154e02ea011ca6b1486147c00784b9004602d421086f3040628b434983d704721cac4d580ff918222f436d86d510de225c45888e908ae0c1c15f84410fe221842d78d3d0e71008e54580b5001e1a4c5218a6b160622f44748e1b094222e45548cb71182225c42685e30dae1084379820312b628b4126826901fe0d7406383bf0176008c47a80f30a460f44025894909ea0a3c39a872d0af612144e8838c81ff003c05a8a6b0d26290c58188b9155232dc1268269000a22f44748e1b09422b7c42687470bc61b5c4ad8a2d07ae0ce414281dd051e1d9409d83d31a460e340cf80fd01fe1e9426881cd0f85055e76b80a4819b02d400783d3098201040ab404f81e615f43ac800f016a201448788151206213448483d30ac6033401c823b0856013c3e8415f8e921d6400780b5100a240c56f85e31e1e08fc671819f046608ec18a826c82bb0efc0124157816a003c32685e306821d943a4869319e6130473e8915123209a443f888305f1055636786ec82430ef45968120828f02d400786931d1504ae14783e71776041c70e41278b5a0a7207cc057001d03be3a4890b1112242445e890315be2aa40078759016a1a4c36b85e30c9a3b0468a8a8f0df61be418782d281db3dd4775825906cd031e1de8b2d15163df4576834f1e3902ee35c8a8a802302d41eb823900b2003c3498cff0dae178c75e8127097e12cc45c831315522b7c60a8fb10c5a0c3c21f886110ca1ce439187610b5e3452007c011001e03e2035c57f083e2db43be401180d6003c610814714d600442e68c210666197422886a10176031c00485cb07f1031e61086a1157e141c2fc85f10d5e2cca05dcabf0a0a3ad42f8401181de02d406386430bc603b4327802300d630840a38a6b0c7e182434e800f049a0094095828f06820f4c2498011117a181420d841f0596213405d890309e1051e32180ed018e1d6405a869d02aa03be035800f0b9a0ccc0ab40ed98422604035800f042630840768a6b0a6e0fba076c00f0c8601ac13883bd1842031c10980b50d3a15f46298909117a2c0c22880e9988614c40b4833701c704e446a40c7801e0d0c04480f880d32fec44e4067874e06ac5c2405b86820f4c1ea80e90c7101160ae83d4801f005c05a804500b62d5c487881512062b7c42680ed0c6215dc0f78c210c7e1824035824d0e92003c5358025074e0a3c1e980e31eaa00e41a281a501de04a43e385e3018e0d7a007c749016a011402d8b57121a22c44848893121e20544818adf121615dc076863103de1d6434e863f0c1214840798ec302aa168c3558d431b7202540078f670e6201a403384c30f7e221c44287c50cb608cc154826682531d2431f8609051e0d0417f405b80d60ef40228759016a1a74610802514d60e2448488bd00b61144090cf7d1e4d016e61083bd004a29ac02d80b48217101c1ff820b08850116076806b06860efc3d7810b18420014199804507fe012c0ea83eb0122065a085c6a718420c6c3b48d2a81db04a4610824d01da04841a185770eb21dec4818adf184201ac0a384511886042c5358abf04ed042e610806b02420d0c07680b50aee1d643bd890315be051c2288c430e922424449869d0c7e1824321851f021610847108047045e08ec39a836b05fe18a20a3c333016a1a7461085e3028e29ac0128117157e0e9c14784b70b5614b463f8f150a0a28dc32585f0828f308405a8bbf14850486610814900d60d7435c40ed984201ac1de8f2a81d319b416540c58dba2072035c47f00d5020639c87c880d700141428121016a0f5c062806b0eb2093419c80ed14d62a1c1998775010202d43ac80ed14d61a7411c80590c7e182472185771206243c484890b121a2b7c41f88bd11623c7c07080fb01d2190c084814715221624306844f08a6025418b85c503ce07c426a84a30a5a0bac549414795be02d42f285e7109624ec3e2824b061d0486062806b049a2a1c19180b507ae1d6419c80ed14d60ccc3ba812101031734040827082431dd42bb814681db1a7407e8b27156a) (ReplayFast.packedGroup 6 0x65c048805107d6013c1bb84b900e9014602b8076809f003c3d582fb0122167c0ea83eb1b6a129c0598eca809b003c3d582fb0b3e0f441a980b50c9a178c00183250216082c147806d19e6245445d85b5035e01ec3ca8057190500be545800f06a600044c0824d005e0e141eb81e108da11dc3b483c10b421e5a017c005018e0a12000c09300021d64007866107ae016405a895b14d609342b78339005e290c28f800d0842005c2c8865d0fda319c5948d831206242443488ab122a133c269884d112602545f88be9082a081c070855907a2315c3ce85ab0da22bc446a813902ce315428d804d088610f4147845909760a72017c00f0cc20f5c12683390ade256c516875900b202d42f1802f1486147c2108bbf0fda23cc59486890d36242426988bd010633b2017c0b50bc61d64007868f0c9a02b41c44001805e00045358ed7133500060178aef016a013c210802f00ce003c33083d7145a09345458037002e080c25c80010ae22fc444a889310da2224456845715b628242e285bf0882071c15b4001806e003c1a98325040e0ff400082070c36110c1f0810d00e6199c2c581be8003003c1928353040e0ff41e884b9006e080c4ad8a2d016a108433083d700b20a3c028804d08ba219c434884d15be2a6c45d8d0d096e3d542468d2f1afe01a40008235049101a66bf8765001e02d41c88f6717d608f443b4051840e0d4c021810d02ce085409c82a6808709d4222402f80a2013c78b80b50c9e178c033800f0cc20f5c02c8421005e11fc25c86d700ea38a434886830086103461182e50a6640cc034857117e2223c4498aa9115a2a3c56d86850b7d01a636b80b5097201d4340800f064a19841eb8415040e0ff41e88069051e110c039807109ce237a034c0b50bc6108402c864f0dae12e4714840d008601d434186910eca130431c8269122a2a6c45d8347060e0652017c0b5009e108432785e3001e0c94033866107ae0934545802f002e19a425c806901fa15c45f88c03112a013454e8ac280d30d4c0248325040e0ff4163804d00be11742218867051e2b7c76a402f801e0d4c192866107ae02d416d85430f5e127c35983970b3e0bec107806d005d019e027851f00a31154535404f948600945f3403b98b2244431c40258ad6290a011c3ad1b621e8c0fd401180ae260a007c023001e02d400880250eb200ec297899b0bc619343a3814715522b7c7d88cb719c634541e882d5039e07441478f0f047e072c119831501ed00ee0078025016a004401186930076145c481890b15522b7c444804f00a2386c53b40518eb202d44f1834901be0f446718a76809f008c028803b804a0044011800f016a00ec32984b9001a029402789e900ce197c33e829304f60fcc0a18e1d052d019e0078759016a1a4c72a404f816a003c012803b001a251c50c84b90ca60044349804f00ce25dc06c85770aca15cc095875916f2307c6dd85af062a2e8a033c02315de013e05a800f004a00ec00689471432004407781cb206204aa01dc00f004a1d643ba8011004602d43498a3902620e244818aa915be00ec4f1834901be0f441f28ce30fca197c149827b144a14340a1863b0c8900ee05a800f0d2600943ac8389121a22c4484889312062b7c507893d0022008c3a480ef0fca147404a8b7f12e236546dc803b051e2eec1d38b85045e03847088c2f1ece3fb42158ba31896013c398866e809f0a9415488d88077003c05a86930eb20e2448688b11b2a1d244818adf109a2de41a0804f07a6049a012c023067a008c0128a770022008c012803b001e02d43498e1b11ca2bfc26b852b0f5638e40338efc80a3024c1b69000807729141df8faf15c6413444e40258022008c0ab803b148a15ac01283bf1f5e1d3c4f18cf104aa0a1c034403b801e004401180b5097200ec4cd87e50f5614cc4c18aa700970ef459680ec807702d4007869312a900960088023148a283c2b58a3913360334147804b03a1004601180b5001e0f5c0088759004a14bc11c8f0f1335009601180b500221d641eb8239001e3c3c3498093004a016c32984b91b76015c3688a2512d1009605a800f0d260f5c11c8ba5121222f4448836d01f20c8448f865300a1004601180110376008c00883d7001e02d40128023001e0f5c05a87ab0076008c049800f00b7015c4b84025948a12e467f8a76802300440128355004500ee25c8cff133500e621d8754804b008c297843b0ea10046007802307ae02d400884b919fe1eec05a800f097233fc011802504721a4c5188a6d08421cac4d5851f01fd00460078023004a15ac008899a804b02d432686530f762912011c00f00721d6405a802314861bcc101895b145a1a4c12687490076009409083a7174a0a3c481890907a60d044268adf117a1ec41c58345091a1e843d6817502ee3d743f48e51058a374a01dc0af00720934002800f016a008c52186f30406256c516869307ae0a1411c83390a6e2f1c5d28f1f12062424070884d15be22f404d803b0c1e106c20f842507461424483805b0b02163414788710582110c02e80c11f6a23543a182b9031d02be01c824d001e1d6405a87750046290c379820312b628b434984b900a20f5c01281210a2e0e9c16b8903121636ec1478315109a042436a83410065014600784b90eb202d434982391fa60ce45d28bc71ca2))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c232804d00860e143dd80408087023c1eb8465009a2a2c02a8981001e0d4c192801b09ae14b413b8eb30086090c159816302b625d42ac85151046078c23585b880ab023c02a404d867202d400080390036003c3ba87591c86240c4878841109a2b7c41f838500ce29dc4c08091051e0f4c3d683d50c7212dc1c6866d074a16ac0ba804d0a5a145407d812d05ea08741b94091801e006c073861b0b76003c2c88a471d6609da047c00f010501ee158824305c1000601c800f016a000450c8a2d0c1201ec518868f016a00e450c809312da1044205840d003640445078525170d01ee20a859b0f56139470586030abe1afc1da806980261022027c00f00060dec4ef8339016a0164208840b146234c445c9039141d00060278069000a006c000800f0106098a034c00f009e00b4041801b00d201de02b809680d3003c027802d010601561c283d6809f013c03b804f00aa01a44c1801b0eb200e44bb80b5130218c434789711c3623942958c1680d30124027c04f00aa00b4034898312d21d6405a891f0bc6003c4c086310d1e19340568777152e158454c8e9e80d3015401684190126081c007841500360a2c020806300ce0f5c52183970ab216ec1e88069051e01ec2b0852d024901ee05a864f0672006c3ac87470bc62d4c4798903121221044268adf117a0e346868f550dea07240658ab706e501a620c8093040e10540348443049e01cc34684ed029901de03d8076809f003c20a804f00f626043d5827f05b901ee02780798b361752027c7750072003c5358ed712821afc02740558036000402a8a771301015600d80010126106402a406792b6024c48f406393e6024c4b440418386260a01cc4e3005b000400dc00f003600b4535852f007229b44a086bf08f900e6016801b001e29ac001837b00b214bc1ee8c21128e02d41d981eb14722804329833b152e240c485884d15be22243d687a101ca1b5c4cd402d801e00b4001852f0082019c140806300f202ec1a9803880f30dec1aa8f2c80cf0104007802d00060dec29780b50eb211fc347806301fa15f459389031212224c45e8bf512e20e144f1899b0a4e305a031c52f082a083405c4041812600b60078041005a02cc545809b052100b6020800f0eb209340028325050a052c05785bd034e038403380c70afa0a3c3be8903121e213440a83d505420b7c1708063093200b40d2807d03ce0244047827280cf0104002812105090106007821300ce01045454067801e19841eb895b145a02d43ac824d000a0ce403c80fd0afa01ec14780cd019e005c52184210206147403385e30c9e1cdc5a384d109a608d411e80bd0d12090205ecf8d164d019e007821301a60c94202859100ce02f2069c009007e1a3205ec65d07f202f426283eb03be078c57b40cf87a60ce402c80b50d1e3a343d88903121e213456f883f07aa1eb4246804c819b0a3c1e983d701fa0ce43ba895b145a02d400785cd16aa385456589030f6208d411e884d15be05d41ea82f50c7101ee007866107ae01e42be80fd0eb2084c05a861500e203344024079801e19841eb824d06721d643ba8059042602d420a83970ab209c403883d11c2a01d414787b1152e2de44818547039a213456f83d50f5a12345218dbd046a205a03ac213082a1564192807507c2043406e4069837e06e403d80790306061c438806911a903364848893117a2fd452140c7801e030428783d681830e144c040bb8a5e047a059c3d70006052c54584a10d7e0e5429c40af801e02d4340868f00e202ba01ccd1f007102be0d383250296192433d840681370d4c537406b8d3601aa038c52f051101a63b7819280a7003c28081fd1dc60b9a026cc5902ea126a00dc04d0de6006c0498203001e02d4109804900d20fc423280411c2a28b44ad824d14862a2c1eb83390eb23a344818909109a2b7c45e8053051e0f4c1ea8d2f0f6212340ba817709362b2c035860701f6212a029c00f042601040498a8b0eb20df42ac83d107c2338c30d85b28083128417d401b801e006c0208353094213cc29d8538808306ec545401b809a003c05a868f064a01c404183d708ca0a141c9852f003627744cd8a970c9a1b5c029823f1206242c02082ed109a2b7c44487a101c9020e00182ba80eb05f427387710ede01ec438407183760012036cdef043e389a034c00f082a0824075404d802e11fc034804d1e2e173429b8213051a003c1c0840501ce012419a868d00da33ec00781e30b8e0fac186831c80db0a344114067865e019a034c00f08fe001415d8284809b19742e6800f0a52013419a868d10e2019e3718618809b17342c684c503ad00be639800d8322144a000c02f0002003c006800308fe013402b8976809b003c001801d80ae0282006c02f016a29ac00e800d148500765358001130200bc12685210e9215bc00783250eb2005c026865d00ce0f5c2de8451079e3df401381ef0246137c067853d0352145400e8f3c80cf005c000805189d62602026c001000a003c78b853d009a0f5c0a581a714760d92026c001055d00be000800f005e000c23f804d0f760042026c02f08fe0004026800f00060042026c00f016a1eac2cf82fb07a2079c02689771282158451c8bff115222bc56f888919c6386c3ab8374809f16741a5404d801e1eac2cf82fb03aa1b5c00180b5009a) (ReplayFast.packedGroup 6 0x26043be852101e624244498d8c80cb27cc1eb833902a6003c5358a8b027608a414280651c8603f44878909107e224c1b1822f1486147c6c6841b012101965458759067201640078a6b0ade28b44ad80bb0fda240c484890d109a2b7c44988b11486147c66a80ab012a02fc1d5828f07a60a741a2838d0f861554211823700ca0bda05fca8b001e29ac2b780bb0fda240c56f805912b624344588a430a3e02ac4858889109a21041038759067202fc54385bb0d2e12e435a8401062229741e88c610dfe0f8c0bc828f06e607241c640bf840e0ce402c8153066635f40ae83d10f3a1b440a38af104ca043446a83730272072462a838d08860a3a05dc397024616ea056c0ad01762cb41a780cd082502c61df815301723ebc05d8041069e03342098124815f003c09d8163010e010413c827501222ae4209811302ba017452e813d02cd00fe02081428027003c05483250026066a016c77109ba336c0ff813d0b6e06340f2401b815e004e01882e8800f001c05f400f8036024c0078013021e02c2009c01b001e004c25080d103a9004e009800f019e050c01f818e8027003c23b8013005902c600d813b173214b426b8b5b01ca331a04dc0db01ae06dc0b380b100fd00b60a9801b005a00dc087813b16b600fc1ad808d013500fe00d81050a5a00fa04dcaf104ea0c0201fcc7f094a085a009c01b027614b426b801301ca00fa027c59b076e064a01fc01b027614b443a800c8027136434a818301ca11ca007c013001d006e53b800503d500560278016801f2a2c0f5813b001e27cc543801b0a6e084c0a9809b03ce2e944818adf002a00fc3688639051e030c046818f1d66291c0c48535058205ac04f86e910e1030e0a9813b02860244338806b078500fe09d815301362bc446a8eb31f210056054813b02a60c9400a82970a6a09d4759401b801e07ac00d818f020a14b42b384a518fe15342dc401b8276054c0a1809100d6030c1e184770ce22bc4759803f0035030e0a98325052e09e413a85b2807f0ebc2b340158122040c070400f83d6003c1ae813b0de619740eb89f3067200fc00a822f0246063c06181050036390c481890f107e0d8c07d81290ace1a541d7411f90920b0a01fc2130b9a00fc091801b0a6e0ccc0c7827114e6041455181b4807f197409d811f02de002401f401586ba0ccc091813b0cba026c0eb801502de024414b829f1542136413a805f1572104c03f809f020a04d40c48173031605a439e84fb19b606dc0da8d7c83071dc40c141eb8522003e53b800e800339d400041e78b4a00020f0ca230001076630f800083af0c64000416b82d600020eac2ad000100a6014800083a3191c00041cf8f66000204ec09d0001071e1fd800083832e3c00041bd8c6e00020ddc33f000106b60d680008363180400040f181e20002054c0a90001002e0058dd4835f19fc00041ab85b200020d4c5e9000102160428000834b3f9c000419d84a600020cdc6210001065e2e08000832b11bc0004193881e0002097c12f0001064610d8000831f3a5c0004183836200020bec1d9000105160a2800082f318ac000410f821e00020bbc2f3000105d614d800082e3292c000416f92c20002043c0870001058e4da800082bf13e4000415d8bf600020adce030001054e32c8000828f2a0c00041439662000209dc5ef000104c64ea80008257054c000412792620002092c7e30001048e0e08000823f2734000411587b20002085cf61000104263088000820717d400040ff8bba000207cce0f000103de7e1800081df3f0400040ed9f7a0002075c6130001039e517800081cb09f400040e1998a000206fc3b9000103662d4800081a70e1c00040cf9b960002066c2fd0001032e5c48000818f161c00040bd9cd6000205dcb11000102e66fc8000816b342400040b3801617b2057c3cb000102b6603800081372ebc00040918c460002047c61700010236123800081170984000407b801610ba03bc6bd000101ae218800080d310d400040678c4a0002031c627000101562f9800080a70fdc000404f8cc60002026c6b10001010e33280008083095c0004039873a0002007c3d7001e2604016c001022e17bc32c8baf04ae021c21681bc803700042968419040e12940b48a9314ba04e413c8448802b000432a8ce8801f00040a485ef07ae19645d782571b2e0da40cd8df6801717f4000c00f0072000450c8a2d00361eac1a980411c161afc00a800b00d1006e0008039143228b4304801b009d0006016800100370014009801b1e2e14ac26b802f001a11ac411401394ee0012000c02d0036023c0268043011e0f5c0298093001e00043d583531c161afc020801500160e3c0098a470119010600783b50b2e1392000c0b508fe193400d85e30002003c1c2804100ce1d64721868f0159014e0218039001e0c940318353011601544c08669074a14b41788eb3020a090c50b82b3060625d4029406392b6023c1eb8339016a010c2f18465000200e400d8a8b0eb215dc72188f312062424267884d15be22f41c289811486193c37a8063051e0f4c3d683d50c7212dc1c686dd02ea126c035893a80c7006c007832506fa2c6c2dd852d001e0df41928b1b00c604547598243056201ec02987f50d19018e007832505e23c4c38783c88087023c00d8043009b01dc0314043811e)) (q (ReplayFast.packedGroup 6 0x194425c85bb0076014400289f3000e1d641928397075239ec721405181aa008e0008a8b07ae008c00280070ade1fb4487883f1486147c54380511212224c66a890d1162240c56f8aa9109a1d64516895b0e8e27cc00a833300c203f409f850b184e3634117823704621cc420e829710ee099436e8635088e18ba030c007067205243a380950156015414783d3068a0e342aa87c3046e0d8a02ac007040e0eac01b83fd0332028a011c001009e01242718022809f2a1c02883d68047001c00b8015066602a407f8053052e00c42c9401b802e0ccc00d4001800a000414283d7000e013436b895b145a290c53589f30ca212e40278339074a01e4011828f07a61d9400782cf123a246434c868710a6222401983150e01008e03081051d66063c02a802312e901561d6852d021e1e5c05a80551c4e0cc402f808f04410186003852d1e2e00bc2b3404d800e005c00a87af009a076419987210916029a027c007021e06ac02783530bfe0c94054817d01a60b8403e8303032100fe00387470dae0c3c25c8e1b0e02081434c8687062a02043ec4001800229aa00dc0a9002e005400d4001800e000401f86f30dae16ec5458a4313e61d6472184b90ca2240c01d8adf064a0ea4671403f800e00041428017002a0ccc01f8a8b13e6390c4818adf00c206d414780530152065c31c80a71ed901861d2852d00c2063c0c483590272263c56385150aa616e2030c0070a5a005c19980151e2e027414f805f005e0156296849d1c4e015415a80e1005a027a01fc007050a000478b8a8b13e6390c4818adf074a14b401f86c9051d00fe003852d1e2e00bc29680170666005424e80ed00aa02341ab8221056a017c5a14001800e0a1400086f30b760e5c01f83ab051e2a2c0e589f2807f0e5c10384190d6a100452e833105a2076c02e81b9029a166403f4001800e0a141eb8017002a09741998a8b13e61d6400083ab051e17542b08599049e2d4c05381af12061c6c56f855c8003001c199815d040e10646be83d1058e017c221828f007e00040c784db00c215842cc8b5300fe240c3f0814c80c306fc283806b00fd000600382c700be106414b83090002027c0b7824f03f100fe003805301520b84181829680771a5c6dd4039800e0ccc20a805301fe02a4174806905c201cc18180610531004e003824d038e072c147401186161bc2007ced5000f001c3dd80070cbe1d4c29980070cbe00443a9851d0a4e308400780170006004c0158571003e260c52280f303de2ffc4558a9b09ea106c0208114803f000c81886971206243c4868adf102a22c4050857115b61d6407981ef1dde409479085a3157a3d947f58727003e01ec49e85af10ba201c32d8d2f0a9100ae5368a3906a225da008c0070cbe1d4c29980070cbe1d4c28e852706f6004c007870d005600442b880071c8604fc484822f1126045420d8d8c802700e4009402b8056001a008c011068500ae0078c2112ee015c53440138026001c32f800f077a0104095401d869e041c1b34013800e0074009852f1335007604980068027001c1bd80131e5a001c00e847e8027003c003837b13d20e144bb4007800a001c007813b0026128403b802b019e054c07c402b800e004c00c82850942034200cc4a1021e176c06788388027004c003813b02a6010401f809100561244056814b078619dc05d80191302084c074401992b628b44f98013038e0a3c1e981530276010404880ad029604840078a6b151615f43ac803f0d021df4481884d121e205407985630032039a009c3d7151627cc0078a6b145a256c01d809900260a3c142806516aa2ad4060406587a60ce43ac874900ca1a5c08d8b790f62240c4878547039a21044268adf107e0f541a2848d0aaa0d8c11b87c30192067c56b80b3105209ba009c6f307ae1d6414280130d2e1de4487883f017e03060a989f30672003c5358007027603f41b1822f0a62030425280cd01cd03060a98a5d053e049c02f8b6e817f001c1098153075600dc05f8101021a063c13a815515e102fe10983ab006e0372009c37d034a004a04cc03b0de6054c007813b08d611dc1428065078603e201dc153000e2a1c038833302e2026405f8285080e1014010803a817f27cc1eb8007150e02640a980c100420eac13840bb808204ec1a6814080ef043c03b8132816312840878595078a1e52057c4a1010900ae020813b02a60244007833301ce00ac085409b877a02b200dc053003502660a9800f0276173406340218b9a0ccc0dd827114e60574010406582a6003c09d832501520584073403b837a0fac0f181e8806f0f8418f400780ca02c404c828f13e6003c5358a430a3e0f5c19c8065006e2a1c4ad813b02a6026c2b880fd017616bc05780cf0186001c073822f06c600ec41e86db0daa225c4588adb0f9d02be0a98143026208bc20d8ac906c5026e1428153013202fc03283c5040e02bc03b80cf07be026c061c4dd0289026e0a9800f0276001c073808d031e043404d4099817e019404c80c2815f043c057879681330eb4087800f0276054c0ee80d70f2e033c0a7818f01ce032c0ae809914b9035e3c580ae81870f5c03280370cae2a1a05fc1a900c902ee64e8b05096d02be007813b0262123c07c4065801e29ac545856f0276054c03281c7008200fc0908091051e02bc340841b0ebe) (ReplayFast.packedGroup 5 0xc3418281d0805b0cc464483608047001c1eb86510dae052402c895b0eb23b6434b803b120624246a584bd09622aa456f88930626338c3cd83db03ee0e84451802314d603f42a0836f0071008e003895b0eb23b644818adf19c61f241ed80590dae1e6c487881512120ce45168537006215842c6858110e219ac62585450a8e22040d085eb01f624d2010c00913e602bc5458759067201640118a6b0afa1fb4481853115be0084007828e8047001c0548325015e2a2c3ac86d7145a14dc010828f07a618e448e89151092214c55883d50eb62e947328e6f05421a0407780f705c6086406c80f500fa09ac79d816c8043001c054832504260df42ac83d10886338c02f816d123a047c14a401b80020c8c0048a870042006a004c00713e6084c52180b115161d6400486d70ca2008c76c81cb0d2e240c1478d4b15be0eac1888d1c8047001c0588a8b00121d644f98213082a0c94054855900ea0f441478ce3123a24544298ab107aa00b45d24009800e008c1098071150e006c00a8111066629cc0ae81bb058e10dc02f807f001204340d98165011a176414b81e304a10026003833314e60b1c02f81bb00aa084c01e818f007e06dc0048585016e073c43886e50b960fac0ef8168807f076c0c2809f035e0c3452b403d80c60a5c00481af061206dc0c083ea80372a1c003838100a6173400a81090036012405481610376131c14b807d0b2500e622586328063001c36b87590d2e00ec5d284ad1206175c56f8d168043022400a8020805b1a04177402386f2175200dc5cd0212131c00a839704b610543e9803900350006000802307ae01340278049000e28b4521851f006200dc54d884f106e204425c86d712b61d1c4f98339005a03f42b88363008e13d42778c2d1a2208dc118841d0e622c1c02287c510ee16bc4058687018a05ec16481a2806f001c32888691156239c48a803c805b001c0a48a430972194436b895b005a158401b891b123222c444485c5193a1c0410285af062a07d201bc0070de600b42ce84c91a56158410383c514861944516895b021e003c01f828f11de00dc45886ef193a07442d582b9021a01441988c6d00de038c62a4051840e110c0bf809f073204da016c007040e0f1452186d7021e1e5c34080cf1c3613744728adf001e0a3c0c3802d142229742d58a4d07f900c602484e30062001c0ca835303560c94054817d05c2125c1818191052a017403e404f81aa0132018c1951a560c9405481b1006205f2026c023009e0124026403d800e1d1c36b830f0972386c01e8701040a1a6434383150fb21e2434281c50b85008e0038a8b14861d6401186f30dae))) (q (q (ReplayFast.packedGroup 4 0x42c0088201004e00a40e040118022001a00dc00900020cf40904009800e002401180210aee00b400d8661000100b60038001010e010400b801502ea078404880e70826045c078834d0359008e0038009004215dc011802d00373edc34b801a805b001c0008f1700060e0c2de8743005a14f4719402d81060002011c021001211fc00b8023012e18c40038a2d12b607bc14185770eb21d1c0008f17038e005406f8265051e0f4c74185ab005a2b5c09685190a7a057c28d402d800e07bc3a387590aee0f4c74183411086211c422884f1162245c1ea87ad1e62074a011c0070002069c0a5805307020b8418180de804300041de801d165a01041b5811d02320c9c095846908e6010c438400993c6190c0048001038e27ec00789151562311a004c1590003002404980008013000419e80070002008c01684b90ca20024010802f02b6260a010c0070dae1d6401d400980120004010802f130602844bb402f80ae008a016c05b004711fc0004009800e3c5c0008009001b379c26b852b15a20034017855700da03aa010c7ab0109002600380011e2e002200dc2451215002626b852b005e38cc2814001864601240008a430646084c4f983d70012006c01080231516128403b86f303ba14c401684cd0942077403b821301a221c41958a3507d6) (ReplayFast.packedGroup 3 0xc0008c230339000e004800313e6056c4fa400380120004001833d00322a2a001c0070012000400981c7051e0104008800f123a246440a88891c361a04001810f1f5e02e447588390e820d3c3d58067006a2352001c0070022002400080131c361a0436b865109721c040208a8b1306002c00180bd15a2018c1668ed70b46026a009c025017a290a008c00900020d0c0bb8016801300040048093005a004c23c4009800e006c0048759000200440e3833d051e290c4f9895b145a0d040078651123a245448c8853156222241ea8b551cde29ac04186970556089c01940118012000400b85cd0082005404e80df0666)) (q (ReplayFast.packedGroup 2 0x2a6c0ab800b1a3e15c407986ab09ea22bc20d88890082117c031400b80960002004c005017a001c00280031e2e0034003800500121dd4000800306920e0c0a8802b0d2e12ac00f852112e10026003800100060d241c18471077a00740a88cf1171a2cb434b808b203a12ac44e4005800a000e00480030386) (q (ReplayFast.packedGroup 1 0xa000c0010006001400480070e9e04bc4c1800b15fe347c0524007800e0024002800100060d241c18f170f5615ac76f8983146212e42928037001a) (ReplayFast.packedGroup 0 0x1067a0012000c0010092)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445857 : (runProg 6 (evenMask 217) (s2445857,get4 s2445857 0) p2445857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h43 h58 h60 h63 h64 h84 h92 h96 h100 h107 h122 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445857 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3436,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z791,Z4056,Z791,Z791⟩,(R u96 (R Z1655 u92 92) 96),Z2548⟩,⟨⟨(R Z298 u69 69),Z3675,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z969,Z4158,Z969,Z969⟩,(R u37 Z1909 37),Z2753⟩,⟨⟨Z467,Z3868,Z467,Z467⟩,(R u71 Z1165 71),(R Z2164 u122 122),(R Z2884 u64 64)⟩,⟨⟨Z629,(R Z3957 u60 60),Z629,Z629⟩,(R (R Z1391 u92 92) u123 123),Z2356,Z3186⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z4091,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1726,Z2590⟩,⟨⟨Z334,Z3753,Z334,Z334⟩,Z1023,(R u37 (R u7 Z1973 7) 37),Z2773⟩,⟨⟨Z487,Z3896,Z487,Z487⟩,(R u84 Z1215 84),Z2236,Z2911⟩,⟨⟨(R Z675 u30 30),Z3978,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1497,Z2377,(R (R u63 Z3235 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3572,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u20 20),(R Z4110 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1791 u43 43),(R Z2641 u123 123)⟩,⟨⟨Z386,Z3782,Z386,Z386⟩,(R Z1075 u69 69),Z2033,Z2798⟩,⟨⟨Z531,Z3918,Z531,Z531⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u121 Z2943 121)⟩,⟨⟨Z705,Z4017,Z705,Z705⟩,(R u96 Z1540 96),(R Z2458 u64 64),Z3319⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3644,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z910,Z4129,Z910,Z910⟩,(R u37 Z1879 37),Z2684⟩,⟨⟨Z440,Z3824,Z440,Z440⟩,Z1124,(R u121 Z2109 121),Z2829⟩,⟨⟨Z581,Z3936,Z581,Z581⟩,(R u28 Z1302 28),Z2329,(R u63 (R u57 Z3116 57) 63)⟩,⟨⟨(R u71 Z749 71),Z4037,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u96 Z1581 96),Z2488,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3443,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z797,Z4061,Z797,Z797⟩,Z1659,Z2564⟩,⟨⟨(R u7 Z316 7),Z3701,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1002 84),Z4163,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u101 Z1932 101),Z2758⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,(R u71 Z1172 71),(R Z2169 u122 122),Z2888⟩,⟨⟨Z637,Z3963,Z637,Z637⟩,Z1447,Z2362,Z3193⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z853 65),Z4095,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1731,Z2594⟩,⟨⟨(R u7 Z342 7),Z3758,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1030,(R u101 (R u71 Z1999 71) 101),Z2783⟩,⟨⟨Z491,Z3902,Z491,Z491⟩,(R u84 Z1221 84),(R u107 Z2250 107),(R u57 Z2922 57)⟩,⟨⟨Z685,Z4003,Z685,Z685⟩,(R u96 Z1528 96),Z2381,Z3302⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3579,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z4115,Z895,Z895⟩,Z1822,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z398 1),Z3787,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1082,(R Z2058 u100 100),Z2802⟩,⟨⟨Z546,Z3922,Z546,Z546⟩,(R u121 Z1265 121),(R u37 Z2294 37),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u7 Z716 7),(R Z4022 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1544,Z2465,Z3324⟩⟩,⟨⟨⟨Z264,Z3653,Z264,Z264⟩,⟨Z932,Z4136,Z932,Z932⟩,(R u101 Z1890 101),(R Z2694 u100 100)⟩,⟨⟨Z446,Z3828,Z446,Z446⟩,Z1128,Z2124,Z2845⟩,⟨⟨(R Z595 u92 92),Z3943,(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2335,(R u121 Z3136 121)⟩,⟨⟨Z759,Z4041,Z759,Z759⟩,Z1590,(R u57 Z2499 57),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z802,(R Z4080 u100 100),Z802,Z802⟩,(R u37 (R u1 Z1678 1) 37),Z2568⟩,⟨⟨(R u71 Z321 71),Z3708,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1009 84),(R u101 Z1937 101),Z2765⟩,⟨⟨Z479,Z3880,Z479,Z479⟩,Z1182,(R u107 Z2214 107),Z2897⟩,⟨⟨(R Z646 u69 69),(R Z3968 u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1473,Z2368,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3534,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,Z4099,Z869,Z869⟩,Z1755,Z2618⟩,⟨⟨(R u71 Z361 71),Z3762,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1054,Z2023,Z2790⟩,⟨⟨(R Z515 u43 43),Z3906,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u96 (R u84 Z1225 84) 96),(R u107 Z2256 107),(R u57 Z2926 57)⟩,⟨⟨Z696,Z4007,Z696,Z696⟩,Z1532,(R Z2404 u43 43),(R u96 Z3306 96)⟩⟩,⟨⟨⟨Z154,Z3593,Z154,Z154⟩,⟨(R u84 Z902 84),Z4121,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1831,Z2653⟩,⟨⟨(R u65 Z418 65),Z3801,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1102 u30 30),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u28 Z560 28),Z3928,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u121 Z1274 121),(R u101 Z2310 101),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z733 71),Z4027,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1553,Z2475,Z3332⟩⟩,⟨⟨⟨Z285,Z3660,Z285,Z285⟩,⟨(R u84 Z944 84),Z4148,(R u84 Z944 84),(R u84 Z944 84)⟩,(R u101 Z1896 101),(R u101 Z2729 101)⟩,⟨⟨Z452,Z3832,Z452,Z452⟩,(R u7 Z1139 7),(R Z2141 u58 58),(R Z2858 u127 127)⟩,⟨⟨Z599,(R Z3948 u100 100),Z599,Z599⟩,(R u28 Z1347 28),Z2342,(R u121 Z3150 121)⟩,⟨⟨Z773,Z4046,Z773,Z773⟩,(R u96 Z1636 96),(R u121 Z2519 121),Z3390⟩⟩⟩,⟨⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨Z811,Z4085,Z811,Z811⟩,(R u101 (R u65 Z1704 65) 101),Z2580⟩,⟨⟨(R u71 Z330 71),Z3715,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u84 Z1019 84),(R u101 Z1941 101),Z2769⟩,⟨⟨Z483,Z3884,Z483,Z483⟩,(R u84 Z1209 84),(R (R u107 Z2221 107) u123 123),Z2907⟩,⟨⟨Z653,Z3974,Z653,Z653⟩,Z1490,Z2373,(R Z3210 u122 122)⟩⟩,⟨⟨⟨Z87,Z3566,Z87,Z87⟩,⟨Z882,(R Z4105 u100 100),Z882,Z882⟩,(R Z1761 u100 100),Z2630⟩,⟨⟨(R u71 Z367 71),Z3775,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1067,Z2028,Z2794⟩,⟨⟨(R u107 Z523 107),Z3913,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u57 Z1239 57),Z2265,(R u121 Z2939 121)⟩,⟨⟨Z701,Z4012,Z701,Z701⟩,Z1536,(R Z2432 u127 127),(R u96 Z3310 96)⟩⟩,⟨⟨⟨Z178,Z3613,Z178,Z178⟩,⟨(R u84 Z906 84),Z4125,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1840,(R u84 Z2677 84)⟩,⟨⟨(R u65 Z428 65),Z3816,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1111,(R u121 Z2096 121),Z2813⟩,⟨⟨Z573,Z3932,Z573,Z573⟩,(R u121 Z1280 121),(R u101 Z2317 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R u71 Z742 71),(R Z4031 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u63 Z1571 63),Z2484,Z3336⟩⟩,⟨⟨⟨Z290,Z3666,Z290,Z290⟩,⟨(R u84 Z950 84),Z4153,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2738 101)⟩,⟨⟨Z456,Z3841,Z456,Z456⟩,(R u7 Z1149 7),Z2145,(R Z2880 u64 64)⟩,⟨⟨(R Z621 u5 5),Z3953,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1381,Z2346,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z785,Z4052,Z785,Z785⟩,(R u96 Z1648 96),(R u121 Z2532 121),Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u96 Z794 96),Z4058,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u96 Z1656 96),Z2560⟩,⟨⟨(R u7 Z306 7),Z3677,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z997 84),(R Z4159 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u37 Z1911 37),Z2754⟩,⟨⟨Z469,Z3873,Z469,Z469⟩,(R u71 Z1167 71),(R Z2166 u122 122),(R Z2885 u64 64)⟩,⟨⟨Z631,Z3958,Z631,Z631⟩,(R (R Z1392 u92 92) u123 123),Z2358,Z3187⟩⟩,⟨⟨⟨Z61,Z3495,Z61,Z61⟩,⟨(R u65 Z843 65),Z4092,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1727,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z336 7),Z3754,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1025,(R u37 (R u7 Z1974 7) 37),Z2776⟩,⟨⟨Z488,Z3897,Z488,Z488⟩,(R u96 Z1217 96),Z2238,(R u57 Z2919 57)⟩,⟨⟨(R Z677 u30 30),Z3999,(R Z677 u30 30),(R Z677 u30 30)⟩,Z1498,Z2378,(R (R u63 Z3236 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3574,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),(R (R Z4111 u60 60) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1814 u100 100),(R Z2642 u123 123)⟩,⟨⟨Z387,Z3783,Z387,Z387⟩,Z1076,Z2034,Z2799⟩,⟨⟨(R u107 Z535 107),Z3919,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u57 Z1251 57),(R u37 Z2281 37),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z707 7),Z4018,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u96 Z1541 96),(R Z2460 u64 64),Z3321⟩⟩,⟨⟨⟨Z247,Z3645,Z247,Z247⟩,⟨Z915,Z4133,Z915,Z915⟩,(R u37 Z1880 37),(R u84 Z2686 84)⟩,⟨⟨Z441,Z3825,Z441,Z441⟩,Z1125,Z2117,Z2833⟩,⟨⟨Z583,Z3939,Z583,Z583⟩,(R (R Z1313 u30 30) u58 58),Z2330,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u71 Z751 71),(R Z4038 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u96 Z1582 96),(R u57 Z2490 57),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3445,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z798 96),(R Z4062 u60 60),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2565 u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3703,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u84 Z1003 84),(R Z4165 u60 60),(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u101 Z1933 101),Z2760⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,(R u71 Z1174 71),(R u107 Z2198 107),Z2889⟩,⟨⟨Z638,Z3964,Z638,Z638⟩,(R Z1469 u30 30),Z2365,Z3198⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),Z4096,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1732,Z2601⟩,⟨⟨(R u7 Z343 7),Z3759,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1032,(R u101 (R u71 Z2000 71) 101),Z2784⟩,⟨⟨Z492,Z3903,Z492,Z492⟩,(R u96 Z1222 96),(R u107 Z2252 107),(R u57 Z2923 57)⟩,⟨⟨Z690,Z4004,Z690,Z690⟩,(R u96 Z1529 96),Z2382,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,Z4118,Z897,Z897⟩,Z1823,Z2647⟩,⟨⟨(R u1 Z405 1),Z3789,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1086,(R Z2059 u100 100),Z2803⟩,⟨⟨(R u28 Z549 28),Z3925,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u121 Z1268 121),Z2299,(R u57 Z3014 57)⟩,⟨⟨(R u7 Z719 7),Z4023,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1545,Z2472,Z3325⟩⟩,⟨⟨⟨Z267,Z3654,Z267,Z267⟩,⟨Z935,(R Z4137 u60 60),Z935,Z935⟩,(R u101 Z1891 101),Z2700⟩,⟨⟨Z447,Z3829,Z447,Z447⟩,Z1129,Z2135,(R Z2853 u127 127)⟩,⟨⟨(R Z596 u92 92),Z3944,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R Z1340 u92 92) u122 122),Z2339,(R u121 Z3137 121)⟩,⟨⟨Z765,Z4043,Z765,Z765⟩,(R Z1605 u127 127),(R u57 Z2503 57),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z803 96),Z4082,(R u96 Z803 96),(R u96 Z803 96)⟩,(R u101 (R u65 Z1692 65) 101),Z2570⟩,⟨⟨(R u71 Z322 71),Z3710,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1012 84),(R u101 Z1938 101),Z2766⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,Z1186,(R (R u107 Z2217 107) u123 123),Z2898⟩,⟨⟨(R Z647 u69 69),Z3970,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1484,Z2369,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3545,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z871,Z4100,Z871,Z871⟩,Z1757,Z2619⟩,⟨⟨(R u71 Z362 71),Z3763,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1056,Z2025,Z2791⟩,⟨⟨(R Z519 u43 43),Z3907,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u96 (R u84 Z1226 84) 96),(R u107 Z2259 107),(R u57 Z2927 57)⟩,⟨⟨Z697,Z4008,Z697,Z697⟩,Z1533,(R u107 Z2409 107),Z3307⟩⟩,⟨⟨⟨Z156,Z3596,Z156,Z156⟩,⟨(R u84 Z903 84),Z4122,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1832,Z2659⟩,⟨⟨(R u65 Z422 65),Z3803,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1103,(R u57 Z2074 57),Z2807⟩,⟨⟨(R u28 Z563 28),Z3929,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u121 Z1276 121),(R u101 Z2311 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z736 71),Z4028,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u63 Z1566 63),Z2476,Z3333⟩⟩,⟨⟨⟨Z287,Z3661,Z287,Z287⟩,⟨(R u84 Z945 84),Z4149,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u101 Z1898 101),(R u101 Z2732 101)⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,(R u7 Z1141 7),(R Z2142 u58 58),Z2859⟩,⟨⟨Z602,Z3949,Z602,Z602⟩,Z1367,Z2343,(R Z3155 u127 127)⟩,⟨⟨Z776,(R Z4047 u60 60),Z776,Z776⟩,(R u96 Z1641 96),(R u121 Z2523 121),Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3477,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4086,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1712,Z2583⟩,⟨⟨(R u71 Z331 71),Z3727,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u84 Z1020 84) u92 92),Z1958,Z2770⟩,⟨⟨Z484,Z3885,Z484,Z484⟩,(R u96 Z1210 96),(R (R u107 Z2222 107) u123 123),Z2908⟩,⟨⟨Z654,Z3975,Z654,Z654⟩,Z1494,Z2374,(R (R u63 Z3232 63) u64 64)⟩⟩,⟨⟨⟨Z88,Z3568,Z88,Z88⟩,⟨Z883,(R Z4107 u100 100),Z883,Z883⟩,(R Z1762 u100 100),Z2632⟩,⟨⟨(R u71 Z368 71),Z3776,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1072 u69 69),Z2029,Z2795⟩,⟨⟨Z525,Z3914,Z525,Z525⟩,(R u57 Z1242 57),Z2268,(R u121 Z2940 121)⟩,⟨⟨Z702,Z4013,Z702,Z702⟩,(R u96 Z1537 96),Z2435,(R Z3311 u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3620,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z907,(R Z4126 u60 60),Z907,Z907⟩,Z1843,Z2678⟩,⟨⟨(R u65 Z430 65),Z3820,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1120,(R u121 Z2100 121),(R u63 Z2815 63)⟩,⟨⟨Z574,(R Z3933 u60 60),Z574,Z574⟩,Z1282,(R u101 Z2320 101),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z745 71),Z4032,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u63 Z1572 63),Z2485,Z3337⟩⟩,⟨⟨⟨Z293,Z3668,Z293,Z293⟩,⟨(R u84 Z952 84),Z4154,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1905,(R u101 Z2740 101)⟩,⟨⟨Z457,Z3854,Z457,Z457⟩,(R u71 Z1158 71),Z2154,(R Z2881 u64 64)⟩,⟨⟨(R Z625 u5 5),Z3954,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1384,Z2347,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u96 Z787 96),(R Z4053 u100 100),(R u96 Z787 96),(R u96 Z787 96)⟩,(R u96 Z1652 96),Z2537,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3439,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,Z4059,Z795,Z795⟩,(R u96 (R Z1657 u92 92) 96),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z314 7),Z3689,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),Z4160,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u37 Z1912 37),Z2755⟩,⟨⟨Z470,Z3874,Z470,Z470⟩,(R u71 Z1169 71),(R Z2167 u122 122),Z2886⟩,⟨⟨Z632,Z3961,Z632,Z632⟩,(R u28 Z1397 28),Z2359,Z3188⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z847 65),Z4093,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1728,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3756,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1027,(R u101 (R u71 Z1988 71) 101),Z2780⟩,⟨⟨Z489,Z3898,Z489,Z489⟩,(R u96 (R u84 Z1219 84) 96),Z2241,(R u57 Z2920 57)⟩,⟨⟨(R Z678 u30 30),Z4000,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1499,Z2379,(R u63 Z3237 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3575,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R Z4112 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1819,(R Z2644 u123 123)⟩,⟨⟨(R u1 Z392 1),Z3784,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1077,Z2051,Z2800⟩,⟨⟨(R u107 Z538 107),Z3920,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u57 Z1253 57),(R u37 Z2287 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u7 Z713 7),Z4020,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1542 96),(R Z2461 u64 64),Z3322⟩⟩,⟨⟨⟨Z259,Z3651,Z259,Z259⟩,⟨Z917,Z4134,Z917,Z917⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2688 84)⟩,⟨⟨Z443,Z3826,Z443,Z443⟩,Z1126,Z2119,Z2836⟩,⟨⟨Z587,Z3941,Z587,Z587⟩,(R (R Z1336 u92 92) u122 122),Z2332,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z754,Z4039,Z754,Z754⟩,(R u96 Z1584 96),(R u57 Z2493 57),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z800 96),Z4063,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z319 71),Z3706,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1006 84),(R u101 Z1934 101),Z2762⟩,⟨⟨Z477,Z3878,Z477,Z477⟩,(R u71 Z1175 71),(R u107 Z2205 107),Z2894⟩,⟨⟨Z641,Z3966,Z641,Z641⟩,(R Z1470 u30 30),Z2366,Z3199⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R Z4097 u60 60),Z859,Z859⟩,Z1734,Z2615⟩,⟨⟨(R u7 Z344 7),Z3760,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1046 u5 5),Z2011,Z2786⟩,⟨⟨Z493,Z3904,Z493,Z493⟩,(R u96 Z1223 96),(R u107 Z2253 107),(R u57 Z2924 57)⟩,⟨⟨Z691,(R Z4005 u100 100),Z691,Z691⟩,(R u96 Z1530 96),(R u63 Z2385 63),Z3304⟩⟩,⟨⟨⟨Z141,Z3589,Z141,Z141⟩,⟨Z899,Z4119,Z899,Z899⟩,Z1825,Z2648⟩,⟨⟨Z410,Z3791,Z410,Z410⟩,Z1092,(R Z2060 u100 100),Z2804⟩,⟨⟨Z557,Z3926,Z557,Z557⟩,(R u121 Z1270 121),(R u101 Z2304 101),Z3095⟩,⟨⟨(R u7 Z720 7),Z4024,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1546,Z2473,Z3327⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3656,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z938 u20 20),Z4138,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u101 Z1892 101),(R u37 Z2716 37)⟩,⟨⟨Z450,Z3830,Z450,Z450⟩,(R u7 Z1135 7),(R Z2138 u58 58),(R Z2856 u127 127)⟩,⟨⟨(R Z597 u92 92),Z3946,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1341,Z2340,(R u121 Z3138 121)⟩,⟨⟨Z769,Z4044,Z769,Z769⟩,(R u96 Z1634 96),Z2511,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3458,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z804 96),Z4083,(R u96 Z804 96),(R u96 Z804 96)⟩,(R u101 (R u65 Z1698 65) 101),Z2574⟩,⟨⟨(R u71 Z327 71),Z3712,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1939 101),Z2767⟩,⟨⟨Z481,Z3882,Z481,Z481⟩,Z1198,(R (R u107 Z2219 107) u123 123),Z2901⟩,⟨⟨(R Z651 u69 69),Z3971,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1487,Z2371,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z873,(R Z4103 u100 100),Z873,Z873⟩,Z1758,Z2620⟩,⟨⟨(R u71 Z365 71),Z3764,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1060,Z2026,Z2792⟩,⟨⟨Z520,Z3908,Z520,Z520⟩,(R u96 Z1228 96),Z2261,(R u57 Z2928 57)⟩,⟨⟨Z699,Z4010,Z699,Z699⟩,Z1534,(R u107 Z2415 107),(R u96 Z3308 96)⟩⟩,⟨⟨⟨Z159,Z3608,Z159,Z159⟩,⟨(R u84 Z904 84),Z4123,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1836,Z2674⟩,⟨⟨(R u65 Z424 65),Z3806,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1106,(R Z2086 u43 43),(R u63 Z2808 63)⟩,⟨⟨Z564,Z3930,Z564,Z564⟩,(R u121 Z1277 121),(R u101 Z2313 101),(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u71 Z739 71),Z4029,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u63 Z1568 63),Z2482,Z3334⟩⟩,⟨⟨⟨Z288,Z3663,Z288,Z288⟩,⟨(R u84 Z947 84),(R Z4150 u60 60),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u101 Z1899 101),(R u101 Z2734 101)⟩,⟨⟨Z454,Z3835,Z454,Z454⟩,(R u7 Z1145 7),(R Z2143 u58 58),Z2869⟩,⟨⟨Z605,Z3950,Z605,Z605⟩,Z1378,Z2344,Z3158⟩,⟨⟨(R Z779 u32 32),Z4048,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u96 Z1642 96),(R u121 Z2525 121),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3483,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4089,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1723,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z332 71),Z3733,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2771⟩,⟨⟨Z485,Z3886,Z485,Z485⟩,Z1212,Z2223,Z2909⟩,⟨⟨Z659,Z3976,Z659,Z659⟩,Z1495,Z2375,(R (R u63 Z3233 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3569,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z884,(R Z4108 u100 100),Z884,Z884⟩,Z1765,Z2633⟩,⟨⟨(R u71 Z369 71),Z3778,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1073 u69 69),Z2030,Z2796⟩,⟨⟨(R u107 Z526 107),(R Z3915 u100 100),(R u107 Z526 107),(R u107 Z526 107)⟩,(R u57 Z1244 57),(R Z2275 u100 100),(R u121 Z2941 121)⟩,⟨⟨Z703,(R Z4014 u60 60),Z703,Z703⟩,(R u96 Z1538 96),Z2439,Z3317⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3632,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z908,(R Z4127 u60 60),Z908,Z908⟩,Z1844,(R u84 Z2680 84)⟩,⟨⟨(R u65 Z431 65),Z3821,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1122,(R u121 (R u107 Z2102 107) 121),(R u63 Z2817 63)⟩,⟨⟨Z577,(R Z3934 u60 60),Z577,Z577⟩,Z1288,(R u101 Z2322 101),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z746 71),Z4034,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1574 u32 32),Z2486,Z3338⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3670,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z958,(R Z4155 u60 60),Z958,Z958⟩,(R u37 Z1906 37),(R u101 Z2746 101)⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,(R u71 Z1161 71),Z2156,Z2882⟩,⟨⟨Z626,Z3955,Z626,Z626⟩,(R (R Z1389 u92 92) u123 123),Z2348,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z788,Z4054,Z788,Z788⟩,(R u96 (R Z1653 u92 92) 96),Z2541,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3441,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z796 96),Z4060,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u96 (R Z1658 u92 92) 96),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z315 7),Z3691,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1000 84),(R Z4162 u60 60),(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1931,Z2757⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,(R u71 Z1171 71),(R Z2168 u122 122),Z2887⟩,⟨⟨Z635,Z3962,Z635,Z635⟩,(R (R (R u28 (R Z1416 u20 20) 28) u32 32) u60 60),Z2361,Z3192⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),Z4094,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1729,(R Z2593 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3757,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1028,(R u101 (R u71 Z1997 71) 101),Z2781⟩,⟨⟨Z490,Z3901,Z490,Z490⟩,(R u84 Z1220 84),(R (R Z2246 u43 43) u60 60),(R u57 Z2921 57)⟩,⟨⟨Z682,Z4001,Z682,Z682⟩,(R u96 Z1527 96),Z2380,Z3301⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3578,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),Z4114,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1821,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z396 1),Z3786,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1080,Z2057,Z2801⟩,⟨⟨Z540,Z3921,Z540,Z540⟩,(R u57 Z1254 57),(R u37 Z2291 37),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u7 Z714 7),Z4021,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1543,Z2463,Z3323⟩⟩,⟨⟨⟨Z261,Z3652,Z261,Z261⟩,⟨Z928,Z4135,Z928,Z928⟩,(R u101 Z1889 101),(R u84 Z2691 84)⟩,⟨⟨Z444,Z3827,Z444,Z444⟩,Z1127,Z2121,Z2839⟩,⟨⟨(R Z593 u92 92),Z3942,(R Z593 u92 92),(R Z593 u92 92)⟩,(R (R Z1337 u92 92) u122 122),Z2333,(R u57 Z3123 57)⟩,⟨⟨Z758,Z4040,Z758,Z758⟩,(R u96 Z1585 96),(R u57 Z2497 57),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3447,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u96 Z801 96),(R Z4079 u100 100),(R u96 Z801 96),(R u96 Z801 96)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z320 71),Z3707,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1008 84),(R u101 Z1936 101),Z2764⟩,⟨⟨Z478,Z3879,Z478,Z478⟩,Z1177,(R u107 Z2211 107),Z2896⟩,⟨⟨Z644,Z3967,Z644,Z644⟩,(R Z1472 u30 30),Z2367,Z3200⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z4098 u60 60),Z864,Z864⟩,Z1735,Z2616⟩,⟨⟨Z360,Z3761,Z360,Z360⟩,Z1051,Z2022,Z2788⟩,⟨⟨Z496,Z3905,Z496,Z496⟩,Z1224,(R u107 Z2255 107),(R u57 Z2925 57)⟩,⟨⟨Z693,Z4006,Z693,Z693⟩,Z1531,(R u63 Z2392 63),(R u96 Z3305 96)⟩⟩,⟨⟨⟨Z152,Z3591,Z152,Z152⟩,⟨(R u84 Z901 84),Z4120,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1830,Z2650⟩,⟨⟨(R u65 Z415 65),Z3792,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1098 u30 30),Z2064,Z2805⟩,⟨⟨(R u28 Z558 28),Z3927,(R u28 Z558 28),(R u28 Z558 28)⟩,(R u121 Z1271 121),(R u101 Z2307 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z725 7),Z4025,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1551,Z2474,Z3328⟩⟩,⟨⟨⟨Z284,Z3658,Z284,Z284⟩,⟨(R Z940 u20 20),Z4147,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u101 Z1895 101),Z2722⟩,⟨⟨Z451,Z3831,Z451,Z451⟩,(R u7 Z1137 7),(R Z2140 u58 58),(R Z2857 u127 127)⟩,⟨⟨(R Z598 u92 92),Z3947,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u28 Z1346 28),Z2341,(R u121 Z3149 121)⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,(R u96 Z1635 96),(R u121 Z2516 121),Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z806,Z4084,Z806,Z806⟩,(R u101 (R u65 Z1703 65) 101),Z2579⟩,⟨⟨(R u71 Z328 71),Z3713,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u84 Z1018 84) u92 92),(R u101 Z1940 101),Z2768⟩,⟨⟨Z482,Z3883,Z482,Z482⟩,(R (R Z1203 u20 20) u32 32),(R (R u107 Z2220 107) u123 123),Z2906⟩,⟨⟨Z652,Z3973,Z652,Z652⟩,Z1489,Z2372,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z881,(R Z4104 u100 100),Z881,Z881⟩,(R Z1760 u100 100),Z2624⟩,⟨⟨(R u71 Z366 71),Z3774,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1062,Z2027,Z2793⟩,⟨⟨Z522,Z3912,Z522,Z522⟩,Z1235,Z2262,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z700,Z4011,Z700,Z700⟩,Z1535,(R u107 Z2421 107),(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3611,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z905 84),Z4124,(R u84 Z905 84),(R u84 Z905 84)⟩,Z1839,Z2675⟩,⟨⟨(R u65 Z427 65),Z3809,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1109,(R u121 (R u107 Z2093 107) 121),(R u63 Z2811 63)⟩,⟨⟨Z568,Z3931,Z568,Z568⟩,(R u121 Z1279 121),(R u101 Z2316 101),Z3105⟩,⟨⟨(R u71 Z740 71),Z4030,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u63 Z1569 63),Z2483,Z3335⟩⟩,⟨⟨⟨Z289,Z3665,Z289,Z289⟩,⟨(R u84 Z948 84),Z4151,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u101 Z1901 101),(R u101 Z2736 101)⟩,⟨⟨Z455,Z3837,Z455,Z455⟩,(R u7 Z1146 7),Z2144,Z2875⟩,⟨⟨Z609,Z3951,Z609,Z609⟩,Z1379,Z2345,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z783 u32 32),Z4051,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u96 Z1647 96),(R u121 Z2529 121),Z3401⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3486,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z833,Z4090,Z833,Z833⟩,Z1724,(R Z2589 u122 122)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3752,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z2772⟩,⟨⟨Z486,Z3895,Z486,Z486⟩,(R u96 (R u84 Z1213 84) 96),Z2234,Z2910⟩,⟨⟨(R Z673 u30 30),(R Z3977 u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,Z1496,Z2376,(R (R u63 Z3234 63) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3570,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z885 u20 20),(R Z4109 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z1787 u43 43),Z2636⟩,⟨⟨(R u71 Z370 71),Z3780,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1074 u69 69),Z2031,Z2797⟩,⟨⟨(R u107 Z529 107),(R Z3916 u100 100),(R u107 Z529 107),(R u107 Z529 107)⟩,(R u57 Z1245 57),Z2276,(R u121 Z2942 121)⟩,⟨⟨Z704,Z4015,Z704,Z704⟩,(R u96 Z1539 96),(R Z2456 u64 64),Z3318⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3635,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z909,Z4128,Z909,Z909⟩,(R u37 Z1873 37),(R u84 Z2682 84)⟩,⟨⟨Z436,Z3823,Z436,Z436⟩,Z1123,(R u121 (R u107 Z2106 107) 121),(R u63 Z2824 63)⟩,⟨⟨Z579,Z3935,Z579,Z579⟩,(R u28 Z1291 28),Z2325,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z748 71),Z4036,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1580 96),Z2487,Z3339⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3674,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z961,Z4156,Z961,Z961⟩,(R u37 Z1907 37),Z2748⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R u71 Z1163 71),Z2158,(R Z2883 u64 64)⟩,⟨⟨Z628,Z3956,Z628,Z628⟩,(R (R Z1390 u92 92) u123 123),Z2349,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u96 Z790 96),Z4055,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u96 (R Z1654 u92 92) 96),Z2544,Z3433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445857 ok2445857)
