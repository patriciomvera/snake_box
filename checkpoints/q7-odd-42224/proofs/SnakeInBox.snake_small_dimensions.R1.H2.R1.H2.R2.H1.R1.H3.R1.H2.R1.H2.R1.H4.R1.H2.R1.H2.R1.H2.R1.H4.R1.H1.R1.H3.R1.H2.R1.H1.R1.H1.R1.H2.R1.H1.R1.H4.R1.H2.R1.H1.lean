import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2296215 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228243499) (lf 105784551419033653416149022) (lf 3441021)) (node (lf 3422724115) (lf 106115557187765) (lf 7315497005) (lf 105563585773596)) (node (lf 8117414157133615890572) (lf 5704818693) (lf 139654889996480) (lf 12482797626)) (node (lf 3557138469) (lf 46734814781461) (lf 3326271) (lf 3557138469))) (node (node (lf 581639) (lf 3288703017) (lf 6510223393) (lf 11543085063)) (node (lf 46732801122309) (lf 139100905971869) (lf 7315529777) (lf 11274838056)) (node (lf 14966841503) (lf 12101424440460528091144) (lf 3227913) (lf 123158187999296)) (node (lf 127005875298467) (lf 5839167513) (lf 3260747) (lf 127005875298467))) (node (node (lf 110512261243017) (lf 864788446912512144) (lf 1612353545167495206) (lf 14228185172)) (node (lf 963857191877664902) (lf 106115691405487) (lf 8523849851) (lf 116559775957036)) (node (lf 123705863954585) (lf 6241755205) (lf 3162395) (lf 123158724870216)) (node (lf 32438747504683) (lf 53332555817045) (lf 3408225) (lf 32438747504683))) (node (node (lf 1433745) (lf 103366241058964) (lf 1925291) (lf 102264782405656)) (node (lf 10404369013426501148690) (lf 175926223028256) (lf 2089087) (lf 126455917625396)) (node (lf 1368227) (lf 1695943) (lf 3195179) (lf 117661971955796)) (node (lf 11068532859376786292772) (lf 139103322218709) (lf 3375473) (lf 11068532859376786292772)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 123710025162911) (lf 3359103)) (node (lf 15944596496403) (lf 103916399665309) (lf 138554371817676) (lf 13892812828)) (node (lf 6375612447) (lf 1630279) (lf 3227907) (lf 116560715481146)) (node (lf 99517413499043) (lf 120960574849172) (lf 3440961) (lf 99517413499043))) (node (node (lf 1630343) (lf 35737416572945) (lf 1013431976714698912) (lf 1490951)) (node (lf 117110136316053) (lf 9298023808193998979228) (lf 202317522141232) (lf 116559507521576)) (node (lf 35736342749209) (lf 936859236700815496) (lf 3326221) (lf 13422362691)) (node (lf 1384489) (lf 6510256201) (lf 3244369) (lf 1384489))) (node (node (lf 24740957888517) (lf 3959840787) (lf 1892519) (lf 15033491552)) (node (lf 84122774184073) (lf 106115691372703) (lf 8523833451) (lf 138550008840236)) (node (lf 106113677893777) (lf 15906513101) (lf 3440925) (lf 14227767375)) (node (lf 10994736881380318601250) (lf 68725718605853) (lf 3375461) (lf 10994736881380318601250))) (node (node (lf 927837191354318982) (lf 12282282134) (lf 7315742765) (lf 10201194520)) (node (lf 119859250970779) (lf 12953575613) (lf 14093884496544902529086) (lf 12886392896)) (node (lf 29139809902627) (lf 5436448841) (lf 3440941) (lf 139652204838996)) (node (lf 130304007577765) (lf 121510330736797) (lf 3482023) (lf 130304007577765)))) (node (node (node (lf 2483134469) (lf 8781505959783715651750) (lf 8265145767599913156766) (lf 3473791)) (node (lf 46732801122323) (lf 139100906021021) (lf 8523735147) (lf 126454307012636)) (node (lf 6375858207) (lf 963883583378350214) (lf 3293443) (lf 138550948364346)) (node (lf 56627600613411) (lf 6376054855) (lf 3178821) (lf 56627600613411))) (node (node (lf 22541666230281) (lf 91880723694654925561987088) (lf 15705358498) (lf 12885426183)) (node (lf 116560313385109) (lf 69823350956091) (lf 974899) (lf 138549740404776)) (node (lf 35736342732817) (lf 1925325) (lf 3260687) (lf 15033172035)) (node (lf 10920688686960707141640) (lf 6376087635) (lf 3359063) (lf 10920688686960707141640))) (node (node (lf 95118293082253) (lf 169328347856916) (lf 1892521) (lf 16912539772)) (node (lf 87971199090824) (lf 140200551833775) (lf 2072701) (lf 105565196386356)) (node (lf 1335331) (lf 15906611405) (lf 3227943) (lf 15033172047)) (node (lf 129205167038635) (lf 68725987057693) (lf 3539301) (lf 129205167038635))) (node (node (lf 5436088337) (lf 11585104751532957909034) (lf 1024109) (lf 126454038577176)) (node (lf 10478164982626875818004) (lf 565315) (lf 17114587327) (lf 1695926)) (node (lf 3557072931) (lf 6510223377) (lf 3375413) (lf 139652339056726)) (node (lf 8707709976289488486540) (lf 1826911) (lf 3424627) (lf 8707709976289488486540)))) (node (node (node (lf 4630814725) (lf 3288719401) (lf 53332690051153) (lf 10469212167)) (node (lf 46730922074117) (lf 106115557073053) (lf 69826438291503) (lf 98967321215016)) (node (lf 12819095707) (lf 5436416071) (lf 3449251) (lf 12885549120)) (node (lf 100616656707747) (lf 14899929238) (lf 3424585) (lf 100616656707747))) (node (node (lf 79791760533807327459983364) (lf 106114751766697) (lf 23891312676) (lf 13422878792)) (node (lf 118208171548823) (lf 69823216705567) (lf 1666398940255895602) (lf 102266124582956)) (node (lf 53330676293649) (lf 128657491869900) (lf 3375385) (lf 13422420040)) (node (lf 11342766245) (lf 14832853147) (lf 3162463) (lf 11342766245))) (node (node (lf 253969) (lf 103366241058964) (lf 7449960491) (lf 92369177608216)) (node (lf 32437539397651) (lf 1581121) (lf 1711436586065690716) (lf 13893009460)) (node (lf 11208532131) (lf 663631) (lf 3424553) (lf 16912449615)) (node (lf 1053937981860438178) (lf 123709890977949) (lf 3457383) (lf 1053937981860438178))) (node (node (lf 10805715081) (lf 104466222637210) (lf 8389500973) (lf 94568469331996)) (node (lf 121506572230805) (lf 5167980613) (lf 2089153) (lf 15436529766)) (node (lf 29139809902597) (lf 5704933395) (lf 3522869) (lf 138553901154406)) (node (lf 3288719399) (lf 53332690001951) (lf 3219847) (lf 3288719399))))) (node (node (node (node (lf 1335431) (lf 7449468971) (lf 105785658228184424395685918) (lf 3473789)) (node (lf 5570207763) (lf 106115557187757) (lf 68726792233005) (lf 10469531676)) (node (lf 1302559) (lf 97926090784102505085681668) (lf 3162371) (lf 109963645616186)) (node (lf 3557072901) (lf 51132995510293) (lf 3350935) (lf 3557072901))) (node (node (lf 1122439) (lf 35737416605713) (lf 12986944728738600452128) (lf 11543830572)) (node (lf 83418980732527781374738436) (lf 139100905906333) (lf 202317522370640) (lf 109962437656616)) (node (lf 1318945) (lf 13490512069) (lf 3178765) (lf 126456722931776)) (node (lf 127005875364007) (lf 6510272585) (lf 3342667) (lf 127005875364007))) (node (node (lf 900803498022609030) (lf 3959857203) (lf 1612349146650951718) (lf 14362001415)) (node (lf 1253401) (lf 106115691405471) (lf 8389615723) (lf 117659287601196)) (node (lf 88521223381137) (lf 7315497029) (lf 3277083) (lf 126457259802696)) (node (lf 58827831877675) (lf 68725987057755) (lf 3490145) (lf 58827831877675))) (node (node (lf 1695889) (lf 104465886920854) (lf 1941613) (lf 105563317338136)) (node (lf 102815008792731) (lf 1441187619047604256) (lf 69826975227967) (lf 138550545711156)) (node (lf 1400995) (lf 1827023) (lf 3244331) (lf 123159530176596)) (node (lf 11068532859376786292748) (lf 123709890928797) (lf 3408241) (lf 11068532859376786292748)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 140202699612375) (lf 3383707)) (node (lf 29138736029715) (lf 139100906021045) (lf 130307833036972) (lf 116558702215196)) (node (lf 4228112411) (lf 56630687899719) (lf 3252619) (lf 117660227125306)) (node (lf 99517413531813) (lf 14765695124) (lf 3473729) (lf 99517413531813))) (node (node (lf 1122313) (lf 4362477609) (lf 1925351) (lf 1491079)) (node (lf 117110136348821) (lf 1564735) (lf 202317387923504) (lf 117659019165736)) (node (lf 53330676293663) (lf 12175328519692063703106) (lf 3162383) (lf 1695811)) (node (lf 26940786663461) (lf 6510256153) (lf 3342673) (lf 26940786663461))) (node (node (lf 42334217805837) (lf 1482805) (lf 15503777959) (lf 15435874311)) (node (lf 87971199107220) (lf 105015911309487) (lf 8523833435) (lf 139649520484396)) (node (lf 106113677861009) (lf 14832738501) (lf 3522845) (lf 14228774996)) (node (lf 96218878664867) (lf 68725987057749) (lf 3391845) (lf 96218878664867))) (node (node (lf 1187857) (lf 104465886920854) (lf 8389501035) (lf 116558433779736)) (node (lf 1286173) (lf 12953575601) (lf 14093884496544902398014) (lf 1491011)) (node (lf 2751766563) (lf 6510223437) (lf 3457325) (lf 123159664394326)) (node (lf 6936768500368374268044) (lf 139103053717661) (lf 3539313) (lf 6936768500368374268044)))) (node (node (node (lf 4630618117) (lf 1450033) (lf 9371954918371161129118) (lf 3539327)) (node (lf 29139004497941) (lf 106115557138605) (lf 8523735143) (lf 138548935098396)) (node (lf 10805829783) (lf 1035941177416278150) (lf 3326211) (lf 139650460008506)) (node (lf 56628003282983) (lf 103367511432038389123694614) (lf 3227973) (lf 56628003282983))) (node (node (lf 40134926016521) (lf 97318524526761) (lf 23891640388) (lf 12886007872)) (node (lf 116560313417877) (lf 69823350956079) (lf 1007699) (lf 139649252048936)) (node (lf 53330676293661) (lf 1794255) (lf 3326223) (lf 15435874371)) (node (lf 1333091880732508168) (lf 6376087579) (lf 3359067) (lf 1333091880732508168))) (node (node (lf 112710479126669) (lf 1387137825643986964) (lf 1646761) (lf 17046683655)) (node (lf 1269787) (lf 140200551833759) (lf 1711436586065690716) (lf 12080144436)) (node (lf 2617548835) (lf 14832738445) (lf 3309863) (lf 15034081376)) (node (lf 102816082649251) (lf 68725718556749) (lf 3359079) (lf 102816082649251))) (node (node (lf 5436219409) (lf 11585104751532957909018) (lf 893005) (lf 138548666662936)) (node (lf 10478164982626875768844) (lf 581699) (lf 140203706269886) (lf 14228570196)) (node (lf 29140078370853) (lf 101553310987325458780586000) (lf 3391797) (lf 126458870415456)) (node (lf 8707709974640019669132) (lf 69825498701915) (lf 3252619) (lf 8707709974640019669132)))) (node (node (node (lf 1105927) (lf 4362477615) (lf 6510338129) (lf 10470088732)) (node (lf 46732801155093) (lf 139101174472877) (lf 1144045712696983758) (lf 12215189544)) (node (lf 14966579355) (lf 5436416069) (lf 3482023) (lf 13893107776)) (node (lf 100617059377319) (lf 14430027926) (lf 3162443) (lf 100617059377319))) (node (node (lf 79791760605864921497911300) (lf 97318390276241) (lf 195720318058532) (lf 1695751)) (node (lf 118209782161559) (lf 11732417495893935505438) (lf 8523800679) (lf 105564659515436)) (node (lf 87046200935750735069642768) (lf 5436448837) (lf 3408153) (lf 13893173320)) (node (lf 11342766217) (lf 14967070875) (lf 3318163) (lf 11342766217))) (node (node (lf 385041) (lf 12617949348) (lf 13355992209000642732074) (lf 94568200896536)) (node (lf 50031738724379) (lf 35738356162593) (lf 208915598770268) (lf 116560312827956)) (node (lf 11476967587) (lf 647239) (lf 3457321) (lf 16913129596)) (node (lf 1417261) (lf 139103053766869) (lf 3539303) (lf 1417261))) (node (node (lf 11879456905) (lf 855787295844155546) (lf 7315497005) (lf 98966515908636)) (node (lf 88521223348365) (lf 5704851525) (lf 2072801) (lf 16912924796)) (node (lf 3557105701) (lf 6107619411) (lf 3359035) (lf 139653412798566)) (node (lf 4228259887) (lf 69825498701855) (lf 3375485) (lf 4228259887))))) (node (node (node (node (lf 1327238) (lf 4228243495) (lf 123710025195735) (lf 3506557)) (node (lf 82814444134824463330082835) (lf 106115557187741) (lf 139104127639725) (lf 109961632350236)) (node (lf 2214846491) (lf 117111747322053) (lf 3187075) (lf 12482895930)) (node (lf 95119098552483) (lf 12544200348022960848916) (lf 3375425) (lf 95119098552483))) (node (node (lf 1237127) (lf 4362477613) (lf 15101321437) (lf 12080021511)) (node (lf 99516339658901) (lf 9298023808194401697964) (lf 202317522370608) (lf 11274936360)) (node (lf 18144022470681) (lf 13490512009) (lf 3195149) (lf 138551351017536)) (node (lf 8486285992611741450374) (lf 6510272537) (lf 3178833) (lf 8486285992611741450374))) (node (node (lf 900812294115631238) (lf 3557187619) (lf 1612353544697462822) (lf 14362402902)) (node (lf 2214797321) (lf 140200686117051) (lf 8389615707) (lf 123156845821996)) (node (lf 106113677893785) (lf 5167947789) (lf 3326235) (lf 138551887888456)) (node (lf 58827831894059) (lf 53332555816989) (lf 3514795) (lf 58827831894059))) (node (node (lf 1433759) (lf 12752183462) (lf 893035) (lf 10201096216)) (node (lf 120409073885339) (lf 1441187619047604256) (lf 69826438225983) (lf 139650057355316)) (node (lf 1351717) (lf 1958095) (lf 3309867) (lf 126458065109076)) (node (lf 11068532859376786243596) (lf 123709890863261) (lf 3441009) (lf 11068532859376786243596)))) (node (node (node (lf 4630585349) (lf 11745452199) (lf 140202699579551) (lf 3408255)) (node (lf 46730922074131) (lf 103916399599773) (lf 1957999) (lf 117658213859356)) (node (lf 6375596059) (lf 98530627489893313900199942) (lf 3260675) (lf 123157785346106)) (node (lf 94569275629730) (lf 14295793812) (lf 3522881) (lf 94569275629730))) (node (node (lf 22541666164741) (lf 3288670225) (lf 1892515) (lf 12482723847)) (node (lf 98966516727957) (lf 35738356244527) (lf 1007735) (lf 123156577386536)) (node (lf 35736342732825) (lf 1695949) (lf 3211535) (lf 14227767363)) (node (lf 22542605918217) (lf 5704851481) (lf 3391829) (lf 22542605918217))) (node (node (lf 9887797112474236461060) (lf 29140480991253) (lf 15503777959) (lf 15436144742)) (node (lf 84122707067016) (lf 105015911309471) (lf 8523833403) (lf 12215287860)) (node (lf 123705863905425) (lf 15906480325) (lf 3178785) (lf 14362001487)) (node (lf 102816082665643) (lf 53332555767837) (lf 3424613) (lf 102816082665643))) (node (node (lf 1140957193) (lf 104465886920854) (lf 7315742765) (lf 117657945423896)) (node (lf 10477894764999764770828) (lf 12953575585) (lf 14093884496544365527102) (lf 13423263816)) (node (lf 29140078338083) (lf 6510223433) (lf 3522861) (lf 126458199326806)) (node (lf 8707709976289488486564) (lf 139103053652125) (lf 3359091) (lf 8707709976289488486564)))) (node (node (node (lf 2483200005) (lf 3288719405) (lf 1843297) (lf 10200743943)) (node (lf 46731190542357) (lf 106115557138589) (lf 7449927727) (lf 139648446742556)) (node (lf 12819112095) (lf 1035945575865442438) (lf 3350935) (lf 12885450816)) (node (lf 10846892702916925472774) (lf 14899929286) (lf 3211591) (lf 10846892702916925472774))) (node (node (lf 40134926082057) (lf 106114751783085) (lf 23891640356) (lf 1105987)) (node (lf 1237015) (lf 69823350956063) (lf 1007667) (lf 98967589650476)) (node (lf 35736342700049) (lf 1925327) (lf 3424531) (lf 16912449603)) (node (lf 1333091880732491784) (lf 104576584825608357357961242) (lf 3473755) (lf 1333091880732491784))) (node (node (lf 112711552966797) (lf 1387137825643986964) (lf 15436677288) (lf 17046757502)) (node (lf 32437673631771) (lf 9371810785588751483038) (lf 208915598884972) (lf 109963242962996)) (node (lf 2885984291) (lf 15906480269) (lf 3375401) (lf 15435874383)) (node (lf 129205167055019) (lf 68725718556701) (lf 3408231) (lf 129205167055019))) (node (node (lf 9731940489) (lf 855787295844155546) (lf 892973) (lf 139648178307096)) (node (lf 88521223397525) (lf 680003) (lf 2089213) (lf 14362787926)) (node (lf 24741763391493) (lf 5839167571) (lf 3424565) (lf 138553498501216)) (node (lf 8707709976289488437388) (lf 53332690034719) (lf 3449251) (lf 8707709976289488437388)))) (node (node (node (lf 73735) (lf 35737416605737) (lf 6510338081) (lf 11274616839)) (node (lf 29139004465157) (lf 103915996946589) (lf 7449976913) (lf 102265856147496)) (node (lf 12819095703) (lf 44535120437257) (lf 3547567) (lf 116561118134336)) (node (lf 127005875314855) (lf 6510272597) (lf 3195211) (lf 127005875314855))) (node (node (lf 92919001391241) (lf 106114751766673) (lf 1892455) (lf 1695879)) (node (lf 118209782210711) (lf 11732696719070832476190) (lf 8523800663) (lf 109962706092076)) (node (lf 106113677910173) (lf 7315529805) (lf 3424537) (lf 116561655005256)) (node (lf 792726454291169416) (lf 122060556427418) (lf 3342687) (lf 792726454291169416))) (node (node (lf 9961593105864873607174) (lf 12617949332) (lf 1941739) (lf 98966247473176)) (node (lf 50031738740763) (lf 1441187619047604256) (lf 16980353213) (lf 117659824472116)) (node (lf 1351843) (lf 778319) (lf 3522857) (lf 17046683727)) (node (lf 26941055131685) (lf 121510733455517) (lf 3359083) (lf 26941055131685))) (node (node (lf 11879587985) (lf 103366643761306) (lf 8389501005) (lf 12215091228)) (node (lf 6936696433977169445004) (lf 4899512325) (lf 2072769) (lf 17047142526)) (node (lf 2751766533) (lf 5839151123) (lf 3522875) (lf 139654889193596)) (node (lf 7449485359) (lf 69825364451415) (lf 3391869) (lf 7449485359))))) (node (node (node (node (lf 872488965) (lf 7449468967) (lf 140202833862871) (lf 3539325)) (node (lf 1220629) (lf 103916399665325) (lf 139104127393965) (lf 10469629980)) (node (lf 4228128799) (lf 13691846853) (lf 3195139) (lf 13893058618)) (node (lf 99517145063587) (lf 14765695172) (lf 3408193) (lf 99517145063587))) (node (node (lf 1368199) (lf 3288702993) (lf 15101304993) (lf 12080701492)) (node (lf 117108525703317) (lf 9298023808194401632412) (lf 1657385143260282928) (lf 13892911144)) (node (lf 35736342749213) (lf 13490495625) (lf 3244301) (lf 139650862661696)) (node (lf 8486322024707295297670) (lf 5839069209) (lf 3211601) (lf 8486322024707295297670))) (node (node (lf 24740957921293) (lf 3557187603) (lf 1892551) (lf 15033171975)) (node (lf 10330320810210796666888) (lf 106115691372719) (lf 8389615675) (lf 126455380754476)) (node (lf 123705863938201) (lf 7315628109) (lf 3391773) (lf 139651399532616)) (node (lf 10994736874783114616866) (lf 68725718605909) (lf 3539297) (lf 10994736874783114616866))) (node (node (lf 1695903) (lf 12752183446) (lf 8389501035) (lf 109961363914776)) (node (lf 119857371906203) (lf 175926222913568) (lf 14093884496544902529118) (lf 12483739706)) (node (lf 24741763391523) (lf 1712209) (lf 3391789) (lf 138552693194836)) (node (lf 97318390292621) (lf 139103053717709) (lf 3457393) (lf 97318390292621)))) (node (node (node (lf 1409392645) (lf 12819226791) (lf 9371954918371161194702) (lf 3441023)) (node (lf 29139004465171) (lf 139100906021037) (lf 7449960551) (lf 123155772080156)) (node (lf 4228112407) (lf 127008023060679) (lf 3285391) (lf 126456320278586)) (node (lf 1368103) (lf 1761367) (lf 3547567) (lf 1368103))) (node (node (lf 40134925950981) (lf 4362477585) (lf 1925283) (lf 12483354682)) (node (lf 116558702772373) (lf 35738356244511) (lf 974931) (lf 126455112319016)) (node (lf 53328528777241) (lf 1794253) (lf 3244303) (lf 14362001475)) (node (lf 1333091880732508196) (lf 6510157849) (lf 3424597) (lf 1333091880732508196))) (node (node (lf 9887797121270329483268) (lf 169328347856932) (lf 1892553) (lf 16912449543)) (node (lf 87971199107208) (lf 140200551866551) (lf 8255135803) (lf 102266661453876)) (node (lf 8265006124671624773776) (lf 13758931085) (lf 3211559) (lf 14362992726)) (node (lf 102815948431523) (lf 68725987057741) (lf 3457381) (lf 102815948431523))) (node (node (lf 3288473613) (lf 1531963) (lf 68726792478765) (lf 123155503644696)) (node (lf 85837127537679366701088780) (lf 869299194305052832) (lf 14093884494345342271550) (lf 1491023)) (node (lf 3020202019) (lf 5436416017) (lf 3178801) (lf 138552827412566)) (node (lf 8707655931444491223180) (lf 9298167940976811278492) (lf 3391859) (lf 8707655931444491223180)))) (node (node (node (lf 4630683653) (lf 35737416622121) (lf 6510338141) (lf 10201653272)) (node (lf 29138736029701) (lf 139101174472885) (lf 8523735087) (lf 94569274638376)) (node (lf 10671579287) (lf 1646665) (lf 3416479) (lf 109964048269376)) (node (lf 10847144907794593103878) (lf 122060220711062) (lf 3342663) (lf 10847144907794593103878))) (node (node (lf 79790579942186610048679940) (lf 106114751783081) (lf 195720318058532) (lf 13422362631)) (node (lf 100615985504407) (lf 69823216705583) (lf 679987) (lf 12215222316)) (node (lf 53330676293657) (lf 1925339) (lf 3178773) (lf 17046683715)) (node (lf 92919941079177) (lf 14967087323) (lf 3490139) (lf 92919941079177))) (node (node (lf 112160656195725) (lf 169328347742228) (lf 7315742763) (lf 85772107743256)) (node (lf 50029859676187) (lf 9371810785588483047582) (lf 208915598884956) (lf 12080242740)) (node (lf 2886000675) (lf 1695823) (lf 3408169) (lf 15436734566)) (node (lf 129205167022243) (lf 68725718491165) (lf 3424615) (lf 129205167022243))) (node (node (lf 10805715085) (lf 104466222637226) (lf 8389501005) (lf 92369446043676)) (node (lf 88521223397517) (lf 1613893) (lf 2089185) (lf 15033876576)) (node (lf 3020234789) (lf 6107603027) (lf 3473717) (lf 139653010145376)) (node (lf 3288719403) (lf 69825498701911) (lf 3187075) (lf 3288719403)))) (node (node (node (lf 319495) (lf 26941055115281) (lf 6510321745) (lf 11275395112)) (node (lf 46732801187861) (lf 139100905971885) (lf 7449747505) (lf 105564391079976)) (node (lf 14966579351) (lf 4899512329) (lf 3178761) (lf 117660629778496)) (node (lf 100617059360931) (lf 5839167561) (lf 3244363) (lf 100617059360931))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 1612353545167495238) (lf 14227767303)) (node (lf 819742003801809030) (lf 106115691405495) (lf 7986798679) (lf 13892943916)) (node (lf 106113677910169) (lf 5436448781) (lf 3522841) (lf 117661166649416)) (node (lf 1400875) (lf 1810525) (lf 3375457) (lf 1400875))) (node (node (lf 1302673) (lf 12148048020) (lf 15906726059) (lf 12215058456)) (node (lf 10404368998033204142098) (lf 175926223028272) (lf 139104060407996) (lf 123157382692916)) (node (lf 11476983971) (lf 909391) (lf 3162411) (lf 17047347326)) (node (lf 11068262641749675245580) (lf 139103053766813) (lf 3285391) (lf 11068262641749675245580))) (node (node (lf 1812111379) (lf 104466155389082) (lf 8389500973) (lf 102265050841116)) (node (lf 8117414157133615939724) (lf 5704884293) (lf 1843393) (lf 105565599039546)) (node (lf 29140078338053) (lf 1744981) (lf 3277119) (lf 29140078338053)) (node (lf 3154468903) (lf 69825364418591) (lf 3416479) (lf 3154468903))))))
set_option maxRecDepth 524288 in
private def p2296215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x91c12281790a110aee27484a50432139c2528111045a14c415d45078a0e000248bc1bf08c607b2411c82b01a6181c139857d8b1e15f22bdc60b0af501f603e8822922b1eac2b887bb8c161eea489c63302ba0012488c4e7121f0fc41ca490d8f5a095a2e9c60b0ba610fa1cbc0bb072d242e012802704c524260bd865890d30a3443442c5858a09da483c3ff07fa1faa482c05d0a5617dc2a64903813e13ba480c0b908120e5a47fc493088123f626084d691f722042c845318a62017247cc70d0e260fdc38548f7851a23d60e8827691e71e4412948f18c9a0012477c3b7072923b602080ce858f0b241638068880f231c3c9423f880e0e5211bc23f046d23ae413826491d30b44169806891cf02ec06748e5810e0942471c2d30ae9238601280048fe3099c13280250fe1237e1b684aa91bb180426b48db84ca066c0348575816e099a277c2510aea13bc26b48d987e20e6246bc185039e07aa46ac24304a9234e26084ea8a0717dc28180008b2717cc2c945218be61482468c79d0bf515563ce8554919f131c2d1c3d109ad0cae2d1832a919b0a1c13048cb82f606d2410c26904ce083c41048c9852a0962463c4b5118b1364461c5cf0869206e17d84328ab7206c2ad48c189aa22fe3ed84aa8fcf06643f3427581c609d245ec30b088915be11e823500d108c6118856f00b922ee26a88b98b9e10ca414c4d30b9f20a42e7453f88e2135229ec5f50a79147628e853e8a5b14b402e48b7861610fa45ac0a904b922ce055825c916304dc3bb48af80aa07ca456c4750a2f145c2c3451b8a36156a455c05d0b4a17dc29545cb833a099228bc5170b951e6e3cd81b48ab317d42ac48a989f61dda453c1b505ca1e6e3cd85588b3f167c19548a5825a0b82451c8170aad228605d839a913f0bec21d489d88ea10d244dc22b05cd226611282e6912f02ec1334895833209922d0c1750369143e195850f0b411ef60a087bc912702ec13448918f460b7a2e5c5cb08691f5625a84b10fa9223e09b87df09a9166e1b58371065601342cd85f70a45223604d82568b63182c2d8488b857e09e2444c3b901cd221e140825a8a0b01c40d781b5040a017429585050a9a169409d803506e514de02e82bd0a6314c42ef857e8147000405185030bee14da202c4050729221605b80688f831f042bd4883885a0012440c5050b360caa43fc0bb106921f624983f709d921ee1178371095521e626084d490ef1eb426a44ef8bea180208dc11b0776104a276c4ef095a13b243ac4cd04e121ce25884b509d521c625a886f88721e3c1274147828a051c39045af8bea16ba436c1cf04ed21ae25a84d690d32174034886781c60b3413c485d839a2172432c377078e0e12431c493094516762ce832a90c302ac423485f850e09e242ec2cb04ed216e071827c90b3073c13e42c3814e211a160c2c10585215e1fb84ea90ab08cc034485388fe136a428c2ab04cd213e3e785fa8fdf1fbc2e9484d857e099a425c29104f121261678266908f0fac1c54845885e0ce2421c4fd0d61210621c85cf0a3615dc12b483f8312098241ec189100d151e2ff85469077202412b48398316201a3eec2570ae71f742b948378fba172a41ac30f07351f7628b87dc90671304418c47f09a920be3d3843a905b0f54415c4c709ad20a62f48602904f0664002435584a61e3c21c405783d607b41aa805685870b0c0344825804e001240ec19b1039208e1058821822a01a240fc19904d1207616382629037146c2bb454b8a3a152a2b5c5e90ad508de11b80689033178c40bc5ff0b9520560c3825a902710ec408c5cb0a2e178c25547ff88fe1ffa407c3d101e5159e2ff85668ad315d42fa85688f4f1e9c2e5480d8c4e00123cbc7970b95202e1df838690131e142c346238c4600122b0c5f90ac1201e14f825a900b1e9c2a348038c821d2c03448018c6600123ffc1e5086e15a42e6c5f50b991ff631780048ff71b4427e86e28ff31d8c27b87688fab1f5416f47f78236039a1a5c34b060d1fd600287f382ba096a3f8c15900091fbe30585e08fdb125424787eb80ba0cac29685f90b391fa619b83ee8fcf0994134811d01811f962c682e68fc70bdc1c647e187c60e2a3efc7a305cd170e2e285c28fbb161c17347db8bfa178a3ecc4a509ce1f5e3e785e08fab182427447c385ca18263e186088baf17d42eb47d389ba09723e8c13305c51f3e30586088f9b175c2fa860e8f97112413247c9822e02fa3e3c49309491f1609682e68f87182c2c245798a3a15e22f6c4b909ae17b43e0c60b0bf51efe1ea84d68f7b053403447bb8bda12e228fc05d007614ac2fb851e8f7302ac13045338b2e145602e85150a651ede0b9824e8f6b060412747b382be069a3d8c24302f6093a3d7c13705c11eb628c86008f57090c12847a98f460b823d3c5ff0b0d1e9609b82e109ae1e8e2c385fd8bfe17f23d0c18900091e7e2e4879d8c16174a3cdc5f50b111e66000805d0a0e17e429647978a2e161c16e479580d6142e07980f1009e036429385098002142c2844793849e1e4621a878f8aee1e362f485ce8f17090c127458d8a3a16322d6c5ff0b591e26000832b0a1217cc2cf45198a3215d23c3c4c709a9144e00085150a251e162ff85728adf14ac2fb856e8f07061c002478182b600121efc3df07da0ce23bfc22505bd) (q (ReplayFast.packedGroup 6 0x72e0e581ec93fb08a44fdc13505cd27e6347829d0d8927de14a82930cf127d61e9847709a527ce0b2843493e3089434b45a1891e10fa016c02d0b4127be09a851093db00b40be81b493d706842f949e9836a054c0d949e788b2071a0bac1e103c605d402648ab91560dca4f2c75b0671278e158895e8e971d2c19c49e1844208ac35d49df82f610d24eec6410b3d05ae0b5843493b705e44ecc509132d275e0ac826493ab04cc17049d3835e002c0d949d1856224d24e7c35906be12a24e6c129055e0b82297c217055a0b7a1e0c37707820fcc29749cb86be0d7427349c985ea1eea4e1c4cd056e125c27448b19162270c35849c7875619624e2c4b90c1d270e354865909f627061d586ac937f11cc2cf495b875a1a8a4a8c2b1130d22c645887110ece25444ad4973914606c24a8c67312a225cc110822b0d921c94149895492e719cc4b9872513021de44dec44f129526ee36489b9831217ca4b9c9730ce526de0c78264936b090c4b0495b8ce61d9c371809b0e22256c3be84f909ee1c943ba89a1845604dc4ce495b8ce61d9c371809b0e22256c392822b0f560ac44d0495b89fe256c3ba49b38aa2065a4d8c4930976139a4d7c465086926b6248846509491f6624987d893570bfc3f5424180ca017c12049378fae1292458c8b1126d26a6404824e934f0ac445249a58ec608ac09b82e712f7161c3c287b0926f1c2449b866a91f723ec181493789fa13ec27a871d0ec61da409b82b104560b942c287cf130e1d94227892c916322c449b41c383ca078402681c31102148a458c8b112f5268e38d833892cf1eac15889669343202416f499f8ab606d24cec5730f55259e40482e0916322c44b349338546137a05ec0bd073522c627a84fb013608ac4588932933716143e784ec933305cc3ee499785660ad428848b18f561e142c382df05ce0ac44584995899a0ac442b499384ca09a408e80c0932304dc096868e931f1bc419c493789f625ec49b8932931b05640d2493792f624dc4b3498b9032129205ec0bd08260e5249bc93712f5262610781a4930b133442b4937930a24da4a1c3ab0ee524de27a84fb128608ac27a84fb126e16141d587cf0eee1dcc4c3c4cd12f1261627d89850756059436f8177100f201c362498589f62614227892e930b08ac27a84fb006a06d428d858b126e250e1588938926f13ec49b82e5026e250a4c1c3ab0ded25f617b843892f719844be897a9027088423a836d1025260626682b112ff0b7c304897892fb13f427a86630cea0ac411582df0b0e1e14484878a92f7197433084fd09ea198c33a84cd056213f427a897b0cc608ac33a849312f218442da84a508c611d432d829f09bd25ee27d866f0ce2113c1d4866690af12f442b49798976124c2744977831217c24adc95b0ce525d617d843892e713fc4a6497187e60fec3f5496f806a06d210fc21f008e07924b6c4fd12d713d4393496987561c724b3c3ab1255259649a89638b0e1e143db4961813609424afc22b05bd257623a889e92b70eac3b349598ef2255e21685f292ab17cc4a9c18904b525463be894f89ee25361d5877492970eb43a24949875619ca4a3c671128b10b42f849438dbe20f42fa4401874210024a0c44f0e7d24fe1b587ea8acb00042b281c6927b059412d493b87561b7a49cc3ab0eed24de49a86c5026e08ac1724935843a0b7a499c3ab0e1924c61d5868e925f0eac3a0492d875e1cf2495c4fd125313ec390492782ee10d2492c221095522760bb889c92470894255492187a204cc078491f8d4a1a843cc491d8e621d443238798915b086c23387ea885313c421447b3830a06641348265016e0b2c034803d047606f22bac2bf05060bbc2ba856e8c9308e41774645859e09fa320c245048e142213ac0e3059a09ea11ec2cf04ed08d61418235047a0b0413a80688c73136c26a83c907ae130c2cf461b877209f230bc1cf0bd1182e0e681cf0b0601a22ffc50908fa167a2fcc1cf100117de0bb88ac8a0b041c28245f58c9200122f9c651000917c630b80048bdf18ac00245e98c8200122f3c6450009177e30d80048bbb195400245d98c3e00122e2c639000916ee31e83388037006c00245b9805200122dbc0270f650c561b0831486230d84188431386c20c4a2c1c63d00090c361ad82f3061916062c185808a8b160c2a245298b0614a2000c5bb000114362ef850c8aa317cc2a8459d8bf21672283c5f90a0d14962fc852480bb17dc02e455f8bee157a2a0c5f70a81163e2fb85b88abb163c2ae456d8b1e15b225cc5f5097102162fa80848b3317d42cc45358bfe14d2295c5c50a5516d62f485e68b6717a42ec445b8c16116a297c60b0a5d12e62f884b88a6b17bc25c445b8bba116a1dac5b5076914be2d983b48a5716dc1da40858a6a021202ec52b00b91446297805c80031444000450d8a1a0002282c3590a09166e1ac859a8a3f007428f4197803e065a0cac01f032910061ae840086070bc4181403b803a00ea01cc01d007100de00e8036861b0084186437386b20dca201c35d0805246e16784f2808b008c02240438046010a060c025018102fe01280be8f6708343d941a5804e06920d3c027034d104e1b1841289370d9424d441186c61042207c363081d222607c888882370d8c08d47c9804a1f2248cc8970d19240e1ea89028a63) (ReplayFast.packedGroup 6 0x113c34e870f08e22a7c2f188170bfa10cc21a84d509b60d0400c84c3098a23ea47cc0bb073213c4133470994ea1c441e583a90e06114c227869d0e1e11c411584db0c02180c2e685b5086621ec25282ff092a2a82164c6ff11f213fc38684f90c5a198438183a907461c2438580bb112e0e641648413136f0cbc1db888491f318b433086ff089e1c3c47c8a9d151518b653a871108e218b23fec2e7095604d41b9462d94ea1c443fe84db0c021734303858d0c5a1c341d7870308a61a7454d86ff122304dc44d462d94ea1c443fe84db0c0616d4303855d0b1a17ec3e7862d0e0a13fc27b86ff0e26244434e8a3904561c0c25282df13fa085c01a8493132e06cc4f489b28ffb26dc3fe86fe936f0efc53a871109f213fc389870d10f20eac30087090b9a0e1c17b84328ffb29d438882d90ffa13dc38988790bf6181c3e7858d0aba244434e822b05ce0b7c06282ab136e06ca488ca750e221304317845308a21c0c189870f074e12ec24989110e151ff61df8a750e1a14041d283ab075e1c2c3848703070e0c8c3fe839502c213c41324aad810e0e2a555c4c10a7d2aa62e784da954f02ac1c543f987ee0fe429b4aa58152097a551c22b09ee1c4c2498a36953f08ac2528495095621ec1b58aa10b9a2a7a550c62d0e0a10cc51384350d72059400c817b0d9e097c12d8087053a19fc09983d109b6181c2c6854b14860b8a54fc4ab0c02107c26d4a9d94ea1c4425f847108a61a7431687050dfe2a6c2e485cd0f9e179454e84f90e252a7624984c105752a6e53a8711144e10d435c816502f61b3c50bc29304b523e653a8711087a2a6c38584bf153a114c34e847109fe13e438988f909261304273860d0c22205c2d98a16953b10f454d870b0e0613fc1d1870c953729d4388862f09fe13e4386839b0e260c4c1928453019e1a740a28a3907a219fa54cc1a104d92a5e24384de952b29bc3d740bf87360e5408f80be9527124c21f4a9180ba148c0264a8189922a02546c2b304360b924dfc465137d2a2e05d870a9513124c4bc84ed099225c2540c4cb0fd529f605380d094eb1b9c27d84fd0dfe13d453e8a810e261c3453a844f0e060ebc5458661150f112c4494a7b87b60e2a53ac70f092612ec53a839515160fc438184ed08a6184c308869d0b1a16d41158a7a94eb1c3c317830906262a2422985db0d3a163411582e5084229d2540c7130e1a0aac3738a870e1e124c389870d05561b9c543870f09760acc15a862f0c5a1c043828a810bc22a3418483131512114c2eb869d0c1e08ac53a89ad083624fc547c4cb09cd2a3625d838f0c5a1c04382839507e22a2c38184530d3a08ac25489ad06e224fc24e84cb0bae183c2734a8b875e22843304a818e261c3415586e7150e1c3c25d879d0f9e2a241ca83f11502139a544c70f061210fa543c44f0e060ebc33080bb1142112c1354a81895a29fa53ec7130e1a18b438087050e1612f41d18703089e114c387869d092608ac3738a7d05560ad41598a810c2228b426484cb127e12a4542c5e115071e7453f493f86e224fa540c493097a16cc53fc9b7088129f6249887d0c2618442c685b514f70b9421084a894f3080429b45d38ba6172253bc133084529d653484a894e70db42544a718266027c1738a6f90120942536c475094929ae09b82e494d31fbc21f4a6785ee0e1a532c4850671298e49b8a2c94c308ac4b7434b86960e2a52fc32f060d1e6e3cd82e694bb1b9c26386fa897312e43004a5b82560b8252cc0cf019a050c0594a578246034252ac2e30956294e2da858a94a31e8c26a4a4f85c220244da4a4d943e1aea523c20d148d292e0c18252949321b42f94a4782be07620d6c1ad0d62114c4a54a45931610ca4a6c18b050e096a29cc60912a106b64a684ff09ee1c943be83ad0e8a113c3bc812d0456124c37d84bb075a1d1404a8539148a02d406387c5005616142c3858b0f3a205c2da843f09520c241b381ad05ee0ca2522c26704d20aac0c782e5088216cc2c545398976124c11585390a7a1e742c4844105ca28d437d4a4381e203cc085804f0a4a14b2299c78f11191276220843f032614ca0d6c439086606b424e84408a6714cc1864a41814e0e2a442c307070d068e163826504ce068c442446d88da249a51fc37b06fa1e223efc7df09b528f614a867e9477139c3eb84a294731304227870f08e2134c2fd86010c061e742e68a178b6a285c21a4a3790f21f6e3ed84a4940311c40bd888d0aee1e1428c85b50b0e18045004a35855626da519c29d04b606242f44a31944e11fc517c78d0c061352516c4bd07ee139a515c4d50fb6128a514c47102f613543d6824e941b11c45064a2788fe249a512c9f914471b142a2c25b031217d222bc27104e6115c06f85450655288623c82211181287e14e8a1a8f8b08ac3e2412581aa049407847ed895612941b8836b0fd928761e58a1094330f2c26986010b9a286250dc25b0312200250cc9f304b5285e24984bb094a06ac2204a158daa113c3704a1388e20bec45d47a587961e92508c4c7026e08ac507c7df09ad2836263822b111d282e06d83c094131d04187876a940308ac50084a4820b0abc170810504e5281e10e8a05826e0b9a10bc21705660b7a501c5610a5928064fe84d509b60b9c16f84c3098a0f4c09482090fd527fe180817d0871))) (q (ReplayFast.packedGroup 6 0x26c4184890e975f08f437d4b9b839e01541468b9a936726cc4cb485b8d62216c42a4bad810e0efc08045178a2e257a5d5c4931635215600188d7047621525d4cba70e4e2e843724ba7898225e4306881715ed2e963588aff0d652e8e3598b210d5d0c56194844f06292e864af8587102e2a2a5cfc22b0d312e7611586ac973705740f94b99875e19d25cbc15d03d5015642c8054972b1dbc57f877097271c845c8c3a30e2d29962438a6480ab015442247b983121ee2457c6ad0d460e8c35540f990b203e45c5884485af25e4370420b841608d416b40f9839e0a341a588af070e03e413e48af839e0a34183834d02ba22ba5c7c28d10d92e36238843a97170c141f483869713024c09687dc970f12b426a4b858ca613dc3234b838e4e13dc3904b818dfa2dfe27b86f696fb19bc27b867496f71e142fe886b04a11fa619887e8931f0f6c1f3898e96f302743204859851a039442c4b77845a08644b84b758926262a5b9c2fb10252dc628c860110f12dbe1d486ec89b311fc26c4b6d875e1bb25b5c6f5074e1bb25b4c42f0bdd056e0ad85ee88bf117c13b46178c2e09da5b3cb2d11052c4e0528b1282d305e40b48508920b241409d4b65874e1dba5b1c8a3113d2cd63b7839f0e8928fe1d78774883712ec20d481382ee204a3d9c0030f650aee4e582ba915b08bc456441f86b2107a3f6c9cf0fd9282e1788b3487f30d741fc48d186be234249fc359127d1f6625d87d8920f0d74483497186ba25c2281c2f10a050bd617a8a3e923f187448f4821965a20823f3c0030fcd133e2678a0a8783132c1e04b61814a17c2225c7070671009e013844a862b00a418a431380520c4a5afc2df05ce0ab409c851096b70ddc1bc851316b52d760af81a496b7165c195830d0b412d662ad824e94af0b9c0158a5696af021c3f141d183a209f25aac1890bb92cee23c8b3a96a71b545a8c3a30db9107e250841e969f20542ee487188e221c252fca5f070d2d36012802907352d2e23a8ad91032218a188c02906212d2632687e711e12d1e15f8264968b066c165826496870e1c1e586da96831e743e78441146a21f259fc45106262cf61ca89b70179213e4278986967717f426d4b39965a001259bc8950be12cd617c82fd0f112cce134811d04c9136617d84d8963f0a2458f4a55826e0db452a4b31902a17ca26cc8b909b129a653484a2963f2c7c26a4b2f871a0e2c17b83bf15710d2e1a5838c965b009401382689657059412f4b2988e228bc57b4b2789262c8a592c265104f009c4134a858976124c2388b21094a0aac5424a638926298a591c5350c1a28b224cc4bb056612642744b21898211c455e4b1f898e0b2258ec8150be92c6e2388a369633206421a4b1794661b0258ac1870c452c4e144825c9623061c2ee4b0f851609e2579caf304c92c360c385f496171c7c11286c296132c1c112896d0e492c1e36484f50d952c1638e82250d812c0e14a825c96031c8c11286c695ff11c42e7c5cf15ed0846177821115952bf638e8afb89fa1d9a57cc92b0ee92bde238843495e311c42608af095eb12ec47f4af3833217ca578c4d315df12ec5774259853a0962577c4930f3317ec3ce8440883f24fc24f845a83ef04e416d827102aa07dc3cc4117822e03020e2c59f038a144220bc417083e28ea20dc6030b6a17ec3e7849310c6106c2734aed8bb22bae0d08268808b0114067444b88960c4a574c5cd08692b9e35486ad15cb0e743554ae3941219bc570c3ad0ec52b7e04f80930cd5168e26085a28d131a2419c4add898212f423889370922125c26a87030bf60da41b787cf120e13aa2ddc5bb00091ee614e87b895b705ec123808b04a509ae05b826a95b311d456bc18108692ace461883287930f24559446b84ae093c047809d096a0914435850909aa0f241eb846a957f060423f8abf049d25f64be83868a07140c2c883028227034408980cc90830e2c1c3808705ee210256ac5510a2107f60fe81f908812b4e0b881830c82141c568c08f04a12b3e0b88508959b05ec21d4acb829204f40344ac9902e289a563c153049d11be261846f09a908fe11f845108a60c4a55acab505bd173e2e78878958b18243d74ac388e21f7a55acab50b0d24de49b84e8948b11c45224099811a02642834ac181561f8255fc4b509a92af64bc8493126d0b2616486e69577029c1c44ab99172136a55bc145014e032a55ac5fd15550f0e1e18ab3898a135a558c47709b52abe26b84d5068e0f0c2cf4aa3845606ba550c22902720b9a54fc221117d2a7615a8a929537095c12780970c812a4e29685110a0e19040458250951711c44ef48bf917e136a235c46b0b3d21c60bd843b10e228ba53ac17b035d28e615982b50fd527a623389e8915b086c45687eb13d3130c26a48d1892e12443f5453184ae14c4128470b86da218a384c08704bd1c0e23888c08c5f11c431747018bfa21e2317c84f10f118b6238870511a221e21a0c4bb15250b2616483410e1a1c0431686610c5e1c0c38580bb11420c4c22582688e070b241a0870d0e021c0c53a871109ee1c4c2388a750e2221e430085cd0bf61e7426087050e1e114434e822b11820c6c2194705897a124c45b470194ea1c4422784530e1e1a742388aa2868329d438882c905b218b433087010e0a1054280870911f21c2c1d1870308a6) (q (ReplayFast.packedGroup 6 0x12c40bd847111e51d4e1d6892e8ab715dc3c6889c87b320d425d83d914121de40bd87530ab6113c3a24753810e026c3a94a098976282455784fb0ee5156e25882530ab62982451c8a314c1282655784fb13cb10b42fa46bf84561afa1f2ca3512bd0f6625d8a0909f61de4537869307ca0f6421589e495c312c45ac81b494132abc25e84bb09c2030c3b987750dee28245708a6f0d1e0fac3b58ae3017929be258809314de1f12570c3db15c1282655786f7097a1dac25d877309c2282447780bc955f04dc544c22b02f6258a541c22b12c5262e1c5876492c712c44d482e6906b12b42588a288eb71d9c34983e907ba2792344c3eb07b60f9c344475387161d9a162c42d11c220d2031c2c50eb6018c27d875290b3206c40c84a2908b0a3c26f475f85420cd23abc551132d1cae09c871b845e0b9a383c1450c911bc6020834a858b0b1438d806310891b6611289628d4f2cac59442c5858a018c27b875286c3086c549406380c60d8435342c5858a1c1c3af82b10db10b164c5872b05561bc43af82c50eae12ec249847110f22a0c2fd472b93161b663af84710982018c35388790bf61f3c4bc84510ead18f62388b868c17131c4184583853a0cd2235c2ff08650d9623b83d709b50d8e0a282ee86932de412b4335814a0972031c0630de10cb62608a2880c7160c36c836306ca018c3af84f512361d6c383834900cf090c5144063865a160c36c863d00ce018c19a846b0eb613ec27e87530e36216415582b105920a4413b82650c16291a35fc95f055618ee132818f14e911ae2c186d906af05ec57f4333918e0952196c5830db20cb419983350d121afc3ad872b0c760d5c0bd84710f22230c23546bf865a0ccc19a86890b061b6427d84fd09ea1d4c38d875f026608ac17385890ab229d442c8a350de1160e1998335065a2a2438d822b0b060b143ab86bf0eb60a8427d84f505161a243a9875f0e0e04cc384c2b10f86261a35fc2c50eae160c544871b045618ec1ab8333066a0cb42388bab0ebe13dc3a9898b0e0e131c5188b2909aa230435f816502fa181c301837106d60a742c6854b0b6a1a2425283d10266125417187091485262e1b1836512361bc22c1c1a90b06262a544ca890526160a544c4f90ebe13f43ad84c114621afa4c5c25b02ba06322c1c58304b525ae249822112c711e451b48c9814a2322466caaf011605a244fc7d512c60b7a23dc47b04e921ae249822b1635216611582df0b1616d42c485590b0e205c3c285850f9e1cac31d835702f6232c4d6824f04ae21cc1228247001210d41f9851308e60caa422c4ff0ea51e3e0558b028b0706242c1474f8bfa135239dc8171035112e15882e086930ccc19a8363065a0d9426384c10896246c3af42c5885a160a13ac21d02e60782120c7a310f108d60bd89df0f1e1e2a108c42d04ea0b1410884fd0e35084627e896b0482000c27e86d10e2a1c6431880f50d761c8c27d872109260d240cc8211112a01ac1558ad9047a2d2c2e4821504690d2627e86e8846b1f3c11a42c584ea10b4162834909f61d4c1b0c36106c60e543a783a308a61cea1a4c845085e0d22422c0f5052209041f684fb09be118c1a6838708a6211242ac18f1125211616c8845092621541128b050d7a206c2e685e50e161b1242ac4a50bc6205c42a823d0d82206c35e48558db6206c36a48458d8e1b8458087650ee61d0c0c0889f10230db4408449b8926126c36f86c50a2f089411e449b89262d4c24d823d085310a4361449b85b20894585842987461af21a4c291067203940b1827c858b09d41a480f505890d2627a875e866313d43bd42c584ea0cc40cc82c4866313d437e42c58482099416786e50d96089456c84750b9a1794229874709f612ac1b6877684eb0904216875b0ef203d436486e3058a0a14392827502c2099437d423d88ea08f2162c2410dc61d6c07a86c9085a1de40b1827704ea1c9415f86fa84eb11d411286fb059e1df4249823c84830a2440a423d93162b6211ac36b151108465998b4500d1082e44f85cd0bca0db425141f387961f7a0f5c2df01f31e8c41940f5885a015203ecb75086901561468bb3051a01540e7807d04ea215411e8845066207a4001849b01ea254c07c847103e503e6146816503d6084c07c8b21174d07ce2688ba50a2e07ca07ac2bf01e907ce5d4872280fb211419881e9051a000c0e7805500fa08d416281eb02ca126c07a82ab174103d60e7828d00aa000c11a81eb02b2084203ec845051a000c0e78055171e082c03e80f5030a21540f980e3175d03d607a869a8417073c5cb40f984262e8a07ac1a9108a03e41468003039e015442c818903d607cc12083510692233413b827d01ea0294105865f0de60eac21486f690b321640bd86cc90b30a340e7805510b207c42318b9b0dd12166146800300aa07a443686cd055601f4374895f0b0e1e142fe824f04ae2eb4435484590b221125d3c28d02ca07ac11a817b0da12e8637c8ba70df92c865db8ba116421b925dbc17b0dc12ed60be830117192e6e5d9851694cb12f436e485b877e20a20f4c28d039e01540f48b968f8f2dd44ef41e9851a21640e780551736299423181e90f8e216a5d7c35101fd1f1e109828d0f8e096c37147c7839e05ec21a85cd0bca10b43bc8baf0f8e1df25d9c2ab10d92ec63ce87cf0682) (ReplayFast.packedGroup 6 0xf6446e8bdf09ea138405e84b10ce62df422986670c7a11c41d48607177219aa541c3a911f3114c33348e5965a23a446d48dd88a213d45d384b10c7a11c430386010af217342298433177a0bdc17d8bc511ca0e321ecc4e309ee138c1ec8a8309ea23e446e4aaf80c2053a46ec0bd095a12c432c866f0ce624241278bbf0a3223743354a8389ea2aba46ec3cb11b928a622786bf87521c5a1ecc3d909c613d45438a8287b32b9c541844f0d7e2f5c1ec86ad07461a8a1ecc4ad09620f641d18a290ee92b9e27a84e28d7f12b425886bf14522b9a5f1cbe3073a0ea439f4be38ec20e8c39e4a73807e29ca0fbc12b03ed2f8601f806894e7050c06846bf8d7e1ac23edc7db09a913be1158a7289c7138c2778bd98dfa12ec37c4bd3877e0f2c1e886f3148219f2271c4e317a62f645efc0bb17bb0e6c5edc45108a60c4a5ecc0bd08a22f525e9c45106a92b8615882c8951304cc4b349638e4610b440044e389c610544b186b3106a216a4b1c96309762a243bc88350d5d2a264b18a83097a2a1c3b788350d552a0e05e8659106a19ca4b1c4fb09c521be39384bd0e3d138e27185008d7f12c43b3874502f60bec43744e3817a138c5ea835501760e6c22a8325019e048c35f84bb0e4e2a2435946bf84961abc3918bb71505138e2718a8709c613444b186bf0eee2f2453ec39d0ee11afe25884bd0ec21aac3b5871f0c861d34397817b17a6093c28d85190b121afa4b1cbd7097a1c9c3598777045605ec4b18ae1024604cc0158a7d0d292f5e355876b0e3e08ac0bd896315c2048c099802b14fa1a32271c0bd0962196433786750cc62424115824f0aee146422785b50b12199c53984e312bd2a1e54388a086ab0d5425d84bd0ed92f5633a84bb0ce12f4e258858b0aee257c3958251049e265c048816897a307a42f84bcf890e0fb426f4bcd912a23c25e5c9e50ee52eee07283388eb70dfc344875a975b06844c94b8781ea2ce259fc42d0bb12bce2168b4d00092abe5d68ba6919b1d1c297c4530d650f662278745106a24a2083ca6f170502f61ec80bd095a12c42978107119a1fe2083c1070a5e0eac496c453125914be5dd83d886ab0d543bd43d9817a216c1ec83ab17910f6605e83d90a5e1bf21ecc0bd020e0f6427a84510ef212fc3b7845306260e542788af287b3114c42d84150caa2cfc3b884bf08a21dea083c0bd020e0f645c04a6f89fe22a627c877686ab12fc3b84107817a0f641aa837f10b6134445484f909ee041c5c148a990b62e1439b875d0d661ddc27f8a010e4d216e53788a90ef90d5605e87f906aa216c27b8bbf0d590d561aa8a6f89ea13dc3ba43d9875629bc42d84f907b220d434f43d989a212c45c383d890b702f425686b310b61da2537c0bd17920d5427a84f90e4a2abc3584355817a1acc3be896d02f629bc34a83eb06a92f263b484f50ecd2f1e1128a04978b1d9425f876097870bdc18a4bc18e3e12fc3914bbf895a216a5dec743097e1cfa5d6c83517592eee2588b8788e22e1c3038bb98af22ece1288baf810e2cba5b8cb710d452eb635784bf0d552ea625f876a974f1dbc25f877896eb06040bd869696b30efc21148cd92c2146446649f58592240e07a85ee919b180429f452f89ea1bea1ecc3d90a5d041e0838b588a5f0eac3544107895a12c41ec86470e621d443b18775173a258448185190d1e162430089fd12be0b9c26a84d713d227d4155810708f20f1c3f586c50a5e0b2407a8b7487b312b4258813707b20eac11587490c7e1cb44478a0512c6119c2c387850bfa233412843d98ece08ac1ec4ba3875e1c5a5d0c0f50bb1156e2ad87b687bf0a8c1f584df070e121c183406380c60f7a07ac06301e901560318054846f018c11b41e980c607a2565c0631595068e03181a28adf018c2b747b380c61eca19cc063067115d60318574858f018c16348e980c623a246dc06311b5208603188208f7b018c3de486980c621a2160c063058101a603180689737018c07a8004972f018c07a8800971f018c07a85f281d303f408083b901d12de61d7874496eb242c002495b80c61a5407a85dc91e701ac4cb4573844a0f662b98960817b02f425d83d90eca23cc27d877908e212c443c87ad12c123ce25d83d90ee602f41d5876487b312ec25e83d911e60b1405e845112b61aa25acc9c10d512b8e37c84ef885a17ba05ec4ad09622d641df80bd15c60f841f186fb09de19f2571c0bd07b212ec25e88f30df2030c57140bd96b212ec25e83d911e61384590831716ea0c4c1ca83b7084a02f25bacb59077e0f6425684b108a22dd41f083e30d6219dc277c09309dd2dd622884bb07b22c841ec8b71875e1ab25acc4bb07b22d6437c8b6d88a21a6a5acc4bb0716021c2588b5916e213ec5b6877896e32d641ec838b010e13ec25884510d622db62388b7104a12d6627084bb07b212f44798b21062e2d6435783130736009459f4b59897612f41ec88f3070e13845908317060e0cbc22380bc964324a435784530e8524a6228844f0d4523ce35584510ed90d56258838b070e021c17b835490b705ec42d43d9906a0f6242dc8f308e2021c21a885b07150f661ec8b21125213fc57c492992521c92590c3d909762d641d78b2096b328243914b21889e2c2e38b84fd0e892c0e176826695c71bdc05f830f16d9282627e877891e7)))) (q (q (ReplayFast.packedGroup 6 0x71e054834a8227044c3af87d10a6a16fc38e86bf0fb2071a3e8c0a90fa60e2a2dfc1130ebe14d416484cd05621f4422787d90b7e215c309858d102604cc171839d04561aa2409c39d0d1516fe2df86aa8fb302ec4508267064a2abc06747d18f862a1c5f147c3862622845f145bf85621db43468951045604cc3e1453596720a2c3f9411382261402166c3a30e3d07a63928a310d75044e0898c050e3e07a42278b9083d3044c0f48c050e3e0fdc368869f0e4605ec16686ff099a090c4d886130c1a15e440b825588720bdc1c6808704a90b36391869f02f623cc2e4843515b210e423186bb05ee0a3c5ae84df059a17e413e8889071907a608986d10e3a07a437f84cd048628a439184930a6a1c7c1ba8b228a6b02ec45083090682175c30788d9136112661898b9311421c7a0f4c1130e3a28a438e8a59038f0e7438f41138a02044c0e38c050d560e8c49441c78932044c60286ab0d32187435086af092607a416484cd0562090c4c286130c1a18442be88170a6a16cc1388ad906fa11040ff8157032a153c2b08507038e060c4d741e98d5e301445786ab07ee29cc47986770b0a16fc2e485e102662b6434b828f10ba2d7415582cd05c6008c0f4886308660d9c5e141e988c612845ac84de822712646028113087a07a436e83a3142907a60f4874d859218ee0bd8bbe83d3126460281130586301422781e907ee08ac0bd8b8702660b9c34485890556156431d41e98e9a190c397873f02f608ac1b681e90d1a301c09985d10bd60b9c3cd89af095212ac2c38033092e11cc3c289710692265c34441e989a2029c46e82f703d2204c361411382261b8436e8b9f07ee2a8c1648c0b099a0ac430987d90b1a118c23a86b512661f4433d4aa38dc22d4c2498b9f0dba29cc33d813311e616142f082e3094a0aac23a8b5d13c70a3c35a48f389262d02089c11305920ac44f18c150ed9044e22a8beb14e6044a344c2e10b0a161c3e7878510e6093a089c3f704562a8c32587330eaa2edc34881330d120b9c3ee879b0c26161c043802b0f0a03440898ad1049e053c47988729547124c0bd8bf1055609940c78aa30aaa11025f8c87d0c12257a539cb2d014e0a444338a7316ba0b2c0344beb8eda05ec1158493047a1b0c4d4c28f16ba0aac3ea89a912bd278e4c286130b1a278a5c3c3a30d0927461158a848933140424c86a913a20ea449449d18d522b943578a5911420b24184895113a2184224ccb67093127462d983408933304c24c8765073a1db224ccc1713a22e1c24c839d0c7e1cb43a4868b092608ac5f585eb0c261294254887d145a0dc419e8bf489332cb434687610e9a190c3978133013e0f344cc849917e21b0a60bc2c9182b08ac4c049d193a22e1e36d839d0db927461488b5d055627440438c0f170e1b0c1ce86c093a32cb4148886716ba0b2c0348143170e29cc06889d1085200ac2c4821d02e615640da4c138176296403c88a10592021c1898325099a0ac4067812312ce2e7c3e182d6980f15e42c68c070d19274621489d105920a445ae82ab126930462c6857917cd303e0b9883b1269303605a8aea98171b3c4ca86dc97670ac45d94c09850e1b22603c74d0c861cbc5f34beb8af216343a4863f0e5a2f9a344c5790b1a192c399875517cd015602a88f088570dfc2158689071507a603c81e88237046c1cc4be797d62b465f3824715a12fae10b8be905c22fac1734c0581760e6c05d85b902c209a252cc0bb07362cb44c4826904ce0c4c0cf8159059a01a40118a590516096a03cc0bb019a032c03c8820980705ec12b493387d624ca600c24517ff0d0c28146898d121a2a24cc13305560b3416582e100d216142c3806b0f9e151c3c280f304a2095c00884b510e6190424c83fb0a212ece121858d0af215f45d982e0883b10741704bbd977a112a5fec185037a08cc11d8068955f045455782d497f71ecc2fa4bf98a0e153c0ca4bf7830e17a25fac4c9099628e24c4c2691312099a5f9c60908952fc61478b5c93b308744ec4b5d84ee0994106c20d16b92fbe02a85f297c3133412187ba82bf057c5f7402380462f820afc26d02be09da5f7c26d04ee08340d24bed843a0b9a5f5c229132d2fa609381310a212f9e0b4834897cb2f4c3864bd78d8a2f4e07a85f486930d241274bc581ea17a25d9c78b0f560b7c0bc8bb283ef07dc16f4bbf93c62ef6404878a97732e3c36449d985be16142c387cf0f0a21cc3db40818102091405089d8933308744cc4ba782e62e9a5d9c09103ed2e9e3c5880913a12df60a1882096071da425e876095771a5425e868c94cb00a453286e4896302ec40f88f087b31b2414c869280a7014c08041e983d2179a05ec14b027e01a2014c3d9017a13e42588bd506aa2f6405d839b00520c4c1338b03058e00fc06744e38efa12ec3bc44b187b212c427c84fd09fe113c22884e316fa009c37b8abb16f9009e05d839b004e224a5bec0bd0cea2b9e1ab8658957712b45e9869b08e220a454544e3817a19cc54386fa896313e427e84b1095a114427184bd0d6620d65458471145d138e3b883570d5512c63be84bd0edd0f661ec84e3106a12c427b84f50dee1bec238863d0c0e15e422986ed07522ecc379483587b2138c34d84f5106a1bea0e2c4ad096209cc13880d901b6035428481c491bb0fac55d43d989c6) (q (ReplayFast.packedGroup 6 0x9dc26880530cb22d14108846103b1014e32f82ab04f2039443380eb01a609dc0df86150cca19a412583c1014202c42f889990006075c0e9812300c60ce40298068878305cc11285ad0e5616142c383c10ace1e140f0847b049e11a44ee45ad82e6089415982b5132e19043db85770ad6077c23d8a9083ef00242d681f70cc11f2e56f8a8883ef1f2c48481f70f5615c43e788f283ef18543328669014202440fb861311e507de12181f691e713344ae47cb899a1e2c5df85710cb21f3c4ae45ad8012185433286690f96195c56f8133079a27542c285870f9e151c3c285ad01e6095c1288011096a12dc122824710e613a41c2851307e612441a2832a8f97002447980090cb61f2c494866092bb25e44914929974e196411289811247114433847cb8012196c3e5865715be303c483ca830cb11f2e137865b09a21f2c0b989070cb11f2e3bf85870f0a16143e786150cca19a412784b510e625e41f986710f96114432c4907842217c2479c4d117a1237623884da91b32d5412d4259814a09623e1c8d90d95020e04187ba801300243e186fc91b321b42ee485787aa1a3a3e1c0090f861bda2bec1270691041626689511302184c117821b0b1a15e42be82e104a2041404f89048f87140442b80810012221422987c2916f08bc1a4488597b6114c1ca839b023e104c197c32f07b622121a4c52d0a222b4c1a4441d87961072457cbdb0729107620e88fc83ef16342bc857d03ed222623a836d124521fe229868483ef133422581f70f1521a60508a4a86bb0d7c1ae84ec90bb124c11e481188ea0894408895c90af020400486f31063114c5b740818102002437b434b889e0d2a409c2e70fb32cec2c347c38dda0e8c37a40818102140213ec5870bfa20c2040c00901021a6a073c27701ce09f2304c34d0915020604087d100121b34004808102f621045b4898e8b8f05742ec40818102002437440818012020434d454393aa18244c3441d8bf6181c3e7858d083a234a286c8d1150213a2070c3a90d45020604080090de6171c1f983fb0a0218ac09980e10d9a08ac08c82c9004e0b8c2c287cf130e1f6208cc28b0fe9039e08c80e681c30f3437586290266027c4b3822b14e21f741738245048e05e42c3850d0a8e150c07080f08b8f002428085c70d9a1f0c0adc2ab004e0a2c13b815b04b51f0e3e187d98df2113c5b747c382661bbe115849313360b922e3c3cd0dde1bac3148133013e30442e38613084608ac1b88a710fba091412389db10e51d361d48742865b0cb43bc45b98d6a03d4406408180121bcc33e87c3001214043af86cd07e602043a686ef0dd618a413785b90f9708ac49a8c0f12ca227c2c380a1048a190424b84910ace158e2b1859f039211ea3e1c0090a021d7c36687c30103009c2dc817b0dde1bac314808108ea174449347c38dde1bac31489d90f8627d435b47c3899a13ac5d986128f4f133416440398366274c01c4229907a0012098c22902620b923cbc7a911f904e610e81ea810316342bc8bed049e095c09c80808f072e8434b46bf85fe241a24cc4990d7916e648186b6893303d42e2402785621b9a004c0270caa1ddc393804100120094372850109a20b0c34a8133093217740cc8895103e2ccc15580c917fa1b2c584879715b112660208009046b114c1a54009808200243e885008013009c3bb8009150e113c24c87708013009c37280410eee1c9c359837f0ca608d434a81330b720c5c115817b05ce1e6c3ee85870012023c3c28817049e10d460084388b73009c3bb8747062622841d18770846b009c02086b3046a16e4280832711b916e60138041014e01e43b8877709330e8c3a342358082029c01387270dca034428083eb0469005e12b824f087210d41228247002e2ffa020c0270ed201045ef8771073a1dda020c0270ed2126402080270eee1da453e88a109370c941894041804e1da402084998eee0e741d4877110fe1d1a020c0270eee1da4020849914fa02ec13380cf155e14d4280449980821d7c2804041804e1da437286b30e4e1ddc02086950266027c1ce87710a022964389822b133901063bb804114f908d60918143046a1b2c5f687a715b108d632a886905461c4c26f8463046906ee1b38314808302ec5be80ce804f009c0dd802508a6114418988a10a0220e45f187730ec61d043b586c50e0a11d439d85d4804b009402081c6804b02a4066825f004a1e0a0ddc0270376114c22884988377009c22881bb17be1dac3b984530e821c1424d85d70c1e25445fd870c8a2f2f7c2298b528377009c28b80410b7206ec13480c9069516e6013851700821f0a28bc027165a114c5ef8517016e1afc1d18743093616e42e246bf88a61db424d85e70b7306645fe4517903e179c1d185c4867b124c28b4113903e16e2013c50102261c8435680270ebe1f4434787630a6a1c3419e844f150e1d041cf876a867b0ac4266822b0c8e1d443b9849312a22af430986110b1a16cc2da82e3095204c4093833d0d7e0c5c1b985a50882064c02e46bf8ee6124c3a08313114222dc3b5402782261ab4390822b0dbe009c2278773092630540bd823d0e1a26a4362402782261ab439086df0c8e1d443a080270ed611540bd87cb0556257c2c285870f9e1e1440b824f135e0914123887308720ff450545bf896a1e4a089c1130a01) (ReplayFast.packedGroup 6 0x11c449b8491092e04c412f816509aa23042fd86070c021f3c2c685cd11a60b8c21d83fd07fe01c44d5413186ea1ccc32584c1010e029434883d50f7e17ec30386010f9e16342d788d302621afc1c2489981762bb2433cbdf08a20e7c3b6486589f62d9c3bc480585f611c45178b8c90071a1441986bd0317062c12c47cb85e610fa3dbc28705911e861e384d68eff13ec02345bb810e21922d6c17708ea01f228fc69d051219da236c1590352063216ec0a504bd06c60bb846d02d606c40f081c9003a280a0efc28b181105fe35b883d0bdd012602480f983162c52024c5ad0d2d011e0ef85bb09c20b641bf80530dbe03e43ba80090cde0a844c880470d5a012416e40f983be138416c837f00a61b7c004866f0b7605fc36280f909c20b641bf805303be1b7c2dd80090cde011c024817f0efe1b12024c17f0d8a1d4415582b105660ad438686f705160a243ba868f132213041ea809509ae181c2c6851d0a960b9c07982230092099c05a80c7075a147a0bfc28702fe0ac438645bb89c20b641bf805303be1b7c023804b963a1ab2023c1df05b21384004866f06fe014c36f85bb009605fc36281a90f421dd4150868f012a011a3d0c4e105b20dfc02981df0dbe002433785bb009605fc09c86c48f2f04d4296417f853e0a740bf87748097077c27082d906fe014c36f893d09c20b641bf81df0b76012c3ba813903be17d40ef86c509c20b641bf805312a61b7a2ddc2d909c200240ef866f06fe014c36f82b10e1a16ec145828705121dd4362868f132213043cb45bb89c20b641bf805303be16ec36f4797843a0f5450741f784b609940ac85f483bf138416c837f00a600240ef81f705b2138400483ab120d07de1d5879703ee059416c84e1001219cc12d829f02ee196a3cbc4d109c21e0e16c85008e970a245984623853a255220ec29d0f42096a0fbc4e105b20dfc02581f7001225220fbc4e105b20dfc004841d05560eac0fb8b370cbd185e143894d04b616b60c485d88ae70ac45cd82c883ef014c02581f7001219cc32c83cb0ae60aac158865f0592099447e86070b1a16b432b813305ce087432d82870b7916b6144825d04b605645b045738096002420e867287db03d42f841f78012077e1d5865c809700240ef81f707da15cc2d6804b025a0b7641c84510d8a1dcc112898105ba0b242c3828b102e096c23a89f28b5b0aac15886f708030b2414585ac809702540758617008f03ac2de828b0e1a133409686ad043a0b742c385470b0a1f3c323873109a222c427483bf0802049407980db008e012c46846178d8a0a7c2dec0af04b916ee15582b10dee0b242d6c4cb04ed15ce1f681f70d1e0a842b1c25b02ba17d2265c25b165a1e02243c6b7120619f223dc7830ced11a640a894d0c45001e0038a9088030b9c40280f087db0eac0ef43c188a21b820fbc1df00a624ea0efc00900a619740ef82ab0562197c16482650516096c0ac85f083bf014c004866f0cba0ea433384530cb2077c12d844f05420a2c33886570a860b220efc22b0012113c338807d08ea25dc32d41d9840a11020e9c4871345014e00480530e4225a4331417f8d1e26441ea879681cb1e145bd8251078e2772029c50100a61d8c004866b01ca05fc16481d30f961a2a0e9c7630cd604dc22585850f9e254415181f70d8105fe14782910d822c140e9868a81cb014c3b1800901ca1a2c0bf87cb059105fe34587630cd605fc15586170d822c140e9417f8d16024c4ea85870f0a095c0bd86a90d1627542c387850b0a1f3c228817f04a103960298763001219ac09b80e50592112c2c287cf12a21d944d284510d5103960728053178907562658439086a11cc47d40ed8b260c0a072c0530ec6002433586c1160a03b415582b1056a0acc37982c910ce09e413b80e503b206fc3b18bc70b0e159c07581370e9218fc0b9899904ea11ec0ef809708c62a4426f806b07da200c0ea874a81db014c3608b0501da0b244c081f78eca11445d386a881db09bc00480530cd61d8c07681d9925a1aa20ebc4530e7905fe25a89790ec903b63608763178e161c3c28567160a1d24396863f02e6227c248849712ca276454d824507e6158a029c00900a603b4337817f051e0a8c38682b103ad05fe362822502fe0b24148868f03a706045c4417f936a0ac428c85890efd03b600480530cde074c15582b1059203b4031868f075a1d0422986ad173a05ec5c440ed85560ac4164827901a60acc15a809b0d8a08940ec868f13222e242b982e702da05fc1238587123a151c02380ec83b31b1411282ab05620b2413b81bf0136191c398875101d60eb43a084530d5a05cc4cc8257026a15dc2d6851b0059074e00480530cde191c3a881d703a61c344da8a4f099a090c2b88135025215ec3e78273138613ac1d985150b7a10020ebc99105c216142c387cf0f0a258444684b512f21dcc228817b0d59074e04d83ad0e822f5c60780b188a61ab2050cbd30d1d014e1d5805280c72f3c07a88f7109603942dd4053801207dc15882c900a60a3c148865b0cae2b7c0998999120d014e15882c905561854332866904f2034c02988f500c6195c56f8133079a03c42a485470a32161c5f3890680c72f3c5dd405385620b24155827901a6196c029865715be04cc1e680f10a8e161c44c40538cb60aac32f82b10592))) (q (ReplayFast.packedGroup 6 0x2c4c18d8abb150e1a4218dcb6705b22cb40d484af095a138c1aa83d50f7e225c05d88930c020b2c4c480790b5e0564280808704b61ef41c28287019e1b1c192831b1441205647b865690070a2412d8165100914ae5ea844f0ccd0dde1bb852a8ffb0a4414786788f9b20542ef45ad86ea1f3200ec2210b59001e00e80068f9b12bc5ad477f940a1ff2286c35d0a1911b6014846c800f01b400340638522018a001c00317f91d2e25f88bc8e37029440646d9852e20521a7c34f060d153625a82508a8300f40de446b8516278a21dc47308d50246048839f848e09420f5c2450e3504ee09a822f05c9042611281ea820b242c46d40df81762142023c493163608ac0a9401b8efe10ec1cf82c90036011c36c86e3136a15c43e789511005011e00d8047082a037c32787590dc6041440140df8562133400d81a9008e1054238815309aa17ec303857b0f9e16342bc88d305be0b84084822f07821eac1218091013e09cc09d83b301be15042a6439f8876006c1cf874b0dc6200c19e86c9087a06b45f786928f2f04a43cb474b873e1b6636c84710982006c43c85fb0c0e1f3c2c6857913961f3427488d305c2125c084874a8f9b0acc15a874b88a2192c39986e1111a25840c181710e37190454987b70e351b662aa801a873f0e7c36c86728afb16342bc82df05c208bc10d857c8db3006c37d8bdf08a62cd21cfc01b0aaa006c228801b0ce21be45ef84530eda0e7c3a145558352054e2498471098221e457f8bab145617ec117821b06b21e743e788ff09d2007c0a9855488771f3400d86d900361d2c21d880388a21de221dc2c9099a006c509845308761d0a3a5c2c9099a124c4a886130c1a18442c685fd0b6a269c204853f0d921a4c14e8b308db31b64229894b0982284c39dc4510e851b664a684930db2114c39d46d98e960a2436c84688f9b006c43382c90f9a0ac4266801b008e105422984510e861de43aa864b08e221e447b88708f9b006c22989510c1a17f4266801b11e61f343a2882d10051f3626689510c1a17f4479881705621f3440d84710ede2f7c37d48f38a7e19ca433c453129a23ec58984510e761d0c43386f88e771cec3a286bd044a2eaa39dc73b0d2623cc33c473b89261cec36484c111ed227e238889e91f719cc33388f30cb5231e33b869716ea08945c447cd92f21f343824865982a1b1a196c22b0b1a1574608832d0066232a00dc04709f6006a3dbc12913dd00e615586fb13d6099200dc047003600e421e88650df5006e01c801b0f6d22ae0c18a928f6f13041c1c44f11f5006e260822b0706006a203c95f0b0e1e140bd888c8037006c20344998c0e1574455437985e210ca0d9c25b089e05940d984990d0906ce5b18a608037006c46380388133181c30086030aba16bc2e685b513da06cc0b584ab00621edc29683d305fe02642838379070923460d083ad0b89231e21e80c588e208ac26084d50c0e163417389fd0c0217342ae82b302d603140d9801f1365006e01c801b167d21c626085fb0c0e1f3c2c684e911a60b7c1708497021208bc48245bb84ca06842ec401b8036101e1158ab4803700e415584070c5209940d0801a880f08ac01c88c70cbe16ec366813188e205ec4388131080d16ee37582b105920ad42608b13089e19f437687bf08e22c6c460880505f618041b7836902ca16bc46885bb04bd231e5b38038915703140d947d786e6129a3dbc031006a22aa1c1c9cb0fae273a01cc0390df600e434d803910d61be201cc0390d620e0c35746238d321abc24986b109821a94350861d09c211c45d28a3710f2060c0b8822f043617ec30387cf0af22a744bc43838926130423884d50bf61e743e78979055629fa01cc0390706192c3aa87330ef213043ab85bd14021b82072c5fd13d203922dec691045616f4144829d05921b1c09cc2b1027116f612d88f1031205643638265055607aa1c1c0390456260416489d10b7a1b8c04d83828b7b030c1bf85ad0d92077c31185bc8eaf1f143d187be820b090c1588104865b08ac10b895f05ce0ad448240398072138419686990c3a1a9435886af174a13042388bab02e221e4117821b0bf61e743e788ff12f215563ab8194865b00e42708b2d008e0cb433986e30ef205ec1158493177e0b241f28079172a0e7c3a286bf059609940c7846d8882155453a43e5810e0e0e0bd82570ae214643ce858907ca23fa196c03913a21b845db8871065a11c446381318f220e0c12b40398072097c0b2813115fe1ac2098c03904ba240c03c81310ef208ac60a85ad03be0b22098c25d04be21ac09882ab05620994164828708d900e601c86590c3a1a9435886af014a130454286770bb21efc117821b07aa05442fd8af1032a1f3c2a8899712f100e64838903014a00e4449826505561edc3bc822b130216b416486c903be25523dbc4c1026201c6115897e807300e43bc85f3045616b40ac89810d921edc12d4039831e1304435864b0eaa1a44115847116360f543df88c10fbe125c303807117d215742908038920f0c5c22a49038ce6274433848fb94261a8a47bc47105f622e43df48f3906611fc44fc6010b9a206a39dc40908ea1cec2f14409844a29b2192c0bb04ce09a4107874300460c9420483968d7f1ef406580d1016e008a21dc42d0b8904c626086af0c961d54399876d0456) (q (ReplayFast.packedGroup 6 0x19e42c6828715c20b7a1a1c3af0dbd04e60208343005e0e9c09c4369874e00ba09cc6dd0d1a22cc144829d059204e43614343805e090623882410f890cb61968741074a1cfa196c3af074e1daa190c0ad07150106020802900361d9c1ab84e286330ebc3b1417f88fe2aca020c04102fe12ec22880c50ec905fe00d876708a2011c3b24041805e010406286db0ece1aa4260817708e21b04519868b14a21f12020c0c50e7a1d9c3548471114610d201cc47114c21c042ab4037869e0c1c1a681ee80670acc4d9402f806e01041a1817f0052138416c8009005e13ec37d802909c20b64004845108a62f7c27d87450ede1de4382833d0bae1b24307895105921ecc2f9402f80820d0c213817f006e0c6401782d9064100be01484e105b2002420a837f09f61d6439a864f0d621de4543844f00721dbc3a2822b02f60b7c19685870b12184c3c28559049e095c46581af048a091c43987d5005e00cc10380a307fe0d2218cc04105b20d0c0bf803706320c8601484e1001213ec37d4319887a00a427082d900122cb427d84550d6205ec1158493177e11b4388818f07ca099416586be806f01041a1817f0632114419086f90686114423888790c0217342cc85fb0f9e1ccc3aa864b0352114c5ef87430eda00dc1558bcc864300a42aa431980820d0c18c817f06d211c435788790bf618043e785990b9a16e4350861d0d4a2a1c22786ab0d4600dc15585ba806f130401488d309d22b741ff83fd092e127c117850d0a220be42908b8d030600dc1c8832086d30d5c0bf431980820d0c0bf8029008d05fe27082d902fe002418c84fb0dc505fe27084bb02fd0c6618c81a902a60f0218cc6cd09c22e7c54286e1142a2a1c53286dd08e2130436b86d30c4a2c6c26a88c115ba124427285fb06d20dbc15585b114720dec13380b506320e4a213c343084e00a400d84e105b2002427d8767097a114425744bd8052006c16c84e1001213ec3b38765097a06a40a944bd8052006c27082d9001213ec3b384af86ae1aa2213c0410803031436d43438082100433983430cb21974014801b084e19aa22bcbdb017d109e270845309f612bc333440188ae0d0e32e84010ce625140d4890909f619bc014801b0cd619a433286150ce2109c1f58657182217442ed85eb13be10e41a181330456124c57a87dd09de0644047809d0a05109e014801b0cd606a44848840880319740d48ae687db0fb4330434b82ee11d441789348083100402084e105b212f429a834b084e00245b68bd8884f02a427d84270d610d2e27082d909a214041a580a9084f0e2c378842701a10d2e0a980a906961aba2dcc69b02a6114437c4535880212f402085350fa21bea18ec47502ee161c2c4858b102e15642da8437036a0c74255415b82b61bea29ac401097a010443580a906961be225ec0c500821bca200c65f008312f420080c505b214d402080250fa21ac2020c4e10d521d9c22884fb0eca12ec0204535818a12f420084c109c614ae05486a689c71aa422881530ec912f620080c509c219ac32c84530cce115c33984fb095f19bc44283a30cd9115e32c892302a712ec0a9440188ae10040d480c509c20b6425784bd09f602043e88765150e2c0a25ec0c50802115c25787670ef202a41a544af89c20b6425d800909f61d9c054825f137200743644457818a10043358673128e13ec3378b2d0456218432b81330e1204643304401880221ac06284570152097c23ec16515fd115e5b38764880321ac4a34347868e115a1c1c021003e11121aac47d08650c963b780bb0ce50c6e2308163086106ce15582b10801045608b8a99104a09b2062c115018a006c25d81b309f6113c192892e836713ec4a140c5803600a425d81b30dc203142288698818b006c0d980290dc608ac06282c905620d52062c1b3003600a408a84ad0dc61d5c33d80c5021216e2062c01b022a00a40d986d70dc612ec06241b3803613840d98bd916da06cc00d86fb04560c6c013835585be161c2fe863c8637006c0d986fb022a12b43ab8a31090d06ce00d84ad03660c6c22883830d610c6e0d9801b097612b427084e30d5e114c50987428367006c59684ad022a0c6c0d982c905620d5422783250d0a1d1420e81090d790c961d6811483670c6c08a844f064a06cc1d687450b8a042407a86bc8367045400d84ad06360c941aa8693021219e4143847103650d563ab89bc864b0c6c08a844f05562344132431b822a006c25d84ad09c2138c3ab85bc822b138400d8029097614ac08a817f8d9a1b845438a64822b045400d84e106362f6427d8451089e1bdc34d86ed16e605fa18dc01b0a56138408a84bd09760c9208ac52b003612ec01484ad09c2045437186cd0dc2299425780bb04562bac44b807905561c6c33d88910f7d045600d84ad09c2045437d8bd9089e284c37641158a56006c25e84bb09c20d54295801b0976138418d81148a57006c270853509f619bc1d4852a8a6b14d400d80290cba197c33984e10a562cb425682c905622054084841d0cb514d600d80290cba19cc270852b095a200c40a43258a6a13ec16c875f0f7a02ec44b839b150e2abc19247bd8eda1dac1d48940895f00a41e0869886ab0d5422888990d550d561aa8bdf0d5d045616c8b6706aa225c05d8893041e0b54280811512020c9624d80ce8637) (ReplayFast.packedGroup 6 0x1b741d2802e848f13840848782808f13845ec86fb008e1be2084c4fb0211061e5ba822b17121ff419e86908213006c229801b005e061c18b81090eb21cd432786b102f608ac5df8b8905921a4c14686c908ea17dc4af89fd042e0ad429685150b5607bc2e885eb159a12ac19d877e83df05ec2bc855d15b6093c01682450a0d0426017802904960b64260810905920a94158824303b60d5c352861d08e207bc29f89cd05be04ec2fd821b0a5a15ec3e787930ac221d4274817113cd04261ab86a50c3a1a840ef8677051a1a5c111810883bf130429f86070af21634096824705ce2a3415a88b6830f13ec0c341b1982a27c44c04187830e077c019c6e30036114c260853f0c021734303855d0ada163423886250dae189c0178699173e1f144fe821717560b7c33d816b05620ad42b9803303621ad20efc34303be0b24017801b06de1b2414e8693134e16143e7895106310dbe00d8453099a0ac41b7839304560b9416f43938cee0a7434b436f899a00bc17289a68687077c16c81db15820a9a0efc01b0512077c1368693044a2eac227869083bf0a1c017801b025a0c740ef824108a61a5a18ec01b044a0b9c2c585b50b0e17f4419840909260c662278778830f13ec200818705920ac40178319018a1d9c345829d02121b0218cc4cd018a269c3b382e58b0e17f429f4187830e0a2c20042b384da19ec14686b484db0a241438678830f061c2008289018a1a2a0c3c01b005e114c062876704821aa206ac4cd01aa0fec439827282370ac41594119844a1c2201cc1810d11006e01c801b0232046c27d84e1110904e63b5876d0a721eba08cc02f06de0c6200dc01b005e00e427d8b7080a71b6c0148052803700bc08d801b00720dbc08c82c9027209b436a874102f6061a136c22b006a0ebc13686de8273138418c886102721d0434285430e861bb42238b3c827321841d7822b006a264417288a702ca0c74403411982320c641c98139075e0f9436f4119969a046218cc343018a0c621b7c4fb00710d0e062873c823700e408d802e85672b144ca405389c2014c36d426d82f6267c3d84187826e2ef20adc63b0db904e636a868502f6061a00dc039005e0ac400d82c880c7024c4cc401b89c2006c031811b06de13ec442411b89f60cb2031c4d10366056a00dc0c300c6046c09c86a30daa00a40bd801b0e7a0e4c1d941398186018c08d82b305560dbc2708393068604e41364393969a0fac1ef839284db13ec1f284fb0d361a5c59e828f10da0c4c22688e104d90f961158035132205ec3cd4139969a076c09c83eb07270a4400284df070e10bc3044139830208945c486770c321a0c3438035003a298409c86910aae10ac3db8785010e14c21a1c4fb06850dbe27082d9080200a427d805282370aac27081b3161e1f2427d811a80c70aac06184e106de299400d83930d461b5439e86ed02f6018c1d9c68504562e221c9c3af074e0e4a031c06307d60a4442584df04ee045c22f8a4704d90e4e27d876a86df06cc5b54247848e061a1a3c18102fd088e15982b51066060430382230b1a15e41738a9b0f6d04e60bb813886870d0c36a41ef868e090c01484c10b0a27240f74347825a024c4b341ef84860ac401484c10b0a161c2bd87cf0f0a17f413988d30f5621e4415810d0766022c1a341eb8052014a0b4ca9b02d2022c2984041818a1aa201cc1ef00821ac401c802f06de060c0b881eb05921ac426682b10c9e1cd43ac845107261de4309858d0af2260409d89cd06c107ae0f7803900821ac41b781810d9200bc0f5864f0e6a1d645c78693025a024c2be82e10c26161c1c987850a9907ae1b781810d92060c32787350eb2194401782ab056a0acc2b986fb0d261144049877904ca063c57a85db0b1a15e40f5825086df00bc1b782c9056213343c585710f9e0e4e22889790ef10dbe37d84510ef20cf43648b8f0d26024c0c38257055615c4132879d06d3063c57a4041807207bc3a2802f008228fc0bd802f045629845c485570d26205c1f1897c83df00e40f78369098200a431784eb07e20e54579831286d30d5c1b4802e844720cc11186070a2215e454d436987262bfc0b8818306dd0d3644a85f483df07bc1c983690699091e0b88183025a024c17085870f0a17f4128887913d20f2412385fe86df0acc15a84c1005211c40a988790bf6181c30087cf0af217344e58379069e2a4c32584510c390d3e117836f0e050d36355845102a61db2183c697173619da0f7c3570071061e096809310760b8201cc02f018601041f280390dc6061c05f89570625061e27082d90a022b04349812d07fa1ac42288bdb0ef20e542f9849307e210940c38895070e0aac1a7830709da0d3430986110b1a16d4171840904261b240b181ee87fb1d140d4803508aa08ac09686510f361f140b2858904be14f404380c7181a00121f2c0390e8a2d940174139843a1e6a01cc139007216e21e0c6dd074a1b7a1c8c289116504e601c8041072204e21c9c6a302a61cea1c8c4e105b214041c88451167d0e461898395084a11c41c3887905ee22e209cc039005e054c061813908a22eb42ec413981862d24357403980721b54020802f09c20b64280824115821a1201cc02f10d604e4120803915e61b8201cc041005e138416c8501158211c4115803910f205940bb860704b6))))) (q (q (q (ReplayFast.packedGroup 6 0x180403189e900e21fac45689fa807700ec155805b00361bf4132818f0592131c00d8655010a1d5c1158695083a1b2c23c84d50c0e12643f240858036284c466405b80760b2415782ad055613dc02c805b04ca063c263808503b628743ab89f903ed02162638a1d04561d4439886470d8a11e404c84d480b713dc59289c080b313dc4c1403b807601641d5875080b3006c27b875c809b0eec3fb403b803600ec0968137009a0aac13687c304da046c43684f70be9013601d82db026e04d4094812d00360e84155847904de2e140ae81090a6e09e410080d300b6018c23780710b3a22042d38523009a159c2f183ad00b101360f181e10022013202dc201041211e42fd86070c0618142b685b503c607842538011067e0134291858f0806045444084c308b5016602d82090fad00ee02c83d50076025440940598076025417385870bfa018c237813b08f207cc26a84b509660e8417385870ace162413782ab00362e140ae827904ee034c0df81e303c2004402c816702120cac3c485290b0202340428175021e016c15e41098e6213dc39b405985ce161c2b382ab02ba09dc0df81e303c2004413781090272057c19585290b020164026415f8c6a1a8411f872e82bb0a240a9c69509ee1a3a09dc3d309061f7a02cc05b00b20af209cc4cb0df904260fb86f6812b089401dc2ab021202542c3803b03f60b9a04ac09500360eac09d403b84de04241ea80950556006c1d58b850276161c173803b0c0e152c07880f3021601bc29b403b80360aac0848095075604ec2c382e70a760eb43df84b3098608ac1ea8063012a09bc155813910be01c406980f10a9216bc1c282f10a1e167c2bf8521057a016408780c7001a00ea09dc3d50a8e03c4069885f023504e634b84530d790426084847b04560b9c2c388170231046e36584f70d890466136825b022f059457b4115898a0f1c1bb410984da11a2062c8dd0c0e163444d407187a62ac2031c4c50f41011e1218914808310bc19c40398a1219040b6824e80672ee4349402f902e2272013c0ad14f5006e00d84530082009c00d8033008e018c01782c500e21ab435781370182006c01780c3007203141648bf3130d03062e3825a80e300bc023801b0066009c0208063018600e403880c1018a0b24266822b14d616142c387cf0f0a1ec416b40c5969a03141f58b8b09be001422e80f509150316062843102c602b453d80e6818b0cdc23080e680e3018c0138b4d0fe9014e0ae88f080730aac15880530591009e0178027008e04e2013c109004e01c402386ad0d5604541fb802f026e1a6430f86a10c3a1a9401c80c5060d0456017811b05910316049857d152a184c439407180e200bc1d2807100660104084802f045629ac2c38817026e009c36e80c502f60fac4be407180e2011c4f24109805e01c406182ab05620b24031811504f1031636e868d02f6024c3ee4071808e00cc020802f004e018c03880c50d5a1aac3578ac510f903161bf80c100360c5c017822b14d616142c385890b161f3c40b85590b6a0e941ae872f0eda1b744bc817b13da26b40ea40c1805e2e743b986df067a1f1c0bd86c508c62efc5c482c90d1e0fac4224071805e030c15582b1059209e408b815e804f006c031802f01860304013836f005d009e017804702322794020803310c200bc061801b00c6030402389910dee009c37a86f907ee1bba013c0630556009c029c31b04ed010602382d900820314029404180360104031802f0186097422780af018a1d94519801d0d81011e27d80338066011c371813b0d61011e27082d90a0200cc031802f018a1d9c560869304b604b418e89ba8067006c01982c5005e054c00d844f008e00bc0c38109098201c412085bc830f018c15582b104ca0b240adc20d04ed046618c86ac806700cc35881190dc604ee115864f0e6a1d6400d8317005e05ec5df8b8905921a4c5c786c908ea17dc4fe821705be0b9c15a879700ba07bc2d285d10bd61dfc21b833b095500ce260802f09c20464532803306ae1a9430e86a10d5611c443c81df0bf6181c33b87cf0b1a15e40ad88d309d20b8409d83ff092e1edc54d81711155056e30f86a10c3a1a9401782230ae61a5a0a9c03306ae188a08cc02f0186006c03180c10d361bec1158119004e2ad208cc02f048211c455584870c0205dc574410982a61aba060c25b089e264c4c6899300ca083c060826680c7006c229801b048e018c0848119005e056c16482b1099a1ebc2c285870f9e1e144a88187005213ac1f88395061e1ec43574187858a1b820adc02f00360a3c14882c502b6061c463415b88d61b845e38a530926102208cc1b10213091c14582c90562042401780c30542264414f801b09a2113c26e88b1070e0bdc08c834b10c9046634b81190d5d04e61b786f680c7006c2298247021200bc09c815b078206c418c802f026e018c164897b0895056e1238109005e0a2c16486f702361bd209cc247005e04e40d881b302b61aac08d82c9051e0a44463415b805e056c031c137051e0a441d2806282b70b2408d815a830f0a3c148818680c71b0c031868c836704e415281b1848e042401786ad0dbe05ec5ce8bbf17120b24148868e8273006c1238109005e0a2c14f81b30592113c0d8813902361dca1b7c3a50de90d0e2d1809312190c661d286aa854b) (q (ReplayFast.packedGroup 6 0x22e045839e849f00a41ca840508160022123c02917c109061e88852835b289c23f882882ab0df41bd82f514160d5203fc1ad002a21d413984e908b2055403f8564847f05ec0b641d383a61aea020c387060a0102116c48103ca0d1421b4223849e095c12180930dfe0a443404219891a246c1dd804a842f02ec424420389f613d40f541d3890a074a100c0290ba6277a0fbc06b075a198a0f5c1eb0e4d07be3dc8800838b0a24340406b80d61c7405481c502761c920e2c06b0e3a02a427a84fb042d020611682190fd501ae31887190e2a080418b8453089e1a7c39182030e4a088c39083cb010211c40fb85fb0c0215ec3ce85cd144e2ed457b843302d61aec0b282ff03de09642d686ff0d02131c03585ed04921ba42898597073a0c3438f8855088901ae31986310e321c543748bc1112e0aac474806b0389020639384bb0101088e227872309ee1c9c25d8aff1756124c55581ab0f31080e100844f0e4613d439384bb09f60022100c203040213ec39242018e2e080410184f70e4e130459588048407080c38b4217801221bc03c86e884030804101c3a90e410806052868105f613dc39384fb0e4a0f5447e8471117107de43c8b8309aa136c26383d10dfe2c4c34041ef850e286a0f1c5930b51077e32d83ed0cad043615c8273021a13aa0eac2430f69028e09982e68107020c05141b380361da401d86748363036428141ad856e09c410184e8830f24ac0838aab0e490236110808c82f31e743e78af5146a25e20b1c1990005045600d84fd0d75042655383e907ba0ce42178b38818f131c59440b5898e28c2038c2cf057e1df400d872480df053405e8008809713cc27b84108093058c026827e802313d4005c1090d62004416484c70c3a1a84352806f0096076c0bc84710a7e181c300858d0af214742a585cd139a01c433b812d114a045417382ad045e14b41a485250d3213dc13386ad016a0f44024825f010e2ca407980c70866002c1a2804e80e3131c29f86070b1a27342bc861d0d421a94038869904861eac1278087012e022c0b887e10a121ab45af872b06c101c607583931165004608486b10c3a1a84352861f009613dc35681370c2e1a642388b9b0cee024c1e8807109b61f7c008860682f3042434d413b88e22cba084c0c30212061c3f38b38821305e4061845680df00ec35484e10076114c39e83af0ff1016620583bd0f920162008c1fb012615e42a5825704a2203c4908245002201bc0858a928097012c27a84f7021219dc34b86b102761ab2084c4f70212114c196818788a2114c1898395169a13c4475417989ee114c196413b87a204ea0b3c2570aee1e3457b415f90561eb43d541098d3613d40258b7f02be059c3648bc70b1616d4229810882cf0f4409d86b682bf19e45e3858b0b6a114c4448684809713d4025869709ee1b14229815d875e1af208ac2ab059e0b841648587098e1d3a025c04b0d621a94350861d022a1a6427b80390d59045623f803b0d520e4416484f7098e1ab4112888e809711d4229804b022a05745e3858b0b6a08940af818682bb1b545e38a53111104560ae8179009604dc22988b3164a0aac17085870b1617f42da8b1f0211012e0ae84f70eea1cc43a88647044a012c36f81810f22059a025c4f7009604541558b24830f237c3a2417980761d9c0ae803b05b22c1427b876302be223c36d84c7026a0b220bac18102db16fc5944167830211fc55f8a9b0c0e16342b682e705be078410087b6807311e41128bc7111e161c25a84c50f0a17f412880970071057627a8b7f0d6e05740b386cc807311bc26a84db096a0f3c01c41678df61adc0afc47f178e08942c3888f0f0a12d43da40398b3e0944045803882bb00ec34d86fb01ca11e41128a5d111d04ee3ec8bc68233114c5bc410f83022ca2072c28904b622cc5fb40b183062b3a02cc40b073100ee02c801b007624e2031c2a1169d00ee02c801b007603943728063080e1aca031c0590036105439b875d0ca6216c03180b081cb016400d84150e6e1d74329803b10b6018c05886b312be161c2fe8471113a14fc26d84c707aa046438940b1835211c440d88cc813711c440d84530e81018e01d85d10b9a1634300806280b30eac27b8059025a026c5ce84f5035a0f54561409b89ee043a038c08505c1016627a894f00b213dc49d83ab01361cc43a886470276161c3c285fd075a2234038874101ca05e4058413b875600ec4af81398d5a043e229875280b301644a7410991121d1202cc10f00b2042427b8930821300ec27b81350592131c3d28109144904d659682cf051209dc3c0825a8253131c29f411b859e0992087c10f0cee0eb443f410f8076043c14482c9098e1e9427b89f9022b089423c82df0f462c7a087c4f70756012a084c27d126902663d484d480c70b8416f812900e2018c456403b803600ec1d5885a812b0134322408d82ee06ba02dca490d9100ee00d803b011a194c3ae86e50e6e025415682af00b50256046801b00761b94389809b0e6e1d7432983ad0e8e114c359809501321b2c096895a813308ac17387dd0b0e05e42fe807101c9023627b808d0756016432387310ea20aac1a68a010d59025623c809b0036266404a8129026a29e204ac17304ea15a4446408d807613dc49d4047898e011a042cb7b0b0d016e4da85190b12) (ReplayFast.packedGroup 6 0xa54149868f0d8a0f540d6432b863a1d8c01d88a90e4104e618e81390ec50c765e5831d0eee006c390832b003a0c6c362432b860a11c400d87210982191c3a886ad163a0a4c5d5887916521b1411382150bf605bc3ce87cf15ea25e44d8819502222b5218ecbcb09f21c8418986ad06fe0c1439887510dee04240b9868f13220c5c076c22b08e21f143ef85870b120f5c40b85fd0ab210cc31c89ed01d90c6e14985448633006c3bb831383520042187c16104c907b60f6836904c90bae5f2868e84d706142fa4127855e049c170423785d609ac11b4307816e01a2182c85b00362be207ac23911ad01be0e780f501cd014e029806e8453014c11442c780a62e6a106c053041902f602980bc846f014c11b42c580a62b2a0d1c05303450b06029856e857b014c2ba42b180a60b1a152c05311d10a1602982c080d3014c034427f87aa136a002c0530009056e21e815a80730b1401c426d887a126a12cc43d16b90836441803883ff2bac01c41ed8b9600e20d3ca870071069621e820c8347068c01c41a1834200e20cec42d007106660ce803882e710f422a416988a200e20afc44f0071040e21e81a4819b10f40d340b3889200e203fc43d062501565298a0480a72cb4315404b8af61f3c2bc87ab00fe1e2a01cc27f0072012c0b481990ce1012e0ff8778807305a4338803903321de201cc0530dc200e41df804b0e1e20ac30082430b9a057c263808700a61b8401c83bf005217b40cb838105ee0e343b2404b88a61d0c025805500720efc363847909b6180c2da81690ce20af405988890e4502ce01c83dd082a13e40598ab7023e104a02ac039077e1b1c23c84db0c0e163420a869100aa13e422980b306260edc209811f0736103a059c45306261d0c1ca83a30ed901563918b010145012e02580530dc200a40b48671082a015400480b30df1012e02a80530dc200a40b48671082a00243918039077e11c426d86070c0616342bc85b50e5607b40b981830e860db445f84a3043612340258251010e0e8c066876d01761be2025c0530dc21d54399864b0c821be428882cf042e246c08183b7009507b602986e108e205b202ac4d102d219c412c82b104720a0c01c84150c9a07d402a81ed06a60fbc0e683b9017a222c32485b70a820b0212cc4d1007210541a880550fd212220ccc05304da1b820b4c169075e1d0c27e82850ef105a63918039077e014c37087550e66192c00d825903321dec2c384f50f0a17f43bc84db02d211dc23384d7098a167a142c45303ff11c40ff426d80521054136415b968e0afc141815a84af0f2c41540398072095c338403980720eac4c54257882a014c370802904ae11c4136877884af095c3a1841500a61b840148285001213d43bc845303fd0a1612b874308a607fc504425780720ea44c541ff80a61b843578bb702d905ce0298bb703fd04a611580a28167193401e82a4807300e43b281290e9a114c3b280530dc200a420a826d0ef20f2c04380b30e1e090c41586070af2095a059c6af00a61b84014841504da1de43b283cb010e02cc02a86c708f205cc13bc90d09b502ce02980b284af014c12886e083d311e454f412980721d941d586708073021c02986e100721c3c12182570ce20e9412881e90a321c8c30084fd02521de212bc0390e1e021c20a80530dc200a4053869104ae09b627e826c84af095c3bc41e98eda021c00d877b03d2029c348813300a61b844ce822b0d5e12c437c425787a2057a0f4c0530dc219c44d081e88333244412c40398df2014c37082770d8e095c3bc81990ce21d54399864b00721c8c182828501590c1647882bf112a2d7212bc1990ce209dc363808700a61b8427e8723026e266412c419984ee1b1c37c88f1014e1a44043841500a61b8412b81990d5d095e02986e1044205cc12b85190b121804120877909fa028c39141998052066408d8b47001109de02a869100a61b8401480ad04ea1de41e888f1010e014c370847109b6181c2bc8257176e09da178c285057e0d8a15ec3a90ec90ac60c288f081ab11e449240538df20354029825a81ab035413fc77309fe13dc18240d585621d9413f8281052a0a5c149870f0d221de436384c7079a035422982bc81ab131c399864b0d5e13e43bd882d044211e451087db092e17ec248857b0f9e133c49f82b901a90af626c874285630ac414b82bc85630bc415843058ef6006c39142f1804a19c422983af0e850ac63bc86af05621c8c14a82930d221b1c12086010b9a289a158c6af0ef20424348822b056109fe39182bd0ef200ec33882f10d5e0f2c115847109b618042e689f304fd0bc61e584530e860b5e17d847115710af6391801b066109fe00d877b09ea1de412f827f0d2202a44788765057a1c3c0b0811a857b04cc4678607073a16343b682b581be0b8a158c3d102662b0a152c8e917990a860cc854111c909fe05580a50eca00ec338427d84e61f0426a42778d5e1ecc37c427589fa13ec136c4f50011096600d80110ef507fe22986ae83d30044338419788e210ca0c3c17308ea1e4c23a8029124e173430081e909c2061c20a8009032d07a623a89270ba21574046818f0dd2090c37f811b0e4d065e23a82210cc605cc0ed86310e2a249c2e885790ada157456d808d005a156c25a82450a0e153c0f4847503c225b40ff885d032d))) (q (ReplayFast.packedGroup 6 0x1df436583d508fe06b2161cb11154909ce2608a3083872b242c341c18412072a06ec0d901b609e2036c2af14b500360bd85bf0f62090c2b885770af6146c2b5878d119607840f28acd045a00340e0800700da0abc0e180dd04e50ade05c80fc8273017c09c4283807e0ac444b40638e8e0b6415b814100c61a5414187d10ed10ade3a3885b056e071c3b440e781ce0e2a15bc283056e1a540b28b13100a131c389406382820b0c031876916e61aca15bc28305ba1a52141c4750752216c1ea81ac83eb0c0c2c981f481db170c2114009801203b20aac00902a909fe00489be81030024040427980121e22138c0090691001e004800684d700242d64231801208c2124c00916bd08fe00482f4847300245214233801212720e1c00903850846004859c8407002428a405d801201720fac0090b3d07ae00485108397002429b415982b2040a0c3c2b104cd053e27e8202828f11c450c40cd814a025c50f80a5012e029401d85f103120a7412d40978cb600ec35d4009812e033439c800907521d22004c0cd0e72002436b8097075e071c33440cd828e1d641af835902be11c406684ad1455025e0568077012d05361db8386819b051c3ac835f06b60d640664147828e13f438c4147803613d43ae410d899a043200fc01f17f1011e014804680a701840294141882a1402080c415029d03f620a84128003053400040fb8282000207ac4250001039e1f1800081bf0f8400040ad89fe000203bc4f70001002605680090eb201dc02b86a480ef05a403b835f06b60d6401480cd88e229a2056c4f709fe025e04b875c8143015c008409b89f6000204bc01b0e3101de3ac84fb0eb2002627e84f50011009e38887b10d610026013801b005200240d980770e8e000433a8501012e08ac29740978e8e134409b837f0ca60b9c2c3858b0f0a205c2da8ad901162c1c04b846312661a540498c030a5d025e2558433086a0dac00c81710a0501de00080270052002400d8b988073015c3be40278a0200043938029001207ac01382c90486133401c8077108e001404382510ae22ec40ce407787d62ab438f83f7099a090c12885710f9e26c410640398d02198c049824304a215c41d2871f0cc61c9c2668bb1075e00e438b402789a2009c5cb80050d7608440c3869e804f01dc0f580290012092c04b802703a501de03b86bb012f00a40048663000207ac0c3869f074a221438f407783d60a3c49981eb108a0f6c2fc80e680cf03ac0564001863a0004356830500af11c411f404d898e019a025c04d09e209e200ac23b046601a2000c0150002138408340018eee0004347830500ae1c3412481a903b61cc432380770dbe025c2fd860700961e742bc82b70f561e2c04e808f02e22fe407d409795560c12025c2430052131c2fd804b0c0d01de124801506361c8202bc249002a1c8414185f501ea00040c28239039e015c03b80150e420924141823905de0afc37b4001849203ac1758249002a1c8414c80010a8a1b7a000c305000215ec2fd832d0f0d000600a8721019a0004176809a80030c14050866f0e62191c06f87870bf6181c3ce87cf0af2022c3d5878b012e05c4000855302e200a400a81a9020e270c0ca80fb95ea05a206fc249002a1c8414c823905de092400a8721053208e423182c50bea06140e540cd860a092400a8721053208e404387ab0a3218043c38463019a037c07d826b03e9037e12480150e420a6432440cd88c6090c18284c704920a641558271037e03340f840a184920054390829901d608e4182814703161c1c36f82ab01421c3426382430136021c2fa87ab030a15c428c857b0c0209c448b878681370c1415582490532026c066c05105621bda04dc243098e040407e83bf1045005600a832b01be1b7c01482d9063219bc004809b11ca1bda04dc30501be1b7c04d847102da05c40c1868f019a0c1423887510e62191c4f483c906ca135426d8789096a0efc04782510aee1e345338196819b0c64337803d01be1b7c182847102da0594124823b037a063c03084530e8205a403f868f002a1d4439886470bf6181c3ce857d0e960aac3b58897072a0124066409b860a1d8c19683310d1e09fc30085cd01350cc61958014865b11c418240158dee005418280df0dbe1c3426387ab0a3218041964015863219bc0b4870d01be1b7c12183050052131c3a8864708a62f6c3a088a1065a2ca43b585fb0c0200540b8830b0f3a1eec2e685a102a90cb629f830486572f4c12441e386760c0c0f183728493092418ec0df0dbd09f60a581a284931b140c0830508f205b209cc0b70089037e2b185f5033a04e433780df0d5a2c3412f80a90ec60c14052868f07aa1d8c182845308e21d040d6caa91035037e2fa81390cde0c1426880df0ec602a412f81650312056437b8aff04ca1ddc53782cf02120a9a06fc30501be13e40d684c10eed037e19583170bea0c1423881a902a204e433786470e621d443908b9d063a17ec30386010c061e742a585cd0b6a2ed457b8433144e12940b282ff0d8a27e4247849504be16b414383d5010e0b2426386f7065a092406c87bb04fa037c5d4432d8a121e245f480db01e10c7618e830486570c14238874110361734300831d89b62c7c42b4139863a1d8c01d872102720c1419584c1035a288c09c8bcb060a25ac19541ad860a) (q (ReplayFast.packedGroup 6 0x4cc3ef40738d9a285427e86e309f202b437284c108e205e42e485fb0866134c17b83bf1685006623884c705b206a4039853f0bf6180c3ce87cf0b6a006424984bb09d2270c1c182b9011500662638b290a7e17ec3728029048605c43dd80ad0ca611c429f86010b9a0de421985fb0f3a2ca400c81590ed2114c3a3807f05ee0db4515848f02aa1dc45ee8395023e053407e407388e2131c0878493068e018c0bf8bab00f228ac3128205057205bc03981090329043e263810f0dc9043608683050d261f344fb81fb098e14fc2fd879d04d60aac0f6867c84d7018c0b442398d160ea443f420f8536012a086c10d041313f4349410d821a19ea0fdc4f90d29056617d82ff04d5043623887870c0616d42fd87cf0af6090c014861905b206a40ba84f90d2a04344e181590115076635588a10cb106ee1f98a8e83570bd432e415d84120762094c205032904860b486b0822b106425141098aa207aa045c4a50116128a081c53f176217ea080c2bb094a128c0fd808b80e608c200fc08b003e09145634097855a09c2025c04b0d6d02161e887c50b0e17f446e404b82421aec02581030d2e278406180970d82040409b81150d9211c404287df02120f4433c4121822a1b2409086c102521e3c35a815d08a6015c34b415d822a1b2409086c102521e3c35a810109f21b2c26086bd06da11c402b8a2b0d2e05662498168825313e436581150d920404025867907a2057408a86c908a6057c34b849316362bfc0d58af08243012c1d58100822b134408a408582521b22025c101022a048435d84f90d96130432d80850d820f2c025869708e20ea426986bd0bf61804301879d0b9a16d40af849315ea2bdc0d584a48243196c0258697010a1b0408a84d105b2050435b81210cb608ac0ac815f1142085c13686b911ce095c09186070b1a0ad20acc39d0d8504e61ed83868253015c35a40858cb60454042813a822b1b2408a8b06810b029c33c80a90d6a021c0258697010a1aec27c80ad0d960f442d186070af22dd42388332810b006c365807707a20214094404b82d22f6c22986bd02721b2c27c8077160e13d435d83a90d82056426382c9037602a402541bb875204ec360404b814e0aa41d186c300960e520acc3a90d8211c41b6853f14560d3c3038601092a16342a585cd032e0bdc17e82f9071a188404380a70cf204cc1e8823905c104e60b4845317b6006c35d80ad092612ec35e836d085213f436484710982243c51d412187521af2080c077015a0402081c01b06261b2a05dc0bb114201fc1cc8897112606b4107812100450406365801b0d7501e65778aaa80c7213c3054053853e26e2000c6b300ca01e43b480010e8e018c17786cb0b06236434a82870592227c416400180ca0b640af80530176225c449820f020601a40ac82d50002096c145814080a7019435980790ed20b643b8810104ce09a4107810300a601a2080c5dd0ee208ac09c825b04be032408086cb107a0a1c3be82c9036e11c426382f70376230209cc77103121b2c080c89d08ea17343008101073a216a080c78709b60b241ea8b130d2901e6054825f038e01e40688023064e17741c489d703121f4c16586cb0efa02d605a82c880f302a403c825f04561dc416c812300a617744eb818905561b2c17185871592216c3be875f0201014e0008053097e057c0a082ed0e8d0196471801b1666017c05b882100ca04e4081c18f0d660b640af80cf020600ac115832b0d9620f40a082ea865722740bb8972863b145c00d80770dc9066e23a843510321022089c01b0dc9041608288a1020a02ec0894199846e041405d88930336066418e882100d223b4090807f072d0c7601e8001019d08de44b8104836f11c426388ba820b06dc08288e48373222440c8ad8820b114c39f81b7017a1c7c08286c308ea06e42e685e5111201da0dccad710361b740128760820b00f402f8104836f02f438f801b0ee104160b185e6817b04140b280bd08a613e43a384fd15fe1d1205ec1b7017602f20dbc0ad020a06e45a384f9059204140b284fd036e06f6063877c836f0e8c57f876e817b207405e80cf020a06dc01e82b104c504164138237037a00f4158810486371a2c3b3847106330f4426d40df81be137a07dc00101f601a2182c6d90bbd0bd633586610722195a0e2c2f50502071217aca3d0dfd0bbe3be82ef10b505d623f817485df0bb415bc6b30dfa0e8c3b88bdf1731093e12782b685db25b417682ef0dca0b0c5b9888902ee1da42f588b50aba298433a42ef85da1b944b68317053e1b2c1d780630ce90bb601483af04ea19d2175c85b11b20a1c38984c7053a1a542ee818904be02a43b487bf0c0e16340c586b30192257c15582670df90b5e3dc800485872364365418b858604b43be88390d96062c33a82d7000a114c44a87470556089423a8a5510b504b658882c305ae062c33a803b0ed2097c00280ab0d2a04b426882d902d2114c3f3889500fe0aac1ca814101ea0e1c17b81970ba217342c6860105c614fc11284c70d96253438942d7820e062c33a83af058b114c3a342c3831619d422984570e8e0e9c3b840e78156039a0d6c8e70176014c410418b85861da42298747169e06b4365818b053e1a543be83d505ad06b60d6872708a6018a0d6cb11169e0b0c22987470ed2232414b82930d2a) (ReplayFast.packedGroup 6 0x2c13582a90bd203341d580e6819b02fc00580af0366039c3358127032a19cc33a826b0982051a057c0bf0096002c27c80dd015e033433540af8096002c01d8b17015d0376025800b01b7293405740bf8016039c06180bf01f209640ca801b0316114c06d8b6f0de5036e472823b0542001205fc0c3017e13f427a8001032902fe02580a50186002c07380bf0ece1bec2f989bb0d261ac412c80f3032a0b2409983cd010e0e7411581510c9e1cd406183250ede07fc133826911420aac0c7830905c616142c3879d0a8e205c22180f113fe10ec24780dc817f012c05280c3010e002c07380bf032a040c37986290dd619f42f7869b0266062411580f30592095c30386030b1a152c2da82e312420ea415780db0dda057c23887ec820700140c480f30592131c02580a5010e002c07384710a7e181c301858d0a9616d4081863f0e5a1a2c354813307a2248411581c505c6042c06d88bf094a1cf4156823302bd040e0c480f30592131c29f86030b6a18042e686070a9611c40a8804b014a021c07383cb06f210ec43d81b70602045c115861d020619da08bc18901e60b24263853f0c02012c2e680e707960e7421d847106f2181c2c680a5117e045c30c864302660ad208bc18901e60b240db830101ce131c29f86030b6a11c40258087073a21ec1e586070a9616340a880a508420b8c28582ab1231040e099850a8003006c00086fc817f002c073826b09f2096415485dd02ca17a426080be81e70a1c12d40bf879611c4462404b84ba097c14382c90096097c0b280c680b318042e68af680a70ea43a2400b8016014c13582190e4a0a1c16484c70a7e18042e6811704be002c029826b017e1c5c400815104321c94073826d0d020f440ca812f050e0b2422980590d3d02fe005805304d606541d780e680b3021c263863106fe0c5c238853f1652181c300817d0a96173407980f108660d140d8405380a6002c27c81c280a708a402980e704b20502005c0e70036002c0c580590efa02fc14382c90dfa000433a801b0316283435940bf8016040a02cc00b003608641614041854e0012005c20d01ce13d4005838b01520014096838700820c3c2788395064601fa020c0bf00fe0164020412d81ce13d4005838b000a0584054838705ee0aa44c98287059206dc37d40e780ee02b407382c9025a0a1c0e140cd819a02ba096c0e705920a1c081c01b0585039e04d81bd0206006c3be812d0d66131c0ce87690152039c33a869505ca1f120cec1030136006c3be812d06fe06cc0008b80820702b404d872700d61c9437484c1000a06740b08103132506f604d825f02ca0af400d81bc857b02b404d872508e2173c393405383120012025c05300950ace54b804a83b7076c5824015802a012a154c9530095056e0ad804a845308a4025416382c6012a153c83f009507460e8804a806f00dc02542a5908a012a001c00300950a8e160804a853f1ecc025429d857a012a14dc8d700950a6647a804a80a3014402541e783ce012a0e7c1cf00950a4e151804a831b076c0c641f183e2012a147c1db054d0a36147804a850f0a1c0254185830a012a0c4c189009508ee11d804a85170a64025427f851a012a136c29d009509ae149804a84b3285c02541cd839a012a119c48f127d003623a800c824f13d427e812684330a7c02541fb844229b20f7c01d0419049e33a801b0cc5025e0938096838b08ac1b68471117d070e489825a834b124c1b6837107ee0fec119419f838a09720bfc2c70095002e005804a82d702b41d1806e81b327144d8406f88a61d12005c16b033e01bc164800b05ae05fc0d28137077e1a4c3e283af0e8a162c2da85890ab2161c2a387350c9e08ac4f6825f02be021c09280f1000a036c06c81510fda142413f41a5877e28420bfc2d70016067c0b5817f154a19ca0bfc22b08e2043c55286568133004432c400b833e05ac04c800b154a196204cc19f02d601bc164831305ae2a9432b81330ce6131c23880990cbe0aac59b416b82fe01ac331806f059205ac34f8453174501be1438005039e186c037416b82fe1c941df814100d6198c38a8631033e076c0f78681025e1ba423884c709a618042e6816b0c0e152c12f8087000a0c3c59480f308660a940be83450f29067e0c48004832b01ac331417f8526254c0024159832223fa089c3cb09a501ce08980730cb9046e23888de8227046c03b40098226002403983af0cb905560d0826482370ebc004407380120c5c366811300e613e4368831d02e60552039c0090236044c23886e5098201cc0aac1a716a1044e0568077022504fe1e88a76808b011402fc9b701f9011602f813f023e0112089c1130da1046e37184f50ff6006c177407380120c5c3858b5317621782004ca1500e61b4400d86e509ea1b8c03b86d508a61a6436981550236197401d8137001219ec163804b029b070c503411b80e61b4400d86e50d9a055416784f50dc601dc36a84530d322e7c10b811b109209640d280b70c8a05641b3814d05ee0864522415988e212ac45f85e307a22b24159415580e61b4400d86e509ea1b8c36a847100ee1b342298699173e1b3c2638a0d036e14fc460865d05ee181c1b3858d029a0aac16882d305c6008c09188e70629053636a889704ca099c18a80b70299043e1e8810e829b20340cf8022821f)))) (q (q (ReplayFast.packedGroup 6 0x2dc3588b7302be1d1205bc16900df0114004818108ea124c00e820b00de1ac2045c05f0032022c029c45300a5022e000805f003202dc164808b00361c940ad86fa816f000400c805f00361c94022800900521334121808b02e61bec05b8375164d02de3b782830359022e0af805280bf000400d805f015a000400c808b09820114004801b0c622aac2fd86030b6a1ba405b88350d3d02de3e78471000213040148019003605a40828493136225e41ba824707fe0402045c00101160064022809d868e0022045c0010036017e0568724808b006c0618195015a002c23a80450982044c2fd86010c061e743e785cd0b6a017c0af84bb092610d443189b112f20e0c3e5815d037612940ee83fb083d017e0058475008a130408986010b9a17ec1d4805f113a2c8202fc1790dd901160058475008a1d141b68b730242124c42c40458016114c0af801d0d610066000801b0186006402f808b008a00240ca809d0159029e05c8744813b030c00d8195116a0a5c0058221014e0b242668475038e057c5318abd0ede0aac44b86fa808b006405b8001013a0c5c045805f0352006c39280ad008a030c05c838f07320c9437d40b987461dba05bc09d062e017c0d4800109fa026c0b9801b0dd2069c166409d8032000404e801b02be2c2a04ec0010926000400d8019017200a404e82750e49027602f81a902f600a40458019000213f439a86fb017602b43b7801d07ee056c16480b7099a090c01b8a2d01b2184c306861106f60df42bc88170b6623544ef89af02b2027423982788173193c27e863081170064000801b15f9017e00c800100362bf400c80010036022c02f87250d3e114c5ed871701360e8c38f8bdd049e22ba02fc4fd00321ac400c80ad02d61dbc2298bdd115e02e402f408b8036030c0048195116a0a5c35880bd0df5006600c8001003601ac36884c108e22aac2fd86010c061e743e785cd0b6a277c00d806b0da200a4318869f02d2124c4d8897915b20574088808a80330064056407580ae1a7a00cc4d1028201d4074800109a2050403a801905921aa41ab800908fa221a00cc00100ea13440a080190012002c07482730d5103a605e86f2803313440a0824b01d200640b480e980ea1aa41ab8000814f0a0445a407589a2050407880e90002030c23880a702be03cc00480f5034e0c4407c817b00ea021c13b40f98d460e8c0ec40f581e2000405380f300121304074847109a618042e684710d3605ec5668b5704ed03ce0af81c681e30004053816881d30efc1e880cb948200da053c4930976130423880a7086617242e687cf0c021794273811509a5029e23884c105ee029c20d84d2814f0efc1e88389008f029c01b4039851600da000c0390d660b140008039056d00f61d181048003026c3be80390d661bf40748675033205a40238087007a2d1438984c71652000437280290ca6060c0b8824d01e2233201ec0fb01a2032c01e830681e30c2c2388787098e06dc2fd82f90f3a1eec2d0823e808f000437280390d661bf423880d502ea011c389829f0bb903a601c86b300021b943be80c3015a1c9c0d9845302d21d1c03f847102ea03a406a8047074e1c4c3b8839501ea05fc19040e981861df40568727036611c45d740d5896e12cc43b82508073000437280d501d219d43298039006a026a074c0010dca00e4014827481ab25b406a877c816f0a2c0a280a7019602dc15180e906c6014415840d58002015c372408987aa027c13b402d82fe00da000c18b005a19d4078800100d500b6044810703161acc005817701120884329803b01361df456485870aae178c4fe895f05ce1f14530802d01aa14140f1833f0ffd0226061800b03161acc07987270366022401b814d10c21df2044c0f30e4e062c359800b0e6e194c02ec2210146162c2da85890ab2161c40b85670a8e00ec0bb8475111227b41168437011a07ec0f0821f0606081c0ab84590b22140c0fa855f00ba02241e28125039103ce04a8037052a1fcc2ee40f1815a025401b82950669025616c809512da1df204ac00b048218042e6800b0316289c35940738f620b2201bc0370d2613f427a869500361a0201bc0730012002c23c80370cee08840bb80f115ee17442e6856d0c02007434a84f90d02066c3c3848d0cfe078433e891b037e0252078c0370cee01cc004800b08f208840af868501e21a0400d8695159201dc2f188de81e301cc004800b006e19dc27c82730d29037654583cb155101ce2688072806b05ec09b803b045624443cd8587006a1e1406e4073806e19dc02b8692806f03cc340801b0d2a0c4c32b8103006e0094039403781f203cc340801b0206114c34286950626195c27a869308e206e408b810d036e10cc33f85cd0c02179426d88df0426202c0788036822f06142ef410d8d0a0bdc1b6869308e2043400282a10cf90436109880b117d040e11c80f981e61a0400d815281e702b410484530d0a043433f84710cfa05a415f84f90d2a07b43f7870a81e3073c2ef407588e2230c03a407b84fa0a7203ac0ad0f0e0b245a3884d0346068405b814b01a20a7403a82410bbd01d60a281a300f601d417880e9000a0ba40aa40e793ae063206ec817002d036e0058008817f19cc01d8766815f199c01d873c8097185431482370c39002e025800b017e02bc0d980db019b) (q (ReplayFast.packedGroup 6 0x146c2c481af12be063c1558263011b0e74192408781420e743b740818102004c0248035000a001c37d40818d36020400440078456002c0bb847507962b2405d8853018a043c0f485570c0e04ac1b5808d036a15b4102800703c9020602b86fa80eb02dc32f406b8022036a033c05900810186005805f80ae002202dc4c7048600a423881b7017e0e0406a401581c60052028c0a504b90006011811500d200043f8402381a20634011800113ad010e1408b30806f017c028828500b500c608480ca803326ec1304015806e079c13d401392c60054229869f00261c9401880dc802b004c39280310da201d43748019006a004c3928471165e01fc01886d100261c940438167030200c4400881f112a047400a81630192019c3f38043072a018402880f90202036414d403180261c94005819508f200c434f816900d6114c38b83af020e130443c81790bf501ae018869f00d6114c38b84570e3e05a40ca80130e4a18b41d781068063002c0098725003200d41068a27003a173430081070057182c1208059033d004e04d820d0056004c368402b832a026c1d7871702be25b40058453003a1a7a009c0130d3e25b400c803508a61c5c1d1871f115e2f7408f832f01f9004e00c803502f618c4018802b0a8e1e1440b8073086a2b6421c828d08c611cc17b809b01c2137c09c89a3077e0394331809315b604bc12983af048a074428180d3002603ba018c03113be17342f285d10af217243e7879d003200d4084817b005218c404084df01ae074c04d896d14f6124c431808701ea094c25a84e681af00744b640818242040c0ea86fe8063006401a810908c611d409084de805700ac249896c8057178c2ab85d502f600a400c80350e2a18c421f8441061206440c9812901ca118c23284730cc6024c04084a9119627b44b78367005600c438b832905ee10e42e8878d0af22b6c07882530a1209e406f84b5096e07ac06b83f5078a0ed2040c0e50cc604a4239846508c6178c0fd860d0b821c5431884a112da0204152809b077e04bc5bb8422810300a438a86310dfe01cc12184cd130e15c43dd89b105720ec4040412981ca198c04985e30c1a05ec014863113be17442bc878b04a612d415d896c81ff0e6c08f80fc81bb015c3684019803204a434f80ff0da204b4392847101b904b61bf80ff029e1b4200cc12d0032198a096c0ff0da20dfc0968471029e1c92096c0ff02521b4434f817b086a03fc094869f0da205ec299412988a61c5c1d481690252114c38b82fb01fe1b441bf8107029e1c940cb84c117621722094c4530e2e1c7c1d386630752006207fc963032a0eac07f812908a61a7a094c107003a002a07fc1f70e2d03ae075828e806f03fc01b412584da00da090c293006d046e09e803680a3014401b4117829200da08ac143006d04360a2803682130fac01b4103852200da052c0a5006d038e071803681ef03dc01b410189c20b5207ec4e101f90006168800081f7103400040f989e2000207ac4bb034903ce036824881e300441114077817a056a00cc0770031039627a80188143085c00c405f841e0f6201ec03d15f900d601e871c8023017c008801b01420002008c01b00020044327803481c30f9c15940d984fe00da04cc289006d00f600d800105b200f40ed80990db62f2427a807701b21cf4444836d01da178c38181770bfa131c354831b01ca0b2206cc0d9007a006c04c8bc9000201dc27a86db08ea249c51885cd098e1bcc30082c9026a0c6a04cc0e1007a11d416c81db0e5a060456c85d10b9a15b430085e503ca03c411e84ab091e02640b383c30482003e007859a81e3006c3fc40e18036000427a80e10ecd03b623a8b191111038607081690d51038600d800100ee00f416c81db1592178c08d815f0e7900f60058009007a1cf404c805701b3114c354409980362f2201ec00b0012006c00080990cd62f2403b80570d5200f437940c189b622fc30282db01d9026600d80010c7e030c189800b0012026402b8035806a216a05fc4b909a90036115800c81770874564858705bd02e601b817f059102ae36c85c4812b02fc392406381c21aa202cc0ab006d001606080630d3e006c000800509ea1ac2002c0050d52025402c82c9098e14aa02cc0630d3e006c00286a9012a000403b800b04de147c552824102ca016204ac0630d3e006c04c800080c7002c14b82810d620b2404a86a309f200040af84c70c3a2ca403c8bab02de018c0948205044e0ae4084409580de138400c8659075e02b2037c4f900010016002806f015a1a7a037c01b009301dc0004005801601bc35884790796136c30086030b9a16d404a869f0076089432c84a5091a2bdc0b2800505ba00da002c69f0036000400582250d6211e426d86070b1a03ac099828f05c60aac2798049000902561d486a300de1ac400584790796136c2fd8295050200dc16484c7016e19641d086ab02be13e45d88094816f13e400c408b8796136a037c2970d3e017e00d804589ea000200cc01906fe000400d8045029e13f40358008808b0064000801b008a0024014805f00de130423881130bf61804301879d0f9e17342da808b09262b645458383136225e443184a507f605741b882308117000402f806f0032011400484710982044c30085cd0752277c590406f8002017c00c808b00de) (ReplayFast.packedGroup 6 0x1405c400f80220eac000801b002613f4016800500160024017809f00220dfc015800f02f6000400d80130ce600cc16488d50ae20ea4000800500660b24266874502f2057a019c07700f500be00883ab0002006c0158011005e057c1d48b0a805f0004002837f0036004c01684fd005619cc086829d05921334008800f001600240bd802f161625d40bc85c8805f000400d8013005a13f40158673021a00bc067803f030d00be015808d002100b6000801b002613f437d802b805600140058131001100ae1bf80030021005601c80150545009e002800a8043124c2e485cd04021f3c2f2802105750096002802c8047006c009401d91de005e07f83948007000c00b800f000600740b4836d08e200042608026803b075c1d58a82802f271c35440038002003c26080030d5211c408980630836057a001c0010036004c0018013017a20c2007c00f075200f2007c0010036004c42180010036114c585400d8002124c21a807d0b9217343ce87cf0bca0d043e5838303fa06ec431830d06d60dc40064005800207bc000801b002602b4000801d002e001400d800f08ea009401585fb0c061e743e785b500461c2c0b44023800213040114025803a005c002802506da05a400084c108ea009e2498a2a804b000400e84c1002e001400784750e7a044c2fd879d0f9e008e37681ed055625e40b4401d8002006c00980ad002e00140b480010036004c0078017000a007423a870b0046178427e8bb100861e9a011c01d0746029c36c85e6803b02ac3a24017800202740088009001e006400b87448033000400d84fd0025005e000836d16962562008c001003602b4009400f801e000400e815e801f000400d8013015a057c008800f0011004600084bb09260c5c23a818115b22d2c42e85c906e20dac10a879d0f9e0e0c1a087cb0376003418685bf1459003e2298004801b16542cb8211040613241fd89b0800f03dc13d400381d21aa2000c06f00260034003800300920004022800f08ea0894008810f044a19cc3a2805511110046008822508ea0ea408787448023009401a400f88a60002006c0030002012400480110302003400480070006000402480e508ea114c56c81b90e8a17343008318800f0114003800f0002016411a400f802601240008035001e0ea422980ae801f00d400380130006012400080a5001e02641648453165620440638744801f0144003c0130006000402480070011003607688f8800f0604112847502d2114c0dc8ad903361d1439485d10b9a123c59481670ada179426281e5001e12aa001c045002601ac00386730002003402484530e8a0e8c3b78235115e2f7407d85f301920584001400d800e000402480530069001e02480010026005c005800908e200341e88133021e136c10d822f0c0e1804302858d0af217342e189d506f2001c30a827108a60444333836d0845001e23883d109b618042e683790c0e16344ea86050b86152c2bc810f045e086c099816d02e2060c1bf8019000e04142298637012e09c41fc84330216108c19d8921011e140a00cc47107a2136c303858d13aa18142e18579021e08bc10d836d074604fc08281110c5209c2006c00b0012004c02484710002005c1bf80190cca185400681de803300040098049002e011c09d40178016002423881a9006a022c30386010c0616342bc854b0b9a16d41bc887b002e04cc04f8089073a10ec4078183009e149c4ea80910556012c0584017806a002c004802d00b60b22003c4530dd900060228001000e1a7c00880050d31001e0008049000e1c943278735002e017400380010e4a004400586e2802f001c00087250092030c04a801702ee11d400886e300b21f8c21b85d10b1a2f1a00bc7250186025400886e300b2049400c40078002004c00380850091001e00080130092053401d80350022002402c812500810006000800500021a6400980490d6211c400383d109b6180c2da887b0c3a1a84303869b0af216342fd879d0052043c4ea821b0556025c0e58111018209941b6849f031e11045904007800e000432c804702761ac2006c16d030605c40148243098e1e1c2fd86070af2020c1284001804619cc0038013001a02a400588b50df6097c00080eb00e2039a000c0490df601940008745111200bc2f140018152000412f400d80921b8c0bd86730e6a193c1bf822b002e009c23a800d15d216242f28aa112be0b9c0fd812b0381005e115817b0c9e04cc051879b0b0e1e1440b8439063e005a013c22b02f6011c01980270aee146428d858914ae06d2011c0070092017c011824b06fe002c23f8a31124e131c2e6806d0355008e02f80130046001a036c6010481008e024800b016a087423f810f013222d2003c035000e1a7c32c806d0d35001e04080130046048c01a8049000e0254043800b043a20dc44e408780920024115808705ce20240134007806a001c02f40818df6004c0118123006a0124030821d08fe07ca011c081002600d4011865900db012435883cb000a002423884db0c0e16342bc806d01261a72036c0910e56187435082430f1601b443481710162247c10d80f28127028457240238102004c01a804901260024005821d000e02540328b730e8a22742e8858d01460294011825e812702040098035009205ec02b80950456021c01385770a32))) (q (ReplayFast.packedGroup 4 0x5600880010d62114c03f80a7003a297c00b400d8002008c05b816902be196400686a28027000401180270012083403a80190df6015c00380110002168c00f8342800f00040118001000e0bcc27e873508e2004c1a0879f06f1004e05b86650022057c1d78728800f13f4003400d875e0042003c01b002200140008015019a002401480250d6205ec0108007086a17342f2870b074a0032003c021000a004c00780150ece0334004801b004a1ac40bd800108c6001c16484cd048605e42b885c904a9001e01c8071000e0a643ad402582320042010c015003600440af8b78800f01c40034015802a009400084bb09820b6400280cd001211c4545804d004100960098015000a0334004804d059202cc5a34015802200042608471004a134c20d8014804b11c40028011001600240148001098200542498416802b004400d83af1641001e01c8037000e00542f981cf03e1004e37d80050036004c0058009000211c457180250dce1e1c57f801f80f22eac303818303f215e400f40138df600ac0028039002600240028066800f00e408d811705460a1403481cd000e07c2009c04d002500ae00786f2803700ac00d8126805701d410680b70ce6004400084c108e200ac32c84530cce1c2c0bc85e080570014030401b80621344007803c8027) (q (ReplayFast.packedGroup 2 0x3c3968001004602dc33280050016002439a80070019000e0008023001e004c57d80050026002c004801100ae000a009c0130002008c106800d000a03340048001035200541648073099a05e42b840158002008c002815a800f05ec003801106860002006c001000e00440068019002a13042d184710835) (ReplayFast.packedGroup 0 0x401184fd0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296215 : (runProg 6 (evenMask 217) (s2296215,get4 s2296215 0) p2296215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h56 h58 h60 h64 h66 h73 h92 h113 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2296215 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1143 7),Z2404,Z3876⟩,⟨(R u1 Z395 1),Z1527,(R u50 Z2772 50),Z3965⟩,⟨Z704,(R u50 Z1732 50),(R u128 (R Z3314 u120 120) 128),Z4051⟩,⟨(R u50 Z882 50),Z2126,Z3612,(R u50 Z882 50)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z1195 56),(R u44 Z2453 44),Z3901⟩,⟨Z460,Z1545,(R u56 Z2875 56),Z3985⟩,⟨(R u71 Z751 71),(R Z1841 u52 52),Z3353,Z4072⟩,⟨Z958,(R u44 Z2227 44),Z3666,Z958⟩⟩,⟨⟨Z187,(R Z1233 u120 120),(R (R Z2616 u49 49) u52 52),Z3922⟩,⟨(R Z541 u73 73),Z1581,(R u57 Z3106 57),Z4008⟩,⟨Z791,(R u37 Z1910 37),Z3441,Z4107⟩,⟨Z1025,Z2330,Z3759,Z1025⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1339 u89 89) u122 122),(R u113 (R u101 Z2745 101) 113),Z3944⟩,⟨(R Z625 u5 5),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3211,Z4029⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 (R u71 Z1997 71) 101),Z3519,Z4132⟩,⟨(R Z1098 u30 30),Z2367,Z3826,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1149 7),Z2415,Z3880⟩,⟨Z441,Z1532,(R (R Z2800 u114 114) u120 120),Z3970⟩,⟨(R u7 Z714 7),Z1765,Z3321,Z4056⟩,⟨Z895,(R (R Z2165 u105 105) u108 108),Z3616,Z895⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1199,(R Z2483 u108 108),(R Z3905 u27 27)⟩,⟨Z482,Z1552,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3990⟩,⟨Z764,(R Z1866 u108 108),Z3380,Z4079⟩,⟨Z970,(R u44 Z2234 44),Z3691,Z970⟩⟩,⟨⟨Z264,(R u57 Z1254 57),(R u116 (R u113 Z2624 113) 116),Z3926⟩,⟨Z574,Z1585,(R u57 Z3116 57),Z4015⟩,⟨Z798,(R u101 Z1934 101),Z3454,Z4114⟩,⟨(R Z1049 u5 5),Z2339,Z3775,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z1391 u89 89) u92 92) u123 123),(R u56 Z2757 56),Z3949⟩,⟨(R (R Z651 u69 69) u73 73),(R u128 Z1636 128),(R Z3233 u64 64),(R Z4035 u27 27)⟩,⟨Z866,(R u56 Z2023 56),Z3530,Z4139⟩,⟨Z1115,Z2373,Z3830,Z1115⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1177,Z2430,Z3884⟩,⟨Z450,Z1536,(R u56 Z2808 56),Z3975⟩,⟨(R u7 Z725 7),(R Z1813 u97 97),Z3325,Z4063⟩,⟨Z921,(R u44 Z2175 44),Z3632,Z921⟩⟩,⟨⟨Z158,Z1203,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3909⟩,⟨(R (R Z490 u66 66) u73 73),Z1557,(R u57 Z2922 57),Z3997⟩,⟨Z772,(R u101 Z1892 101),Z3386,Z4089⟩,⟨(R Z993 u52 52),(R u37 Z2287 37),Z3716,(R Z993 u52 52)⟩⟩,⟨⟨Z287,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u124 (R u116 Z2682 116) 124),Z3936⟩,⟨(R (R Z598 u92 92) u108 108),Z1597,Z3158,Z4019⟩,⟨Z811,(R u101 Z1939 101),Z3501,Z4118⟩,⟨Z1058,Z2345,Z3783,Z1058⟩⟩,⟨⟨(R u7 Z343 7),(R Z1469 u30 30),(R u56 (R u50 Z2764 50) 56),Z3955⟩,⟨(R Z675 u30 30),(R u37 (R u1 Z1666 1) 37),(R u128 Z3247 128),(R Z4040 u27 27)⟩,⟨(R u50 Z873 50),(R u56 Z2031 56),Z3563,Z4146⟩,⟨Z1126,Z2382,Z3837,Z1126⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u56 Z1189 56),Z2437,Z3897⟩,⟨Z455,Z1540,Z2824,Z3981⟩,⟨(R u71 Z745 71),(R u44 Z1823 44),Z3333,Z4068⟩,⟨Z945,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3654,Z945⟩⟩,⟨⟨Z163,Z1219,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3916⟩,⟨Z526,Z1569,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4001⟩,⟨Z778,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3432,Z4103⟩,⟨(R u116 Z1000 116),(R u101 Z2311 101),Z3750,(R u116 Z1000 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z1335 u89 89) u92 92),(R u37 Z2716 37),Z3940⟩,⟨Z605,Z1606,(R (R Z3183 u30 30) u58 58),Z4024⟩,⟨(R u65 Z840 65),(R u37 (R u7 Z1962 7) 37),Z3510,Z4128⟩,⟨(R Z1072 u69 69),Z2359,Z3789,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z1496 u89 89) u125 125),(R u56 Z2768 56),Z3961⟩,⟨Z685,(R u50 Z1724 50),(R u128 (R u124 Z3297 124) 128),(R Z4045 u27 27)⟩,⟨Z878,(R u57 Z2074 57),Z3570,Z4160⟩,⟨(R u7 Z1135 7),Z2389,Z3868,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u7 Z1145 7),Z2407,Z3877⟩,⟨(R u1 Z396 1),Z1528,Z2773,Z3966⟩,⟨Z705,Z1734,Z3317,Z4053⟩,⟨(R u50 Z884 50),Z2135,Z3613,(R u50 Z884 50)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1196,(R Z2459 u64 64),Z3902⟩,⟨Z462,Z1546,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3987⟩,⟨Z758,(R u116 Z1847 116),Z3372,Z4074⟩,⟨Z961,(R u44 Z2228 44),Z3670,Z961⟩⟩,⟨⟨(R Z189 u66 66),(R u57 Z1242 57),(R (R Z2617 u49 49) u52 52),Z3923⟩,⟨Z546,Z1582,(R u57 Z3110 57),Z4009⟩,⟨Z795,(R u37 Z1911 37),Z3446,Z4109⟩,⟨Z1032,Z2332,Z3762,Z1032⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z1388 u89 89) u92 92),Z2753,Z3945⟩,⟨Z628,(R (R Z1630 u30 30) u64 64),Z3229,Z4032⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 (R u71 Z1999 71) 101),Z3521,Z4133⟩,⟨(R Z1100 u30 30),Z2368,Z3827,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1163 71),Z2420,Z3881⟩,⟨Z443,Z1533,(R (R Z2802 u114 114) u120 120),Z3971⟩,⟨(R u7 Z719 7),Z1773,Z3322,Z4057⟩,⟨Z901,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3617,Z901⟩⟩,⟨⟨Z141,(R u56 Z1200 56),(R u121 (R u113 Z2525 113) 121),(R Z3906 u27 27)⟩,⟨Z485,Z1553,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3991⟩,⟨Z768,(R u37 (R Z1888 u5 5) 37),Z3382,Z4082⟩,⟨Z971,(R u44 Z2236 44),Z3696,Z971⟩⟩,⟨⟨Z267,Z1288,(R u116 Z2630 116),Z3929⟩,⟨(R (R Z595 u92 92) u108 108),Z1590,(R u57 Z3117 57),Z4016⟩,⟨Z801,(R u101 Z1936 101),Z3458,Z4115⟩,⟨Z1050,Z2341,Z3776,Z1050⟩⟩,⟨⟨Z334,(R (R Z1392 u92 92) u123 123),(R u50 Z2758 50),Z3951⟩,⟨Z652,(R u128 Z1641 128),(R Z3234 u64 64),(R Z4036 u27 27)⟩,⟨(R u50 Z868 50),(R u56 Z2025 56),Z3531,Z4140⟩,⟨Z1123,Z2374,Z3832,Z1123⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1182,Z2432,Z3886⟩,⟨Z452,Z1537,(R u56 Z2811 56),Z3978⟩,⟨(R u71 Z736 71),(R Z1814 u97 97),Z3327,Z4064⟩,⟨Z924,Z2196,Z3635,Z924⟩⟩,⟨⟨Z160,Z1209,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3910⟩,⟨(R (R Z491 u66 66) u73 73),Z1562,(R u57 Z2924 57),Z3998⟩,⟨Z774,(R u101 Z1895 101),Z3390,Z4093⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 Z2291 37),Z3733,(R (R Z995 u28 28) u52 52)⟩⟩,⟨⟨Z288,(R (R Z1312 u28 28) u58 58),(R u124 (R u116 Z2693 116) 124),Z3937⟩,⟨Z599,Z1598,(R (R Z3179 u58 58) u64 64),Z4020⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),Z3505,Z4119⟩,⟨Z1060,Z2346,Z3784,Z1060⟩⟩,⟨⟨(R u7 Z344 7),(R Z1470 u30 30),(R u56 (R u50 Z2765 50) 56),Z3958⟩,⟨(R Z678 u30 30),(R u37 (R u1 Z1672 1) 37),(R (R Z3263 u123 123) u125 125),(R Z4041 u27 27)⟩,⟨Z875,Z2033,Z3564,Z4148⟩,⟨Z1127,Z2385,Z3854,Z1127⟩⟩⟩,⟨⟨⟨Z88,(R u56 Z1191 56),(R u44 Z2440 44),Z3898⟩,⟨Z456,Z1541,(R Z2853 u120 120),(R Z3982 u27 27)⟩,⟨(R u71 Z746 71),(R u44 Z1829 44),Z3335,Z4069⟩,⟨Z948,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3661,Z948⟩⟩,⟨⟨Z164,Z1220,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3918⟩,⟨Z529,(R Z1574 u27 27),(R u57 Z3010 57),Z4002⟩,⟨Z780,(R u37 Z1906 37),Z3433,Z4104⟩,⟨(R u116 Z1006 116),(R u101 Z2317 101),Z3756,(R u116 Z1006 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z1336 u89 89) u92 92) u122 122),(R Z2722 u49 49),Z3941⟩,⟨Z609,Z1614,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4025⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1971 7) 37),Z3512,Z4129⟩,⟨Z1076,Z2361,Z3792,Z1076⟩⟩,⟨⟨(R u71 Z366 71),(R Z1497 u125 125),(R u56 Z2769 56),Z3962⟩,⟨Z689,(R u50 Z1726 50),(R u128 (R u124 Z3302 124) 128),(R Z4048 u27 27)⟩,⟨(R u50 Z879 50),(R u57 Z2076 57),Z3589,Z4161⟩,⟨(R u7 Z1137 7),Z2392,Z3873,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R u7 Z1146 7),Z2409,Z3878⟩,⟨Z410,Z1529,Z2788,Z3968⟩,⟨(R u7 Z707 7),Z1749,Z3318,Z4054⟩,⟨Z891,(R Z2142 u58 58),Z3614,Z891⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1197 56),(R u128 Z2464 128),Z3903⟩,⟨Z478,Z1548,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3988⟩,⟨Z759,(R u116 Z1854 116),Z3373,Z4077⟩,⟨Z966,(R u44 Z2230 44),Z3689,Z966⟩⟩,⟨⟨(R Z190 u66 66),(R u57 Z1244 57),(R (R Z2618 u49 49) u52 52),Z3924⟩,⟨(R u44 Z564 44),Z1583,(R u57 Z3111 57),Z4010⟩,⟨Z796,(R u37 Z1912 37),Z3449,Z4112⟩,⟨Z1038,Z2333,Z3763,Z1038⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1389 u89 89) u92 92) u123 123),(R u56 (R u50 Z2754 50) 56),Z3946⟩,⟨Z635,(R (R Z1631 u28 28) u64 64),Z3231,Z4033⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),Z3524,Z4135⟩,⟨(R Z1102 u30 30),Z2370,Z3828,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),Z2427,Z3882⟩,⟨Z444,Z1534,Z2806,Z3972⟩,⟨(R u7 Z720 7),Z1787,Z3323,Z4058⟩,⟨(R (R Z913 u66 66) u114 114),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3619,(R (R Z913 u66 66) u114 114)⟩⟩,⟨⟨Z155,(R u56 Z1201 56),(R u121 (R u113 Z2529 113) 121),Z3907⟩,⟨(R (R Z487 u66 66) u73 73),Z1555,(R u57 Z2919 57),Z3992⟩,⟨Z770,(R u101 Z1889 101),Z3384,Z4085⟩,⟨Z973,(R u44 Z2238 44),Z3708,Z973⟩⟩,⟨⟨(R Z269 u5 5),Z1296,(R u113 Z2636 113),Z3930⟩,⟨(R (R Z596 u92 92) u108 108),Z1591,(R u57 Z3118 57),(R Z4017 u27 27)⟩,⟨Z802,(R u101 Z1937 101),Z3469,Z4116⟩,⟨Z1051,Z2342,Z3778,Z1051⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1393 u89 89) u123 123),(R u50 Z2760 50),Z3952⟩,⟨(R Z673 u30 30),(R u128 Z1642 128),(R Z3235 u64 64),(R Z4038 u27 27)⟩,⟨Z869,(R u56 Z2028 56),Z3534,Z4142⟩,⟨Z1124,Z2375,Z3833,Z1124⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u56 Z1186 56),Z2435,Z3895⟩,⟨Z453,Z1538,(R u56 Z2813 56),Z3979⟩,⟨(R u71 Z739 71),(R Z1817 u97 97),Z3328,Z4065⟩,⟨(R Z938 u27 27),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3644,(R Z938 u27 27)⟩⟩,⟨⟨Z161,Z1210,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3913⟩,⟨Z493,Z1563,(R u57 Z2925 57),Z3999⟩,⟨Z775,(R u101 Z1896 101),Z3405,Z4099⟩,⟨(R (R Z996 u28 28) u52 52),Z2299,Z3738,(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨Z293,(R (R Z1313 u30 30) u58 58),(R (R u116 (R Z2696 u114 114) 116) u120 120),Z3938⟩,⟨Z602,Z1603,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4022⟩,⟨(R u1 Z817 1),(R u101 Z1941 101),Z3508,Z4122⟩,⟨Z1064,Z2348,Z3786,Z1064⟩⟩,⟨⟨(R u71 Z361 71),(R Z1494 u89 89),(R u56 (R u50 Z2766 50) 56),Z3959⟩,⟨Z679,(R u37 (R u1 Z1677 1) 37),(R u128 (R u124 Z3291 124) 128),(R Z4042 u27 27)⟩,⟨Z876,(R u57 Z2067 57),Z3566,Z4151⟩,⟨Z1128,Z2386,Z3861,Z1128⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1193,(R u44 Z2442 44),Z3899⟩,⟨Z457,Z1543,(R u56 Z2862 56),Z3983⟩,⟨(R u71 Z748 71),Z1831,Z3339,Z4070⟩,⟨Z952,(R u44 Z2224 44),Z3663,Z952⟩⟩,⟨⟨Z184,Z1222,Z2594,Z3920⟩,⟨Z538,(R Z1579 u27 27),(R u57 Z3011 57),Z4005⟩,⟨Z787,(R u37 Z1908 37),Z3434,Z4105⟩,⟨(R Z1017 u92 92),(R (R Z2325 u105 105) u125 125),Z3757,(R Z1017 u92 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R (R Z1337 u89 89) u92 92) u122 122),(R u113 (R u101 Z2732 101) 113),Z3942⟩,⟨Z615,(R (R Z1627 u28 28) u30 30),(R u128 Z3200 128),Z4026⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 (R u7 Z1973 7) 37),Z3515,Z4130⟩,⟨Z1077,Z2362,Z3801,Z1077⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1498 u89 89) u125 125),(R u50 Z2770 50),(R Z3963 u27 27)⟩,⟨Z699,(R u50 Z1728 50),(R u128 (R u124 Z3303 124) 128),(R Z4049 u27 27)⟩,⟨(R u50 Z880 50),(R u57 Z2080 57),Z3596,Z4167⟩,⟨(R u7 Z1139 7),Z2394,Z3874,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u7 Z1148 7),Z2414,Z3879⟩,⟨Z440,Z1531,Z2799,Z3969⟩,⟨(R u7 Z713 7),(R (R (R Z1761 u66 66) u97 97) u114 114),Z3319,Z4055⟩,⟨Z892,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3615,Z892⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1198 56),(R u128 Z2477 128),Z3904⟩,⟨Z479,Z1550,(R (R u56 Z2883 56) u64 64),Z3989⟩,⟨Z761,(R u116 Z1860 116),Z3375,Z4078⟩,⟨Z969,(R u44 Z2232 44),Z3690,Z969⟩⟩,⟨⟨Z261,(R u57 Z1245 57),(R u116 (R u113 Z2623 113) 116),Z3925⟩,⟨(R Z567 u28 28),Z1584,(R u57 Z3112 57),Z4012⟩,⟨Z797,(R u37 Z1913 37),Z3452,Z4113⟩,⟨(R Z1046 u5 5),Z2335,Z3764,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1390 u89 89) u92 92) u123 123),(R u56 Z2755 56),Z3948⟩,⟨(R (R Z647 u69 69) u73 73),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3232 u64 64),(R Z4034 u27 27)⟩,⟨Z865,Z2011,Z3528,Z4138⟩,⟨Z1105,Z2372,Z3829,Z1105⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u71 Z1172 71),Z2429,Z3883⟩,⟨Z446,Z1535,(R u56 Z2807 56),Z3973⟩,⟨(R u7 Z722 7),Z1799,Z3324,Z4060⟩,⟨Z917,Z2170,Z3620,Z917⟩⟩,⟨⟨Z157,(R u56 Z1202 56),(R u121 (R u113 Z2532 113) 121),Z3908⟩,⟨(R (R Z488 u66 66) u73 73),Z1556,(R u57 Z2921 57),Z3994⟩,⟨Z771,(R u101 Z1891 101),Z3385,Z4087⟩,⟨(R (R Z992 u28 28) u52 52),(R u44 Z2241 44),Z3710,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u124 (R u116 Z2681 116) 124),Z3935⟩,⟨(R (R Z597 u92 92) u108 108),Z1592,(R u57 Z3124 57),Z4018⟩,⟨Z808,(R u101 Z1938 101),Z3500,Z4117⟩,⟨Z1054,Z2343,Z3780,Z1054⟩⟩,⟨⟨(R u7 Z337 7),Z1447,Z2762,Z3953⟩,⟨Z674,(R Z1653 u92 92),(R Z3236 u64 64),(R Z4039 u27 27)⟩,⟨(R u50 Z871 50),(R u56 Z2030 56),Z3545,Z4145⟩,⟨Z1125,Z2379,Z3835,Z1125⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1187,(R u44 Z2436 44),Z3896⟩,⟨Z454,Z1539,(R u56 Z2815 56),Z3980⟩,⟨(R u71 Z742 71),Z1818,Z3331,Z4067⟩,⟨(R Z943 u27 27),(R (R Z2218 u105 105) u108 108),Z3651,(R Z943 u27 27)⟩⟩,⟨⟨Z162,Z1213,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3915⟩,⟨Z525,Z1568,(R u57 Z2928 57),(R Z4000 u27 27)⟩,⟨Z777,(R u101 Z1901 101),Z3412,Z4101⟩,⟨Z999,(R u101 Z2304 101),Z3739,Z999⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u37 Z2710 37),Z3939⟩,⟨Z603,Z1604,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4023⟩,⟨(R u1 Z823 1),Z1958,Z3509,Z4123⟩,⟨Z1067,Z2349,Z3787,Z1067⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1495 u89 89) u125 125),(R u56 Z2767 56),Z3960⟩,⟨Z680,Z1712,(R u128 (R u124 Z3296 124) 128),(R Z4043 u27 27)⟩,⟨(R u50 Z877 50),(R u57 Z2070 57),Z3568,Z4152⟩,⟨(R u7 Z1132 7),Z2388,Z3866,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1194,(R u44 Z2446 44),Z3900⟩,⟨Z459,Z1544,(R u56 Z2869 56),Z3984⟩,⟨(R u71 Z749 71),(R u44 Z1833 44),Z3351,Z4071⟩,⟨Z954,(R u44 Z2225 44),Z3665,Z954⟩⟩,⟨⟨Z185,Z1225,(R (R Z2615 u49 49) u52 52),Z3921⟩,⟨(R Z540 u73 73),Z1580,(R u57 Z3013 57),Z4007⟩,⟨Z790,(R u37 Z1909 37),Z3439,Z4106⟩,⟨Z1023,Z2329,Z3758,Z1023⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1338 u89 89) u92 92) u122 122),(R u101 Z2736 101),(R Z3943 u27 27)⟩,⟨(R Z621 u5 5),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z3209 u122 122) u125 125),Z4027⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z3517,Z4131⟩,⟨(R Z1097 u30 30),Z2365,Z3823,(R Z1097 u30 30)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z1499 u89 89) u125 125),(R u50 Z2771 50),Z3964⟩,⟨Z702,(R u50 Z1729 50),(R u128 (R u124 Z3309 124) 128),Z4050⟩,⟨Z881,Z2117,Z3610,Z881⟩,⟨(R u7 Z1141 7),Z2401,Z3875,(R u7 Z1141 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296215 ok2296215)
