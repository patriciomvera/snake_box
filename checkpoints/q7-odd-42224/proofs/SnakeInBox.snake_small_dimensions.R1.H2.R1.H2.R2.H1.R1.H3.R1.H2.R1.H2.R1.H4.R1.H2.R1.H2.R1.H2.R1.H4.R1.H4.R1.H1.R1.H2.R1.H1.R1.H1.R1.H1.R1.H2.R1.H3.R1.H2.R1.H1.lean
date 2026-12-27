import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2446693 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1843413) (lf 116559775957036) (lf 141839281831940)) (node (lf 10478164982626875818004) (lf 8523735147) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 10920724719606218145800) (lf 8658067553) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 31339772715033) (lf 3539285) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 148437157003280) (lf 68725987057693) (lf 1884262) (lf 148437157003280)) (node (lf 18143888220177) (lf 1007715) (lf 18143888220177) (lf 18143888220177)) (node (lf 4228243499) (lf 3244303) (lf 4228243499) (lf 4228243499)) (node (lf 16979959965) (lf 3408231) (lf 16979959965) (lf 16979959965))) (node (node (lf 46732801122323) (lf 6778806307) (lf 46732801122323) (lf 46732801122323)) (node (lf 55528357404707) (lf 8389615675) (lf 55528357404707) (lf 55528357404707)) (node (lf 11879702697) (lf 3457321) (lf 11879702697) (lf 11879702697)) (node (lf 140200551833775) (lf 3391869) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 100615985504407) (lf 7315742821) (lf 100615985504407) (lf 100615985504407)) (node (lf 30239321546787) (lf 1711436586065690716) (lf 30239321546787) (lf 30239321546787)) (node (lf 11363446580124630417428) (lf 3350935) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1925339) (lf 138548666662936) (lf 1925339) (lf 1925339)))) (node (node (node (lf 4630618117) (lf 104576584825608357357961242) (lf 116560312827956) (lf 4630618117)) (node (lf 6375596059) (lf 8523735087) (lf 6375596059) (lf 6375596059)) (node (lf 11879653543) (lf 3252619) (lf 11879653543) (lf 11879653543)) (node (lf 11585104751532957909018) (lf 3408225) (lf 11585104751532957909018) (lf 11585104751532957909018))) (node (node (lf 1187857) (lf 69825498701915) (lf 138553498501216) (lf 1187857)) (node (lf 10625473221738958618640) (lf 811059) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11879702695) (lf 3326231) (lf 11879702695) (lf 11879702695)) (node (lf 34638576148511) (lf 3375473) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 46730922074117) (lf 13134568224772871192612) (lf 46730922074117) (lf 46730922074117)) (node (lf 55528357437477) (lf 8255135803) (lf 55528357437477) (lf 55528357437477)) (node (lf 3959857203) (lf 3522861) (lf 3959857203) (lf 3959857203)) (node (lf 5704884293) (lf 3506557) (lf 5704884293) (lf 5704884293))) (node (node (lf 10330428900450345598996) (lf 68726792478765) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 56628540203047) (lf 69826438225983) (lf 56628540203047) (lf 56628540203047)) (node (lf 1499191) (lf 3490121) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1277980) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 22541666230281) (lf 53332555816989) (lf 138550679928886) (lf 22541666230281)) (node (lf 10805829783) (lf 1657395038999380048) (lf 10805829783) (lf 10805829783)) (node (lf 32438613270563) (lf 3350935) (lf 32438613270563) (lf 32438613270563)) (node (lf 1532061) (lf 3539297) (lf 1532061) (lf 1532061))) (node (node (lf 5436219409) (lf 1843297) (lf 5436219409) (lf 5436219409)) (node (lf 15100813469) (lf 2056371) (lf 15100813469) (lf 15100813469)) (node (lf 1450033) (lf 3490073) (lf 1450033) (lf 1450033)) (node (lf 11732412989545260630046) (lf 3482023) (lf 11732412989545260630046) (lf 11732412989545260630046))) (node (node (lf 46732801122309) (lf 13208400242012121219110) (lf 46732801122309) (lf 46732801122309)) (node (lf 55528894341157) (lf 16980598971) (lf 55528894341157) (lf 55528894341157)) (node (lf 3691405331) (lf 3424565) (lf 3691405331) (lf 3691405331)) (node (lf 55531042086981) (lf 3408255) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 88520954929289) (lf 8389501005) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617059377319) (lf 115457138711704186097745982) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015642742935) (lf 3260747) (lf 105015642742935) (lf 105015642742935)) (node (lf 6107603027) (lf 100066832859176) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 24740957921293) (lf 68725987057749) (lf 125358553464916) (lf 24740957921293)) (node (lf 1318945) (lf 1007735) (lf 1318945) (lf 1318945)) (node (lf 11068532859376786243596) (lf 3547567) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 2072757) (lf 3457381) (lf 2072757) (lf 2072757))) (node (node (lf 1220629) (lf 12987084341976316379168) (lf 1220629) (lf 1220629)) (node (lf 24741763391523) (lf 2056315) (lf 24741763391523) (lf 24741763391523)) (node (lf 3288703017) (lf 3211559) (lf 3288703017) (lf 3288703017)) (node (lf 12819292335) (lf 3449251) (lf 12819292335) (lf 12819292335))) (node (node (lf 1237015) (lf 1876137) (lf 1237015) (lf 1237015)) (node (lf 99517145063557) (lf 2072701) (lf 99517145063557) (lf 99517145063557)) (node (lf 12282388643) (lf 3359031) (lf 12282388643) (lf 12282388643)) (node (lf 180325276237832) (lf 100065759117336) (lf 180325276237832) (lf 180325276237832))) (node (node (lf 32437539397651) (lf 68726792429613) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339370061833) (lf 140203706269886) (lf 31339370061833) (lf 31339370061833)) (node (lf 100617260679318) (lf 3391829) (lf 100617260679318) (lf 100617260679318)) (node (lf 1531274456545771540) (lf 125355600674856) (lf 1531274456545771540) (lf 1531274456545771540))))) (node (node (node (node (lf 1204357) (lf 1745049) (lf 1409068) (lf 1204357)) (node (lf 2214846487) (lf 7449960495) (lf 2214846487) (lf 2214846487)) (node (lf 10920724719606218129416) (lf 3187075) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 31339638497305) (lf 3359067) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 1302673) (lf 68725718556701) (lf 2064508) (lf 1302673)) (node (lf 53328528777241) (lf 1007699) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449468971) (lf 3260687) (lf 7449468971) (lf 7449468971)) (node (lf 1135009372759752860) (lf 3359083) (lf 1135009372759752860) (lf 1135009372759752860))) (node (node (lf 29139004497941) (lf 1603340847750594628) (lf 29139004497941) (lf 29139004497941)) (node (lf 55528894275619) (lf 8523833451) (lf 55528894275619) (lf 55528894275619)) (node (lf 11879653521) (lf 3522857) (lf 11879653521) (lf 11879653521)) (node (lf 140200551833759) (lf 3416479) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 86871620378770) (lf 8389501035) (lf 86871620378770) (lf 86871620378770)) (node (lf 56627600613411) (lf 1711438235534458972) (lf 56627600613411) (lf 56627600613411)) (node (lf 1387137825643986964) (lf 3547567) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15705260236) (lf 92369446043676) (lf 15705260236) (lf 15705260236)))) (node (node (node (lf 2483200005) (lf 14967087323) (lf 1474612) (lf 2483200005)) (node (lf 4228112407) (lf 13503584176538450182190) (lf 4228112407) (lf 4228112407)) (node (lf 11879653541) (lf 3285391) (lf 11879653541) (lf 11879653541)) (node (lf 11585104749883086422042) (lf 3440993) (lf 11585104749883086422042) (lf 11585104749883086422042))) (node (node (lf 5435957261) (lf 69825498701855) (lf 138553766936676) (lf 5435957261)) (node (lf 10805829785) (lf 679987) (lf 10805829785) (lf 10805829785)) (node (lf 16040468655) (lf 3408153) (lf 16040468655) (lf 16040468655)) (node (lf 69823216705591) (lf 3408241) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 46732801155093) (lf 1603340847750348836) (lf 46732801155093) (lf 46732801155093)) (node (lf 29139809902597) (lf 17114833147) (lf 29139809902597) (lf 29139809902597)) (node (lf 3557187619) (lf 3178801) (lf 3557187619) (lf 3557187619)) (node (lf 6778626117) (lf 3539325) (lf 6778626117) (lf 6778626117))) (node (node (lf 10330428896601853558792) (lf 8389501029) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 10846928735012546469922) (lf 115457138711704186634747998) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 93696104730989123407855654) (lf 3162443) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794705) (lf 125354795368476) (lf 794705) (lf 794705)))) (node (node (node (lf 2751602697) (lf 51133398294557) (lf 116560715481146) (lf 2751602697)) (node (lf 14966595743) (lf 1657395038999380016) (lf 14966595743) (lf 14966595743)) (node (lf 58827831877675) (lf 3449251) (lf 58827831877675) (lf 58827831877675)) (node (lf 2072763) (lf 3375461) (lf 2072763) (lf 2072763))) (node (node (lf 82814444134824463330082835) (lf 12987084341976450695248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 10805780625) (lf 8523800679) (lf 10805780625) (lf 10805780625)) (node (lf 3288719405) (lf 3522841) (lf 3288719405) (lf 3288719405)) (node (lf 11732696719070832476190) (lf 3539313) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 86321931657363) (lf 16040911015) (lf 86321931657363) (lf 86321931657363)) (node (lf 55528894275589) (lf 17114816747) (lf 55528894275589) (lf 55528894275589)) (node (lf 3959840787) (lf 3473717) (lf 3959840787) (lf 3959840787)) (node (lf 125908377247941) (lf 85772107743256) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 10805780631) (lf 8389500973) (lf 10805780631) (lf 10805780631)) (node (lf 127005875314855) (lf 115457138711701987074490430) (lf 127005875314855) (lf 127005875314855)) (node (lf 855784546461073558) (lf 3342667) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5704933395) (lf 116559507521576) (lf 5704933395) (lf 5704933395)))) (node (node (node (lf 24740957888517) (lf 53332555767837) (lf 138552693194836) (lf 24740957888517)) (node (lf 18144022470681) (lf 974947) (lf 18144022470681) (lf 18144022470681)) (node (lf 3288719399) (lf 3178765) (lf 3288719399) (lf 3288719399)) (node (lf 1417373) (lf 3506533) (lf 1417373) (lf 1417373))) (node (node (lf 29138736029715) (lf 15101321377) (lf 29138736029715) (lf 29138736029715)) (node (lf 29139809902627) (lf 8523849851) (lf 29139809902627) (lf 29139809902627)) (node (lf 3288702993) (lf 3227943) (lf 3288702993) (lf 3288702993)) (node (lf 12819292319) (lf 3187075) (lf 12819292319) (lf 12819292319))) (node (node (lf 30238247673875) (lf 109412288176133265261609002) (lf 30238247673875) (lf 30238247673875)) (node (lf 125905424130181) (lf 14020102025499227553884) (lf 125905424130181) (lf 125905424130181)) (node (lf 12282388627) (lf 3359035) (lf 12282388627) (lf 12282388627)) (node (lf 180325276221448) (lf 116558433779736) (lf 180325276221448) (lf 180325276221448))) (node (node (lf 50031738724379) (lf 59930162339885) (lf 50031738724379) (lf 50031738724379)) (node (lf 10920724719606218145828) (lf 8658083965) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 104465886920854) (lf 3424597) (lf 104465886920854) (lf 104465886920854)) (node (lf 1531270608053633044) (lf 138549740404776) (lf 1531270608053633044) (lf 1531270608053633044))))) (node (node (node (node (lf 1335443) (lf 1843353) (lf 125355869110316) (lf 1335443)) (node (lf 4228128799) (lf 8523735143) (lf 4228128799) (lf 4228128799)) (node (lf 92919941079177) (lf 3195139) (lf 92919941079177) (lf 92919941079177)) (node (lf 1531963) (lf 3490139) (lf 1531963) (lf 1531963))) (node (node (lf 1433759) (lf 68725718491165) (lf 2080894) (lf 1433759)) (node (lf 53328528777233) (lf 1007667) (lf 53328528777233) (lf 53328528777233)) (node (lf 4228243495) (lf 3326223) (lf 4228243495) (lf 4228243495)) (node (lf 1564735) (lf 3285391) (lf 1564735) (lf 1564735))) (node (node (lf 46731190542357) (lf 1603340847750594596) (lf 46731190542357) (lf 46731190542357)) (node (lf 29140078370853) (lf 8523833435) (lf 29140078370853) (lf 29140078370853)) (node (lf 797232803100295312) (lf 3440941) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12752126112) (lf 3441021) (lf 12752126112) (lf 12752126112))) (node (node (lf 1253401) (lf 7315742765) (lf 1253401) (lf 1253401)) (node (lf 30239724216359) (lf 16980599021) (lf 30239724216359) (lf 30239724216359)) (node (lf 1387139475112755220) (lf 3342663) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 5167947789) (lf 94568469331996) (lf 5167947789) (lf 5167947789)))) (node (node (node (lf 11074183301) (lf 53332555817045) (lf 116560447045686) (lf 11074183301)) (node (lf 6375596055) (lf 131407344877742) (lf 6375596055) (lf 6375596055)) (node (lf 792726454291169416) (lf 3293443) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1532085) (lf 3490145) (lf 1532085) (lf 1532085))) (node (node (lf 3288473609) (lf 140202833862815) (lf 139654889193596) (lf 3288473609)) (node (lf 15100813471) (lf 13651140118577370775602) (lf 15100813471) (lf 15100813471)) (node (lf 12819226791) (lf 3424537) (lf 12819226791) (lf 12819226791)) (node (lf 69823216705583) (lf 3441009) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 29139004465157) (lf 1062975421309026468) (lf 29139004465157) (lf 29139004465157)) (node (lf 55528894308389) (lf 16980599019) (lf 55528894308389) (lf 55528894308389)) (node (lf 3557187603) (lf 3375413) (lf 3557187603) (lf 3557187603)) (node (lf 6778691653) (lf 3359103) (lf 6778691653) (lf 6778691653))) (node (node (lf 10330428900450345598984) (lf 7315693645) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 10847144912193109418018) (lf 115457138711704186634747966) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 93696104703966975552176150) (lf 3195211) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 663569) (lf 138548935098396) (lf 663569) (lf 663569)))) (node (node (node (lf 2751668233) (lf 68725718605853) (lf 1523770) (lf 2751668233)) (node (lf 12819095703) (lf 1657395038999150640) (lf 12819095703) (lf 12819095703)) (node (lf 1417261) (lf 3482023) (lf 1417261) (lf 1417261)) (node (lf 1482925) (lf 3391845) (lf 1482925) (lf 1482925))) (node (node (lf 10134659219) (lf 12987084341976450695200) (lf 10134659219) (lf 10134659219)) (node (lf 15100813457) (lf 8523800631) (lf 15100813457) (lf 15100813457)) (node (lf 3288719401) (lf 3522845) (lf 3288719401) (lf 3288719401)) (node (lf 12819325111) (lf 3359091) (lf 12819325111) (lf 12819325111))) (node (node (lf 99516071190675) (lf 1892581) (lf 99516071190675) (lf 99516071190675)) (node (lf 99517145063587) (lf 17114816731) (lf 99517145063587) (lf 99517145063587)) (node (lf 12282405043) (lf 3506485) (lf 12282405043) (lf 12282405043)) (node (lf 21878325319) (lf 92369177608216) (lf 21878325319) (lf 21878325319))) (node (node (lf 720660063086346376) (lf 7315497005) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1035923583082487970) (lf 140204511707326) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 104465887019174) (lf 3277139) (lf 104465887019174) (lf 104465887019174)) (node (lf 1522266157712302098) (lf 1376296) (lf 1522266157712302098) (lf 1522266157712302098)))) (node (node (node (lf 42334217805837) (lf 68725987057741) (lf 1835104) (lf 42334217805837)) (node (lf 53328528793629) (lf 974931) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228259887) (lf 3162383) (lf 4228259887) (lf 4228259887)) (node (lf 2072749) (lf 3539301) (lf 2072749) (lf 2072749))) (node (node (lf 46730922074131) (lf 6913040483) (lf 46730922074131) (lf 46730922074131)) (node (lf 55528088969251) (lf 8389615723) (lf 55528088969251) (lf 55528088969251)) (node (lf 3288670225) (lf 3408169) (lf 3288670225) (lf 3288670225)) (node (lf 17114325175) (lf 3219847) (lf 17114325175) (lf 17114325175))) (node (node (lf 1252030385236402194) (lf 16846282987) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 8412490009117514285188) (lf 1711438235534573676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1387139475112869924) (lf 3440955) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 181426532859980) (lf 1245208) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 1286173) (lf 1067481769849749676) (lf 1286173) (lf 1286173)) (node (lf 10920688686960707141640) (lf 70927023841377) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 31339772813353) (lf 3473749) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544200348022960848916) (lf 139649252048936) (lf 12544200348022960848916) (lf 12544200348022960848916))))) (node (node (node (node (lf 10872832132) (lf 6376104027) (lf 138550008840236) (lf 10872832132)) (node (lf 6375612447) (lf 7449927727) (lf 6375612447) (lf 6375612447)) (node (lf 97318121824393) (lf 3227907) (lf 97318121824393) (lf 97318121824393)) (node (lf 11585104751532957909034) (lf 3318163) (lf 11585104751532957909034) (lf 11585104751532957909034))) (node (node (lf 11678236816) (lf 1826911) (lf 125359358771296) (lf 11678236816)) (node (lf 53328528744465) (lf 811091) (lf 53328528744465) (lf 53328528744465)) (node (lf 7449600047) (lf 3358995) (lf 7449600047) (lf 7449600047)) (node (lf 34638576148527) (lf 3309935) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 29138736029701) (lf 1603336999258325028) (lf 29138736029701) (lf 29138736029701)) (node (lf 24741763391493) (lf 8523833403) (lf 24741763391493) (lf 24741763391493)) (node (lf 3691421747) (lf 3457325) (lf 3691421747) (lf 3691421747)) (node (lf 1613893) (lf 3473789) (lf 1613893) (lf 1613893))) (node (node (lf 10330320810210796666888) (lf 59930565189677) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 56628540153895) (lf 139105000063196) (lf 56628540153895) (lf 56628540153895)) (node (lf 99517749035156) (lf 3424585) (lf 99517749035156) (lf 99517749035156)) (node (lf 7315628109) (lf 116558702215196) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 2751537157) (lf 68725987057755) (lf 1490998) (lf 2751537157)) (node (lf 6375858207) (lf 8657936433) (lf 6375858207) (lf 6375858207)) (node (lf 32438747504683) (lf 3326211) (lf 32438747504683) (lf 32438747504683)) (node (lf 1532077) (lf 3514795) (lf 1532077) (lf 1532077))) (node (node (lf 5435957257) (lf 123160269373598) (lf 5435957257) (lf 5435957257)) (node (lf 10805813401) (lf 2056419) (lf 10805813401) (lf 10805813401)) (node (lf 16040452263) (lf 3473689) (lf 16040452263) (lf 16040452263)) (node (lf 69823216705567) (lf 3457393) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 46732801187861) (lf 1892455) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140078338053) (lf 16980599003) (lf 29140078338053) (lf 29140078338053)) (node (lf 3959873587) (lf 3391797) (lf 3959873587) (lf 3959873587)) (node (lf 5704818693) (lf 3383707) (lf 5704818693) (lf 5704818693))) (node (node (lf 10330428900450345582600) (lf 7315693613) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 100616656707747) (lf 115457138711704186634616894) (lf 100616656707747) (lf 100616656707747)) (node (lf 105015642841255) (lf 3244363) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223377) (lf 94569274638376) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 92919001391241) (lf 53332555767885) (lf 1736788) (lf 92919001391241)) (node (lf 14966579351) (lf 1657395038864932912) (lf 14966579351) (lf 14966579351)) (node (lf 11068532859376786292772) (lf 3514795) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1482909) (lf 3424613) (lf 1482909) (lf 1482909))) (node (node (lf 12013707411) (lf 12987084341976450596896) (lf 12013707411) (lf 12013707411)) (node (lf 1351717) (lf 7986798647) (lf 1351717) (lf 1351717)) (node (lf 26941055115281) (lf 3277089) (lf 26941055115281) (lf 26941055115281)) (node (lf 17114325179) (lf 3252619) (lf 17114325179) (lf 17114325179))) (node (node (lf 86321931657349) (lf 1892521) (lf 86321931657349) (lf 86321931657349)) (node (lf 125905424130211) (lf 17114816699) (lf 125905424130211) (lf 125905424130211)) (node (lf 12550856883) (lf 3522869) (lf 12550856883) (lf 12550856883)) (node (lf 5436383241) (lf 94568200896536) (lf 5436383241) (lf 5436383241))) (node (node (lf 32437673631771) (lf 68726792429645) (lf 32437673631771) (lf 32437673631771)) (node (lf 1384489) (lf 140204511576254) (lf 1384489) (lf 1384489)) (node (lf 104465887019158) (lf 3375445) (lf 104465887019158) (lf 104465887019158)) (node (lf 1531274456545771588) (lf 123156577386536) (lf 1531274456545771588) (lf 1531274456545771588)))) (node (node (node (lf 9887797112474236461060) (lf 53332555702301) (lf 1867876) (lf 9887797112474236461060)) (node (lf 53328528793625) (lf 974899) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449485359) (lf 3211535) (lf 7449485359) (lf 7449485359)) (node (lf 2072733) (lf 3359079) (lf 2072733) (lf 2072733))) (node (node (lf 29139004465171) (lf 7181475939) (lf 29139004465171) (lf 29139004465171)) (node (lf 29140078338083) (lf 8389615707) (lf 29140078338083) (lf 29140078338083)) (node (lf 11215841098488869093392) (lf 3424553) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 140200551866551) (lf 3375485) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 100615582834835) (lf 1941613) (lf 100615582834835) (lf 100615582834835)) (node (lf 1368103) (lf 1711438235534573660) (lf 1368103) (lf 1368103)) (node (lf 1387139475112869908) (lf 3277119) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1794253) (lf 125354526933016) (lf 1794253) (lf 1794253))) (node (node (lf 18143888236565) (lf 1957999) (lf 18143888236565) (lf 18143888236565)) (node (lf 10920724715757726105608) (lf 8658083937) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 31339772813337) (lf 3490133) (lf 31339772813337) (lf 31339772813337)) (node (lf 1531274456545656852) (lf 100067101294636) (lf 1531274456545656852) (lf 1531274456545656852))))))
set_option maxRecDepth 524288 in
private def p2446693 : Prog := (q (q (ReplayFast.packedGroup 6 0x4e41a5449984d6033424c833d085e0e54264c4c902b90b5613580cd08f108de22e82f905aa08ba049c2b105a60b540ba822f05f2094c14640918122024c11b434b86960b8a277c27305c50d96025836507960f141ab837b08ad0d96025846f05be0cfc15183648707060c066847b06aa0d4c18b843b0705129617d82f28637098c15e82dc85030a24140844e85e307ac23642eb84d6128a11bc4a502ed00860f58236803f008418d801e85870a141c282f105860dd2162c2c505d50dc6021837089db07ac14a44eb84de0a4a236c2ff08d913a609c813689cf0e741a18136825b04b409782f4891b0734246845b049513560aa817488d3055c234439187220c641a8426784ce135223ec0c9027209bc23e43cd879a0a42272c2f308920a4a26dc4db04f2138e21d83c705b9138616e84490521137e13580cd05ba0dfc0ae44dd86fe118a26dc2790129136612182a703ed135e13981390945059e10c84d705b5026e0aa8166810301dc04d8080834f06a40d3830c893701ec24d44d7878a0dec0ff44d5847e0252041c08300d5134e1b78241060d13460d582ec863f09c416d40bd848202f2070c0b901c203ea05ec0bd04890a0e052823883d30a5c0f481ef063d084e1828307063e0a0c1b7420783e201ec109820903e2081c0fc449b83e20834114820887d7021404382ee86c70b1c11583ea83d30a5c14981e906c5123e16381ad05120bb21c1c04b019a0e0a228c28505660baa202c261047e09121f5c1af05dd0f3e03c818a8607046408b801f02260c0c18d43bd86a60c5409b43bb818a10121dcc183093612621dbc43b048902560648244806b05d40bc8095006a018a1d8c2c707090ebe10d81fe874704e413781eb08a10e3e095828c870f0734123436385020d8a1c2c2b3050a0bb21c1c1cd091d0dd6114822b089d04de00a8102803304dc00c811886db07cc0fc433f8096057a192c26f0929076600a81d88613043c18441cf839e07fa187c139052d0c2e14b833f0759075619281d4855b008c0a2416b856a05aa0a5c14b029a0c1a0fac22903ba0c2c0fa830f04820ab21b4c26b07f10d861f180cd07d50c3e1b0830e86530d841944001870e000219dc3b706750d8e1de836c860b0ef41824021877600821a1c36306850d261b1834886cf0ee41b3431d871e0c72193c38f06d10c861d883ae84b70f3c12d4209879e0822019c3cf0065096e1d1825a84130e0c104431d870a08220fac37503e900ce193803280430c74010430d86420082000c30d00010c3e187800081d30adc07444cf850a133611e825086bf06f40e24323864600820d8c35f03610c1618280008997039c07f435b879e0d6a264c2a904890ab61e782ac894b0ac417b445788ae057a1d2c4a505bd06ce09a813d03660d7e1af802086470e941914405819a1012240c1470901131e1a080fa88cf05dc0ba806108cd06e60dd81b9004d131606880c507f1130e0a3844688a7050c229425d85f20bdc158825d02ea03cc14644c18382070c01344bf8286009a25ec1eb052d12ee0a481628973057c1b2c36503f112de16084b584420b7a1b9c043069d07761b981dc89330334081447d847a11f424c8244869f01bc1a7815e8967051c0b6417382e604140b344b1854a0aa417084af86660912256c45b048512ae10c81f889530a8c0fc4497839a125a22bc2ab03f10d0622b8340894f0b84252c47103f1128e16e834b88920a5a09fc13f06960082230c33304850e660518238866711841cc432d87720cb218cc31906650c7e18f802089430d3c037449f887a058a18ac31506810cfe1dc833e893b07ac11c436f86de077224dc06f06820ec41974499872a0cf224bc23d048512560e6824a8927013c248c21b0919123e12382a703f512360e681fe891706940ba4489859610921b8c0a306a30054037407180e20432185c1dd06160dc2198c38f06610c4e1a8835306260c541e28399090f0b84242c2a10489120e0a4844683b307ac0ec4481856e039c0b5447f848a0a8416e447d81ce03ea23dc04b02c90dae059814303890d7e19183a506bd0c0e181836b03b911e611e824485e70aec16e42f185e60a641784477858e061a23ac29f054a0bba239c247087a0572238c3c506f70ee41bd446f854a0b7a236c28505210db61b681dc885b0b4416b842c88d70ed41df4469836a05da233c0f1004d11961b2816288c70b0416f44558232115416e446187620f1a22fc0ef02b205e222ec1bd05e9116e1cc83b106f9116607881b902f5115e18a8352866b0c6419a4455878e0d1e1d8834688a705040134451852e092c1e1c3ab072b0f0c1ca444b84460b821bcc23908960de21cbc3b9072d113e01081dd063e0ef41b6444d82ea05e404a8062871b0e3c1c643c18782112e1e1838888930e7c1d543cd87520ed61e783cc86af0c641ab434f869e0f0c1954365862e0d52156c3b505590c961b2831180420c441924447818a0572222c0d102b9110e0a482e102be0dfe21983c4862f0c5c1bf44418292057a1cfc3c307810d661e7839e81bb0f3c1ac40038006001406e43098002008418283bd063d0c1e0008309060d10fe122843d86a610ee1d883988873051c0af443787860de221ac00103ba0c1c1db836e88670c4c1a8443185820b72217c3c3069d0d2e18e83bb069503a6074828704a1) (q (ReplayFast.packedGroup 6 0xa7414c825907ea07ac18083a509ae013c281402380a201b420e81d30406105c09a829b059603e40ac819b0046107c0e6823706fa10ec12380d109e9008e0de82cb05ee0d3c12c802300e604b40bd4023837a07140ce812b051a05140f08023045d066e10d828e81f306f40bb845d02ea0bdc030812f0a0d024e180853280a301b41018255053a095c1028051083e105c1fa81cd01260e6c18b81f704321072028c06d040a095c0fd820304aa0a7414f841b085610a41fd81eb039a033410081e3073a0e6c1ab8349064e0c5c0b181db03ee124c028801301f2083410b83ed0322066c20a840704de0c0a0fdc06d0406095414e82d904ae107c1fa8417039a0334100839b062e07ec02782b680db01b41ee4001851600041d3434f85960bd21a0c4c108cd08de14e81cd03ed080614d838683c70a6c14f841b085603340e6847283a710941598420834310f4124409f83a6078a049c29b0a61024628e815c811b0864180847080db12ac0328091095601b40468425026a0fbc20b804b037a0a7414f833f06aa0cc418b81b5083e09641fa801500d601640bb817b05620d3a046c08d00da095c12a81830a5a0fdc10083f90a1e08da046c25704aa024c046849707f1025e215838308350236036825704aa08041fb84270852005404684de812701b412b8255053a107c1f781a106aa0d4c18b843b036a14941f9406d8956019403680918306109404983f480db01b404b823109560a642118425026a06f404f83f504b2107c0f5826b06020bac270813104fe02440e2409f802a027c1f4819b08060314295409780ca025c1a0825901260a6c14f841f033a100c13780d1087d0d061a0836183060fd21a7c159025b04b407a434187ea0054147809f853e0dca04bc4ab084901b612a8257053601b404b81830a5a0fec1b483c106020f8c28c83c5072e066c1dd8244812f095c12a806d053e107c04b83fb06d20f0418083e30a320f2c1ab819b0776057204bc29b053e03340ae835308760914135842280db12ac032848900da060c1f8809707f901b6127841f07ea0b64066829f02ba0d4c00a8341062a03fc08d8355064e023409e81d900da027c0ea4097837a117417b825302f605d404b84be846f095c14e829b0a5a12b41f94091812208da0d0c29f067e057c0ae8419008603441f381a108010ade211828f833e0fa209ac2b70841023614d829f019a05741a08353051e0eda036c015053e0d3c021836102ba0d041aa813d026a0cc4193838d00da0764010808d03a90d8606683bb06c2068421542b7856e103a1f7c20108390eee26283bb07dd10fe21f815c8a670a7414c8219098514c6066826b048914be0ab84148a5310ec12144ab8566108412b852907e911c623884aa87f30a7414d83f307f60fe41b484ad836a0734256452d84ae09541fc4529830614a429682fb09be107a296c015030614a4211841f019a0d0409c84f48a5704e41a045298566149e12a84208a4b025428544df85320a7c26f4497882e0f0e1c1841e812b0a6c137809486830a7c1a081028507125c1e1829083df07bc141452384e20894171452184e60b721b6c36d02c9147e15e80ec8987073413581f708e311c416d4481832610521b9c0a306e505ae0628164829f053c0b5416d82fa12020a8c17d0985016e0a8805b02d901a604580688a3b0d4c219843b078a11fa28dc26b0495146614c82dc82d706ac0b5446f885e0e7c237815e86db01340a5403d807a0db228bc13d026a0dd228ac1eb09ad144e17f83a3839a0e8a22ac279019211520a1c2790285140616084bb06fe0b82065c0cb01760c1a272c01700e90e8e06483a283d30bfc0f442c385fe0b0a164c2fb09c9081e164820683870bec28040918386024224dc2c909350d061a0815c89b30c0417141b5809607340fd4157836a055c0ba4491892213641fa451184d60bca287c26f033a0fba286c41b0a17067420044d984ae102c12c842103d6107c26c842308da13d60ce840288db09bc23c83c308d9136614282ff057609ac27044918306102a23cc0d104de11e21f8c17f03060fc21bcc0a304360de4022849088d711ac1d8425d84ba0f8224fc437092109760bf84108287073426c409382860f74049825d093e080427d8197031a10541f482c104d613d41708223082d13d613583c5082e0e5c1bd81cd008a13d224fc25d093e1072284c1cd0446136224fc26b07820fa40cb84fa84bb096420f41c184de034424f84788287024c1ee8423033213ea049c1bd0382097404981430383009422c81c1097f056c0314143837a097411d822d097e0d7a049c09302860424013809702f5024e0de81c50122024c0de81c50122097412b845d0a0f0a340f0822e878307ac18083c089b30b841e2837b072e1362282c0d102c5140e1f4819b08050f06051822104720f0417141c181e207040ba44ff84d6138c27f450184d6139227fc26b08f113f611582ee899f0acc26744fb881e05fc20544f985660a141df8359099913de027804307b512d615d84b489eb07ec153824289a708fc2694461828605040dc8027067701840bd420f842a083a16fc211045208ca15ec33b0619030e01f815e805f030c183402d805a00bc14b4269857a09a416e42bf85c60a9c230420f857e0b7a0f3c2df05ba079c107836e89e707ac110834a89e3) (ReplayFast.packedGroup 6 0x3ae13580bc81b7063c20140d7857a03aa06ac3bf078e0d6c1da83210112123c018828504ad02de11482c48167049c09240a584de0c2c09b407b81a2092a03bc221073101d6052809d027d00c61498291006204fa02bc523041e015c18d836e80e3037c26680f280c3039c059405f87020d5c0f1400984620efc1e583c506920e5c004403985f600e202ac4f90461014e0bd8051897e05d201cc46b060500de0e280b10345009e1df84a4802f01ec03b844e802706ec19d400d82920702003c00d00be009c00980db01ae001a009c1e7001a0184229835f040a017c01380b704ae03e4212841f01aa073411e840b048e0e6c1cb8317078a124c1f48191033e105421182fd059500360098203001a0812009c027020a005c0dc817a801b11640288075004e11640288013001a105a009c10b06bd0036234841508be109402983e9058e086c013800d016e095c003842500aa00dc009840a804f095c08480710202037c0778027020e01d401c805301f20fa41028259027a107c24f83a0804f04040788026820311840a0402780c205c41b5802680e30404038410982120d040de836a827b1094267841e821b082c1174109820e0424086807102de0712084c10908c1041e09e810708c10506086813d80e2005c19f410182820142048c279012102f618084bc8123034404840b3804612ca008c0110201015602a805f016500ae0f5830104f61124106401f850a0f341d84009876a0d6c15d82fb04de032409c84d709b6115404a8267017a04f412582c905520a9c015848f00120224140801f03ca01e410a82e90411051622981c480f301e403d84348207095c1f940b5815a02d401340ff8146080204fc2c1088501960218234801f09640cc809f001e0194204400f833a003a009c1490046013c0b1834d06aa0d641da831703f20a9c14282ff04a2073c1c280df0916103a007c40b0a4e1224168841502ba02dc15c82b1033e0fd40078403029204e414280e300260ecc1ab8163009e0fa2071c20507b9004e17f84ec801f012c0a4818302c20d4c18a835506620d341da80dd002a03fc06f80e3001e0f94027801307ae0054035805902f20ffc0a285268027149c0a281c6801f120c1a98315069a0ed41ad80dd028a071c0a48139026e040c1e983d90026003c0ba81a503c9071e102840f02ea069417f838482bb096412f809f00ca09641fa825f055e0b9412682d1082a0a3c0e3815d009e0f740ce8235080505760a4804f053e06740ae8402853f0ebc1024025804a0ab204fc09f04bf0664205409f84b2149c1b883f507de0b34167809f09120abc147801503060ad414f832f016e0c84126825f05e101961b9806507e6067c1f384f7046a142a1b9c41706e3080c1ee4287850e04cc14a42018306080214cc26b0531048e163812281130b1c04442b583060dc2145c26f0515073e15a81ce83c705fc0f1423185f61442117c231045d02d605a841c815b02b420e423b84761072116c22d083902c6058841c840b081420e406980d213f2189c26b019a0242121c4b1062501c602880f100e211620fec1cd03fa0a9c12142bf873e10dc11182be82e703d40ba40b382aa11640598051037205cc03a43138626058a1b6c2230285066e09c819a864b0324192434f89ce125219fc1b9038903ee09c80fa866705f423e42358306031409c83bd02d508ae11583eb046900ee15d803a854b088c02782a502c60d542198317078a0afe25482e0854b0a9415584a683ef086418081cd04d60afc0fb4269827209a2127c24f071d094e129842081e703cc210425784ae108207ac24f01e90a36127828c83ef07341808219098604b609681f6864f111421e847886130054265430385821482177c22302550b7613984a485330f241cd829885970864231402f861a00bc22741e780a201cc22c402f805e10120aec0c508c9033e13984f0812705240ae4047809e024a01dc1e70076011c0674201802a0802106c273061d06be0d7820c853b0e7c1ca80c90539090e1358242853f028c100427d872a0e7c24340c78172031c21a427b84420c0427741e5858e062423b807700f20c2209ec27b0232079412540918122030c154806c820304f408041cf858e134207dc0c501f5012602481ce84d303140a3817d01ce131c0ae4089835e062404482ee835b05242224123835a061c09182ec83bf077c0f0827c849304e412441e784d2079a14ec27908fd0a6e199824a82bf09ac20c414b808610e2069c26b078102fe231837f088100ee0a5815f007602fa017c0d3005d0a6624282da8517034424a4255829212e2124c0c901f501a60428068846f125c1fa40cf819e059205fc307029602fc0ae421785520922106c2c700ee08ac23a81888403010c250816483f70bf425a40b3816613920f1c147067d076e00a810083a7073413584e30a35070e14281c2833709cc0a7c285059105360f58378824b04941284041829a01040f984b8828b039c0a74135809e10e2096c37d054214a2061c2a5054210fa02bc057029a030a06cc22108dd035606a80d9000d04ae217843708ad03e6101841680af032c1b6815c80a7014c02b80068127058c1aa83170925007613a801d023101b625782dc80a302cc0558026804701b4102806d0406107420b802308460144049841e80a301b410184170432))) (q (q (ReplayFast.packedGroup 6 0x14400dc0d3083d000600d83dd083e102c06680190026014400b822104d60c040b882e304fa0f141d5839705aa0914150820301b6104c0f584e1020e000200dc01900a2005c110841f00260c0413582e3078e0f240f58321071a07bc1198107069608e4043813e800309ac280803f04d614042028245009a000200cc423002613d200bc503002701c409c841f04de0144009830109e602ba009c15b00a2107c2058071015e004c00b826f027200640c183e1060213ca00cc26f01a206b413d80ff07c1005e20f80d100a2080c13780170436013c24640178056106a009c0710816004c00b818307b9005e244840b015e01c420f80d100860144137813903560d1400e80190232045c00d8193082a024c0a481110226043c1a68353062a10ec1248245054e02d400b80790a3e03b4045833900660c12009c489015e01c4205804300a2107c1018193082a0524061817d008e10340d781cf0282094c0098175045e043408a818e818705240928355062e124c07c40b584de03440a8835308760914153831504920394133813901c20d340a381ab068a046400d801d00320d74061801700f206940d481bf02a6089c1088208815f0a3c038841f00a205e420a826f0272108c18082c103d6128a000c241000101c6021805f84ae0fd2021c41f00a2017c021807102de0f74069842280e30664021c05f00a2107c2058043015e01c423c839d072e0d5c1e2816b04f60f82038c26f08f20ccc1ce839706860f141d68071030605fc124841501be06840de815704fe1044180811e80e301c41f04043883e102c028804304de11e41cb83c5015e0fec13d807181c602d2021c41f08160344011805f00a202bc075847907260e741cb835906ae0f1413d83e1008600340b2841504ba055c09e807081d7102c1378479072e0f140bc84150846038e1808430815f102c02f841f051e0f740c98043001a105202fc41f00a2017c21181f701f1017e0cc840b00a2107c23c839b072e0c5c1e2805f04f602bc24981c6815f102c02f841f03261054006804f01f1017e20f8051051e017a04bc411040607dc206405f815e11e41cb83ad078a09bc02f820308360c040758431026210540da81c480bf11e41cb83c504de0574211405187de014402f80e3083e066414781950326105427a840b001a095a02fc0510332102c1f78205046e0f72028c423012e107c084805f035e01440a082570376071408ec1a3049d017e13583ef00be06ec0df82b90346095c12781c50162142420b405f836a105416083ef023a051402f80e2823b038c1f7850302de102c0b084168213025c0db8453021201440e04109812e04240db811c8213038c20f81b5082a0b040a1810909f60fbc0b7814586da105a084c1b5082a050c20f83ef0212105a0a1c0e3083e017e20783ef024e105c20581cd00bd047611d81448213042420580ad815a05ba078c15902ed005e13780c90356030c1ae8345030e00740898016812f0fbc078841f012e049c20b80ad0845025e205811d07f6081404b83dc823b050c20580f1083e079408e83f2828703c4211840b083e050c20581e5882e05c6066826b02e1050e1f98369009e088c06d8415058204b622583c506f60e5c0fe40f187de05bc2058503083e038c07883fb02c20fca078c0e30816140c20f818301e2106c09c8015093103c620583c301c502d60bc8414815b088c1b682a3015900ce01f8032815b09e40e6812d028501460d78007015a02d4078805108b1078e1118364837b06d40de41df84320c040b98126839f06bc0de41c78406106a0e0c1af038906ae21981aa835b0f2c1e2835703570e5c2644141835e06fa023c0d1008d04f613f8285034206b40de40a3802a033417f804301460ad41dc814106560cb410f83950716101428b8020810700540418350807306ac01c407d80fa04f20dfc2f7084906f617a842483770be421241b7845a10920dac1b7084906be0de8424835b06fc21241a385a610920d0c2d7084905fe0a48326829705fc0a540f3860203ca0cfc1810611067602782ee82d7060c0b5406182fa0182054c21b00ca013c09c80c50046052425d834d06aa0d4c1ad83b509360e341a38321035e048c0f481ef003a0994054419780860a3a0b5c04302d5054e186844f060e044c0a983ce80bf017c2814195808a010c20441918222044c21a4017830e06240878016831f0ac4173415d8432136208ec0d102b9036608e8292815f02bc1f440a784ae0fea037c3c706420bc2016c0a7005a01ba03bc07701b20e220bcc19107d102f609c8273017905ce0f580ce82e3088c027824280af10bc02b401d8272031400e40b181620fa20b7c19707d1024e20a80cd0125058e0c1831280db09ac036405f8096088c02f81fe82c309e40e6804b01a205840da82ab054e0684282416181a209e41c0837d06ae10ec10b850481ff031407f415d84f20a920adc1990845036602180d8800b00140ad817282830e4424e4115822a077a01bc115006d009608a802480070454001413d822a068a09bc32903b9049e0ca8402824b0674223840280af0e7c02b411f827213aa085c26f061d02a60f5832306ea113c19b802105be02a2084c28b087a06b2083c297023e0a42082c4dd01250296064813905fe07ac052410184b207dc1ef40f3843a0c7a077c21905b5) (ReplayFast.packedGroup 6 0x49a003c1eb019e049c000400582de0006205800500020814016800f081600140168007000208141f784f702d20f7420b818300ca0054111819d01b601041958415010601ac12a809f00ba07c41318271026d001e003800300020814002840b07ea003401183dd081e060c0a580e7069a0d4c06e831502da018402d819f03b6004404580cb034e06ca000c005000e002c00c8009000210b403e4009801a001c00d81af0006004c00c80090282073c11781e1051a093c09781c500e605ea00dc005081600b40098019081e00340be80e701f60cf4217813501f10066005801e802700b400580050816003e21184f500ca0f72005c00d000a001c1108301001606bc01681eb0026036c20a84b707920e3411c82330132089c01081c480170014110840b00060fd40f5801301b61054005817d081d001600185030032003400782050162140c0038003035e070401280530252001407a806301e1006620583f5004e103a007c2b70602140c0018179082a0c0c1e38321017a0fd2003c40b001e080c10280190036001c01482ff003a0fd421184170152120200dc019001e0814101840b0052103c20b804f0436006c095817d0059007600e800c80530adc0068019001e081400ec27300de0b7200cc00d001e0814205802309ea0bfc06d84150292108c28181fb04420efc1e383c9050a0d6c1da8321071a022405b812303de0c4401482f104c60772007c3dd005600742058019001e0a3c032802d80060fd2007c40b005a060c00780c5067a10bc1f7847b083500b600183fa803300340158285003a102c16c82bb05f609cc16e8019029e0efc1e581ed026204cc1da835708a20e140d2808f005a052c01b8185036100b605881c480570f7427a84230006102c1b082fb081600ac28181e3082d00ae1f7801d8816007417f83dd0922006c217839f0076108c0cb800302ca03141fa401d881613d417f842303d60f74248801c8053003415d80f304e201ba013c269001900860dd811d0281007603b850280370bfc1c483ab07a200341598285016e07ac1788295050e09d4132813b0586113c1ba80850041006613984e0801302ac00440178582088c13982e1078a0dec1e58343066a0efc09c8045002a020402484a7007a081c07e8191054e02e4063821304b5004e180817280170b040a48301044212dc02b8105017e0efc1c4800b017600fc1ad81ef04720c1c03f809d03160624090830c801f03142744001801e0002006c5270001000e12c8001804e0034001850d0006009c00681270816008c20f80290032033400082ff002e0aec11081fb02be0a6403684b1077e090c153823f0482036c026803f082a004c26981f500f20c72006c20307ba107c0018001024e102c00680170052060c051400d80060004093840b0046005c014841f05fe006c142800d08460aec11081fb0386015413583bf078e0f2408d83b506420e3411580308037080c001825707aa007400b801b0053000c1f780270a1a009c1f78003024e102c011800102be0bec01483f301b6104c0a480d5086100a61f7802700020bec10283db0006049c2058163083d009e001801f0006049c2058001083e0aec1358503009e088c096401384ee004a00fc4f5084500661fa8003024e006400f840b082e008c20f826b0006049c00082fd05760404077849100960efc1e583c5078e059c04683b506320e5c19081d103e207cc034802d050200bc06c82ec803f000417f8019083e003420d83e1029a005a00cc00100320bf415d8003083e09ac0f5850303f6088427082eb07920a2403a838d047100660018019003b13d41fd401984ae105c20f823d0002001c001812708160bfc0f58285050609b4130800d012e005c10d849306ee0dec1ac838b01d207bc1ba8232802f000c281400d800613d2004c0250389000e20f80030032002420583ef015a105a004c0010032005c20f800305f60aec09c80c904de003417984d7053a0fbc1e2833d072e01ec14581d7081a03f400480df0a5d006600b800300020bec15d8514801b05f40484003883e005c09c80c901ee006400e800d081608141ee83ef082e0054192839d068603f406f801f0822055401a844d0006026a00fc25f001b00641f780190019007600c80170272107c064826f040a0f741f78181069e105a00cc41f002e04e4064800104de0bfc00c8027003a080c0f5810b07520ecc1d583ad076a0d0c1ca8367012a06641f08411002a076407e80df09aa055c0d281b9082a00a400f8363091e0752013c017083e000417f840b019209bc0f5851302160eb40d5849106e5006600b801908160074101802703320f82013c001083e0604052401d80020bfc00b841f0746105a00cc01702fa000417f841f019209bc0f5810b03560eb200bc001083e00641fa801d05760bec12b823d0566005c1ac83b5099e0e1422880b3011e063420a84ff038600e4060813b01ad00760ad80198002107c205801d05760bec01383ef01a213fc00c8102803b00741f780278002102c20f81eb08da017a00ec40b003a0036211828f040a0f7427b800d04ae08da006c41f001a120200ec40b003a102c000841f051e07ac236825707e60a2c22d8492803b107c00081eb08da029a00cc0d103a5005e20f800104de009a009c22503960a6c17040018026049c00080170032)) (q (ReplayFast.packedGroup 2 0x9cc11182e107960f1418c837b07ba0054022806703fe02840e48016800b0014102800b02b60002005c0050406000c1fa841703be0002002c40f0002056c0038001000a049c00183f507de09cc09c841707ba00340738181008a0afc19e81da800f00040ad802d000a088418080068013003401680010336) (ReplayFast.packedGroup 1 0x40cc8423000e08140038001000a05540938009035e05dc0ba818d02de016406f800307de10541fa84170582))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446693 : (runProg 5 (evenMask 217) (s2446693,get4 s2446693 0) p2446693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h43 h56 h58 h60 h92 h94 h100 h107 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u96 := (R (R (R Z4071 u32 32) u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2446693 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u124 (R u108 Z2261 108) 124),Z4008,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z675 u30 30),(R u56 Z2808 56),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z995 u52 52),(R u56 Z3278 56),(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z1402,Z3715,Z1402,Z1402⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z2345,(R (R Z4142 u43 43) u107 107),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z769,(R u57 Z2923 57),Z769,Z769⟩,⟨(R u7 Z1143 7),Z3385,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u94 Z1546 94),Z3786,(R u94 Z1546 94),(R u94 Z1546 94)⟩⟩,⟨⟨Z450,(R u57 Z2497 57),Z450,Z450⟩,⟨Z871,(R u57 Z3112 57),Z871,Z871⟩,⟨(R u96 Z1213 96),Z3512,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z1597,Z3874,Z1597,Z1597⟩⟩,⟨⟨Z525,(R u56 Z2754 56),Z525,Z525⟩,⟨Z919,(R (R Z3183 u30 30) u58 58),Z919,Z919⟩,⟨(R Z1312 u58 58),Z3613,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u101 Z1901 101),Z3958,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2299,Z4025,(R u1 Z42 1)⟩,⟨(R u7 Z720 7),(R u56 Z2815 56),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u116 Z1003 116),Z3322,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z1470 u30 30),Z3759,(R Z1470 u30 30),(R Z1470 u30 30)⟩⟩,⟨⟨Z334,Z2385,Z4151,Z334⟩,⟨(R Z779 u32 32),(R u57 Z2927 57),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u71 Z1161 71),Z3430,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1565,Z3826,Z1565,Z1565⟩⟩,⟨⟨Z455,(R Z2566 u58 58),Z455,Z455⟩,⟨Z877,(R u57 Z3124 57),Z877,Z877⟩,⟨(R u57 Z1242 57),Z3534,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z1723 36),Z3878,(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R Z569 u44 44),Z2762,(R Z569 u44 44),(R Z569 u44 44)⟩,⟨Z935,Z3231,Z935,Z935⟩,⟨Z1341,Z3658,Z1341,Z1341⟩,⟨(R u56 Z2025 56),(R (R Z3972 u43 43) u107 107),(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩⟩,⟨⟨⟨Z158,Z2333,Z4048,Z158⟩,⟨(R u71 Z736 71),(R u56 (R Z2880 u52 52) 56),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1028,Z3328,Z1028,Z1028⟩,⟨(R u96 (R u94 Z1529 94) 96),Z3764,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩⟩,⟨⟨(R u7 Z344 7),Z2435,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u96 Z800 96),(R u121 Z2941 121),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1182,Z3437,Z1182,Z1182⟩,⟨(R Z1574 u32 32),Z3830,(R Z1574 u32 32),(R Z1574 u32 32)⟩⟩,⟨⟨Z460,(R Z2616 u52 52),Z460,Z460⟩,⟨Z882,(R u121 Z3138 121),Z882,Z882⟩,⟨(R u57 Z1251 57),Z3566,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1729,Z3882,Z1729,Z1729⟩⟩,⟨⟨Z577,(R u56 Z2767 56),Z577,Z577⟩,⟨Z948,Z3235,Z948,Z948⟩,⟨Z1384,Z3666,Z1384,Z1384⟩,⟨(R u57 Z2070 57),Z3982,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨Z261,Z2341,Z4134,Z261⟩,⟨Z758,(R u57 Z2919 57),Z758,Z758⟩,⟨(R Z1102 u30 30),Z3339,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u96 (R u94 Z1539 94) 96),Z3780,(R u96 (R u94 Z1539 94) 96),(R u96 (R u94 Z1539 94) 96)⟩⟩,⟨⟨Z440,(R Z2461 u44 44),Z440,Z440⟩,⟨Z865,Z3105,Z865,Z865⟩,⟨(R u56 Z1195 56),Z3500,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u96 Z1584 96),Z3861,(R u96 Z1584 96),(R u96 Z1584 96)⟩⟩,⟨⟨Z493,(R u124 (R u116 Z2688 116) 124),Z493,Z493⟩,⟨Z904,Z3158,Z904,Z904⟩,⟨(R u121 Z1276 121),Z3572,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z3943,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩⟩,⟨⟨Z605,Z2771,Z605,Z605⟩,⟨Z987,(R (R Z3262 u123 123) u128 128),Z987,Z987⟩,⟨(R (R Z1391 u92 92) u123 123),Z3708,(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2140 u44 44) u58 58),Z3993,(R (R Z2140 u44 44) u58 58),(R (R Z2140 u44 44) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 (R u108 Z2265 108) 124),(R (R Z4009 u43 43) u107 107),(R u65 Z21 65)⟩,⟨(R u7 Z710 7),(R u56 Z2810 56),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z996 u52 52),Z3318,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨Z1408,Z3733,Z1408,Z1408⟩⟩,⟨⟨(R u71 Z320 71),Z2348,(R (R Z4145 u43 43) u107 107),(R u71 Z320 71)⟩,⟨Z771,(R u57 Z2924 57),Z771,Z771⟩,⟨(R u7 Z1145 7),Z3386,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u94 Z1551 94),Z3801,(R u94 Z1551 94),(R u94 Z1551 94)⟩⟩,⟨⟨Z452,(R (R Z2562 u52 52) u58 58),Z452,Z452⟩,⟨Z873,(R u57 Z3116 57),Z873,Z873⟩,⟨(R u96 Z1225 96),Z3515,(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨Z1598,Z3875,Z1598,Z1598⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R u56 Z2755 56),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,⟨Z921,(R (R Z3184 u30 30) u58 58),Z921,Z921⟩,⟨(R (R Z1313 u30 30) u58 58),Z3620,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3960,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u101 Z2304 101),(R (R Z4026 u43 43) u107 107),(R u1 Z43 1)⟩,⟨(R u7 Z722 7),(R Z2832 u39 39),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u116 Z1009 116),Z3324,(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z1472 u30 30),Z3760,(R Z1472 u30 30),(R Z1472 u30 30)⟩⟩,⟨⟨(R u7 Z338 7),Z2392,Z4156,(R u7 Z338 7)⟩,⟨(R u96 Z790 96),(R u57 Z2928 57),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u71 Z1165 71),Z3433,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1566,Z3827,Z1566,Z1566⟩⟩,⟨⟨Z456,(R (R Z2567 u52 52) u58 58),Z456,Z456⟩,⟨Z878,(R u121 Z3132 121),Z878,Z878⟩,⟨(R u57 Z1244 57),Z3545,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z1724 36),Z3879,(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨(R Z570 u44 44),(R u56 Z2764 56),(R Z570 u44 44),(R Z570 u44 44)⟩,⟨(R Z938 u3 3),Z3232,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1363,Z3661,Z1363,Z1363⟩,⟨(R u56 (R u36 Z2028 36) 56),Z3974,(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z2336,Z4056,(R u36 Z160 36)⟩,⟨(R u71 Z740 71),(R u56 (R Z2881 u52 52) 56),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1032,Z3333,Z1032,Z1032⟩,⟨(R u96 (R u94 Z1530 94) 96),Z3775,(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩⟩,⟨⟨Z410,(R Z2456 u44 44),Z410,Z410⟩,⟨(R u96 Z801 96),(R u57 Z3010 57),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u56 Z1186 56),Z3439,(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R Z1577 u32 32),Z3832,(R Z1577 u32 32),(R Z1577 u32 32)⟩⟩,⟨⟨Z467,(R u116 Z2627 116),Z467,Z467⟩,⟨Z884,(R u121 Z3142 121),Z884,Z884⟩,⟨(R u57 Z1254 57),Z3568,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1755,Z3939,Z1755,Z1755⟩⟩,⟨⟨(R u108 Z579 108),(R u56 Z2768 56),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z952,Z3236,Z952,Z952⟩,⟨(R Z1388 u92 92),Z3670,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u57 Z2074 57),Z3990,(R u57 Z2074 57),(R u57 Z2074 57)⟩⟩⟩,⟨⟨⟨Z264,Z2342,Z4138,Z264⟩,⟨Z759,(R u57 Z2920 57),Z759,Z759⟩,⟨(R u7 Z1135 7),Z3372,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z3782,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩⟩,⟨⟨Z443,(R u108 Z2468 108),Z443,Z443⟩,⟨Z866,(R u57 Z3106 57),Z866,Z866⟩,⟨(R u56 Z1198 56),Z3501,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u96 Z1585 96),Z3866,(R u96 Z1585 96),(R u96 Z1585 96)⟩⟩,⟨⟨Z496,Z2722,Z496,Z496⟩,⟨Z906,(R Z3179 u58 58),Z906,Z906⟩,⟨(R u121 Z1277 121),Z3589,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z3951,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩⟩,⟨⟨Z609,Z2772,Z609,Z609⟩,⟨(R Z992 u52 52),(R u56 Z3266 56),(R Z992 u52 52),(R Z992 u52 52)⟩,⟨(R (R Z1392 u92 92) u123 123),Z3710,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2141 u44 44) u58 58),Z3997,(R (R Z2141 u44 44) u58 58),(R (R Z2141 u44 44) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u124 (R u108 Z2268 108) 124),Z4011,(R u65 Z31 65)⟩,⟨(R u7 Z713 7),(R u56 Z2811 56),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z999,Z3319,Z999,Z999⟩,⟨Z1447,Z3739,Z1447,Z1447⟩⟩,⟨⟨(R u71 Z330 71),Z2349,(R (R Z4146 u43 43) u107 107),(R u71 Z330 71)⟩,⟨Z773,(R u57 Z2925 57),Z773,Z773⟩,⟨(R u7 Z1146 7),Z3390,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1553,Z3823,Z1553,Z1553⟩⟩,⟨⟨Z453,(R (R Z2563 u52 52) u58 58),Z453,Z453⟩,⟨Z875,(R u57 Z3117 57),Z875,Z875⟩,⟨(R Z1231 u120 120),Z3530,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z3876,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩⟩,⟨⟨Z546,(R u56 Z2757 56),Z546,Z546⟩,⟨Z922,(R u94 Z3193 94),Z922,Z922⟩,⟨(R (R Z1314 u30 30) u58 58),Z3651,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u37 Z1912 37),Z3961,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z2330,Z4041,(R u65 Z69 65)⟩,⟨(R u7 Z723 7),(R (R Z2855 u103 103) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1017 u92 92),Z3325,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u96 (R u94 Z1527 94) 96),Z3762,(R u96 (R u94 Z1527 94) 96),(R u96 (R u94 Z1527 94) 96)⟩⟩,⟨⟨(R u7 Z340 7),Z2418,Z4167,(R u7 Z340 7)⟩,⟨(R u96 Z794 96),(R (R u57 Z2929 57) u58 58),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u71 Z1172 71),Z3434,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1568,Z3828,Z1568,Z1568⟩⟩,⟨⟨Z457,(R Z2592 u122 122),Z457,Z457⟩,⟨Z879,(R u121 Z3136 121),Z879,Z879⟩,⟨(R u57 Z1245 57),Z3563,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u36 Z1726 36),Z3880,(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R Z571 u44 44),(R u56 Z2765 56),(R Z571 u44 44),(R Z571 u44 44)⟩,⟨(R Z943 u3 3),Z3233,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1365,Z3663,Z1365,Z1365⟩,⟨(R u56 (R u36 Z2030 36) 56),Z3978,(R u56 (R u36 Z2030 36) 56),(R u56 (R u36 Z2030 36) 56)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z2339,(R (R Z4057 u43 43) u107 107),(R u36 Z161 36)⟩,⟨(R u71 Z748 71),(R u56 (R Z2884 u52 52) 56),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1076,Z3335,Z1076,Z1076⟩,⟨(R u96 (R u94 Z1537 94) 96),Z3776,(R u96 (R u94 Z1537 94) 96),(R u96 (R u94 Z1537 94) 96)⟩⟩,⟨⟨(R u65 Z415 65),(R Z2458 u44 44),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z804 96),(R u57 Z3012 57),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u56 Z1189 56),Z3458,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u96 Z1580 96),Z3833,(R u96 Z1580 96),(R u96 Z1580 96)⟩⟩,⟨⟨Z469,(R u124 (R u116 Z2675 116) 124),Z469,Z469⟩,⟨Z892,(R u121 Z3143 121),Z892,Z892⟩,⟨(R u121 Z1265 121),Z3569,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3940,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43)⟩⟩,⟨⟨(R Z593 u92 92),(R u56 Z2769 56),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z966 u67 67),(R (R Z3259 u123 123) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1389 u92 92) u123 123),Z3703,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R (R Z2086 u33 33) u43 43),(R (R Z3991 u43 43) u107 107),(R (R Z2086 u33 33) u43 43),(R (R Z2086 u33 33) u43 43)⟩⟩⟩,⟨⟨⟨Z267,Z2343,(R (R Z4140 u43 43) u107 107),Z267⟩,⟨Z762,(R u57 Z2921 57),Z762,Z762⟩,⟨(R u7 Z1137 7),Z3382,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z3783,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩⟩,⟨⟨Z444,(R u57 Z2490 57),Z444,Z444⟩,⟨Z868,(R u57 Z3110 57),Z868,Z868⟩,⟨(R u56 Z1201 56),Z3509,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u96 Z1586 96),Z3868,(R u96 Z1586 96),(R u96 Z1586 96)⟩⟩,⟨⟨(R (R Z519 u3 3) u43 43),(R u101 Z2740 101),(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨Z913,(R (R Z3180 u30 30) u58 58),Z913,Z913⟩,⟨(R (R Z1310 u30 30) u58 58),Z3593,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R Z3952 u43 43) u107 107),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z652,(R Z2802 u120 120),Z652,Z652⟩,⟨(R Z993 u52 52),Z3267,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨Z1396,Z3712,Z1396,Z1396⟩,⟨(R Z2142 u58 58),Z3998,(R Z2142 u58 58),(R Z2142 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u37 Z2278 37),Z4015,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u7 Z714 7),(R u56 Z2813 56),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1002,Z3321,Z1002,Z1002⟩,⟨(R Z1469 u30 30),Z3756,(R Z1469 u30 30),(R Z1469 u30 30)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z2382,Z4147,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z776,(R u57 Z2926 57),Z776,Z776⟩,⟨(R u7 Z1149 7),Z3401,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1564,Z3824,Z1564,Z1564⟩⟩,⟨⟨Z454,(R (R Z2565 u52 52) u58 58),Z454,Z454⟩,⟨Z876,(R u57 Z3118 57),Z876,Z876⟩,⟨(R u57 Z1239 57),Z3531,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1712,Z3877,Z1712,Z1712⟩⟩,⟨⟨(R Z568 u44 44),Z2760,(R Z568 u44 44),(R Z568 u44 44)⟩,⟨Z926,(R (R Z3205 u122 122) u128 128),Z926,Z926⟩,⟨(R (R Z1338 u92 92) u122 122),Z3654,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u37 Z1913 37),Z3971,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z2332,(R (R Z4042 u43 43) u107 107),(R u36 Z157 36)⟩,⟨(R u7 Z725 7),(R u56 Z2874 56),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1025,Z3327,Z1025,Z1025⟩,⟨(R u96 (R u94 Z1528 94) 96),Z3763,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2430 u103 103) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u96 Z796 96),(R u121 Z2939 121),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u71 Z1174 71),Z3436,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1569,Z3829,Z1569,Z1569⟩⟩,⟨⟨Z459,Z2594,Z459,Z459⟩,⟨Z881,(R u121 Z3137 121),Z881,Z881⟩,⟨(R u57 Z1248 57),Z3564,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z1727 36),Z3881,(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨(R Z572 u44 44),(R u56 Z2766 56),(R Z572 u44 44),(R Z572 u44 44)⟩,⟨Z945,Z3234,Z945,Z945⟩,⟨Z1378,Z3665,Z1378,Z1378⟩,⟨(R u56 Z2031 56),Z3980,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩⟩,⟨⟨⟨Z184,Z2340,(R (R Z4132 u43 43) u107 107),Z184⟩,⟨(R u71 Z749 71),(R u56 (R Z2885 u52 52) 56),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1098 u30 30),Z3337,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u96 (R u94 Z1538 94) 96),Z3778,(R u96 (R u94 Z1538 94) 96),(R u96 (R u94 Z1538 94) 96)⟩⟩,⟨⟨(R u65 Z421 65),(R Z2460 u44 44),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z864,(R u57 Z3014 57),Z864,Z864⟩,⟨Z1194,Z3472,Z1194,Z1194⟩,⟨(R u96 Z1583 96),Z3854,(R u96 Z1583 96),(R u96 Z1583 96)⟩⟩,⟨⟨Z477,(R u124 (R u116 Z2682 116) 124),Z477,Z477⟩,⟨Z894,(R u121 Z3144 121),Z894,Z894⟩,⟨(R u121 Z1274 121),Z3570,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u36 Z1831 36),Z3941,(R u36 Z1831 36),(R u36 Z1831 36)⟩⟩,⟨⟨Z602,Z2770,Z602,Z602⟩,⟨Z970,(R (R Z3260 u123 123) u128 128),Z970,Z970⟩,⟨(R (R Z1390 u92 92) u123 123),Z3707,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R Z2138 u44 44) u58 58),Z3992,(R (R Z2138 u44 44) u58 58),(R (R Z2138 u44 44) u58 58)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z2344,(R (R Z4141 u43 43) u107 107),(R Z269 u5 5)⟩,⟨Z765,(R u57 Z2922 57),Z765,Z765⟩,⟨(R u7 Z1139 7),Z3384,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u96 (R u94 Z1542 94) 96),Z3784,(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩⟩,⟨⟨Z446,(R u57 Z2493 57),Z446,Z446⟩,⟨Z869,(R u57 Z3111 57),Z869,Z869⟩,⟨(R Z1203 u32 32),Z3510,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1592,Z3873,Z1592,Z1592⟩⟩,⟨⟨Z522,Z2753,Z522,Z522⟩,⟨Z917,(R (R Z3181 u30 30) u58 58),Z917,Z917⟩,⟨(R (R Z1311 u30 30) u58 58),Z3610,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u101 Z1891 101),Z3954,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z653,Z2806,Z653,Z653⟩,⟨(R Z994 u52 52),(R u56 Z3272 56),(R Z994 u52 52),(R Z994 u52 52)⟩,⟨Z1397,Z3713,Z1397,Z1397⟩,⟨(R (R Z2143 u44 44) u58 58),Z4000,(R (R Z2143 u44 44) u58 58),(R (R Z2143 u44 44) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2446693 ok2446693)
