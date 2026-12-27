import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116560715481146) (lf 155653) (lf 155653)) (lf 1499315) (lf 6376087579) (lf 3416479)) (node (node (lf 1269907) (lf 17047404630) (lf 1269907) (lf 1269907)) (lf 35738356211743) (lf 9445746397716005126304) (lf 3227975)) (node (lf 12819112095) (lf 98531217785703672605851654) (lf 16846250155) (lf 3539321)) (node (lf 1384489) (lf 123709085556881) (lf 140754200363224) (lf 1597596))) (node (node (node (lf 1351813) (lf 138551351017536) (lf 1351813) (lf 1351813)) (lf 1396146124410372118) (lf 68725987057741) (lf 3490067)) (node (lf 17044108140563) (lf 140200551866551) (lf 1603340847750594628) (lf 3342675)) (node (lf 123705863954585) (lf 7969930299079227113608) (lf 139104127639781) (lf 11543085063)) (node (lf 10994520702001000833058) (lf 14698569875) (lf 17114816731) (lf 11274838056))) (node (node (node (lf 40134926082057) (lf 16912449603) (lf 40134926082057) (lf 40134926082057)) (lf 16711688377) (lf 9298167940976811344028) (lf 3391779)) (node (lf 153933775577110) (lf 140750441922744) (lf 128108608413863) (lf 3244383)) (node (lf 24741763391523) (lf 1053962173398220994) (lf 13503516619794991923246) (lf 14362402902)) (node (lf 516143) (lf 1540282755446259734) (lf 139105000063196) (lf 11543273516))) (node (node (node (lf 1302663) (lf 16644694136) (lf 1302663) (lf 1302663)) (lf 1126004372998078634) (lf 8265145767599913156766) (lf 3309885)) (node (lf 981871590655615122) (lf 55530505183301) (lf 136904835670185) (lf 3359083)) (node (lf 1026915284316102788) (lf 647239) (lf 1666398938913718322) (lf 105563317338136)) (node (lf 532527) (lf 123709622493385) (lf 141304224751809) (lf 12214460470)))) (node (node (node (node (lf 1106053) (lf 138550948364346) (lf 1106053) (lf 1106053)) (lf 12282388627) (lf 16846135515) (lf 3547567)) (node (node (lf 1253523) (lf 17047486560) (lf 1253523) (lf 1253523)) (lf 11732417495893667069982) (lf 6913040483) (lf 3457353)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 8389501035) (lf 3391869)) (node (lf 1333088032240467976) (lf 1728595) (lf 1153058409375531192) (lf 14228357204))) (node (node (node (lf 188423) (lf 1597519) (lf 188423) (lf 188423)) (lf 828762948696850582) (lf 139103322218715) (lf 3375385)) (node (lf 47832447000599) (lf 140200551833759) (lf 1062977070778040516) (lf 3473749)) (node (lf 123708011454621) (lf 876623) (lf 139104127590573) (lf 12482723847)) (node (lf 128654538801323) (lf 186923151433810) (lf 9372081034554964132026) (lf 13892911144))) (node (node (node (lf 110512261177481) (lf 116561655005256) (lf 110512261177481) (lf 110512261177481)) (lf 136902151184553) (lf 1826911) (lf 3522857)) (node (lf 10805780631) (lf 140750441873568) (lf 1044962122311188646) (lf 3408225)) (node (lf 55528357437477) (lf 6241755205) (lf 1144045712696787118) (lf 15301927012)) (node (lf 7449468967) (lf 999917878962176150) (lf 1153061709118554334) (lf 116559775957036))) (node (node (node (lf 1187857) (lf 2080975) (lf 1187857) (lf 1187857)) (lf 35738222026797) (lf 53332555735073) (lf 3309887)) (node (lf 14832378013) (lf 55531042021381) (lf 1925227) (lf 3408241)) (node (lf 56628540153895) (lf 1695943) (lf 1859795) (lf 116558433779736)) (node (lf 532525) (lf 136904298930377) (lf 1157564758855778496) (lf 123157516910646)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 1515685) (lf 16846119067) (lf 3227913)) (node (node (lf 14295474329) (lf 17047683192) (lf 14295474329) (lf 14295474329)) (lf 106115691405471) (lf 6913024035) (lf 3244363)) (node (lf 35736342749209) (lf 1477224663142154248) (lf 8389501029) (lf 3506557)) (node (lf 8560118005452542083208) (lf 6107619411) (lf 8389615675) (lf 15436316774))) (node (node (node (lf 1237127) (lf 14362001475) (lf 1237127) (lf 1237127)) (lf 12416639145) (lf 139103322218701) (lf 3490073)) (node (lf 100615985504407) (lf 4362592317) (lf 1062977070777794724) (lf 3408215)) (node (lf 8264866511433774596240) (lf 1679555) (lf 1135037413930598572) (lf 1105987)) (node (lf 4094009381) (lf 14295916741) (lf 1711436586065690716) (lf 125355600674856))) (node (node (node (lf 95118293049477) (lf 17047289928) (lf 95118293049477) (lf 95118293049477)) (lf 1531963) (lf 12913153249393756454942) (lf 3408183)) (node (lf 7969822190145161576584) (lf 680003) (lf 128108608659657) (lf 3375461)) (node (lf 95119098552453) (lf 15906513101) (lf 893009) (lf 16912449543)) (node (lf 16040452267) (lf 123709622509781) (lf 1148555359906676926) (lf 136350985551916))) (node (node (node (lf 9731940489) (lf 126458065109076) (lf 9731940489) (lf 9731940489)) (lf 1423172670715281452) (lf 1585320401457250336) (lf 3440961)) (node (lf 4228128799) (lf 125907840344261) (lf 7181459499) (lf 3539315)) (node (lf 88859811084653856798556166) (lf 5436448841) (lf 2039929) (lf 138548666662936)) (node (lf 335889) (lf 8265118743802991411352) (lf 3219847) (lf 138550679928886)))) (node (node (node (node (lf 4630814725) (lf 117660629778496) (lf 4630814725) (lf 4630814725)) (lf 30239992635415) (lf 68725987057755) (lf 3244303)) (node (lf 1745053) (lf 140200686117047) (lf 15772475619) (lf 3178833)) (node (lf 53330676293657) (lf 119311039013061) (lf 8389500973) (lf 1277959)) (node (lf 32438613270563) (lf 14430150867) (lf 16980599019) (lf 94569274638376))) (node (node (node (lf 22541666164741) (lf 15302418532) (lf 22541666164741) (lf 22541666164741)) (lf 101717107875993) (lf 139103053717661) (lf 3326235)) (node (lf 7895918115861830975622) (lf 106115691389089) (lf 1612349146651181094) (lf 3490139)) (node (lf 2886000675) (lf 1925327) (lf 1957999) (lf 1695879)) (node (lf 129753983303820) (lf 52232641372183) (lf 139105067180253) (lf 17047027752))) (node (node (node (lf 9961593105864873607174) (lf 15033172047) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 94905178115550791936065562) (lf 140202833862871) (lf 3359035)) (node (lf 1270064574955216914) (lf 1728707) (lf 128108608430249) (lf 3506533)) (node (lf 11611185285) (lf 13758931085) (lf 1007667) (lf 10470227992)) (node (lf 4362461229) (lf 136904298930391) (lf 141304358969569) (lf 105565330604086))) (node (node (node (lf 936836693155217544) (lf 123159664394326) (lf 936836693155217544) (lf 936836693155217544)) (lf 35738356244535) (lf 141302345474265) (lf 3178821)) (node (lf 4228112407) (lf 8412670172895966150788) (lf 15906726059) (lf 3424633)) (node (lf 127005875364007) (lf 5436416017) (lf 3080313) (lf 12215091254)) (node (lf 3691405347) (lf 1794139) (lf 3285391) (lf 13087752250))))) (node (node (node (node (node (lf 286725) (lf 117660227125306) (lf 286725) (lf 286725)) (lf 1532083) (lf 104576584825608357357961242) (lf 3449251)) (node (node (lf 1728659) (lf 125359358771296) (lf 1728659) (lf 1728659)) (lf 34638576148527) (lf 9445746397715736690848) (lf 3342663)) (node (lf 10671579287) (lf 98531217821735768159698950) (lf 9224444023324234498218) (lf 3187075)) (node (lf 2751782949) (lf 123709085524113) (lf 140754200363192) (lf 13423050824))) (node (node (node (lf 1613957) (lf 17047224384) (lf 1613957) (lf 1613957)) (lf 1396149973036613654) (lf 68725718556749) (lf 3227927)) (node (lf 30238247673875) (lf 140200551866543) (lf 1603340847750594596) (lf 3375445)) (node (lf 123708011454623) (lf 8560226109437932765320) (lf 130307900350637) (lf 11543830572)) (node (lf 10994736874783114616866) (lf 8043744303020015894674) (lf 17114816699) (lf 13087604776))) (node (node (node (lf 79791760605864921497911300) (lf 16913031292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12416524441) (lf 9298167940976811278492) (lf 3227943)) (node (lf 153933305790472) (lf 1153027620231119008) (lf 131407143526567) (lf 3277151)) (node (lf 55528088969251) (lf 1679437) (lf 140203773485287) (lf 15033171975)) (node (lf 909359) (lf 122610110881943) (lf 140754468831452) (lf 13087637548))) (node (node (node (lf 1433735) (lf 16912449615) (lf 1433735) (lf 1433735)) (lf 1126004372998078618) (lf 9371954918371161129118) (lf 3326269)) (node (lf 981886983952621714) (lf 55531042054213) (lf 1117020816129425608) (lf 3211631)) (node (lf 1368103) (lf 778319) (lf 2056419) (lf 10201096216)) (node (lf 3020234769) (lf 136904298930389) (lf 141304224555201) (lf 13893025846)))) (node (node (node (node (lf 1204357) (lf 17047175226) (lf 1204357) (lf 1204357)) (lf 12550824083) (lf 14832853147) (lf 3383707)) (node (node (lf 1286291) (lf 138553766936676) (lf 1286291) (lf 1286291)) (lf 11732412989545260630046) (lf 7181475939) (lf 3490121)) (node (lf 14966579351) (lf 1646665) (lf 68726792478821) (lf 3416479)) (node (lf 828755251310133384) (lf 5839167571) (lf 2056315) (lf 14362574934))) (node (node (node (lf 319495) (lf 1695939) (lf 319495) (lf 319495)) (lf 855785096552431766) (lf 123709890977949) (lf 3408153)) (node (lf 47832446984211) (lf 7084410014100092207262) (lf 1062977070778040484) (lf 3490133)) (node (lf 123705863905425) (lf 876635) (lf 130307497500845) (lf 12483354682)) (node (lf 128655344124075) (lf 186922681647172) (lf 2072701) (lf 116559507521576))) (node (node (node (lf 7379382255801213173892) (lf 117661166649416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 136902151184537) (lf 53332690034775) (lf 3260715)) (node (lf 119307280507017) (lf 1597507) (lf 1071984270166769830) (lf 3440993)) (node (lf 55528088969221) (lf 7315497029) (lf 7449976913) (lf 15436144742)) (node (lf 7449600047) (lf 972895731106496662) (lf 1153061709118554302) (lf 117659287601196))) (node (node (node (lf 139273) (lf 117661971955796) (lf 139273) (lf 139273)) (lf 68723839311931) (lf 1585320401457348688) (lf 3350935)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 7315742763) (lf 3457393)) (node (lf 56628540137507) (lf 1827023) (lf 1859763) (lf 117657945423896)) (node (lf 368657) (lf 123709622395033) (lf 3162371) (lf 125356540198966)))) (node (node (node (node (lf 106662426886276) (lf 12885549120) (lf 106662426886276) (lf 106662426886276)) (lf 12349489316) (lf 9224371956933029675162) (lf 3326217)) (node (node (lf 1253509) (lf 17047715964) (lf 1253509) (lf 1253509)) (lf 140200686117051) (lf 7181459491) (lf 3260747)) (node (lf 53328528793625) (lf 1477224663142137864) (lf 7315693645) (lf 3383707)) (node (lf 1044936279962468488) (lf 5839151123) (lf 8255266875) (lf 16644276344))) (node (node (node (lf 1368199) (lf 14362894422) (lf 1368199) (lf 1368199)) (lf 12416639129) (lf 123709890863261) (lf 3522841)) (node (lf 118209782145171) (lf 4362592289) (lf 1892455) (lf 3473751)) (node (lf 8265006124671624773776) (lf 1794253) (lf 1067481769849749676) (lf 1597575)) (node (lf 130303739125925) (lf 14832836821) (lf 1711436586065690684) (lf 126455112319016))) (node (node (node (lf 112711552966797) (lf 14227767375) (lf 112711552966797) (lf 112711552966797)) (lf 94905178124558541550665770) (lf 12913153249393488019486) (lf 3473719)) (node (lf 1269787) (lf 811075) (lf 128108608659625) (lf 3391845)) (node (lf 11342749829) (lf 14027432077) (lf 202317522370640) (lf 16912539772)) (node (lf 16040452263) (lf 119311441764553) (lf 141304359002361) (lf 138550008840236))) (node (node (node (lf 10805715085) (lf 136353669906516) (lf 10805715085) (lf 10805715085)) (lf 1423205656064114732) (lf 1585320401323032608) (lf 3506497)) (node (lf 6375612447) (lf 125908377215173) (lf 109412288176133265261609002) (lf 3252619)) (node (lf 88859811120685952352403462) (lf 6510223437) (lf 3080313) (lf 17046896664)) (node (lf 532497) (lf 9150593986187843240088) (lf 3227907) (lf 17047142454)))) (node (node (node (node (lf 1122437) (lf 123158187999296) (lf 1122437) (lf 1122437)) (lf 34638307581975) (lf 68725718605909) (lf 3260687)) (node (lf 1745029) (lf 140200686117039) (lf 1053968771944571074) (lf 3211601)) (node (lf 10625612834976808763408) (lf 128107668906181) (lf 68726792429645) (lf 1278087)) (node (lf 58827831877675) (lf 14698586323) (lf 16980599003) (lf 100066832859176))) (node (node (node (lf 40133852209157) (lf 15436636262) (lf 40133852209157) (lf 40133852209157)) (lf 136901614297257) (lf 139103053652125) (lf 3178785)) (node (lf 1253401) (lf 141300197744801) (lf 1612345298024710182) (lf 3178845)) (node (lf 3422871587) (lf 1794243) (lf 7449960551) (lf 14227767303)) (node (lf 1062944631225090188) (lf 1540282755446358086) (lf 1153060609606910172) (lf 100067101294636))) (node (node (node (lf 1187975) (lf 15301640271) (lf 1187975) (lf 1187975)) (lf 94905178124557991190806554) (lf 140202833862815) (lf 3391803)) (node (lf 102815008792731) (lf 1859779) (lf 136904835899593) (lf 3359079)) (node (lf 15369347237) (lf 15906611405) (lf 811091) (lf 92369177608216)) (node (lf 385069) (lf 123709622509721) (lf 141304358969537) (lf 12214362166))) (node (node (node (lf 1812127763) (lf 125358687682646) (lf 1812127763) (lf 1812127763)) (lf 35738356244527) (lf 123709890961569) (lf 3195205)) (node (lf 6375596055) (lf 1630279) (lf 16040943843) (lf 3449251)) (node (lf 819750800968704134) (lf 6510223377) (lf 3080313) (lf 12483526714)) (node (lf 3691405331) (lf 6376104027) (lf 3293443) (lf 109963645616186))))) (node (node (node (node (node (lf 286739) (lf 123157785346106) (lf 286739) (lf 286739)) (lf 1466515) (lf 14967087323) (lf 3482023)) (node (node (lf 10403111059) (lf 136354475212896) (lf 10403111059) (lf 10403111059)) (lf 34638576148511) (lf 9445746396616225063072) (lf 3408201)) (node (lf 12819095707) (lf 127008023060679) (lf 1941613) (lf 3219847)) (node (lf 2751782921) (lf 941365585509941392) (lf 140754200232120) (lf 1278031))) (node (node (node (lf 1105927) (lf 13422362691) (lf 1105927) (lf 1105927)) (lf 855785096552530086) (lf 12839492374438441861196) (lf 3277079)) (node (lf 47830433718291) (lf 140200551866527) (lf 1603336999258325028) (lf 3391829)) (node (lf 106113677893777) (lf 8560262138234951729288) (lf 139104127639725) (lf 12214255623)) (node (lf 102816082665643) (lf 1744981) (lf 16846250171) (lf 109962437656616))) (node (node (node (lf 92918464454789) (lf 2080835) (lf 92918464454789) (lf 92918464454789)) (lf 16711622825) (lf 9298154428528259072156) (lf 3309863)) (node (lf 1261025489527685128) (lf 140750441922720) (lf 1071984270166999238) (lf 3318163)) (node (lf 55528357404707) (lf 5436448837) (lf 140203773452463) (lf 15033491552)) (node (lf 3154468903) (lf 119311441649815) (lf 141304358887615) (lf 109962706092076))) (node (node (node (lf 1433759) (lf 16913129596) (lf 1433759) (lf 1433759)) (lf 1126004372998013082) (lf 1843297) (lf 3211583)) (node (lf 10805813403) (lf 46734143692805) (lf 1049465172316979368) (lf 3285391)) (node (lf 30239321546787) (lf 909391) (lf 2056403) (lf 13087473688)) (node (lf 368681) (lf 136903762026697) (lf 141303956119745) (lf 116560447045686)))) (node (node (node (node (lf 1597573) (lf 12885450816) (lf 1597573) (lf 1597573)) (lf 1515699) (lf 14967070875) (lf 3178761)) (node (node (lf 1745043) (lf 17047519332) (lf 1745043) (lf 1745043)) (lf 106115691405495) (lf 6778806307) (lf 3162443)) (node (lf 14966841503) (lf 40136939708425) (lf 59930565189677) (lf 3441021)) (node (lf 1044936279962468516) (lf 6107603027) (lf 8389615723) (lf 15033663584))) (node (node (node (lf 581639) (lf 14227767363) (lf 581639) (lf 581639)) (lf 855784546461073558) (lf 139103053766869) (lf 3424537)) (node (lf 47832447049751) (lf 9371806279240076607646) (lf 1044961022799544484) (lf 3539285)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 139104127393965) (lf 12886007872)) (node (lf 1417261) (lf 1531274456545771588) (lf 68727732019293) (lf 117659019165736))) (node (node (node (lf 7379454317793297612932) (lf 136352864600136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 136901614182553) (lf 53332690001951) (lf 3309867)) (node (lf 10805780617) (lf 565315) (lf 1071983720075411622) (lf 3490145)) (node (lf 55528357404677) (lf 7315628109) (lf 909421) (lf 16643981319)) (node (lf 11745452199) (lf 999917878962077846) (lf 1153061709118423230) (lf 123156845821996))) (node (node (node (lf 270353) (lf 123159530176596) (lf 270353) (lf 270353)) (lf 68723570860077) (lf 1585320401457348640) (lf 3375425)) (node (lf 2214846491) (lf 97926681079912863791333380) (lf 7449960547) (lf 3482023)) (node (lf 56628540203047) (lf 1958095) (lf 1728691) (lf 125354526933016)) (node (lf 4362412049) (lf 136904298930329) (lf 3187075) (lf 126456051843126)))) (node (node (node (node (lf 1089541) (lf 13893107776) (lf 1089541) (lf 1089541)) (lf 1499191) (lf 1810525) (lf 3162383)) (node (lf 1745049) (lf 106115691372719) (lf 15504023779) (lf 3293515)) (node (lf 35736342700049) (lf 128107668906183) (lf 7315693613) (lf 10200743943)) (node (lf 1044936279962452104) (lf 6107586579) (lf 8255135803) (lf 16912711804))) (node (node (node (lf 1630343) (lf 15033983072) (lf 1630343) (lf 1630343)) (lf 16711622839) (lf 139103322218653) (lf 3195163)) (node (lf 118209782210711) (lf 4362575905) (lf 61029808136231) (lf 3490135)) (node (lf 2885984291) (lf 1925325) (lf 1135037413930401964) (lf 13422878792)) (node (lf 95119165653132) (lf 990910679573217476) (lf 1711436586065559612) (lf 136350717116456))) (node (node (node (lf 385055) (lf 14228774996) (lf 385055) (lf 385055)) (lf 94905178124558541550665754) (lf 12913148743045081579550) (lf 3506487)) (node (lf 50031738707987) (lf 1614019) (lf 136904835915977) (lf 3424613)) (node (lf 15369314469) (lf 14832738501) (lf 1007715) (lf 2080775)) (node (lf 16040583343) (lf 136903762043093) (lf 141304359002337) (lf 17047060524))) (node (node (node (lf 14026940557) (lf 138552693194836) (lf 14026940557) (lf 14026940557)) (lf 1423205656265465900) (lf 123710025212121) (lf 3522881)) (node (lf 2080595991) (lf 125907571875973) (lf 16040960235) (lf 3375481)) (node (lf 100617059377319) (lf 6510223433) (lf 3080313) (lf 11275567144)) (node (lf 1466419) (lf 9150562459341049888920) (lf 3252619) (lf 105565599039546)))) (node (node (node (node (lf 1155205) (lf 125357211287616) (lf 1155205) (lf 1155205)) (lf 1396149973036711974) (lf 53332555767885) (lf 3293455)) (node (lf 954848893111255172) (lf 140200686117023) (lf 1876069) (lf 3342673)) (node (lf 10625756967207516225552) (lf 128107668971721) (lf 68726792429613) (lf 11274616839)) (node (lf 58827831894059) (lf 14698602707) (lf 16980598971) (lf 102265856147496))) (node (node (node (lf 22541666230281) (lf 16643981379) (lf 22541666230281) (lf 22541666230281)) (lf 12953526441) (lf 9298167940976811344076) (lf 3211553)) (node (lf 18143619768329) (lf 141300197695649) (lf 1612349146650951718) (lf 3162463)) (node (lf 87650737709102135901454371) (lf 1925315) (lf 7449960495) (lf 14228185172)) (node (lf 129753983254668) (lf 1540282755446358038) (lf 140754468946156) (lf 102266124582956))) (node (node (node (lf 1302673) (lf 15435874383) (lf 1302673) (lf 1302673)) (lf 105015911211163) (lf 140202699612375) (lf 3178813)) (node (lf 102814874558611) (lf 1613893) (lf 136904835899561) (lf 3408231)) (node (lf 125905692565637) (lf 15906480269) (lf 811059) (lf 100065759117336)) (node (lf 4362461225) (lf 136903762043081) (lf 141304358772929) (lf 13087719478))) (node (node (node (lf 10109185075051814371347) (lf 136353804124246) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 35738356244511) (lf 9445746397716005191888) (lf 3227973)) (node (lf 6375858207) (lf 56630687899719) (lf 16846282987) (lf 3473785)) (node (lf 1035923583082487942) (lf 101553310987325458780586000) (lf 141303956185305) (lf 12886179904)) (node (lf 3959840803) (lf 6241869851) (lf 3326211) (lf 12482895930))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125356808634426) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12550856883) (lf 14832853203) (lf 3514795)) (node (node (lf 14161240211) (lf 138553498501216) (lf 14161240211) (lf 14161240211)) (lf 11732417495893935505438) (lf 1859683) (lf 3424585)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 7315742821) (lf 3375485)) (node (lf 2751766537) (lf 1008921229322190992) (lf 136904768684216) (lf 1695900))) (node (node (node (lf 73735) (lf 13423370312) (lf 73735) (lf 73735)) (lf 855785096552530070) (lf 123709890978005) (lf 3326231)) (node (lf 30238650343447) (lf 140200551833775) (lf 1603340847750348836) (lf 3424597)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 139104127590605) (lf 12214919222)) (node (lf 129205167038635) (lf 1531274456545771588) (lf 16846119099) (lf 11274936360))) (node (node (node (lf 110511187435657) (lf 2080963) (lf 110511187435657) (lf 110511187435657)) (lf 16711622809) (lf 9298167940976408625308) (lf 3457321)) (node (lf 153933775577096) (lf 1153027620231119008) (lf 1071984270166999206) (lf 3342687)) (node (lf 24741763391493) (lf 6241787981) (lf 1076488969238724782) (lf 15301640199)) (node (lf 4228243495) (lf 999917878962176198) (lf 141304358756543) (lf 11543371820))) (node (node (node (lf 927837191354318982) (lf 2080847) (lf 927837191354318982) (lf 927837191354318982)) (lf 1126002723126591642) (lf 53332690051105) (lf 3277119)) (node (lf 14832345243) (lf 55531042086981) (lf 1117020816129196200) (lf 3309935)) (node (lf 30239724216359) (lf 1712335) (lf 2056371) (lf 109961363914776)) (node (lf 4362444817) (lf 136903762026649) (lf 1157564759124410592) (lf 117659958689846)))) (node (node (node (node (lf 1204359) (lf 13087801408) (lf 1204359) (lf 1204359)) (lf 1466533) (lf 14698569883) (lf 3211529)) (node (node (lf 1286297) (lf 138555109113976) (lf 1286297) (lf 1286297)) (lf 106115691405487) (lf 7181492323) (lf 3195211)) (node (lf 1318945) (lf 1477224663142154308) (lf 68726792478765) (lf 3473789)) (node (lf 1044928033423917192) (lf 5704933395) (lf 8389615707) (lf 15302099044))) (node (node (node (lf 1122439) (lf 14228676692) (lf 1122439) (lf 1122439)) (lf 12953526455) (lf 139103053766813) (lf 3473689)) (node (lf 84023517546408279781031942) (lf 1581121) (lf 1062975421309026468) (lf 3359063)) (node (lf 123708011454609) (lf 1695949) (lf 1135037413930598604) (lf 1597447)) (node (lf 7315234859) (lf 186923151433796) (lf 68726792364093) (lf 123156577386536))) (node (node (node (lf 95118293082253) (lf 138551887888456) (lf 95118293082253) (lf 95118293082253)) (lf 9150449853405433495704) (lf 105784551419033653416149022) (lf 3359031)) (node (lf 12416458905) (lf 581699) (lf 136904835916005) (lf 3514795)) (node (lf 11611218085) (lf 14027432133) (lf 909393) (lf 16644104312)) (node (lf 12819226795) (lf 999917328870719638) (lf 1153061708313116862) (lf 125355869110316))) (node (node (node (lf 663569) (lf 125358553464916) (lf 663569) (lf 663569)) (lf 68723839311917) (lf 12986944728738600452128) (lf 3408193)) (node (lf 2214846487) (lf 117111747322053) (lf 7449960491) (lf 3359091)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 137454121795762) (lf 136349643374616)) (node (lf 532521) (lf 136903761928345) (lf 3195139) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 116561118134336) (lf 4630585349) (lf 4630585349)) (lf 34638307680279) (lf 53332555817045) (lf 3211535)) (node (lf 1286277) (lf 106115691372703) (lf 15772459235) (lf 3342667)) (node (lf 53328528744465) (lf 128106595147913) (lf 8389501005) (lf 10201653272)) (node (lf 1400875) (lf 102157552558725185994768402) (lf 17114833147) (lf 2080924))) (node (node (node (lf 1122313) (lf 15301640259) (lf 1122313) (lf 1122313)) (lf 106115288719529) (lf 139103053717709) (lf 3277083)) (node (lf 6715326495144419672198) (lf 1441187619047702560) (lf 1612349146651181126) (lf 3539287)) (node (lf 6644080675) (lf 1794255) (lf 1135037413527748780) (lf 1105999)) (node (lf 129753983303844) (lf 1761367) (lf 1711436585126035516) (lf 138549740404776))) (node (node (node (lf 647199) (lf 14362001487) (lf 647199) (lf 647199)) (lf 94905178124558541550600218) (lf 140202833862875) (lf 3522871)) (node (lf 1270046982769172498) (lf 1630403) (lf 136904835915945) (lf 3457381)) (node (lf 125905424130181) (lf 15906480325) (lf 1007699) (lf 2080903)) (node (lf 3154485289) (lf 123709622509769) (lf 141304359002305) (lf 102266795671606))) (node (node (node (lf 10805715081) (lf 17047388244) (lf 10805715081) (lf 10805715081)) (lf 1564735) (lf 123709890961617) (lf 3547567)) (node (lf 6375596059) (lf 7822338331541218279556) (lf 15906726115) (lf 3408249)) (node (lf 127005875314855) (lf 53331750363153) (lf 3080313) (lf 11544002604)) (node (lf 3959873587) (lf 9150593986187708924056) (lf 3260675) (lf 12482797626)))) (node (node (node (node (lf 13221601413) (lf 136352327729216) (lf 13221601413) (lf 13221601413)) (lf 1396149973036711958) (lf 68725987057749) (lf 3326223)) (node (lf 1237015) (lf 105015911309487) (lf 55531981545509) (lf 3227987)) (node (lf 106113677910173) (lf 128107668906121) (lf 68726792233005) (lf 11275395112)) (node (lf 58827831861283) (lf 14430134419) (lf 17114816747) (lf 105564391079976))) (node (node (node (lf 40133852274697) (lf 16644595832) (lf 40133852274697) (lf 40133852274697)) (lf 12953526425) (lf 8265136760400524181660) (lf 3359011)) (node (lf 1261025489527685128) (lf 106115624272032) (lf 131407277777095) (lf 3211615)) (node (lf 1351717) (lf 1925339) (lf 7449927727) (lf 14362001415)) (node (lf 385063) (lf 1540278906820018198) (lf 140754468946140) (lf 105564659515436))) (node (node (node (lf 1433745) (lf 16643981391) (lf 1433745) (lf 1433745)) (lf 855786745484361882) (lf 140202699612319) (lf 3277117)) (node (lf 120409073885339) (lf 46734412161093) (lf 128108474212521) (lf 3457383)) (node (lf 15369281669) (lf 663631) (lf 679987) (lf 102264782405656)) (node (lf 385065) (lf 136903762043033) (lf 141304224751841) (lf 109963377180726))) (node (node (node (lf 1237139) (lf 138552827412566) (lf 1237139) (lf 1237139)) (lf 35738356211759) (lf 9445746397716005191840) (lf 3211591)) (node (lf 10805829783) (lf 98530627489893313900199942) (lf 16040943787) (lf 3506553)) (node (lf 1035927981531652230) (lf 123709085556937) (lf 136904835801273) (lf 1278019)) (node (lf 3959840787) (lf 6376087635) (lf 3350935) (lf 13893058618))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c24d436b86d61182183c2d7060d0c2616b8308809b00bc02649cb83a2272a066c02f019927d64df85b493e717744f8c45908fd27be1c580a907790996132805893db00640c445ef8bde001a4f5c41f114527a637e88b7094d19663898658837706ec07546ef8e261bba4f3c5a504c102d605a82268813102420285cc93cb00c4019822c936f26dc2da49cd8ffe2732451c575114616c2156c2ad00b1046e02c811b055b1854381863a80bb017c02e82ac93c7150c2e5466783be07c430dc2870cce0162132c6e50c35097e132856704bd102e204840b04c50be616a82f893c309dc16249df85260b124eec10f0589276e4a282c492330e2c48c857693b30e2c1d4429786da0da42654295852e0a5403349d784ee259227ec5cf0b9a0db42b384fd044a05dc2a342a9854e0aa403349d58d5e1bd2222c3350889274e2da89d18aae0e9a223c38b077d110622383330881273e45285b4939b1cac03349cb89fe06a22f5c7030bd6001a33ec6f30cf9272604f83be8c231bcc308491992320e9a231c3cb079a0e7423140cd80ee006c066804a8d2f1a5c19648ed846a23b24e3c5050b8127164e089570b69270e13588a892470dd437cc57b12461be2497c38b05c60eac49784a09383107c1d448bb917626c24dfc557075126f605380a30be926ee0b18228932f0b8c4cb49b988920f3a4dbc957075126d62f289b387b216124d8c0a9043d1b5e36b84a0927716c436bc93b0dad26be28885b28c5b1bec31649ad8e0218ce06386098c1218ca30bc61700b126ae12688c8913f041c071460b8c1602a444f49a9918e15e24d3c6f50af126960bb82249347165c4d0c9790f2d267e2b988a112b5191e06380c1007a17c2302c6050c8d26760aa823d04250d661ac84ae8d4b0dd423946018c020b8c35246d3816608a2348c69106591a9635286d3131d266e0f787b89333023c3cb48dd91ba1a92349c52d0d25265e24484a087df0fbc2c3499588ce03024c9c1190181264624485150945263e252898d8ab60eaa4c5c2e31241262617183ae930f0f7c2c2498585ba0eba4c1c3e91303136c2c0497f8082031a4bec3ed0b0925ee26984aa837706ec069819704b125e64238757012e022c00947d583ca09d2349c1e90fa917e619685f90d2525de02981bc8be307dc05180a7000e17bc2f8861700b2059c141821c92eb07340d54971808215ec4b880c292e715ec06089718dfe18c6367863092df0bd4256496d8aaa128a4b5c1a7037525a61ba831092cf125418284d1099125960b4821c92c700a4015822087630ec417b496182d20622357c7130d5d257e10182128517016414586678c361b94333495d8a22229a346c0950f1117b62f6868d0659256e24484a292b30e2c1de44b9891212e24abc70d0d4f1bec3534939847a24e21d6c38d08360eb24aac5d711f5254e3b4895181321d62347c68f0659253e2e985be929b09a4404494b89e2096a4a4c2a3054a019a4a3c5d5052311642e6428f851e0a42237c40107fa11ba4a2c29b053a019a4a1c41f08e525061468226927f056c29484aa8c07180c37c8572832305dc0c843278b2e16ea192c92d064a0c9c17883868c0b15d430286fc917b22f425d493d8b2216d2492c5570b690bbe177892492771bb43874939829e065249bc2f309590bbe193832505de0e1a49ac12d07da0342499c2990b9524c616a82d706490a461488066925f1b5c37686a8925b0d9c1b483269143228436946e98dd224ae38586d2925324642bb49278526098a492c327064a0d3c17c492388e6180c365492187160eaa31ac7050c6923c647886a4923f053c11e818a923b14a42de491b8756246645886f6922f053c3e7482f905e004a48ac5df0b11244e39e885500cd1b5637d86d48ff31fe439580129223175440d464b8c6e1b94325490f847e090c3cf490d90da21dc2ec8872921708d42c24909899e1602483c56b0959241608380e092070f542c2490180b20cb430b87050d1d23fe1128229021202e247ec4390b7d23ee2cb85bc91f3133c2c148f78ce61b3636786cc91eb0f9c2c348f388da1c2638488f18e161b22477c3990795195e304865691db080411348eb8b3a15ba474c6fb0df1239e36d86f491cb08040bb82250992132c24c81d50a91238e28285bc91c305a425c48df87320f1a46ec70b0c551bbe377856091b7043c01b80c48c1b016402186150e06183246cc0a90181235e25c855d044123560a788d3809e06f230fc6830bff01642ff861e8d570b741d546078c0e1aaa468c1ab0371233e08c88ce919b233415b48cf856e16d4466c66f11971c2c38448c987ce1612463c64f0de9231611e82c0918702a406148c1846a160a45fc2450b0522f636886db8e261b6a45dc66d0c9f1c4c327416180fe08a2005c00b02c122e62bc82b70df21bec33845f5800e01642f787050c2d17ce00385f50be522de37686d6916b0e741e746758c1219d2459c3cf013e087a458c70b0d490aae02e805f055522be003832d0be61bcc34848ad871615e437b86010d4a0ea2222c33f088922ae37b8576915316442d945fd800e17fc2fe48a78b6622962ba88a38e12228638586f6913f193c10f489d829e084a12ec25d03710cf619e8012913705a425c88998aba0872226c16d0a7e12e2056c0ad089a0a0444bc3bd0abe087a44ac2f30769) (ReplayFast.packedGroup 6 0x175c40940058aee1c043048a1f082e28e430b80050aae164c0b9c3490d1d00162bb87010c12287c13286250d86185c31a80590cd2191430a865d0dfa190437b892b0c921bd432c84171472127c002821b0abe07dc0fe83a907560d2414485ef0032036434780390312031c0b981e508d214ec13a855309d6095a10dc5770dea1c043048a390c6a1bf432086ff0d9a192432c841705be156c1c58453089e1a3c30c80390186031c05780d904b2066c27584ef04ea154c12a8469043627b41d742598dea196412c46198c6a1c043048a1f082e28e42f7819f0dea196437b80d91466096c30c81650511113e1b9841d08d50b7e31a8659082e28e4377834901b21a3c27882598faa0962002c005000207fc16f434987520d241d54425946a185413286bb0d86113c1c5892107520d242124a3985a20b341d54a0b89a2282a517c11104fa0ada188c5290b810b7e2bb86f71162105c37a8a2d0e02182450f86ff0d12185c2fd8a310bde1a04020897106ea0c4c188838f014a0b7c1818a2f0ddd28de08880fb018128d61c683fb0751127e20b849e946707f40a0813504ea0962518c6150c2e19e42f7838f07520eac1a482ec855b0ab408e4a2f891e1a3a516c2d105a61bba24fc49f0abe07f40ff8a2387560ba42f7449f893e141c511898e893f050c0a585ef071e1bbc24f83aa9453141c2538a2385ce1a3a33bc6770f6e1ed4514882a8f531ea45114a258f3228941028a2b812e1ad2512c21302b22892514c5d30f71289e0ad84b0944b022c35a4a23801a004435a4a2182b220ea283c5070916128a20bc38d082e0ea24dec2f109a212a2493c9270f2517c600685f0902b20544de482f801a20ba50fc029004e030a50ec92b0d09286e11282290212286603f80b8942f04643c647e38fc6003400886ea942b1abc3144a1381161b92508c15f12dd283e11a8201042528360ad821283a7131426481d30935282e182849512ce281626281d302f527f620b841d0d2d27e61ee84d50b0d19de0f789f9111e27f4502463b81520e2c3288655116218c434583a9018603044f783fb007a03cc08e84510cee18ea180c5fb0d020c02504c169140f122425d498187ba2602502c827104127f644788210bb6224a419c00d106527e60f789f913f9280e4d18a018bae16fa4fec9fd105527fe2cd85be901f003440749fd903e175c44849fb807a045c06349f983de24c24fbc38f075124c6498882a937b004400686e4926317842e98822924f025c04586ec908f27bc401464b81b2192c0d1484389aa0f742c0483f81520104061483b81161bca172c2e5062520e604586e0906b0dcc480483380221fe2417c0110d8920ae4d185be905301044b447dd82ce1f72413c24105911cf6141873c901f004437647dd82ca25aa3e1c2410b091e8e0b281410311187e1b0861f06051e063bb82690ef51d9625684ab06ae0bda39ec1f702ce087239cc7a70f4217d2399c1e10a122402397c5ff0d8d1c6e165866b0be91c4e2d384128e17168c13047058b46249a381c48d0ddd1bee28887b08be300443704325805217c2177c32505dd004e3a280128de71d4c37946f18e2e1bc2376c74f0dd91bae39386ea8dcb1cb437246e18e7a20ba36fc7410dc11b3e3a586de8d8b1c6c36746bd8e921b1235cc7570d791ad638f86b88d431c8c35a46958e6a1a821d8c02307610d0639c83408cd71cdc34a4369804a19aa16bc03505ad0b2e39882ca82ff00cc0bf430786d20c1a184c36906111a7e39c869e86070d84181430186c20c0217fc36105fd0c0e167830286030b3c18042ff859e0bfa1a0c733068100360068340802300441a04013906a004a379c84300251bc63b280128ddb20fc00946eb8fba004a372c80f00251b8641980128dbf20ec00946cf8f02004a362c83900251af642380128d731e8c00946b58f86004a350c82700251a7e41580128d2b20a4009466b8e5e004a19dc33b00250b5e16b801285970b2c00942d985b2004a198c33100250b5616a801285b70b6c00946638cd6198a31cc66b0c71189e33586268c2719ac309432d8d8a0cb202cc6c500b1001e36280068bef1b942fb43978de60e5a321c6f30c85188e37986228d031bcc340468f8e0a1a3a2f7c7050bdd19ee382867a8c2b1c0c30a46778e061af2324c6770c911a1e37d86868c331c2c30c465b8e16196a201c6cf080501f6367807c8d171b3c35a46898d9e1a2a320c6ed0dd518fe37686de8c431bb434444f38e2613ca09ec71302791586378856089e71b8427944038d72100a1cbc69f072d18763508396865b1a54196413d8c7e04f230cc641027901f6310807c80b3187402c46158c2a01622fdc61900b1001e2fd80068bef17dc00342ef92620bba472c23111c9199e0f7866692d700a44de460d804e183249ac207044d0ec616a83b08a8f14944b54541849624d20b9c02b02e505be015816e82e300ac0b8439785a20e5a176c2cd05d911561b2854088a70d8c22a444f86c6113a228c36308a10bae16682ea8087009c0214303805a0c0a180c02d06010bfe01682fe86fb0d7c1be438586c6114a057c029015d0bde16a82f6809700bc025436786ce0e121c3c367070d02e601880b8816f00c405b417f839a05fa0bec03302f90db61b6854682f700cc0bd4549806605fa1d1c2d90745126e1b6854888c3)) (q (ReplayFast.packedGroup 6 0x27ec37e86410dea196440b8853105a1cec283814b0c4e044c234855303be13bc30c818700b207fc0618669014601ec144825a8c4f15ec38086090dea193c429882d0e7625cc323809f10ca1f9212cc5910af61bdc4658a5104b225742d985b50a32142420f841b1466189c446857b0d32292452646278af61c043048a1f0dee22c437a86590c9e25fc4b980c7111a02be01c8a390d2e17b4313867905da0eac490855f071e24a405780f9129703d412a4929807a00e4172828505062402441c78d106f022c04b80128d33220c40e45eb807a030a09ec57b0dee232c2c885b108361bf43208a3b116228e4528894b02790c960fb82e5050a17cc192449d8dfe1b3441b86f711621c0430489fb0d32044c494425984da28cc12c849d147a29242f54a518846293e28b85b08bd722340f885eb0af529360f885ea949703c4076825a8bd71c043048a1f0dea193c0ef82ad01e203bc0618185044617ac3f44a49845e0804523c213148b057c0ad8a418d42022c3bb4a3d8af61bdc4658591083e044c08b85b10a2e1424494c6ff0d9a20dc37b88b10d361c043048a1f082e185241bc35f06c611aa30ac1df1201127624e857b0dfe1b3437b88b10e02182430a85170a1216bc41b89289463081437549298d360ea451f838d0cf217b4446c8590bba219a41bc5af0a12145c304849d04ae1a6234dc2d1059a0e9a34cca39082e290230ac57b0dee232c45885910b62107c20d8423147215ec37e86411476127409e45eb8bba1fca09ec57b0e021824063803d007225fc37e86410dee22c437a86db027a0cb434785ed0dce19fc34d867906fa0bb42a983ab1242077c0c2855b05fe12ec22a413d8af61c0430480c70dea17ac0fe8493033e061c0c2813c8bd715ec3808609018e00f401c897312fe009c37e86410dee22c437a865903be28c449480f901ea17ac33c869905da0df41d585530abe185212cc57b0dee232c458883704b2223428b85090b5e290c4418113022e077c00242598af61bf432086f71196164428885b1083e106c2118a3b04b1258e4b1872484b315ec37b892b11621c0430486ff0dea287c51c81df03e20ab407780ed12e2030c01c81870946141c253855d0ab601f412c48378af61bdc45887010c12252c51e85170a1216bc41b8a43871a0ea241bc83710b629062f68679147f25fc06383af00720bb251ec94b0af61bdc465888d8b2216c420f888391061774446494b8af61bf432086f71196164428885b10836108c4a58a3b86be0d942a9494b8af61bdc3808609004e22c451c894a8fab12343ea49858a0a16bc4c284ae94671df4514c08b012e1b924a5c57b0dee24ac38086090dea25fc0638039007a077c0c384a30a0e129c2ad890112520962491c49509a212aa3a3ca1f1472240233bc7c70e421f04480400590b620dc3a38900800319dc00280010f391ce61eb847e8c470e742b74001800220ac3db40018f561edc000879f0bae1ee2000c75b0f6e15ec38086090e3e1ee44d185d50f5e264c0f98001014e1e6c3ba8201014b022c003c09700ad00062bd870103c2182408c80c713261bdc45884170dfe1b3437a86db0c9e1e8438e87a70c2e09942ff86c30692000401d8375124611c420e84530d1e0e2c052873903fa124c37740018bf6190c3408617082e18340008003002e07dc13c80a907560ebc10e82ff0ab610740b8868f0a7612da000c5fb0c1a188c0008017124202ba002c94b0cee001c40481ef00090b9610e87dd043d00163b88821112600142bd86f50c9e28a42ca89730fe203c40fb821e800b1dc443a81f103be2084449857b0dfe1a2437b88b10dea193c43188410592001411782c5110e1fc413b81f7043a26c410f818510fe1f744f9845907ae1204427836f05c9165614c822f0585164e22c84808693155c2c9859506921a5a4d6c0970de50c960fb85fb064a059c110494b8cee001c3b8887503de2084404894b104215c423285e71466218c4d64a33822628a44b94a2d850a087a514c09f014e21943f849ad935a15ea4f6c5071452144c34749ad83be07c437b88b10009252e44385dd112524a605089728dc71b8c22a4865840208bc14c822690ab219400680110de5001e0038855105524460ac883890ab244443b45f190aa17c2488c5d7102707bc40b4007800e20aa3dfc1e503de1efa003c00703de1fd42eb880a8fab050c2514703840208bc10946bb8116025c3fc466181f225ca32ec03d022a031a003c0070ee6175c318c1ef0ec1189604580970de118662f785f30c2e14f4348461589de096a301ca2d03ee1f6a24fc4910975009e01480270189001e33b8007007a127c227821b0af604544d6449f93f6066e318819a800f001c22781ef0435113e2eb85e31111086e4888822800f24a4003419b8dfe15d20ccc6030d95015e16c82db0add001e20b85770e021bfc30486cd143e086c02b811312fe030406380f901f6028407a803908e211b420e81ef0aee1bdc49586f51472001c2aa85570b260eac34b85ed0bfa19e417681430aa2128a003c6591472113c2af825b04aa066434b819b033e09d400386608333198c2fe819904e9113e51c83ab04b20b7c0fe85eb0cf20bb40c3850685bf19644a586ee84b31a5c2f685fd0cf207f438182ec843707bc10d425786be0d8c238421b8436077c002421b90ce) (q (ReplayFast.packedGroup 6 0x1bcc403c20b01ba098a2c9c9b10b2627ba3fac3d908b20f1c1e68565073e26cc148823b021202da39cc2e309120bf449789210d461aa436d8621096e152c187472b829e257a387c02101391b56103894081ff03fc05b46538c7e194a1c9c201046608a21c8c391072622ba34cc1f903f617ba33dc2eb0cf6183a343c0a91352088a33cc565078d0c6e1ba80410a220c6c17185550942287418946698d761dea32ac911141d191e45b870f0b650e5e38686a7072d18f650284c88c730f642c045ed8756237406145ad85c613ae250855b074d01ee12a807b04a6095427580d90c721a5a2cac5d907b227c22c9c68b0ca914f60ad8907141901f63c8809700f9141e3bc80970dd513b604b8694893b17644c144938c421aa21ffc37b022e250a1d0c5dd0b250c6e288804105c60c6a1cbc38b13810d962ed85828513107c2d8870d0d4e1b54144431b883e0dd4176c5b106261a1c38642df941e00845094289941e04fc251855b13810a0e17185b30e1a068e35386d5023b263425040fb883e233a079c285050617ea077c3a1040a15ba076c41f139d01f63c8808b0d9d015602a875f00fa000407780ed100203ec3de857b0dea193c35786f711961bf4320851901e503ee400857b0dea193c35786f711961bf432080f3116204742ab80fa823b20042bd86f711961dec3ff872b0dea193c35786fd0c8203cc282895d100e056c46989db101503ce3fe87f70b6616dc2ac858d0b1e202c20f84230b2a201419687d701e61b9c240836f0aa614e40ef85cf13ae115207dc5ad075103be02a807d01da03bc0f287bc81e711242ca8459108e1f5a077c75f055e03cc3eb81ad04e2197c2bd87010c121bd432787fd0e52077c0f88265014e030c4b9818501e2088a076c3ff00ab015419540d581de03ec236405580fa000402a80ed034614643e480f30fca1444437815b0af61c0430486f50c9e0a2406a81f103ee214c416873b023903562bd86f50c9e189c0fb85050dfe1a24380860913f60b7c28382c5015202f413b80d504390b7e2bd86ff0d9a14f2144c5170a1215ec38086090dea193c429882d0e7607c414481f70239068e2bd86f50c9e03cc3f281f70e021824429882d0e76068c0f8811d855e047416280c704ee00e417241bb8072030a0d1c57b0dee232c2c880f30fca07dc2d887010c121bd43278853105a1cec20c89fb09da077c28382c5014e028c05482770bf609941cb863701b20b7a08ec1df0a0e029c15640f3845e0b22076c055102502be04b883880ab000403e850101e6145c28c85110a121414157857b0dee22c438086090dea1b6c32c8591147202bc24e83a9075e157c1c682dd01da07c402a40ed8f8e216c1b2815b095d01561d7868f065a17b431e864d0cf228fc08e80550926292c1768003034502be2bd86f71162145c28c85110a12141415787010c121bd436d86af0cb2193c2c885af083e106c07681f1015d03b61b188590f0a1f1c42d836510ce19a44f7815b095e12ac0fb8857037625dc00f82f7063627ca057ca39143e1a3c05786470c7a0eac08e855f01e203b412a464794721a3c31e8a1f015e191c01c811d01de030a334c85b14921f82323ca39143e1a3c2f680af0c7a19e408e849305d9189e0fb80a71459124e4b880ef12fd04f62ad84ba81e715ec37e864114761bdc46585910b62107c15787010c121bd4357864f143e04f40f881df058a0b241568277045e03cc0778971018625640c282230fe61fa43f384930fbd02be06380c112fe02ba1b2c36506c2121c24a84b710b9187604580970cd51866348848d0be5179e38c877f120114060f78a328927116439c407d80fa1d7c4008001092614042bd86f7119622c42f389f48a0318642bd85af0a12144428b849d0a0118662bd86f7119622c42f385f1937e16c22f3c41f0a0320142ee880a892701f41ffc1ef0fe901f603e832a872b24ac45882e90296263a195c6250eb10c960fb896484b31d54422890080fb00040f78259102e01f42c8857b0dee232c2d985190a2221bc28485170b6a1c0430486f50c9e214c416873b14921f94313828983ee07c424941378226029c062407d8f1209b43e488170b2216ac144886f14921f942ba86f50e021bfc32486090656145c28485af0c4e1b3432781f702b6214c416873b0ae211944fd85e70a7a044c30a807d02ca088405e81890aa204dc23583ff0ddd01f61fc811313f61414366868903ee214c416873b00fa030c05480d5043a154413b8977036e11ac2f88501089213fc2e840d58e7605a40b388710c3e248c4b4884880fb07dc01c80bd064a0e5406a807c8a7b1544239432b902e09b452487e50aea1bf432086f711961c0430486f510a620b439d85910b5616c4195862709db15d437b88cb0b2216c438086090dea193c0fb89fb0842124e20c89290c32031a195c6270656193c0fb88530e7615c423289fb0bce124c08984690aa614f427685ff0dde141c05180a90c39141e06181850441124e195864f03ee214c416873b12e6031c28380a30152029c01c849305ca1bbc14185ff0c390a2640b82890c4f21b42ee88768513144440b8853105a1cec2c885710b5611942f3857b0e021bdc304892b119627ec3ea85b10842106414485070c33044c30a45078af61c0430480c70072189a144c57b0dee24ac3ea87010c12) (ReplayFast.packedGroup 6 0x16742e04185830a031247ac4d7049a23d2572c23b0b0d1ba64cb86e90aa52b8e2ef858495c310542e0493b8a2224ea1ddc2fd07752b7e28b85b6915b025c3c3469f8a3216ca19cc41511590cde0458786865f0cdc19c832f0d3e1e1a56ec2e30a220e9c4abc9570b612a160b4822282a30544542401d82a200740de499f8a3a267a4f4c2e313d215e256dc59104da229a45ec48905fa22f44cb493b883e24ec4cb4ad984621caa56bc23d12bd079e0f3890095ab046445c4ad383f6028c1104ad18bbe10d42df4acf81f2030223cc41f14bd11d623a84790b9106e60dc81b50a0a04fc2514acd83de1eba565c5d30b2e206e2de835b0b7d10de41185d9103510b621684370fc52b26294859b0b812b1e20f8ac58ae6297c37b470b85261c2a4eac9d50ae52b0e21a882a9583025c5188212956b073c0da43af883e0eba542c051037902fe08b80be94bf22c446585f08b4f169c06f826293cf13e44f349ad884216da2d4c057067a0cec2d44847811626b22bfc2030afe084a389c0df0e25111602f844485a30b4442349418b4225024ebc24514c514de0198035099514c629883350a6d0d7e0f98a5e82070d7c081442586c61092222c0350889211e2ad884692830cfc4a049bd847a2a1241ac35f106917d601585f4925b0b444eb471b86d21c6a177c92d05dd23262ed882684b3219c12c45e78f0a179a0b0c4d302c1032e11d80ca90c312544de461f805a187a125c24b119102be04c80ae9067023c312421b889e086a3ffc7ff1065203e430880e94ff080c53f4309806a0c22434c869001a2ad255fc9b10cae1582535ca6b0d090e4617e86d10db21abc5598689077e14ec187837107212af60d38266957714942de4ab986ea0c3a55bc169073d2ad643480110d71040e2a88102888b0db41848383090611f4093844495670bf44f8c6af0db627c41df4ab182ee2ac2468c28d040e089218ac3cf062a0f22029c05311a12ac626988ce91ff14842de4307845223fa14fc035060d05d61038175053e0892249c493074d065621d85c2808b01140ca401b80360652557c2e302390dde1bb831294e312241718a710d161292358c6b10b652a7e3c78097153d2ab604d86c48d3f022c04b869e95170b24160829b1515274e2cb85cd0b9207541b684f50b79042e0858a188d171a2c36c410d8b961724086836a8c8f22c446589d2845300c40198228854f05d41538224827b144432383ee817304f41df4085810a02e248ac3e912292aae4af88709553054c35c4aa189c22a82553c0990d892a9605787889547022c04b86de95430fa454146558caa1e223e4c7890caa1f2254fc6bd01161e3a54ec59d105d2a6e3bc8a998116141a472c9c50dbd1b4e1c5878a8b8b174c2c144f38bb622fa1f7c51112b50f160f48776852f02643be420980920652081c8350a9e13ca05cc1030171064610486d282c312540ab82d70991032e26b8587130605dc14b8201045208940b080cb078a29642e288e4819705dc10082290062135c2c388ff07de032c18381910992054c2b1805682c308040bb8160905f080c13147878f0e20ba478c8f108d52a5e43085210a4e203a54ac5770dee232c458841f138217c42ab898501d9188e2d0862286b30d741ac48b586761b7c16b8031116902de1a0801105b20b5c36f8459079e0f1c1ed80b69527163428585b295231574547ca8f0af118662458618951f228425142398a8a0a6c2e5419184720642546c163031d2a2e092811f00cd2a2614c82c09283101420489410b912a1e47384bc950b0d9427085db1306209c0a782c1019a0a6c2a4818a8feb135c45f450f8b1a143c2d9458187b217643fa858109ae13841844925919622c420f892513811cce0f985170e652a0e12485e50b112a0617e83c08beb059c0b285f48d67042c05b465385c617b231fc24104250e7e05482fd073e0efc2af855b0442194c25d439f8d6e1acc32b863f0442157425d410988b20f1c1e68565073e02dc08485cc94ff08143fc4a7d882e114a53dc11914f3107c2364a778abe0efa53ac39907aa28f2539c50b028622ba538c0a905fa111a2c0c5d90b0129be22c83d9079902fe01e80be94db13841f74a1d8942287418748dd8bb22372535c8b1074d29a626784950c79299e2ec85849193176c46446b191961ac2532c5550941298e26e858294c312842aa85b094bb142452e4a5f83c21ccc4808a5d8b1a16ca479c8f30b69296e0a88051037a06d427c81aa94b3135c2654a578ff2025c3bd4a55879e294e1c483a88927124c1894a4d87ba13842c349c58716107c4e247098b621c2423543ef848e0fba451c55511451f0e2ed87c29497176c2c24a3f9162270251ec3cb078e042c50fc07f016d285647b847094270dd423848f191e20e9a4ddc1f5137528161cc83b493e7027c1e6483586f620d24f8c55b096d276e05489b10abe0ef20c3c187018d275e2af82e4939f268c2e4498389ae160a4bec4e1117d25c622485c892d3166c21685be92870c2c1f887c292830a6c1b644e589661392497c3e30b0924a61de8a1501812446226896a89630d5425849078ba6172a46ec24712f9234e2e98584919f1254264488d8fae16443f8487184d619a216fc2df0ef92196327821c90bb0914395485b8bb226ca423c38b071e12ec2f7867f05fd20e60e681a89027)))) (q (q (ReplayFast.packedGroup 6 0x141c4f2800696cb15dc37b88cb0b4a22c43808609022a04445b2473f90621cfc480451f8846147a323c2b30c8d2e4e50780210d712e46398883d0f4216044184b59910a2d643f4451f8a3e16da323c1e90c8d2ce659c8a2a971f1764148438d8b1e106c1c646478c8e2ce45c6c1ef14552d9652e8a730e8d2ce6493885d15bf290404b87768c8f19842bb87010dee182445888cb004e28e42fcc5a514e60d7a1a5c8cb0b4a22c42da85b70c8e1a6c2c6834b0bf129ce2118ade8b4b163c5b242678b4a099a30cc3ad0c32129453984a0929b2ce4137894c8487090c044808f16bf1dec5af895e82db003c00486f082d7087410f816d02d625aa5c5c1ef03d21ed45a687d0971312d4111430784020c1a5c3ca1911d925261ba8948970b0ecc2df426789f2099a082c52502092b8e57187aa97071e2c3bc8ab70f212e0643980990f252d465a8887496ff123c25b4a778152193c3578a7696a302643ca4a7794ee26c25a1c20316a209145154af181322ab60468aac95c702643ba402b805a00ac25d451b8a3612824d2c231134920e611883a304262bc4059802100ad08ae2ce820304c22a74118822b04262bc4010808106790e8e118822684572d3411888390455021e04383a28ecb22b402b4513962e1d92201c3d915c50e361c6840283cf0b9c28984ea83b307640f34af78b2e2bda0f3c26f03cd26460c089908c330b4c30c415782ae006a02ac18100a92ba61ad8ae8959312545a14301805a0c02518c42f159107360e6817a926b080451842338f1e0c443bb40b1811e02c2070c1ef0e3902c654e823301122bc4049833b01c202c449a4b7d8d32087a51aca37146a1d1a5bdc09f088d2de602886ec96ef108c28d85b096eb023c59045df8bbe275a276c4ed0f052d6e25587650a56148c4564b3189ba09140aa818c89ef07dc55f446189ee118248ac4e1122926ee1c5898b13761a8a44ec89d0f95272644e87ba93770bf435789c913752b961f48ae48c8704445ad416f8c8605ba3e2c5250f89041629984f90406099c04081048f8b0cdc456809c8b872cc43e2459b8f02170c2cd8b738b7e2dcc2de459b8b32166c3c345c3886214b42e14b738a4a10a43c34b71886a143a276c08b09d92dbe16682d309410376215843301ba169419b4b6d944a1dd237dc20314190a0e3d287b10df60a0a58dcb1b0edd26ee36d8489140e26ec3774991827e26445ae4b6b811e1e3a5b4c2cf05a612da5b3c38b07752d9620d85b496c723ac4af808300420b62543ca870ae52d8604986f296bf1dd40a986c4965b05545964b5d96ba053c0a986a096bb1e640ac86b496b7045430b4185830a088a5acca0f11da008403f801296af1fc411887b696ab18244c94b538c3a1e12510ca21042516a6109808b004216a25a8c26f10e2084c51580210e5520be040882e8e571cac5204b4f8e1e283a423c8470f290c1e045830694571dd40458a2a969b0804118889c969701ac063419b8e9a066c01348f791ee0ada287c59d0b7d079e28781e6969300e40634af9871a0e3c06c47458b7e206c5a445478b3a1d1457c80dd0a8e014419e4ae589c22b925a4c40b087d0dce20e837308e52d1e24b84aa968b10ec29685c08d8f183c02145fd8bfa1b1a5a1c4d309592d0645c8792967f1e0c526878a967b023c36248f1889223c259dc0890d890416130810504cd2ce63e9826b0f7929ae0fd85f4861f0b8c535830e820b04140704abd848e161206ec20b01ba2af419b49f382d212f446b82fb13e52cde0b484b8965f052c5974b3582be1bb258fc203163d24fe2688495127d2cce014802b044523ae10188ea96631494389c337115a1a52354c6a90aaa1c4a597c2e909492b86570846c965b057c35a4317862e0c22310c6210df904ce09980d091cf239c2b94b2b892e140a1d1c40f07452ca60a9801292b327544ac4b27811e1e22346c08f0d192c96047879482fb081c130817d0449011e017804682fb07340be4b238112024c3724b218112024c3624b1f8b3a0224049805686030d841804b1d805200b4223873e9637023c3c9494b8b3a16f203dc94b00f52c66046809b00ad2c5e01184ac961b22b458649e38b3e278a58ac5a108ba1742589c5a3100d05760ae84ae9623168422e85c8961f2bf43c94b0d866e1bc2585c8ad066e1af205bc8ad016d2ba63ba8ae90f31241e3e6852515f1233e26788ce8553165c48340b580ce0aa405a4b0984ee14e422485ce808f011c0334b0786d61742582c4e912012c0e2cb85d50b912c062eb8a8895ff10bc21d87e295fb10bc21d880e845b0a84103822c9267167c4994afb915a0cdc36f4af9866e22b400949338a8624ca57bc5d711f92bd620f82bc95e700c401a83ca888b11140334af1806200cc1154aef90a213843dc4aed934623f2444c889086a1e5a193c415064d2bae20285c895d310bc29287a8886f285421b4a8b81f2031250ac5e50bb622224abc08504c50c9e28283269293046450a82b68d671acc1e343fb88e60fec229432f865e2a2a05bc32f016d0a56197829485530cbc1544945865e252245bc32f1289118e1978462851f0cbc1474067865e019a008c41f15b90036197840b002200341a0805682c3134c0b04713916e12820b0c16103190af64ab89c085770af415d822686b310ac1ce8712803f007c1ac82f695cf) (ReplayFast.packedGroup 6 0x37e3cb82770fe609e440582030b4e279c349886881670034440827701be184447680b31725037e06f82af001a193423285e88c9b003400288931346191e44485c08c230034002889304ee1fcc13c880b153a2b9c073879681bf003413b80051126268c06f8201110216a60f788390f71116e2bc88a1155d037e00687f304f2202c0028893134609dc1d285a904062a743a280df1036116c2de45a9801a1fcc13c880b000a224c5b8879688b7279c434410b942600fc08543118baa166a0d4ca9d0b4e036c0d48b0682171cbc229400d801a042c323427f91a613841f8410b84fe042c159c1ef03d20aa63bb8b4d0ee909ee2e585bf0812089e40d82a90b79042e13f82770216268c1db81a10aee0a2c37a87010dee1abc3048b1d03e6089c4ac84490ba206a44c9827b1009089e0f985770dfe1b3437b88b10e0218241458201134609dc04f822704622b3408c81e904ae07bc3cc81c1018e276449080170c1a10544c583110f610aa627a828084ff042c15985d508b62a640f983b70aee1bd43578b1d0e02182437b828b000a09fc05489ef13260aa222dc5770e02182450b88d90ef106a610182610b4e13fc0e881a9168a0a02159c10b134609dc2e685cb08920acc209c0a912b10ace4d182b2873b13fc0e8836c8217268c1db827701760e740858b8a878716fc2de84f515f90e761ce83a38ba6249a1cec9a304ee17342e5839d0cd209e4159439d84062a74130840d103613fc140c34105010ace3bc85bf0b7a13d457f422b842a0804115879484f7001413d82a991621092115c1ef16ae28840f487d281cb025c409400d801a09e407287e7040207bc3d681e9046222720d0c5d51585042e2e988ed02161732072c647001a09dc13c827b04a206841598277153608044f289a3128e00140f7822b159a1dd40f787a71346039420a843b085e0a04274857b0e021bdc37f81f30c1222c43668373146a11b2072c1ef13460e9405d80010b8207a43cc8b450a4a0a0422e839d01ca104a140c3370ec908ae1008b970745068611589a303422e2a115c9a30fde174c15485cd08ba2b2c2de84f50fc506862e983c2810b1e542198886801b0034334400380b2193413286c30bf6184406384170206114c0d08a130006010a006c00504ee02ec006828110fe2a74042822b03de1eb2140c00508b609dc101802190722e32006c2b30c8e09dc002845b040600342e98a9d055e02ec140824f12be0204010854783de1ad2140c647000a116c2d486b104ee080c00685d304c2065c2a38a9b030209fc140819b033215dc0f986f50e021bdc37f860911621b34081c2650d86105c0638a3908a611c4509860d002e0eac2ab855b0205151e101878d1626169c0f48b290f9a2d142a346b1830207a459c45a9800a116c13b86b1040621fc2ea881b0b7a16fc13084f90b511ac613b800508b60a442ea86468cc307bc3db4647800a211a006c2610b96206c2df84ff001906660cc885e83371d0c08c819a8b5310a457d445b8b2e168c404423b840e02ec11d8957044d0ac60788ace851703e407e89588507215c39f427d815224a2002c647000a159c141880b04fa09e43f982b105162242158c2350eae16ac2d48796850700142c585670ac609dc2d0859f0506116c14188e505620a0a22dc45b04d609ec13e86610aee07bc070c0e10f4e1e843fb466184d625744f281810462089c153809f0af61bdc4658a5d14e616942d985050a321ac4059866116ba22b458582d5095d1ac637a86af113a25642238b1d06c60b3c3fb4661816a02cc0348331012e179a22dc6470cd104261ec81088507191c334827d04f600142c5845b050607bc13587af0f4e1c7408c841f11e616d438687110d4e1b341ff82650d8619844e287ac8cc30edc53e428388b6001413b86610c8e19a4135858b0fbe1ca447685d9013e242c1f481ef046a1eb43d28283071623e43d9877505fa28941df85190d611f7e33084fd0e53116c2c0c1ef0f6913f611a885a88b700142b382770cc2191c334826b0462089c04f845b11062494315899288b709dc33080050ace08c4113858104620a9c05d89270462176427e845b1431160613b8661000a159c4f280bb0b02249a330c6470cd209e43f787eb000a09e42b3824503d22722145c577101609ac42288670eaa1fda002c7df15820a2c13d827d0b2209ac10085770e021bdc30488b1119616942da85b3084607cc0f781e912ba1424002867702b6084c11887a70e8d0a2e33081c1051519863ef80f10cc10a2e32387fd0e522b0410a81f305152b063ef82b111cb09ac13e82790fc21f6c39288e48fef1bdc46585f88563191c39487fd0fee1f5c14082b111cb15dc37b88cb14e615dc37b88cb0b4a0d7a3efc64704ee19a413c87df0f2e1fb656087f28fbf191c334827904ee249c3f6892711da19a43ef859104d62d3c5ac8a0f00fe00844724ac181162b025a7c8ed074a02ec0598b4f11da02cc560c20117290f0e47685cd0786242a3f6c27903d207bc3dd879b0ef209140a78ac08fbf02ec5c785d90b9a112422d8b870bb2164413587e70fbe1fae0f7879a8fbf091453188bf13061fac27087ed135e1f7c38386af16cd2e6e0f487d090b302cc1d1464796a6191a0ccc8590232066412b4905881a24125ccc09713b21b7a5cbc09f12e5191e1588646972b)) (q (ReplayFast.packedGroup 6 0xb8c0d186ca81ef0034493809701ee2904134866881ef091404b81e90e5503962828a5e81bf037c42340e192da16c206fc00d04d619a449381ef1686003600689a0816f01dc0c940b3879e0c54184407b8af21bd4380864f0c1200fc063400d801a001405980b7142e22e43c985d3000a285c45c8793001a268c1d2807b11820adc33986cd0f1a16fc40d8415087e1a94202878309aa274a03dc005142e22e43c9800d0ef20adc33686710ce6193c357862d0d9a1e3450b87850efe268c00283a50b7e206c20a843f0d4a10143c189d30fea210c3ba878b169201ea05bc0b3000a02dc56a8882816f02cc05b83a30019032e08c89a30d4a10544e38aae816f00344d185bf0b7a02dc06581ef03d22ba2065c005106e22fc3fa8097011613844e986950892252205bc9a30b7e105400288850786046415b86730d9a25c423640b3801a175456180b30f26268c2ea8ac3019602dc06cc1e50ee9032e2ea877715962dca05bc5d5048a177c3fa8403122a1e3c3c8878b0e721e0a059c00d0baa2b0c159800d0baa2b0c3c287190efe268c2d5877901ee02dc2df878b0ef610a422c8203044e2c0a056c45f0b9900fe01f803b02d501ee05489b1015a088c05f8a6a801b211c0f7800d000a03643ba807b01660edc065878d01f6162c2c88669054208ea065c0cb0f22080412285d915ca298c3c1878f137614442c888bd0cd2058c150822481670914002878b167e13f43c68a17083e23dc352407b81b200343ba80050ef201ec05981e90eee217433480dd8b22037203dc0d90ef21e143c5807b01be1e3206cc00d0176038406c83b7027208d41008a0f01160c1c09f8b2d012e015c35e86b50b1605dc09e807c81b3001455184fd01b2220a070c00d01ca038206ec38b015207dc10f8593157e19441b182d301b90396072883701662a62072c0050bb20454334859102221e6c38e87a10f4e07dc30580e482230e2c3fa88bf012e1374088808b0d9e1bac35e81f509122afa08ac5d9040628ac088c2450fea22fc04b84dd09c2022c10986cf0dd61af434a813f14e10386551800500f620dc06cc119056e2494337407b801a15c400283a5017617645c880d9136619a412285910f361c743d381f701ca193c32c80e100f619ba070c59103ee00143d3871d01ca196412a82b7145e078408786430b2a18d420a8af9136d03662d18b8f0bb218e41ec845902120a9415185c9006a12fc222400d801a08ac00680d903de00142bb87010cea0adc08a81110dee232c2d281e914ba29cc0f08677169a038209cc201045208c438f40d99716003600680d90ea2223c3f880f7815200142bb89590dea1c0437b864f0cea22c411182b7037e044408a81190849037632d88b104aa094c20080f709e211440b986be81b300341db8005124e15dc37a87010dee1abc33a88cb163a0adc2d28111022a046406c87db0fc217e206cc3b70d5e2c7432780a914ee27bc111836108a206fc39740b3800a046407d82b70ab222ea006c00d01b200340cb80b30fb61c943f0857b0e021bdc33a88cb01b902ce2c8800503ee15dc37a86f70c9e196430188cb1666087c10e862704aa094c05b85a50b66028c0e28139065202ca0cbc005001a164442f883d0e9a1e4c3f781f703d2039432c8253032e1f440f787b5029e022c5bc81b481cb19b438380dd945e17e206cc75110c6210444787f1016f07dc00285770dea1c0437b864f0cb219d4458821f043a189c15b80a3037e045432185ff0c6a0d2412a80d915f20ff41d440b3835e192a03dc8cb043e16942d985b5069a01ea006c00d0b4619a2006c669001a14144238a9b124e00142bb86f50e021bdc37e864f0cea182445888cb0c820adc2d285b70b66044408a84230ab2163410e81bf14761d1a006c0b3001a02dc3a980dd0f2902de05b80e5000a07643f740e58332220c06fc00501c902de00280df0b8e0a9400289270aee1c0437b867511960adc2d28111022a07a40f08a7314ba07bc07082830cee053c1ac8977036e069c05b400d801a2a6a0eccad50fd1003649380050aee1bd438086f70c9e19d44658b33056e044400687950efe1e142fc400d801a1d4c06ec94503d207bc3e988d51455003600289270aee1c0433a82b70232220c00287010cea0adc088810f0dea193c59986f711960a940ec885710621d044a2800d0f96025c02786df04ba037407541d98dee232c2d280050e0219d415b8115022211642e4835903d229cc0f08a5d03de038433b814f12ee06dc27f80b681cb046420f80fb056e15642c7866d0cde19cc327834b0d9a087c3618a7b014e114a059c0b3000a1e5406fc7930f0a2d040f08b64816702cc40385068167080c40385a704c2001405980e5012e069c1b482cb0cd61bb42bb82810e021bdc1a1867511960adc2d2811106bd02ce00280b3056e04445cd85770dea1bdc32788cb166607a43e987c10f8e17e2059c67111d215dc5cd400d8a3e16940ec4005801a02cc002889313461e5c13b80df101609e43f640df900e16a44cd40b3801a224400288930f2e02cc06f899b040208c40458aa9042502ce059800d0f2e15dc37f86cd0516001444989a3108a219c3aa86470b82046420a843b085e2464236847310d20704225806f068a2c122d4c2451552257a059c00d000a224c0598881134609dc06f82010b51) (q (ReplayFast.packedGroup 6 0xcfc29940df87aa281206bc20110b1032e13c8324814b057c16c40a185fa12ea028c201045e089201dc0f11515008600180510042174c01d87ab15da1dd201dc0510076008203dc0a910fd01662918b468043008400180af1559009e054878a8043000c43a87ab00a2009c0018245029e21745558669004219543f240218b22000c13c81f7004221ac4d886510c9e232c33689af056e21bc08c890d14c500860fb82790b22000c416873b10a60edc52688490042243408c837512920adc33686710ce6196431686cd04aa094c0638a3708e611bc229842102161afc0ce868e80430edc0018a630b0a26cc4378021135e0464466405180062e0201dc00500061e242e98597048a2e144694027800a0f12010c86d07aa21e2006c2cf059a2ae441240078bb224ba002c0af0007000c3cb8979000700340108003000e037c1888a17001a1e040d680050ef61dfc38c87850f1a07bc15481f300b21de2001c07b000e068400182010042268c06f81ef03d2220c013803b169a2d143d0871d0af61bd438086f70dfe196430488b112561b340f9837303c2031c06b80510502157c0ff81fd14620eac3d8801705c6288c363405186e61c743d087a713462d1400280c1018e105c06b8281146210bc3d885c10196141408e801700861834307861301ea02842f789ed069204d412d403b812e2902013c7bd169a1e72001c00d056a001c0d0802101be07bc01d802700061ebc0a7808b00a2004a013c0df0042001c0d080a5000715dc37f86cd04ae00143808609004e07cc37b88b103de025c0458a3900060164375400383d2000c3eb40d784ae268c2748525146a2b82052c0071346037c01081a100762d1400281e903de20143f487af03ee15dc0a786f50116193c4d88879002604440a88b15120d00ee00281e903de1eec3e687210f821f1c3de81f300b1008600389a300760acc150820704f6175401080fa8077003415a80df04a200ec05281e901ae1de4001c1f303c207bc2b8819b033215dc37a87010dee1bfc30488b10d9a030405380a90005035e01d878d014b001c01d89a3074a02ec2ea85bf0b7a206c21487c5078900ee003800d034209442d580df007606b404b82730cbe022c30e8a9911060da42bb87010c1207cc4c981e1014e099201dc007034209442d580df001a07a40f081f30f9a1c843e382730f76197c2bb82650e02029c5aa4007908e001c2d18138800f0034003803b0f2a09ac3bd403b800e1e54006826f0eee00ec56c80e68077037c00685770dfe1b3437b826f0eee035c01d8a17014a1e3206bc7790aee1c0430486f50c9e1bdc3c2877f0ae2003400282af0176093c3ba86fb0f1e0e5407b81f9056a07b40ee896b030900ee3bc803b00f70ad4006403b801a09bc3bb814f04a2037c2bb8701000a119437b88b10c121bfc3c287190efe031c060806b013e029c05180a90f1611640f082650d8618dc1c280d7071a1ccc03d803b002e1e0c08a83aa80f71c643c28617006e06042bb86f711621bd4327877f0c1a1a6422d821d02d61e3c0b1879109a6063a003c1030cc20034003807b169a2532081c00d000e09ac35d407b800e037c002813910c6210440487f103ee04f4443857702321c04304819700f61edc5a480f680f720243a88863110e21040c080598aee1bfc366837303ee1bd4327821d037e189c02c86450bf626c437b88b10e02182420b81031202067c277807a832f04645a541718af2231c4d8413d800e003409c813d0f6e20243f881f701be2104431857701ee1c0401c8609056a031a09ec00d000e25340a78139027a014441d413d81be001c006894d02721fc440481f7000a15dc37a864f136221fc22c814f0ba2044441d407b8d021bd4327821f014608744d886f711621c0430486db0be605c4063807b002e0bfc4c684b6827321c4006405180a22ad452d411587120f5c1e4411180a2296c0e881b481ef00142bb86f50c9e07b417240a5883e11cc2a88a5e800f001c06f8203012e022c2bb805700260b5c37986f70dfe00c408c841f11621b341d48b9914f20e244dc40078406001c052809701160b2c33586f300ae037c0068a2b040615c400282af017600c4019822d049e2a6c37d82130aee1d2409f86f50e021bdc327860911620e5432e892d05ca0ea42d78a90800f0294232820301be00145a6814f012e022c54d836905961bcc00385770dea1c0437b864f0c1222c407b8aa3173202a420989b11242106c0618a37022103de018809701160b5c22c8359079e0f342b4838907ae0eac39a82dd05c62a7c257852b0a460d02052c00d01ee080c052411183f607e400b85fd08a103de00780090ea609bc35040df81be03dc073c1ef0ee9037e06f8111134600342e985bf0b7a03dc073866904d207bc57440e781be04442e989a30b7e10bc2de8acb04060a040738266822303dc2c040fb84020a840d440f781be249c2e9800d074a02ec07b80fb0222091445f859b04fd04462e9897d13460e9405d885d0ba616f42df8acb0ba609144eb88d30a660fc427a847481f7268c00685d30b7a2b2c07d87810a4a1fd43c3845d13a503ee2e989a30b7a16fc56583a5048a1fd44eb820313661184311843e81ef037c49385d312fa037c49389a30ba616fc2178ad10b7a141420a8acb01ee06b448e8525120e170c58581190d4a) (ReplayFast.packedGroup 6 0xcc01787310e6e00943fa89d7123e01f43a4872314e20b8c28a814d028a0e444cb4199801e002437081190e9e04d43968aa115061cd426b84dd00fa1ce43a44135801e0024370810d82321d3c00186b911ba1c5a029c00f001207bc3724005801e002400280530475042608c87c30e9d004608c874f006200bc2a0833300c20dac3a08009001e004c12586e10022066414987f904b60e2c20f859115b900461c5858b134600443a9405382321d3c3ab85db066a0ccc03180530e6a04243a48861093a136c178898106da12a42b1810c8213014c39a81190e9e1d5c031806100b604240d489128213014c39a875702321d3c08483e90f85042619a87570452014c39a81090e820e2c05481190e9e176c19980630012003c120858309aa01f41b6810d01f6162c3fc81f70269042608c874f07ba1f0a029c0bb02321d3c3ab85db0452085401a8009001e014c3a48255021229d400986e10636096e4aa875284ab014c3a480410452002400787410152095412d86e084ab1d04029874904ba1d5c19981190e9e08a4031806100b6002400783e300260dac12a81f7139a0a4c2d1819884ab0dd411480a9008204643a785db018618a4317864f0c82087c13b85cf033214e42cb82550ea5099e0f2872280a708a408c874f0eae176c0c08335042a018c01a8a6906da097c19a80630012003c0f286c500a61a8212fc2930b46172a12ec1190e9e1f0c3ab425b85c60e2c2f6422582321d3c01a803114dd082e00486c483db080c38241af8836290a08cc05b00c601841058119006a00c41128741035e000c38b83db079a11643ab41af8e5a002400786c5023204a42bb86f7116208943a0806100b600d401886b908b206bc1e681ed116a0f5c1d480e3082a03ac12983a0844b003c004822504af1b94001822684a70d4c1b3423b8012003c113c8330d8908961c583b7074a046411485710012003c2bb86f50dfa1abc32086c50252023c0b680a913de0efc2248339044e1d4c35c85dd08fe12041fa831d06160892113c5e31585089611486af13de112439a80a90c9e002400786b90bba11fc240836f063208942a985390a6e173c03e827717110896004800f0a0a146428886a1144e1d220f6c03500620e241c583cf0e810466004800f0d8a023c08c406b80d6062208cc06100b6018c08c8009001e004c0b685770dee22c42af8225038f000c1d489c10e5a10540e387528233002400780130aee1bdc0ff86e10232094c3a086ff0d9a22c401a803103da1d4c20f8a79089229520f6c009001e004c0b6857703fe1b84001872d0232094c37f86cd03da10540e341ed80061cb423684490e8200d40048031001e1ae44d185d7116a0f3c2e4856d044d071e004800f14061ae20b9c04112c1046611d8009001e15c4362811901320fda08cc16d038e02f41148009001e004c08c872d0226045c12987410aee1bdc49588b10e02192437a86db0c9e08ec01987310e6e0c2c1e986e1082e07b438f825702e61d2c4b38749072a050c17281c112d505ce11487310e6e00944b28169038217fc30b868305fe12ec2ad848f02e5095e11480330e621cdc0c481690fba1d2c1ca89670e9107b6019802f001e08f40c5819302aa13643a4899100f9071e11485770dea193c11d8571043e08840e381ff07ed071e004800f002605b413b81190e5a043c129874104760f4c37081c70ea6003c00486b90bae0b120e3c1170e6e044c08c872d045215dc37b88cb11621c043048033005e1cc4004800f083e27dc0e381ed04da1a8448f871f037617d20e3c1130e6e045c01281c70232186a129c23b0012003c2b883b7154e0fca11dc23b045a15dc37b88b104a61d041148215006a0024018800f11de28f452986e084a7002400789d904a5093e39b80250c36045c060423b845a05b42bb8009001e004c127823b0e8109562888552849f1054004800f002609543708003083e1cb43a9824f15e5095601a803111dd08ee38086090dea1abc1148009001e08ec129c0af0d89093e0308035006215945008462847727bc0548994845b003c0048b3c84572d142df8abb085e0d02114c72700c6018402d8033001200c40078935072608a40b6822f0dca000c112caa7122500163728009001e1b14047800502d9082e48981ff8132002400786c4830b02040c241fd8b46172c2e689cb04c2097c105890483f716440e241f58b2e0a642eb85cc81c31c4436c80e083e7174c08641ed883e24f20f3c41d03cd078620f85110be107760ec8a5d0b6e108434786e283b3163c20c85b083a3044c0538972838b09b434f40fb84060a4c07d41bf84061c2a0d7c2930b46177414841a987ca1f0a0d1c2130ad6144a0d0c3dd0b09067e2ad83a8833b080c4ce419b854202c20ccc5db0b99040e08186f6827b04f425741979146128a0c7c49512f50616206889e82cf077c0f8826481ff165c4a740c9819201fc07f4151868222b419b82d505b20ed209ec52b0a46205209ac48902d204d209cc0a907161bd435783bf13de1c04304864f044226c40b4816701fa17ac18041358ac2195c110411d81521abc53b89f116120f0208ac6d70b6104460f886148217163428585b0820722c446589f481f7168c130839d0b9503de29d8b7e81eb21dc001877281e30e9c351864f043a088413b80f90ba220d447840e78666))))) (q (q (q (ReplayFast.packedGroup 6 0x1ae2012c00f0012089c004800f0d6a009436f80cf005e03c40f286a081e300240078007002604644c0869506ea001417b805b00c6018448980350062056c506856b0ace15b453f84af123a0f3c28286f30892107c2c88708805f003c004805b00c6018448980050d7a0be401786950012003c00380130d8a0b8c020837506360c4c37986850c0204fc0a482130d42159c115402f82320f740784025801e002402d806300c2244c00186e502320904004800f004a1a5408c802f09b6160a017c009001e009434a805b00c6018448986b5000e001401a802f0d7a0be409a8387064504d608c800f0012001c0098229071602a4001823b02d212240e386a30d5a193c36d86090442088c22681f70562093a078c007000a016c01a802f070e0c82012c3b7001e002402d806300c2244c00186e50176001c4a18118800f0464114806300c2016c004800f000e0f641f183e907da1b7c48986950de202a41c580f10d6a009402086530d7903c608c800f0012001c1f686f100b6018c03083e31226000c37285e507d20f640d486de800f0464004800f031e060400386e5023a04d437886b90bb226aa003c18f02320024007824901e21b7c0cc80070d71063e004800f0d7204643e18009001e151c372411982321d3a03ec18f00f902ce25980b2862f12cc5c14315934a01f2188cab100f90c26564807c860f12cc18b417d896605f2182c93f00f90c06534807c85df278c03e42b7926601f215ac8f500f905860b0807c85671fd403e4239847201f2154c4b31281074e0e9807c854327e403e429194b201f2145c63d00f90a0e491807c84ff282c03e427d92ce01f2139c90900f905e60bc807c84d7130403e4269860a01f2133c54500f909762a1807c82ef05dc03e425b899e01f212ac4d300f9092e26b807c8477135403e422589a201f20bfc4b302fd082e259836c83e712cc2a441b9899a01f20d9c4c700f906ae264807c832b131403e416d898601f2099c49900f9043624a807c81f712cc27140df89660c22048c4b309cd014e47c807c800b024402981190e9e0024007800507da0f8c1ec816d0dc21d04001872d0bca037c0d4871e81bf014c08c874f07da05b4007800907c61b841ec8741071608a405480910e6a010401286530e91033e00780090dc2000c396811904821d3a002c053000a0d441ad81190e9e002400780df0dca1ae42ec8225090a11f43a0844901f6033c08686e0819f08a4087800506ae0d6c1da80cf071209f40b6410d80a60024007810c81f7014c08c874f0012003c53386b881e304644da874e81bf003c029800506a20d6c08c874f0bca1214094820a8123014c002835106ae04643a78035005e0fa41904053800a0d441ab8335066604643a7822900c6018401a802f0012003c11d80910e6a0c8419183e507ba15f427084d509b61b843a0836b0e3e014c03e836d0e920e2c24486b901f617242e787f90b1609dc27b4091847600141ab835b066a0ccc08c874f00c6018402d80911226037c1b5813301e214b42f082670e3e09244c1875706da273a099c009001e1b940f7811c81e3002400780130ea60dd411d822902321d3c02d806300c20244489800506b60d5c06f874101520d742828335006a00cc07887490a6204243a581330e3e0104061862b0c5e24ac32085530a72132c26684870ad206e41da81ab036615fa099c1190e9e09243ab84d706c9042608c874f045200240078ab705fa1c7c35c82490bb60422078c1190e9e08a4004800f01e201f455b871f0d72137401f40f182321d3c01a8033119d02460028009001e004c11d809101e21d4c08c874f15961d5a078c74900061cb4019802f0b560c6c298891f0e3d024600281190e9e00cc29587231662079438f402582321d3c1148215006a060455b8a690e950046171841f15ba1aa41d34005866a0ccc08c874f00c6002400780050e3e092c00980110dca1ae408e8717049a064c26b84dd09c201f41b687490e6a03c43a98091004a1b82048c1190e9e018402d802f00620f9c048813281e3165c46983df03e500961718375091208a43988025083e144449d8a1d0dd215642c585570b1e163429f84b501e1064e08c874f049a00cc0178192823b0024007811900421ae2008c0050e3e04643a780110e6a13843ab803f823213cc3a7401184960ccc030803f06d61d04002871f02321d3c124833500c600440b687570bb6095403e836d05fa17242cb8753021304643a78a630e92095403e8229006600bc08e86d1032a0fba008c757007e001438f81190e9e09242ed801114c61d2201fc0050e3e04643a7824904961d5c2ed825504b61cd401f871707be042212dc1190e9e016c01a802f001213841ee82ee84ab04644c1874e807f04643a780050e3e09243ab85db14c61d24007800912061b841718033005e01f4244803f094a065609f818a807f08a4004800f02321d3c3ab85db00c60cd41b6825f0ff207dc03e80050e3e0924531874912061b84171824b00260dd439887370da21b643278689062600fc3628277032a172c3a9858b1275092e12582250ead092e002871f02321d3c004800f0e82092c12a86e50d7217644d5802102d9095608c874f07c609242f28584849704643a78009001e1b840cc83e907da05b4001872d0bca06a6001872d045202a439a81190e9e) (ReplayFast.packedGroup 6 0xc3a116c22d0b0910363c7840d0f2a08f42c88511155a1e244f58797084f095c213440d881a1de42bb86f50c9e07dc3cb85970bae280c4aa881b155a08f416482c104ee016c10e812f00ee058c1b5891f01cd103611b8b010f2d0f6e19c88de871f0cbc16d824f0722016a1b6c5790dee0d7e458845a842f1a1c32786af042e0882083c40d020e0d7a19ec5730a221bdc453892b14c908a6114833c85d70bac00b80c682570a54095432d88aa0cb4373416f889205ba193c55b071e146c1ed41e791ce238202fc1e700f9011e1c5832900be1aac0234321864e2872095c28f0b7d03462938521066d011e01a804702560c8406882fb16f5054606780f100c60db40a843c786720e641e341218256048401a4431921e1d8411e875a8857043425543bd823611c210bc55f042e0ef2121c243065510a604a895086ff08dc227837f0581109e1f682c8861f0e2c17e830e884b08dc0bb88d0804b02a405383ab07421a0401241498912052428a8a8e807f285401f441d82161f542d8855509422cbc17383d8801f15b4102800e8833137c49b44178ad60472208c05d0261103e458892b09d5100e4d188fe8603043412a8155162d05e60bc8300880316d420a805487fb268c2de43f784da22a20b5c06902d50fce16a85ba839313840e4858886ff0184097837e87e3056c141401f821a0a0c00f84ae87df07bc3d543ed825e016c16043c785b60f1a19fcb4d1379073e0de81b700e604040e7433386660cfc2974123824604bc01a43eb934624721f4c8e7166d0f9e02081730f46051c0eb83e583c60e821cdc1290589073e0e78034849f0b6c2e6403f85920b04097803e82f30724127829e80a305e4028433d87360cf444a43e3840215ba1f0c2eb076b19f41da40438cf6010a1efc291157903de5a980f683bb2d4c0ee416796a6059a088cb5302210f6e5a9861887b32d4c457416b96a605aa08dcb5302350f5e5a989fc87ab2d4c30d43d196a62442079cb5301e50ab65a982ac85cb2d4c17243cd96a624021e2cb5313d90cb65a9832c87872d4c34743bf96a61a5a1ddcb530bfd09965a98264876f2d4c30b43b596a61a421d5cb530bf50e8e5a9866687432d4c4b5431196a618320c8c31102ee064414f439d8aba086425d432186360c821c9c40f082215ba153ca29011e000c31241ff86ea07fc189404595360a64022838b0ae628fc37b41e782aa245a081c41f01af146452f4045953608044ce8044816b107c0818572808b23142eb85730dea1bdc36d88b11256011446588b1016a078443d40b5883e232c45880d703c21af452f85050a3200743e7404596a601440b18201047a0a9c2b8884110fe222c05a80d7097212244c886f30a7612ec022841701f60c2c17f867f03ce1a3a1c8c31b025e0d621c3c241070b093c2c243838bc2014a1c0c2db0b91038628880e08027176c00941c78bb6071a121c18104850dfe11b82c886e711941fb413188ca04c21b6c46508850dae232843e86c7119421e436188ca0fc21afc46506d50d76232844086b3120c44143538902220a1a6c47f11050d2e2428882825704ac441412f825e220a090c1211105048e0918882869310ac44143418852220a19ec42711050cee23d8882825b04b4441433987a2220a198c3db11050cbe1eb888286530fac441432588ee220a191c38111050c6e1c1888285f3115c44142db88b2220a16cc43311050b56218888285630dfc4414127824e220a14ac43511050a461f68882851f175444142578bba220a127c3d9110508b61f18882825304a4441422b8bb2220a114c3e11105089e1ad84b083ff18842bc41c987d2220a0b7c9d5077503de24480f7140e12dc34881c902dd02b62d080ac83a7155454741c58b2222940e241c7848206ae14982c0835306040104199923615e2056c05b015a00d20c9c03f04c502e617e84470d16265a052c6af0db602e2002c0050149063e0028b62826b001458f40b5800a02d208ec00516310466002832e80af001402b4115800a0b52084c00505b503c6002833a819f001419e4067800a0b62031c00506610186002829480b7001445b403f800a0a3a01ac00500cd00ce0a489e88063043412d84ac804b0bfc24f40138afa074a008c6c50de2000c04c86e0801f1acc1e54009847a0b22003c41f05c6144400885570ab60452002c00f001204640128181045a1bc408e86e50492001452586b8800b00d408c800f001200940c0822d0de2047437284e10d2a00cc35c8005000e00c436f81090de62bdc3624005800a167c2d08340800f046401a857d001e002401284dd0d7a001c28285110b7a1bca003c009001e1ae401f8025023200d4270800700b6018c030891300261a541ba84dd0d7a1ba4019403f8012003c0128119006a138434a84dd0d7a016c031806112260b8c003822d07e215f40c086f1023a1b9400983750066122411480050a722c4412f83410cd2167c0fb85cb04ee00fc4cb8a1d0da212d4432403f823200d42be800f0012009426e86bd0a2214543798abb0d4100d60128009001e00d401f86b8806b00940c08009001e033a019c02503020024007811900c600d4019824b052206ac27d849b007e033e3728193023a1bc2018c119006a00c41ea88ee804b07fc031806100b6244c01280cf001e002412b40cf82320024007802f8bb6)) (q (ReplayFast.packedGroup 6 0x27ac2a5847280db01b408d407b8dea00b40fb864f12ca0a1413b873d0dfe1b3437b88cb04a2006429c80b90b9e112403d80990b2e172a05cc02d02d207dc37a864f044202a436d80c7013e25941428277042a258c39e80cb0dee232c45887010c92094400c8539017211240888b150ba215942cb83c9079e02cc17d80df0976282418583d30ab602f4319803d0072009205ec10f017a119c02a83a903120d8c437813f044d044640c85d710fe14ec0f88591076e054c1e1854d03b102e601686f50c9e07dc4b28285042a258c39e80cb0dfe1b3437b88cb04a2006405c809900f5031e16782d30975026600c810f022e14ec2a7854d08d6105402a80990f2a076421085e681730a142eb880d0efa14ec0f883bb0a9e11ac1eb80ae80f7153c238402d83ee1bd4327896504ee05a411080cb04a2006429c818101e600b403d82770ec2031c41080a90222165c127881880f702e408885cf05b6009c0ad807b0ee1056e094829515ee000205cc8930f2e113c4d18889025223f4000402d81e607dc37a864f12ca09dc065815b005a02e4449402d8dea193c06581f712ca03cc016815b818e1df44108111052a165c2df402d83ee1bd4327896504ee00b2088c21b04ae2082079c0f30d1a03cc00c89a10dea05a40fb864f0442259413b80cb0a72044407c87608223027c05480f9102e20641cc833905b60f22079c5910dea07dc3278965050a09dc0b482210e7a032c37b88cb003214e40798a51022203e409ec2a70ef9044600c853b116207c40d7825881f3095c2e782db0736009e013875881e72664014806f825a095c05540298dea193c0658b22803300644cc806e803326a4037802900320cc416d88e713e5031e13c8822815708fc16440198032031c0378029025a09dc11f82be805b08fc0ae401982d2031c2ba87010c921bd436d84bd1352235c07c81ef005a2384248848716d21bdc45883e90052206440e8111015620440ad8189027e07c43df83a301e617cc00c813c82b720442ba86f7116207c43df83a301e617cc00b815b027b248440b82f3045204f2088c2fd150d031e4d488e7113500a60f78028816f0fec238402983ca02dc56f815b018e02dc2ba86f50db6238424784870c9e226c0b488d701f200a425e8b690dfa190437b88cb0dfe01bc05d811107721b340e081f102ce197c1de8551106a076413a4111830215c40e081f107761a0c17f830b06ea02442a98505095503b6044809301d9031e2ba86f50db623842aa806f018e2c8c2ba86f50db6193c44d827700de02245b080a7133103b608a84ae81cf14a411a40c781da1a3205bc5750dea1b6c59b8b6b00dd029e2eb823f058101be2bd86f50db605a432788d700de2da40cf80b70c0a12f438086090052029c44d81c102220bfc0b98041018e07fc00c80e6833f05a405488e71352235a05bc0b700dd031e036897e816f05a42ba86f50e0207bc32786db0c12235c0f880b70052029c02080c703be0ab205bc16903e2193c36d84bd11ae00b417f80a703be02da088c68313f60eea037c63102d2083c3b883e90eda15e40f386f50dfa157432786db0c82259411084bd01f20bec13981110ed201bc3b382fd0ed60f1c3b9406f890e1c5418582f30392228c2a9834700de07041be83bb0d3904462bc86f50c9e15744b28169044203e424787150ec6067c20d84230221067e2bc86f71162067a139c20f0ee215e40f386f71162156c4a889c10ed108d60f28ade841f083c11a842f0eb108d65018772841f083c2eb8772841f083c095883312a208662df881b06d5083e2cb877283e72d3456f418f851a1674381822f031e0564417810882c308bc580412b934604ac3b9405380a608d40b041c98a0a146452284ae825704ac3ac41ab82be08944b74191883e144415e4179919622c417389d116ed05b60e1855282c305e4139415180062c6a074c3f115bd026e456833705ad0086010875a811b03a450a8161011a0e94057809a81d30904413815101d20d7419d858482a309041d985848137026c1d9815082c30d74045809700c603c41b1408582c20b54042416190aa0a543c3415d825a095c16341538842293a09dc15d15bd04c60c8817702c1047620f85b081ef0b8c458892b072a03da07fc04105c6124c1898685116224ac1ca832681ef0c9c1d340e782d2193c36d88e111ae12441d040cd8a0a252a05bc6810755016e20f88b11256232c4fb81d90839015e2eb81aa8037006c10981530bae0b2450180e90b2e2a244aa835b04f6047402b805b0536020c09780b703e615bc1b5816d15d5006e07380cd041e006c1028a0312aa0d6c067853281cf05544ce856b040a055c08a84ac819b175c16482c112720334024805a817308fc096844f0585012e18f804a80bb09440c0877f0f1e10343c9824900ba1e54288859101ce28540e4838705661e0c3c5848905fa2ab43c488bd05c6265c1c586d1143a02e456e86ef0db60dc420d8219027603da073c251081a01743ca85910f262ab43c7851104921e2420f80070b620e5c59f405d8f262ab4552805d12aa1e5a02ecb210eb2178415982490f1e141402e81c9070e0dfc3c1878b0ef202a405c405d80ba03fc3cb405d955a0d6c2dc836b01ce178440d85bf164209245a682c115760cfc004810100ba1e1c0988340861f0bf424482e30642) (q (ReplayFast.packedGroup 6 0x16c3ba80090f2a00fc3c98797013215dc37b88cb1162085405d8027083e00ec4ec83a90be21e2c1c485050196031c00e817f0d8a062c0c6807f060e01c402583ca80b700243ca803f0f261e5c04c85770dee009c3bf8719005200943bd816700731e3c288805a804f00fc3c98797013200243ca841f0efe1c6411e822f047e15dc3ba87790eb21bfc03d8019004a1b343bd85390b460a4c0f681bf01a6053c1ff853b0a7e009c58a85d10f0e11241a1846d071a044c1e64027807e1e4c2bb87010c121bd436d86af0c9e1de400c87590efe1c6418b8027007102660048795007e1e4c12b8427047a08bc2bb87750ef203cc00c877b0a72097a01cc0391509025611e8774801303d43bd8095134600fc3c983a501aa20ac201881b0f0e0d0420281610ef200a43ba8b21047a0024160809901c105860fa879681eb025406a82031346143c201881b0f0e102c06cc2930f2d025604a80d58bae1e5a04ac78f007e1e4c04a877500ba1dec2ce85770dee24ac06a88e312b503563ba877b027e2b5a04ac78f091200fc3c98719012a1de40b485770f2e1bd437b86db116224ac59780d5028623ec5018505082a265c16883a881ab00642a6895a812b05843cb405783ca000201fc00101b215c401f824d04921d643be81a90f2d00fe06a878f0ae200fc3be879703521d6402b809504960ad42e287890f2a001c0c84095807e1df42b8879703521d6404a80d50f1e00fc3be80570ae21e5c0d487590f1203d40c8ca6d0f0503d61ba80070f2a174c4c3830f0f15015e01f877d0ae21e5c0d4875904560f7a01fc0d500ae017401f877a80af035402e877b01ea1e5402b879681eb035407a87830f1e001c080caad0f1103d627080f481ab137406a824901eb0d943cb40e585ba0eba06ac77d03d20002064c1c10f6d02f613680008017257c005870e81671dc4001887481271d9c0018848811b07dc06a8a2c80d712bc28289ea8063291405e84ae800300044198b21065600064d08031000200bc120858300d6096c54f406b836e02ec5788001005e09042c28aa50b06023401888c9151201ac1b080c9021e0abc04984e5148a291c047856d108e02cc224846d0d920b0407281ae80d7136c54f4031806206dc5788aa5005e0abc049808d00d5038608089790821024e20a841f1262211a018c001005e090457881b71342071c3348119154a02ec120858506c226842c1823b0126211c36980308127268c04c408d805e06d44d0406b805e090400081a109da00bc1208b6d15e22a944c486ad0c1200bc4bf810f11922682017caf1154a0a9c3be8af1154a0a9c5788aa50047000c007cb210eb100065788001048e09040118af100020904122800f07de205a007c0010482000c09e400195e2003c5ba809301ea000416f802e80032bc400780010f921f92000c00f15361784578808d16ea06dc100870303e6291c03580e10de601fc36a82bb0001038609f8a9f083e14440c8860701c1064620f89bf0511024e5ba800f15e2176c01782df00462bc400187c8805f1f643f280030eb9008e0e18768801f008c007883316760caa011c00f012e024c3ac400f837600bc035895f0cd2075400181bb005e025c3be8023036e07540dd802f012e01ac05d85db0bc218fc0c8878b001e211c003885083230e2c42380318b220642007c30b042a0f741508587001e211c17d841f0a22297c36e8a0915dd008e10a81bb005e075454f806b02ce19a4109802300d600c40db8097017615ac25681cb095e15f406f8505017a003c42385910da62bd20eacaf1037600bc04b878883772bc40458789011606ec2ed8796813b20442f0884e805f02ec578809d015e00bc15341cf85d2263a0e5c4db12dd072619b88ad002107063f8877110fe2adc42741b7836e26840e08245048e15c40f78020836f072455281b7052d07260e481b700061df40db82a68393070412381b703870a9c3ac41c1934208ac2c28291045a06dc0decaa5054e1d640ddc0030ef906de4d0822b04820fb446441ad8b3206b2033c56901062c5c033418f831e2b7a0dac33f15bd06be0e78ade835b2aec56f41a7860a2b7a0d2c1ad03f9002e0d6800a80b3016456f419f96b62b7a0b3c6fb15bd007600e8ade82bb14f456f415b835a272a0acc91f15bd013e0278ade829f069c56f4147835a14d20a0c52515bd046e2918ade822306b429940fd8a562b7a065c1b715bd031e0de8ade817b14a456f406b82b22b7a01dc14f15bd00e60b48ad3044207e405e81bb0bdd00960b485790dea193c56987010c92182436d86af003200ec063818900d6070c01c8025150a088434c80bc818f05a45698147028217bc33f80c71132088c25d80a905fd031e0a0816915a6051c2f781cb017a0f9411040bd8396199433f80030aba07dc25d82ff13de03f4143403b808205cc1f387a3028e2a140f181d70be600ec1d540b984ae0b6c19782690cf20e3a053c1d5041502662eb85bf05520862047c3eb15bd01b60d28ade805b06d456f40298af607dc00c82150dea1bfc32786cd01961cf44b2896304ee0a14016807b017602e40368029014e02f404787950b22026205ec68d00f500a6014807a8173266403dc9a10dea00b40fb864f12ca0a1410a89630e7a032c00c807b0ec201b405c820f0ee102e637f86cd0b2225443b48099883e) (ReplayFast.packedGroup 6 0xc09585770dee232c28881a906be1d7c04980bf024e0122065c0cb119624ac458851d13ee103c0cb810b0b620ba40a2858f07b102fe10180be827b04f455241cb80421ed20e4cb75025500e65ba850100721d6a095c12b0ee100460228010838f232c00e85b68387000c000876e8097268c056804a8283035c0a040bf80da02fc01a401d919624ac53085b102160b9c2c78591003906fe0798120837703b408f41b981da048a0dbc44f1346012e02585be836b0354091406d840601b20c9c02705890626101806d017e00d409282c482cb035408f414f824a0afa06dc19301b600d20a1c277078227c4224814e820705fc09282c88203049401a40bf81aa040405f406d81aa040c03640bf81b6098a051c56b14220814379403d84ca02fc01e80a30bee05940a181888357025409141a98a22270a0d3c04103fd069608280d7011606e20cac10d0856051c08280d7032a066c14f40ab81ce02aa036c06d04c106861a28052833702540944191812a0f6a0c7c1f702e106363db80190fe1060e01382c882ff03e407a803482fb0114067417983922052042c085111d059e17083cc82c30e6419c8095079105660278004829f14e408e4087810e15ba0a0c133020a04a40dc8095053d0126024831b009e01e2053c129014e048a075c437070900160758004824f049c002413b85b20012027c04f000904960928004826b10e400240db81b60012096c5d1134104a62e489a0824717344d0411f8b96268208ec5cf1341046612b89a0821f08ac4d0410584ba2682081c2a31341040615289a081f30a744d040f585362682079c267134103b614989a081cf0a644d040e58bae2682070c5db134103662d089a081af167c4d040d58b462682069c0030c7503365998b7c8197108c0bc4053859a0f82021c2b300a5005e00b8042805b00ec01640c3821a06aa060c001124d02c62cc80b081330d0404c40b984020c5205ac07504a502ce05482168163148459540af85f22682056c28f134102ae11782c08133113c4ff4087810e098a04bc0af0009025616d89a0811b047c002408b839a140a042c26d0cd1020e07284ac80ff0d24002407b885e0012038c15912ea00b2037c2f50275017e059882080bb122c28684a280b71e7c00187aa80970a54002404786820b5457d403980721e7a010c047048e0082023c001008e07a43cf40479342176c08c8004808b025c002403f81160012010c57104821e7c01089a08073000c57140338a2e26b2018c3110185009e0948004804728541c3400b82460b12004c51d15b500160808797008e00143ca803f0f2615dc37b88cb00461dec2c880310b621054013806f0eb2095c380860900120e94005805d0eea015408783ed12fe08bc3c18779017207dc09c878a801f04b4055400b801e002c524877900461dec0138257007e1e4c2bb87010c1200241d280bb0066015404a82c8806702ec12b810f02460fb415c826701f20302018c0050f2a00fc3c985770dee232c2c88a5100161bfc34488b10dea193c004877f0e32141428885090f1e04345248a4500be0a0c25780ed0ef21dd43c182dd0eb2189c39e8041075a0f341bc8312804f00143ca803f0f2615dc37b88cb0b22294400586ff0d1222c437a864f0012047428285110a121e3c0868a49148a017c14184af01da1de43ba878305ba1d64313873d00820eb41bb85e68047002c01f87930aee1bdc0028795040606fc0368023083e009c523878f0a22297a013c03f0f2600143ca841f0aee1bdc46588b10012084405a81e114be1e3c08689848047095c09189de803715dc08186f6801700fc3c985770dee1e5c0f4877d000a1e5446581fb0ef6146414981a508f2095a002c00900461de400d800b000a1df400181350eb1002e00480230ef2006c1d280270efa1094005402780461de400d80030eb2066c3cb400b851a08bc0c780b10015008e011803f0f2615dc37b892b11621bd4327801b0b3a16ac00483a50406009c28780cd103600e420a836b0b5a101c202840b0f0609dc4ec83a90f16157c13488b2804f035402340238f1e002400d859d004608cc086803111d6069c1aa83b08047079400d82510eea011400d877d0eea1674128823d16be0364417401b80461df43bd801b0f2d001608689a30e060f8c04180048037165c2eb89550b7e206c28280090bae165c11c85ab007e1e4c00d8341010a100c27a82b702820bbc3c7805d07021de413b829d0eea1e2c0fb803302e215dc3c18759047e009a00dc4150012175c2cb8239074a00fc3c9877f0e320dac1fc80ad080a102403481f504ee1de40fb801b0aee1bd437b86ff0c9e24ac366821d0e7a023407383b703060f143c7401b80121dd402e8255047a006a004c009008f008c3be40458006090a01cc7950a1e16f440d8341010a100c08240278dee22c437a86af008e00d200ec2710cc60efa004c0090f2a007428c803f0f261e5c04c8009158e1e5200ec01d0eb2009c01f87930f2e02640048795083e15d437b88b1119617c428285110f1e291c522856b01d9007601f87930f2e026400487950efe1c6400e8779008a1dd42b986f70096292401c404b807e1e4c3cb809900121e5400e8045004e1de414c8519007e1e4c2b986f71196047456d858b02fa1dea00ec03f0f261e5c04c80090f2a107c2bb86f701ae)))) (q (q (ReplayFast.packedGroup 6 0x434145413181660314140408f81ca023a051c2310261001e051800682af0654003406f80de001a058c0b1000d020e041800682ab0674003406b80d6001a033c067000d054e5228006811f023c003414f948e001a098c131000d010e02180068187030c00340d181a2001a0a6c403000d052e180800682931064003401f803e001a074c0e9000d05161c1800682730954003407d80fa001a086c10d000d04d60d1800682670894003412f84fe001a092c27d000d047e12d800682370c24003405980b2001a08bc19f000d044e289800682232cd4003410b965a001a081ca95000d040654b800681fb055c00340fb93ae001a07bc15d000d034e4c28006819b267400340cb8236001a062c521000d030625680068173057c00340b781fa001a059c527000d027e2558006813b12bc003408d892e001a03bc4dd000d01ce0aa800680e30bc4003406189be001a028c4db000d013e22480b280730c0c30f8681022e1b0405b4035811a04940308051006900ce04e884c8017158c20b40078016013c54f8033005e001c157857b0dee144404b841f0071013e00380c0807b0364027403b847a28aa01cc92b16de071a016c03b047a231416480ed02fe06bc0398077005a13e40384033908e00bc003800b153e027c019803901ca268c2df84150b7a141440d81ad015604d4049807b154a1ffc3f188ad066e07dc2bb836905961bd438086f70dfe193c3048649116224ac1ca86cd0e7a189c4fb85ad0faa00f438d81390d86045c1bd80b68073001c01789a301ca206c2df81ad007201ec11f8b0c8067268c01780e5000e0004019409f800e00bc4d180e501b6034a02ec133020a06ca029c27702d605fa01cc0e5019900ce0d68b0f0b7d00c64d1811e80570384072888e802f090411d8582800f07940058a9f018a00e400387b70a3a00aa003c02f000e00c454f8039018a002c28a8b751536005c563810b0aee1bdc37e892b119619045b781d900a600cc1ba816d0aa603dc0ee842103620174196405395e21cea00bc77116a215dc37b8515002e0d7c427403181ce02e200bc30b108215dc38086f70c1222c4495801703d605140a68030807303ec01740338af61bdc065851d1196076401c814d03620cf4549803300a500e62bd86f70196147437e864103d6232c0ec892b03a6017404f803902a60f0c089816d076d00e62bd86f71256065c234809e806f03b406a8039058a023408040178a2a07ac4f484a3039e1234018400981aa06ea003ca9f020605240058103153e00bc5ba80c50a2a211c4cf8009027e05140a681eb000e005c015cac715c5005e5638a9b15e200dc4004007953e002c08585750dee24ac5b784890dea1b6c01586ff0d9a232c38086090c9e001c00b8ae282172b1c4a940cb883e032a081c02f03ca03ee0e580db01c2249a06dc23d019b040c16040c5934600bc072881b0b7a044405dc03f02f900de07680d5046e05d4103814f01b5005e54f84890942002c2b8802f055e11341e880070176044c09b8017006e0c2c18680fb151a281a05dc3d5019a0eda00bc0bb018a108400b40078912001c085412781da0b0208fc1350b7d00c60ed83a10061042e22683d10063074401840ff81522a0207bc3750a22076437c8a610216045c089816681a716f457485be802300fc00840bb83b211cc08581a114c1027e2bd86f71196076449587010c12065c25384a30842122c1da82ea807303cc08f400b807206dc0054069830a0562005c00b0072013608c823d0305003e0f287b6801700e408c80ab001e013405d87b7153e00e408c87f101a601a408e8539031a03cc0054069908209dc076817f101201a40fb857902e21bd437b887f0c9e22c449582e5043e052c0e7809f02c221d2069c7f10232112404a887f015215e437a864f0d5e225c13b81928177003c0268039023202ec07b80d301561e6a069ca9f0072046407f851d0ae61bdc46583f701a61e7207fc449012a1eb42098ae281ef079405dc00f009a02ec01c80f7153e00e407f8511023209dc07680e702fe1e743cd81f702e21eb45788aa506da1e94197839081ff046422480950f5a15cc37a864f0d5e064c13b80e713b61e6a05dc0bb01ee00e205dc04d001e02ec4558a9f0a2224ac5b7803902fe04bc07682af15e22a9402a8415038d007608c80aa801f0724007804d0072007407bc02702320b1200ec039153e14740768b7515b61d7a007c039003a003c09540e381ae041408f400f8232003a00ec04d007204641578a9f15e200742188182803b01b408c8aa5004e0abc0c1823f0ec61d7c2c885750a22257402a86f7082a0072036c11901da01b400540d381aa06e205fc119048208b2026c04d004300840f287b480430794010404d95e200e408c804d000202ac3f7404d809200e408c8001154a024c33481f7017e013403cc095004e0464197839106b20d340bf82b100fe048c027c0d7101d013600087b5153e223c024803902322a94049866903ee02fc04a874d107a009c42680d3058a00e408c8093154a009c54f827701f205fc0278183009a056401f821101c60ccc063404d80d202ec20a832501ee01e4328804d002a0b92069c359069a0dbc20a80fe817f1ed401c887d004e04644f080d31361024e07681888093000458d403995e228cc0f48a33153e00e45ba8aa50386) (ReplayFast.packedGroup 6 0x2407280170062036c3d54009908e001654d80030ae2002c0168181003215d40b48029012214e437a87010dfe18243248689000a046400f800f0012000c08c8539008205cc09f854f00960c4c40182dd0336158c060401f8232002c3b387fb01da03540da819b00890016001802d001615c40c080910052037c00281e502a600dc214806706e628f400f403782a6069c16e80130181001601681e5000900b600185710016037c02781190aea1bd437b88cb008601440e28153005a1d6c048803700b21eb40c88095014e158c0894051809e0abc02884310eb61d7c039895e80a304642ba86f71196010c37a86af00a2036c3ce4051800604640aa80ed01aa06d40d5844901fe1eb2021c00b0f4a010c0fd802c809f00ec01a803b007e042c4af8a56809703b44ee8186808b013c425403780061abc17e818f0152050a01ac5910069008e001800b111e008c064403380160abc4278033006e02640a687128087002c3d281550ff500e649381cb142a03ea01ac00b007e042c1098af1008a02ec2b58135154a1ad4031811501e201dc035880e800b002c578800510910076001884f156621fa007c0030af20bf437a80a50c9e1b6c1ce821d014209dc2ad816f0239002e00e8b75001e027c00789a301ca16fc20a800b154a15cc37b88b10d36005e00180e5029a268c40d80ab0b7e16f404780db00f61f8c3d480d1161a22b400b400b8006003c072814d1346206c05585bf011e002c4b4842d0f5200a43ff820301aa03b4130815b02c9007e001875f04061d6c3ae801901aa03b429c8263020e04b2005c00b00e60522007c00f003b014412080e10b05006e02286de801f2dd400d8927108e007400781e5003d0026004875e803f003c57885750dee232c4588013007e054c013806d154a00d420a813b00fe007c44680390801007e00180290ffe032c04e806f0229003e01e801f001e1eda01ec12f0e05003e0078af11536146400f875b0f562b6c3ce811901da06d4224809508261eb2007c00f145500e606985b0806b04640138069018e0d4c18e83190181006e04b89270036211a00fc06100e603f4066856b0181006e20f80050a322b1200bc3690049004e01f80450211003e03080fd047a03da002c03f02a60114084810280072bc45ba81bd000600141208144800b003c0018571000a015c0e5400f8006003c0878042801f2dd400180010026003c0f48a32801f000c08f8af1021a090409a803f00e602e4007401380062bc42b8801314662a9402f801703de072a00bc003000209bc28c841f0b6e1c34353811f021a01cc04140138006030c08f810d0482005c2c3803f019e0b5c0094007811220aa002cb75000d000e5ba800315e2001c00d85010009006e117803501ce0afa003c20102ee028c11881251435001602d875a80072bc4003801b10e6001405680370116015440f80030ede007c01c8101101e01f402e4039815a00dc4d18341015e048c09482ab01e60d9c0908352803f001c00280ad1346006c19480870095001600d8af110e600e45ba801b0ede001c08d8119021a01d403880050276203c0a080e301ea05ea002c007003e009c08c8af1007a02541fa834b016a0614002403d821a001c03a80270232006c1a980b1016a00f40028351069e0204088809c80e3043400380750036007c334802702361fbc08c888f15e221cc0998079013621f404280dd04ee038c161880f00e208440604075804e046406c80af00fe048c1a9817f00ea00140c1820d072502c60038119003604a40918353020a05fc191880e8117113c4d18099009704042de401b800e012c00d405d815a03140a0826b00b9021e05689a3068202bc1a681bf02510176082805d039a02c202ac3fd0406143c1a08130806f268c05983f2803f0464578810d01aa080c07681ab010d006e4238b75000e006c00f80111465007e08c857b0dee232c00f81fb006e07943ce401f823215ec37b88cb011601b40138af1003e28ac02a841500fe04ec2d885910ffd026e07480b7026604340a980c100b2030c0ac811501360364077401b821a04e403980c10036001c08d807d0272043403980c106ae04dc05d8146826f01f409c810d00e603041ab805902f20364077804501e1046e03e8139021a01cc0608357023208f401681570412046c0a3412f807e042a08dc17f01c5022e086810501ae032c04540c7804e04641a68069804e0464034817f0325022e0458140813f268c07285bf01130534587403982a2207a017c0c1013e0b7428282ec800f249c003802e803702240a58114800f001c4d1808f01ca046c2df814d103601ec0f287a8801f0b5c145400782362a6c003812f0072006c0074039825e15cc38086ff0c121a24366815f164a1edc4278771107e00e200fc15315e2141400f80c6825f2bc43d58849164e15ec3b487010dfe010430486890d9a230c01c4007821a04cc06180970aee1bd4357800700360a2c09786f305f621fc223808901521dc2003c5770dee22c4099810d02a603a4060850505ba04dc003815d01b215bc1c48198826f107c4e889ea81fb08f4066820501fa045201cc375008220a409b81df0071046e09c823d019a01cc10280fd022a046a03ec07300f9057e0868153020504c64d18130818b043406281a482830504099805c82bb02dc065885482b3)) (q (ReplayFast.packedGroup 4 0x9c004824101d602fc01f812705862a943348277017a0cac06e801a8013000c00080050072046406d800b01be1dbc4268ab710fa064404881e50016054c0098075022d00060048000800f0014015800680030004002800d004100060028001011e223a006c005005603ec003c007111d00260068af1154a107c004800f06ea07940018181000a002c00081530092024c0098091008219a42c8802e801f0024002800b00ae2132006c0030012060400580e101222bc40f2800b02a6004c0894009800a072c01d8155006a19a2002cb75000a00243f889a301ca16fc0a6881b00f61f8a004c009036e000c005800d030215c400280090256024400c85390232037c3a88841038206440cd8aa50ac603640128153022d00360048119001a268c0a6881b013201343d4400d80060014004800d0256002c08c80df10821edc0398155101207dc0078191012a15ec37a864f002e00740d580a700a6023419a84f5002a0bdc04e401d8006002c06f856501ae0f3c1058065143d005e00180950232002c06f819b023a159407c8a1f079d003e00181551012002c43f82fd01520e7c0b1818f04ee003c29c801d134d003e11e80730232047422483c10d6e062c163860911b50036005804d0f4900260028009108e07940474009801615ec37f8689001a) (q (ReplayFast.packedGroup 1 0x4100822f029e079401e400196ea2a6c0018005055e000408c80090256003400380330396008c12080eb156e268c2df814d008d00260008119055e) (ReplayFast.packedGroup 0 0x2dd40088af1027a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h56 h58 h59 h63 h64 h74 h81 h90 h94 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u88 := (R u24 Z1182 24)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 (R u90 Z1265 90) 121),(R u37 Z2291 37),Z3331⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4146 u63 63),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1559,Z2485,Z3645⟩,⟨(R u71 Z739 71),Z1788,(R u101 Z2746 101),Z3864⟩,⟨Z970,Z2052,(R (R Z3099 u122 122) u123 123),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4077,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R (R Z1365 u28 28) u59 59),Z2343,Z3408⟩,⟨Z494,Z1592,(R (R Z2562 u52 52) u58 58),Z3706⟩,⟨Z791,Z1866,Z2784,Z3901⟩,⟨(R Z1044 u5 5),(R u121 Z2109 121),(R u121 Z3143 121),Z3985⟩⟩,⟨⟨⟨Z161,Z4099,Z161,Z161⟩,(R u90 Z1433 90),Z2378,Z3479⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R (R Z1654 u88 88) u94 94),Z2630,Z3753⟩,⟨Z865,(R u101 (R Z1904 u69 69) 101),(R Z2832 u63 63),Z3924⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z2195 u44 44) u59 59),(R (R Z3209 u94 94) u122 122),Z4003⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4127,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1495 u94 94),Z2430,Z3603⟩,⟨(R Z647 u69 69),Z1724,Z2693,Z3801⟩,⟨(R Z913 u81 81),(R u37 (R u7 Z1971 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3945⟩,⟨(R u56 (R u24 Z1191 24) 56),Z2260,Z3303,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4063,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3339⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4152 u63 63),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R Z1578 u63 63),(R u57 Z2490 57),Z3656⟩,⟨(R u71 Z748 71),Z1814,(R u56 Z2755 56),Z3874⟩,⟨(R (R Z994 u28 28) u52 52),Z2064,(R Z3104 u122 122),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1391 u123 123),Z2358,Z3432⟩,⟨Z503,Z1598,(R Z2588 u122 122),Z3712⟩,⟨Z800,(R u37 Z1880 37),Z2797,Z3907⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R (R Z2140 u10 10) u44 44) u58 58),Z3155,Z3989⟩⟩,⟨⟨⟨Z186,Z4105,Z186,Z186⟩,Z1438,Z2382,Z3515⟩,⟨(R u74 Z573 74),(R (R Z1658 u88 88) u94 94),(R Z2644 u123 123),Z3759⟩,⟨Z877,(R u37 Z1910 37),(R Z2856 u120 120),Z3928⟩,⟨(R u7 Z1148 7),(R Z2219 u123 123),(R Z3258 u123 123),Z4008⟩⟩,⟨⟨⟨Z334,(R Z4131 u63 63),Z334,Z334⟩,Z1502,Z2450,Z3611⟩,⟨(R u74 Z691 74),Z1732,Z2700,Z3827⟩,⟨Z926,(R u101 (R u71 Z1997 71) 101),(R u121 Z2942 121),Z3951⟩,⟨(R u56 (R u24 Z1197 24) 56),Z2266,(R Z3315 u120 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 (R u74 Z1328 74) 90),(R u101 Z2322 101),Z3353⟩,⟨⟨(R u74 Z479 74),(R Z4166 u63 63),(R u74 Z479 74),(R u74 Z479 74)⟩,Z1582,(R u57 Z2503 57),Z3665⟩,⟨Z764,(R (R Z1843 u44 44) u52 52),(R u56 Z2764 56),Z3878⟩,⟨Z1020,(R u57 Z2076 57),(R u57 Z3112 57),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4087,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u90 Z1422 90),Z2369,Z3437⟩,⟨Z525,(R u24 Z1608 24),(R Z2593 u122 122),Z3718⟩,⟨Z806,(R u101 Z1890 101),(R Z2801 u120 120),Z3913⟩,⟨(R u24 Z1087 24),(R u74 Z2152 74),(R (R Z3179 u58 58) u64 64),Z3993⟩⟩,⟨⟨⟨Z290,(R Z4113 u63 63),Z290,Z290⟩,Z1447,(R Z2406 u63 63),Z3574⟩,⟨Z597,(R u37 (R u1 Z1677 1) 37),Z2676,Z3775⟩,⟨Z902,(R u101 Z1934 101),(R u56 (R u24 Z2875 24) 56),Z3935⟩,⟨(R u71 Z1171 71),Z2250,(R Z3263 u123 123),Z4014⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4135,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1521 u14 14) u26 26),(R (R Z2460 u44 44) u64 64),Z3616⟩,⟨(R u7 Z713 7),Z1750,(R u37 Z2719 37),Z3841⟩,⟨Z940,(R u56 Z2023 56),Z3052,Z3958⟩,⟨(R u56 (R u24 Z1201 24) 56),Z2271,Z3320,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4071,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1355,Z2332,Z3385⟩,⟨(R u90 (R u74 Z485 74) 90),Z1586,(R u121 Z2525 121),Z3689⟩,⟨Z777,Z1855,(R u56 Z2768 56),(R Z3897 u14 14)⟩,⟨Z1028,(R u121 Z2093 121),(R u121 Z3136 121),Z3980⟩⟩,⟨⟨⟨Z155,Z4092,Z155,Z155⟩,Z1428,Z2374,Z3449⟩,⟨Z541,Z1638,(R (R Z2616 u52 52) u59 59),Z3739⟩,⟨(R u1 Z823 1),(R u101 Z1896 101),Z2806,Z3920⟩,⟨(R (R Z1126 u88 88) u94 94),Z2188,Z3192,(R Z3998 u63 63)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4118,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1472,Z2414,Z3589⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 (R u65 Z1703 65) 101),Z2683,Z3782⟩,⟨(R u90 Z907 90),(R u101 Z1938 101),(R u57 Z2925 57),(R Z3939 u14 14)⟩,⟨(R u24 Z1184 24),Z2255,Z3296,Z4035⟩⟩,⟨⟨⟨(R Z386 u88 88),Z4140,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1554,Z2473,Z3632⟩,⟨(R u7 Z722 7),Z1763,(R u101 Z2736 101),Z3860⟩,⟨Z961,(R u56 Z2030 56),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3963 u14 14)⟩,⟨(R u57 Z1250 57),Z2276,Z3324,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4057,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 (R u90 Z1268 90) 121),Z2299,Z3333⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4147,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1564,Z2486,Z3651⟩,⟨(R u71 Z742 71),Z1791,Z2748,Z3866⟩,⟨(R u24 Z971 24),Z2055,(R (R Z3100 u122 122) u123 123),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4078 u63 63),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z1366 u28 28) u59 59),Z2346,Z3425⟩,⟨Z496,Z1594,(R (R Z2563 u52 52) u58 58),Z3707⟩,⟨Z794,Z1867,Z2786,Z3902⟩,⟨(R Z1046 u5 5),Z2112,(R u121 Z3144 121),Z3986⟩⟩,⟨⟨⟨Z164,Z4100,Z164,Z164⟩,(R u90 Z1434 90),Z2379,Z3501⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),(R Z1655 u94 94),Z2633,Z3754⟩,⟨Z868,Z1905,Z2843,Z3925⟩,⟨(R u24 (R u7 Z1139 7) 24),Z2203,(R (R Z3210 u94 94) u122 122),Z4004⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4128,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1496 u94 94),Z2432,Z3604⟩,⟨(R Z651 u69 69),Z1726,(R Z2694 u120 120),Z3820⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),Z3946⟩,⟨(R u24 Z1194 24),Z2261,Z3306,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4064 u63 63),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1280 121),(R u101 Z2311 101),Z3341⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4156,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R Z1579 u63 63),(R u57 Z2493 57),Z3658⟩,⟨(R u71 Z749 71),Z1818,Z2758,Z3875⟩,⟨(R Z1017 u88 88),(R u57 Z2067 57),Z3105,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4084,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1392 u123 123),Z2359,Z3433⟩,⟨Z509,Z1600,(R Z2589 u122 122),Z3713⟩,⟨Z802,(R u37 Z1885 37),Z2798,Z3908⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3158,Z3990⟩⟩,⟨⟨⟨Z189,Z4106,Z189,Z189⟩,Z1439,Z2383,Z3522⟩,⟨Z581,Z1659,(R Z2645 u123 123),Z3760⟩,⟨Z880,(R u37 Z1911 37),(R u56 Z2862 56),Z3930⟩,⟨(R u7 Z1149 7),(R Z2220 u123 123),(R Z3259 u123 123),Z4009⟩⟩,⟨⟨⟨(R u24 (R u7 Z340 7) 24),Z4132,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,Z1504,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R Z702 u94 94),Z1734,(R u37 Z2710 37),Z3829⟩,⟨Z932,(R u101 (R u71 Z1999 71) 101),(R u121 Z2943 121),Z3952⟩,⟨(R u56 (R u24 Z1198 24) 56),Z2267,Z3317,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4068,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),Z2325,Z3359⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z4167 u63 63),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1583,(R u57 Z2506 57),Z3666⟩,⟨Z765,(R (R Z1844 u44 44) u52 52),(R u56 Z2765 56),Z3881⟩,⟨(R Z1021 u88 88),(R u57 Z2080 57),(R u57 Z3123 57),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4088,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z1423 90),Z2370,Z3439⟩,⟨Z535,(R u24 Z1614 24),Z2594,Z3721⟩,⟨Z808,(R u101 Z1891 101),(R Z2802 u120 120),Z3914⟩,⟨Z1109,(R u74 Z2156 74),(R (R Z3180 u58 58) u64 64),Z3994⟩⟩,⟨⟨⟨Z293,Z4114,Z293,Z293⟩,Z1469,(R Z2407 u63 63),Z3577⟩,⟨Z599,(R u37 (R u1 Z1678 1) 37),Z2677,Z3776⟩,⟨(R u90 Z904 90),(R u101 Z1935 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3936⟩,⟨(R u71 Z1174 71),Z2251,Z3291,Z4015⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4137,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1525 u14 14) u26 26),(R (R Z2461 u44 44) u64 64),Z3618⟩,⟨(R u7 Z714 7),Z1752,Z2722,Z3854⟩,⟨Z943,(R u56 Z2025 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3959 u63 63)⟩,⟨(R u56 (R u24 Z1202 24) 56),Z2272,Z3321,(R Z4049 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4072,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1358,Z2335,Z3386⟩,⟨(R u90 (R u74 Z486 74) 90),Z1588,(R Z2537 u81 81),Z3690⟩,⟨(R Z779 u14 14),Z1858,Z2770,(R Z3898 u14 14)⟩,⟨Z1032,(R u121 Z2096 121),(R u121 Z3137 121),Z3982⟩⟩,⟨⟨⟨Z156,Z4094,Z156,Z156⟩,Z1429,Z2375,Z3469⟩,⟨Z546,Z1642,(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨(R u1 Z825 1),(R u101 Z1898 101),(R u56 Z2807 56),Z3921⟩,⟨(R Z1127 u94 94),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122),Z4000⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4120,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1473,Z2418,Z3591⟩,⟨Z628,(R u101 (R u65 Z1704 65) 101),Z2687,Z3784⟩,⟨(R u90 Z908 90),(R u101 Z1939 101),(R u57 Z2926 57),Z3940⟩,⟨(R u56 (R u24 Z1186 24) 56),Z2256,Z3297,Z4036⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4141,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1555,Z2474,Z3633⟩,⟨(R u7 Z723 7),Z1765,(R u101 Z2738 101),Z3861⟩,⟨(R Z964 u81 81),(R u56 Z2031 56),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3964 u14 14)⟩,⟨(R u57 Z1251 57),(R u37 Z2278 37),Z3325,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4058,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2304 101),Z3335⟩,⟨⟨(R u65 Z424 65),Z4150,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1565,Z2487,Z3653⟩,⟨(R u71 Z745 71),Z1799,Z2753,Z3868⟩,⟨(R u24 Z976 24),(R Z2060 u120 120),(R (R Z3101 u122 122) u123 123),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,(R Z1389 u123 123),(R Z2353 u14 14),Z3427⟩,⟨Z497,Z1595,(R (R Z2565 u52 52) u58 58),Z3708⟩,⟨Z798,Z1868,Z2788,Z3905⟩,⟨Z1051,Z2117,(R u121 Z3149 121),Z3987⟩⟩,⟨⟨⟨Z179,(R Z4101 u63 63),Z179,Z179⟩,(R u90 Z1435 90),Z2380,Z3505⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1656 u88 88) u94 94),(R Z2641 u123 123),Z3756⟩,⟨Z871,(R u37 Z1906 37),Z2850,Z3926⟩,⟨(R u7 Z1141 7),Z2205,Z3246,Z4005⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4129,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1497 u94 94),Z2435,Z3608⟩,⟨(R u74 Z679 74),Z1727,(R Z2696 u120 120),Z3823⟩,⟨Z919,(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),Z3947⟩,⟨(R u56 (R u24 Z1195 24) 56),Z2263,Z3309,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4065,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u90 (R u74 Z1317 74) 90),(R u101 Z2317 101),Z3351⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4157 u63 63),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1580,(R u57 Z2497 57),Z3661⟩,⟨(R u71 Z751 71),Z1822,Z2760,Z3876⟩,⟨(R Z1018 u88 88),(R u57 Z2070 57),(R u57 Z3110 57),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4085,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1393 u123 123),Z2361,Z3434⟩,⟨Z512,Z1605,(R Z2591 u122 122),Z3715⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),Z2799,Z3910⟩,⟨Z1076,(R (R Z2142 u10 10) u58 58),Z3166,Z3991⟩⟩,⟨⟨⟨Z191,Z4111,Z191,Z191⟩,Z1440,Z2389,Z3524⟩,⟨(R u74 Z583 74),(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123),Z3762⟩,⟨Z883,(R u37 Z1913 37),(R u56 (R u24 Z2863 24) 56),Z3933⟩,⟨(R u71 Z1167 71),(R Z2221 u123 123),(R Z3260 u123 123),Z4010⟩⟩,⟨⟨⟨(R u24 (R u7 Z342 7) 24),Z4133,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,Z1509,(R (R Z2458 u44 44) u64 64),Z3614⟩,⟨(R u7 Z707 7),Z1735,(R u37 Z2712 37),Z3830⟩,⟨Z935,(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),Z3954⟩,⟨(R u24 Z1199 24),Z2268,Z3318,Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4069,Z35,Z35⟩,Z1341,Z2329,Z3382⟩,⟨(R u90 (R u74 Z482 74) 90),Z1584,(R u121 Z2516 121),Z3668⟩,⟨Z775,Z1852,(R u56 Z2766 56),Z3895⟩,⟨(R Z1022 u88 88),(R u57 Z2083 57),(R u57 Z3124 57),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4090,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u90 Z1424 90),Z2371,Z3443⟩,⟨Z538,(R u24 Z1620 24),Z2613,Z3722⟩,⟨(R u1 Z817 1),(R u101 Z1892 101),(R Z2803 u120 120),Z3916⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z2164 u122 122),(R (R Z3181 u58 58) u64 64),Z3996⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4115,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1470,(R Z2408 u63 63),Z3578⟩,⟨Z618,(R u101 (R u65 Z1692 65) 101),Z2681,Z3778⟩,⟨(R u90 Z905 90),(R u101 Z1936 101),(R u57 Z2923 57),(R Z3937 u63 63)⟩,⟨(R u71 Z1175 71),Z2252,Z3293,(R Z4016 u63 63)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4138,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1526 u14 14) u26 26),Z2462,Z3619⟩,⟨(R u7 Z716 7),Z1754,(R u101 Z2729 101),Z3858⟩,⟨Z948,(R u56 Z2028 56),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z3960 u14 14)⟩,⟨Z1235,Z2273,Z3322,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4073,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R Z1363 u28 28) u59 59),Z2340,Z3388⟩,⟨(R u74 Z488 74),Z1589,Z2541,Z3696⟩,⟨(R Z782 u14 14),Z1861,Z2771,Z3899⟩,⟨Z1038,(R u121 Z2102 121),(R u121 Z3138 121),Z3983⟩⟩,⟨⟨⟨Z158,Z4097,Z158,Z158⟩,(R u90 Z1431 90),Z2376,Z3470⟩,⟨Z551,Z1651,(R (R Z2619 u52 52) u59 59),Z3750⟩,⟨Z833,(R u101 Z1899 101),(R u56 Z2810 56),Z3922⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z2193 u44 44) u59 59),(R (R Z3206 u94 94) u122 122),Z4001⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4122,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1487,Z2420,Z3598⟩,⟨Z631,Z1712,Z2688,Z3786⟩,⟨Z909,(R u101 Z1941 101),(R u57 Z2927 57),Z3943⟩,⟨(R u24 Z1187 24),Z2257,Z3300,Z4037⟩⟩,⟨⟨⟨(R Z410 u10 10),Z4144,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1556,Z2482,Z3635⟩,⟨(R u7 Z725 7),Z1773,(R u101 Z2740 101),Z3862⟩,⟨(R Z966 u81 81),Z2033,Z3095,(R Z3965 u14 14)⟩,⟨(R u57 Z1253 57),(R u37 Z2285 37),Z3327,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4059,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3337⟩,⟨⟨(R u65 Z431 65),Z4151,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1577 u63 63),Z2488,Z3654⟩,⟨(R u71 Z746 71),Z1813,(R u56 Z2754 56),Z3873⟩,⟨(R u24 Z982 24),(R Z2061 u120 120),(R (R Z3102 u122 122) u123 123),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4080,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1390 u123 123),Z2356,Z3430⟩,⟨Z499,Z1597,(R (R Z2567 u52 52) u58 58),Z3710⟩,⟨Z799,Z1869,Z2796,Z3906⟩,⟨Z1058,(R (R Z2138 u44 44) u58 58),(R u121 Z3150 121),Z3988⟩⟩,⟨⟨⟨Z185,(R Z4102 u63 63),Z185,Z185⟩,(R u90 Z1436 90),Z2381,Z3512⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z1657 u88 88),(R Z2642 u123 123),Z3757⟩,⟨Z876,(R u37 Z1907 37),(R Z2855 u120 120),Z3927⟩,⟨(R u7 Z1146 7),(R Z2217 u123 123),Z3247,Z4006⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4130 u63 63),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1498 u94 94),Z2439,Z3610⟩,⟨(R u74 Z685 74),Z1729,(R Z2698 u120 120),Z3824⟩,⟨Z922,(R u101 (R u71 Z1988 71) 101),(R u121 Z2941 121),Z3948⟩,⟨(R u24 Z1196 24),Z2265,(R Z3311 u120 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4066,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u90 (R u74 Z1322 74) 90),(R u101 Z2320 101),Z3352⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4165,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1581,(R u57 Z2499 57),Z3663⟩,⟨Z758,(R (R Z1839 u44 44) u52 52),Z2762,Z3877⟩,⟨(R Z1019 u88 88),(R u57 Z2074 57),(R u57 Z3111 57),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4086,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u90 Z1421 90),Z2365,Z3436⟩,⟨Z519,Z1606,(R Z2592 u122 122),Z3716⟩,⟨Z804,(R u101 Z1889 101),(R Z2800 u120 120),Z3912⟩,⟨(R u24 Z1080 24),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3178,Z3992⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,Z1445,Z2404,Z3572⟩,⟨(R u74 Z584 74),(R u37 (R u1 Z1672 1) 37),Z2675,Z3763⟩,⟨(R u90 Z901 90),(R u101 Z1932 101),(R u56 (R u24 Z2869 24) 56),Z3934⟩,⟨(R u71 Z1169 71),(R Z2222 u123 123),(R Z3262 u123 123),Z4011⟩⟩,⟨⟨⟨(R u24 (R u7 Z344 7) 24),Z4134,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,Z1515,(R Z2459 u64 64),Z3615⟩,⟨(R u7 Z710 7),Z1749,(R u37 Z2716 37),Z3833⟩,⟨Z938,Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3957⟩,⟨(R u56 (R u24 Z1200 24) 56),Z2269,Z3319,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1353,Z2330,Z3384⟩,⟨(R u90 (R u74 Z483 74) 90),Z1585,(R u121 Z2519 121),Z3670⟩,⟨Z776,Z1854,(R u56 Z2767 56),Z3896⟩,⟨Z1023,Z2086,(R u121 Z3132 121),(R (R Z3979 u14 14) u63 63)⟩⟩,⟨⟨⟨Z141,Z4091,Z141,Z141⟩,Z1425,Z2372,Z3446⟩,⟨Z540,(R (R Z1629 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3724⟩,⟨(R u1 Z821 1),(R u101 Z1895 101),(R Z2805 u120 120),Z3919⟩,⟨(R (R Z1124 u88 88) u94 94),Z2170,(R (R Z3184 u58 58) u64 64),Z3997⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1471,Z2411,Z3579⟩,⟨(R (R Z620 u5 5) u14 14),(R u101 (R u65 Z1698 65) 101),Z2682,Z3780⟩,⟨Z906,(R u101 Z1937 101),(R u57 Z2924 57),(R Z3938 u63 63)⟩,⟨(R u24 Z1183 24),Z2254,Z3294,Z4034⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4139 u63 63),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1553,Z2472,Z3620⟩,⟨(R u7 Z720 7),Z1760,(R u101 Z2732 101),Z3859⟩,⟨Z952,Z2029,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3961 u14 14)⟩,⟨(R u57 Z1248 57),Z2275,Z3323,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4076,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1364 u28 28) u59 59),Z2341,Z3390⟩,⟨Z493,Z1590,Z2551,Z3701⟩,⟨Z787,Z1864,Z2773,Z3900⟩,⟨Z1041,(R u121 Z2106 121),(R u121 Z3142 121),Z3984⟩⟩,⟨⟨⟨Z159,Z4098,Z159,Z159⟩,(R u90 Z1432 90),Z2377,Z3477⟩,⟨(R (R Z567 u10 10) u28 28),(R (R Z1653 u88 88) u94 94),Z2626,Z3752⟩,⟨Z864,(R u101 Z1901 101),(R u56 Z2813 56),Z3923⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z2194 u44 44) u59 59),(R (R Z3207 u94 94) u122 122),Z4002⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4126,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1494 u94 94),Z2424,Z3602⟩,⟨Z635,Z1723,Z2689,Z3789⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),Z3944⟩,⟨(R u56 (R u24 Z1189 24) 56),Z2259,Z3302,Z4038⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z4145,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1558,Z2484,Z3644⟩,⟨(R u71 Z736 71),Z1787,(R u101 Z2742 101),Z3863⟩,⟨(R Z969 u81 81),Z2048,Z3098,(R Z3966 u14 14)⟩,⟨(R u57 Z1254 57),(R u37 Z2287 37),Z3328,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
