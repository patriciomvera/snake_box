import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s2419679 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 7449468967) (lf 15369789603) (lf 1105987)) (node (lf 647215) (lf 1024029) (lf 15906726059) (lf 126455112319016)) (node (lf 13745371906056) (lf 8560226109437932765320) (lf 9445818463007429755056) (lf 15034081376)) (node (lf 95119098552453) (lf 52232641470487) (lf 1153061708313116862) (lf 95119098552453))) (node (node (lf 2508919334607006007301) (lf 11879702697) (lf 9003056068993060733092) (lf 16107044871)) (node (lf 1450129) (lf 12819292319) (lf 130307900350637) (lf 16912842876)) (node (lf 86321998758028) (lf 1925339) (lf 1859763) (lf 139652204838996)) (node (lf 127004935774371) (lf 794709) (lf 3285391) (lf 127004935774371))) (node (node (lf 1237127) (lf 3691405331) (lf 62129454243941) (lf 123155503644696)) (node (lf 1677893637) (lf 1614019) (lf 9298240007367613317292) (lf 647235)) (node (lf 1302685) (lf 1827023) (lf 7986667575) (lf 131956831289446)) (node (lf 101716705222823) (lf 68725987057741) (lf 3244349) (lf 101716705222823))) (node (node (lf 110512261243017) (lf 7010591510958326464662) (lf 62129453998121) (lf 123155772080156)) (node (lf 47832447000599) (lf 117111747289221) (lf 8855513644349823500462) (lf 16913031292)) (node (lf 11476983971) (lf 14430150867) (lf 141304224719085) (lf 11476983971)) (node (lf 15772016811) (lf 8265145767599913156766) (lf 3277139) (lf 15772016811)))) (node (node (node (lf 1597573) (lf 12819226795) (lf 8634112179769926238370) (lf 1695751)) (node (lf 1695889) (lf 69823216672799) (lf 1941613) (lf 12215222326)) (node (lf 10671595675) (lf 647245) (lf 1007715) (lf 16107044943)) (node (lf 774711505958748292) (lf 999917328870719638) (lf 141304358904033) (lf 774711505958748292))) (node (node (lf 10000375941) (lf 97318390276241) (lf 4353927054535982596166) (lf 17046757502)) (node (lf 5570224147) (lf 140200551833775) (lf 132507057823917) (lf 109963377180726)) (node (lf 6375596055) (lf 6241755205) (lf 16980549845) (lf 131955757547606)) (node (lf 127005875298467) (lf 794697) (lf 3227913) (lf 127005875298467))) (node (node (lf 22541666164741) (lf 1466531) (lf 7584161895) (lf 138548666662936)) (node (lf 5704425477) (lf 1613893) (lf 62129856897071) (lf 14227767363)) (node (lf 1286289) (lf 62128917192777) (lf 16577781975) (lf 139654083887216)) (node (lf 6789194545579406164104) (lf 69825498701911) (lf 3326271) (lf 6789194545579406164104))) (node (node (lf 95118293082253) (lf 9076653869361651826838) (lf 132506789404873) (lf 138548935098396)) (node (lf 100615582834835) (lf 8412634141899923931268) (lf 62129856946225) (lf 116561655005256)) (node (lf 8338730055520019054755) (lf 14430134419) (lf 17181941996) (lf 8338730055520019054755)) (node (lf 130304007577771) (lf 53332622934096) (lf 3211631) (lf 130304007577771)))) (node (node (node (lf 1597587) (lf 1450033) (lf 468429893160960036) (lf 14228185172)) (node (lf 1187857) (lf 1564831) (lf 68727060930661) (lf 1409103)) (node (lf 14698143899) (lf 1695949) (lf 2023669) (lf 17046683727)) (node (lf 56627600613411) (lf 9076798001593970114710) (lf 17249050865) (lf 56627600613411))) (node (node (lf 13221666949) (lf 132503030833297) (lf 4353927053985891008550) (lf 100065759117336)) (node (lf 10403111059) (lf 17248493745) (lf 139104127590605) (lf 117659958689846)) (node (lf 1302679) (lf 15906480269) (lf 974951) (lf 126458870415456)) (node (lf 8486322024707295297670) (lf 1794139) (lf 3244303) (lf 8486322024707295297670))) (node (node (lf 92918464454789) (lf 3355738132) (lf 7047274537) (lf 100066027552796)) (node (lf 86321931657349) (lf 97926090784102505085681668) (lf 140203907735787) (lf 15033172035)) (node (lf 1843345) (lf 114912724066449) (lf 8389615723) (lf 1843345)) (node (lf 8560118009301034123400) (lf 123710025195735) (lf 3227975) (lf 8560118009301034123400))) (node (node (lf 112711552966797) (lf 101717107875993) (lf 132506789388457) (lf 11274838056)) (node (lf 118209782161559) (lf 98530627489893313900199942) (lf 508966138500743216) (lf 131954818023496)) (node (lf 6778298403) (lf 117112149942421) (lf 572024230805094494) (lf 6778298403)) (node (lf 1062946280693907620) (lf 1859683) (lf 3219847) (lf 1062946280693907620)))) (node (node (node (lf 1409359877) (lf 1369155862660497424) (lf 130307497435301) (lf 15033491552)) (node (lf 1187981) (lf 17114325175) (lf 132507057873125) (lf 15033794656)) (node (lf 6241361941) (lf 1794255) (lf 2023651) (lf 125358553464916)) (node (lf 56628540137507) (lf 6510272537) (lf 3162371) (lf 56628540137507))) (node (node (lf 188423) (lf 16174686353) (lf 9076843046387410583718) (lf 10201194520)) (node (lf 1677893651) (lf 565315) (lf 9298240007368016167116) (lf 131953610063926)) (node (lf 12819095707) (lf 778319) (lf 8523800663) (lf 126459138850916)) (node (lf 468400752277372936) (lf 14698569883) (lf 3195179) (lf 468400752277372936))) (node (node (lf 110512261111941) (lf 531458844581576726) (lf 7047258185) (lf 10469629980)) (node (lf 702645114753925252) (lf 125908377215173) (lf 140203773485287) (lf 15436636262)) (node (lf 11208532131) (lf 132505178546321) (lf 2072701) (lf 11208532131)) (node (lf 11611234467) (lf 140202833862815) (lf 3260747) (lf 11611234467))) (node (node (lf 385041) (lf 12752142506) (lf 1049465172316979368) (lf 116559507521576)) (node (lf 7895918115861830975622) (lf 1646665) (lf 9445818464107210014896) (lf 14228774996)) (node (lf 6778298373) (lf 1098995421161226388) (lf 572022031244836926) (lf 6778298373)) (node (lf 3288719403) (lf 6913024035) (lf 11275395112) (lf 3288719403))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 15772475619) (lf 1597575)) (node (lf 9961593105864873607174) (lf 21207416860) (lf 16040943787) (lf 131952670539816)) (node (lf 10268893333) (lf 1044945627757707400) (lf 1007735) (lf 15301640271)) (node (lf 125905692598437) (lf 52232641372183) (lf 1148553160883421374) (lf 125905692598437))) (node (node (lf 10000343173) (lf 132503030849705) (lf 9003074083391570215076) (lf 16107233392)) (node (lf 1712273) (lf 17114325175) (lf 139104127639725) (lf 17047060606)) (node (lf 2080595991) (lf 1053962173398220994) (lf 1728691) (lf 123159664394326)) (node (lf 100617059377319) (lf 6510256153) (lf 3293443) (lf 100617059377319))) (node (node (lf 1368199) (lf 1499315) (lf 7047274597) (lf 125354526933016)) (node (lf 5704458261) (lf 1630403) (lf 1957999) (lf 1695811)) (node (lf 1302681) (lf 1958095) (lf 17114783975) (lf 138553901154406)) (node (lf 128105521160359) (lf 68725987057693) (lf 3277117) (lf 128105521160359))) (node (node (lf 6198790635083801870468) (lf 9076653869361651925158) (lf 132506789404901) (lf 125354795368476)) (node (lf 47832446984211) (lf 125907840311429) (lf 9372026984762365821102) (lf 17047249022)) (node (lf 12013854883) (lf 14698586323) (lf 140754468897004) (lf 12013854883)) (node (lf 15771984035) (lf 9371954918371161129118) (lf 3277151) (lf 15771984035)))) (node (node (node (lf 1204359) (lf 16040452267) (lf 1876069) (lf 1105999)) (node (lf 1695903) (lf 1432179319744348190) (lf 62129722712165) (lf 1409091)) (node (lf 10537361555) (lf 745551) (lf 1007667) (lf 16107823216)) (node (lf 1026913085091496068) (lf 1108007568553951382) (lf 17249067249) (lf 1026913085091496068))) (node (node (lf 11074117765) (lf 132503030833321) (lf 4353927054535982596134) (lf 85772107743256)) (node (lf 10134659219) (lf 17248542905) (lf 139104396091597) (lf 12214460470)) (node (lf 6375858207) (lf 14027432133) (lf 16443547861) (lf 138552827412566)) (node (lf 127005875364007) (lf 6510157849) (lf 3326217) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 1466515) (lf 62129454243913) (lf 139648178307096)) (node (lf 86321931657363) (lf 55530505183301) (lf 69826572574767) (lf 14228676692)) (node (lf 1843357) (lf 62128917192721) (lf 16577781943) (lf 139654889193596)) (node (lf 8560118009301034123428) (lf 69825498701855) (lf 3350935) (lf 8560118009301034123428))) (node (node (lf 112711552868493) (lf 9076653868811560468630) (lf 132506789404841) (lf 139648446742556)) (node (lf 118207768879251) (lf 8412670172895966150788) (lf 508967238281003088) (lf 117661166649416)) (node (lf 1351717) (lf 14698569875) (lf 16980541676) (lf 1351717)) (node (lf 130303739125925) (lf 141302345490641) (lf 3285391) (lf 130303739125925)))) (node (node (node (lf 1597603) (lf 62125695688745) (lf 486444291670442020) (lf 14362001415)) (node (lf 3288473609) (lf 2089151) (lf 62129722662989) (lf 1695916)) (node (lf 14698111123) (lf 1679555) (lf 2007267) (lf 17047347326)) (node (lf 30239724216359) (lf 712789) (lf 17249050849) (lf 30239724216359))) (node (node (lf 13221798021) (lf 11879653521) (lf 9076870068535266394310) (lf 10201096216)) (node (lf 12013723795) (lf 2105521) (lf 139104127590573) (lf 123157516910646)) (node (lf 1564831) (lf 1695823) (lf 974935) (lf 131956428636256)) (node (lf 1384489) (lf 6376104027) (lf 3260687) (lf 1384489))) (node (node (lf 110510650499205) (lf 1499191) (lf 57731273269289) (lf 10469531676)) (node (lf 117108525703317) (lf 117111747322053) (lf 140203907735783) (lf 15033983072)) (node (lf 1008893188419813520) (lf 132505178579089) (lf 8389615707) (lf 1008893188419813520)) (node (lf 8560118009301034107016) (lf 140202833862875) (lf 3342663) (lf 8560118009301034107016))) (node (node (lf 918820095555379332) (lf 12416524441) (lf 128108474212521) (lf 13087604776)) (node (lf 118209782145171) (lf 127008023060679) (lf 141303419363561) (lf 138551887888456)) (node (lf 2751766533) (lf 134154714497220) (lf 572024230805094462) (lf 2751766533)) (node (lf 1062946280693907596) (lf 6913040483) (lf 10201653272) (lf 1062946280693907596)))) (node (node (node (lf 2483101701) (lf 97318524526761) (lf 9003074085041039229124) (lf 15301640199)) (node (lf 14026940557) (lf 17114325167) (lf 139104396091627) (lf 15302230116)) (node (lf 10537361557) (lf 1925327) (lf 2023635) (lf 126458065109076)) (node (lf 56628540203047) (lf 712777) (lf 3195139) (lf 56628540203047))) (node (node (lf 319495) (lf 1466419) (lf 9076870068535266164902) (lf 13892780056)) (node (lf 1946329107) (lf 581699) (lf 9298240007368016167084) (lf 138550679928886)) (node (lf 14966579355) (lf 909391) (lf 8523800631) (lf 131956697071716)) (node (lf 468400752277356552) (lf 122060489244826) (lf 3260715) (lf 468400752277356552))) (node (node (lf 92919001391241) (lf 531454995955236886) (lf 7047258153) (lf 13892812828)) (node (lf 1237015) (lf 117111478853765) (lf 131407411994799) (lf 16107044931)) (node (lf 11476967587) (lf 8855446076609906966672) (lf 8389615725) (lf 11476967587)) (node (lf 129204227498147) (lf 140202699612375) (lf 3342667) (lf 129204227498147))) (node (node (lf 647185) (lf 12752142490) (lf 1080992019110232232) (lf 117659019165736)) (node (lf 1253401) (lf 40136939708425) (lf 8892402629997261095088) (lf 14362001487)) (node (lf 95119098552483) (lf 1098995421161226388) (lf 1153061708850118878) (lf 95119098552483)) (node (lf 3288719399) (lf 106993846205060452603936802) (lf 1409031) (lf 3288719399))))) (node (node (node (node (lf 1204357) (lf 16040468655) (lf 15504007331) (lf 13422878792)) (node (lf 1302673) (lf 1564735) (lf 15772442795) (lf 138549740404776)) (node (lf 10268893321) (lf 1044949476249747592) (lf 974947) (lf 15302516836)) (node (lf 125905424130181) (lf 135804116066455) (lf 141304359002353) (lf 125905424130181))) (node (node (lf 11074084997) (lf 16174686383) (lf 9003074085041038983332) (lf 16912449543)) (node (lf 1204243) (lf 17114325167) (lf 139104396091621) (lf 12214362166)) (node (lf 6375596059) (lf 1679437) (lf 1108019663920054450) (lf 125358687682646)) (node (lf 127005338443943) (lf 696393) (lf 3326211) (lf 127005338443943))) (node (node (lf 1630343) (lf 12282388643) (lf 57731273498697) (lf 126454038577176)) (node (lf 1946329093) (lf 1728707) (lf 69826572574827) (lf 1597519)) (node (lf 1843359) (lf 62128917192781) (lf 17114783959) (lf 139653412798566)) (node (lf 101716168319113) (lf 1826911) (lf 3309885) (lf 101716168319113))) (node (node (lf 7379382255801213173892) (lf 9076653869361651925142) (lf 128108608659657) (lf 126454307012636)) (node (lf 47832447049751) (lf 125908377182341) (lf 9372022478413690945710) (lf 13422420040)) (node (lf 15235080355) (lf 14295916691) (lf 140754468897004) (lf 15235080355)) (node (lf 1053937981860438178) (lf 9371954918370892693662) (lf 3318163) (lf 1053937981860438178)))) (node (node (node (lf 1335431) (lf 16040452263) (lf 486445941139456068) (lf 1695879)) (node (lf 1695919) (lf 1564855) (lf 68727060930667) (lf 1597612)) (node (lf 14698127515) (lf 876623) (lf 811059) (lf 16912449615)) (node (lf 1368103) (lf 1108003719927611542) (lf 17249067233) (lf 1368103))) (node (node (lf 13221601413) (lf 11879686289) (lf 4353900032388126785574) (lf 92369177608216)) (node (lf 10403094675) (lf 17248542897) (lf 139104396091565) (lf 13893025846)) (node (lf 423372451913875478) (lf 15906480325) (lf 2023543) (lf 139652339056726)) (node (lf 6715398561535624495238) (lf 794649) (lf 3162383) (lf 6715398561535624495238))) (node (node (lf 40134926082057) (lf 417829) (lf 62129454243881) (lf 92369446043676)) (node (lf 117108257235091) (lf 55531042054213) (lf 110620845065368920025317422) (lf 14362001475)) (node (lf 1253521) (lf 101553310987325458780586000) (lf 16577650871) (lf 1253521)) (node (lf 8560081976655523119240) (lf 69825364451415) (lf 3178821) (lf 8560081976655523119240))) (node (node (lf 95118293049477) (lf 12416639145) (lf 128108608430249) (lf 11544100904)) (node (lf 100615985504407) (lf 1630279) (lf 508967238281003056) (lf 123158724870216)) (node (lf 2751766563) (lf 1744981) (lf 2089087) (lf 2751766563)) (node (lf 130303739125901) (lf 17248821471) (lf 3252619) (lf 130303739125901)))) (node (node (node (lf 873787397950718084) (lf 62125695639569) (lf 486445941139210276) (lf 14362402902)) (node (lf 5436219409) (lf 12819292335) (lf 68727060930637) (lf 14228488276)) (node (lf 981871590655615122) (lf 1794253) (lf 2007251) (lf 117661971955796)) (node (lf 56628540153895) (lf 5839167513) (lf 17248952545) (lf 56628540153895))) (node (node (lf 7231862348606289805445) (lf 16174686377) (lf 9076870068535266394278) (lf 13087473688)) (node (lf 7748434236364146507923) (lf 140750240546992) (lf 130307497500845) (lf 125356540198966)) (node (lf 1826975) (lf 663631) (lf 974903) (lf 138553498501216)) (node (lf 468400752277372964) (lf 14967070931) (lf 3326223) (lf 468400752277372964))) (node (node (lf 92919001325701) (lf 279253416822489110) (lf 7584161893) (lf 13087506460)) (node (lf 117108257235077) (lf 125907840344261) (lf 132507192058031) (lf 15301640259)) (node (lf 2617548835) (lf 132506252353737) (lf 8523833451) (lf 2617548835)) (node (lf 163834346455083) (lf 140202833862871) (lf 3195211) (lf 163834346455083))) (node (node (lf 918828891648401540) (lf 101717040758936) (lf 132506789159081) (lf 11274936360)) (node (lf 118209782210711) (lf 8486430125394151096454) (lf 141303419347177) (lf 139651399532616)) (node (lf 6778331173) (lf 117112082825364) (lf 572024230804963390) (lf 6778331173)) (node (lf 1062944631225090188) (lf 7181475939) (lf 10469212167) (lf 1062944631225090188)))) (node (node (node (lf 2483200005) (lf 11879702701) (lf 9003074085041039229092) (lf 15301927012)) (node (lf 1187977) (lf 17114325151) (lf 132507057873069) (lf 15436447846)) (node (lf 10537361549) (lf 1794243) (lf 2023603) (lf 131955623329876)) (node (lf 96218610196643) (lf 5839069209) (lf 3227907) (lf 96218610196643))) (node (node (lf 581639) (lf 450611) (lf 9076870067985174806694) (lf 116558433779736)) (node (lf 5704425491) (lf 680003) (lf 9298240007368015970476) (lf 139650191573046)) (node (lf 12819095703) (lf 1712335) (lf 7986798679) (lf 138553766936676)) (node (lf 92919941079177) (lf 68725987057755) (lf 3178801) (lf 92919941079177))) (node (node (lf 110511187435657) (lf 531458844581478422) (lf 7584161865) (lf 116558702215196)) (node (lf 30238247673875) (lf 125907571875973) (lf 140203773452463) (lf 16107724912)) (node (lf 12013838499) (lf 1728595) (lf 8389501021) (lf 12013838499)) (node (lf 15772000427) (lf 122610245099679) (lf 3211601) (lf 15772000427))) (node (node (lf 385031) (lf 12752076954) (lf 7449960547) (lf 123156577386536)) (node (lf 13745439023113) (lf 1044949476249747652) (lf 9445818464107209818288) (lf 14362992726)) (node (lf 125905424130211) (lf 134154714382484) (lf 1153061708850118846) (lf 125905424130211)) (node (lf 4228259887) (lf 15504023779) (lf 1409159) (lf 4228259887))))) (node (node (node (node (lf 1335429) (lf 11745452199) (lf 15772442787) (lf 647175)) (node (lf 1433745) (lf 69823216672815) (lf 1071986469458690218) (lf 139649252048936)) (node (lf 828746454143238280) (lf 1044949476249731208) (lf 974899) (lf 15436734566)) (node (lf 125905692565637) (lf 1108007568553951430) (lf 17249067261) (lf 125905692565637))) (node (node (lf 13221568645) (lf 11879686313) (lf 1892455) (lf 16912539772)) (node (lf 1543675923) (lf 17114325151) (lf 132507057823949) (lf 13087719478)) (node (lf 4228112407) (lf 7315529805) (lf 16980549861) (lf 126458199326806)) (node (lf 127005875314855) (lf 696345) (lf 3350935) (lf 127005875314855))) (node (node (lf 1122313) (lf 12282388627) (lf 57731273498665) (lf 131951596797976)) (node (lf 5704491029) (lf 1859779) (lf 69826572574823) (lf 1695939)) (node (lf 1286297) (lf 62127843418129) (lf 17114783927) (lf 138554572243056)) (node (lf 128105521160357) (lf 69825498701915) (lf 3277119) (lf 128105521160357))) (node (node (lf 1155085) (lf 9076626847213796245654) (lf 128108608659625) (lf 131951865233436)) (node (lf 84023517438318590189256710) (lf 7822338331541218279556) (lf 1974385) (lf 13893173320)) (node (lf 15235113123) (lf 14698602707) (lf 17181942004) (lf 15235113123)) (node (lf 97318390292645) (lf 1843297) (lf 3342691) (lf 97318390292645)))) (node (node (node (lf 1335443) (lf 8781505959783715651750) (lf 486445941139456036) (lf 14227767303)) (node (lf 927837191354318982) (lf 1564847) (lf 68726792478821) (lf 13423181896)) (node (lf 10671579283) (lf 12175328519692063703106) (lf 549504032302579762) (lf 16913129596)) (node (lf 30239321546787) (lf 1108007568553853078) (lf 141304224686305) (lf 30239321546787))) (node (node (lf 11074183301) (lf 16174686381) (lf 4353927054535982366758) (lf 11543969816)) (node (lf 12013707411) (lf 2105535) (lf 132507057627309) (lf 116560447045686)) (node (lf 1302683) (lf 13758931085) (lf 1040503) (lf 125359358771296)) (node (lf 8486285992611741450374) (lf 598041) (lf 3211535) (lf 8486285992611741450374))) (node (node (lf 79791760533807327459983364) (lf 303125) (lf 7047274569) (lf 11544002588)) (node (lf 117108525670547) (lf 55530236715013) (lf 132507192090855) (lf 14362894422)) (node (lf 1843353) (lf 123709085556937) (lf 8523849851) (lf 1843353)) (node (lf 8560118005452542083208) (lf 105784551419033653416149022) (lf 3211591) (lf 8560118005452542083208))) (node (node (lf 112711552835717) (lf 12416639129) (lf 132506789388489) (lf 100066832859176)) (node (lf 118208171548823) (lf 56630687899719) (lf 508967238012370992) (lf 125357748158536)) (node (lf 55528088969251) (lf 6241820741) (lf 69826438225983) (lf 55528088969251)) (node (lf 792728653582860428) (lf 140752589668560) (lf 3187075) (lf 792728653582860428)))) (node (node (node (lf 1089541) (lf 1369121227842846736) (lf 128108474179749) (lf 15033171975)) (node (lf 9731940489) (lf 12819292319) (lf 68726792429645) (lf 14362706006)) (node (lf 1286173) (lf 1925325) (lf 2007219) (lf 123159530176596)) (node (lf 30239724199971) (lf 794711) (lf 1157564759124345056) (lf 30239724199971))) (node (node (lf 73735) (lf 132503030800529) (lf 8781695141208057757862) (lf 109961363914776)) (node (lf 1220629) (lf 1597507) (lf 139104127393965) (lf 126456051843126)) (node (lf 10671579287) (lf 647239) (lf 8523800679) (lf 139653010145376)) (node (lf 468396903785332744) (lf 14967070875) (lf 3326231) (lf 468396903785332744))) (node (node (lf 110511187370117) (lf 531458844581576742) (lf 62129454227497) (lf 109961632350236)) (node (lf 117108525670533) (lf 112713432342661) (lf 140203907735727) (lf 15302418532)) (node (lf 3615787041520735256611) (lf 123709085524113) (lf 8523833435) (lf 3615787041520735256611)) (node (lf 11745468587) (lf 123710025162911) (lf 3244363) (lf 11745468587))) (node (node (lf 139271) (lf 12013887643) (lf 1080992019110461640) (lf 13892911144)) (node (lf 6715326495144419672198) (lf 8486466157489704943750) (lf 9445818464107210014928) (lf 14227767375)) (node (lf 55528088969221) (lf 134154714497172) (lf 572024230268092478) (lf 55528088969221)) (node (lf 1062946280693858444) (lf 6778806307) (lf 10470088732) (lf 1062946280693858444)))) (node (node (node (lf 4630814725) (lf 132503030849709) (lf 8707908163813707907236) (lf 15436144742)) (node (lf 14026940553) (lf 12819292335) (lf 139104127639781) (lf 16107536496)) (node (lf 86322065875085) (lf 1925315) (lf 1859795) (lf 138552693194836)) (node (lf 100616656707747) (lf 712729) (lf 3252619) (lf 100616656707747))) (node (node (lf 1122439) (lf 417811) (lf 1908841) (lf 117657945423896)) (node (lf 1946361877) (lf 811075) (lf 9298226494919463764140) (lf 13423370312)) (node (lf 14966579351) (lf 1695943) (lf 7986798647) (lf 139653278580836)) (node (lf 128104447402149) (lf 68725987057749) (lf 3326257) (lf 128104447402149))) (node (node (lf 110512261177481) (lf 100617327796375) (lf 7584161833) (lf 117658213859356)) (node (lf 30238650343447) (lf 125908377247941) (lf 9372026984762366017742) (lf 16912449603)) (node (lf 15235063971) (lf 102157552558725185994768402) (lf 68727664902236) (lf 15235063971)) (node (lf 11745452195) (lf 140202699579551) (lf 3227987) (lf 11745452195))) (node (node (lf 647199) (lf 11946770586) (lf 16040960235) (lf 125355600674856)) (node (lf 1677910037) (lf 936859236700815496) (lf 9445818464106941382832) (lf 15033172047)) (node (lf 125905692565667) (lf 1761367) (lf 1153061708849987774) (lf 125905692565667)) (node (lf 4228243495) (lf 15772459235) (lf 12214919222) (lf 4228243495))))))
set_option maxRecDepth 524288 in
private def p2419679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc4e189801485830b0400a42c7858e00522e4c5cb0b9116fe2e585be8b6f172c2db45ab8b9616aa000c5e500010d7e2f6835e8ba317b42e845b18be21f1a2cdc5f10b350fee2f383fa86bf177c1af45a38bc20d7a041c5b1010500062d18000901f00e440747f1848609e23cfc0090fe10c3e19d830e8ef30b1c3bc478b8f3e1e2a3a7c3a10e9d132629f84c890ff0d8c1dd47f389461fca2bcc4430af11f1612187c48f2b09b43ca435f857a0d7a1fdc2bf07f50f3e19c83ce85a30ae4168404f806e013a178c03d05e10d3619a834c81cf00e407348258686209243ec2a310e108161a182048fc314ac3f047e38a521f8a173c2c105cd018e01f806280cb00fc032435b867a0d6a07cc04101f103de02080f68363081c0d841af808606ba270c34309c106b602181ac87c70d041f142e985820ba226fc34309bd138e1a184e288130b1c20443e186820f821f2c34107c90bde16182f689cb0d0c27242f585860bd2411c20b10451dae020876a90f7131c43cc3f3085521de1c886fc90eb1524179843290230bcc40845b38b66020a439c2810cc121c62a385828b8f15cc27682130ae213b409582150b8e0a2a437c5190a22108a436c1a5041d166e2cd800090d7131c2b94869857e143a433c45b08be1cea432c4eb09e2131410a877090c702dc3aa4861877e157a42fc0f304c9217620785e98a1a09422eac10b04f5087e118821f011d13360ec827883b7076c0b4430f861e13342ea85f10bd103d62a680f504c9216e02080430c52151c135485981e20e2242bc2430082010c13048558486214e0ee827889a313442be48518c5a05d4321484f82ea1cea426c4a9083d212e23f84810afa147413c4849822a09ea423c2930b0121161d283a10dd9210e2548183083d21061408666871f0654263842e87130e2428d838e907f07dc24081ee8bd71524179838e8b8f171c04145b38bd616ca400c52f100120f61d083a70c8120ee0ba869a90730f242f74837847a1d6a41ac5330a6a1ac2175c2c105d520ce140864e906311a426984fe905f0a04328482d82ea15e23a2c52f0e891da6261876890570a5c14a808e8f2708cc3c9482986860cf427f4425848609ea20fc4250a26107a3f3c0590fcd209e06d83c5071520961fe83ff09c9208e24181e4904305ec0ec81ee903f07640b445ef8a9e15d22ccc5ef0b3200020fdc1fb09d920760ba840e903701840e845a98bda16a23cbc26d0f2d206611382b48bb7176c1874817891215aa40ac23d04b5204e28d837286fb147c21e437586ea14541be481180c20c0a407c0df01ba167a3ffc1750ea90b3616687fe8a8303842a08258901b0bbc216480b845a087404745ad842e16b404145af8b5e020a404c3f30851201e07580b48feb12dc3fa4805834e098a401c4630839200629a86bc8baf175c18747ff87e610323a2c5310e891ff606182508ff704140e447f988ea14023fbc19f04c5176616f84228b430c3c2d085d88feb01c40fb42dd85ba10823f9c1dd03e91fc63ef8185039e1074210832d004e0b9a3f7c3fd0a920bcc23284388eb714fc3ad47ed807200ec12d47eb888e06540da4453832a114c0db47e984860a3413d45c78b6617ac2e347e7830a073a050c0a1011d1f9616f83728fc70d8c1bd47e187fa0b6423284208fbf14ac0c282e508411f76149857c8fb703b404747d9847a0962111c223011d1f5e2a7855e8fab0d843a6c52b0e99126624c83ff08351f4e06a837880af015c16d8302844b08e4112808e840b0284102808e8fa303c4179838c8af30fcc207457784f60edc2c145038af2140c2bb47cf8a0e142c2ba47c1844e1f023e2c1d70f891f3616c841a8f97131c27547c98b0e15923e3c5d5061d1f1614f82788f870f542a2857e8f8305ec0e447bf8a521ef61b083768543090c08482a104f51e6614787988f770e8438f47b384f609fc09987b28f73147c1bb42a785360a9a3dbc28d04c91ed6142827a8f67082404747b186c215141c647af85021a123d6c3fd08351eae259841c8f53134c2be47a785e615241c647a58a560b6421047a38532151c2be47a1802a1e7e16082c306051e7629a879b847a095a198c1ef03e20cc4039479783461e5c14a82698a3a09a23ccc133011d1e5e14a82608f2b08840d181d08f2708840474791852609ea3c7c2930afd1e361b183768f170c14181832b05d51e2629485668ef314ac28f84010ef20de23c3c3550b2a14023c2c45508211e0e29384b30ac91e060c1847303991dfe06681068b7317c42dc46cb8d9600523bec35506091dee1f9844308211de606680148eef0d9405a45bb8bd616ea3bac23509fd1dce09d81148ee3020c18785af0be217523b7c2c906f11db61b0838c8ed704dc05880f68ed30f142b84767891215923b2c19508551d8e254823103ee026c280476186c20e1a3afc0cd06ca0dda2dac53f0856143412d45a78106169c2da41b182c206c23aec14502a2023a3adc19504ad1d4e29f87528eb312242b4475786d614922cfc0010106166c2f885ae8b3b00042cf859c8eab08f412845bd80020c3c2ce85ed0bad169600085a70b490a9e153808e8b5b16b42f785bc863f0c7c00a4753832a10ac28682568993066c264842a8ea30e5c1d6863e8e9f0e5c1d486eb0e2a1d3616c83728e831d0439c84490e751d0622a84430e81) (ReplayFast.packedGroup 6 0x257e05b876e92bb077413f495b85b20de24acc713002600442f641e5851e09fc0ad81e48dc7044c125800f000a0c84371820904fd255e28c85110839255611988b092a70a34121826292a315343e4490f87920f1c48747e788e61f9a4a7c47308352456233891484bf148c12f8390929b20ac07a808e853f090c0d1829f04c5252e1b98377006202ac16349498a460e1a028c23300a2074a4a3c36901e60e42406c44507e62032133c2cb059e16f209ec267027a098a4a2c54f0ae103e612380f88553068c1548262845308a4028818103a51fde12287f68f9302c43e4494384860a3413181a3126525062638538927f153c435493d85e60c0a104c20903c924ee14682b492730a6c26b857c926f14dc43d457b86860d042bd493588fe1392458c05f03a51f2609b80f88b870f4c2bf45c1804e0baa2ddc24505850dae002800f03150a0e06380bf0c7909a632d88b084c309a413040a1825e028211fc4b30f9107e61b580ad077503260ba823f0172094205ec455047a1d5414180bd019217042e1859d0b7623340c783f702ae06d40fc81d480fb0fd403e48ad898e10aa3bfc0e90efd1f6e078854d0ed917a62a189368b9b22b449a45998a961f6a208c37306ee0b2405b85e908210b462cc85cd05a124de26e829b0af924d629485628f53150c3d4417182e21672499c1490282023a173c02d0a560cbc173492b8532151c15a892b04091f3629587cc8a8308f42a0459f8326063c2cf4931827e03da216c25b085a24be06d82ed071924b61ea838707120da407b813d0afd20b6248882c925704d42bf47cb82ea1052225c34908961f2a220c4410a6e131c404487b888221ea494c5090abd249e164840c924b0e341c3813f015603da491c86b0a1210a2469c48b11a524861b08372923f036c1c4491d81aa0de401381069237155c2b8491985b61f4a463c175118d245e1a4846109dd00060008282922b0ff421c4911840e2442489c17904a1133612484cc922305840f24223846e088a3dbc2430f6d243e17885d10bad24360ba8410826304c407b490b86aa0c1a484c373120f0ddc01882e8920b142c2b947db84de20ac131826503561f6a481c245048e0b02480c52b05b2108447fc51311fb147c1bc45398a720f242b848fb841a06b228ac0f306d21e9a23ec47d0a1d086628a841a80fb175c1fb859c80ef17d43298770806f176c2df85a5006e00ec03b807d043206e247cc3af0dd123de262857281fb03f40db48f5866a0cec275416f87ee05ba479c7030daa186c3b848f185321f0a457c257115e0962477c401084523b638780130012004431a44ab894a12aa475c4ad096e22ea252c4a5096222ee38580130012004400a44ab8e761c142558013001222ea46ec4ad11b923a634f84a50d35239e0ba825091cb0a2414385ae91c705d442e416f82de103a00dc1b5003606e2470c5870b261cda46fc335067613ba46ec4b30e75171616282c70a49000600085c4803f012400f81ba91b7161c38848d98b26164439948d78d461cfc46ac4b30a4e15aa434c33b067215c215ec2bd10d1179e33b85e691a7124c2eb45e78012004c00885e691a30f14467c4c70a6e15c2466c48b07ea103a465c4c5091613b216ac2d508ca106a464c49f0ad522c600488b0918f0fcc223840e918b1ab400980090022182a461c43308720834271486b8a6e21aa460c53f032a111c1f9842c917f12b42b4437d86fa0e4245ec6930d3e12ac45ac0091169012e0258215037522ee00885f091731dac1c548b7878a0bb41c448b58022004c2f248b38a3e0e1a458c013002217da457c193031e203a456c489081d22ae2a184d9086522a6397845b0cf91ee628987b8914f0b9401984b903ed2296121826104ca152c13c81d9035d228e125885300212286380889f875a18ea2eac24b0ba9223e4478700913b1b9c1d487009137092c1ba8899815a09ea44bc611073e180244ac3ad0e6d224e32a83ad0c2122463a88723073e1902447c3970df91bb64468641075e1bb2446c3ad11170ea431b488987120e2c2a482f4910f14ac1ff8524910b092c124831c900f03344034883821a1fa2440c1110fd120e63e381f3065e0dea3e3c32d06f51b8e365827a8dc3090c15182788dbb087411686d68b47147413d45a1878e0f242ed85a10b4616941fb850e8db314ac21146d78f32023c084827c8da7092413f46cf8a2e148c1bd443b8c9a05d43314437886e146421d46cb82260c72363c285052620e438946c58a2e148c12486bf85820dea353c1d703b2177c047468d805a01ca339c1f303de127425480130012062a00ac6230029195630c86c48c6b189c35f46118be618d2305c5ff0d4d180e30886ca8c03185434645fd8c3e19ca2fbc5f70ca917c630e85f08bdb18a42f645e78bf2179a2f2c5fd0bc9178630285e08647183419145cb8c16172a161c04505850ade30082b68363010c0d842f7867e0bda17ac33f05e9177e30685de85e30cdc15d82f08647180c191401380260c8a004c009064500460088322802b1b7400a46c58da6005235fc6e1002918d631a80148d4f1a9c00a468d8d9e0052339c6d90029195632a80148be31b5c00a45ed8dc600522f3c6730029179634680148bc31afc00a45df8d8e00522e5c6c500290c7618e801485870b0c00a42b7856e0052162c2c50029)) (q (ReplayFast.packedGroup 6 0x51c08a4001851a090c13c827b0c1a0c640458089011a0454353801706fa045c387803708be1b0c304856b11aa1224382816f01920002046c0370e1e117c121828d04f606cc18c808d06360c44058810b114a09a4137863b017e15ac46a848911c61c122bdc341068621c227ec88f0a8a11aa1fbc3650589055e1fb8156835b0cfc04683430a4209240d6843c82c305840d6446b8e020cfc1a0888f07421d8437c44378d4e09fa209c5290ad50fd602785a90105058e0b188a08787251c37e433d916610f2166c28104d10b2e0c0802903ed00de01b870b067a0d0c16582cd0e010b2e01b870b067a0d0c1e182cb0e1d0f0e44f831906360c44140814704d10df60a3863a86bb0cfc1a085490ec10c3e19f834106861d6c12b82590e0e063406d837c86030b3c31d42cb8b220b2a167c33f06820e7c1d3830e859b1654165c41309f907a6137854d02ef03c43db4163867e0d040f440378e160b3418c831b117a00da08fc6fd0a8a24b201bc70b0912047c0b184f50e0a1c3c1ae8037103a1c4a01bc1630e16122427a854f0abe0c0438083bd02c61c2c23486e70912047c21f816f0d860ccc0ba840f082a0fd416782cb02ee00da1aec705118e1c1a0e1c3410686070a180c33d06820fba0bbc3c3019218ea0b1c11f02ee1224385833f06860c04382845b08d6162c2ca85910e261c04387835d0e0e05d40b1854b08660fc42074163886e14bc0d9833f011a0d0c0d6816502c610cc2a482790d8e1bf21aec70502ea0d72235c33d068613fc209c22f0d250d762bc870486031c2c166c4a90d2509361cf888f029e18ea0f4c859111d07060ba81b6823f1c2c0bb86770d260c644758943038212a438281e90e0e110c29883f30456122418d833d06220d0c2bc816b03de1034164830109fe11d437382cd0df20a041268269103a01b4389811f0a9e143c1ae8412823f033c08f86d30bbd104e1bd86cf0a2605a413f810b0bbd0c0633b816b0e161a4c11581c109ea072c2ca8273114107063858693095219dc1158489067a0d0c18084ff08d61c1c2bd81c083870a642c041c1845607040e1818d0d5a1e6c1dfc28505690c3e37e86f90a9a1d82180c6770602070e298853503850c060c6870b0d2612a4382831911d6250c33b822b02ee0c6c188828104d20c3c18086ac861f069c146870704fa0fcc221811d12f50c06244870b06321a4c475894309521c142c587130b2a1c04188831b050209a427a8677045605dc11e879b04b60a14143827d02160c3c1fa8829067e0cf42bc840f08261c1c22c82c9103e1b9c18080590bbd0c3e188831906361c2c34988eb128612a43828489050209a40bb827d021608f42a7855f07820efc1de867704561b0c30488290af20944383830f014e207c2b885df002e1682414c16b023a07ba0e1c707034e1ab20e0c1c3038220a20bbc319063622f40bb44bf90fa1ab21b7c3890df907a6235843682ef1a4c385870f091207a44c3870f0e1612fc24481e9095213d42bd86ad06320c6c188817708ea0a04134814b113905de33b881d0e2610fc38283f3084e11e417c8579081a05bc0bb836e903b0d041a1884686df065429f86090a9e157c19483c30c760dbc16882418482037412d457b8e0a24ec13688c70ced12fe38587070af61c14387848906820d0c25f887d0e26153c40e8469130a1b9a40ec3430a960cfc21b8433034e0fc433b845b103915ee18d84a908c6244421b44bf8e1e1c1c385848906360c4420584bf03d215ec33b846b130f0d0c19e84ff0b161c4c2a7855f0b2a0f0c450457b86360c4420584bf0e160764383870f091202340d981ad086e13d44c387130a8615ea4c3c7070e1610dc23486e70a9e26162af83c3075e18ea1bec54906f90f0e18c831b0622053c0a38701078609a24c1c2930b0e16024c0c5270ad6219e25986928e73219c341421f843e12bc0f9425d82ea1ce212ac25d0a0e09524bfc00d12660a3c266497d8d66190406187fe904f209c2ba481f8342207a4bdc1f303de12240b5840e909f213c34145d982fe12d42ec4979894225e2339c1f3095e19ca4bcc4b5002525de248841492eb0b4c1b9497385b625c606b837880eb048404c807492df0a4c13c496d851e09f2462c6ad029217fc3cc88c492d70b9436748c58d5a17fc0a0822512661a240eb827d021a04740f984af093a23120f0c28f03c209e24b4c1d703dd259e086827a92cb120413c496382e605b42ce426584de099240fc249080a05ec40f494b847a14fc0ca825a928712bc24e88ec921f043409044cf83ba1274267848691ff04341dd42198a3e0862453c52b11fe106a2d0c2bd0b41167e170859e905b0aec48747d18a2620b2371c54d0fa1130600586e2886f0cfc1a18436897712ec18b84c08b430ce42d045c790d2171a432c8f510c9167e01688a684cf0ae4133403b8076167a487c339121d20b628f894a8fcf09b44a1479f889a20b2168c2b905a101de32c80768d8b1f9c3cf444584961b1212fc51d04bd0b3622282cc9273162c49c42a98a8e0aa2401c3fd10050b561fe82d4900f0da440348bd91d622f24a3c54d128d232629388c891d7128c47544a5893e1292474c8dd11d122d62c888be9157100c455468d8d2622d2197c32f0d190bde02282f685eb011417a49598e2600244ac41af82c206ba4b0c1d704f1) (ReplayFast.packedGroup 6 0x3ec07c858d0d4d03e62c6852d106a069c14c826d0c76098413183d901f118ee14c857e89c70e9c47c411f81ee14b42d285310a6a047c35b829904da1fdc31d84e3098b161c262463b8016000c2fe45e781b622da271c4e306a309b41a8804312a5173629885330e4d047e29a83ad023e1aca2ddc5ff0b761a24113818100da07bc0eb83428b771a24149881f0baa182a08fc0f70a5a047a22cc5bb0e76116437845c3821a18322ddc45d08aa1bba167c1a7059e24522d2c0f70a5a20043a2811f834e047a2b1c36112e90b3e12385ba81ef14bc07b82cf0502193434385350cde0a64336850784861fa408487c510b6052404742cf81ee14bc34385350cde0a64299867b0a621a04283852d0d0a161c2ef857f07b6179c16785a90cf2030c128846b096e15a2167c0f70a5e1a1c2d2868481ef158c14980f7059e158c14085330b1a1f0c0a5865e8ac70b3c07b852f0502052c33540f7859e158c07b858d0a6614d434985350b1a170c3e18299053617fc18745c38a66141c392817508b6170c3fe87148b87163428285cc81ef0b3c2b1852f0a0e1d2c39f853302ea1cb407b87fd0e4103de294836101ed158e31d858d0a6a14cc349858d0ac6170c353c2930f85170e2c685330a6214b441a872705321e8c2e184d90ced158e29385628d271aec478872a8cef002400880130c0118ee297874b0b261662306c0110012004c32a42cf874e0b3a271c4e30e850b3e16783ad0e2d16962c3859889c70a0433242cf89c618ec2d285350a620eb439886b30e5e22a430682cf0e6519ce46286b889c714ac29a85330a6214b41d687310e46138c35942df85ca0b7c191865b8022004c160463b8b4a16a41d687348c1b162c26987a28c13004400980090bf916a629485a88ac712c42b145df89b21e8a2d4c5870acd16962978894859f141416745a1880214922ccc5270acd161646a86988af718d42b2c2db06e9138e1fe84e28a1f0b944b844fd8b0a159a271c361099f090c29244c592561e8a132c0b704c912fe1fe8183084111ae41d866c886f0b942fb43fb8496195210fc931070d0006000821e870300044bf437d80021e4a1b7c00112f10d76000867281430004050435180021f9a1a3c00112990d0e0008932868300042cc42238002088a004c001001100460008010867f000445143338002202a18dc0010db90c6600086d6802700040094311800220aa153c001054d08960008224861f00043ae430780021eca180c0010f31023e000808e85c30ff425487cc85af016416b893c859f05d4248840e80a7014c16b8351060d0b3606b82e106e90996164837484bf06040e6802700460dd2018c37300620dda126c3fd1192230a0f2c8170819070e10584e2835b02bc124860a81ef141c1bb80e5816e0942059c50711cd02c622b840e8117100c267408985b20dd201bc0410fa100061ae8001006e1bf4142833f06820a34356891f0fb100de0008037051a1ab201bc001006e0a140a7863b01c21f6201bc37f111d0006044870f000200dc04585931141022e28880890ace1c3a01bc0010a3a09ec18c808b029e051c08a80b1006e223a000c001029e11aa000c001011603943b580f7016609ea0b1c5930acd039631d81e5006f0cfc1a08388800300dc2bd8713000209b40728707098e11240b1818d0856142446783010af61c4c0d686fd0792053c38041ad867e0d04078825f04c9058e000811f84da254a072c001067e0d0c0d382630a4210f2071c0b901821692044c0e30e260cfc27e858d029e070c044811e81c700dc273856d0ab2038c2cb82810296196a071c2810cb6051c31d83a700021be404486fd01c609cc13686ad047a0d84297833f06820e241c380db0ed6096414285a281c7022437e854f006e000407285490e0e21ac14280e30569039619f83410ec1038e113869281130dfc12640018cee058c356823d000200dc29a836f059e183419f808b01120d0c34981ad050a0a4c3ad8257061e1f6438987070dfa03942a785750ae6038c1e68381098a143c1f882cd031a10f400b851d086d0b360b186ad031e000401b845f0d861824199859d0b4a00ec2eb821507f6125c1a384f0835b000401b81630d5a14d4167845f03660cfc1a0827b0b46148c0d6837d0e0e1c4c0ca84c70a9e096c2b8842f01b60e0c43b416380020c6418d8311059a052c0b1436f86360c641888001050209a41b786f9028e0e9c31d436f897e092c1b782cf0eee036c2b280e90d5a1ed43ec456586360c641888001050209a40a588a0897f000418d831906220a0413480cb019e18ec1d386f887870b2420a436f867e0d0429a86ad0a660f0a167c2cf06dd0df61a083430526160a1b7c31906220c6c134828100010b3e0a382ce86bb0d041a1852f0a6a12fc38942cf8c760cfc1a082cf073e1dac1b741e5873e1bf205ec1e504f5000638789810e0a00dc00086ad0a6a1c3c1a1834113061c4c1ae80bd0e0d0d760ca887a817b1c3c38280bd0df20df42c9835d111d02f600086ad006e1ffc0ba86c30c12031c05e437d8e1e1594387837d0f121be408b80010d5a00dc36186090e0a05d405e45658a4e219c2b2437d8e1e0c6c18c831104d2159c00086ad0e1e149c29487050df2031c3ff400180021a4a046c26312a20982000c243051a09ec000851106020c64045826501d2))) (q (q (ReplayFast.packedGroup 6 0x1ade04b87310d6e1e243d546b7812e1cc42c987aa8d3b03c43cb86a68d03151c14c85870afd19963e286a68c3f09d4304c28d0fe10d661a5821509e1025e04b8665075a0d622fec4a3082509760c0821a812f097404b82810e8614a43de83970e4d0d660a3864483a7018413981d2812f025c12ec3a10e35067e08d87d2812f025c34e419b84920a340cf87e8812f18241ac85fd03b2066c33280b70c3e0a043a1852911aa159c266828505560ab4180828d0d6e1d540b5825d0f3a07bc340818d012e1f02304c19b0cca00bc01482810e8614a420987f3096e1824255c36300610d6606683ad0c89066e06b80cf03350b3e139878a854f151415382ce810f0d64043847509fe24d4255481186861f4c0eb811d03e5154e23787cc877b154c1de855e824b0a1c09242a587c20a92407c3550a2916ce2a2857c86e30d8c1b885b2878712241e147ab8e860a040a58664833f09b40cf808c86df0dbc47745b38a56147c1b287ab0589073e030846d039d084e10982150b6503ae1b480eb07191e2e15a814d0601048608681210f1601b444240e784b6095c09380e6826314444094103820602ac098465b85b60b4c32d480d88fe0c8e19180130012004416082c506e5202e142879c8aa308541098770891f1544247855e901309e4270857c900b0e0431743f787fa1f843a687df02fa0fda400c08d0b45111628b828f12c10a0e1c0807100d201b41808283088a1fe64b3833e8fcf0c044b247d983ba0c6c0f947d38686075c4b647d188aa25da3e7c3630e991f0e25a84a100211ede27487ea8f6b131c22681950b69167e2fe84430be104a6094875684ab0d8412a403580da00d441f859e8327148c1b181928e0312843804247848e217a253c2df094d1ece06d875682e305e40b847ab86de108a3cdc09902410a9615282790416160a24dc8eb117a126c34f47999252103a255c3590ff1129625284ab09361cea3c9c27912ca2442270c483041613820c9c3230022064a3bbc13b076e0f82118c35304621dda309c6fb0c251dce1db87728c271b34309877083ab120c488415783aa055a0cec8690a9e1c320b4c19d02d11e2e0908069060d0b8e17182688c230e04344419b870217f204fc00b00061842031c25704b2066c0cc880e804b0b6418182fd013e018c012802312011e16240827e894f129c20d477d831a24da3bbc4af0a011b9e06780d70ca91b8e16c84730f4a1b9c480456581aa159236ac0330581171606780d70c21121615c82bf0f0a1b5219ec48502ce10220c9c00900261712092c4cb03260cf2091c12502461f3c12c434d88ce0d32337c53f0cdd111e29f84468d8f11b440845d98a56176211fc527047d16ee05986c68a6f14dc2dd463b8a6e1b8a03ec2bf00f9111e223863a85af11b416b475d8166205229ec53d1019047e28e811e8eb7151c26744bf88ce12fa170c46305c1176620085d88eaf02cc3ec47058a9a1c1237cc3e70df103de2a580f6835b090c0d64693895a250a0b0c20702c10d361fe86928373117c0dc432789da13bc193834c8e8b12c4346422388ea088c458808e8e2711d43be470f85760afc214470b92220c8442447078a962012382c36901e60e2a380c3ff08391bf62ab83c70ae91be61d6883d0c791b9e06a87788dc7131c49146dd8a521e3236bc90712411b4e22188088437086c4b446c7904e1f6215ec6df0a9e0af209cc279027209fa283c2490a0d09563d382f304a916ee26385ba827304e408a46c384961d5a35fc24b02162574008466f832a114421785b505da247a31dc19510f10cf64828256809f1e2c01983028037006c027425581b6152412a8259031a142c3e78573078a130c19e45e98a3a252205ac24b01691736256856a886710e4219815982b223ea05ac369016916ee2158509119d169603082d908e60c0a296c81710b9145616c846f05f9141e29485248a0b14ac4ad4283858a1afa0d7c24304f2098c069c207035d017601f805c81a312dc2b540cb81a6032c068860282ef0d8c47f40f7880a1692059c0b30b9a14c429a86b701ee1b1c32240b38a6a05dc36980b30cde0a0c35d85bb105d02d608580b482ef141c14186d30a5e03dc0bb81a7053209b413080f10a0905de28380b301ee14b4316826f02ed141e059853301ee14b431f867b04e2069c4a942838a6a0a0c36980f70c6217fc2c385e90d4d0b3e361857e85071b4c1418506823f145c29081a7023e0b3a283c6d3016603dc3168587053209b440c862e816702cc29a85070a2a1aec29a85998502051c32845158a0e14cc059826f0a2a14b40bb45158e560a040a3865e8a0f02cc36985350a5e03dc31885058c920a64140862b0a0e18ba059c6d30b0e14d428280b30506166435a845b02ea1d642074283853209bc42b84c481671b4c2c385e90a6a14bc07b86310532159c28b85290a4e216c32180b305060d0c31543df8012004c31d405381e20bcc371851508ca1fbc2f588ab06ce010c0d581a907be0b14047805300111b1629586c48da714bc07b864b0a661cb440086c781e214b413787b68d8b0b943e946c387be023a356c2e5030e1b62353c14d0286023a349c52703061eaa31dc0110c2116960d4843880bb0174047411f88ce1b1207cc3db0afd03de296811f0a6214d42d2858d01ee173435b83d50c7503de08f85a501ee) (ReplayFast.packedGroup 6 0x9cc0b2c4df12a5057e0d2808e82ab00bc06c4093832a08f4059825b106e049c3f581c103fa024c1fa40418e26050c19940358492077c0b44015806a01043a3848103da057c29584bb09720c5409c8015054a055209cc00f03b20e0409c415f8e8e01040af8015050218a4333415f8902003c1b281650e8e0d940af87c7019e21020afc747097a055638d8840806b00d402084810e92126c252840b0a3e0fc4294852f0ace12ac0f6848902be005420480a502ca09fc3f4827b0d720a141cb8729100e191c12a879d0de2116420682090a5e1c2431088eb076221fc38d83c50cce02fc2ba875502aa15541334165802a1b2c056858082bf102c0af816502ce101413c857906020ab4155884f0396072402f82f4894b1cec46e84a50802130400a449b808223a429484ab03da122424d83970e51126e1b0852508161394098847b07e6249a240c32109361202313c36109ca1492240c74703da1e142408321054a00543148138854b042c42041ed8492092c00a404183da0104190849b054912ae29488d90acd0a963a382a505ca00cc01684bb03de0c6c42042a58e8e0a9431383958d9e052439342a581ae2102020c1ed054a0e5402080d70c4d0106020847f8d9e09e21cac30108fe052433342a58a52159c157852904f2148c01841ed83da0a9418a849a854b120429484ab117507b6313834303ae1a7a020c2e5065a12e201ac29300820e542c3858d0e8e00d4152827b0a2e148c124824b002a210424080d70f8e22ec25e81ed121d000e001869c8ccb000c332419f8006067a167c003059d0a9e00182a68e83000c408437180060dc2398c0030fb1025e00180968e4f000c3f341218006048238dc0030fa50a0e00182828cb7000c32d46d580061b52389c0030f151b8e00186e28447000c11144c580061312353c0030d4d0006001800086fb000c1be40a1800602821a3c003068d0d0e00183428e0f000c481434180060d02365c0030d951b1e00188848667000c19942c180060b02163c003058d0c76001831c8d6f000c3d0431f80060c7a162c00305890c6e001831a8627000c189431980060c62340c00311110c460018310840b000c102422580060892183c003060d0c0600183008ce7000c3bc408f8006023a152c481052609dc31385d512ce042445d832d054a0054314c3810d3d0a96001829312ce035c0a4808f03ae12ec295837b0a360d8415246278cce11fe1408746806b161c3a3829312de09f428b851d0a4609241258015006a160c23f8841021a189a01ac96f0496092400a829304fa04ec3b980d70d9e009e00180d705ca00cc01384bb066600d21cac0410526212c1ca896f04fa145c28e85230492092c2bf80150ee60edc313c0d70b031f1c45d439585260e542c0857f07ee150a1cac29300820e5442583b711760cb444d837502361dca1cac0030526168c13d857d0a2e09242b388230e8e1f4c42040418e3a0104333814b07421cca020c2930c4e1ae408b80c705021d1c34f88e90b0e010439487ff0d060e5440c40418b0e0a4c2a280410d6e0f6c4754627848625943f486270e8e1a041db88bc861f000c187462780061a7c3e282810686199a1cac273072a191a308c6110ca113863398650843f087c1c6442789ae0a6c2c04087884e021a19ec42706790fde21384e0812f0fdc04b425584aa025a311c4271011073e0e780968c3b1c1c04b434d869a025a0d7c427035d10ce219809680a7014c04b411f823e025a2efc5df012d18663d68096897f12fc04b40f781ee025a30ac6c7012d0b5e16b809681a7109c06945eb8bd6025a126c24d012d0b8617080968117022c04b4605903e025a301c875012d17fe3d480968bf3200c04b43418682025a16ac2d5012d17ce43680968b6720c404b459f8fc2025a2a5c7ef012d15263d38096835706ac04b41a5834a025a0d0c1a1012d06a60d4809685e70bcc04b44d589aa025a26ec4dd012d136626c809689b7136c04b4405880a025a0d3c1a7012d150e2a1809689cb152404b446788ce025a236c46d012d11e6213847889bf152c04b446588ca025a234c469012d06c621381b0887b10f404b4435886a025a21cc439012d134e21384de88f7109c3a0447789a6025a204c4270811100e201809687fb0ff404b42f7884e0bda231c42709c90bd6213847681ff109c17a40cb88c6025a04fc42708f5011614985b280870aac13c40418a8a161c3c7403f8182244a006c58b0afd002e21f82c905d2103423683f3012d000e022800d00060104005859f0c4e17cc1b6803f0caa224c1cb86150eda144406587bc807f17cc2cf8627008614d4022803f001a000c020800b029e027c44b83af06c21db41c486050f4e15141e280970c52153c46786230e26203c2fc861d047a06543ff80ff04b5032e06582810bed17ce0068003001617ca2cfc00d0006002c2cf85f38c060e841d38619029e17ca2cfc52902c614a400680030082002c32a83970752185430283610f4e025c49087d5059218742cf81e587e60792021c5ff0e3601040218243051a09aa38dc511001a000c005871b0e4e17dc14081630c4d1c9e0a5871b8bfe153430a800d0006002c1cb86548c8b16442b340978c8a025c0a787308d6f15f42bf86b7104609e413e824b0ee51ade00782490ee609ea322c6450d6e1c6a322c3a70c89)) (q (ReplayFast.packedGroup 6 0x117c3ac84ea80c714fc03141258a760492212c315094d048e29d8122881b09cc212416984de05a204bc467012d082623a8208826704cc20644238b16109a1f7c47110850f9e1f3859682a70f9c0a9435b87ce0d6a1f1c3e707c50f861f383e087cb0f9c1f2406987de01a20a8c15100d105160a2806887a30f44034435786ae01a21aac35500d10f5e1eb806887db0fb403443eb87d601a21ecc3d900d10f4e1e9806887ab0f54034434f869e01a21fdc58900d10e462ca80688707163c034434d8b1a01a20a5c14b00d10cde2c9806885ab052c2c58343084e24e428e8149060e135c022877683131bdc29481eb0dca03940c4846505a9062629481eb0dca03940c4840305aa127c3e641898a52062416ac7030ace0bec33a845b0d820c2c184808100fe181c19a859111b61c2440b8864831314a417d81eb0dca03941fe82d50b3e0b643e6833702d61f8c2598363016e00bc0c483910eaa1aaa0b1c16300d10b5629384b105a90bee07282fb069a1a4219bc013002200242e542fb8e0607ac37280e5066e18e417d83ad00d10cde236830f0e12115446f8211039f073c12a430f8b2208d416742fb8b260c3c34884450acd0a0e22a84ea84571394179843883db02cc0ce41eb875e18e40c5c3a9029f053c03440e583d601a407283a90dc9039607286f703d60e8403440e583161c4407283f30e060fc419d8337066a02cc29582d903da1c24224842f09d612244a784230cea065434886ab030e05fc2e583650eb507b62a984a90d2107ae0c5871101ca0fcc3488703047e1c34140814b0cb1062e05980e50a1221a2072c0b303161c0c22180e4831702cc0c58709089203920c5c18b0cea0cec19b80b301ca10c4227818d0dca08ac0f6863903d609761d386f6845701a411583ad0c7108ae12e822b0d21097603087810d21082611a825483db11c4030890b046a1e1c20c81d283d7203c3ea82f6831702cc22880e5866e0cec214406981ca1a640348733045e0a041fd407180e21dea061c2d90ce501c622982fb1181003e007800701b101a6273807104ba1a640728559050219841c086e7018607b40138209031601a40f54027838205041a18741004e075c23f40c380e21a641c086e70a560a0c1c1818703d501c607288730d32030c39b8293099a175432a806d00e207aa18dc31b03dd07ae0a08343066625a2038c0c30e6e1a6414984cd0baa195438b825d0cfa061c397807103d61b840a3897c80e31a643a081e7063501a634c807100d1030e34c84a508b219840e0814704ba19f4240873308be1a6438b864104ea030c1218883051a214c3a0860d091212d4471872e894b0394240856d0ab2165c34c8873093705041a18333051e0ad2240c69908b208bc1fdc3fb0cc101a634c838100da01a432a83010ff1116614080e4884b1a9c0d187fb0f2d0a9e49c82a6881b04bc212425d81ca0974439440989ca0bcc492425d8d320e041a1871b0216047412e865487f71a643a0871b095e12742e143f5830612a423881f1041613e21c1c6990702082432a810b0f360c1a151c2430546151c311434188de1e9216ec47305b90ba63858608855b05341a0425785b214ac03086e30b4a05f40c282f70d6e0d84066837884ab09cc40d41ed8cc2052418041c18666042438d416984aa050c11240f7904610f2075c2f301d503960728698814309b449d87e904420282072c73502d203dc15680e50cfa17f4294856b096e18340e0818102f61d7c32a41c1855a235439785290ad612dc24480e50cfa089c0e081ed005a086c35341ed8016074c17441c186c614a41b940f782d21cd42fe82ad01ca19f439985290c822354397856711c2070433080f70d6609b4121828d0fd218743be808c81ef190405f82ad0e6614a405986170da21bfc11e80f70892131c3aa88d50ad61cbc244817903f613b4275809503d903de33e85290ad612dc30686ed08da03da0fdc287099607ec3ce41c18e6a05a41568733070617f4072867d044e1fd430688d508261cbc24484550382103416482570fc50e46202839083831cd40b482ad01ca19f446a872f07e607021c8c4df048a14921c1c1690e6a0ab4072867d0e6614a40b58183030205ec397865508aa0d941c186610dce0dec164877b03810e0e05f852c855b14a42e640e58e66104c22f84890966128c25b872f0c1a05d43e580b10592143407287e281ef0d8c294889100621b742a484e505e602ac49280f70ca9070639a84130a52181406884a30dce070212bc3810dcd0706090860c82d3095c0b48641038219f4152c2cf04ff050c1be4255856a0a5435341c182d21cd40e081750e5e1e0c34c41c18c82070438b41698e6a05a438b82570c8209540e0c27f0382190213fc75504fe1aca12bc3a70e2d09560ba85850e5d05a633e8169107a1c5a0f6c063051216b20b4c73511b2238438b816904fe1acc12a82a503da016c02a8301041209e435381d70d31095605986b3047a06340d8893704ae1cbc142825504f10a96113869884ff199434c40ed81da098212ac5230a3a08ec263844901660924125865504aa063429b825b085e0f141c180db05da0e443914255830a015413982b30391082612483fa83db09cc0f681c882d305a40e7c1a50d4d05a6139871702d21acc0f681cf108907b60b587550383031c0a3866082d3) (ReplayFast.packedGroup 6 0x151c042888708d61a6c190869f0cda117c14c879f09220a043e583d70bbe13643278329069a160c15080c907c207a431740858642090c2a3829906c21b8424187a30b060d341f0808502760c1a078c5470d2a16a435080f106a220ca078c6950b521a84107869f048609fc19283170a8e0a643f486e11222098c135826f01e21f2406487d5075e1a3a064c66d0bf61a6c2358491019109fe13f82978d42052c419427f869a1e22107c20f0d2909c621183d884cf0a04350420f841e1a8416a8832841f14a427e4185830a1792104c7890b221a7a0e8c14f0c5d06f6179854902b61d820b7c37706ea0d9419c827882d311341c7415b827e0f8a064c0c908ae056c058841502de0b44286803e82bb153c4a0415b89221184064816f0f9623341de8266820b127c3a240f184de18ba054c0a901c20d7a076c2b507ce0f62074c2431002254a02dc403090d001e02e83ba8007000c082805a8007000c00380f1037a03a413f80ed030a0e4c30040ed800e03c40de80e9095609fc076820908fa060407fc3930d2d03b60a68271028e09fc0de80e9000e1b540a7812f05ee12ac076837d03a20bd417f835b062a04541218306800f053c09782f7095609c4076837d03a203c41b6827f000e056c0ae817d01fe11d4353814d052a0aa410784d3062e0bac1ad82fe81ff09fc0be815b095609c4076837d03a204bc17a80ff09e61a9c157820e81ff12ac13880ed06fa074413f817d025e05a417a40f181e21e5435340ed852e03b2078c12f04fe09c40df80f1000611d417b80ff04c21dfc1cd82ff063e0534188835b062604c43fb431f825e000c17b82ff04e21dfc1ab834f062204c43fb8263063e0c7428b8322873709c43bf827f0daa1c1c0ad814d062209e2130c6650d2903fe0c085650d2903c613080ff037a03c41cd871481ff12c4206812f01fe1f6c130827f073618040bd869689630984097827f030203fc3ed839b0d2d098613086e8881b03a40de426184fe0984288851b06ee00bc06685e102f61a3a130c27f037e09c44a941bd8f2e1a9a02dc27f04e206f402d831104c10f261e4853684ff09fc20644ab83461a9a253c729094e1cb2252c4a50e52129e49b8724894b0f2429b83930e39120637886ef126e1bd223ec6010736178223bc71f01aa18d2162c3650589068620281a10455116611585eb031a114e06d875c82230444171c39f0c55079e2aa847c82c714a40b14111872e053a013c22d0666087428e85a3099a09e4013811103ce07742fb82e310dd113e1c9871e87f718ac40285c4802b14a400a40af815e226216ec18505b90e8e38e8015802a15aa1cac26d066e0fec0a2837d056905ce136823507f60e4415a412f84da069c0b240c18502000635180010cd501b60b980c10ea9009e1258307021e023a000c38100020c5c19086bf0bda0774036831b0e621b5401783950e42051c0a583a30c9500060cf81c10702051c38d814b025e1d041a1811d0c96042c08681d7051e17b44ac8001096e009c1d187208873164445f86a286570a343f4814701190c0e182832b060508de1808278810f08dc04340638122018a218c1950a790fee0a8831087b305140a8808e87af12442af850901610ee638f828105aa19721dac47508710e962a283d50afd0cee0a883008673056c36a4335876e0f8a09ac3910269024e2728361089d014e02980928427014c109432d80a6234a186c0530aa10c2e02985bc80c7014c031407d80a601f2184c0530b59099e02982668077014c01d42fd80a622ba17dc05311c90a0e029877084bb014c2d8420580a6176a0f5c0530b4d067602985ae8313014c2eb408380a6020a0acc3370ad1039608b80d881031224225407f86ae0bfa03dc3b50a4901761dc852480a703940c4870d00ba1c0c0ce805d03d6014c37b830d06160c24040807f00f60e4c1d083a50c261b94179846906aa056418285c1065a01a427b850107ae08120acc46900a61bdc186830b0612020403f807b07260e840ac861283db0bcc17e415985e60d5417e405d8862017431c805304b9017602e86fb00a60e4c37b405d88ca0bcc2a583fd0c0608340f6815907ae023c02e8357060907b617980530dee17ac077808f00ba0c141d0835683d706240598159069a12020acc05307421bda029c0b3086207b402983970df5014e029851f01ca101401b854880a7014c38181890e1a05640cec2830e110566186807b010201fc184830b03da0e5c30983a90dca03942348603033a11dc388405383121c3419c833b00a62514388405383d61b9416c80e50b3e11941fe81ed061a0c2c184808100fe01ec1cb83ad0c2618e411586030c2a014c0ac41ed85f607b438883fb08b10a0e19d833509220a0a0f6c18903d90bee25284530e1207ac372835501ca0bec0ce871107b208942d9419d8312067217dc30d06160c24040807f00f614bc29982fb0e21129622c843106aa01a2240c19d0e2111fe1b086d688b31c24229c30d06160c24040807f00f607ac07286e508a623d422f84550cea025c479445383d61b9407281890e1a0c341858309010201fc03d8489092223cc23283fd0f99113e179838688730d54280443183d61b9217dc3d50c2506260c482fb084f0e8419b42fb85f61c2445a8690826b01a409a8151011e089426a84fe85f70bec33a833b066a)))) (q (q (q (ReplayFast.packedGroup 6 0x21c33640438c9e010c29482668087193c00e82810ace1a8200ec01d0d46161c350883300be051c026401d80be00dc2b680430d3e164435083a10d2a0d84140864f028e00d400e82ab00a2144413d8225117101461b0803512ce25cc2b1868d0baa09e40f185e4806b145c124824b12e6179200ec0430d3e1644350805f07421a5400e82810c9e00d41908177021a259c1ee80bd051e088a01ac05f00861a7c2c886a107421a5400e82810c9e00dc34480510cb61a344908375059a144c05b80cf0eaa17940b58035068501460f08342803b0e8434a866d003a1f5434d401d8d420a0400e864e808701d409b856d00be139c1f380f709ca0bcc0d0805700a20934021405185e613941b484c10a92056c1c3404380be01440d082f309ca00dc2f2821f05ae016428f8523060a013c115860306b60754021895480a3068417984e50c2a03ac03082730bca1b54181830500a20d6a02bc2f3006e02140be8057041103de01b868901ee02d622480b481ef1124263856d00be139c1f381b306fe0be401b86890d1617ec144828701ee1a6c2938817012903de22484c701ee110209bc05f06fe0be401b86890d1617ec21f8075036611cc236869b098e0fcc26480b508820a2407bc2f1012a17442458493065a20b42ab88ce816b131c29a886b0a1618ec12c85e70a0501d627380370d1219b405a88370ada00dc34482f309ca017c03a82910eae036c0d385ea816b19b42b6805f09ce00dc344828500ea02d413d822501ee0e24176816881ef00dc34480db129502d601b86890a3a148c4a5892f02d101d602f80370d12139417980750a42148c12485e90a92089406d875d04fa063407b407584f209ec11281850906070a02fc37f006e1a2429a85fb066e0d341c886a10d461a7c2a7805f087e01d427282f308da1194336869b09221f5c05a84c3026e17bc142819d087a0fc4235840e833b00dc3448535031a058413c823b0a46096c06d8548830b13941c385e90a3e10f40b08278826f17ec01b86890a6a0dfc2a784910fae02d41e2856f0f6617aa05ac5710ae613b409583b30426178c0de4075887e00dc34484c700ea06541224075898e10fc01b86890bf619b4239869b092224fc14482870129017e1c8869f069a1a8c01b86890a6a017c263844900ea06e40ce82ed07e210a203ac05f066e1a841c8869f069a1a8c01b868900ea06141c480db0f6a036c28e8449098e00dc344866d127e0a142da827b031a04dc3b5837d04a901d628e8449098e00dc34485fb05da0e140b4866d127e0a141448287012a110413d84890d36255c03a80ad016a20ca0cec05f066e1a841c8869f069a1a8c0dc82ed006e1a240b48449098e17ec49f8289050e025422084890d361f340ce41698a6a05a20dcc05f030a1d840cec695074e07420c2c3910d3e0d3435183370d42153c468405f866e0d341c8805f05e6139435186a10a9e1a7c01b86890a6a06141f8851f07fa0e1c34d83eb0922249c0f641858c061da422c405f85e61a7c350845f08aa19b434d83fd0a96180c0d281d50502193c18c835700be0c1206fc28901bd05f61b084090dba021209dc13b07c105c616c84650c310216272808482af166c0ff412d86c213942dd4123847a1d743ce8127033a020c2dc859b02e2055a00dc01b0371037e06f8123079604b203ac17d030900760c5801d0d1e102c0d9846b006e1a243aa80b7047a03ec3fe8695073e1a5c1b0837505920b4c16d877b00ea1dac2a442458a6e0f14337422582760cd210cc48f0abe125c102420f880209242924209898217920dbc697072e058a0c5c3af031618ba00ec1470c5d006600c801d036d0256276809509d5081e29a84510ec907fe17d82fc837b15c42b98289079d069e1c6836707c5021e043869e823f0e4408f82b4806f00dc0b3c3a70742074208fc145044901e630482430686081c1954037851a1a5401b807904121a82082c391076903ce1cb8696810b0d840de40798502193c0a583970d2e07a4026c3ad0c5d00de04286a301661a5401b86a1009a1a6c22a849100f204bc336846b019302c43e5850d0592094405b837480f3153c12985fb127e131c467812b01e1013604286a3016600dc350854f0d2a094c34585fb0192090c02684df0a9a24fc26388cf0d2e04ac29c83cd01e21254246820504ba17242ee828b00f207fc0fe842f05de0c9a078c5c709da13ac0fe8095812a0c22026c0c90a5602cc351804d098e03c40c68793085e10ac1f8852506c21a5c177868f05b2253c069827881e314ac131826b04de0a04327810506c203cc078850f0bc904163e487e8809b14ac1fe86270d2e0134137839f0c5d013629583fd0c4e1a5c292836504c618740c681a90cda179417283970f261b6410c816b08ca06dc0a7868f009a18ba064c45f089219b426f81a704da047c13140378d2a00dc06440f1848a168201bc0370a36153429485670e9e0cda01bc52904861fa413c856b11920414488805d04d6059c01b40c98d2a0214351869b019211ac07884550a52090c3f482790ad612244b28579081e24441f8826304d6189c13787c881e31a5429484df102e15e2064c0030c5e03242a6839f0d2d0326136869b048618743be8262810b1a54042854706a216a4133864e810b03c434a85a90d42021434688831065021634a820f0486) (ReplayFast.packedGroup 6 0x1f2a002c2810342067c13481ef002e001436586c704f5005e140822f0c5604b433184e7002e089c01f81a1033e09a41d884890bea09d43268037023d00160028281045e18ac0c0823b07b208440c2820704f200a4016852306f60e9c32e423b850208ce11781e5875a18aa00bc1a10502067c13481ef076204b43318489045e18ac2fa80590fd222040eb86cb07b2023c00b80370c9a09b415a84f503c900de22d803711c508c628b827a845f1a9c0a18185051e09f41178115049609e2117c6a7030a0a3c13e8211029e0a0402c83b70226108c0f7831d0182153c1cb865f030619744308489037200ac0d7422d84860ab2110c2210cad05fe046817e845303043a540d9818210e43a5402980520362113c23d09c1089641284fa80bf04b402f841b114e00bc339421b802a1a0a083c21b0e990076083801c81ef03dc00e4027804e0072111c6ad0039088624d801c8083010400e41398272007210fc3f50039087625f801c84370dc400e42178c0a0072109c6650039022e045801c8423111400e412182420072104c7c30039066e0cd801c840f086c00e42038e020072100c3ef00390346068801c83ff0b2c00e41f784be00720fac693003907ce1ae801c83e325ec00e41ef899a00720f6c5d900390796114801c83c7206400e41e1867e00720efc3330039077641c801c83b7208400e41d990aa00720ebc7c50039075610e801c83a3077400e41cb894600720e1c4a1003907060ec801c837b089c00e41bb83ea00720dcc1f3003901be037801c80d701ac00e41b7896a00720d7c1f10039069e0fb801c8343127400e419f895e00720c0c1810039061e0c3801c833b08b400e40f5851a06ba00ac0f50e8e005438e80f50e8e06743238427054906760ce874701eb03d4420419d833a14a41d3871c80c70a140318300833b0e9c1d1419b880e076a07ac14b07421c7407a801c83230a4c15a418b8a521a9c0a6817b054a0cdc1d4839703061baa0c2c1d70039060e1b089210ebe00c4160417b8492077c11b40518b0e0142083c1ef04e61d7406d8147029a0cc402a8029020d002e294827308160074187817b02fa002c0c6880b056905ee0b5818102f61d543bd82c512bd002e2c3852904e6000c205817d031a06c43ae84a7090207c406d836103a6122425b891d00160dca0bec1c90396018417a41298402080c3ce4127825604a200cc23d01661fb40ca80190ffd039e1d6863101ce166435d40f388e6095a073c0e707421abc1cb86b107521aa429487d512421ad4164844303c9039e1d086af07521aa41d686310aca0eb431883970d620e8435783a90d521394075860b010e03cc07386ba81e70d8428340e785021842061c1ef003901762a6805c814f131c00d40778aaa23da029c669077a0f0403b403d8c56038432f40398a56147c48c80c28037006c0a78038803305d400c805280370e840ca84510a6a081c223842f0b6a142417680db02fa19bc1e2857100361c643d8873e8037081c284853502fa19bc1e28571032a11442da83970a1a00e407d83a9085e0bc42e985b701ce029c079812701b60bb401e83f10742060c390875502d6007411f83b900361c720c1c76d0a8a1f5437a417f86de00720bec19508a216d41cb82070a1a14d401c80fb075210bc17885d30b6e039c05380f3024e00f41f8844707421c9438a86eb0eaa05ac1a0801d00361ca2079c4510ea5006e22881b3003608440fe821503d6174c17882f90692027c275848903ee1074173841e8037245c27782f10696174c2d5801a807303cc01c819508a203842da403981e606542288535048216d43878207085e00e41fc83af05e2173c036859a81e705f407986490502052c31540f382fa1924103850901e618f400e828101ea18aa079c649050218ac079801c82fb111c0508642827709ec13c83f70aee04ec2c140b187e6131c29d84410992011417885d30ba216fc19684eb09da0d2c10b405d82ee1be400e852911aa190c02e85cd0c8d017629488170086102c3168529051a090c3f4885501a20f7c02e83f110a202c2040c529010215aa0bbc3370ace05a600e844507b104d61aa84690269059e45a801c826f04dc1c1856882b712cc00e4137895a0072096c4a9003903fe3b1801c81f314c436940f788e6060c0e940f5870205241a1871b033e075c085811d06361b54367823681e721840e084890e8102f6170801c8143235400e408d82fe0072008c013001200441614087880a0b1a042c53f085901f60c1801c80f301240dd407587f20644456405f909a007202cc22f0039015e118801c80a309cc353829b04420ad2021c26d0006090c14686090fd2023402188d511922442021c0a10b22000c136828d04861fa4046818d098a04bc23d83950c120cf402184a700a212941e480148087000c136828d04861fa404681a30142010c0cd83470a9a03d41198247022a0ba404c86cb00ba06042b081f680a3000c026c3ad0c9501161e3891a808709b403c40358a8a03e200ec01d03161a3a00ec035003a03ca01bc24f01721e6420783c100f900d614b80350d2a007407f4035836e007600e81670d29007600e8789008600dc0a3801d06c200d4026896700a209e413d851102121dac1c5814b06860f8c1058044809b1a84142829306021a8c2a780370d1200740968837127e)) (q (ReplayFast.packedGroup 6 0x3e1b08504800300040b48229000223842b3400180020132005c16d031e1d5407e875c800303043a588d7001e1c8400f800b0d0e1ffc0638000801f002c34380290e7e03043a585290ace238422d8175001e0e5c396400b8452002c47082a480530304050874a801703043a5800b11ad009e0a380048017002c1d08720801703043a5818b01821d2c0de801f05f200841cb800a804306f423681ce803f08a400f868700861af200fc001003e03643a4401f8d7a0a043a582130c96235c05f845f02ea0944286840f09120eb40ac400d829600160028669001a08fc0b1865c801b00340f2400f86c21042006c01f04261942002c00f001a10ec3268663000a199c22a823f0cba1244064401f847e19740078663000a199c22a800d0c9a10ec11e81110cbe007c3ff80b706c219a42948258803f124400b400d800a00343158273003e06f402082af029e1a9c1f3818512de09f40f7851d04961dcc2fb858300aa060410681c8803f003431580030ca206cc11f865d0a5201440b1866b0222197c2b581830912008410b400d800a199c007866308aa003401f81790a1a08f420786510922010c334400d847e19743298027050a0a4c146800d0cd61944088823d00c6197c12683610b76153c00f40278052009a006c0050cce003c0d980b30cc6115411f865d0ca617d41428293051a0c0433586510122044406f80770dfa08f4031879d0eae197c06d80dd06c2152432b8349001a124c14181970615009e013827c805303ec11f865d006a092c12482770bee06f40c080c3005200b4367403584f2009e0c283ad07b100860028667001e198c22a86530222112c058401f82c619a2006c1fb061213c2002c247000a084411983d8800b01640068247003e193401080270ca205cc097826d0006076407481330346054c2318099014600140d381bf09f5009e013823b048d009e11f865d0222197c1b0802100b2091c1ec8005030a06bc0b5886306ed00861808151060202441468651001a19ac123852f020e049c2fa854f050a15cc094808303d61d5c27382270ab2003c331823f0ca61bf410c822f0aba18ac02980a903cd007e00f8247046603fa00fc247045e007c0d98274803f06cc010801f051a18240eb80d30d4e03a2010c01f01fe05940d586a703c9007e007866302ea116c0d9823f0cba007c208828d03b2016411f865d06c60d940f782690bee067c03781a6803f09bc1468243001e08fc32e836b02aa05ba006c00d0cbe0e5c00f400d8526003c331858b0bfe15142be84c301f20bb4268803504d20a9c1a98239001a193421d88c70ef61224164850108f2027417f400d846a15142c5829309a200341ed82a704d206440cf805700d6071c0d3401f829e18ac13883d5073e197a007c25b047e1974295800f003e199c1c88059025a008403e821f0135008600f8667001e03fc0a783d903ae09d200fc0ad001e03c4244855b0042007c08f865109121124273823f0cba14ac32681950036029c26184e90cd61f740da8293074a14640b580d5013e107200fc02101e212542468489015a112427380b3001e1564151814f051a03b4335862b0c9a24fc46780750256009c00f81a7007b05140ef4027878a194c2fa8026804303c424a848d091202b422484e70166003c2ac86530bea0d34335893f119e0a141e2812b027219440a7862b01da193403a8021004f05ac0c3808d0bee0294382865f079a0c3403c830a80430d3433581390ca2090c224801f034e06ec0ef82b1004e034c09e401f8c9a053c31583c50ca617d4033803d014a1c1432f83cd040a0624186830b01c6258c00f8049004100f611f865d015617dc014803c81db01f40de826d035e06140764139814e193408fc07d037a06bc089c18507b103c605684490166003c2fa8113069a03c2089c0ad089202cc2fa811301e319ac2a7893f098e233c276812b03fa03c400d80948227003c14983a50cbe035432b839d04a5035632f823f0cba14ac16c811306f203541714107850a0a4c2f7866a81ff0cec08f40ad847e1974056852306c60d940898139086d02b61fe824d047e1974295820f0a4a092c2fb811105ca248432f409b837a069c1008471065e03fc20e809b0b160892055c1c1049208dc0ce81ae807b14ac11182e511f9003e00783a90cad003e11f865d0a560b640838113027605c41bd80b7001e00f40b5807d030e1d5432685f70ca206b412080ad0156168c13e80d304d500f611f865d05b214ac1bd8171083e11bc239803d0c9a17dc12080ae827708fc32e82d90226041c295837b001e08fc32e852b05b2044c1bd87d5036e070c134812d020e00f42fb86cb0d8e02bc0fc879105220f9201ec23f0cba1f5432f852b05b20dec333802f0b3e05743358293007a1464290813a807b08fc32e852b05ba1d6c326803d0ca1044e11f865d0a56147c1b1836502fe17dc11181b7038609a201ec03d1295041e11f865d05b20dd406ac23f0cba035406685f7011a041a087c24b04f209ec0c28113021e023c0f0837d00d6069a12dc0a10cd109662b583c306f5095e09685f884ab0d842a440f7837a03da129c14f0c55093e0c285f2849b1394088865e848f059c334423f847e09161d0814e84830a1414688370ca108fe1d3862a83ab006c3db8578806f09bc353829503aa0ad200bc25104ca) (ReplayFast.packedGroup 6 0x18f200bc047002e009c31e862d07f600ac1cb863f008e18f4445846d000a037c3dc815f0455005e0238063004e18f4324863f06c2007c31880470c7a116c0d9801707f609d432380590116006400280df055e023c019818504fa077406e83de802f08f400f8491002d018e1cb802a809b063c015801f007616741968358808f0e8401540338a2e084406c402b801a00ac0198177009900ae140814f074e00aa01fc1bd023d00de000801f0616166c03b88cb042a0bea019c14f006a0034069802b0066007c05f87ff02c61aea019c03302c600d43424033829e00d4019802b006e007c22a800100d20be41b681630c4a1b7c35d823d007e011c1f984c7126e1324031819900da0a2404a8489092601c40b5877b02221d52038c163037a06bc0e08071021e15ea038c1ff015e18d2036c541016a1caa023c06902c606f423680e1001a1d740c680bf0eaa05ac0e68047020101a60a78035005a00aa01bc035043604dc342814f026e192401b8137009300b43244037826e05cc35d839100b200041aa800d08ea01e407681f5033e068409a8069018e05441e8820d04161cac17b81f701fa0c1403981c50185006e10d83a102ce1c7a00cc2b501be0c02005c52f047a002c03681568003045c000400381aa09f2000c0030002007c00c8037050205d401380490c8e0e843e8863d0592006c1fd86cf033a02aa024c09d00b2042a01bc019000606cc01b82750502090c08e403780aa000a00ec17508b601c200cc00305020064013863d0c5a06f400dc09f01c500661d080008007000400f801b0136046c00183ad0366192400c809d0e8e027c0f7801d0d76020c13780f5045900760ba81d507521bcc024836104aa01d404980ef0c6a029448c80e9046100663248019006e1aea00cc64901ee08f422d83f3032a006421880850e55006622d8018800700041d6801b01361a1432480a902d6048404e8003037a028a001c01b0136000c35d8273037a05f40c681b10039048634282a50c91047e23681d28153006c04d868500061aec00f80010eaa02dc1d486f30d4e008405482110ef6148c3b7411d81be02aa08dc01b0136009c3248117875a0002088c0b905a1042604c8403015a10d2038c071003103f61df85408137026c3c4401b8002006c3dd40a3813e1a9c051824e8037006c37c80008037044404d8037003603de04f80fd0d4d006e000801f02ea0e84357809b0036042407b4111822e0444000411784e6026c0f1814d01e1044e085800503bd04461d0867881ef130c07b40e181b6038412a872a82170ad406f80f0821315e42888766810b02441b08084820b14a408a40fd814603f200ac01f08aa0052000c09f001a02cc0898279028a1474000811304f209f412580e881a7075c1ec40ab815602a4047400180de0002015c1770c91007e015873d0502007a019c26d00060a3408283d8803f0424019800d00560abc15980df000a023c0c2827d01ba034c06a801f03e60342084c0df000a023c0ef80270602061415a827d01a6035430f801f803e076c2f840e381be001404781ef030a02a413e824b01aa038c36786d5018500ce084809f03de037c00281df011e0614054827d0496035407185f10d9e00cc06141098e32009c1d386428057042419b83ad0212026c19b8643022219fc00186b5072e1c9408585910e76186c1d087190a5201ac0158115842e060a015c1bd0892131c05a8289050e02540a686a70912061401541118212164439d809b066e084c35a8397014e1c941d087190a5201ac1b0807b1211043612181d701be0362085c109066e0eb4013864282131e2438c83a70f121c641228642820f03c400040f7820e20da06cc30701b2023a01ec03d056902ae0558108815302a407b410981b209ea083c285018100ae0dc81af005601ca081c3a90de503de0c28278812f1174379845f0d0a115439e80f70c921174379844908be1a1422a873d074e025c38f4031837a1c7c01880ff019a11dc0a6817b0d4d03fe1d6864880630ad405b871f07b205440a7800d07da041435d810301fe1d54395816b04220d84490820700621a041698072820b090c0d18801053d03fe0a7839f0c91021e1b0814d0286023c108837680f70d8448c80eb012601d427286c7010e01ea07ec099018103e6342801b0d7503c605580a9011d03b623a835507221dd2075c25501d6024a064c36104aa024c204813f0dba0322075c13f019101ce08b807281d3045c08a40058282001206bc0d70009038e08d800481bf052400240cf819e001206ec10d00090366084800481ab047400240d382160012068c56d07cd03262b683e2818f15b423140018afe0002060c57d000102ce1a68000815b136400040ab853a0002054c29b000102961ed800081471374000409f8526000204ec58b0001026e2c380008133150c00040918a8a0002041c5470001005e0ba801680bf14ac02f4079846a0412029c3ff00a501d627280ea802b005439c402d875e00b2037c3d3000101ae29480d080cf00141fd812080b7031405d830a8053074402d40118a561f3c16c835508de145424c8011084a147c014405787aa000202ac281004d014e0e1822280a30584243404d85021c7a024c3970e5501061b184ce805b0eb401686f3006b0a04006402d89c60eb40b140298a561f9200fc181040d))) (q (q (ReplayFast.packedGroup 5 0x202fc05f0001003e00780008113061c000407d80fa000201cc039000102160ad80008107088c0004081811a000203dc0a1000101e6282800080ef08740004075841e0002039c7cf000101c63a6800080df03cc000406d92d60002035c467000101a61fe800080cf119400040638b3e0002030c0890001017605e800080b7032c000405982fe0002027c209000101361018000804b009400040478d8a0002022c2df0001010e0f6800080831b64000403f8fbe000201dc1c3000100de2108000806711bc0004031836e0002015c419000100a620b80008043106c000401f883e000200ec12d0001006e16c8000803311cc00040178a56000200ac0010a560102003c0010a5601bc1b180068003005402386c90002007c00b82810dbe14a432280430db619c40ba84848003005415f82b905760004297801f0d4a0064319823d003a19c400d82bd08820c3c36d401d88b6243200dc015003218cc02386c900560e5c36680170502041436f4015808e00cc010801504c21aba00ac0470042183c01980fb00560004297801f002e0e5c01480150886007400d8679126e139c26380b1037a09cc0c68199008a112c0be848b092605ac02d8754802b011c01080290e3e000401583970e2a183c297801f002e059c38e8015006205d409287ff119a031405d811900b21ba4179803f07d20d141a58123031e00ec01b82890df900fe0158001078a0f1c1e58389009a114a018c021008e00ac1cb8715006619e401883a90dd100c6030803f05e611b402740218042084c01940298502005a010c02b01ce005c010802b003e05d4140803301f60e5c00e8755016e016401886dd00d61efc33b81cb0052136c353403180560e5c39580310de501661d4802a806300ac000825501d6024c02c80db076e1d5c142823080430084073802a804300cc01885290056000400f83970042110c322821b010202c2010c02b072e00cc0188529004201ac33d805908fd00860198529005604541cb802107521baa018c0170f5e00ac1cb801700620a04395403184e606f400b804705020b3c04382af00610166015807b000100ce01586f900b200ac01983ad00ba1d4202cc02b0002007c01980190c621e241cb85910c7e191c00a83a90c6e032400e80b08067005c00c82810c91005e00b8019875a00aa001c00501be077c180808f030a000c0dc4017821a011c00b80270c7a14a40194017802e007c1f980270886006431681bd000a037c0478301030a09f406a81f08033005c00f8019003a1aea00cc017003e05d42bc801d0922138200bc10d002e00642948027006701ac2b581cb00ce0f7a00cc047004e) (ReplayFast.packedGroup 4 0x1411680030a5e00943524005800a004c018803b000a137c00b8193000a137c00b8069099d004e034808309be005c1218525000f0d8c1628043035202040cd8012800b001c00280290dbd001e014802b003a001432480b30d76001c0b5807d0eaa09d405f8112800f02cc0038275013e00f2015c003005302142094005806a0014319801700d20e6436684e506c2149403a824b05020adc06b806c804b08f415e40058ab2001401a4007813201a4035803f00161b1c003400581ce000c002816b0eaa02dc012802100520dd2010c089010201f404c8069002e10cc161804f0042011405680510211009600b878c803b1d4444683610812003a002c0631119000e0018005029e0e5c395836109ca005c1b68087019a01d423b400b802e00dc0268044800b0154001c01d00061aec31287470c92025c002816b00fa1d5434280b90096002a002c64900c600b2001c281000a0074001807d004a00ac0294005803a0094002828104ea003406883a90441014e006827501a20dd411083ab07f50016140806b037a01a401f800501be019404781a50399009600b801b00c6019c03b808101120094162801b002e0b0c14080cf06f5007602e8049002e0234040805b00d2007401086d50502033c3c6808b00890006029800080230044000408d84ae)) (q (ReplayFast.packedGroup 3 0xb12005c009000e07a43dd86bb06da005c00d8039001e033423b800b0122008402c400b800201bc342801b014e1d1c019805e801303fc003c281000b003401386f90036005c490875080070e9c38f400180f60014001828100021c7c1d3814f0c910016006800380f6000c00080550f75000e37c800180f600140018099002e01a412180150a4a001c000808300620022002c00b029e0012009c031007623b2005c01d0006026400580130205008600b83630d8601d4023831c8017005c034806b007e01f403b821700161b0c160401d80aa0012009c099000a01a40338063004210cc040808906c60b0c06680788007) (q (ReplayFast.packedGroup 2 0x12008c0070c92000c00080070012006c03980110e8e131c00980d301f1004e00c801300fa007a007c009029d001600480b300e6006c00b800500e204c4030851f06ca0394011802f00fe0bfc02080f1069e2034060400b8166015c0488151020d0026003800b0e56113c004801b002e01c42b2807300b2) (ReplayFast.packedGroup 1 0xc0a78005000605dc000828100910016006800380f600140138002800b0004140810280072234000c07b001e001c324800300020044004800b05ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2419679 : (runProg 6 (evenMask 217) (s2419679,get4 s2419679 0) p2419679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h22 h26 h28 h30 h44 h58 h60 h64 h80 h90 h93 h96 h110 h125 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2419679 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u7 Z1148 7),(R u121 Z2523 121),Z3913⟩,⟨(R u7 Z316 7),(R u30 (R u26 Z1519 26) 30),(R u101 Z2736 101),Z3994⟩,⟨(R (R (R Z567 u16 16) u28 28) u140 140),Z1867,Z2911,Z4119⟩,⟨Z902,Z2183,(R Z3261 u125 125),Z902⟩⟩,⟨⟨(R Z61 u130 130),(R u96 Z1213 96),Z2591,Z3931⟩,⟨(R u80 (R u71 Z368 71) 80),(R u93 Z1591 93),Z2786,(R Z4015 u22 22)⟩,⟨(R (R Z703 u94 94) u110 110),(R u101 Z1901 101),(R u121 Z2943 121),Z4139⟩,⟨Z947,(R u60 (R u44 Z2235 44) 60),Z3324,Z947⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1251 57),Z2648,Z3953⟩,⟨(R u26 Z454 26),(R u101 (R u65 Z1692 65) 101),Z2805,Z4081⟩,⟨(R u96 (R u80 Z787 80) 96),(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57),Z4158⟩,⟨Z1001,Z2343,Z3601,Z1001⟩⟩,⟨⟨Z187,Z1388,Z2666,Z3973⟩,⟨Z503,Z1756,Z2855,Z4100⟩,⟨(R u65 Z849 65),(R u121 Z2093 121),Z3195,(R u65 Z849 65)⟩,⟨(R u93 Z1064 93),Z2430,Z3703,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1169 71),Z2537,Z3918⟩,⟨(R u71 Z322 71),Z1572,Z2753,(R Z4000 u22 22)⟩,⟨(R u93 Z628 93),(R u37 Z1873 37),(R u57 Z2923 57),Z4124⟩,⟨(R Z911 u90 90),(R Z2218 u108 108),Z3298,(R Z911 u90 90)⟩⟩,⟨⟨(R u65 Z66 65),Z1220,(R Z2615 u179 179),Z3938⟩,⟨(R u1 Z402 1),Z1597,Z2792,Z4038⟩,⟨(R u7 Z723 7),(R u37 Z1910 37),(R u121 Z2978 121),Z4143⟩,⟨Z958,(R u60 (R u44 Z2240 44) 60),Z3353,Z958⟩⟩,⟨⟨Z155,(R u121 (R u93 Z1279 93) 121),(R u60 Z2652 60),Z3958⟩,⟨(R u26 Z460 26),Z1712,Z2813,Z4085⟩,⟨(R u96 (R u80 Z798 80) 96),Z2028,(R u121 Z3039 121),Z4164⟩,⟨Z1017,Z2388,Z3612,Z1017⟩⟩,⟨⟨Z287,Z1392,Z2679,Z3978⟩,⟨Z522,Z1761,Z2863,Z4105⟩,⟨Z859,(R u121 Z2106 121),(R (R (R Z3208 u94 94) u110 110) u125 125),Z859⟩,⟨Z1106,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3820,Z1106⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1182,(R (R Z2565 u58 58) u178 178),Z3922⟩,⟨Z334,(R u96 (R u93 Z1582 93) 96),Z2764,(R Z4006 u22 22)⟩,⟨(R u93 Z641 93),(R u101 Z1889 101),(R u121 Z2930 121),Z4130⟩,⟨Z921,Z2222,(R u96 Z3305 96),Z921⟩⟩,⟨⟨(R u65 Z70 65),Z1224,(R Z2620 u179 179),Z3943⟩,⟨(R u65 Z424 65),(R u96 Z1650 96),Z2796,Z4042⟩,⟨(R u80 (R u71 Z736 71) 80),(R u101 Z1941 101),(R u60 (R u57 Z3001 57) 60),Z4148⟩,⟨Z969,Z2276,Z3385,Z969⟩⟩,⟨⟨Z179,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u60 Z2656 60),Z3963⟩,⟨Z477,Z1734,Z2834,Z4089⟩,⟨(R u96 (R u80 Z804 80) 96),Z2050,(R u57 Z3110 57),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1021,Z2409,Z3645,Z1021⟩⟩,⟨⟨Z293,Z1428,Z2686,Z3985⟩,⟨Z529,Z1787,(R (R Z2885 u64 64) u184 184),Z4110⟩,⟨(R u26 Z873 26),Z2152,(R (R Z3232 u64 64) u191 191),(R u26 Z873 26)⟩,⟨(R Z1124 u94 94),Z2488,Z3868,(R Z1124 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1206 u22 22) u32 32),Z2586,Z3926⟩,⟨(R u80 (R u71 Z362 71) 80),(R u96 Z1586 96),Z2780,(R Z4010 u22 22)⟩,⟨(R u30 Z671 30),(R u101 Z1895 101),(R u121 Z2936 121),Z4134⟩,⟨Z932,(R u44 Z2230 44),Z3317,Z932⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u96 Z1228 96),Z2644,Z3949⟩,⟨(R u26 Z443 26),(R u37 (R u1 Z1666 1) 37),Z2800,Z4046⟩,⟨(R u71 Z745 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57),Z4153⟩,⟨(R (R Z995 u28 28) u148 148),(R u101 Z2320 101),Z3519,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z183,(R (R Z1364 u28 28) u155 155),(R u60 Z2661 60),Z3969⟩,⟨(R Z487 u90 90),Z1752,Z2843,Z4094⟩,⟨(R u65 Z840 65),Z2056,Z3158,(R u65 Z840 65)⟩,⟨(R u93 Z1054 93),Z2418,Z3666,(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z2697 u124 124),Z3990⟩,⟨Z541,Z1818,Z2907,Z4115⟩,⟨(R u26 Z884 26),(R Z2167 u108 108),(R (R Z3236 u64 64) u191 191),(R u26 Z884 26)⟩,⟨(R u7 Z1132 7),(R u57 Z2503 57),Z3900,(R u7 Z1132 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u7 Z1149 7),(R u121 Z2525 121),Z3914⟩,⟨(R u7 (R Z317 u5 5) 7),(R (R u30 (R (R Z1524 u22 22) u29 29) 30) u32 32),(R u101 Z2742 101),Z3995⟩,⟨(R u80 Z573 80),(R Z1868 u108 108),(R u57 Z2919 57),Z4120⟩,⟨Z903,Z2188,(R Z3263 u125 125),Z903⟩⟩,⟨⟨(R u65 Z63 65),Z1215,Z2592,Z3932⟩,⟨(R u80 (R u71 Z369 71) 80),(R u93 Z1592 93),Z2788,(R Z4016 u22 22)⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z4140⟩,⟨Z948,(R u44 Z2236 44),Z3325,Z948⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 (R u93 Z1274 93) 121),(R u60 Z2649 60),Z3954⟩,⟨(R u26 Z456 26),(R u101 (R u65 Z1698 65) 101),Z2806,Z4082⟩,⟨(R u96 (R u80 Z790 80) 96),(R u101 (R u71 Z2000 71) 101),(R u121 Z3036 121),Z4160⟩,⟨Z1005,Z2345,Z3602,Z1005⟩⟩,⟨⟨Z188,Z1389,Z2674,Z3974⟩,⟨Z509,Z1757,Z2856,Z4102⟩,⟨(R u65 Z851 65),(R u121 Z2096 121),(R (R Z3205 u110 110) u125 125),(R u65 Z851 65)⟩,⟨(R u93 Z1067 93),Z2432,Z3754,(R u93 Z1067 93)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1171 71),Z2541,Z3919⟩,⟨(R u71 Z331 71),(R (R Z1574 u29 29) u32 32),Z2754,(R Z4003 u22 22)⟩,⟨(R u93 Z631 93),(R u37 Z1879 37),(R u57 Z2925 57),Z4125⟩,⟨(R Z914 u90 90),(R Z2219 u108 108),(R u96 Z3299 96),(R Z914 u90 90)⟩⟩,⟨⟨(R u65 Z67 65),Z1221,(R Z2616 u179 179),Z3939⟩,⟨(R u65 Z415 65),(R u96 Z1639 96),Z2793,Z4039⟩,⟨(R u7 Z725 7),(R u101 Z1932 101),(R u121 Z2980 121),Z4145⟩,⟨Z961,(R u44 Z2241 44),Z3359,Z961⟩⟩,⟨⟨Z158,(R u121 (R u93 Z1280 93) 121),Z2653,Z3959⟩,⟨Z467,Z1724,Z2815,Z4086⟩,⟨(R u96 (R u80 Z800 80) 96),Z2031,(R u121 Z3040 121),Z4167⟩,⟨Z1018,Z2392,Z3613,Z1018⟩⟩,⟨⟨Z289,Z1393,Z2680,Z3979⟩,⟨Z523,Z1763,(R (R Z2880 u64 64) u184 184),Z4106⟩,⟨Z864,(R u121 Z2109 121),(R (R (R Z3209 u94 94) u110 110) u125 125),Z864⟩,⟨Z1109,Z2469,Z3823,Z1109⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1189,(R (R Z2566 u58 58) u178 178),Z3923⟩,⟨(R u7 Z340 7),(R u96 (R u93 Z1583 93) 96),Z2765,(R Z4007 u22 22)⟩,⟨(R u93 Z644 93),(R u101 Z1890 101),(R u121 Z2932 121),Z4131⟩,⟨Z922,(R u60 (R u44 Z2226 44) 60),(R u96 Z3306 96),Z922⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1225 96),Z2641,Z3946⟩,⟨(R u65 Z427 65),(R u96 (R u80 Z1652 80) 96),Z2797,Z4043⟩,⟨(R u80 (R u71 Z739 71) 80),Z1958,(R u60 (R u57 Z3002 57) 60),Z4149⟩,⟨Z970,(R u37 Z2278 37),Z3386,Z970⟩⟩,⟨⟨Z180,Z1341,Z2657,Z3966⟩,⟨Z479,Z1749,Z2837,Z4090⟩,⟨(R u80 Z806 80),Z2053,(R u57 Z3111 57),(R u80 Z806 80)⟩,⟨Z1022,Z2411,Z3651,Z1022⟩⟩,⟨⟨(R Z295 u69 69),(R u96 Z1437 96),Z2689,Z3986⟩,⟨Z535,Z1799,Z2890,Z4112⟩,⟨(R u26 Z878 26),(R (R Z2164 u108 108) u110 110),(R (R Z3233 u64 64) u191 191),(R u26 Z878 26)⟩,⟨(R Z1126 u94 94),(R u57 Z2490 57),Z3896,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1209,Z2588,Z3927⟩,⟨(R u71 Z364 71),(R u96 Z1588 96),Z2781,(R Z4011 u22 22)⟩,⟨(R u80 Z679 80),(R u101 Z1896 101),(R u121 Z2937 121),Z4135⟩,⟨Z935,(R u60 (R u44 Z2231 44) 60),Z3319,Z935⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1235,Z2645,Z3950⟩,⟨(R u26 Z446 26),(R u37 (R u1 Z1672 1) 37),Z2801,Z4048⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57),Z4154⟩,⟨(R (R Z996 u28 28) u148 148),(R (R Z2325 u110 110) u125 125),Z3522,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z184,(R (R Z1365 u28 28) u155 155),(R u60 Z2662 60),Z3970⟩,⟨Z493,Z1753,Z2845,Z4095⟩,⟨(R u65 Z843 65),Z2061,(R u30 Z3167 30),(R u65 Z843 65)⟩,⟨Z1056,Z2420,Z3670,Z1056⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z2698 u124 124),Z3991⟩,⟨Z546,Z1822,Z2908,Z4116⟩,⟨Z891,(R Z2168 u110 110),(R Z3258 u125 125),Z891⟩,⟨(R u7 Z1135 7),Z2511,(R Z3901 u22 22),(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1165 71),(R u121 Z2529 121),Z3916⟩,⟨(R u71 Z320 71),Z1553,(R u101 Z2745 101),Z3997⟩,⟨(R u80 Z577 80),(R Z1869 u108 108),(R u57 Z2920 57),Z4121⟩,⟨Z906,Z2216,Z3292,Z906⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1217 96),Z2593,Z3935⟩,⟨Z387,(R u93 Z1594 93),Z2790,Z4036⟩,⟨(R u7 Z720 7),Z1905,(R (R u121 Z2945 121) u125 125),Z4141⟩,⟨Z950,(R u60 (R u44 Z2237 44) 60),Z3327,Z950⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1276 121),Z2650,Z3955⟩,⟨(R u26 Z457 26),(R u101 (R u65 Z1703 65) 101),Z2808,Z4083⟩,⟨(R u96 (R u80 Z794 80) 96),Z2025,(R u121 Z3037 121),Z4161⟩,⟨Z1010,Z2382,Z3603,Z1010⟩⟩,⟨⟨Z189,Z1390,Z2676,Z3975⟩,⟨Z512,Z1758,Z2858,Z4103⟩,⟨(R u65 Z853 65),(R u121 Z2100 121),(R (R Z3206 u94 94) u125 125),(R u65 Z853 65)⟩,⟨(R Z1072 u69 69),Z2433,Z3756,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1174 71),(R (R Z2562 u58 58) u178 178),Z3920⟩,⟨(R u71 Z332 71),(R u96 (R u93 Z1580 93) 96),Z2755,(R Z4004 u22 22)⟩,⟨(R u93 Z635 93),(R u37 Z1880 37),(R u57 Z2927 57),Z4128⟩,⟨Z917,(R Z2220 u108 108),(R u96 Z3300 96),Z917⟩⟩,⟨⟨(R u65 Z68 65),(R u96 Z1222 96),(R Z2618 u179 179),Z3940⟩,⟨(R u65 Z418 65),(R u96 Z1641 96),Z2794,Z4040⟩,⟨(R (R Z728 u16 16) u143 143),(R u101 Z1937 101),Z2999,Z4146⟩,⟨Z964,(R u60 (R u44 Z2242 44) 60),Z3382,Z964⟩⟩,⟨⟨Z161,(R u30 (R u26 Z1293 26) 30),Z2654,Z3960⟩,⟨Z470,Z1726,Z2829,Z4087⟩,⟨(R u96 (R u80 Z801 80) 96),Z2033,(R u121 Z3041 121),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1019,Z2394,Z3632,Z1019⟩⟩,⟨⟨Z290,(R u96 Z1425 96),Z2683,(R Z3980 u22 22)⟩,⟨Z525,Z1765,(R (R Z2881 u64 64) u184 184),Z4107⟩,⟨(R u26 Z866 26),Z2117,Z3211,(R u26 Z866 26)⟩,⟨Z1112,(R u80 Z2471 80),Z3854,Z1112⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1201,(R (R Z2567 u58 58) u178 178),Z3924⟩,⟨(R u7 Z344 7),(R u96 Z1584 96),Z2767,(R Z4008 u22 22)⟩,⟨(R Z647 u69 69),(R u101 Z1891 101),(R u121 Z2933 121),Z4132⟩,⟨Z926,(R u44 Z2227 44),(R u96 Z3310 96),Z926⟩⟩,⟨⟨Z87,(R u96 Z1226 96),Z2642,Z3947⟩,⟨Z436,(R u96 (R Z1654 u94 94) 96),Z2798,Z4044⟩,⟨(R u80 (R u71 Z740 71) 80),(R u37 (R u7 Z1962 7) 37),(R u60 (R u57 Z3003 57) 60),Z4151⟩,⟨(R (R Z992 u28 28) u148 148),(R u101 Z2313 101),Z3390,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z181,(R (R Z1362 u28 28) u155 155),(R u60 Z2658 60),Z3967⟩,⟨Z481,Z1750,Z2839,Z4091⟩,⟨(R u1 Z814 1),Z2054,(R u57 Z3116 57),(R u1 Z814 1)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),Z2414,Z3663,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1444 u90 90) u124 124),Z2692,Z3988⟩,⟨Z538,Z1814,Z2896,Z4113⟩,⟨(R u26 Z879 26),(R (R Z2165 u108 108) u110 110),(R (R Z3234 u64 64) u191 191),(R u26 Z879 26)⟩,⟨(R Z1127 u94 94),(R u57 Z2493 57),Z3897,(R Z1127 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u96 Z1210 96),Z2589,Z3928⟩,⟨(R u80 (R u71 Z365 71) 80),(R u96 Z1589 96),Z2783,(R Z4012 u22 22)⟩,⟨(R u80 Z680 80),(R u101 Z1898 101),(R u121 Z2938 121),Z4136⟩,⟨Z944,(R u44 Z2232 44),Z3321,Z944⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 (R u26 Z1239 26) 57),Z2646,Z3951⟩,⟨(R u26 Z450 26),(R u37 (R u1 Z1677 1) 37),Z2803,Z4049⟩,⟨(R u71 Z748 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57),Z4156⟩,⟨Z999,Z2332,Z3545,Z999⟩⟩,⟨⟨Z185,(R (R Z1366 u28 28) u155 155),(R u60 Z2664 60),Z3971⟩,⟨Z496,Z1754,Z2850,Z4096⟩,⟨(R u65 Z845 65),Z2064,(R u30 Z3178 30),(R u65 Z845 65)⟩,⟨(R u93 Z1058 93),Z2421,Z3690,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R u93 Z1497 93) u94 94) u125 125),(R u37 Z2712 37),Z3992⟩,⟨Z548,(R Z1865 u108 108),Z2909,Z4117⟩,⟨Z894,(R (R Z2169 u108 108) u110 110),(R Z3259 u125 125),Z894⟩,⟨(R u7 Z1137 7),(R u121 Z2516 121),(R Z3902 u22 22),(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1167 71),(R u121 Z2532 121),Z3917⟩,⟨(R u71 Z321 71),Z1571,(R Z2748 u125 125),Z3998⟩,⟨(R Z596 u108 108),(R Z1870 u108 108),(R u57 Z2922 57),Z4123⟩,⟨Z909,(R Z2217 u108 108),(R u96 Z3294 96),Z909⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1219 96),Z2594,Z3936⟩,⟨(R u1 Z389 1),(R u93 Z1595 93),Z2791,Z4037⟩,⟨(R u7 Z722 7),(R u37 Z1908 37),(R u121 Z2977 121),Z4142⟩,⟨Z952,(R u60 (R u44 Z2239 44) 60),Z3328,Z952⟩⟩,⟨⟨Z141,(R u121 Z1277 121),Z2651,Z3956⟩,⟨(R u26 Z459 26),(R u101 (R u65 Z1704 65) 101),Z2811,Z4084⟩,⟨(R u96 (R u80 Z796 80) 96),Z2027,(R u121 Z3038 121),Z4163⟩,⟨Z1011,Z2385,Z3610,Z1011⟩⟩,⟨⟨Z247,Z1391,Z2677,Z3976⟩,⟨Z515,Z1760,Z2859,Z4104⟩,⟨(R u65 Z856 65),(R u121 Z2102 121),(R (R (R Z3207 u94 94) u110 110) u125 125),(R u65 Z856 65)⟩,⟨Z1103,Z2435,Z3774,Z1103⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1177,(R (R Z2563 u58 58) u178 178),Z3921⟩,⟨(R u71 (R Z333 u69 69) 71),(R u96 (R u93 Z1581 93) 96),Z2758,(R Z4005 u22 22)⟩,⟨(R u93 Z637 93),(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4129⟩,⟨Z919,(R Z2221 u108 108),Z3304,Z919⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1223 96),(R Z2619 u179 179),(R Z3941 u22 22)⟩,⟨(R u65 Z421 65),(R u96 (R u80 Z1642 80) 96),Z2795,Z4041⟩,⟨(R u80 (R u71 Z733 71) 80),(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60),Z4147⟩,⟨Z966,(R u60 (R u44 Z2243 44) 60),Z3384,Z966⟩⟩,⟨⟨Z163,(R u30 (R u26 Z1305 26) 30),(R u60 Z2655 60),(R Z3961 u22 22)⟩,⟨Z473,Z1728,Z2833,Z4088⟩,⟨(R u96 (R u80 Z803 80) 96),Z2048,(R u57 Z3106 57),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1020,Z2404,Z3644,Z1020⟩⟩,⟨⟨Z292,(R u96 Z1426 96),Z2685,Z3982⟩,⟨Z526,Z1773,(R (R Z2884 u64 64) u184 184),Z4108⟩,⟨Z868,(R u44 Z2128 44),Z3231,Z868⟩,⟨(R Z1123 u94 94),(R (R Z2482 u108 108) u110 110),Z3866,(R Z1123 u94 94)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1203 u22 22) u32 32),Z2583,Z3925⟩,⟨(R u71 Z361 71),(R u96 Z1585 96),Z2770,(R Z4009 u22 22)⟩,⟨Z652,(R u101 Z1892 101),(R u121 Z2934 121),Z4133⟩,⟨Z928,(R u60 (R u44 Z2229 44) 60),(R Z3311 u124 124),Z928⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1227,Z2643,Z3948⟩,⟨Z440,Z1659,Z2799,Z4045⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57),Z4152⟩,⟨(R (R Z994 u28 28) u148 148),(R u101 Z2317 101),Z3430,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z182,(R (R Z1363 u28 28) u155 155),Z2660,Z3968⟩,⟨Z484,Z1751,Z2841,Z4092⟩,⟨(R Z833 u145 145),Z2055,(R u57 Z3117 57),(R Z833 u145 145)⟩,⟨(R u93 Z1051 93),Z2415,Z3665,(R u93 Z1051 93)⟩⟩,⟨⟨(R u7 Z303 7),(R u93 Z1490 93),(R Z2694 u124 124),Z3989⟩,⟨Z540,Z1817,Z2906,Z4114⟩,⟨Z880,(R (R Z2166 u108 108) u110 110),(R (R Z3235 u64 64) u191 191),Z880⟩,⟨(R Z1128 u94 94),(R u57 Z2497 57),Z3898,(R Z1128 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1212,Z2590,Z3930⟩,⟨(R u71 Z367 71),(R u93 Z1590 93),Z2784,(R Z4013 u22 22)⟩,⟨Z683,(R u101 Z1899 101),(R u121 Z2942 121),Z4138⟩,⟨Z945,(R u60 (R u44 Z2233 44) 60),Z3322,Z945⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 (R u26 Z1245 26) 57),Z2647,Z3952⟩,⟨(R u26 Z452 26),(R u37 (R u1 Z1678 1) 37),Z2804,Z4080⟩,⟨(R u71 Z749 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57),Z4157⟩,⟨Z1000,Z2341,Z3551,Z1000⟩⟩,⟨⟨Z186,Z1381,(R u60 Z2665 60),Z3972⟩,⟨Z499,Z1755,Z2853,Z4099⟩,⟨(R u65 Z847 65),Z2086,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u65 Z847 65)⟩,⟨(R u93 Z1060 93),Z2427,Z3701,(R u93 Z1060 93)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R u93 Z1498 93) u94 94) u125 125),(R u101 Z2729 101),Z3993⟩,⟨(R u44 Z550 44),(R Z1866 u108 108),Z2910,Z4118⟩,⟨Z897,Z2170,(R Z3260 u125 125),Z897⟩,⟨(R u7 Z1146 7),(R u121 Z2519 121),Z3906,(R u7 Z1146 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2419679 ok2419679)
