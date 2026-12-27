import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s1982607 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 103366241173652) (lf 7986798647) (lf 141839281831940)) (node (lf 86321931657349) (lf 12101532535098593296452) (lf 3277083) (lf 86321931657349)) (node (lf 6375596055) (lf 6510288921) (lf 3473761) (lf 6375596055)) (node (lf 31339370061861) (lf 15571108036) (lf 31339370061861) (lf 31339370061861))) (node (node (lf 1677860873) (lf 31339638497305) (lf 8523833435) (lf 1677860873)) (node (lf 47832447000599) (lf 6107603027) (lf 3424565) (lf 47832447000599)) (node (lf 123705863938201) (lf 1810525) (lf 3252619) (lf 123705863938201)) (node (lf 15772115115) (lf 9076870068535266164902) (lf 15772115115) (lf 15772115115))) (node (node (lf 3288604689) (lf 12685058205) (lf 17114718399) (lf 3288604689)) (node (lf 31338296188937) (lf 121510330785989) (lf 3547567) (lf 31338296188937)) (node (lf 1351843) (lf 121510330736797) (lf 3506559) (lf 1351843)) (node (lf 3288670225) (lf 8523735087) (lf 3288670225) (lf 3288670225))) (node (node (lf 46730922074131) (lf 140200551833759) (lf 3547567) (lf 46730922074131)) (node (lf 102815008792731) (lf 119311441649815) (lf 3473749) (lf 102815008792731)) (node (lf 56628540153895) (lf 12986944728738600517712) (lf 1884262) (lf 56628540153895)) (node (lf 12282388643) (lf 2056439) (lf 12282388643) (lf 12282388643)))) (node (node (node (lf 1089541) (lf 1499191) (lf 2023639) (lf 1089541)) (node (lf 117108257235077) (lf 2703450) (lf 3391779) (lf 117108257235077)) (node (lf 12819095707) (lf 15101272279) (lf 3408231) (lf 12819095707)) (node (lf 89464347826477860678582280) (lf 15570862244) (lf 89464347826477860678582280) (lf 89464347826477860678582280))) (node (node (lf 92368641532036) (lf 94905178124558541550665754) (lf 17114816699) (lf 92368641532036)) (node (lf 10256777044239291965458) (lf 14430150867) (lf 3359031) (lf 10256777044239291965458)) (node (lf 87650737709102135901454371) (lf 6241869853) (lf 3375485) (lf 87650737709102135901454371)) (node (lf 3288719399) (lf 7047274537) (lf 3288719399) (lf 3288719399))) (node (node (lf 1543675923) (lf 69823216705567) (lf 2080992) (lf 1543675923)) (node (lf 84628054252196339615170568) (lf 121510330671253) (lf 3408201) (lf 84628054252196339615170568)) (node (lf 1384613) (lf 69825498701915) (lf 98967321215016) (lf 1384613)) (node (lf 3691421747) (lf 139654017630382) (lf 3691421747) (lf 3691421747))) (node (node (lf 29138736029701) (lf 5704818693) (lf 3293455) (lf 29138736029701)) (node (lf 1286173) (lf 9076770979996205891734) (lf 3408215) (lf 1286173)) (node (lf 10847144907794660253730) (lf 15101321377) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1482805) (lf 2056419) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10000343173) (lf 855784546461073558) (lf 16577781943) (lf 10000343173)) (node (lf 117110136348821) (lf 13758931085) (lf 3375401) (lf 117110136348821)) (node (lf 18144022470681) (lf 14564368537) (lf 3285391) (lf 18144022470681)) (node (lf 1044931881915941000) (lf 108203214782563847118798886) (lf 1044931881915941000) (lf 1044931881915941000))) (node (node (lf 13758603405) (lf 9224227824150620029082) (lf 761917) (lf 13758603405)) (node (lf 118209782161559) (lf 14430134419) (lf 3506487) (lf 118209782161559)) (node (lf 8338730055520019054755) (lf 6241820701) (lf 3473789) (lf 8338730055520019054755)) (node (lf 11879702695) (lf 1908905) (lf 11879702695) (lf 11879702695))) (node (node (lf 14161191059) (lf 11732696719070832476190) (lf 3260675) (lf 14161191059)) (node (lf 972865490711134356) (lf 990909030104334484) (lf 3539273) (lf 972865490711134356)) (node (lf 12148056197) (lf 69825364451415) (lf 126455112319016) (lf 12148056197)) (node (lf 3959873587) (lf 974899) (lf 3959873587) (lf 3959873587))) (node (node (lf 46732801187861) (lf 14295801989) (lf 3227927) (lf 46732801187861)) (node (lf 8117414157133615939732) (lf 53332287348821) (lf 3539287) (lf 8117414157133615939732)) (node (lf 100617059360931) (lf 1892579) (lf 100617059360931) (lf 100617059360931)) (node (lf 11363464596172608782372) (lf 1859763) (lf 11363464596172608782372) (lf 11363464596172608782372)))) (node (node (node (lf 13221798021) (lf 1107989974220062870) (lf 2056315) (lf 13221798021)) (node (lf 7822230220957683957892) (lf 663569) (lf 3522857) (lf 7822230220957683957892)) (node (lf 53328528744465) (lf 6376104027) (lf 3457393) (lf 53328528744465)) (node (lf 11745452195) (lf 9076870068535266394310) (lf 11745452195) (lf 11745452195))) (node (node (lf 11678236816) (lf 4094124061) (lf 14093884496544902529086) (lf 11678236816)) (node (lf 963857191877664914) (lf 12544200349672429731860) (lf 3244351) (lf 963857191877664914)) (node (lf 1315073083908046852) (lf 121510733455517) (lf 3383707) (lf 1315073083908046852)) (node (lf 16040452263) (lf 1126030764498763946) (lf 16040452263) (lf 16040452263))) (node (node (lf 14161240211) (lf 140200551866551) (lf 3424517) (lf 14161240211)) (node (lf 32437673631771) (lf 103367511432038939215151174) (lf 3342667) (lf 32437673631771)) (node (lf 1368103) (lf 140202833862871) (lf 1523770) (lf 1368103)) (node (lf 12550840499) (lf 811091) (lf 12550840499) (lf 12550840499))) (node (node (lf 117108257235091) (lf 1753287) (lf 3424537) (lf 117108257235091)) (node (lf 2214846487) (lf 5973401625) (lf 3342687) (lf 2214846487)) (node (lf 1035927981531660455) (lf 15504007331) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11363464596172608667668) (lf 8523800679) (lf 11363464596172608667668) (lf 11363464596172608667668))))) (node (node (node (node (lf 1335429) (lf 99517749035156) (lf 7986667575) (lf 1335429)) (node (lf 99516339658901) (lf 12101532535097922191368) (lf 3326235) (lf 99516339658901)) (node (lf 6375858207) (lf 123709622509781) (lf 3490145) (lf 6375858207)) (node (lf 26940786647049) (lf 15571108004) (lf 26940786647049) (lf 26940786647049))) (node (node (lf 2751602697) (lf 1531963) (lf 8523833403) (lf 2751602697)) (node (lf 47832446984211) (lf 5704933395) (lf 3473717) (lf 47832446984211)) (node (lf 123705863905425) (lf 53332555817045) (lf 3449251) (lf 123705863905425)) (node (lf 96768433094796) (lf 1908841) (lf 96768433094796) (lf 96768433094796))) (node (node (lf 9731940489) (lf 1564735) (lf 17114587327) (lf 9731940489)) (node (lf 84626873552489231146975240) (lf 117112149942421) (lf 3227973) (lf 84626873552489231146975240)) (node (lf 12148056227) (lf 1008927827197264028) (lf 3539327) (lf 12148056227)) (node (lf 11879702697) (lf 140203773452463) (lf 11879702697) (lf 11879702697))) (node (node (lf 29139004465171) (lf 1144019321196232862) (lf 3162383) (lf 29139004465171)) (node (lf 102814874558611) (lf 9076798002144061571270) (lf 3490133) (lf 102814874558611)) (node (lf 56628540137507) (lf 12986944728738332016672) (lf 2080894) (lf 56628540137507)) (node (lf 12282388627) (lf 2023651) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 4630585349) (lf 93696104730989123407855654) (lf 2023607) (lf 4630585349)) (node (lf 117110136316053) (lf 1925325) (lf 3195173) (lf 117110136316053)) (node (lf 12819095703) (lf 123709622509721) (lf 3424615) (lf 12819095703)) (node (lf 89464347826477860678565896) (lf 1892455) (lf 89464347826477860678565896) (lf 89464347826477860678565896))) (node (node (lf 1155085) (lf 94905178124558541550600218) (lf 16846250171) (lf 1155085)) (node (lf 100615582834835) (lf 14698586323) (lf 3408183) (lf 100615582834835)) (node (lf 11208532131) (lf 6510321749) (lf 3391869) (lf 11208532131)) (node (lf 4228243499) (lf 860201) (lf 4228243499) (lf 4228243499))) (node (node (lf 82814444134824463330082835) (lf 69823216672815) (lf 3195139) (lf 82814444134824463330082835)) (node (lf 84628054252200188107210760) (lf 990910679573217476) (lf 3424585) (lf 84628054252200188107210760)) (node (lf 99517145063557) (lf 69825498701911) (lf 100066832859176) (lf 99517145063557)) (node (lf 3959857203) (lf 1657385142991847472) (lf 3959857203) (lf 3959857203))) (node (node (lf 46730922074117) (lf 178126521409540) (lf 3326223) (lf 46730922074117)) (node (lf 51129505521691) (lf 9076798002144061472918) (lf 3424599) (lf 51129505521691)) (node (lf 100616656707747) (lf 8302034753247350751392) (lf 100616656707747) (lf 100616656707747)) (node (lf 33538661834773) (lf 2056403) (lf 33538661834773) (lf 33538661834773)))) (node (node (node (lf 13221601413) (lf 1107989974220161190) (lf 16577650871) (lf 13221601413)) (node (lf 117110136283269) (lf 1712209) (lf 3408169) (lf 117110136283269)) (node (lf 53328528793625) (lf 15101272217) (lf 3375473) (lf 53328528793625)) (node (lf 1400875) (lf 108203214755541699262988326) (lf 1400875) (lf 1400875))) (node (node (lf 148437157003280) (lf 9224218816401005428890) (lf 208915397312572) (lf 148437157003280)) (node (lf 118209782145171) (lf 981902380739747986) (lf 3522871) (lf 118209782145171)) (node (lf 1351717) (lf 12839366271999406669852) (lf 3506557) (lf 1351717)) (node (lf 11745452199) (lf 16040943843) (lf 11745452199) (lf 11745452199))) (node (node (lf 10403111059) (lf 11732696719070564040734) (lf 3285391) (lf 10403111059)) (node (lf 972861642219094152) (lf 990910679573102740) (lf 3195211) (lf 972861642219094152)) (node (lf 1482917) (lf 69825364418591) (lf 1474612) (lf 1482917)) (node (lf 3691405331) (lf 1007715) (lf 3691405331) (lf 3691405331))) (node (node (lf 46732801122309) (lf 116561924366468) (lf 3277079) (lf 46732801122309)) (node (lf 8117414157133615939724) (lf 5973401685) (lf 3490139) (lf 8117414157133615939724)) (node (lf 127005875298467) (lf 1925347) (lf 127005875298467) (lf 127005875298467)) (node (lf 11363464596172608782356) (lf 1728691) (lf 11363464596172608782356) (lf 11363464596172608782356)))) (node (node (node (lf 1677795333) (lf 31339772813353) (lf 1040507) (lf 1677795333)) (node (lf 1237015) (lf 6510223377) (lf 3326251) (lf 1237015)) (node (lf 10625473221738958618640) (lf 104576584825608357357961242) (lf 3482023) (lf 10625473221738958618640)) (node (lf 12550791339) (lf 9076870068535266394278) (lf 12550791339) (lf 12550791339))) (node (node (lf 1187857) (lf 4094074909) (lf 14093884496544902398014) (lf 1187857)) (node (lf 1253401) (lf 12544182333624451366932) (lf 3277119) (lf 1253401)) (node (lf 99517145063587) (lf 123709890928845) (lf 3408255) (lf 99517145063587)) (node (lf 16040583343) (lf 1957999) (lf 16040583343) (lf 16040583343))) (node (node (lf 7748434236364146507923) (lf 140200551866543) (lf 3449251) (lf 7748434236364146507923)) (node (lf 32437539397651) (lf 103367511405016791359471638) (lf 3375445) (lf 32437539397651)) (node (lf 56627600613411) (lf 140202699612375) (lf 1736788) (lf 56627600613411)) (node (lf 12148170915) (lf 811059) (lf 12148170915) (lf 12148170915))) (node (node (lf 99516339626131) (lf 1884359) (lf 3473689) (lf 99516339626131)) (node (lf 4228128799) (lf 6510288981) (lf 3375457) (lf 4228128799)) (node (lf 1035927981531652258) (lf 15772442787) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 103915996995733) (lf 8523800663) (lf 103915996995733) (lf 103915996995733))))) (node (node (node (node (lf 1335443) (lf 846776247694688404) (lf 2089207) (lf 1335443)) (node (lf 117108525703317) (lf 12101532535098593296392) (lf 3522845) (lf 117108525703317)) (node (lf 12819112095) (lf 14564384981) (lf 3514795) (lf 12819112095)) (node (lf 89464347826477860678582308) (lf 127558517031076) (lf 89464347826477860678582308) (lf 89464347826477860678582308))) (node (node (lf 2751668233) (lf 94902964506261946789871642) (lf 17114816747) (lf 2751668233)) (node (lf 10256632915856673923090) (lf 6107619411) (lf 3506485) (lf 10256632915856673923090)) (node (lf 1335331) (lf 6510321755) (lf 3187075) (lf 1335331)) (node (lf 103365502861452) (lf 860263) (lf 103365502861452) (lf 103365502861452))) (node (node (lf 10805715081) (lf 69823216705591) (lf 9408965512754617893054) (lf 10805715081)) (node (lf 84628054144109948558278664) (lf 121510599237829) (lf 3342661) (lf 84628054144109948558278664)) (node (lf 12148088997) (lf 1826911) (lf 1245208) (lf 12148088997)) (node (lf 11879653521) (lf 131407344877742) (lf 11879653521) (lf 11879653521))) (node (node (lf 46732801122323) (lf 1144019320927797406) (lf 3211535) (lf 46732801122323)) (node (lf 120409073885339) (lf 8191327264458147414166) (lf 3539285) (lf 120409073885339)) (node (lf 56628540203047) (lf 12986944727638820388896) (lf 117661971955796) (lf 56628540203047)) (node (lf 12550824099) (lf 2023635) (lf 12550824099) (lf 12550824099)))) (node (node (node (lf 2483200005) (lf 93696104730989123407855638) (lf 17114783927) (lf 2483200005)) (node (lf 99516339626117) (lf 15705260236) (lf 3309863) (lf 99516339626117)) (node (lf 14966579351) (lf 14564384921) (lf 3457383) (lf 14966579351)) (node (lf 1044931881915957412) (lf 65427854647335) (lf 1044931881915957412) (lf 1044931881915957412))) (node (node (lf 10537279629) (lf 94905178115550791936065562) (lf 16846119099) (lf 10537279629)) (node (lf 118207768879251) (lf 14295916691) (lf 3424567) (lf 118207768879251)) (node (lf 11476983971) (lf 53332555767837) (lf 3416479) (lf 11476983971)) (node (lf 7449468971) (lf 1908967) (lf 7449468971) (lf 7449468971))) (node (node (lf 10134659219) (lf 69823216672799) (lf 3227907) (lf 10134659219)) (node (lf 84628054252200188107194376) (lf 990910679573217428) (lf 3457353) (lf 84628054252200188107194376)) (node (lf 12148088997) (lf 53332690001951) (lf 1376296) (lf 12148088997)) (node (lf 3557187619) (lf 1007735) (lf 3557187619) (lf 3557187619))) (node (node (lf 46732801155093) (lf 14295867589) (lf 3391763) (lf 46732801155093)) (node (lf 85837127663781805736280084) (lf 9076798001593970114710) (lf 3473751) (lf 85837127663781805736280084)) (node (lf 100617059377319) (lf 1859683) (lf 100617059377319) (lf 100617059377319)) (node (lf 31339638464533) (lf 2056371) (lf 31339638464533) (lf 31339638464533)))) (node (node (node (lf 11074183301) (lf 1107989974220161174) (lf 1908953) (lf 11074183301)) (node (lf 6641530511650192507012) (lf 794705) (lf 3424553) (lf 6641530511650192507012)) (node (lf 53328528777241) (lf 1008925627905638552) (lf 3408241) (lf 53328528777241)) (node (lf 163830319898658) (lf 108203214782563847118569510) (lf 163830319898658) (lf 163830319898658))) (node (node (lf 1302673) (lf 1548349) (lf 2089087) (lf 1302673)) (node (lf 118209782210711) (lf 1744981) (lf 3359035) (lf 118209782210711)) (node (lf 29139809902627) (lf 123709890978005) (lf 3539325) (lf 29139809902627)) (node (lf 12819226795) (lf 16846282987) (lf 12819226795) (lf 12819226795))) (node (node (lf 12013723795) (lf 105015911309487) (lf 3326211) (lf 12013723795)) (node (lf 972865490711134344) (lf 1761367) (lf 3244363) (lf 972865490711134344)) (node (lf 1351813) (lf 12913153249393756520478) (lf 1490998) (lf 1351813)) (node (lf 3959840803) (lf 1007699) (lf 3959840803) (lf 3959840803))) (node (node (lf 86321931657363) (lf 1630279) (lf 3375385) (lf 86321931657363)) (node (lf 8117414155484147122316) (lf 48934106603545) (lf 3277149) (lf 8117414155484147122316)) (node (lf 819750800968704162) (lf 1859747) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 11363446580124630417428) (lf 1126035161941164210) (lf 11363446580124630417428) (lf 11363446580124630417428)))) (node (node (node (lf 2751537157) (lf 31339772813337) (lf 1007707) (lf 2751537157)) (node (lf 47830433718291) (lf 1728595) (lf 3375413) (lf 47830433718291)) (node (lf 10625756950164884652048) (lf 14967087323) (lf 3391859) (lf 10625756950164884652048)) (node (lf 12550758563) (lf 8781695141208057757862) (lf 12550758563) (lf 12550758563))) (node (node (lf 2214731785) (lf 12685107381) (lf 17114816751) (lf 2214731785)) (node (lf 31337759301641) (lf 12544200348022960848916) (lf 3326271) (lf 31337759301641)) (node (lf 11342749859) (lf 123709890928797) (lf 3441023) (lf 11342749859)) (node (lf 1450033) (lf 8523735143) (lf 1450033) (lf 1450033))) (node (node (lf 1220629) (lf 140200551866527) (lf 3482023) (lf 1220629)) (node (lf 50031738724379) (lf 103367511432038939215052822) (lf 3391829) (lf 50031738724379)) (node (lf 30239724216359) (lf 1843297) (lf 1753174) (lf 30239724216359)) (node (lf 12148170899) (lf 679987) (lf 12148170899) (lf 12148170899))) (node (node (lf 117108525670547) (lf 5436399685) (lf 3490073) (lf 117108525670547)) (node (lf 6375612447) (lf 53332287332377) (lf 3408225) (lf 6375612447)) (node (lf 1384489) (lf 15638225093) (lf 1384489) (lf 1384489)) (node (lf 103915996881045) (lf 8523800631) (lf 103915996881045) (lf 103915996881045))))) (node (node (node (node (lf 10872832132) (lf 103366241058964) (lf 2023655) (lf 10872832132)) (node (lf 99516071190661) (lf 12101532535098593280008) (lf 3178785) (lf 99516071190661)) (node (lf 10671579287) (lf 119311441764505) (lf 3359079) (lf 10671579287)) (node (lf 89464347826474012186542088) (lf 15168209060) (lf 89464347826474012186542088) (lf 89464347826474012186542088))) (node (node (lf 83572548509828) (lf 94905178124558541550665770) (lf 17114816731) (lf 83572548509828)) (node (lf 10256777031044749778962) (lf 5839151123) (lf 3522869) (lf 10256777031044749778962)) (node (lf 2617548835) (lf 6241869909) (lf 3219847) (lf 2617548835)) (node (lf 103365905514636) (lf 7047274537) (lf 103365905514636) (lf 103365905514636))) (node (node (lf 11879456905) (lf 69823216705583) (lf 2089185) (lf 11879456905)) (node (lf 84628054252200188107210772) (lf 119311307415701) (lf 3375433) (lf 84628054252200188107210772)) (node (lf 11342749829) (lf 53332690034775) (lf 1277980) (lf 11342749829)) (node (lf 1466419) (lf 139654017663150) (lf 1466419) (lf 1466419))) (node (node (lf 46731190542357) (lf 1613893) (lf 3260687) (lf 46731190542357)) (node (lf 981871590655615122) (lf 9076798002144061571222) (lf 3359063) (lf 981871590655615122)) (node (lf 10846928735012546469922) (lf 15101321437) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 12550824083) (lf 2023603) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 78582687194285503361908741) (lf 93696104703966975552176150) (lf 16577781975) (lf 78582687194285503361908741)) (node (lf 117108525670533) (lf 14832738501) (lf 3326247) (lf 117108525670533)) (node (lf 1318945) (lf 15101272277) (lf 3506535) (lf 1318945)) (node (lf 1044928033423917192) (lf 108203214782563847118798918) (lf 1044928033423917192) (lf 1044928033423917192))) (node (node (lf 10537246853) (lf 9224227824150620029098) (lf 8255152189) (lf 10537246853)) (node (lf 100615985504407) (lf 14698602707) (lf 3473719) (lf 100615985504407)) (node (lf 15235080355) (lf 6510321693) (lf 3441021) (lf 15235080355)) (node (lf 4228243495) (lf 15638257833) (lf 4228243495) (lf 4228243495))) (node (node (lf 12013707411) (lf 11732412989545260630046) (lf 3252619) (lf 12013707411)) (node (lf 119307280507029) (lf 972894631594852500) (lf 3490121) (lf 119307280507029)) (node (lf 11342749829) (lf 69825498701855) (lf 117659019165736) (lf 11342749829)) (node (lf 3557187603) (lf 974931) (lf 3557187603) (lf 3557187603))) (node (node (lf 29139004465157) (lf 13758931077) (lf 3211543) (lf 29139004465157)) (node (lf 8117288054694580748428) (lf 1777753) (lf 3490135) (lf 8117288054694580748428)) (node (lf 127005875314855) (lf 6913024035) (lf 127005875314855) (lf 127005875314855)) (node (lf 33538661720085) (lf 1859795) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 13221666949) (lf 1107986125593821334) (lf 16510681304) (lf 13221666949)) (node (lf 7822122132367603810436) (lf 6510223377) (lf 3457321) (lf 7822122132367603810436)) (node (lf 53328528777233) (lf 1794139) (lf 3441009) (lf 53328528777233)) (node (lf 163831125229611) (lf 128108608643239) (lf 163831125229611) (lf 163831125229611))) (node (node (lf 1433745) (lf 4094124085) (lf 14093884496544902529118) (lf 1433745)) (node (lf 819742003801809042) (lf 12544200349672429731908) (lf 3522875) (lf 819742003801809042)) (node (lf 29139809902597) (lf 123709890977949) (lf 3359103) (lf 29139809902597)) (node (lf 12819226791) (lf 16846250155) (lf 12819226791) (lf 12819226791))) (node (node (lf 14161207443) (lf 105015911309471) (lf 3350935) (lf 14161207443)) (node (lf 1269787) (lf 52232641372183) (lf 3260747) (lf 1269787)) (node (lf 12148056197) (lf 123710025195735) (lf 126456051843126) (lf 12148056197)) (node (lf 12282405043) (lf 1007667) (lf 12282405043) (lf 12282405043))) (node (node (lf 99516071190675) (lf 6912925767) (lf 3408153) (lf 99516071190675)) (node (lf 8117414157133615890572) (lf 6510288983) (lf 3318163) (lf 8117414157133615890572)) (node (lf 1035923583082487970) (lf 15772475619) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 11363464594523139899412) (lf 2023543) (lf 11363464594523139899412) (lf 11363464594523139899412)))) (node (node (node (lf 22541666230281) (lf 31339772715033) (lf 1007675) (lf 22541666230281)) (node (lf 47830836387863) (lf 5839167571) (lf 3391797) (lf 47830836387863)) (node (lf 123705863954585) (lf 14698569883) (lf 3506547) (lf 123705863954585)) (node (lf 15771984035) (lf 9076843046387410583718) (lf 15771984035) (lf 15771984035))) (node (node (lf 5435957257) (lf 12685107357) (lf 17114816703) (lf 5435957257)) (node (lf 31338296188949) (lf 12544200349672429617172) (lf 3350935) (lf 31338296188949)) (node (lf 12148056227) (lf 123709890863261) (lf 3473791) (lf 12148056227)) (node (lf 3288719401) (lf 7449927727) (lf 3288719401) (lf 3288719401))) (node (node (lf 29138736029715) (lf 140200551833775) (lf 3514795) (lf 29138736029715)) (node (lf 10404368998033204142098) (lf 119311441748119) (lf 3424597) (lf 10404368998033204142098)) (node (lf 56628003282983) (lf 53332690051105) (lf 1835104) (lf 56628003282983)) (node (lf 12550856883) (lf 13651140118577370775602) (lf 12550856883) (lf 12550856883))) (node (node (lf 117110136283283) (lf 5973352519) (lf 3522841) (lf 117110136283283)) (node (lf 4228112407) (lf 5973385241) (lf 3440993) (lf 4228112407)) (node (lf 22542605918217) (lf 15637979301) (lf 22542605918217) (lf 22542605918217)) (node (lf 103366241173668) (lf 7986798679) (lf 103366241173668) (lf 103366241173668))))))
set_option maxRecDepth 524288 in
private def p1982607 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8f40ff464188d212ba31fc1e103c6001a31ec09f013a113a31dc3ef059d11e623c84fe8c730fec1a584368c5b08dc31684e30bf905d6203839f073206e40ba44dd89ba032231bc3ad080e0dc41cf8399078605d409585188b5316a41b045af85ea16ba31ac1d70405188612086208c67087c2aa40ed85ea128206cc0d9022203b2313c2ff052a04542d2462183ae18841008015027e189a316c2210c5917660e882450bb21634311457f883e08e42bf463181f20322231c3d907250f0626084630782168a26bc2370aa50cce26b83328bc710c42f183868c5f0dd41c3418b8316049c0c4462d8396148a231c24d049611921b2c1330a59045e08b836486ab0d541508319057102a62e580a8823b118c08e43c1878210e2315c3bd07f210da191c2a106460ae2314c4e708e9189e03d80068c4b06dc0bb4623884617d2310c1d703fd187e1cc839f03720f1a2c5c4370b160b6230cc37108b211b41e583bb07020e641338275050117d61fc83bd08710d3e265851686930d241a785a28a5b00941d5818a85470a8c15c4527892e0a1a0aec3fd02ba0f04105858d0871148e03681f28a43076c09f81fe8a3f116423d451d804a0c042ee451b84d20afa24ac4950a2d14661d68371070514461fe820a88d70fac16641c5847e11aa0e1c1c5038600e21f0c1df042208541f08411045e06740bb450d833a1864146440f85ca0b9c207827a8a0b0dcc1fa44f783ce079400341cd839a073c22644f383be0964214822e89df079411944d387d60b3a267c3f305a108360e4820c873b0e741f183a0897f06841464255847e095222ac4bf08a912f625f84bc893712fc24d448f897e123a241c4bf090500ce27b80328003144400044718a4211c2260c52709a5112e293844a8933130424c400f8a46003a265c523099511462968450825314b4094404b8a5a012a18dc5050635133628284ee89131414267446d8a361462234c51b0a19116628d84cc87bf147c1ef44518a3a0f7a18dc4f3063504a62448128809711b4025403388d200ca007c459001d0006228800088ab1154000448785ee121a12ac1df04a9159e20085668337077c0cd45c783a2171a206c25908191646205859085270a4c1e545cd8bea10ca2e5c0010b9a11ba29cc3310b95103620684290889119e0e781cd026e1132127c467049d112e2258000896f130425b44b58a7212d230ec3750261186e0ce822e8c3310ac1174617833e04c22f7c5ef03e517262e484328c2b02c4172452586a60d442d1446388c600ca243c36104fa0b6208dc0330236118e2318525090d184e0a483888b9708ec03885ca85d705841de839485cb0b941f282ea8c23106c219448b8a4e122a307c1bf03821836128846788ce00ca305c1c90bb1182605682e689430a7c15c42618836128212fc25f04c200e2303c43307aa0ada302c29f05b5172e0f984a18942172c2194603854a0d1c16c44c38a42130a275c4e7098d116e22d84ea8b0715cc24844d98b060ae2144c4d9051118060e4820e8bff0a5c1424105842e08540db81048bfb08dc2da45fb84060fcc16745f986de15b22fbc32b057117d61ea82b88be707240fa4575846e15d22f8c1f50bdf0f7415c45c98b920ae22f6c0a1080608322f5c11506c9177e18085e888ff0c042ef44798a4611e2230c46108fd11962328032892f15a4264445d88ba125a1f6c3ed03fd125629184948bd30a541b245858166085a26ac4d5051113762c284dc8bcf02c417445e5861a105a2efc1150bbd178e13382be8bc30bfc2efc02501990aee03682ba89eb09b41c344d789ea114e144845309ad11f6282847c829f053c1c145dd87560a5414245db8162085a2ecc40102c2082a2ebc06d03f1139e29c84e688cf119c28884ba8bab09b416545d3829e09c41c2435786ae0abc17145d1876a0fd22e7c089059d1736293844a8b97148c297403f850600fc14041218242157a2e4c52f09bf148c26f45c787fa0914106425787ae10ca12ac19b0072038412b82308337066c12a45c585420c9c15e45c386ea0e0a269c4d30511095612a822e84b7096c12e80388b8309142b145bf833a08ca2dec5370a51169619583648a0f169428345bb8816105a2dcc371070116de09f82048b6b107c21945b387c60e0a10cc3e7043104160828038890b1184242413b827607fa2d8c2ab0599116e22d84fe8b570fbc1ba85ab059d16be14f82ba8b3b167426e45ad83ba01dc10045ab80f2001a2d4c4370a6e13ea2d3c1dd0401169629c85128b4700cc14484650a4e134a2d0c213042e042c05c45038a0a140a2cfc311082d167629684fc8b370aa4174459983ba01fc100450b8a46142a2cbc0ab042912ce23084b28b2b0ec41c145378a7214da2c9c50b0a4614f22c8c1d70429163e0838053016d163629e84ad8a4612b22c5c53d0a4613aa2c4c2ab07e9129e23084a68b0f0aa4171449f893e161629684768b07117c252458180f20ab4166457f866210ca2bec133070515ee04882048af310041c883db041d11ae01681a688af00cc22b846a8aef099c15d44e38ad614ba22fc45f09c515d60e581f28a5714b429545738a72141a254c5390951113e00080330896149c232444d8002113c2264571839207ca2b7c52d09b915b60008289089a148426a456b88b612822b4c52d093d159e0b283bf0721) (ReplayFast.packedGroup 6 0x127e24f80c689eb1a442a9444b8816176a0ddc0650895029603980650b960292001c00309ee08fc01881bb0a1913be0a081a484cb050427a425b839217b20ddc19d000613dc11f8031005a0a3412d837b09de10ac0848255037609922bdc13f0af5179e1868278821b008c2ff401f803e032408684648a23091428845bf8ad214ac12b81f280df01bc0e644f7847e039421684f70b7d174e03682b880c3018415145d1838206fc1a445c3865618b215fc32b057d007e08c801f019516f62b785f089df10ac27745a185621822131c331053e0bcc2e4410b8216084c09881b504c5162e09b813508990f061fe83c082f7101c0bd434f83820d3a14bc021052d121e195841b086614a417884e7053e0fec1a5852f09be0adc2998503090d0d3e1d5834e852f0c0414b450787fe141a210c3fb0b150b861ff82e086a310841a8450d83ca14322c2c1bf0ce1004605d80108aef104c2f343a188260e820ddc1bb0771147e09681768a1f099c1c343c58cfe132214bc29702320a1428f80ca83430684119421f843e0f1222dc27705ee10fe14a83a50501103609f8006878b05841e243df81a2034c0228028878b0ea427643c3880a158a1d9c3b1073b0f8c1bbc14907050c561d2827705c3139c2b9865905b50b7e1b683d90aee0e12145c35d036310d42244191875e05bc02bc39f073a0fc402b85a082f70dc430f828b0cbd05b61f982e2829f052428c414b843a08842a540b9874a0ef428740118d3602e40a583b10022051610183f1029d004600180110cda005c0c8838503620dc40bd40b98172112405c85630d360ec40a681450d3605b42a385550ab20914170830f0bf601fc16f42e18ab614642b0857f0b7a188a0b6c16d05bf170c00342c788121a3212fc10904c5063622d82dc8217085c085821282770b6c26683de817302e42a240bf8ade14ac30340b98762111c20280b9029a02fc2af412f8472151a05fc41705de04bc10183f103ba076c00380bf0ba6156a05fc20307e20a5419585d10a5e14cc1c284df0a06099c2d280bf057d04be177805d025e156c35084fd0c4e151c0b6808d000e090409d412f812601fc1638007025e0e120b6c1dd00f6080a05cc4470abe1a6c202841705de0a5405c82790aba05b42b0818d02b209dc1d283ff02920e241c1826706da192c140418d8d36101416f83f10426097c0a4818c85bf101420b84470d3602e418a82df03c60ab4109843f07e90b7e34d85a103c2053c003416d880a05bc1ce839f0786161205cc553080a105c223855f060a156c05c856102de0b8422083c304220ddc32d40b9880a105c177832b052a01b435084fd06c20d14264838b074a1a8c060828704ce05b42ac8647017204cc1c4416d885209640ef840d042608540b682df078a0ecc1fa46a186561a82351c32b052a169427e86a18ade0afc133861288c7118c16d464b8c96131a34fc56303ef111c2af40b985fa072c0fb405380a602e20fbc06d065607da2e8c207040608d40ec8433083e156209dc1db027507de2e881f68d3b0904103469b8aaa041e2a9821d0a8902e608380b8819b01a400d80cc8d3300a406a469781a2004406a46958a9a08842a246938a9a1a4610d85548ba312942b5845f0a5e17320c7c33101d906360c68047031d16160b7837680af078c10981bb0882085c02b83770ba20f1a1d0c1e30b090dde1f88377042611041e342e182de0ebc1d0839b05c20fc410b4219880e0ebc20b421184320842287c27707f60bdc1a5850f07a60f642c5468f804a0c04066457b848215ea341c29506c10ca61de8390860f02c420983070b3509ae194868280c7018c0f9400b801609aa346c305082d1a2e15483050599136619582fd09b10436034805f089502de08680b68bdf07cc2f784328c8304cc1c244f1895215cc1078393013609d417444ed8802028417c827709da0b6c1ee83d9041e19041c944ed880213c427684b308d2083c1ed83928d1311842a1468787ba0b6a33bc41d0c0619dc21946858762105a341c41d08651a06219832509a919fe2b782b68cfb09e420383ad06e20e7c0ba867b82560e0a33cc407075a105a2c9c3bd0b2513ae27582dc8cef14ac27446698cd20d8233ac34d068e168a339c46909c117be02e83210599136603684d90a6a14bc25384df0bdd136603682570866148c1ea84d886a30a941a883fb077a09dc2c54671874e0efc1e5466f88360ef421b446783f2119c0f9466d802200540c743a1875e0e821a7c023053219ac1a783ca8b2717d42c983948a0f0e9413b83bf0a0d029602480a48cd70e9413b8284888702c42f382e507e6110c10a466988b60b62045c08b02a617ea333c29506c5199617482e3021a013405b46638bea0f4c1c7466184ee0e5232fc5190caf195c1c0465d84ce0e0232dc2e1073d19661ec838e8caf0064139465584ee0e3a283c507079518e614a83ab0795141e283838e8a1f0e3c287850b099a14f416c83d50c71194e15483f4825f04bc013c18d031e011c0134651899a143a327c6250b2116362c685f48a031164280464d8282055400345fb840617ec0ee81db08e5192e2b98392881f026c1a2840e8c930fcc166447384e2001a000c20f0416000407f8473014d191e2ac823909ae18842a3464588120c142c3461b83ca186a321c1e701c608c20a2c14503b2)) (q (ReplayFast.packedGroup 6 0x9ca009c2910025148e32b838288270014209451f8cf209ea286c42b0a090a8619382a10b9113ee216814689f30e941d5855089ef028425484e709ed09861908260856714dc25484230566171a27bc6870bd913ce1b1850105090a9618c82a505b11376138808905a512861de83a5071d006600c8006838b071431f837c892f0aac0a382d30112001c132828c86fb0b2c1be83f488870fac215842d028e0b2a037c3130891016602c806e86370a8418d41bb80e606ea196c2f1065910560ec8414821707840854325864a19da208c3f90b250576125815c81670ffc059419387f2064a1e6c3f9079909b611d826c862b0ffc18a43a187fe0e820d0c23f034109961ba8264841b007c1064173882205ca0e7c1db0af501960328145839e07ca05ac0b50071009e1d8814d004e110c0a244738392148a22ac025031106860d0842b0519110e3368026828705341d88142887b1a4c27a854888770c4c33c430b861618521d0c29f05e617c2139c3270865050e2d9868481670bcc13b86050ca20e52009c01304e5016e0eb820302ae050c00380b307420ac402d8590882b08f412fc15303fd06de30286290191016e02d81b704bd104e026864f07410c8e17e806d064601842ed440f86e60e0a1fbc5690b790f8622a84f8839b07340f843d181061a721e7c3f104050f361de85730a6e198a1d7c1dd00ee080a0b4c12702d104c603c813086970d2c17b8682863f14140f380068567103c21d40e7845e039c11942a3810e10320c9c3bd0325042603282a281cf042407341a183ce038c0d0828c82db0f9c0b64075810201d2086c10d0ce9064e2b9853707220f4c31541318112001a082c193026101be18f82b280c701bc0e78062808b104c05880d301a201140824397810e080a136c33104d90e360ef860b0c4a08521c0c3110ac90de60ef822f042606ce0d9851e865b0cb403884a080df162c03781f082f70eb40bd436589f60d82136c071083614e41ee85c882e70de40b9421980fe024c00341c584e2173a0c1c05d0b91052e1388155070d015e2648280803f015c24b814b00ae007c1fb83af0a8a17941c0414b80ae125c10c805704da15341d58693038a0e0421a83cd07a20fdc1d6869f052a0d9431b855b04ea0cac17d84330296186429a8459094e17740c181f086cb0dc41d683cd07a20d942198535094e15f40f8436586420cbc34582c7810a151a136c21900ae14340e28381086a1a7c2a683ab052a066c0d88003061a0fdc1d6837102ea09d4136855b06560bec0a584590cba0a020a5c3cf09c2052a136c2a9010a0fd416781e708e505ce0b9839e80af08642238219003e0fdc02b854f0a8a09ec12ac30d0885015e00f80570a8a0c3433c4057875a08642af855d07ee007c2a2859f0ab60bc41e783cd06e219e42f38399065610f42208057086614bc26f814a80af08d432381b10c86077c02b823101ca0aca0a5c14b056d086622481c50626158c1fc81e98cf2158203ac075000d071600f8544833707a427b41918cca0b3a0c3c14702df1094282414b84ce16e20a3c26d051903e61ba83f480af10a40ef83f4803f015c24b814f003d032e1ae844880af007c2ab8057032208d40d886470a1a077c12c80030c8608c400380e104aa051c0e181c480af02ec1fb80570a9e0c14342405784320ebc0b78056803f03e434f801f02960f3c065855b00da0bf42fb855509ca100425385610c1217ca065c01f0aaa0e0420082c700a70eb42b0401f81f21a7c05d85570d2a007c15a832b0322153411a86470a1a009412c819b07c2026c26e401f8176155c34a83f706ca1054029855b0a9a009418082950cf209ec2b0854f0b36061c154809b026a152c23b851501961614089801e8423026c0ac82430421014e11a86470a1a156c0ef825909e6066c1f082310426147c02983970ca50d9605d85570d2a0fdc20b82ef071a156c2a682c7004a0eac14a854f06e20d921c6c2350c8e14342ad81df04b2066c163838d07c1155e07c8562871b014c118418787520f440f884a50946122422e8285071a061a2a7c55d07fe15822a5c3cd07a215a429585ee85830fbc1608386816f02dc171419181f20f3c1e6869f0322156a1dbc3b7026114360f4842909ef135c2ac44978aaa10042b043818aaa100c2ae41b18476151a0c8c06d06560bf42e440f987fa064407c854b07f2053c2ab419183220fe42b04191870203e41fd80bb07ee06c418484f70322153a02bc3050a1a015a1c0c3f9092e03e41fb8380892f0eb41fb841687031a142a8426184c207c21b2c3d107020e0c1338133050e125c0f840f981f20fec1fc85610aba0eb416340f987f210d42b0855b00da08841e683d106e20eb42e9817b004a0bfc1d582750a72187c25284a308fa122422e85e101920a0c14280f904ce0a6408e8385037e0d9230fc3d103ea182609985188ba70eb41b8855b00da08841e783d105fa05ec01282750bba134426484a70ade182226ec3cf00da0bfc26e85d28c17077c10b4609857607d41338640853709dc17c80a105c1045e14d81168c0f0c3420486848be309dc16c406f80de07e22c6c58d0b29176e2c584d48b9702ac10b451183a21442176c09b05d9165610d860a80930124107413d86ea04f42ca450d858e09e227bc30904f113be07f80c6800708fc0ce800309dd) (q (ReplayFast.packedGroup 6 0x6da1a1c4090ab90b1620084f08357125431c419184ce0e220c3c0cb080a061c2a68685058a0dfa0c3c0cb005215140a98321030e0c7419c8547022a00a42a28239035e0d5c32282770ab9061e1608239030e188431a834304ca08620c3c555080a00a42a281af043e157418281ab030e06421b1c0290a8903ee1a680fb06c50ca61b7815b065106462048305055206421c6c18d0ccd006e13b848906160ffc27680a102c6059400d43038606161a082c42302090e2e19785ea86b70dd40f283f483a7107426a404983a60122175c1330bc503e60f080f880c708ec1358062857b0e9c175421182c2084211ec0530479028e20184e70ae60af43018393014617e200ec3a904ee0584201829f056e136c27084e70ae60af422c86030726028c141836f003a15b21aac3f1070d0ae6181859a81db03b403083e106a908ae17c83a504ee05dc2a4422586f60edc1fa416782ce123c1444123844a0f5c115411f8246047c01c42b3855a001a107c05303ae083a108c01f0c0106ae1f981dd016d05de1de857305c20f34108839481bb06ac23240db81b603742b640af861209e201ac035015d04ae1e183f4803709dc14a8489099a19ac16d82dd00360a9c1a6844e81d30a7c17982b8812b04ac0bb408d81d2025203dc07b011a09041ad424b87fa092a10ec3fd056500ce10e803280a3108c028431b843a0c6a185c301061503461d380d080470eac011436b87f212821aec21d08e50d0e1ae834286d30dac2af41238246157a08fc11f0abd0cde19b855e866b0cd42af43038606157a1b3c3690abd0d661ac855e867f0d9c2af433b8676157a19ec33f0abd0c4e19e855e861f0c4c2af43098612157a09cc30f0abd00362b881f1001a04e21c2c1c703960fd42168558849710e421b824b0a4904161228104839b119c2c5807303990de60f185ca84ab102c186851f04a90dc60f485e702f502be057814c86b714840034089811216aa183c1af060d0d5e2ef85010a390c2e01085fe857b139c2b9846281cf00140ce800301cd0abe0eb805307090a8e18280b6854308ec2b840b7816e0ba213ec38b082509ee1c5838c84c70e2c1bc417b82f6158212dc38b0a9d053e0a7856082e705cc2b041b3871606ca11ec5b90ac105d60ba8560847314642b04217880e15820bcc38b02f105de1c58176841f0e6c2b04201873e15820fac3990ac107661c583c883af0dc42b041af871609ea031c06309a9060e19585b482ff10741504145839608dc0f8414385860fbc1c3405f80be051203ac19b000601d411f814282d310b41464143800603dc078802f01c6001a063c2af05c60d5c1ad84488067028403681c9003e136c27284a909ce129c230825b041e18140fa80c9018e127c0d7803d006609dc2468142815b0ac405682e882af09c40ab83cf070d053634b8698814f083c10580ff014d050e0bf816881a70c3422583f30aed03461df815f0729008e01181c1031101ae035851a819f0ea422a40bf8aea1562059c5650a8d02ae0ed85b680cf019c2a34011802218cc2a6408b840200540ff4087885613ea041c1dd00b7076c00340298052156c188808a805300a4198854702a60f42014c083087600a413d84470ac615841de83130d0a153420b83a308360fe411c86110a5214bc2b9853709be10dc1a2805b010e15741798277042e0e52043c30b0b420b8c0b68555053a155c101816100ba0e5413e82bc80b7020c2238563087615841de841b07f208e430885290a6e10dc21c81030a6211b429784df00520c4c342854d082e0e8c2c283cb03b2054c0e08559010e01dc292824504ce17142ae855500ba016a041c2390abe0cac17d808308120c3433c827b052a07640a983d10ab2151c20f857f0a66140c1b0834505c605b414e81830405020e2af82fb065608e42ae808307460eb42b0829504ee015c1338153010f0ebc3178387000e0fc41cb40838472157424383c30ac609e420b80830ac20dc41cc8441010e19f40eb82150156033c2ab8202810f053428c408386560bec14a855d04ee0e940418057817e015a041c26702a60e2203bc1c1037e168a014c40b0aaa10242ae84070ac20f9c223856306260ef40a184f90a9a0584059809b005201740418077010e151c0038521046a106c1314029840603440698157024600a211cc2350b5a07642ac82390a8e155c1e841d983b208f410081ff0b5a0a8a033c06705fa0cc4113811509fa0cc417e85e8844f15bc29585cc820b074425b84b30416089c0ac810486ff0ec430942178ac209dc1ff81610aaa102c0ac81d7042e026c30284e90ade0a7c15c805d0597054c31a41ad8872040c21b4051848e089c0d68438802b052400a857b06fe1534206855300ba04cc028807900fa151434a854703f21274252856b08fa14bc2be82cb083611fc34f457d8786101c20584090ac215542ae80a10af10dfe2068553002a15f40d842cb802a10cc165857d0a8d0b2e190832f0abe0c3c20b837f059515f603e857b8282001a206c01500fe10322bcc57309520ef41d381610af114e60e485388acb01f4003455782ae1032080c101041915460a3838689c717f427185748a97135420e868086370c6c2b84549898e0a0a27bc18b0312057c31e418f80ce063a277c40309ed127e07d84ee8637028424f4291883a0c9c18d4273883a) (ReplayFast.packedGroup 6 0x3942a340c381c2151a058c0e30a8d02be21a83c6815b11142b140ab84ba158a052c4410ac5026612c8562812f109c2b14095884a158a049c4290ac5007617b801c8003086c000408b87f605da006c1c90019021e20482a280670bd4019402b87fe00aa042c093078502060a0838280ff0fe415e407584360842037c1e501cd000e12a800280d70bfc035406986e6052a000c01f000101962b4808a808f08fc2a3404586be0682021c3590ac500ee28882370952005a01bc3390a8d00d619d85d4805f14ac02f84330b7e095c1e9841d00d207c403f8392805307dc001c06f0005005e24e852900c9000e01a82b506e2032c0d780350ac6000c1798029068615742a98685005e005c1b38614805f153420d85550d2601d2001c03500760cc42a38121064e0c841d28563077a06bc1fc841b00520114342854d0006005c2ae829f04ee05dc2108513068a0d4c1b480770525005e34281af0162034c06a814d036600dc0218047002d000e2a68555087a00bc2ec80030ab900ee2b181af0076011620583430aaa00bc1d9854c805f09dc1de834f005d00ee3428563083600d4014854d0aa600ec2ae80ad008a155427a80758a7217642a3800380061562022c0290aa6106c15a80b10aee18541f9834506ce0114315869700ba026429d8075044d00ee01485530a9a0e941de83f9083602ec14f827706a20d3c2108353005e15540bb84db0a520424074843300e607ac2fc813b014a066c04d812504f500be1de83f908360af4285853d0495000e001823f0242031c05680070102055401781a501ee0cf425f40358ac600d4188830d061e0e0405c8370806b032c2ad8035062602142c082cd05a616c4324846b09ba051c159864d00c6003c11c81b903b100d601a854d07661a1201ac1e90ac602542ac80290aa6106c01a85550b82163201ac3a70ac60ef404a85590052154c0be81b10a8e007c20d840b060e157413b80970b021374003837502820784043810b023e056401a8411072a00e412382490a1200ec295845704d60a2204bc3bd06420cec19a8611051a14a41b9814b0ae60f341ca824302b2084c1bc81e1000d0256014809509ea07a420581df0b3e025c19d8335051a0dcc286814b05820504159409783be102c2c0844309ba0df400384970282021c0ec800e812b158c01485530a8e106c02484ab0a1214ec0f480290aa6007c1de83a70c5617d41a28243012a025c2aa840b03be084c0ac8660812f007c10882d7057902560148553003e0d0c2ae82a906060b9c13a80b1057a1552049c0b90685000629485350952129c00040918626151a045c52b00c9021e0b881990c39020e08b867506c101262b4804880ff049c2b6407b82960aca032c06504e6073426a406783ee04e4057817a80b706fc08e404b828218ba015c3a90ca9005e04a81a2801f0dec0cf83b880130d8c007805b00f605440048017005607fa00bc04b002e05441aa400f801e019c2ad407b801e156a033c1dd001200ac12f405b8176012c007807b012d012e007800906c6156c01580ab009605442d38006809700241b1800f0ab6081c015c2350482019a007c00f02a6080c0ab8082801f003c049807f000e07f40fd8091080a0dd40a1816f0056012a007c00f030e0022007c05b001e16640438206801f133c00782d080b7016c04540b58bbe11e4347405b80fe024c02d409181960022025c1530aa1003e055800f040900ae2138588801307dc004400f82a20aca004c009082a1562004c0b500ba088c2b1802906c6106c0158555081618843238547001e0ad42bf83310a5214d429785730a6e121426f80d9031e157418485bb074607a4342827d07f218ac2a6809706520bfc00480ec801f102c2ad800f00fe024c04880f9000d00ae2b180b504120ff42e080c50186036c2ad804b00fe024c206812f000e076c1ba81050a86188c01540db8afe01ec2a340c3841203142e081d10ac60ff420d83630a5212a429b85ed041610e4311834302b20eec10740b582a6158c06d82cb0aaa0914101820707e6090406185470ab615fc29480b50612087206dc2cb018b00441b140c382720b3419f80b50c8a06bc11c40b58c6a158c1b1855d0aaa074412285ed095a14f4311823881230fcc04880b50566054410140b587e604fc101409184320b0c09f862e810f04fc00c404b8272090402583130122073c1f982ad05a60064102404b8626024409c82cc801f1a7c2a3855b001e00ae09c81e8801f04e4342854d074e0d8c1f48153070e052c1f68267010e06bc11a85590bf6009402e807f000e003c2ec8555021603140ac855d0b36191404d8345032611d424885290186033c088826b00ed003e09280250ab210641f48633021605640968171018a15741d38645068a064c29483f9077a18ac29f8469072209ac1ec83db0a7a14ec2cd809b004a02d40de8181034600ac00780db009617e2062c3f9045502d601283a7077a0fe42cd8645013602d41a2803b0c56064c2a1853f08ea144c29484b708d20f2c1c8839507b609fc219826b018a03ac260811104520374116406386f6185a020c103020100f608d803d00820622000c1c9000204d40f84001839207c42b881370001012629580628003012400041a186320cca005c28500160a0203ac121033601d40018337067a068400341b785ea)))) (q (q (ReplayFast.packedGroup 6 0x6e009855b02720c442a283a5060a157413b82970023115c26280130ab604e4182855d04ee0e9412d829505de002c33a84ea801b004c2ad8139060a157405c8277074a096c14a83110a8a0bbc2aa8011043e0284276801b0a9a0a5c0ac816302ca12c425280270aa6083400e860d08ca135c245800c803b0834020818d01f5005e08a80b4802700741f483e3005a153400980090aa6007c00b8695087a00a4001855d0172008c2b7852b065a0cac2fe8559008e00c200bc01d06da004c016854d0012154c00f802b0a8a00a419582fb052a00cc2ae829f04ee005c011866909ae15bc1a6834701d2042403981ef03d611440e9844d00ee01c41444033802606bc00e83ef07c60db4016854d074e00242a9830d00060b8c2aa83450392058416283648057004c0d7801d07de0f8c1b6802d0a9a00242a9801f00da009417f80390d3e0ef420d826d0066135c0154039852a0cac17f806d003e00ec1a2803905fe00940d7847700460324176855c80770cac036836109fa00e62b7832307ed00ae015855d06120ba4171809b068a0324344843680570ef402d82ff004a0e9c13b821f015600ac1a781b700b209a4030402385f613a403583a0803b00b42a68013074e00242a9801f0072155427a81c902c200ec19582fb052a00f42ca807501fe008c021855d053e09dc00e80170cd209a426b806b0146183c02b849103de0612011c29505f60cac0b083bd083605742d483490ba206ac011404385aa00242a980390aaa00b42a6801309ea058401d82fb052a00f403a809b0b2a03fc19581af0086124c27e851500460d842c283450c1a0b94316830d0a89010e03a859501fe05840e483a7003e15bc295806500ae04242fe806d03de029c307846f08e206140dd84b909220dbc12885730acd00f619583a7095612bc258804900ca015c22e846d0a0601b42c283610b4a03f401e403b8d3e00242a9802d0a9a004c0d780390aaa13d403f855d06120d0c03381610392007c20d858d0076057412680650486156411a80810136010c17482e50a8615041f983eb068a1264118802301ae0a442d140818b1a090c12683bd02c2007c03a8579095a124429e8023086e0f041a2831705c605b41f582b10c3608bc00384bf02aa09bc1c3407f8012154c0e48013005a153414f827705e61a7c1de841b02ba0d3c292842080cf004c016854d035e00242a9801f0956142429d80750136010c2ae827700fe1a7a021c30905ca0d14337804280c3160c27b40578ade0bac1fb4039881600b42a68013074e00242a9801f056a0184145832b05f60a5403385450006157414f82770cd20d341a3803900ae09a400b806b0ade14ac11381090bfa095c0f685f900ee0a242b680718a0e126c0ad8197025101ae13b83a70a1201aa00bc2fb04ee0a541d3832b003e0a7c334801700ca15cc035c4c901a2043201cc2350336024c0ef80990071019e016854d0012154c009840b0442170c26c8559046a024c0184061841200b42a68013074e00242a9801f00521a7c2a28695077a106c036802505fe09b4019819b09ae016c02c80670192026c03882430bea150c29d8431093215bc074806b00c2062c054407183be102c10a406785fe11dc23d856f08ba0bac296405b80b611d429b81ac80b70bfc01286310bc101660df81c1049e04742fa86890bc100ce17f826d00da106c1de801f002e01940bf853708ee124c28a84370872178408180190382016a00cc3a7019e0f2c0af82990b45004e07080530012154c019823b033608d40eb82b505f60a540408383047a148c133801300320a3c05880db01aa043c02e85a50b3a0afa01cc03907e900ce0198133047100ce0f48067006615ac29784a508be085c0eb832b030610cc2ac841907aa08f411c82670282006415b81e705e20fd4158855c806700242a9821703ae0ad40f48067051600cc2eb81f903e205142a28071038e07242ac830d0aaa026404983f5008e00e602c82308067014c0048553042e07a4033828b03ae00b434a843d0bce07d4052805303d2179c0b98217047a08e40aa80190c7e165a018c09904c500b601880090aa600b407185450292053c1d883a505fe00cc2dd869f0612157414f82770116136c0c882ba806706bc0048553046a066c11d85450aaa0e0c1b683e307de00cc2ae83090cca02dc17180b1067e0d9c069403383920bfc036801f053e00cc050827701d210bc09d4031807200c40a483b10c220c84198839d07120e0c1b683ef04ce00b4004855301c61514036814f07620ad40d780130156157418485bb05d20b8c332858f06ce0362055c2770b5e19cc1b54039806200b4004855301c615140368149029e0ec429485350a5e15cc25384df06ba15542dd82ef06120b7c06e855c80631a7c016c0090aa6038c2a2806d0292053c1d882fd06560e9414a802d044e136426484fd0bbe03040c88286805b05241d880090aa608d411d819b081e00b406180c503860a3401881a6805b0a2c00485530336024c11a823b02920ec41c183f1046608c40da80ab0072070c01681a681c700a4303855d05e20a7c0a4814f07620cac13b838904ce0f1421f40e180ce07a206ec27706d5036e079854681b303bc2a340d581ea151a069c0f10a8d00b60168546811f023c2a3407d80fa151a018c0310a8d032e1a08546818b) (q (ReplayFast.packedGroup 5 0x2540ac816b0ab21a542ba849d032606842714033874a06bc2a2800d0012154c009855b04120724083808703e6157424e84a504ee0be4276847d09120c6c277803f093e059408e4031804e0dcc009855b002a01740048553000a0e1c133827105860b2420783b1006201e400380330aaa10f4150856b0a5e00a401ac00d065e021400e84328067102c01481c505160252018c0130ab6005420783b10a9a0e940d7805d0012154c2a2808d0d2a005c012804f009a00c413b821f05f21554141840b09a2143425380be8063004c2ad855d06860ae2013c0130ab6005402e8005051a051c0138143070e0dfc01a8089002f0cbc2a680090aa6151434a8016804f004c2ad807d011e0994003400d8012154c009855b0476066c013807d011e001c132800c804f00242a9819b047608d400280130ab6009c0168031051a051c06582d2806301a4215806f05660c7a016c0370b61009e1f282cd010a0242006c1e5001a10ac0b440238d0a0086042802880370ab400d401d8832107c1ad855880371934160400d808e067403780c50465001600d800d003a0014003400d8026156c1828279001a014c10b81d70cf6080200ec00d0026156c1388155055d00160068053042e004c2ad830504f2075c0fa820103720014156817503c60fd41da80af012e051c11e401b801a053a008c08f01650036009855b02720a541888545060a157412d83a504ee0044006802b0045004600d80130ab604e414a83110a8a0c142ae82ef017a0084335400d85de004c2ad8139060a1574188854504b609dc00e800d041202e404282950022131c26584b509ce0c5427f82db05ba180c1dd838b07ba0f54153834508a600b424084bb0ab2191c06f82530451004617780130ab604e4182855d0622151412d8277003a0e941858010803b027c00e401b8026156c182855d04ee0e9409c829506221514177801b013e009c010830b08ae13140054021804e004c2ad83110a8a0c142ae809f001a082413b83a504b604e414a82ef098e132c27385730a2e180c01083bb071e0e541e5836f00ee059a010c0130ab604e414a83110a8a0bbc26584ff07160e94182825b0aba09dc26384e70c0612d4013809d013e003410480b9010a168c14480210232120c24d84bd09e6037c1298345005a1564323841f024608a40ea8194805b024c04c80ac804f004c2ad83050aba09dc1d2825b02720a54013802b877e131c26585730a2e0e540d483ca804f004c2ad83050aba09dc09c83110046151200dc0130ab60c142ae8277074a096c09c83110a8a0bbc00e801b077e0b84263802388b61474133837f0a990076089834d0719) (ReplayFast.packedGroup 4 0x4c2ad854d074e000420580290006157414a827705ee0c9426a84c30016131c27380690c7e0f7c282809b053a0b6a000c54d0aaa05840048553039210f41d380bb0022003400f80050026156c034801707ce0fcc32483210032001c007801d077610cc29480010ae6198200cc005002201541ef401780d20dcc00b813302821934159858104c204aa00bc069002e0acc0108504802f018c00781b902f1005619a85b08023004401480150a9a0044013831700ba003400485530a8a1a5400b849d094614dc22e846d0d3e106c1de862b0bea040c03b8018802f119c26a401587620e7400485530026156c0088029000a0ec42dd869b001a01742aa8571093a15141d281af004e0aac332869f0aba0ef414d4011800a0214342805d0026156c00a8131002e004200ac0130ab600541ba850f004e004c2ad82ab010a00242a98375070a06bc2a683a700ba00340028031058e031c01a855d0a5e132c22d4031852a153400485530a8a1a5418080250a4e07ca013c0130ab6017400680090aa600c4163807d011e151400380270096099c1d28295027a153434a8301004a0a1c26884c9094e14ac233854a804f004c2ad802706e600541c383a50026156c018808f00fa001c1638027002a0174004855304ce0b0c0198555081618fc07c82250a1a))) (q (ReplayFast.packedGroup 3 0x1512001c011000a004c2ad8003059e18ec155828d04ca01ea001c0110012154c00f80050026156c1338147035e16c40168015074a0c8418e82950c8a157413b845b05ee132c01584ff0105000600680090aa6004c2ad80010a8a000c2a68695001e06bc005855d043e15542058006801f004400280130ab60b4c00d82ce800f0be413b8025074e007c13382710c7e001c28284c709a2132414e82b309ce15cc253846100920b64092802f00be011415280cd0ad9002e0008011000a004c2ad840905520ba4167850500aa09c431f8086800f09dc17c828280070dcc1d88376800300140118011001a00242a9801f000a) (q (ReplayFast.packedGroup 1 0xc0008419085611ac26980950ab20c841338611035e072c294852f0a660e9425a85370996140c028862b068a19142ae834b04ee1494014803f05f2) (ReplayFast.packedGroup 0 0x400281e8800300242a9801f000a004c2ad800d0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1982607 : (runProg 5 (evenMask 217) (s1982607,get4 s1982607 0) p1982607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  intro h32 h36 h54 h56 h58 h60 h62 h92 h96 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u118 := (R u54 Z2753 54)
  have u53 := (R u62 (R u56 (R u54 Z2755 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2764 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2767 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2768 54) 56) 62)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3909 u32 32) u96 96)
  have u67 := (R (R Z3910 u32 32) u96 96)
  have u86 := (R (R (R Z4002 u22 22) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u39 := (R (R Z4068 u32 32) u96 96)
  have u103 := (R (R Z4069 u32 32) u96 96)
  have u114 := (R (R (R Z4073 u32 32) u50 50) u96 96)
  have u124 := (R (R (R Z4076 u32 32) u60 60) u96 96)
  have good : Claims4 f s1982607 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1337 u92 92) u122 122),(R u57 Z3014 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z477,(R u36 Z1839 36),Z3446,Z477⟩,⟨(R u7 Z723 7),(R u36 Z2241 36),Z3761,(R u7 Z723 7)⟩,⟨Z981,(R (R (R u114 Z2588 114) u118 118) u122 122),Z981,Z981⟩⟩,⟨⟨(R u36 Z159 36),Z1408,(R u57 Z3117 57),(R u36 Z159 36)⟩,⟨Z503,(R u57 Z2070 57),Z3566,Z503⟩,⟨Z797,Z2329,Z3854,Z797⟩,⟨(R u86 Z1058 86),Z2645,(R u86 Z1058 86),(R u86 Z1058 86)⟩⟩,⟨⟨(R u7 Z342 7),(R u86 Z1543 86),(R u128 Z3246 128),(R u7 Z342 7)⟩,⟨Z563,Z2148,Z3620,Z563⟩,⟨(R u114 (R u86 Z897 86) 114),Z2373,Z3885,(R u114 (R u86 Z897 86) 114)⟩,⟨(R u56 Z1201 56),(R u56 Z2815 56),(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z444,Z1598,Z3339,Z444⟩,⟨Z628,Z2205,Z3712,Z628⟩,⟨Z926,(R Z2456 u64 64),(R (R Z4074 u32 32) u96 96),Z926⟩,⟨(R u121 Z1276 121),(R u121 Z2935 121),(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨Z35,Z1341,(R u124 (R u121 Z3028 121) 124),Z35⟩,⟨Z481,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39) u53 53),Z3479,Z481⟩,⟨(R u71 Z745 71),(R u124 Z2255 124),Z3786,(R u71 Z745 71)⟩,⟨Z995,(R (R (R u114 Z2593 114) u118 118) u122 122),Z995,Z995⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1470,(R u121 Z3144 121),(R (R Z190 u67 67) u100 100)⟩,⟨(R Z519 u3 3),(R u121 Z2093 121),Z3572,(R Z519 u3 3)⟩,⟨Z833,(R u62 Z2339 62),Z3873,Z833⟩,⟨(R u7 Z1135 7),(R u36 Z2657 36),(R u7 Z1135 7),(R u7 Z1135 7)⟩⟩,⟨⟨(R u1 Z389 1),Z1569,(R u128 (R (R (R Z3314 u96 96) u120 120) u126 126) 128),(R u1 Z389 1)⟩,⟨Z570,Z2161,Z3653,Z570⟩,⟨(R u114 (R u86 Z903 86) 114),Z2385,Z3981,(R u114 (R u86 Z903 86) 114)⟩,⟨(R u57 Z1239 57),(R (R Z2857 u103 103) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨Z454,(R u36 Z1727 36),Z3388,Z454⟩,⟨Z652,Z2220,Z3718,Z652⟩,⟨(R Z940 u3 3),(R u128 Z2471 128),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1288,(R u121 Z2939 121),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1388 u92 92),(R u121 Z3040 121),(R u65 Z63 65)⟩,⟨Z485,(R u101 Z1938 101),Z3508,Z485⟩,⟨Z759,(R u124 Z2265 124),Z3823,Z759⟩,⟨(R Z1022 u92 92),Z2616,(R Z1022 u92 92),(R Z1022 u92 92)⟩⟩,⟨⟨(R u86 Z293 86),Z1496,(R u62 (R u54 Z3178 54) 62),(R u86 Z293 86)⟩,⟨Z529,(R u121 Z2106 121),Z3578,Z529⟩,⟨Z859,(R u62 Z2348 62),Z3877,Z859⟩,⟨(R u71 Z1161 71),(R u124 (R u114 Z2688 114) 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z422 65),(R Z1577 u32 32),Z3323,(R u65 Z422 65)⟩,⟨(R Z595 u92 92),(R Z2168 u122 122),Z3660,(R Z595 u92 92)⟩,⟨(R u86 Z907 86),Z2394,Z3994,(R u86 Z907 86)⟩,⟨(R u57 Z1248 57),(R u57 Z2922 57),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z459,(R u114 Z1758 114),Z3425,Z459⟩,⟨Z701,Z2224,Z3724,Z701⟩,⟨Z954,(R u121 (R u114 Z2516 114) 121),Z954,Z954⟩,⟨(R Z1310 u58 58),(R u121 Z2943 121),(R Z1310 u58 58),(R Z1310 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1392 u92 92),Z3105,(R u65 Z71 65)⟩,⟨Z491,(R u56 (R u36 Z2030 36) 56),Z3515,Z491⟩,⟨Z776,(R u37 Z2278 37),Z3829,Z776⟩,⟨(R u86 Z1050 86),Z2641,(R u86 Z1050 86),(R u86 Z1050 86)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u62 Z1510 62),(R Z3233 u64 64),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z541 u67 67),(R Z2140 u58 58),Z3609,(R Z541 u67 67)⟩,⟨(R (R Z887 u22 22) u50 50),Z2362,Z3881,(R (R Z887 u22 22) u50 50)⟩,⟨(R u71 Z1174 71),(R Z2748 u118 118),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨(R u65 Z431 65),Z1592,Z3332,(R u65 Z431 65)⟩,⟨Z602,Z2191,Z3670,Z602⟩,⟨Z917,Z2414,(R (R Z4050 u32 32) u96 96),Z917⟩,⟨(R u121 Z1268 121),(R u57 Z2926 57),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨Z470,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3434,Z470⟩,⟨(R u7 Z710 7),(R u36 Z2232 36),Z3757,(R u7 Z710 7)⟩,⟨(R Z968 u67 67),(R u121 Z2529 121),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R Z1314 u58 58),(R u57 Z3010 57),(R Z1314 u58 58),(R Z1314 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1338 u92 92) u122 122),(R u57 Z3015 57),(R u65 Z22 65)⟩,⟨Z478,(R u36 Z1842 36),Z3449,Z478⟩,⟨(R u7 Z725 7),Z2250,Z3762,(R u7 Z725 7)⟩,⟨Z982,(R (R (R u114 Z2589 114) u118 118) u122 122),Z982,Z982⟩⟩,⟨⟨(R u36 Z160 36),Z1447,(R u57 Z3118 57),(R u36 Z160 36)⟩,⟨Z509,(R u57 Z2074 57),Z3568,Z509⟩,⟨Z802,Z2330,Z3861,Z802⟩,⟨(R (R u86 Z1125 86) u118 118),Z2647,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z1553,(R u128 Z3247 128),(R u71 Z361 71)⟩,⟨Z567,Z2152,Z3635,Z567⟩,⟨(R u114 Z899 114),(R Z2379 u126 126),Z3886,(R u114 Z899 114)⟩,⟨(R u86 Z1209 86),Z2850,(R u86 Z1209 86),(R u86 Z1209 86)⟩⟩,⟨⟨Z446,(R Z1603 u96 96),Z3382,Z446⟩,⟨Z631,Z2217,Z3713,Z631⟩,⟨Z932,(R Z2460 u64 64),(R (R Z4078 u32 32) u96 96),Z932⟩,⟨(R u121 Z1277 121),(R u121 Z2936 121),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1363,(R u124 (R u121 Z3029 121) 124),(R u1 Z39 1)⟩,⟨Z482,(R u101 Z1892 101),Z3489,Z482⟩,⟨(R u71 Z748 71),Z2256,Z3787,(R u71 Z748 71)⟩,⟨Z996,Z2594,Z996,Z996⟩⟩,⟨⟨Z247,Z1471,(R u121 Z3149 121),Z247⟩,⟨Z522,(R u121 Z2096 121),Z3574,Z522⟩,⟨(R u65 Z840 65),(R u62 Z2341 62),Z3874,(R u65 Z840 65)⟩,⟨(R u7 Z1143 7),(R u56 (R u36 Z2666 36) 56),(R u7 Z1143 7),(R u7 Z1143 7)⟩⟩,⟨⟨Z410,Z1571,Z3319,Z410⟩,⟨Z571,(R Z2164 u122 122),Z3654,Z571⟩,⟨Z904,Z2388,Z3982,Z904⟩,⟨(R u57 Z1242 57),(R (R u56 Z2884 56) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z455,(R (R (R Z1737 u33 33) u38 38) u50 50),Z3390,Z455⟩,⟨Z656,Z2221,Z3719,Z656⟩,⟨Z945,Z2483,Z945,Z945⟩,⟨Z1294,(R u121 Z2940 121),Z1294,Z1294⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1389 u92 92),(R u121 Z3041 121),(R u65 Z68 65)⟩,⟨Z486,Z2011,Z3509,Z486⟩,⟨Z765,(R u124 Z2268 124),Z3826,Z765⟩,⟨Z1023,Z2618,Z1023,Z1023⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1498,(R (R u62 (R Z3181 u58 58) 62) u64 64),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z535,(R Z2112 u97 97),Z3579,Z535⟩,⟨Z864,(R Z2351 u38 38),Z3878,Z864⟩,⟨(R u71 Z1167 71),(R u101 Z2738 101),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z424 65),(R Z1578 u32 32),Z3324,(R u65 Z424 65)⟩,⟨(R Z596 u92 92),(R Z2169 u122 122),Z3663,(R Z596 u92 92)⟩,⟨(R u114 (R u86 Z908 86) 114),Z2401,(R (R Z4019 u32 32) u96 96),(R u114 (R u86 Z908 86) 114)⟩,⟨(R u57 Z1251 57),(R u57 Z2923 57),(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z460,(R (R Z1760 u97 97) u100 100),Z3427,Z460⟩,⟨Z702,(R u36 Z2225 36),Z3739,Z702⟩,⟨Z958,(R u121 (R u114 Z2519 114) 121),Z958,Z958⟩,⟨(R Z1311 u58 58),(R u121 Z2944 121),(R Z1311 u58 58),(R Z1311 u58 58)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1396,(R u62 (R u57 Z3106 57) 62),(R u36 Z156 36)⟩,⟨Z493,(R u56 Z2031 56),Z3525,Z493⟩,⟨(R Z779 u32 32),Z2299,Z3830,(R Z779 u32 32)⟩,⟨(R u86 Z1051 86),Z2642,(R u86 Z1051 86),(R u86 Z1051 86)⟩⟩,⟨⟨Z334,(R u62 Z1519 62),(R Z3234 u64 64),Z334⟩,⟨Z546,(R Z2141 u58 58),Z3610,Z546⟩,⟨Z892,Z2366,Z3882,Z892⟩,⟨(R u71 Z1175 71),Z2806,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z436,Z1594,Z3333,Z436⟩,⟨Z605,Z2194,Z3707,Z605⟩,⟨Z921,Z2420,(R (R Z4070 u32 32) u96 96),Z921⟩,⟨(R u121 Z1270 121),(R u57 Z2927 57),(R u121 Z1270 121),(R u121 Z1270 121)⟩⟩,⟨⟨Z472,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3436,Z472⟩,⟨(R u7 Z713 7),(R u36 Z2234 36),Z3758,(R u7 Z713 7)⟩,⟨(R Z969 u67 67),(R u121 Z2532 121),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1320,(R u57 Z3011 57),Z1320,Z1320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1339 u122 122),(R u124 (R u121 Z3026 121) 124),(R u65 Z31 65)⟩,⟨Z479,(R u36 Z1843 36),Z3458,Z479⟩,⟨(R u71 Z739 71),(R u124 Z2252 124),Z3763,(R u71 Z739 71)⟩,⟨Z992,(R (R u114 Z2591 114) u122 122),Z992,Z992⟩⟩,⟨⟨(R u36 Z161 36),Z1468,(R u121 Z3142 121),(R u36 Z161 36)⟩,⟨(R Z514 u3 3),(R u57 Z2076 57),Z3569,(R Z514 u3 3)⟩,⟨Z811,(R u62 Z2332 62),Z3866,Z811⟩,⟨(R (R u86 Z1127 86) u118 118),(R u56 (R u36 Z2653 36) 56),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩⟩,⟨⟨(R u71 Z365 71),Z1566,Z3263,(R u71 Z365 71)⟩,⟨Z568,Z2154,Z3641,Z568⟩,⟨(R u86 Z901 86),Z2382,(R (R Z3945 u32 32) u96 96),(R u86 Z901 86)⟩,⟨(R u86 Z1220 86),(R (R Z2855 u103 103) u120 120),(R u86 Z1220 86),(R u86 Z1220 86)⟩⟩,⟨⟨Z450,(R Z1604 u96 96),Z3384,Z450⟩,⟨Z635,Z2218,Z3715,Z635⟩,⟨Z935,(R Z2461 u64 64),Z4132,Z935⟩,⟨(R u121 Z1279 121),(R u121 Z2937 121),(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1364,(R u121 Z3038 121),(R u1 Z43 1)⟩,⟨Z483,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3505,Z483⟩,⟨(R u71 Z749 71),(R u124 Z2259 124),Z3789,(R u71 Z749 71)⟩,⟨(R Z1018 u92 92),Z2614,(R Z1018 u92 92),(R Z1018 u92 92)⟩⟩,⟨⟨(R u86 Z287 86),Z1472,(R u121 Z3150 121),(R u86 Z287 86)⟩,⟨Z523,(R u121 Z2100 121),Z3575,Z523⟩,⟨(R u65 Z849 65),Z2342,Z3875,(R u65 Z849 65)⟩,⟨(R u7 Z1145 7),(R u124 (R u114 Z2675 114) 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩⟩,⟨⟨(R u65 Z415 65),Z1572,Z3321,(R u65 Z415 65)⟩,⟨Z572,(R Z2166 u122 122),Z3656,Z572⟩,⟨(R u114 Z905 114),Z2389,(R (R Z3984 u32 32) u96 96),(R u114 Z905 114)⟩,⟨(R u57 Z1244 57),(R u57 Z2919 57),(R u57 Z1244 57),(R u57 Z1244 57)⟩⟩,⟨⟨Z456,(R u114 Z1755 114),Z3403,Z456⟩,⟨Z675,Z2222,Z3721,Z675⟩,⟨Z948,Z2488,Z948,Z948⟩,⟨Z1302,(R u121 Z2941 121),Z1302,Z1302⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1390 u92 92),(R u128 (R u124 Z3095 124) 128),(R u65 Z69 65)⟩,⟨Z487,(R u56 (R u36 Z2028 36) 56),Z3510,Z487⟩,⟨Z771,(R Z2271 u100 100),Z3827,Z771⟩,⟨(R (R (R Z1046 u5 5) u22 22) u53 53),Z2619,(R (R (R Z1046 u5 5) u22 22) u53 53),(R (R (R Z1046 u5 5) u22 22) u53 53)⟩⟩,⟨⟨(R u71 Z320 71),Z1500,Z3211,(R u71 Z320 71)⟩,⟨Z538,Z2117,Z3589,Z538⟩,⟨Z866,Z2356,Z3879,Z866⟩,⟨(R u71 Z1169 71),(R u101 Z2740 101),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R u65 Z427 65),Z1590,Z3327,(R u65 Z427 65)⟩,⟨(R Z597 u92 92),Z2170,Z3665,(R Z597 u92 92)⟩,⟨(R u114 (R u86 Z909 86) 114),(R Z2404 u39 39),(R (R Z4035 u32 32) u96 96),(R u114 (R u86 Z909 86) 114)⟩,⟨(R u57 Z1253 57),(R u57 Z2924 57),(R u57 Z1253 57),(R u57 Z1253 57)⟩⟩,⟨⟨Z467,Z1765,Z3432,Z467⟩,⟨Z703,Z2227,Z3746,Z703⟩,⟨(R Z964 u67 67),(R u121 (R u114 Z2523 114) 121),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R Z1312 u58 58),(R (R u121 Z2945 121) u122 122),(R Z1312 u58 58),(R Z1312 u58 58)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z1397,(R u62 (R u57 Z3111 57) 62),(R u36 Z157 36)⟩,⟨Z497,Z2064,Z3563,Z497⟩,⟨(R Z782 u32 32),(R u101 Z2304 101),Z3835,(R Z782 u32 32)⟩,⟨(R u86 Z1054 86),Z2643,(R u86 Z1054 86),(R u86 Z1054 86)⟩⟩,⟨⟨(R u7 Z339 7),(R u86 Z1531 86),(R u128 Z3239 128),(R u7 Z339 7)⟩,⟨Z554,(R Z2142 u58 58),Z3612,Z554⟩,⟨(R u114 Z894 114),Z2368,Z3883,(R u114 Z894 114)⟩,⟨Z1182,(R u56 Z2811 56),Z1182,Z1182⟩⟩,⟨⟨Z440,Z1595,Z3335,Z440⟩,⟨Z609,Z2195,Z3708,Z609⟩,⟨Z922,Z2435,(R (R Z4071 u32 32) u96 96),Z922⟩,⟨(R u121 Z1271 121),(R u57 Z2928 57),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z473,(R u36 Z1819 36),Z3437,Z473⟩,⟨(R u7 Z714 7),Z2236,Z3759,(R u7 Z714 7)⟩,⟨Z970,(R u114 Z2570 114),Z970,Z970⟩,⟨Z1331,(R u57 Z3012 57),Z1331,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R Z1340 u92 92) u122 122),(R u124 (R u121 Z3027 121) 124),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z480,(R u36 Z1844 36),Z3469,Z480⟩,⟨(R u71 Z742 71),Z2253,Z3784,(R u71 Z742 71)⟩,⟨Z994,(R (R (R u114 Z2592 114) u118 118) u122 122),Z994,Z994⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1469,(R u121 Z3143 121),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z515 u3 3),(R u57 Z2080 57),Z3570,(R Z515 u3 3)⟩,⟨(R u1 Z814 1),(R u62 Z2335 62),Z3868,(R u1 Z814 1)⟩,⟨(R (R u86 Z1128 86) u118 118),(R u56 Z2654 56),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩⟩,⟨⟨(R u71 Z366 71),Z1568,(R u128 (R u124 Z3296 124) 128),(R u71 Z366 71)⟩,⟨Z569,Z2158,Z3652,Z569⟩,⟨(R u86 Z902 86),Z2383,(R (R Z3965 u32 32) u96 96),(R u86 Z902 86)⟩,⟨Z1235,(R (R Z2856 u103 103) u120 120),Z1235,Z1235⟩⟩,⟨⟨Z453,Z1712,Z3386,Z453⟩,⟨(R Z647 u69 69),Z2219,Z3716,(R Z647 u69 69)⟩,⟨(R Z938 u3 3),(R u128 Z2464 128),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z1280 121),(R u121 Z2938 121),(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨Z61,Z1365,(R u121 Z3039 121),Z61⟩,⟨Z484,(R u101 Z1936 101),Z3506,Z484⟩,⟨Z758,(R u124 Z2261 124),Z3791,Z758⟩,⟨(R Z1020 u92 92),Z2615,(R Z1020 u92 92),(R Z1020 u92 92)⟩⟩,⟨⟨(R u86 Z290 86),Z1495,(R u62 Z3168 62),(R u86 Z290 86)⟩,⟨Z525,(R u121 Z2102 121),Z3577,Z525⟩,⟨(R u65 Z853 65),(R u62 Z2345 62),Z3876,(R u65 Z853 65)⟩,⟨(R u7 Z1146 7),(R u124 Z2682 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z421 65),(R Z1574 u32 32),Z3322,(R u65 Z421 65)⟩,⟨Z576,(R Z2167 u122 122),Z3658,Z576⟩,⟨(R u114 Z906 114),Z2392,Z3991,(R u114 Z906 114)⟩,⟨(R u57 Z1245 57),(R u57 Z2921 57),(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z457,(R u114 Z1757 114),Z3424,Z457⟩,⟨Z700,Z2223,Z3722,Z700⟩,⟨Z952,(R u57 Z2503 57),Z952,Z952⟩,⟨Z1305,(R u121 Z2942 121),Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z1391 u92 92),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u65 Z70 65)⟩,⟨Z488,(R u36 Z2029 36),Z3512,Z488⟩,⟨Z773,Z2276,Z3828,Z773⟩,⟨(R (R (R Z1047 u5 5) u22 22) u53 53),Z2624,(R (R (R Z1047 u5 5) u22 22) u53 53),(R (R (R Z1047 u5 5) u22 22) u53 53)⟩⟩,⟨⟨(R u71 Z321 71),(R u62 Z1507 62),(R Z3232 u64 64),(R u71 Z321 71)⟩,⟨(R Z540 u67 67),(R Z2138 u58 58),Z3596,(R Z540 u67 67)⟩,⟨Z878,Z2359,Z3880,Z878⟩,⟨(R u71 Z1172 71),(R u101 Z2746 101),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R u65 Z428 65),Z1591,Z3328,(R u65 Z428 65)⟩,⟨Z599,Z2188,Z3666,Z599⟩,⟨(R u114 Z910 114),Z2409,Z4045,(R u114 Z910 114)⟩,⟨(R u121 Z1265 121),(R u57 Z2925 57),(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z469,(R u36 Z1773 36),Z3433,Z469⟩,⟨Z704,(R u36 Z2228 36),Z3756,Z704⟩,⟨(R Z966 u67 67),(R u121 Z2525 121),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R Z1313 u58 58),Z2999,(R Z1313 u58 58),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨Z158,Z1402,(R u62 (R u57 Z3112 57) 62),Z158⟩,⟨Z500,(R u57 Z2067 57),Z3564,Z500⟩,⟨Z791,(R u101 Z2320 101),Z3840,Z791⟩,⟨(R u86 Z1056 86),Z2644,(R u86 Z1056 86),(R u86 Z1056 86)⟩⟩,⟨⟨(R u7 Z341 7),(R u86 Z1534 86),(R u128 Z3241 128),(R u7 Z341 7)⟩,⟨Z558,(R Z2143 u58 58),Z3613,Z558⟩,⟨(R u86 Z895 86),Z2370,Z3884,(R u86 Z895 86)⟩,⟨(R u56 Z1189 56),(R u56 Z2813 56),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨Z443,Z1597,Z3337,Z443⟩,⟨(R Z621 u5 5),Z2200,Z3710,(R Z621 u5 5)⟩,⟨Z924,Z2439,(R (R Z4072 u32 32) u96 96),Z924⟩,⟨(R u121 Z1274 121),(R (R u57 Z2929 57) u58 58),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z476,(R u36 Z1823 36),Z3439,Z476⟩,⟨(R u7 Z722 7),(R u36 Z2238 36),Z3760,(R u7 Z722 7)⟩,⟨Z973,(R u114 Z2583 114),Z973,Z973⟩,⟨(R (R Z1336 u92 92) u122 122),(R u57 Z3013 57),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1982607 ok1982607)
