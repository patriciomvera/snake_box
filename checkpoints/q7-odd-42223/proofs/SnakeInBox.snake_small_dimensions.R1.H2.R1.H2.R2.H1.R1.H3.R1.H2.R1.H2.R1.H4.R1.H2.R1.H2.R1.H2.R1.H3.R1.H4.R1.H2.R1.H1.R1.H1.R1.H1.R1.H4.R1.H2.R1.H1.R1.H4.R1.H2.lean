import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471332 : Store4 := (node (node (node (node (node (lf 1204357) (lf 105015642742935) (lf 8781695141208057757862) (lf 1204357)) (node (lf 88520954929289) (lf 106115691389089) (lf 1153052362330144976) (lf 88520954929289)) (node (lf 8338730055520019054755) (lf 1794259) (lf 9445881521099734106334) (lf 8338730055520019054755)) (node (lf 59926672416805) (lf 15101305037) (lf 98967321215016) (lf 59926672416805))) (node (node (lf 900803498022609028) (lf 101716973658265) (lf 128108608659625) (lf 900803498022609028)) (node (lf 14698111123) (lf 112713432342661) (lf 2023651) (lf 14698111123)) (node (lf 125906229469349) (lf 119311441649815) (lf 3326229) (lf 125906229469349)) (node (lf 16040452263) (lf 1144037465621479582) (lf 105565196386356) (lf 16040452263))) (node (node (lf 9731940489) (lf 12685058221) (lf 7315742821) (lf 9731940489)) (node (lf 14966595743) (lf 128107668971721) (lf 8523800663) (lf 14966595743)) (node (lf 819750800968704162) (lf 6510288921) (lf 1277980) (lf 819750800968704162)) (node (lf 12953460905) (lf 9445746397716005126304) (lf 126456722931776) (lf 12953460905))) (node (node (lf 87421443301523) (lf 140200686117023) (lf 17114718443) (lf 87421443301523)) (node (lf 123708011454623) (lf 15906480325) (lf 17114816747) (lf 123708011454623)) (node (lf 8560118009301034123428) (lf 16846135515) (lf 105563317338136) (lf 8560118009301034123428)) (node (lf 3557179428) (lf 486445941139456036) (lf 3557179428) (lf 3557179428)))) (node (node (node (lf 11074084997) (lf 9076653869361651925142) (lf 1908841) (lf 11074084997)) (node (lf 119309428072601) (lf 141300197695649) (lf 1153051262549885104) (lf 119309428072601)) (node (lf 55528894308389) (lf 14564352197) (lf 9445881518900173848766) (lf 55528894308389)) (node (lf 8707709976289488486564) (lf 69825498701915) (lf 117659019165736) (lf 8707709976289488486564))) (node (node (lf 95117487743109) (lf 864792845495894168) (lf 15638241481) (lf 95117487743109)) (node (lf 414348759850500116) (lf 15369543813) (lf 2056403) (lf 414348759850500116)) (node (lf 125905692565637) (lf 9076798002144061571222) (lf 3162443) (lf 125905692565637)) (node (lf 167129056116776) (lf 436900847076180000) (lf 126455917625396) (lf 167129056116776))) (node (node (lf 11879456905) (lf 106115557138589) (lf 7315497005) (lf 11879456905)) (node (lf 14966579351) (lf 8560262142083443753096) (lf 17114783975) (lf 14966579351)) (node (lf 3221561380) (lf 14564384921) (lf 1490998) (lf 3221561380)) (node (lf 3691421747) (lf 15504023779) (lf 126457259802696) (lf 3691421747))) (node (node (lf 118208171548823) (lf 17114325167) (lf 17114718383) (lf 118208171548823)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 2056411) (lf 106113677893777)) (node (lf 8560118009301034107016) (lf 14698569883) (lf 125354526933016) (lf 8560118009301034107016)) (node (lf 103916265447589) (lf 1062977070778040484) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 13221798021) (lf 106115288719541) (lf 7047274569) (lf 13221798021)) (node (lf 972878684850667656) (lf 9445602264933595480224) (lf 1007715) (lf 972878684850667656)) (node (lf 125905424130211) (lf 14497235140) (lf 141304358772929) (lf 125905424130211)) (node (lf 11879702699) (lf 123710025195679) (lf 139649252048936) (lf 11879702699))) (node (node (lf 112710479093893) (lf 855787295240175770) (lf 1049465172316979368) (lf 112710479093893)) (node (lf 990879889489084556) (lf 15436677319) (lf 1728691) (lf 990879889489084556)) (node (lf 100616656707747) (lf 1777753) (lf 3342667) (lf 100616656707747)) (node (lf 11879702697) (lf 123710025212065) (lf 117659958689846) (lf 11879702697))) (node (node (lf 14027202705) (lf 12953575607) (lf 15906676941) (lf 14027202705)) (node (lf 35736342732825) (lf 15705260236) (lf 16577781943) (lf 35736342732825)) (node (lf 57177826205732) (lf 15101272265) (lf 1835104) (lf 57177826205732)) (node (lf 12148170899) (lf 15504007331) (lf 126458199326806) (lf 12148170899))) (node (node (lf 118209782210711) (lf 9371810785588483047582) (lf 1144045712696983726) (lf 118209782210711)) (node (lf 123705863905425) (lf 15101206733) (lf 884828) (lf 123705863905425)) (node (lf 129204227498147) (lf 6510321755) (lf 94568469331996) (lf 129204227498147)) (node (lf 103366241173668) (lf 1892455) (lf 103366241173668) (lf 103366241173668)))) (node (node (node (lf 92919001391241) (lf 106115288719513) (lf 7047258153) (lf 92919001391241)) (node (lf 10671595675) (lf 178125984563269) (lf 811059) (lf 10671595675)) (node (lf 99517413531813) (lf 531476438982516818) (lf 3285391) (lf 99517413531813)) (node (lf 11745452199) (lf 140202699612375) (lf 125355869110316) (lf 11745452199))) (node (node (lf 1302673) (lf 1126003272882405530) (lf 16040943787) (lf 1302673)) (node (lf 990895282853224588) (lf 57180510879817) (lf 974951) (lf 990895282853224588)) (node (lf 127005875314855) (lf 48934106505241) (lf 3285391) (lf 127005875314855)) (node (lf 106114751766673) (lf 123709622460577) (lf 139650191573046) (lf 106114751766673))) (node (node (lf 945853788618670227) (lf 106115691372719) (lf 1957999) (lf 945853788618670227)) (node (lf 106113677910173) (lf 7315628109) (lf 1040507) (lf 106113677910173)) (node (lf 97318121824393) (lf 1794139) (lf 85772107743256) (lf 97318121824393)) (node (lf 1466531) (lf 59930162520101) (lf 126459138850916) (lf 1466531))) (node (node (lf 1253401) (lf 4362469408) (lf 16040927409) (lf 1253401)) (node (lf 11208532131) (lf 15101206673) (lf 572024230804963390) (lf 11208532131)) (node (lf 15772016811) (lf 6241755165) (lf 117658213859356) (lf 15772016811)) (node (lf 64875347238962) (lf 64878568865895) (lf 64875347238962) (lf 64875347238962))))) (node (node (node (node (lf 1335429) (lf 135802505322647) (lf 9076843046387410583718) (lf 1335429)) (node (lf 119307817394327) (lf 141300197744817) (lf 1153052362330144944) (lf 119307817394327)) (node (lf 1351717) (lf 1728659) (lf 9445881521099734106302) (lf 1351717)) (node (lf 97318390292645) (lf 15101304989) (lf 100066832859176) (lf 97318390292645))) (node (node (lf 900812294115631236) (lf 106115288604825) (lf 15638257865) (lf 900812294115631236)) (node (lf 981871590655615122) (lf 15369576645) (lf 2023635) (lf 981871590655615122)) (node (lf 125905424130181) (lf 122609976533143) (lf 3326257) (lf 125905424130181)) (node (lf 16040583343) (lf 1144036915530088606) (lf 109963242962996) (lf 16040583343))) (node (node (lf 10805715085) (lf 12685058205) (lf 7315742765) (lf 10805715085)) (node (lf 10671579287) (lf 8560262142083443769540) (lf 8523800631) (lf 10671579287)) (node (lf 1035923583082487970) (lf 5973286937) (lf 1376296) (lf 1035923583082487970)) (node (lf 11879653521) (lf 9445746397715736690848) (lf 117661166649416) (lf 11879653521))) (node (node (lf 100615582834835) (lf 12819292335) (lf 16040943791) (lf 100615582834835)) (node (lf 88521223381137) (lf 13758931085) (lf 17114816731) (lf 88521223381137)) (node (lf 8560081976655523119240) (lf 14967070931) (lf 109961363914776) (lf 8560081976655523119240)) (node (lf 3557179412) (lf 468429893160960036) (lf 3557179412) (lf 3557179412)))) (node (node (node (lf 13221568645) (lf 9076626847213796245654) (lf 7047274597) (lf 13221568645)) (node (lf 828750302635278472) (lf 7121298999747529801888) (lf 1007735) (lf 828750302635278472)) (node (lf 55528894341157) (lf 14832787653) (lf 9408965512754617893054) (lf 55528894341157)) (node (lf 8707655931444491223180) (lf 69825498701911) (lf 123156577386536) (lf 8707655931444491223180))) (node (node (lf 95118293082253) (lf 12819194011) (lf 15638241449) (lf 95118293082253)) (node (lf 414348759850500108) (lf 1026932878649892996) (lf 2056371) (lf 414348759850500108)) (node (lf 125906229436549) (lf 9076770979996205891734) (lf 3195211) (lf 125906229436549)) (node (lf 106114751783085) (lf 436899747296051232) (lf 139650057355316) (lf 106114751783085))) (node (node (lf 14026940553) (lf 106115557073053) (lf 15906726117) (lf 14026940553)) (node (lf 14966841503) (lf 181426532859980) (lf 17114783959) (lf 14966841503)) (node (lf 57177826205732) (lf 123709622509769) (lf 1572928) (lf 57177826205732)) (node (lf 12282405043) (lf 15772459235) (lf 139651399532616) (lf 12282405043))) (node (node (lf 118209782161559) (lf 17114325151) (lf 140203773485287) (lf 118209782161559)) (node (lf 123705863938193) (lf 1712209) (lf 8188166236) (lf 123705863938193)) (node (lf 96218878664867) (lf 16846119067) (lf 126454038577176) (lf 96218878664867)) (node (lf 846777897163571364) (lf 1044961022799544484) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 92919001325701) (lf 101717107974313) (lf 7047274537) (lf 92919001325701)) (node (lf 7969822190145161576584) (lf 9445602264933327044768) (lf 1007699) (lf 7969822190145161576584)) (node (lf 99517413499043) (lf 14765670596) (lf 17248821441) (lf 99517413499043)) (node (lf 11879702695) (lf 140202833862871) (lf 100067101294636) (lf 11879702695))) (node (node (lf 112711552966797) (lf 1126004373065187498) (lf 7449976939) (lf 112711552966797)) (node (lf 990895282853224602) (lf 15436792007) (lf 1126035161941164210) (lf 990895282853224602)) (node (lf 127004935774371) (lf 6510288983) (lf 3178833) (lf 127004935774371)) (node (lf 12953460911) (lf 123710025179345) (lf 123157516910646) (lf 12953460911))) (node (node (lf 7674638256168252833928) (lf 12953575599) (lf 15906676909) (lf 7674638256168252833928)) (node (lf 53328528777241) (lf 1679437) (lf 16577650871) (lf 53328528777241)) (node (lf 92919941079177) (lf 15101272217) (lf 1867876) (lf 92919941079177)) (node (lf 1499315) (lf 15772442787) (lf 139652339056726) (lf 1499315))) (node (node (lf 819742003801809042) (lf 1581121) (lf 16040960177) (lf 819742003801809042)) (node (lf 123708011454617) (lf 14027432081) (lf 2089087) (lf 123708011454617)) (node (lf 15772000427) (lf 6241869853) (lf 100066027552796) (lf 15772000427)) (node (lf 103366442524836) (lf 531485236149411938) (lf 103366442524836) (lf 103366442524836)))) (node (node (node (lf 110512261177481) (lf 101717107875993) (lf 7047028777) (lf 110512261177481)) (node (lf 10537361555) (lf 178127595208773) (lf 679987) (lf 10537361555)) (node (lf 95119098552453) (lf 64877092331602) (lf 3260685) (lf 95119098552453)) (node (lf 12819226795) (lf 140202699579551) (lf 126455380754476) (lf 12819226795))) (node (node (lf 1433745) (lf 12953559221) (lf 15772442795) (lf 1433745)) (node (lf 10805829787) (lf 468422745127460932) (lf 974935) (lf 10805829787)) (node (lf 100617059360931) (lf 5973401625) (lf 3252619) (lf 100617059360931)) (node (lf 12953460909) (lf 141302345441441) (lf 109964048269376) (lf 12953460909))) (node (node (lf 29139004497941) (lf 106115691372703) (lf 201218077835366) (lf 29139004497941)) (node (lf 123705863954589) (lf 15906513101) (lf 1007723) (lf 123705863954589)) (node (lf 128104984289445) (lf 6376104027) (lf 92369177608216) (lf 128104984289445)) (node (lf 1466515) (lf 59930430971941) (lf 139653278580836) (lf 1466515))) (node (node (lf 5905784852) (lf 106115691421873) (lf 16040730801) (lf 5905784852)) (node (lf 11476967587) (lf 1008921229187940496) (lf 141304358985951) (lf 11476967587)) (node (lf 15771984035) (lf 12839366271999406604316) (lf 125354795368476) (lf 15771984035)) (node (lf 7919296562) (lf 131407277777063) (lf 7919296562) (lf 7919296562))))) (node (node (node (node (lf 1335443) (lf 7010591510958326464662) (lf 9076870068535266164902) (lf 1335443)) (node (lf 119307280507017) (lf 141300197728433) (lf 1153052362329948336) (lf 119307280507017)) (node (lf 29140078370853) (lf 14430134419) (lf 9445881521099733975230) (lf 29140078370853)) (node (lf 130303739076749) (lf 14832738461) (lf 105564391079976) (lf 130303739076749))) (node (node (lf 147339658756109) (lf 864792845495992488) (lf 15638257833) (lf 147339658756109)) (node (lf 1286173) (lf 13490495621) (lf 2023603) (lf 1286173)) (node (lf 99517413499013) (lf 9076798002144061571270) (lf 3350935) (lf 99517413499013)) (node (lf 1450033) (lf 1843297) (lf 117659824472116) (lf 1450033))) (node (node (lf 14026940557) (lf 12684992669) (lf 7315693645) (lf 14026940557)) (node (lf 12819095707) (lf 8560226109437932765320) (lf 7986798679) (lf 12819095707)) (node (lf 1035927981531652258) (lf 15101272279) (lf 1409068) (lf 1035927981531652258)) (node (lf 12953460881) (lf 9445746396616225063072) (lf 123158724870216) (lf 12953460881))) (node (node (lf 118207768879251) (lf 12819292319) (lf 17114718439) (lf 118207768879251)) (node (lf 106113677893785) (lf 15906611405) (lf 2089211) (lf 106113677893785)) (node (lf 8560118005452542083208) (lf 16846151899) (lf 117657945423896) (lf 8560118005452542083208)) (node (lf 29140413874196) (lf 125909316706469) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 11074117765) (lf 9076653869361651826838) (lf 57731273498697) (lf 11074117765)) (node (lf 972865490711134344) (lf 9445602264933595545776) (lf 974947) (lf 972865490711134344)) (node (lf 95119098552483) (lf 120960776290500) (lf 17249067233) (lf 95119098552483)) (node (lf 8707709976289488486540) (lf 123710025195735) (lf 125355600674856) (lf 8707709976289488486540))) (node (node (lf 112710479126669) (lf 16845889691) (lf 128108474212521) (lf 112710479126669)) (node (lf 88521223397517) (lf 127008023060679) (lf 1859795) (lf 88521223397517)) (node (lf 6641602578041397330052) (lf 9076798002144061472918) (lf 3244363) (lf 6641602578041397330052)) (node (lf 11879702701) (lf 123710025212113) (lf 105565330604086) (lf 11879702701))) (node (node (lf 11879587985) (lf 1564735) (lf 15906726061) (lf 11879587985)) (node (lf 8191210140627843104918) (lf 1794253) (lf 17114783927) (lf 8191210140627843104918)) (node (lf 6979657764) (lf 123709622509721) (lf 1638472) (lf 6979657764)) (node (lf 1482931) (lf 15369789603) (lf 123159664394326) (lf 1482931))) (node (node (lf 100615985488019) (lf 140200551833775) (lf 140203773485231) (lf 100615985488019)) (node (lf 123708011454621) (lf 184723389907016) (lf 999532) (lf 123708011454621)) (node (lf 11745468587) (lf 9224371956933029675162) (lf 139648178307096) (lf 11745468587)) (node (lf 103366442524850) (lf 1062975421309026468) (lf 103366442524850) (lf 103366442524850)))) (node (node (node (lf 110511187370117) (lf 101717107974297) (lf 57731273269289) (lf 110511187370117)) (node (lf 972878685320454280) (lf 9445602263833815416992) (lf 1007667) (lf 972878685320454280)) (node (lf 125905692565667) (lf 14765719748) (lf 141304291655872) (lf 125905692565667)) (node (lf 12819243183) (lf 123710025162911) (lf 109962706092076) (lf 12819243183))) (node (node (lf 918820095555379332) (lf 1126004373065187482) (lf 16040960235) (lf 918820095555379332)) (node (lf 8117414157133615939724) (lf 1646665) (lf 2023543) (lf 8117414157133615939724)) (node (lf 100617059377319) (lf 53332287348761) (lf 3277149) (lf 100617059377319)) (node (lf 106114751766697) (lf 123710025113761) (lf 125356540198966) (lf 106114751766697))) (node (node (lf 10403111059) (lf 12953575583) (lf 15906480301) (lf 10403111059)) (node (lf 53330676293661) (lf 7315529805) (lf 1144050110474928310) (lf 53330676293661)) (node (lf 128104447402149) (lf 14564270233) (lf 1884262) (lf 128104447402149)) (node (lf 12282388643) (lf 1053968771944571042) (lf 125359358771296) (lf 12282388643))) (node (node (lf 963857191877664914) (lf 4362584112) (lf 17248936169) (lf 963857191877664914)) (node (lf 123708011454609) (lf 15101206729) (lf 572024230805094494) (lf 123708011454609)) (node (lf 11745452195) (lf 6510321741) (lf 105563585773596) (lf 11745452195)) (node (lf 1499191) (lf 531485236149411938) (lf 1499191) (lf 1499191)))) (node (node (node (lf 110512261243017) (lf 106115288703145) (lf 15638257893) (lf 110512261243017)) (node (lf 14698127515) (lf 13758963909) (lf 549504032302579762) (lf 14698127515)) (node (lf 125905692598437) (lf 64877494992983) (lf 3227925) (lf 125905692598437)) (node (lf 16040452267) (lf 1144037465621479638) (lf 139649520484396) (lf 16040452267))) (node (node (lf 1433759) (lf 12953559213) (lf 9224444023324234498218) (lf 1433759)) (node (lf 10805829783) (lf 119310502125765) (lf 974903) (lf 10805829783)) (node (lf 127005875298467) (lf 6510288969) (lf 3219847) (lf 127005875298467)) (node (lf 11879686289) (lf 9445746397716005191888) (lf 117660629778496) (lf 11879686289))) (node (node (lf 151734483877909) (lf 140200686117047) (lf 201219084509290) (lf 151734483877909)) (node (lf 106113677910169) (lf 14027432077) (lf 1007707) (lf 106113677910169)) (node (lf 128104447385737) (lf 6241869907) (lf 98966247473176) (lf 128104447385737)) (node (lf 1482805) (lf 59930162274341) (lf 139653412798566) (lf 1482805))) (node (node (lf 5905842201) (lf 106115691421857) (lf 17248886993) (lf 5905842201)) (node (lf 11476983971) (lf 1728595) (lf 140204578693311) (lf 11476983971)) (node (lf 1053937981860438178) (lf 15101305051) (lf 126454307012636) (lf 1053937981860438178)) (node (lf 7919353911) (lf 9076870068535266394310) (lf 7919353911) (lf 7919353911))))) (node (node (node (node (lf 10872832132) (lf 9076653869361651925158) (lf 9076870067985174806694) (lf 10872832132)) (node (lf 119309428007063) (lf 106115288670369) (lf 1153052362061512880) (lf 119309428007063)) (node (lf 55528357437477) (lf 14698569875) (lf 9445881521099197104318) (lf 55528357437477)) (node (lf 6936768500368374268044) (lf 1826911) (lf 109962437656616) (lf 6936768500368374268044))) (node (node (lf 86321394720901) (lf 833265998702641304) (lf 128108608430249) (lf 86321394720901)) (node (lf 51129505521685) (lf 15369609413) (lf 2056419) (lf 51129505521685)) (node (lf 125906229502117) (lf 8191327264458147414166) (lf 3227973) (lf 125906229502117)) (node (lf 35737416605737) (lf 436900847076180048) (lf 125356405981236) (lf 35737416605737))) (node (node (lf 10805715081) (lf 106115557138605) (lf 7315693613) (lf 10805715081)) (node (lf 14966579355) (lf 8560262138234951729288) (lf 7986798647) (lf 14966579355)) (node (lf 1384489) (lf 14564384969) (lf 1474612) (lf 1384489)) (node (lf 1466419) (lf 6913040483) (lf 125357748158536) (lf 1466419))) (node (node (lf 100615985504407) (lf 17114325175) (lf 16040911023) (lf 100615985504407)) (node (lf 123705863938201) (lf 14832738445) (lf 2056427) (lf 123705863938201)) (node (lf 8560118009301034123400) (lf 14967070875) (lf 123155503644696) (lf 8560118009301034123400)) (node (lf 3557064724) (lf 1062977070778040516) (lf 3557064724) (lf 3557064724)))) (node (node (node (lf 13221601413) (lf 9076653868811560468630) (lf 57731273498665) (lf 13221601413)) (node (lf 972878685320454294) (lf 9445602264933595545760) (lf 974899) (lf 972878685320454294)) (node (lf 99517145063587) (lf 14765719762) (lf 17249067201) (lf 99517145063587)) (node (lf 8707709976289488437388) (lf 140202833862875) (lf 126455112319016) (lf 8707709976289488437388))) (node (node (lf 95118293049477) (lf 12013887643) (lf 15638012073) (lf 95118293049477)) (node (lf 121506840682651) (lf 14362935495) (lf 1859763) (lf 121506840682651)) (node (lf 96218610196643) (lf 9076798001593970114710) (lf 3260747) (lf 96218610196643)) (node (lf 106114751783081) (lf 141302345490653) (lf 109963377180726) (lf 106114751783081))) (node (node (lf 14027071633) (lf 69823350956087) (lf 130307900350637) (lf 14027071633)) (node (lf 1318945) (lf 1925325) (lf 16577781975) (lf 1318945)) (node (lf 6979715113) (lf 119311441666201) (lf 1753174) (lf 6979715113)) (node (lf 12148170915) (lf 15772475619) (lf 125358687682646) (lf 12148170915))) (node (node (lf 118209782145171) (lf 140200551833759) (lf 140203773452463) (lf 118209782145171)) (node (lf 106113677861009) (lf 123709085556937) (lf 999516) (lf 106113677861009)) (node (lf 11611234467) (lf 1810525) (lf 92369446043676) (lf 11611234467)) (node (lf 101167217918116) (lf 1062977070777794724) (lf 101167217918116) (lf 101167217918116)))) (node (node (node (lf 110512261111941) (lf 106115288719529) (lf 7047258185) (lf 110512261111941)) (node (lf 1269787) (lf 1613893) (lf 811091) (lf 1269787)) (node (lf 125906229436579) (lf 1761367) (lf 3187075) (lf 125906229436579)) (node (lf 16040468655) (lf 140202833862815) (lf 117659287601196) (lf 16040468655))) (node (node (lf 918828891648401540) (lf 1126004373065121946) (lf 15906726059) (lf 918828891648401540)) (node (lf 990895282651873420) (lf 57180510822468) (lf 1040503) (lf 990895282651873420)) (node (lf 127005338443943) (lf 5973401673) (lf 3211631) (lf 127005338443943)) (node (lf 11879686313) (lf 141302345474209) (lf 126456051843126) (lf 11879686313))) (node (node (lf 14161240211) (lf 17114341567) (lf 130307497500845) (lf 14161240211)) (node (lf 53330676293657) (lf 6241755205) (lf 2056315) (lf 53330676293657)) (node (lf 101716705222823) (lf 1008925627905540248) (lf 2080894) (lf 101716705222823)) (node (lf 12282388627) (lf 1876069) (lf 126458870415456) (lf 12282388627))) (node (node (lf 963870386419851410) (lf 4362584096) (lf 16040927441) (lf 963870386419851410)) (node (lf 7084274890716363292816) (lf 14027399313) (lf 572024230805094462) (lf 7084274890716363292816)) (node (lf 129204361715875) (lf 6510321693) (lf 109961632350236) (lf 129204361715875)) (node (lf 4161200178) (lf 64878166204514) (lf 4161200178) (lf 4161200178)))) (node (node (node (lf 756688309946753156) (lf 106115288703129) (lf 128108608659657) (lf 756688309946753156)) (node (lf 10671579283) (lf 125907840344261) (lf 2056439) (lf 10671579283)) (node (lf 99517145063557) (lf 122610110881991) (lf 3277077) (lf 99517145063557)) (node (lf 12819226791) (lf 1008928926708973726) (lf 100067638165556) (lf 12819226791))) (node (node (lf 11678236816) (lf 12953559197) (lf 1941613) (lf 11678236816)) (node (lf 12819112095) (lf 128107132035269) (lf 8523800679) (lf 12819112095)) (node (lf 127005875364007) (lf 53332287234073) (lf 1245208) (lf 127005875364007)) (node (lf 106114751733905) (lf 9445746397716005191840) (lf 125357211287616) (lf 106114751733905))) (node (node (lf 151736094490645) (lf 140200686117039) (lf 16040943847) (lf 151736094490645)) (node (lf 123705863954585) (lf 14832738501) (lf 8523833435) (lf 123705863954585)) (node (lf 6789194545579406164104) (lf 14967087323) (lf 100065759117336) (lf 6789194545579406164104)) (node (lf 29140480991253) (lf 486445941139456068) (lf 29140480991253) (lf 29140480991253))) (node (node (lf 48380659310612) (lf 141300197744829) (lf 17248886961) (lf 48380659310612)) (node (lf 12013854883) (lf 1761491) (lf 140203773386943) (lf 12013854883)) (node (lf 1417261) (lf 14832853149) (lf 139648446742556) (lf 1417261)) (node (lf 100617327796375) (lf 9076870068535266394278) (lf 100617327796375) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15922efc2a30619 0x59a2f0c3330682 0x1a2f1c4250272 0x6322f2c10f023e) (w 0x121a2f3c2450456 0x13b22f4c2f90386 0x7240f145eb887e 0x17be08383e08bdb)) (q (w 0xc1c25945f1878e 0x17ce06a8276860f 0x9da2fac2f90781 0x4240f045f781ae) (w 0x17ee22983e88bf3 0x17f6229812707d1 0x17fe07080f5007d 0x512300c36f061d))) (q (q (w 0x42c0f0460381fa 0x181e08281e08c0b 0x15da304c10303c1 0xea2305c5950496) (w 0x12c0b1460d86ee 0x10fc1b784f08c1f 0x172620985c88c23 0xc92309c303061d)) (q (w 0xcec2e1461585fe 0x1866062836c8c2f 0x9e230dc2ff0651 0xe2c1d4461d81a2) (w 0x30c02a80728753 0xf2421083fe80e7 0x188617f832a8c3f 0xfaa311c383061d)))) (q (q (q (w 0x1612184c4ad0612 0x242312c21f0442 0x10ac2e3462786aa 0xc0c02c46298b0e) (w 0xf1c20583e28c57 0x18be26583288c5b 0xc3a318c4ad0621 0x43c0f546338602)) (q (w 0x18de0d7803e8c6b 0x18e60d7813502cd 0xfa31dc2590409 0x6560ca863d817e) (w 0x18fe09881d50409 0x964320c4a50419 0xfa31dc1350c76 0x7240fc425584aa))) (q (q (w 0x974266850283f3 0x4c40ea820a8c87 0x191e15183ea8c8b 0x824324c49f0469) (w 0x136422384ec8c97 0xab4267832a8c9b 0x4640db81688c9f 0x194e12784f68ca3)) (q (w 0x12ec2c782ad0b11 0x44c0f846558972 0x19661e483e68caf 0x1a32dc19b007d) (w 0xfa32ec1db03b2 0x944104465f826a 0x59c07c81688cc3 0x97c130803e8cc7))))) (q (q (q (q (w 0xbbe17783c48ccb 0x13c2333c4ad061d 0x99c1044669888e 0x8e405f865a8cd7) (w 0x19b605d865b846a 0x952337c38b09f1 0xbfc187425584a6 0x19ce0b782388ce3)) (q (w 0x19d61c984cb0a09 0x19de134826b007d 0x8d233cc2630465 0x14ac165467b8482) (w 0x19fe15183e68cfb 0x8d233cc16d0cf1 0x19e401f809904ca 0x1a0e24a84ee8d03))) (q (q (w 0x1a1623481b1090d 0x1a1e06383670741 0xaba344c4d909d9 0xf82345c2b3084e) (w 0x14a4165468d878e 0x65c01f45178a2e 0x6cc01f4197809a 0x129c2814529838a)) (q (w 0x5415282c68d1f 0x112c1e583e6802b 0x1a4e0d8803e8d23 0xfa34ac24f04e9) (w 0xf3c1fe469780ce 0x1a4194469988be 0x48c15483ea80d3 0xa8c20f83ea8d37)))) (q (q (q (w 0x13401f469d8792 0x8ec0e681ea8d3f 0x6fc11182928d43 0x94411a46a381de) (w 0x10540a646a583a6 0xf8424884ec8d4f 0xa741a3830c8d53 0x146429746ab8952)) (q (w 0xfb228cc5350596 0x4c4103452f854e 0x206040815e8a6b 0x1772356c42107d1) (w 0x34c03f45dd8972 0x1abe035820880ff 0x16e2296c52d0595 0x1bc10546b1897a))) (q (q (w 0x1ad620e83e88d67 0x81a35bc0d504f1 0xf1c1f946b98272 0x1fe19f807e8d77) (w 0x121219fc24703d5 0x6ac01f46bd88b2 0x7240f046bf8372 0x1b0e24f82068d83)) (q (w 0x1b160f784b10621 0x1b1e18884b103e1 0x82c104819f0c79 0xbfc1a3830e8c7b) (w 0x1b2e0e481fa8d93 0x7c2366c43f09e1 0x78a367c1cd0482 0x14c416546d180b6)))))) (q (q (q (q (q (w 0x1b4e10e81f28a63 0xd5a36ac37709dd 0x1b5e189831505fe 0xff231dc2170c75) (w 0x149a36cc4c908ca 0x38c05c45278a76 0x136427c46db8056 0x10e621c817c8dbb)) (q (w 0xa4a36fc68303c5 0xf2436c46e18382 0x1b9626c84ee8dc7 0x181a373c42907cd) (w 0x1a0c0f046e98d06 0x4dc23783fe8dd7 0x1bb61b786ea826f 0x141e284849f0a0d))) (q (q (w 0xfa029c01900a5 0x18da137c26d04de 0x4143604509837e 0x19941cb85068c6f) (w 0x17262e485868ddf 0x172420d84110b1d 0x1bc611f85728b93 0x1bce12d8259007d)) (q (w 0xb422eec4b70bb9 0x121c24482e5086a 0x81c033865e886b 0xdbc372465f8412) (w 0x1bde00583ea8deb 0x79237cc0650651 0x40c36046fb8212 0x1bf60e485f88d83)))) (q (q (q (w 0x1bfe2118465090d 0x8f4380c2570521 0x1c1622a84848e07 0x1c1e25d84bd0b61) (w 0x1ac22ccc1090b31 0x12ac11846b1896e 0x1a3c36c4231846e 0x108c2db423788ca)) (q (w 0xc9c251832c8db3 0x114c08e83ee864f 0x143c2328482865b 0x76421c85028e13) (w 0x2641188235094a 0x8fc0d9850f0a52 0x8fc38084e504ae 0x1c2e22983ee8e03))) (q (q (w 0x15a62ad81090ad1 0x1c3627381730465 0xdbc277470f83a6 0xb94173818c8e23) (w 0xd841af850485cf 0x1c4e00c809486c3 0x116c295853d0a6d 0xe1c27c42cb8596)) (q (w 0x14ae0b8810088b7 0x8ca38ac4e70465 0x6b401f471782de 0x1bc10441ad837a) (w 0x1c6e26c84ea8e33 0xffa38ec49907c1 0xf34080471f894e 0x13602681948e43))))) (q (q (q (q (w 0x6220cac45907e9 0x12841f6472382e2 0x1c0e28787028e4b 0x1c9e26782ad07f9) (w 0x1ca612e850f0525 0x180a21cc19d0871 0x85c31c46038332 0x19e60e986788c73)) (q (w 0x52346c40b0d19 0x132409b401586aa 0x1c0e0dd8702826f 0x17c2325c1d30c95) (w 0x74c340472b881e 0x197e10d865e8d03 0x19f2380c7030e01 0x14ec28e453d8a7a))) (q (q (w 0x146e29c851a8a3b 0x148a290c5250a41 0x91434045238a4a 0x14e628787008a4b) (w 0x1a29dc44d05a1 0x128420240a18142 0x4242bd44018802 0x12c418944058ade)) (q (w 0x19f625483108af7 0x162340c1d90471 0x76c1818061013e 0x1c060ed862a80c3) (w 0xc4a324c4a50c91 0xc4a381c2e505c2 0x1c0c173818d05c6 0x1cbe1e584b28e5b)))) (q (q (q (w 0xc9c19484cf0561 0xd0419e8562864f 0x159c1a185c48e63 0xd0c2b245678e62) (w 0x185c2b14733866e 0xd042af46178e66 0x1c3416847338b66 0x1c54168470d83b6)) (q (w 0x5bc0a1473582de 0x82424f84d10466 0xa2a39bc1d3040a 0x1cda39cc1b50446) (w 0xa2c0d586bf00ce 0x94411e82190e72 0x1cde254830e8357 0x1ce6061805500ed))) (q (q (w 0x2a61bb80d50151 0x1cee264846b07f9 0x103c39ec3c707ed 0x1304337473f898e) (w 0x1d0614b83e28cdf 0xbb617685170a65 0xf9a28bc1050b31 0x1b9a299c29f083e)) (q (w 0x96c294429f853e 0x7cc0e582288b33 0x8440f646e783e2 0x12f42cf47438396) (w 0x18760d3861c8e8b 0xa3a3a3c3cd07d9 0x166610882950b32 0xdea3a4c1fb0a91))))))) (q (q (q (q (q (q (w 0x49c19f437b8a32 0xf4409e83fe867f 0x1384280451989a2 0x125c1fb474b88c2) (w 0x17f61e485fc892f 0x193a3a6c24d0a0d 0x502327c06f060a 0x111c2f741a18342)) (q (w 0x6ec12382948bdf 0x13041c584f48e9f 0xa8c31883ea8ea3 0x6f417987048ea7) (w 0x7540eb8006837b 0x134c035862085e7 0x82409f86968e0b 0x1d5610c86f3040e))) (q (q (w 0x19f633e82df0e6d 0x198207fc0ff0281 0x70c349466183a6 0x76c04d82348387) (w 0x1c5e0ec87168d27 0xc423abc2a9000d 0x484369475986aa 0x1d76258830e8eb7)) (q (w 0x1d5a3afc3c90805 0x7bc36281d1039e 0x1fe02d807e8eaf 0x1d86188800b0121) (w 0x101a3b1c2ff0619 0x1324232850d0d1e 0x1d9608181f08d1f 0x13aa3b3c49109dd)))) (q (q (q (w 0x34c30644eb8922 0x1dae15183148ed3 0x782275c4eb07bd 0x1d4107476d8e3a) (w 0x1dc602d81e68edf 0x14b23b9c49107bd 0x13bc27682d906e2 0x1dde26e84ee8eeb)) (q (w 0x128c188437186e2 0xf241e681448ef3 0x93c26181f88ef7 0xc6c24d81fa83f3) (w 0x13ba3bec4c70672 0x110c276477f8c02 0x6dc241478189b6 0x14a423c86ee8f07))) (q (q (w 0xe5c01f46ef838a 0x1e16242850705f2 0x132428080cb0a05 0x143428040cb88ca) (w 0xab438247878726 0x1dce3b984ec8e0b 0x194a371c41d0dc5 0x36401f465389b2)) (q (w 0x117c1e783fe8f13 0x117c1e787268f17 0x1e2607487888f1b 0x2422fec41d0bf9) (w 0x24a3c7c095017a 0x1baa049c21b00ce 0x13443aa479186ee 0x78424a84ec8eab))))) (q (q (q (q (w 0x1e5608584470f27 0x1b7a1b9c3730eed 0x188236fc37700b6 0x188603584d30692) (w 0x832313c0630c4d 0x6bc379803f00ce 0xc4a106c223037e 0x42c3b647778952)) (q (w 0x11042764797888e 0x91c114479989b6 0x1b1a3cdc1f103de 0x4142c146c7854a) (w 0x87c0f6479d8b26 0x66c0cf81008f3f 0x81632082048337 0x1a320c1cd0cf5))) (q (q (w 0x75c359467b8222 0x1e8626c86d48d67 0x1e8e0b0804902c9 0x82a3d2c1d5000d) (w 0x14123d3c1d5027a 0x1d23d4c38f09c6 0x740b447ab8186 0xfc03682088f5b)) (q (w 0x1ec60e880068f5f 0x1ebe0eb86f30f5d 0x1ece12f84690a05 0xe9a3dac2510519) (w 0xab416343a785d6 0x148e29185308f6f 0x18d23dcc24303d9 0x48c0b44635839e)))) (q (q (q (w 0x1eaa3dec0170f77 0x4e4105405580aa 0x1efe24b831a8f57 0x5a229ac1d50a69) (w 0x240b347c18236 0xddc1d547c382c2 0x7440f747c581a6 0xc3c16f82aa8f8f)) (q (w 0xdfc16842df8622 0x12c40f747c9870a 0x164a3e5c3030bca 0x1e223e6c5730496) (w 0x1f3e14a828d04be 0x1dd23e8c4d909e9 0x103439e47d38f32 0x91404d80b68fab))) (q (q (w 0xc14037832e8faf 0xf4409983fe8fb3 0x4d413182068fb7 0x840b2426383a6) (w 0x8431c47a38f46 0x240b047dd8076 0x18e409a81af0fba 0x1d7e210875e8fbb)) (q (w 0x81a3efc4d300a9 0x1d7a3f0c25103a6 0xfa23afc13909a2 0x10341f047e38942) (w 0xe0416843e1878e 0x1f961518310881b 0x8a3f3c1730471 0x1e3c03b47e9808e)))))) (q (q (q (q (q (w 0x1fae08f81ee8f1f 0x1cea391c1150e45 0x108c3c6473b879e 0x1f6626987d88f1b) (w 0x19b2359c4d30d65 0x114414f466d8072 0x14ce1e48532853f 0x1e1a35ac3c90d69)) (q (w 0x143c3d947878996 0x1ef621687bc8f67 0x8da391c44f0e45 0x85c3ee42378992) (w 0x1cd60ec87348fbb 0x1e1223fc47f0ddd 0x6404546ef8a1a 0xd5431847858446))) (q (q (w 0x1fbe33f87ed8546 0xf9a3f8c63107cd 0x117c21e47f3895a 0x8223fac173089a) (w 0xdd427847f78432 0x103c2f747f9888a 0xe4c18286f8881f 0x1be61b7871a8bdf)) (q (w 0x1fee07480270171 0x1b5a21bc4370e29 0x121c20c85f10db2 0x17c610e82890b06) (w 0x1ecc28384cb073d 0x13a404e82348db3 0x1ff622583e88e2b 0x16e2340c4e70d01)))) (q (q (q (w 0x5ec00347ff8dca 0x8c2400c6930466 0x16e2401c25502f2 0x201e28788058dea) (w 0x16ba402c5391009 0x102414b82bf0576 0x71433242bf85d6 0x1b62332c295051e)) (q (w 0x1ffc23184e104be 0xdbc40280d90f12 0x201c1c187c906fe 0x94c0bc82328fff) (w 0xbc0c7480589ce 0x199406c8528900f 0x2ca332c50f0f9e 0x8ca3e7c7ff0132))) (q (q (w 0x95427381790af6 0xfc3ff80b9001e 0xb441b4831282f3 0x2e400780b302f2) (w 0x2e401b87cf0ffe 0x15c18941798ffe 0x1f3e08b81f080af 0x7640ba87770465)) (q (w 0x26404d803f000e 0xc417180b304aa 0xc60bc87ff0172 0x12ca0bcc43f0d11) (w 0x116417f84f7096a 0x16d421f83cb087a 0x19bc2d8864d09da 0x93436e466f89b2))))) (q (q (q (q (w 0x144c2fa8291070e 0x19bc1684777838a 0x93404e822b045a 0xb4427388008457) (w 0x1974115866f813a 0xb42d987ff0ff6 0x1ffc2c980b30172 0x1ac43bb402d8062)) (q (w 0x13cc01887ff005a 0xb429c85b8805b 0xc622a853a805b 0xac05a85e7013a) (w 0xb40dd87ff04aa 0x14ee32e866e8457 0x2e4019802f0166 0xb63ff802d0456))) (q (q (w 0x2b4018c0310319 0x8ae0b68231013a 0x12943d986890b71 0x10de21f84e7086e) (w 0x102c24384670b6d 0x119c2f845e78812 0x160c083868d0b6e 0x179c3cb859f043a)) (q (w 0x19342dc45e78512 0xb6c2da85e70cca 0x10dc168845105c2 0x3b407287ff087e) (w 0x364294822b0b26 0xb86016809d0f12 0xc4c36b84290fe5 0xa9c154853a886f)))) (q (q (q (w 0x14ee3ca85b5086e 0x167c2f3c1cd03d9 0x3b407287ff0a76 0x364294822b0b26) (w 0x17c6170802d0f12 0x199623484e50db1 0xafc18a82c10dad 0xafe39984850906)) (q (w 0x127c35582b1065d 0xb4411985b10952 0x118c0ce84670ea2 0x167c0e682bf08b2) (w 0x8ac2c985b30a76 0x1a1c07280730a52 0x27433285b909b2 0xa2406c80ed0f12))) (q (q (w 0x1ffc170802d0be2 0x121c16d848280e7 0xb0627287b2833b 0x1c05b800f0af5) (w 0xafa170c65b0d26 0x12a427482d10e06 0x3943ff828905c2 0x10e4074880301da)) (q (w 0x14a4115823102ea 0xb43c4807301b2 0xa9c00780368513 0x1a242da843f086e) (w 0x179c2cf80b70f2a 0x192416085b90512 0x1ffc115859300e6 0x36429480e90f12)))))))) (q (q (q (q (q (q (q (w 0xde01680ed01ca 0xda039c4ab0f65 0xb601680e904aa 0x274274865d0ce5) (w 0x122c2764037848a 0xa2622b82d08457 0x66c0d181850879 0x139c062852504e2)) (q (w 0x95433b83d30d02 0x764019802b05a2 0x5bc0018037048a 0x66e2278288830b) (w 0x1a04138c38505a1 0xc01b8245016a 0x115c29740b582de 0x6b40184289822a))) (q (q (w 0x3140c28003006e 0x5bc12282330472 0x13401842bf83b2 0xc01b816f030a) (w 0x8b415f4031848a 0xc60c28031016a 0x12a412281ad0e59 0x1c5c00180370e6a)) (q (w 0x91401882310132 0x12400f403182de 0x7f424781f6806f 0x176408485a88093) (w 0x6160e681f0816b 0x1a520fbc1090299 0x7343cf41fd834e 0xafe223868c845b)))) (q (q (q (w 0x201a160c1190da5 0x49c36742e18236 0x10de26986ae865f 0x118e0e5821503d9) (w 0x1b92297c0630415 0x8540f7453b8c02 0xc0c00345a98396 0x17c608b812b0b73)) (q (w 0x812300c2ff0621 0xaaa332c2070fbe 0xd1c2ef466f8022 0xf3c27387f48ce7) (w 0xd961b284b28cef 0x1a06025805102cd 0x5e00b82a10f6d 0xa861e484530cfd))) (q (q (w 0x17ea343c2ff0ce5 0x1a2fdc11d0792 0xc2c1f6469383b6 0x122c3bf430b895a) (w 0x1aae07c81408d2b 0xfa13bc24d04ed 0x1414281839b08d2 0x123c37d46af84de)) (q (w 0x1b6625b85568da7 0x1bee17f83450d29 0x107c1e485eb0cfd 0x74c25947338916) (w 0x1dde15382d08e6b 0xd0403e477f8626 0x35c03e479f81ae 0x1f7e27287348f6f))))) (q (q (q (q (w 0x8ac081843f0d69 0x1e7c2e0822b83c2 0x1f7a2e0c4b9091e 0x17341e487df85fe) (w 0x12d42e085d70b66 0x12f425d84b90db2 0x1fd62fc85d48b83 0x1fee2e0848f0f3e)) (q (w 0x17043fd85f90b7d 0x123c11545bf891e 0x16fe2df85428457 0x1a7437f8009006d) (w 0xdc30082b2806f 0xbd421482c90586 0x174201bc3510546 0x173a2e0c2af0dc6))) (q (q (w 0x123c01b87fb8bf2 0xef201bc4bb0a1a 0xdc1c9834b0e22 0xde245850d05ea) (w 0x12e424785c10ff5 0x1e401b86fb0976 0xef201bc5bf0db2 0x74c335434b8702)) (q (w 0xb4417c834a8cd7 0x141c27084e304de 0xd1428684650f0e 0x12f42c184b90b1e) (w 0x12ec01b85890726 0x1e1a01bc5bf0db2 0xbdc21a434b88ca 0x115c1f745bf838a)))) (q (q (q (w 0x190c07f4457854e 0x119420e84b307fe 0x3fe3d9850f0792 0x1772388c5f90bb5) (w 0x12dc24787110456 0x1ece23586428e23 0x1ffe28784650c85 0x1ccc2e082ff01fd)) (q (w 0x12ec25c8037096a 0x10a42df86ae81ff 0x14141cc82ff0ce6 0x1b5a2dfc25d0a1e) (w 0xe642df877704e2 0x143c321850508c2 0x3fc2db85d104ba 0x12e401b8079096a))) (q (q (w 0x3fe38884bd0976 0x175c138c7ff0b65 0x15f43ff85728b7f 0x16fc25e84b90dbe) (w 0x12f425c803701fe 0x1ffc38340ff8e22 0x19ce3ff80368b7f 0xb420c87970f99)) (q (w 0x12f401b86730b6a 0x1abe05280ff0e22 0x123c35780b503c1 0x2d607f84b903ba) (w 0x12f436f86730ae5 0x1c4425e803704e2 0x1b7c2be40ff816a 0x2d407f82718bae)))))) (q (q (q (q (q (w 0x2d638884e50972 0x176407fc48f0bf1 0x101620281e08afb 0x190c3d4846b05a1) (w 0x12d438385d104ba 0x175e28884bb0972 0x1c321c2a90621 0xd1425981d703aa)) (q (w 0xf2435884b505fe 0x12dc25d85d30bba 0x12a43114673816a 0x12dc25d85d3068a) (w 0x1abe24786d08c47 0x12dc35786230afd 0xbba311c0b50ce6 0x19d2177c38106a2))) (q (q (w 0x1742339c51104ae 0x12e428886750b7e 0xdc05a86230976 0x17fc2fa803e8d5f) (w 0x98412f87070726 0x144435785f584ba 0x17fe01b80b50c46 0x17fc33983810bad)) (q (w 0x175e01b80b50c46 0x1ddc18683510b81 0x138425c84a9016a 0x12ec31185d709c6) (w 0x138405a82d10702 0x17fe31185d709c6 0x17fc1a287770621 0x138c27084a9016a)))) (q (q (q (w 0xc522ebc6230bae 0x1064084848d0e82 0x12dc25d85d3068a 0x15fc02d81e4891b) (w 0x176c084848d0706 0x175c05a84b7091e 0x123627087b283cb 0x1c0c23f813f0ddd)) (q (w 0x12a423282370d1e 0x3b417782af0b7e 0xb44369805b0af2 0x1c1c2e885cf091a) (w 0x12e428884b50f52 0xd1439b42378976 0x175c28882370cea 0x17d401b80b503ca))) (q (q (w 0xdc05a81e50a22 0x19d4270840c85df 0x144425a87a9046e 0x13842358500846f) (w 0x16dc1c9837d081a 0x12f411b825d0e0e 0x79428882ef0972 0xdc25a80b50bae)) (q (w 0x163c27287fe816b 0xdc25e85830972 0xde25b80b50b22 0x83a05ac4e90eed) (w 0x1ddc1f541e584ee 0xc3c15e8312846f 0xffc15784ad0f92 0x1094232878b0802))))) (q (q (q (q (w 0x173409c86df0af2 0x1b6401b84b50e0e 0x5c16842778976 0x1cec1cc83d1000e) (w 0xab421383250806 0x4e417f83470c9e 0x1a5419081e4802f 0x35e17f84b501ae)) (q (w 0x78427683dd056d 0x17142ea81e5882e 0x159c25783c901ae 0x4e400b83ff0802) (w 0x1e4245848f096a 0x119401b842504ee 0x1f2433340178db2 0x35e1a3878d0e4e))) (q (q (w 0x5e25e80170a91 0xaf617f83470fc9 0x152c25c80170aa9 0x4e43e182f2802f) (w 0x15ec00582f285df 0x13bc081836f02be 0x81c038850903c2 0x4e412e8217040a)) (q (w 0xdc245848f096a 0x4dc3c485388643 0x1e5a09bc4210792 0x35c3e685af082e) (w 0x16d42128465005a 0x1b7c1908573026e 0x9dc00b86d9006e 0x12ac3ff40d7897a)))) (q (q (q (w 0x4e412e8217040e 0x12d425e80d70b66 0x35e00b86d9006e 0x4de25c84bb0ba1) (w 0x1ca421587dd0f11 0x1e413882bd0382 0x16dc10b81370db2 0x12e401b8017097a)) (q (w 0x18142cd427781ae 0x143c0e0828d0496 0x85c13b85d904e2 0x12e425e85b704ba) (w 0xdc247801701ae 0xbfc34a40178db2 0xd1425d85d301af 0x12dc25d85d3002e))) (q (q (w 0x17a4342803e84e3 0x1e1a065c2f50196 0x143406542778e3e 0x109c25a83ff094e) (w 0x119420040cb88ca 0x1bec06582af084a 0x9c401b8139002e 0x101c34583fe8197)) (q (w 0x9de212827684e3 0x9da190c6fb0e0d 0xc8400b427788ca 0xdf421a40cb8196) (w 0x10bc17a81c3077a 0xca415880710a1a 0x12d41a282ff0c2a 0x177409b8393006e))))))) (q (q (q (q (q (q (w 0x12e425e85b7002e 0x1b6c29240178196 0x32e21982ca806f 0x82c177804d0115) (w 0x4c10d8139040a 0x9be137865e809b 0xda177c13d0805 0x120a01bc4e5048a)) (q (w 0x11bc138405180a2 0x4e4137803f095e 0xc860e185e284e3 0x1982206c4250f05) (w 0x37401f443380d6 0x4a41f6443581de 0x714244446f8552 0xc3c1b0877688ff))) (q (q (w 0x4e410243618622 0x1e94105448d8436 0x3fc2ed420b8d66 0x82a07fc4b70456) (w 0x86c09c8425009a 0x3fc2c8404d80d6 0x15b435884b5009a 0x12dc25d85d3002e)) (q (w 0x13425a87de809b 0x12f42af84bb0aca 0x78207fc0170792 0x8ae2b4820b891e) (w 0x14e60a3801701fe 0x12ec25c87330b81 0x13f41b04567809a 0xbcc25984e109f6)))) (q (q (q (w 0x190c1e4806b0652 0x35c2b3436185fe 0x145c1b7803689f7 0x122c24781e109de) (w 0xdc36a8404806f 0x51c026848b091e 0x16d201bc48f0fea 0x123c01b84058bf2)) (q (w 0xde27d8539097a 0x12ec24785670ff5 0x12d4026836109f7 0x138427182d089fb) (w 0x190c00382890696 0x12d402685ef05fe 0x12f4105879d0792 0xdc27d84fd028e))) (q (q (w 0x12a41a5420b8a72 0xe4c03584fd8c5e 0x82c202804d09f6 0xdc29c84bd091e) (w 0x51c00b822a806f 0xdc1a480fe8417 0xd2410540ff89f6 0xde27d803701fe)) (q (w 0x15ca07fc34906c1 0xd2406b420b805a 0xdc32a862081af 0x1a115c06b091a) (w 0xd8603583490ec2 0x19c13880190641 0x86c02684b5091a 0x12ec2b280370b12))))) (q (q (q (q (w 0x9c60268267002e 0x5c2ad84b501fd 0x163207fc037009a 0x161c19e80ff03ca) (w 0x156c245848f0456 0x1341338037002e 0x3fe13880370b16 0x99c2858323041d)) (q (w 0x10041ff84a7095e 0x13425a8465084a 0x3fe07f813904e2 0x1c1c00b80d70abd) (w 0x13f206bc4bd01fe 0x16240358393069a 0x13425d80170ab6 0x9da07fc0d7006e))) (q (q (w 0x35c07f82710272 0xfa07fc4b5009a 0x141c254819f00d2 0x14341a582770bd2) (w 0xd341c98465084a 0x3fc383855f0b06 0x12d4026803701ae 0xac201bc4bd002e)) (q (w 0xd2417f86210fca 0x16dc00b856b026e 0x15f425c84bd006e 0x13601b84b90b1e) (w 0x1884158801d0121 0x13410d806b0692 0x5c2b584bd0b6e 0x5e25c8037026e)))) (q (q (q (w 0xb7a01bc3d105dd 0x13d2026c1ef023e 0x13443d340698596 0x3fe26c84f681af) (w 0x83c11981990285 0x83c07e8232826f 0x6661c5831c81fb 0x1a07ec0fd026d)) (q (w 0x169209bc12b022e 0x4c003419f8692 0x104424b831883cb 0x8ae2f281ee841f) (w 0x52207ec1d301f9 0x5420a4c1a7020a 0x1fba138c1a7020a 0x11c31e42778852))) (q (q (w 0x134c0358091011e 0xbbe3d08578808f 0xc6615184290585 0xb1a190c3c7081d) (w 0xb1e00e82a3085a 0xc42191c5b905bd 0x6821a5c2df0022 0x68620183fd01f2)) (q (w 0x122007c00f0555 0x4940f843c7849e 0xfe620983f887a3 0x76c04d87e705a1) (w 0x10160e687b88807 0x28a183c1db060d 0xc0c29d440f818a 0x73c003448b826e)))))) (q (q (q (q (q (w 0x8cc2078238891b 0x123e20586ba881f 0xc0c0f781210099 0x12bc0f7404d8456) (w 0x1a742f883108457 0x139c3bf44978546 0x13e225ac4a909d2 0xfa21c4c4df0712)) (q (w 0x73411944df8796 0x54620d815089eb 0x1ae227cc4530911 0x139c16844fb89a2) (w 0x49436744038806 0x3e171800e89fb 0xda160c2470581 0x1334335403789a2))) (q (q (w 0xa261e682888a2f 0xb229cc0ef0f09 0x1074150402d8492 0xa8620e85fa8493) (w 0x1c12219c2190865 0x914201453b868e 0x159e26287d48807 0xd822b4c0170d95)) (q (w 0x134c219436185fe 0x9be266826e8867 0x1b3a1fcc4c707f1 0x13443d544c78232) (w 0x84c27d456b8426 0x15e609581ee8adb 0x15f600e801305bd 0x139c27487770619)))) (q (q (q (w 0x44003430d8952 0x1ad41f380370aff 0xc522c5c3c9083a 0x10b43a9458d8552) (w 0x16461e587fc8b1f 0xf9a2cdc4e90965 0x139c39745b388a2 0x1e0416c837a8b6b)) (q (w 0x32a2dbc6890dca 0x1a2437282d906b6 0x90c12085708197 0x15c608c822885b3) (w 0x121a19ac3350751 0xc42c943a9885e 0x1f5c01984028b27 0x16fe27387e68807))) (q (q (w 0x6a22e0c12f0201 0x112427841a98a46 0x7c42b881ec8a47 0x6e00d82c48ae3) (w 0xf86223810b07c1 0x171629684dd0ee9 0x16ca2e6c11102c1 0x16c2f645b38eee)) (q (w 0x17560eb87188ba3 0xb4226fc44f09bd 0xcec03e45d78602 0x72c10882068bb3) (w 0x48421581688bbb 0x17a609b869c8bc7 0x17b60e582130fd5 0x17be08384470d51))))) (q (q (q (q (w 0x1e3c04845f58832 0x13e621584f88bf7 0x13da0bdc17b0465 0x136425b86dd0196) (w 0x17fe17b84868197 0x15d205ac4e70169 0x73c32b45758486 0x188e20a814e8c0b)) (q (w 0xaba317c6f90625 0x12ec2d2431f863e 0x1a6c33d44bb802e 0xb422c7c58f085a) (w 0x3bc14a463d853a 0xa3407782548c9f 0x1941954655852a 0x1ac0484065860a))) (q (q (w 0xcae00e83490436 0x127232bc3c90d59 0x109c0b2435d86ba 0x13a41684427803a) (w 0x19ae214867e893b 0x19ce0e7810f03e1 0x1f233ac1cb03dd 0x111c3b9467b81a2)) (q (w 0x19d610886748cff 0xa54147825b0a11 0x60c0c8817c8d0b 0x64611d85e68307) (w 0x1d4a345c43f0e35 0xd24187468f86aa 0x4c42e6469585fe 0x1aa600987ba8b9b)))) (q (q (q (w 0x1a8c21a807304dd 0x7042878729099a 0x105c3b64073842e 0x1ab60e2825484df) (w 0xa5414781b904a9 0xb1e1aa82c68d5f 0x20e21a80830c75 0x1a358c2eb0571)) (q (w 0x8742f346b98c26 0x29e053807c8d97 0xa4414781b5044d 0x70421584888da3) (w 0x13561f884d48da7 0xac220ec41d0aa9 0xfc423842b187e2 0xace1f882b288e3))) (q (q (w 0x15521e4c3c90aa9 0xfc41ea43cf879e 0x1196232855487ab 0x15521fec3fd0aa9) (w 0x10042aa43ff87fe 0x101e20385548803 0x50a0a2c3f10289 0xfc4301414387e2)) (q (w 0x108e21185548c07 0x155220fc41f0aa9 0xfc421844d189a2 0x108621085548863) (w 0x1552212c4250aa9 0x13242aa44cf899e 0x4e609c85548993 0x155222fc45f0aa9))))))))) (q (q (q (q (q (q (q (q (w 0xfec2aa446b88d6 0x119e233855487f7 0x1552156c2ad0aa9 0x4cc2aa413d827a) (w 0x4fe09f85548267 0x155234ec69d0aa9 0xfc42e446d78dfe 0x146628c85548b93)) (q (w 0x155236cc7090aa9 0x1d542aa45338a66 0x1b8e37185548db7 0x155235ac6b50aa9) (w 0x17f42aa46ef8f1a 0x19de33b85548bfb 0x1552124c2490aa9 0x19642aa4037806e))) (q (q (w 0xa8615085548cb3 0x1552206c40d0aa9 0x35c2aa461f8c3e 0x14ee29d855481af) (w 0x3f20d0c1a10aa9 0x125c2aa40fd87e2 0x125e3af855487e3 0x155227dc4fb0aa9)) (q (w 0x15ac2aa456d8ada 0x1be63ed85548ad7 0x15522c5c58b0aa9 0x17a42aa46998d32) (w 0x109e21385548bd3 0x6a2aac6570aa9 0xc9200dc42f05ee 0x82c2d64325868e)))) (q (q (q (w 0x164e2c985728417 0x12ca32bc37709e1 0x103a37dc2ff099e 0x103e002816f0062) (w 0x17060ec81750b81 0x1abc32a80dd0d7d 0x64c05e869e8dff 0x4e42134193851e)) (q (w 0x86c27d44278436 0x1a7e033820489f7 0xa0e11182830a12 0x1ca382c2190e51) (w 0x1bcc149407384ba 0x1c2612a82348e0f 0xcae19582b10c41 0x10d4020804b00a5))) (q (q (w 0x83412c86f30cc6 0x10611181310a6a 0x1002106c3550b1d 0x11942804535884a) (w 0x8540e585788b1f 0x1c4606e85288af3 0xa8c3a983090625 0xb1c30082b28613)) (q (w 0x12441fb42c78546 0x1b6e07786da8c03 0x642077c0ef0e25 0x8740f74191843a) (w 0x1f82389c1cf021e 0x93c065471989a2 0x72c10981ee8e37 0x1c9e1e4866a8e3f))))) (q (q (q (q (w 0x1eb2297c1d70a5d 0x2ec3254729885e 0x20431d40bd817a 0x7b2040c435026a) (w 0xa32325c1cb048e 0x3643c486bf04a6 0x192a129c23d0d5e 0x8f437f464b8422)) (q (w 0x1cbe34882d08dff 0xae620d83430571 0x15421a1c3510aa1 0x14442a840ed81da) (w 0xd4e1a9855086a3 0x1542288c5130aa1 0x39c2a840eb81d6 0xe0e1c1855081cf))) (q (q (w 0x1542286c50d0aa1 0xbc42a843818702 0xebe1d7855085e3 0x15421c9c3930aa1) (w 0xe442a8438f871e 0xe5e1cb85508723 0x15421cac3950aa1 0xec42a843ad875a)) (q (w 0xbd617a85508763 0x15421dac3b50aa1 0xee42a842f985f2 0xece1d985508773) (w 0x15421a6c34d0aa1 0xd142a843bb8776 0x3ce0798550868b 0x15421bec37d0aa1)))) (q (q (q (w 0xe342a843b7876e 0x3860708550871b 0x154206fc0df0aa1 0x3d42a840db81b6) (w 0x3c6078855081eb 0x15421e2c3c50aa1 0xefc2a843bd877a 0xf061e08550877f)) (q (w 0xe721e1c3c30aa1 0xe941cf439d874a 0xe861d283a0873f 0xd5a17dc3a505f5) (w 0xe9428a4357874a 0xcb6215832c874b 0x3ba289c2170d09 0x2fc05e40ef8446))) (q (q (w 0x2fe2608198817b 0x202163c355058d 0xb342d940818446 0x83e25f820e859b) (w 0xfc2948467090d 0x130617a8488897f 0x145626583930e95 0x13e1df804f0779)) (q (w 0xfc22a8c2ad0649 0xe041de43f18686 0xdf418745b385e2 0xb0a399c3010d0b) (w 0xe3415686ef0c7a 0x1f1a161c2f50686 0xdac259438d8242 0xd8c1b2436986d2)))))) (q (q (q (q (q (w 0xd9609c861e86c7 0xdae00080050259 0xb4230fc2f10789 0x1cee1c086ef86fa) (w 0x6b413a83970e99 0x14b213ac50d034a 0xa6614c87418a4e 0x154626782ff0aa1)) (q (w 0xa422c7c4c90b1d 0x12ca3a5c0f5038a 0xb0a3a6c1cb09a2 0x133c15683250846) (w 0x1a4439d42ad85fe 0x177a161c2a30d0e 0x8da192c30106fa 0x38425f42378b22))) (q (q (w 0xe8225fc51101ea 0x3ec2bf45df86ce 0x139c21e867706d6 0x117c2c886910896) (w 0x13441b240fb8792 0xa3407a825486cb 0x1492343c23d0d5e 0x10bc260452589ca)) (q (w 0x1abe17c83c28983 0x1d4e07080f5007d 0x144a3aac1ad0909 0x60a07ac6f301ea) (w 0x139c11886a10c6a 0xa3c284866d0176 0x2ee10e81cd051a 0x60e19b838b041d)))) (q (q (q (w 0x8ca107c38f0b1d 0x2f4294463584aa 0x84411d85990f6a 0x1666075803e817b) (w 0xe321f9c41107e5 0x6c40a2438d8442 0x4c354857902ca 0xe09082210006)) (q (w 0x59621782f50591 0x191a0d8c5110e9d 0xd243214579885a 0x1c2404f803e8c8f) (w 0x4e438c409f83b6 0xb42b9466d842e 0x144407a402d8b3e 0x3d4288828c81eb))) (q (q (w 0xa4a07ac2170382 0xfa22b9c51101e6 0x8742ad46a18792 0xa2a38cc6250ac2) (w 0x6bc21a474f8382 0x15d611d8574835f 0x6622b7c4050add 0xc720ccc4bd0666)) (q (w 0x10142ac475f897a 0x1566111874e880b 0x1f8a3b0c2f50901 0xf2420083fd0d56) (w 0x1dce25f83c08803 0x1dd61a182f50789 0x37e07880df007d 0x1c1a184c42d0611))))) (q (q (q (q (w 0x86c0af80810032 0x75c0ea81e48eff 0x374033808a83cb 0x3760f2821b0a12) (w 0x57c04081ff0115 0x37610d81e501ba 0x18601f8061000d 0x5a435481350032)) (q (w 0x86c21581610b9a 0x4c0304161850a 0x18ec041808b0a72 0x18613f821b0c7e) (w 0x176a0f2c2ef0ba5 0x16520ffc5670306 0x171c2e582ef8c9a 0xa40f281ff0a73))) (q (q (w 0x11f40298007004e 0x4c42b9803f0e0a 0x2140af8169026a 0x584030806300ce) (w 0x10dc142866d0106 0xd5406e821b04fe 0x57c100808a804f 0x7042ac86f30032)) (q (w 0x9e01380830436 0x19c01f85c1000d 0x197c250820500c6 0x57c00980190de6) (w 0xa606e821b0506 0x86c0778697011d 0x9c0148135086a 0xa625c87be804f)))) (q (q (q (w 0x18619b80538822 0xfa040c1af0101 0x37603382010d46 0x1dfc284827b0d3d) (w 0x9c04085130436 0x4d401380dc81df 0x56438340dd81de 0x204013821b0032)) (q (w 0x12441fa402781de 0x374013808a81df 0x812013c21b0102 0x86c0a980190de6) (w 0x10d40454081804e 0xbba045c21b0c76 0x1cc2e585c70236 0x43417740dd804e))) (q (q (w 0x86c29780dd000e 0x172c2e3802702aa 0x1b5430540dd80e6 0xd4c145864d09b2) (w 0x22c1a582030106 0x1cc2e580dd0946 0x9c0ad821b0b8e 0x22e031808a8107)) (q (w 0x37601381110105 0x37400381230105 0x252041c0270116 0x165a06ec0f306a6) (w 0x60c098c5cf0c9a 0x48c08d82b10c42 0x16720aac66d004e 0x46c0aa85db07c2))))))) (q (q (q (q (q (q (w 0x19b4013812300e6 0x16940c185aa82ab 0x47c03980dd02aa 0x188404180270436) (w 0x19b208fc66d0562 0x37610d80dd0306 0x1c08681110261 0x1884041802701ba)) (q (w 0x47c045866d0562 0x176c1f085aa81bb 0x44408780730b3a 0x1c3368027021a) (w 0x20c045811f01ba 0x14243314083885e 0xd5400a8093000e 0x22c31c84350436))) (q (q (w 0x56336832b0566 0x1a7a045c08b000d 0x198c284809384b6 0x376013821b01f2) (w 0x174a07cc0610a71 0x46c03980f90262 0xcac00a808b0246 0x20c06e80270cda)) (q (w 0x15fc3bc87e0802b 0x204042806302a6 0x1ce01380150436 0x10425180850695) (w 0x9c039811102ba 0x5600a801d0102 0x177a013c0130f81 0x1643ec80c50a2e)))) (q (q (q (w 0x11c1a6806b060a 0xd2404840418436 0x4e035821b0026 0x4e41a782b10081) (w 0x75c35985d5008e 0x1ac3228013000e 0x4e2a7821b09a6 0x1ca2020c1cb0ad5)) (q (w 0xf3c21e4047836e 0x2061a2867080e7 0x1922041c0c306d9 0x1d4c14940858cca) (w 0xd1c159408b8a22 0xe0416840c38592 0x3761e68578818b 0x1d8a07cc50d0dad))) (q (q (w 0x64c146410d868a 0x4c620d814c823f 0x14b209cc5290521 0xc3a0a9c4db09ba) (w 0x7c20aac2ff0662 0x7642594159826e 0x19bc0f8415b879a 0x4c20aec3130e06)) (q (w 0x34c03e41618206 0x60e1a1832482d3 0xef20c9c50d0a29 0xe7a0d7c5b30dde) (w 0x1d7a0f2c367018e 0xbfc03b41ff8676 0x7640bd40778606 0xbfc1ab417b89ce))))) (q (q (q (q (w 0x1692100c313062a 0x1602101c59f0332 0x6642b242058e56 0x37608880dc84b7) (w 0x23e04787e90121 0x1662028c05105f5 0x10142ae409181b6 0xa161a286148507)) (q (w 0x1512164c7410535 0x6ec2a242ef847a 0x139412b8502860b 0xcae3858544864b) (w 0xc3c14b836f09d5 0xdd4291434f8622 0x3be25c80ee86db 0x12c0a2c6630289))) (q (q (w 0x67417d86810076 0x4742a2404b890e 0xc0417282d0823b 0x1512172c7e50ed6) (w 0xe442944115822a 0x144425f84890782 0x6ec11e8290879f 0x8f625c848e8377)) (q (w 0x15121f0c4530a89 0xe4c2c74127824e 0x6f42a243f58a1a 0x10160e787ce837b) (w 0x1512197c32f0a89 0x6c6079821f0362 0x114e25e81f50e91 0x1720c3c1870a89)))) (q (q (q (w 0x5b42a2447d8a42 0x4bc0bb810082db 0x131c2a2410187a6 0x5de1e9852a825f) (w 0x4c40a7818109d9 0x91e12385448303 0x1512122c2450a89 0x6e42a2424b8496)) (q (w 0x46608c85448373 0x15120dbc1b70a89 0x4942a241298252 0x44e0898544824b) (w 0x151208dc11b0a89 0x11542a242418482 0x1136226854488ab 0x15120c7c18f0a89))) (q (q (w 0xcc2a241898312 0x6360c685448067 0x5f20c5c18b0a89 0x5fc096417d82fe) (w 0x6d60da8544825b 0x15120b7c16f0a89 0x113c2a2402f805e 0x5c60b88544889f)) (q (w 0x15120b9c1730a89 0xac2a2416b82d6 0x123e32885448057 0x1512250c6790a89) (w 0x1c3c2a244bf8d9e 0x6b60d68544898f 0x151221cc17f0871 0x1cb42a241ab8356)))))) (q (q (q (q (q (w 0xb9e173854489d7 0x1512289c6bf0a89 0xcfc2a245158e1a 0x145e3208544867f) (w 0x1512144c2890a89 0x1c8c2a245218e2e 0x66e0cd85448a47 0x1512160c2c10a89)) (q (w 0xa842a240318062 0x115e22b85448543 0x15121e8c3d10a89 0x16fc2a242e185c2) (w 0xcb619685448a57 0x151226fc4df0a89 0x18142a2452d8ae2 0x13e627c85448a5f))) (q (q (w 0x15120bbc1770a89 0x10342a245398da2 0x9261248544881b 0x15122acc5fd0a89) (w 0x5fc1b5456b8cee 0xdae207854482ff 0x1512207c4fd0a89 0x1bfc2a244fd8c96)) (q (w 0x94e12985448ae3 0x15122c7c79b0a89 0x9d42a245258a4a 0x100e201854484eb) (w 0x1512237c46f0a89 0x1d542a245958d0e 0x11e02385448b2f 0x1512013c0270a89)))) (q (q (q (w 0x66c1f441bb8376 0x151609285b88337 0x16660e88125000d 0x1516297854503e1) (w 0x904207836b0b71 0x44c2dc459d8952 0x49436345ab824a 0x15ec2a283128b7f)) (q (w 0x73412081ea8b83 0x171e215859083d7 0x5c61e981710879 0x59a1e9c40b0e79) (w 0x1c4432a4145828a 0x11541684167851e 0x59c35686548b97 0x1fc22e7c23b0b9b))) (q (q (w 0x1fe40a945d387c2 0x4143b841538fa6 0x724378820a8bab 0xb8400345db84e6) (w 0xacc228853285c3 0x60c161869105a2 0xbd421482a30632 0x5b40c441838686)) (q (w 0x85c3ee808a8587 0x1a18cc1c10856 0x10a417d45338a5e 0x120c0c782dd008a) (w 0x143c1828247090a 0x7aa022c12707c2 0xfe422c80450452 0x51c03c8559024e))))) (q (q (q (q (w 0x1edc2a5404583ea 0x107436c41278682 0x94e129857683d7 0x40c14b87250649) (w 0x1f1412981310576 0x121424182eb0852 0x7ac1fc841308b2 0x89c093850f060a)) (q (w 0x155c03c83e1008a 0x1161a081f5028e 0xc92093c73f0aa5 0x143c09384650992) (w 0xc42022c0450aae 0x74c36d41278b56 0x11741fc41ab8356 0x13dc126808a83d7))) (q (q (w 0x12dc26c845908ce 0xaee27582d084a7 0xdea16ec3e10d69 0xc042ce432585ae) (w 0x9cc2ba875a88bb 0x15de20d818089d7 0x2d431a81b90311 0xbbc3a3816f03b2)) (q (w 0x177e13985748b3b 0x6ea11ec4590479 0x121a2fec5110ea6 0x102420582f908ca) (w 0x88c31285808813 0x102c232460584e6 0xdbc3b383e28c17 0x16ac093830f052e)))) (q (q (q (w 0x1502093c4bf0206 0xe403b40ed81da 0x5ac39040238046 0x16c2a040398276) (w 0x4ee1c1854080ef 0xa8c10683030eb1 0x836125854082d7 0x155a073c0e70a81)) (q (w 0xbd407c420f841e 0x92e09b81ee81f3 0x23a1c1c5290ae5 0xa641ef43e380c6) (w 0x19a427683790922 0x12fe1b98781088e 0x16ae3f285f10d1d 0x167a30ac0170e89))) (q (q (w 0x1bda261c0170986 0x15ca004c4af0012 0x8142d345738c0a 0x169e1c88618840b) (w 0x1224242843108cd 0x188623384828c33 0x189602d813b0101 0x18e60b687530a71)) (q (w 0x1e430b83810101 0x55430b463f8682 0xd040c9415580f2 0x5520c9c0790c2e) (w 0x64c2ab46418dea 0x18fc1be82d10c82 0x12720aac34102aa 0x1cba0c9c5b5059a)))))))) (q (q (q (q (q (q (q (w 0x18fe151829f0602 0x1d421bfc37f0a81 0x74c2cd464189b2 0x17ac35a459b8602) (w 0x2f628880bc8c8b 0x22a0c9c1930df5 0x684113849f0b4e 0x192e1b480588b4f)) (q (w 0x1344179858b00da 0xd4c1a282af0b4e 0x11ec01f8391077e 0xc041be83cf05f2) (w 0x119c22f87530eee 0x196415486a10792 0xbfc325406d8a22 0x113c237439180de))) (q (q (w 0x30e06182c4879f 0x1222162c2f708fd 0xbde379827b05f2 0x1502227c21f0b9d) (w 0x1c542a040b98172 0xc041a9868488cf 0xc3c3ae854488ff 0x151625885448b4f)) (q (w 0x1d2a028c0510901 0x12ac36144818a22 0xe4e1c985568b9f 0x5c18e86250a9d) (w 0xf641ae837a8c97 0x1e6427784ed088a 0x193618d854e86bb 0x5c1ed83f707ea)))) (q (q (q (w 0x15a429285ae87b7 0x9d428680f90812 0xf7c20b840b0c16 0xf6c278837b05ae) (w 0x124c26c84dd0aae 0x7841ae84d70922 0x5c3cc8795014a 0x77e0ef807a81f3)) (q (w 0xc4122840305c1 0x10fc3ca8543036e 0xc60f3805b0a82 0x13b401884190299) (w 0x79c02d837b06b2 0x13b41b7844503be 0xc63cc84950d06 0xc40f180f900ed))) (q (q (w 0xf4c156854e8063 0x1e7c018833b02aa 0x60c2a64031802e 0x10443df854e80ef) (w 0x189430b801700ee 0x192a03bc0790306 0x155c2db86e506b6 0xabc02d80770dc6)) (q (w 0x1e40c186250c2e 0x126c30482dc80ef 0x153c2a6831b00c2 0x189430b8077002e) (w 0x155a03bc0790306 0x5cc03940f98a1a 0x6dc212802680e7 0x77e1218540804f))))) (q (q (q (q (w 0x1522121c2450a81 0x117c1ff42458ad2 0xb3213ac41d0796 0x47c10442ad859e) (w 0x47e10881cb0bba 0xca2018c0310aa5 0x1c62698071072a 0xc41a0818302a9)) (q (w 0xb3e1c78556859b 0xb34018807700f5 0xc416687b68063 0x1de04885408063) (w 0x4c24b8317055d 0x5ae3f6816a8123 0x128c1d683b3061d 0x1cdc33e86ee859b))) (q (q (w 0xb860e5856c85af 0x1172049c2190125 0xf2c1e7433b839a 0xd6e0db84f886b3) (w 0xdaa05dc23b0175 0x45401c435d83b2 0xdae1aa85aa8073 0xc1a039c4e700e5)) (q (w 0x10ac001430789d2 0x56625881588007 0x16720cdc1150335 0x107407d437b822a) (w 0xe3e26283f281f7 0x18fa18cc0150631 0x14443b94395895a 0x9fe13f82f6879f)))) (q (q (q (w 0xe4217bc00107c5 0xd1c30d439183ae 0xf6e2728556868f 0x155a1efc4cd0aad) (w 0x13842ab43e38996 0xfd6271855687e7 0x155a201c4c90aad 0x99c2ab44098a1e)) (q (w 0x117627f855684cf 0x155a232c4650aad 0x11a42ab446188c2 0x97612e855688d3) (w 0x155a12bc2570aad 0xe642ab439b8736 0x9b613685568733 0x155a12fc25f0aad))) (q (q (w 0x9ac2ab426184c2 0x9a6134855684d7 0x155a236c46d0aad 0xd442ab446b88d6) (w 0xe5e1cb855686a3 0x155a249c5070aad 0x14142ab44978a06 0x13262808556898b)) (q (w 0xe8a265c50b0aad 0x13cc23843a389e6 0xe76279839c88e3 0x13521d0c4f30741) (w 0x13cc1d244cd89e6 0x26e04d8540874b 0x1502056c0ad0a81 0x2bc2a040998132)))))) (q (q (q (q (q (w 0x27604e8540815f 0x15021c2c3850a81 0x8fc2a040338066 0x3960728540847f) (w 0x1502071c0e30a81 0xbc2a040e981d2 0xae0158540805f 0x150206cc0d90a81)) (q (w 0x36c2a040eb81d6 0x2ce059854081b7 0x150205bc0b70a81 0x29405140b18162) (w 0xd605280348147 0x1192052c0a501ed 0xecc24284890862 0x11a424b40f78686))) (q (q (w 0x10c622685968767 0x3320e1c1c30751 0x14aa066c2650132 0xce403d42658136) (w 0xd7404e823880f7 0xc520b7c24302de 0x99c24b435d8276 0x13561bf86328753)) (q (w 0x502270c339056d 0xc3a0a0c26904ce 0x108c3b044e38276 0x139e01580b889cb) (w 0xf8c1c98347064d 0x14d2193c2ff068a 0x17642de434788ca 0xfc0788561019e)))) (q (q (q (w 0x13a067c26b04d2 0xfc0678393068a 0x17fa067c26b04d2 0x130c27b44f38846) (w 0xa4421a822689ef 0x6cc31044f9851a 0x20e06480828367 0x3261fa83f305a1)) (q (w 0x13fe1ef825d0989 0x9ec17c8471090d 0x1d3212cc6f304b2 0x83c168427b8792) (w 0x140e07c85018192 0x97e130825f007d 0xd2e3e5834b0d89 0x97a282c3530ead))) (q (q (w 0x68c23881450032 0x1c641fc855e8033 0x68e1ef83a8828b 0xa161c983e30509) (w 0xea61c983e30991 0x11c61ef826d092d 0x12141af83a308b9 0x2ca1afc6110786)) (q (w 0x77c0f843a38136 0x141e00780b88787 0x142e16c813b0b4d 0x5721ddc3bb0171) (w 0xeea286c4ab0952 0xeee189830f001e 0x98a27dc1d309f5 0x2160e98135010a))))) (q (q (q (q (w 0xa4a287c16d0465 0x125a292c25d06a2 0xa4a295c4650812 0x125a29ac1c50812) (w 0xc42a3454188ca 0xb441bf80b68aaf 0x61c381844d045e 0x12c408d81b7031e)) (q (w 0x7342ab40b7805e 0x8be1c984c48237 0x97c2b6c0c90a55 0xf7c24b459d8806) (w 0x19c06645ab84ba 0xf0417c8254819b 0x9342dbc6dd070e 0xc722eec4b70bb3))) (q (q (w 0x169419b84bb070e 0x172a18ec4930726 0x121421f8205089a 0x60c21782f50846) (w 0x14a4167831d0b46 0x168a102c493072e 0x81424382f5063a 0x81624983970a52)) (q (w 0x6340c4800d0069 0xd6015803e801b 0xc7612180990469 0x143e1ed82690a1d) (w 0x9ae1ed826b0639 0xc7601f81ad0c31 0x1354188863d05bd 0x26c3808265010e)))) (q (q (q (w 0x9b410340018002 0x7340ef81ec810f 0x125c23083d484cb 0x3a401f426d8966) (w 0x9741ef811e85bf 0xf563d085de823f 0x121c0ce82f90b39 0x26401f45ff88ca)) (q (w 0x3a414546098e12 0x185e01780068c17 0x4ec2a283430775 0xcc05c43bb8a16) (w 0xf8c0f24033870a 0x7961ed8493092e 0x4ec2e083430a0d 0x73428745078a16))) (q (q (w 0x26407681388b83 0x11641fc84648273 0x113e204844e8c37 0xf12310c45d0781) (w 0x14a4327435f86be 0x18ce16784fe8c4b 0x16aa31fc2570989 0x95c24b464b88b2)) (q (w 0x5be0ec816e8c9f 0x2cc05c809b0c2d 0x139e27382548c2f 0x19460da82170515) (w 0x1c2bd8011030d 0x8c40ed80af015a 0xf6c290816d0a1e 0x2be13384c68023))))))) (q (q (q (q (q (q (w 0xd4412b823f051d 0xd442ff418781da 0x17fe0e084250af7 0x198232ac06b064d) (w 0xe0e10c838300ce 0x165232fc6110779 0xe4c03a4661836a 0x81c2e781d709fe)) (q (w 0x3843a981350c76 0xd4410b801507be 0xf6c27f407584ba 0x1d42928509072e) (w 0x1d4a03ac21706a2 0x9441778651010a 0x1672103c217002a 0x102421184f3033a))) (q (q (w 0x173e20485708a4b 0xece1ed82690765 0xefc04683930e71 0x2342308470811b) (w 0xbe400582d1007e 0xf141558397059e 0x2c407c861f077e 0x4ec39b80e7001e)) (q (w 0x1dd2005c35306ba 0x4ec005808d81f2 0xd405c400b81ce 0x1a01ac26b0a1e) (w 0xf6c0b780b18136 0x68e1ed81a288e3 0x185625d86550c29 0x3ac0aec15d0639)))) (q (q (q (w 0x16ea18ec3b901b6 0x172c2cb426f84de 0xb3c2cbc4690862 0x36c07583bd007e) (w 0x3e43ba82f50686 0xecc01f461f8276 0xefc17c8397059a 0xae2166c0f9078a)) (q (w 0xb3407b83c105d6 0x4401f40f781f2 0x36c07580cf0023 0x5440d2824301ee) (w 0x187c2dd826f087e 0x15842a981090276 0x572067c0f90016 0xee406d80eb0b32))) (q (q (w 0x141c2a2852f0dce 0xb6409d85a70c3e 0x3e406785a101ef 0x3ac05c40cf8016) (w 0x143c135803f0056 0xc429f41518486 0x3de07c80f682bb 0x2cc05c802f08e1)) (q (w 0x143c01f426f8276 0x9bc06d80eb0573 0x90c0ae855d0236 0x17d400580cf01ee) (w 0xc3a005c5430aa6 0xeb421840cf8676 0xb4206dc461072e 0xea207bc431037a))))) (q (q (q (q (w 0x2920aec3f308c2 0xdf404183bf009e 0x16cc0ae82d107ea 0xe4c19382ff068a) (w 0x18f422a82e8809f 0x10c07b846105a2 0xbd406080a5059e 0x1bf42a340438eea)) (q (w 0x118439d82cc8107 0xf7c0d183b301be 0x154c1a980830a92 0x17bc09340a581f2) (w 0x154c052841906a6 0x116435d8464814b 0x13c25d85490346 0x13e20c808301f2))) (q (q (w 0x20e0e682410a59 0xcec232852104d9 0xf6c13381a30482 0xe0418a412787be) (w 0xd0c39982d10c7a 0xb3c062804282bb 0x3161a182f5035e 0x106402785ef0105)) (q (w 0x6bc0e58126835f 0x2942a9800b009e 0x3e42a984190bde 0x1194206400b8a86) (w 0x21e09a8086809f 0x124a052c2cf0989 0x49e1d8826908da 0x7ca043c3df010d)))) (q (q (q (w 0x464110813585b2 0x90c13582b8835f 0xbd432f84c0837b 0x3c607886ae83e7) (w 0x99e2328425090d 0xb42135c2d90a59 0x11942128699033a 0x49a0cec20f0806)) (q (w 0x25439d80df076e 0x8843e5857d061e 0x140204ac3530016 0x13c13382db089a) (w 0x154c07c81b707a6 0x1e5404a86150016 0x14fc2a980950a8e 0x2561098282809f))) (q (q (w 0x49e08d813b02a1 0x10a0a8c1550cf6 0x3e40f980c501b6 0x5441a18127036e) (w 0xc9433f404380f2 0x13b426e86690f02 0x55c13240c5888e 0x3142058347033a)) (q (w 0xabc27684d701f2 0x151c09d8081088e 0xc42a9800b0086 0x1dc04640c58a96) (w 0x179415280070202 0x57427183150606 0x46c09d80c50686 0x152c018800b0a8e)))))) (q (q (q (q (q (w 0x3440aa807c80ef 0x18441cb83bc80fb 0x3e423284e50386 0x102c25f408d85ea) (w 0x1f415a8343011a 0x154c005804300ee 0x8d2005c54b009e 0xf6c12b81cd0272)) (q (w 0x18fa021c5df06a2 0x17042fe404f87b6 0x29a03bc24704ae 0x47a03dc07b0672) (w 0xf7c1c1407d848e 0xf6c27a408d84ba 0xc0c05140a78476 0x12cc11a8397059e))) (q (q (w 0x8ec1ed81cd098a 0xe4c1af40c586a2 0x98412f82f901e2 0x125a068c0f306a2) (w 0x36e20183f308d6 0x342078c2570015 0xa42068c2610a52 0xd441cb851305de)) (q (w 0x118439d40f981e6 0xd4c07c8493077e 0x3e612b80f306a2 0x406076820d0521) (w 0x24c0a181d50fed 0xc84232406780ce 0x91c11340938926 0x165a093c2930522)))) (q (q (q (w 0x13120a1c753076a 0x3da0a8c40307b6 0xd4412f845d05f2 0x50a07bc2cf072e) (w 0x6ec167839706a2 0x3de005835101ee 0x3c424984690bf9 0x3de005835101ee)) (q (w 0x1064223871d08a5 0x4c42d74143820e 0x50c39584650a4a 0x41c22383970a52) (w 0x5420a1c5530016 0x50c04941518e56 0x2c2a9835104ae 0x8443b682048127))) (q (q (w 0xabc203813f0116 0x11942958423094e 0xe4c294872b0af6 0x10642238351072e) (w 0x154c0058257020e 0x54407b809307be 0x111c005835104ae 0x24e2a1855301ee)) (q (w 0x8cc11881db0145 0xd441ed82ef0c72 0x3b411f829081ef 0x129405280f6827f) (w 0x18e429c823301c2 0x2961ed835105de 0x111c346810b0a8d 0x3de11e849281c3))))) (q (q (q (q (w 0x88c05280e10bfd 0xd440e0813f0176 0x2940708660814b 0x154c2ff83510176) (w 0x1d404980f10016 0x402005c0930016 0xf8c1174093836a 0x28c0028438814b)) (q (w 0x28e07181bc800b 0x1a0c298837708f9 0x11142fc81e706e2 0x2ee08487930882) (w 0x38600585530a8e 0x904297840f000d 0x9428d851e81c7 0x2ac28a82d300be))) (q (q (w 0x145c04b80a10152 0xddc06a85f3049a 0x7b429780e30002 0x2c207833b0482) (w 0x960e683db03ba 0xf4404480330555 0xd542a2831303da 0x4d202fc2d90b4e)) (q (w 0x17c05c85990112 0x169c1898355001e 0x17e16c852f0a8a 0x152c2a985f50049) (w 0x18c003402581c2 0x44c2f9824d0412 0x8540e582d9024a 0x14fa044c5a908c6)))) (q (q (q (w 0x2a012c543004a 0x942a580978f3e 0xd60518034804b 0x1972050c4030a81) (w 0x28e1218035016e 0x10f401584af0379 0x198c2bf40a9831a 0x19cc3d881f08157)) (q (w 0xe141bf82d0816f 0x13c41b780a281c3 0x2a2071c53f0cae 0xdfc168846102e6) (w 0x28c1ed8243070a 0xf740f340a3836e 0x54c28e82b700ba 0x10fc05140a9867a))) (q (q (w 0xdc40d440a381c6 0x110422280a30d6e 0x28e29f814701c6 0x109a02ec05d03cd) (w 0xf64122854d07ee 0x54c28e805d0206 0x28c2a9405d802e 0x25c2a580250016)) (q (w 0x10ec0be40978a96 0x12cc11a823904d2 0xc0c20183db0136 0x7c408185e50d1a) (w 0x111c2ba81cd0ce6 0x25c2a987950b42 0x1e542a340a3804a 0x38c110826481c7)))))))))) (q (q (q (q (q (q (w 0x38e0128553012e 0x3c62ab87950ab9 0x111c276849503f5 0xa5c100410b897a) (w 0x105c334867f06de 0x1c03780408227 0x40c0878357057e 0x84c2f6871f009a)) (q (w 0x44c2b185af0236 0x77404a855e8083 0x9341708548809b 0x19fa026c04d0bee) (w 0x137426d83750532 0x102c22384ed09e2 0x42c02082b5009a 0x154c05180e301e2))) (q (q (w 0x9604b80250016 0x2c020c4470cad 0x962a98025012e 0x10d429a8067007d) (w 0x13610c825d07be 0x189412f406788d2 0xb7a04ac16704c2 0xecc14884c50182)) (q (w 0x10241ed8257047e 0xa340608196812f 0x8fc32784c5051e 0x10e2051c3db04ae) (w 0x8cc0f2860902ea 0xa44252864901d2 0x95c1ed823f012e 0x38e0e080c18812)))) (q (q (q (w 0x26430485090c15 0x85c13186a503a6 0x8fc12b83db07be 0x41c071858081e3) (w 0x154c3ca82bf0082 0x97a083c0250016 0x42e146829501d2 0x364147410f8bbe)) (q (w 0x43c0df850904be 0x150c087c5df043a 0x12a020c4090082 0x44e0e0821d032a) (w 0x41c01280410015 0x1062a983210aa6 0x12ac1fa8437073d 0x4961ed864e820f))) (q (q (w 0x49209ac0d905bd 0x4fe201840908ca 0x82a020c041004a 0x47e13985df023e) (w 0x102418282570521 0x5460728143841a 0x6f20a9c4a50249 0x25c29c84a501d2)) (q (w 0x25e12b820d0812 0x83406c80e90021 0x88c2a1401184ae 0x173a0abc0250a7e) (w 0x55c29f80250082 0x16ac083849282af 0xf60268067007a 0x13e424b84a50a1d))))) (q (q (q (q (w 0x51c20483050c36 0x136177825707b6 0x10401282190a92 0x42a033c53f02ae) (w 0x41e1068409060a 0x1572085c1090f22 0x55c033810b0b9e 0x104012800b0aa6)) (q (w 0xc1403c809680cf 0x3a401f84690346 0x25e204814301b2 0x42e0dc81d30379) (w 0x97410684090521 0x4608580110216 0x92056c0ad0461 0x25e0338041012e))) (q (q (w 0x19c04b86df0015 0x102404a40678a8e 0x25e123821f012b 0x79414684590289) (w 0x102418280a100fa 0xf6c28b824704e6 0x19c005809704ae 0x150a03ec0250082)) (q (w 0x95c1464097843a 0x25c1238409060a 0x42e012804100ce 0xf8c1fa83990989) (w 0x9402080448287 0x42e03e800b0216 0x9cc08584fd0415 0x940208067048e)))) (q (q (q (w 0x95c07b80a08083 0x18341c3840907b6 0x1f4020834101a6 0x2e2a9800b004a) (w 0xa4411a80990a51 0x106344800a804b 0x4d2033c553088e 0x25c2b7407d810a)) (q (w 0x2863e5857c8133 0x144412681390165 0x116407f40f781da 0x4e6372800a8217) (w 0x4ec04980ed0bb1 0x12dc28880670ba2 0x81c2a440938016 0x24e29f80670126))) (q (q (w 0x19c0a2c2c10a8d 0x116c1df40938126 0xd4c26c84ef06de 0xa4c12681b10986) (w 0x5400581b701e6 0x24c288822300ce 0x2c25b873c8127 0x24c2a541578816)) (q (w 0x59e2ab853e82bb 0x24c033854b025e 0x154c2b3854c8127 0xdc19141758026) (w 0xabc0ba8425004e 0xc5c10d806706a6 0x592009c0930026 0x7402386270156)))))) (q (q (q (w 0x6dc10d8013085e 0x4e049835300ce 0x2c2a381f90a91 0x62c3018424804f) (w 0x3c247815f0c22 0xd2c05087cb061e 0x57401381190442 0x24c1a98067036e)) (q (w 0x1ccc168400f8026 0x12dc1e9829d0ad6 0x59403385530016 0x24c0078353003a) (w 0x18d42868618801f 0x17f424083b902da 0x91c2888305024e 0x16da009c1cd00ce))) (q (q (w 0x12dc009824d0502 0xc1428885950016 0x19c2d3401380ce 0x3e0078542803b) (w 0x9e39b816f0c2d 0x4240f3805b0a7d 0x89c2888294806f 0xc14076820d03ba)) (q (w 0x3c0a3803700ce 0x144408040478aa6 0x19c182806704a2 0x154c0078037008e) (w 0xc142888594806f 0x51c0338047844e 0x50c00f0127 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4624909381275420335295130847510556),(1,8449424030210529992807),(2,72241361272592638654390301),(4,1044961019644944517),(5,1867902),(6,584369360696268334557657661469),(7,15301607464),(8,869295341852524572),(9,37887460547309336207350507479374168160),(10,106115154387097),(11,974901),(12,325348827401290810495617364372725725077607),(13,905332389907341457),(14,1026941675816583349),(17,63778216502048674079121540),(18,633900865099139614818897756188),(19,8117540273316545527836),(20,57181517578327),(21,79724055724060),(22,869294787264938012),(23,77524495597596),(24,4362510361),(25,923341288441741340),(26,66497856856301174167797788),(27,1026926828113887285),(28,8449433042359063699500),(30,42539210840643644973725444988363137121),(32,1867884),(33,869294242341322780),(34,58335319812791835864408089),(35,58337386221988990061117484),(36,507959),(37,42540123653067608339101475412367958113),(38,58337386221965893806948393),(39,1153056759436812414),(40,77380034168492422027870305),(41,56630755123273),(42,117658147291287),(43,120959433662611),(46,28083044889528070882869860003580444696),(47,8412706189045647376412),(48,6912925769),(50,9076770979995400216723),(51,1867821),(52,314473646569893875051563532364),(54,39715473597214220108377595729849139296),(56,7969961829223414095968),(57,1071986469457674284),(58,869295344738877536),(59,869294242341322796),(61,418882599000449049),(62,3914975527546003584284628838711324),(63,436889299586359321),(64,14765711456),(65,864791196161212460),(66,57430913236229549085499544),(67,6789226075725204103294),(68,74355690229866323643998252),(69,7121298997547969658976),(70,869295343665135712),(71,65289373785574159936569476),(72,8449509606301105332326),(73,68915892981000413274439721),(74,869298094524801150),(75,106115288703016),(76,869294245159436316),(77,10403078172),(78,14698111004),(79,9224241334948629471376),(80,8412584592407277011040),(81,9445840957362844712988),(82,9445858983856384753760),(83,869299193835241598),(84,269902364362202072475467218968),(86,7010609518208869310492),(87,1058449278807031852),(88,89070844805148),(89,990895282853199900),(90,16846201029),(91,846776247090708612),(92,990895282853085212),(93,454916892235472920),(94,106115154485344),(95,69825498644567),(96,7121235915262046609436),(97,8560226109437798056039),(98,609134810758514317694086152221),(100,16845996158),(101,8523661374),(102,8191178615430451503132),(103,120960776052780),(104,7969862739584237944928),(107,828762947690086502),(108,106113677910044),(109,1153050709974827110),(110,125907571646627),(111,95668317397088),(112,15705284636),(113,7121204390064655015964),(114,106113677860892),(115,88520954478620),(116,106113677795356),(117,88520417607708),(119,67627347935335),(120,869295344738877468),(121,106113677860960),(122,869298094457823328),(123,8117436690520821194780),(124,869278849178533932),(125,1058471818594418790),(126,619044375591205962499971268711),(127,69826908110910),(128,77378373754329411734568988),(131,869295891608338460),(133,131400163311678),(134,120960709066848),(135,9445602259984517677084),(137,2854811200683037243351951974268646164985036897),(138,125905155678252),(141,12013019161),(142,125905424130092),(143,9445602259981631406108),(146,1153056760510554238),(148,125905155432492),(150,6641584561993418833965),(151,12148088876),(152,4899282980),(153,92919941062758),(154,106114550341660),(155,125906229436562),(156,1867868),(157,14831845404),(158,100616522457190),(159,12953043046),(160,860279899013005438),(161,1153041915560050814),(162,106114213904428),(164,35737685041193),(168,869278849178107932),(169,1153052359444029566),(170,13422501913),(171,15301664869),(172,1031440325762523282),(173,1126035162142490787),(176,11073560617),(179,12080840769),(180,53332219764761),(181,125907571646617),(182,11745452076),(184,9224444023324233981996),(185,15771983916),(187,8670771446647633502252),(188,1941631),(189,129205368488099),(191,810740302977589293),(192,549496334043160617),(193,15369576544),(194,12617949348),(195,869295891608764444),(196,8707709976289287110700),(198,8707709976289286914092),(199,8707709976288884260908),(200,12953493673),(201,609136625475571461228856754278),(204,69825498636343),(205,8560320698775344799788),(207,977380085454258228),(208,609136625364764877852272533606),(209,140753461764222),(212,3911115109377618837544),(213,869295343664939052),(214,11879563308),(215,815244451554623516),(217,9445795942807652130918),(219,11879653420),(221,1153027620230922284),(239,12685058076),(242,9445804926914612150369),(245,13503584173789469401129),(251,57181383073833),(254,571992890495311913),(255,51682885427225),(256,990901882338869345),(257,7896026217644439642164),(261,846776789799190556),(262,106115556016156),(277,124806919266468),(278,106115490029721),(280,104466222497946),(283,1044961022799724708),(287,12953559068),(289,12683935772),(290,1490997),(291,106115557138476),(292,125907571097644),(293,1031425481885761682),(297,72240438993945642058694752),(298,12953575568),(299,12953575550),(300,42540042523427078370521400097104519264),(301,7895891080516546781208),(302,106115691372670),(303,106115691053182),(306,12349513756),(309,58035154771594429952524316),(312,468410098931572777),(314,1108014716318695526),(315,129757741654169),(317,9224403476630446973030),(319,71335183515813066667647072),(322,118210788573280),(324,125907840032812),(335,125909249663177),(336,125905423613996),(342,127558718603469),(344,13423403111),(345,14362927207),(349,70730204173731231738183724),(350,15369691337),(353,8707709976289622655020),(354,9445795942808189149329),(355,1031434826929086567),(356,477436542123081797),(357,499957839600238668),(363,138004414529632),(364,103915995889692),(366,125905088069676),(370,1067481769916956873),(371,8154384221869138329644),(374,477431043960963144),(375,12953559084),(376,14027432032),(377,12282388612),(379,65289373785582407280435347),(380,14026940512),(381,941364485729419361),(386,12953460780),(387,135255098613907),(388,1031445274437165220),(389,1062975420973605028),(390,138004079018200),(396,69218382739866198042026080),(398,191582771459945444490525537852807304383796637746954268),(399,122610110759111),(405,1044961020786016300),(406,125907236102188),(407,15369412652),(410,4685909894469454659609),(415,8449478081654275063852),(417,14564270176),(418,14564384864),(422,119311441272928),(423,972892975481552997),(424,141300197212256),(425,14563876960),(427,977398780306587745),(428,129207985283116),(429,1153047412648255532),(430,118760409923612),(432,7932928714642730197138),(433,1108009768114151602),(434,1071982617677865062),(436,1108009767845380251),(437,1044961021121699993),(438,6510190637),(440,794715),(441,745501),(445,1062975419094163500),(447,14832853020),(448,14832738400),(450,14832738332),(452,572022030372397118),(454,1031423831812808851),(455,495452590436966473),(456,9076816018191838273683),(457,122609975935072),(458,127558718480585),(459,122606217838688),(460,122610245099646),(461,122609976205438),(462,1004422578033385569),(464,1004422574275289185),(465,990895282853142556),(466,141300130111585),(467,941305654743367768),(468,9445858996502446194784),(470,122610379268192),(471,141302211256416),(473,140753998569598),(477,77681896472313778221187100),(481,99517749035036),(482,9445723876418527690848),(483,8523358263),(484,15369789542),(487,70125888882923499357519968),(490,869298644079075425),(493,2056318),(495,16577388670),(496,15906676780),(497,16577650814),(504,1031434827733975136),(505,16846250110),(506,16846119038),(508,60480052191273),(509,131407277252710),(510,9076870068534930620518),(511,9076870068534930358374),(512,4827797863493787298636242756108390),(513,16576921702),(514,125906699329699),(516,17248559230),(518,9445804952204318916652),(519,12147793964),(526,15638241382),(527,128108474212454),(528,128108473950310),(530,15637749862),(537,118210453495961),(538,106114550341785),(540,131403116462125),(550,15906725932),(551,106115020038270),(554,15906480172),(555,1044961021389996076),(559,16040943718),(560,16040943742),(562,16040050790),(563,986392784616701980),(564,16040452222),(567,1062975421308510252),(575,14698094688),(576,869299194304798816),(581,1031443074071699583),(582,99517815996548),(585,1153052361390276734),(590,16846241996),(592,1126003273217990700),(602,16846201052),(611,1058450378654670892),(612,9445859000902036996222),(613,9224480053219892379774),(614,1112506767919538279),(615,16577650790),(616,16577388646),(618,14698610716),(623,1058473471150161964),(624,468422194901843993),(627,66498041382307950154317852),(629,1031430429688012828),(633,9445804932963335544934),(635,6715425560590380023870),(637,855784545856987238),(638,106115154485292),(639,9445858987704877244542),(641,1053954471447281760),(642,8449437547607220232288),(643,68915708509045077676752924),(645,972877031757152284),(648,17248559200),(649,106114751643692),(650,8043699254927570395180),(652,1071984266945257574),(657,8671001142324062609452),(659,3252549),(660,12953460894),(663,103366241050668),(665,846776245546942508),(669,968384433085423718),(670,216061149134924),(674,116011094679596),(680,122060220735590),(682,1062975417483559014),(684,125906228920364),(692,450613),(694,9076716924704706773094),(696,1153027619828211756),(697,58337681351871520808796200),(699,67075108610089),(700,1031448572972048548),(701,8560158541694794252384),(703,108312969625746),(709,8707894635969509474406),(710,125908847100037),(711,55012803315553413962596396),(712,129208187396260),(713,819744746003333148),(714,9445602261634254635052),(717,135255098613943),(718,918840436520370278),(723,990910677895258156),(725,9445858996500970266750),(730,1108014716319056050),(732,14161297540),(735,7969898766733868572716),(738,217710416633932),(739,129207985578148),(740,109962437927015),(741,130307833151532),(742,1153027620096901273),(744,30240126771225),(745,1044961022128455724),(746,238715522013962265),(747,15705202892),(749,869294787197820956),(750,77379369892028441565323360),(751,106115557138460),(752,117657945514073),(753,8449437547608025669768),(755,12617973941),(756,1031434827734335590),(757,1941626),(760,125908242833573),(765,65289890294415920385376392),(766,869299193364873260),(768,67627884806247),(769,100067035111527),(770,869296443176157224),(771,29140413947945),(775,70125409069397757016703121),(776,1941725),(777,14765719699),(781,131400095686697),(782,292758717542408217),(784,633897541549340921010334974048),(785,56629748170793),(788,1049448671051579432),(789,97866870866067),(790,56631627382820),(791,115461875294316),(792,15235481796),(793,77380476813767555505176672),(795,30240126902313),(798,128657491828933),(800,69826371133527),(801,125908578615429),(802,125905088233574),(803,1031442526261944453),(805,9445858971761287086191),(806,117655663738962),(808,58337681405931213911490604),(809,572022031244599351),(811,7248551965),(812,1062977070777794662),(813,9224218811452062122128),(814,1466500),(819,15235514584),(821,129757741859017),(822,106115154387046),(826,106115154485412),(829,48382873935897),(836,1040492),(837,15905841244),(840,129208187396292),(841,12013813892),(842,14765711513),(844,1108014716520284262),(845,1044961022799323269),(846,125907571605606),(850,1126006022332670106),(851,56629748113444),(853,819750800968704165),(856,114905945145417),(858,129757741351014),(860,120960775897220),(862,1153051260939010159),(864,11073413173),(868,14765711561),(869,106115490029737),(870,1941596),(873,9445795941159391469737),(874,8188076061),(879,53329870954521),(880,9445602264933326987424),(882,1040476),(884,50581092016169),(885,6174449700),(886,14831493156),(890,1810559),(892,9076870068531105128550),(893,1126024166086426726),(905,106115020169379),(909,69825834000439),(915,129757741654118),(920,109961364119641),(921,14698610784),(922,1126035161941164215),(923,16846127320),(925,15705284704),(929,106115490046133),(935,7121298999747529744544),(937,106114550341728),(942,14765719731),(946,103366241173541),(948,436900846807261209),(951,4990002658265853808806547877462162),(955,128658230165701),(957,1031449121452834983),(958,463918595274367001),(960,876589),(975,6510092313),(976,8523620381),(977,574464631308560197744541761668),(983,74356059178275094559613072),(990,8449514110450958409861),(994,436897547735506969),(995,101167217803411),(1000,69826908110942),(1004,999917328065290387),(1010,125908578615497),(1014,125909316739225),(1017,1062977070777917636),(1026,1058452027922071727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x91c00586f50039 0x4a00ec0670142 0x74050800f028e 0x151a009c00b0dea) (w 0x19c009801d89fa 0xb5c2504013806e 0xbbc12884c70bfa 0x4c1a180670126)) (q (w 0x9340854037801e 0x12dc033851500e6 0x40c2c740738016 0x1c03981d10c5a) (w 0xe0431e843f052e 0x169c399834f0622 0x16fc27e85450a5e 0x4c1a18037048e))) (q (q (w 0x51c03385530832 0x164c0034013801e 0x2c2ee81ba806f 0x1444033801301e6) (w 0x6ea009c00b0dea 0xd4c013407384aa 0x28611485e68127 0x151a055c067019d)) (q (w 0x154c20c80ab03ee 0x33e1b781388157 0x152a055c00f0156 0x14fc33d80ed8026) (w 0x2ae055833106a6 0x141c1dd81cb0639 0xb641a185450142 0x2ac09d80670a16)))) (q (q (q (w 0x3e00781470026 0x196a009c16701d9 0x3c00940a18162 0x3c0738092801f) (w 0x90c03380ab0276 0x67a007c0670156 0x4e41b7802700be 0x4e0728067041a)) (q (w 0x9e10684e70515 0x2cc02fc09d05a1 0x151a019c0e10066 0x13a415d4093848a) (w 0xfc250816d0952 0xcc06c80e90a26 0x19c1068251098e 0x9cc2b4820a8067))) (q (q (w 0x4a04ec067041a 0x2c04e802d0332 0x4e019853f001e 0xfc0b680ad0319) (w 0x364074851304aa 0x14cc1134033841a 0x2cc013802f0136 0x8c2013c20d0172)) (q (w 0x1154226816d00be 0x3a4019803f04aa 0x834182802701b2 0x1e40a38067019e) (w 0x5142a140278026 0x9e0338027048a 0x834128807d0ca1 0x1e40338543042e))))) (q (q (q (q (w 0x168a009c013004e 0x72017c5a50aa2 0x4c20c81f700ce 0xba009c553004e) (w 0x19043e88387025e 0x3c033840d08b2 0x160200ec00b096e 0x19c00e80278106)) (q (w 0x760098079087e 0x6dc21286b10911 0x105c007834100ce 0x91400e80270aa6) (w 0x1e421f801300ce 0x1684329859e803b 0x150c20681af08b2 0x3c1d284b700ce))) (q (q (w 0x14fc12280130016 0x3c1d2843f003a 0x7602080130016 0x93c27b83890595) (w 0xc408d826b0b3e 0x152c26c806700f2 0x110400584b7001e 0x9e0098553088a)) (q (w 0xda017c3c70015 0x179c0e6840f0002 0xbc2cf82d90a8a 0x19c013853f0176) (w 0x4c00e854b0aa6 0x60058689001e 0x2009c0130a95 0x3a000c55302ae)))) (q (q (q (w 0x2242a3401d8f3e 0x19c268801d0a7e 0x55c0098001001e 0x13ec2a1401d8aa6) (w 0x2ec00580cb049a 0x2e2a9800f0062 0x14fc054805d0a85 0x154c00780310176)) (q (w 0x9c205800a804f 0x7400980310a7e 0x602080010aa6 0x400783770271) (w 0xbdc06b83608003 0x8641a4853b00d6 0xf5c000400b802a 0x16d424e84b2801f))) (q (q (w 0x4e000869b0cba 0x200ec0990b01 0x133c009402789d6 0x7401385a505fe) (w 0xf2420e82ad0332 0x3dc02440138002 0x4ec2a385df005f 0x4e016813f0026)) (q (w 0x1ad42a381210a85 0xb60008689087e 0x121c0aa82eb0f89 0x16740e284f30af6) (w 0x4c01684650812 0x41e4841d055a 0xd1418686fa8027 0x312016c0010792)))))) (q (q (q (q (q (w 0xe6411b403384ae 0x71427986ab055e 0xffc1fe84c90076 0x1194204859d0192) (w 0xf2420e82ad0806 0x1b424140378002 0x144420e83e1060a 0x1b9201fc0010306)) (q (w 0xe54317404180f6 0xa8c393841f087e 0x156400040498002 0xf240e6819280bb) (w 0x426782ff083a 0x17c2bb85c280bf 0x13640cc804900ba 0x19e197800080bf))) (q (q (w 0xf240e683db0df5 0x17c01b407b8002 0x177c0a382730416 0x7c42f884b280bf) (w 0x1f600081cd07b6 0x82c2ef813b005d 0x7fa017c5df04e6 0x17c0174089870e)) (q (w 0x100c11d807c805f 0x17e00083c90f42 0xbe42bf849f013d 0x6cc1e786590342) (w 0xf2420e85110d6a 0xfc404082af080a 0x1b941b781470002 0x1a41c38689087e)))) (q (q (q (w 0x1b943c0837306f2 0x17c25b84d900ce 0x100423d825280fb 0x1ad40d983cf03d2) (w 0x51c157841d0a22 0x1a2421f86e506de 0x1a41c380810002 0x1e041b9836f06f2)) (q (w 0x136403e82470dca 0x402f83f1096e 0x1a4201803280d3 0xbc000805f0792) (w 0x2da009c0130a8e 0xf24210869b0242 0x1c6c2c1402f8002 0x17ac2aa40338b0a))) (q (q (w 0x426c80330242 0x16ec02085bc8067 0x18742d640418e36 0xdbc0e6802d0082) (w 0x9943d084ef07e2 0x17401981470452 0x4c2a3807909b2 0x77c017402d8002)) (q (w 0x11941fe402f8a86 0x420183c90842 0x51c11482648067 0x20a017c079005e) (w 0x1b342aa404180f2 0x1e7c1bb85850242 0x1ec157405d8002 0x150c00083f10066))))) (q (q (q (q (w 0x4dc35a403380ba 0x12cc2788303087e 0xddc36a84d7039a 0x140a02ec0010792) (w 0xf2420e82ad0b22 0xfc42dd81610002 0x1874000840300ba 0xb401780410066)) (q (w 0x17a2009c0130a8e 0x1bec25982af0606 0x119415680c907fa 0x420183c9083a) (w 0xbe1508000805b 0x1e8c09987c7000d 0x108434d8121043a 0x1a019c0010792))) (q (q (w 0x108434d838d0e26 0x8b2020c0010792 0x151c009853f07aa 0x14141a9848a80bb) (w 0x4c29f821f00ba 0xca02ec0010a8e 0xdc00081210d3a 0xcc02080368067)) (q (w 0x7ba019c54700ba 0x15642a34037891a 0xe3401b40418002 0x108434d82210242) (w 0x152a01bc0010792 0x152401b854303fa 0x4c019853f0082 0x191c00340338a8e)))) (q (q (q (w 0x12c40e881cf055e 0x1194016836b07fa 0x420183c9083a 0x4c2a3853f0066) (w 0xd441fa86328027 0x18ac1b482d08067 0x162c179869900c6 0x9241f082af08de)) (q (w 0x13441e4841d055a 0xab42b640378002 0x97400083c9083a 0x17606383a08083) (w 0x202fc42d0001 0x48400040638546 0x1e6215800080d3 0x203dc3e10001))) (q (q (w 0xf34000407d8796 0x2661f280008107 0x204dc3ef0001 0xfa4000409d87da) (w 0x2ae1f380008153 0x2056c2a90001 0x114400040b1854e 0x2de007829a8167)) (q (w 0x205cc4290001 0x4ac00040bb822e 0x31e0918000818b 0x2065c1110001) (w 0x112c00040cf87d6 0x366007862881af 0x2070c69b0001 0xa7c00040e78656))))))) (q (q (q (q (q (q (w 0x3b63de800081d3 0x207bc7f30001 0x148c00041098512 0x4463bb80008217) (w 0x208bc30b0001 0x9dc00041198c86 0x48e09b80008243 0x2093c58d0001)) (q (w 0x137c000412b865a 0x4ce1ad8000825f 0x209bc5e30001 0x12d400040b5816a) (w 0x4fe2c580008273 0x20a2c6b50001 0x9240004157883a 0x57e1e4800082bb))) (q (q (w 0x20b0c66b0001 0xb1c00041658d22 0x3ee07d800082df 0x20bac38d0001) (w 0x8dc000417d8612 0x64e2bc80008317 0x20cac3650001 0x3c16440038006)) (q (w 0x65e3938000801f 0x206ec0dd0001 0x56c000415982b2 0x6663f2800082b7) (w 0x20cec33f0001 0x454000419f85ca 0x66e0cd8000822b 0x20d0c4570001)))) (q (q (q (w 0x1fb400041af88de 0x47608e80008363 0x2094c1290001 0xc6400040398072) (w 0x6d615e80008367 0x20dbc5d30001 0x92c000416b82d6 0x6f620280008373)) (q (w 0x20dfc2dd0001 0x1b4c00041c38b8e 0x7461bd8000839f 0x2048c0910001) (w 0x1b400041d584ea 0x26004800080db 0x20edc3950001 0xd6400041838306))) (q (q (w 0x7a6156800083cf 0x20f6c6450001 0x1dec00041f384f6 0x4c422482ec8003) (w 0x19d427883ab0206 0xd0427784dd09b6 0x8440e5819d01a6 0x314067419d86ee)) (q (w 0x1bd409c40cf815a 0x2d605a80aa83ef 0x33c2dc81f703e5 0x62a067c15f02ae) (w 0x13440af80bb0b36 0x72c01680cf02ae 0x56a009c0130a8e 0x10fc0a2402d89d2))))) (q (q (q (q (w 0x4c2a486c10d12 0xbe017803e819f 0x153a01fc33d0a99 0x914009415b8d2a) (w 0x7ce1ed84b28397 0x157a0fbc41b056d 0x55c05a41f984b6 0x2d60af81d30df6)) (q (w 0x117c2bf83910221 0x6fc02880ab022a 0x13440af815703d2 0x6fe1c8800680a3) (w 0xb4205ac0b50395 0x7a434c81fb89aa 0xabc268815f02ae 0x1240e580b506ae))) (q (q (w 0x80205ac0130dbe 0x1ec05a41fd815a 0x1f6402e8058816b 0x75c17f81bf00de) (w 0xdc400781f680bb 0x150c2a684430892 0x3ec168400f8d12 0x19b400780b481f7)) (q (w 0x152c02487310396 0x3ea05ac0130062 0x14fa07dc15703d2 0x77401740b5816a) (w 0x4c01880b50a96 0x14640bf857e805f 0x55c03681ed0156 0x65c33681dd02be)))) (q (q (q (w 0xc42a5817909b2 0x2d400981cb005e 0x5dc168402f8a7e 0x16e4084813d022a) (w 0x13440e981f30602 0x1cd2036c15f035e 0x175c0e584d102be 0x1154226802f07b6)) (q (w 0x1b60e5802f00da 0x126c2a686c90c99 0x1ba40f0813106de 0xd0400b8543020a) (w 0x72c336806d0026 0xe5c1fd876e802f 0xc4c25484ff0b56 0x7841c081c7021a))) (q (q (w 0x274081817f05a2 0x774268815f0156 0xd4406d81110cda 0x72c017803304ba) (w 0xd4406d82d10166 0x72c017803304ba 0x5e0368013002e 0x152a019c4650329)) (q (w 0x5e0098031002e 0x72a018c4d10081 0x156a019c02f0066 0xc42b080330292) (w 0xbc0e5801700da 0x33c0d580178026 0x5140bf813e805f 0x540cb82af0063)))))) (q (q (q (q (q (w 0x5e40ee80170016 0x2e0678013005e 0xdc03d815d00a1 0x2c06783a5002e) (w 0xebc1d684888017 0x1c419481ad0d2a 0xdc03d806b05fe 0x5c1a984d102ae)) (q (w 0x242005c0cf0016 0xc2017c01702d6 0xc634482af087e 0xbc0ee80170692) (w 0x4b409e81d48067 0xbcc1b1818b05a2 0x1ac17f83290232 0x7a401784d1002e))) (q (q (w 0xcc018815702be 0x4c01781dd0092 0xc60af80fa805f 0x2e067802f0015) (w 0x1a017c6930df5 0xc04183802d0232 0x1be401782ae8067 0xff400b816b01c2)) (q (w 0xc7c265402f82be 0xb4019814106aa 0xffc01780310602 0x57c232815707fa) (w 0x7741ed8403002e 0x23a005c00b0026 0x49c18785fb0046 0x5e3d0820c8027)))) (q (q (q (w 0x119a011c2450405 0xb60e98251047e 0x5f2017c2430069 0x68409782d106fe) (w 0x1b22018c05f023a 0xc407180230dea 0xdbc07b83128047 0x18c34486e5087e)) (q (w 0x8e01180f100be 0x16e40d781e70b95 0xc618984ad0602 0xb42019c07d05a1) (w 0xe141bf86e5015e 0x18c106803106de 0x1a9402a80fc8063 0x128c01ac00b047e))) (q (q (w 0xde12883130272 0xda020c6e90a85 0x151c0da804106de 0x582018c0630062) (w 0xf6c01a4037887e 0x5ec07482d0806b 0x20c128823f005a 0x8e01180930062)) (q (w 0x6940b0868b0181 0xcc00584130296 0xc4c1b7838506fe 0x7c408180c50b72) (w 0x77403181cd003a 0x19c2ef8027037a 0x9e1818158803b 0x1d3a00ec01d0045))))) (q (q (q (q (w 0x8fc10b8085026a 0xa1c012402384a2 0x102412b83db004b 0x5940cf40318182) (w 0x2e403183550242 0xa2c06685288093 0x10cc128802d073a 0xb610c809501ca)) (q (w 0x25420481530061 0x12400e4051847e 0x2a42bf80aa803b 0x71404f84af03b2) (w 0xf6c018846908e6 0xc611f80510182 0x74031834306b9 0x1560348192803b))) (q (q (w 0x8d40a1839b0009 0xf6c0278125014e 0xf8c0e6823b04ae 0x40c21f809a800b) (w 0x15740e481e109e2 0x18c1bb81690abe 0x21c3d7406b8bc2 0x1c0eb87a107be)) (q (w 0x85c0e0801b01da 0x740da82b300d6 0x2c06e806300be 0x17e05c806a8037) (w 0xe2c1ed840909fd 0x1b7c3b485a5070e 0x40c05c80e680d7 0x1ac2ae80410dd6)))) (q (q (q (w 0x18c1bb85e100be 0x6e0da801d0036 0x874034822b00a9 0x102424940418036) (w 0xfe422c87a104ae 0x15600585b10b12 0xb1404d80c5003d 0x10240618657087e)) (q (w 0xcd400580630172 0xbac3b4838700aa 0x34c2f083770756 0x6742a1401f803a) (w 0x79200fc01d003e 0x95c22c82350812 0x157c0fc83f907b6 0x2c11d81cd0ab6))) (q (q (w 0x7e00f823b0e86 0x8cc11a843903c9 0x73411d83db04ae 0x6c0da801e80ab) (w 0x2e40db401b8082 0xddc01b84f0803f 0x6e00d801d0362 0x761aa8063003d)) (q (w 0xb0a00dc01b0305 0x58a00fc753050e 0x62401586030042 0x4ac08e818f015a) (w 0x70400d820d00f6 0x54011402b8016 0x162011c7a10126 0x1bc3ec803306ce)))))))) (q (q (q (q (q (q (w 0x1c05882f300ba 0xbfc15881fd0402 0x1a01bc00b09a6 0x6c01b404180ba) (w 0x16603d81d0806f 0xdfc01981af0081 0x134c02c8037070a 0x2c00d807b0562)) (q (w 0x42408581fa8067 0x5c18281fd0d72 0xcc37a801b06ae 0x3a00bc7a10126) (w 0x5c011801b0e62 0x1e8411f802c801f 0x1602007c093001e 0xaa00bc2eb039e))) (q (q (w 0x1b7c022858701b2 0x6c2d185630b5e 0x89c03c802a8047 0x5a015c00f020e) (w 0x1f14204804500f6 0x183a00bc55d0b3e 0x2a417d84690002 0x47409981a10906)) (q (w 0x156a000c07b00f2 0x1342af402d8dbe 0xc14000802d00fe 0x8c01580170812) (w 0x600d8731001e 0x13a008c00f0022 0x15742048769070e 0x8e36f8562802f)))) (q (q (q (w 0x5c011807f0a7d 0x3c398800107be 0x28a000c01b0022 0x30411f81d3004a) (w 0x10241ef825d07b6 0x4600780930002 0x13fc0e78387074d 0x13c426b802d087e)) (q (w 0x10241bb86d50dd2 0x24c1ef8011002e 0x3c00d87310002 0x12c23080188003) (w 0x88c03c81c10526 0x4600584090036 0x8fc2e684790061 0x54420480510182))) (q (q (w 0x1343028570802f 0x10d200cc4090b3e 0x704008804b08d2 0x102400d822300f2) (w 0x7ac2c040118016 0x112429e85370022 0x641b8878109e2 0x2c00b859f06ee)) (q (w 0x46000800f048a 0x86400a84090079 0x4008800b04ba 0x35c13f4001801e) (w 0x6cc07a800b04b2 0x1e404985110036 0x1652007c5430002 0x40234011860a))))) (q (q (q (q (w 0x15a00ac00f028e 0x8c400382e705c6 0x5b4094800d031a 0xe40808481003e) (w 0xbbc2ca81bb0bfa 0x1ec28881d304a2 0x3600a8001060a 0x562af85d50bb5)) (q (w 0x3400bc1050299 0x2c00784130a8e 0x66014800a801b 0x93417c86bd01fd) (w 0x144425c81bb00e6 0x10fc079800b060a 0x5c2a3401f8d12 0x40058413003e))) (q (q (w 0xa12006c00d001e 0x3e005801b0562 0x188200bc3b30bf9 0xbe40e784870c22) (w 0x7e0e0835104be 0x3400080750125 0x89c2e881868047 0x156c000800d0b06)) (q (w 0xd2012c5470046 0x3c014c3df04ba 0x68c22c838e8057 0xac02d81e30932) (w 0x156c012800f0b12 0xd442a380230b0e 0x2c00d8001001a 0xbc40598484801f)))) (q (q (q (w 0x16941d481a50192 0x167c3be861b0c46 0x8e00585a30aba 0x181a008c3510021) (w 0x8c0088637002a 0x3c0a38351044e 0x4600d8001001a 0xd441ed80a50051)) (q (w 0x974000800f028e 0x5a00ac00d0022 0x5e1ef825d06a2 0xa1422c838f0ac9) (w 0x181c2b184990346 0x5c00582b10baa 0x3c0088547002a 0x6c000800d06a2))) (q (q (w 0x70400f8572801f 0x46079814700f2 0x124a00ac0610015 0x16941c9834d01a2) (w 0x442c0861b002a 0x167c00d85a306a2 0x88c00f86e08023 0x56079835100f2)) (q (w 0x5407c86370a85 0x3c00685490022 0x34007808d0002 0x3603380018002) (w 0x179a007c01b0a99 0x25c3d080010bbe 0x13640c040118002 0x44006800f082a)))))) (q (q (q (q (q (w 0x264259400d8016 0x7c409c8313099a 0x13bc1b78081004e 0x136400081cd0476) (w 0xc4a007c00b001a 0x6f401381f10afe 0x460e6813b0746 0x400d81910b0d)) (q (w 0x44c24886d4802b 0x400d810f00f2 0x2c00784090972 0x2c00a84110a86) (w 0x5e3658000802b 0x5e00b827d003d 0xec010800903dd 0x70409b80170116))) (q (q (w 0x6c034821d00f2 0x3c00a85430002 0xf6c0f282348013 0x10240e6823b04ae) (w 0x8ec3b240158002 0x3c00a4017839a 0x2c00483f908b2 0x124c04485c2802b)) (q (w 0x1dc0218257000a 0x158c1a880010036 0x2c00d83f908b2 0x1a9c00b8000803f) (w 0x2400a801f0016 0x6f402a4009801e 0x4204823b00ce 0x8ec0c24015801e)))) (q (q (q (w 0x201439d40178002 0x5c091809f00ae 0x12042d884e1052e 0x95c1ed8005046a) (w 0x10440e6823b00ee 0x3c0008409023e 0x157c00d85af002a 0x113a002c00b0012)) (q (w 0x160008005001e 0x3ba004c1910001 0x172436a84d70c96 0x6c204811f0012) (w 0x4002800d03ea 0x2f400240098016 0x152c000c0090002 0x12004c167000b))) (q (q (w 0x282006c53f0f3e 0x4405d80c501d6 0x46c1e1813903be 0x14004800d0276) (w 0x552004c0050cf6 0x14fc00680090306 0x1a5405f854e8013 0x3600486e506de)) (q (w 0x44423083f302e1 0x19426a8311000e 0xf8c17f83490232 0x2400e82b100f6) (w 0xdfc017400f8016 0x70c05482d1095e 0x161c095811d0162 0x2403d801d01b2))))) (q (q (q (q (w 0x2c007854f00a6 0xb540d4400d801a 0x9e41d584db0cae 0xddc06a83710daa) (w 0xada006c005001a 0xdb42e28527016e 0x1e04024854d0822 0x3600680090016)) (q (w 0x2419e816f0a99 0x6d42c440118016 0xccc19e80110b0e 0xdbc0ad400d801a) (w 0x153a008c0090dca 0x104c00c8011001e 0x1b52007c00b001a 0x34209800f0c02))) (q (q (w 0x151a007c00b0972 0x2c209854b04e2 0x3e006800f0002 0xfc0cc80b903b5) (w 0x6e2007c00f0662 0x5d40018221091a 0xe2a1800b0012 0x104c03381a7029d)) (q (w 0x3c00680050016 0x62c0888630801b 0x3423f83530386 0x4a007c0790012) (w 0x341a986130102 0x1bb418740118012 0x32c06385470b72 0x341a9800f0206)))) (q (q (q (w 0xc6a007c5430012 0x12e42d185a5066e 0xc3c17e80810306 0x2c004800d06a6) (w 0x411280108027 0x11d423b83c48003 0xe40cd817101be 0x2406b800d06a6)) (q (w 0x44400980010292 0xc543ae8667000e 0xd4c30981270e6e 0x3c0a3847f000a) (w 0x6004800d0306 0x1f423081730879 0x135c08b83110222 0x52437584ef0206))) (q (q (w 0x11fc00283530dea 0x34308836f001e 0x600080090a8e 0x19c00040038006) (w 0x69c209814e8003 0x14000800b0006 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h28 h30 h33 h56 h58 h60 h62 h64 h74 h93 h106 h120 h122 h126 h188
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1384,Z2643,(R u65 Z21 65)⟩,⟨Z577,Z1638,(R u120 Z2906 120),Z577⟩,⟨Z859,(R u121 (R u106 Z2096 106) 121),Z3258,Z859⟩,⟨Z1089,(R u106 Z2366 106),Z3981,Z1089⟩⟩,⟨⟨(R Z189 u67 67),Z1434,Z2677,(R Z189 u67 67)⟩,⟨(R u93 Z644 93),Z1751,(R u121 Z2936 121),(R u93 Z644 93)⟩,⟨Z905,Z2205,Z3420,Z905⟩,⟨(R u71 Z1174 71),(R Z2432 u103 103),Z4019,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z361 71),(R u93 Z1531 93),(R u62 Z2758 62),(R u71 Z361 71)⟩,⟨(R u71 Z740 71),Z1861,(R u57 Z3011 57),(R u71 Z740 71)⟩,⟨(R Z964 u67 67),(R u60 Z2242 60),(R u3 Z3897 3),(R Z964 u67 67)⟩,⟨(R u120 Z1226 120),Z2485,Z4074,(R u120 Z1226 120)⟩⟩,⟨⟨Z520,Z1589,(R u120 Z2834 120),Z520⟩,⟨Z794,(R u101 Z1937 101),(R u121 Z3142 121),Z794⟩,⟨Z1018,(R u101 Z2310 101),Z3945,Z1018⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2563 u58 58) u178 178),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1390,Z2647,(R u65 Z64 65)⟩,⟨Z591,Z1651,(R u120 Z2911 120),Z591⟩,⟨Z879,(R u106 Z2145 106),Z3262,Z879⟩,⟨Z1124,Z2385,Z3991,Z1124⟩⟩,⟨⟨Z285,(R Z1445 u124 124),(R u120 Z2685 120),Z285⟩,⟨(R (R Z675 u30 30) u142 142),(R u106 Z1758 106),(R u121 Z2940 121),(R (R Z675 u30 30) u142 142)⟩,⟨Z909,Z2219,Z3661,Z909⟩,⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R Z2458 u64 64) u176 176),Z4029,(R (R (R Z1205 u8 8) u23 23) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),Z1538,(R u62 Z2773 62),(R u71 Z366 71)⟩,⟨(R u71 Z749 71),Z1870,(R u121 Z3036 121),(R u71 Z749 71)⟩,⟨(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148),(R u106 Z2253 106),(R u3 Z3905 3),(R (R (R (R Z991 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u57 Z1239 57),(R u121 Z2516 121),Z4109,(R u57 Z1239 57)⟩⟩,⟨⟨Z526,(R u93 Z1594 93),(R u120 Z2841 120),Z526⟩,⟨Z798,Z1957,(R u121 (R u93 Z3150 93) 121),Z798⟩,⟨Z1022,(R u101 Z2320 101),Z3954,Z1022⟩,⟨Z1325,(R Z2589 u122 122),Z1325,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1421,(R u60 Z2655 60),(R u65 Z71 65)⟩,⟨(R Z596 u74 74),Z1656,(R u57 Z2923 57),(R Z596 u74 74)⟩,⟨Z894,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3300,Z894⟩,⟨(R u71 Z1158 71),Z2412,Z3998,(R u71 Z1158 71)⟩⟩,⟨⟨Z291,(R u93 Z1494 93),(R Z2697 u124 124),Z291⟩,⟨(R Z700 u74 74),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u121 Z2944 121),(R Z700 u74 74)⟩,⟨Z945,Z2223,Z3670,Z945⟩,⟨(R u120 Z1215 120),Z2465,Z4042,(R u120 Z1215 120)⟩⟩,⟨⟨(R u71 Z370 71),(R u93 Z1580 93),(R u120 Z2791 120),(R u71 Z370 71)⟩,⟨Z770,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z3040 121),Z770⟩,⟨(R (R (R Z996 u4 4) u28 28) u148 148),(R u106 Z2260 106),(R u3 Z3925 3),(R (R (R Z996 u4 4) u28 28) u148 148)⟩,⟨(R u121 Z1271 121),(R u121 Z2529 121),Z4142,(R u121 Z1271 121)⟩⟩,⟨⟨Z538,Z1604,(R Z2858 u103 103),Z538⟩,⟨Z802,(R u120 Z2051 120),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z802⟩,⟨Z1056,(R u62 Z2332 62),Z3961,Z1056⟩,⟨(R (R Z1339 u74 74) u122 122),Z2594,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨Z184,Z1426,(R u60 Z2662 60),Z184⟩,⟨(R u93 Z628 93),(R (R (R Z1734 u2 2) u33 33) u42 42),(R u57 Z2927 57),(R u93 Z628 93)⟩,⟨Z901,(R (R Z2191 u35 35) u171 171),Z3324,Z901⟩,⟨(R u71 Z1167 71),Z2420,Z4011,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1498 93),(R u101 Z2742 101),(R u71 Z320 71)⟩,⟨(R Z704 u74 74),(R (R (R Z1843 u4 4) u35 35) u164 164),(R u60 (R u57 Z3001 57) 60),(R Z704 u74 74)⟩,⟨Z952,Z2232,Z3823,Z952⟩,⟨Z1222,Z2479,Z4049,Z1222⟩⟩,⟨⟨(R Z436 u74 74),Z1584,Z2806,(R Z436 u74 74)⟩,⟨Z787,(R u37 Z1913 37),(R u62 (R u57 Z3106 57) 62),Z787⟩,⟨Z1002,Z2276,Z3939,Z1002⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2548,Z4153,(R u121 (R u93 Z1279 93) 121)⟩⟩,⟨⟨Z546,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2892 120),Z546⟩,⟨(R u65 Z840 65),(R u120 Z2057 120),(R (R Z3234 u64 64) u191 191),(R u65 Z840 65)⟩,⟨(R u93 Z1064 93),(R u62 Z2349 62),Z3972,(R u93 Z1064 93)⟩,⟨(R (R (R Z1363 u19 19) u28 28) u155 155),(R (R (R Z2619 u19 19) u35 35) u179 179),(R (R (R Z1363 u19 19) u28 28) u155 155),(R (R (R Z1363 u19 19) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1386,Z2644,(R u65 Z22 65)⟩,⟨Z579,Z1641,(R u120 Z2907 120),Z579⟩,⟨Z864,(R u121 (R u106 Z2100 106) 121),Z3259,Z864⟩,⟨Z1103,(R u106 Z2368 106),Z3982,Z1103⟩⟩,⟨⟨(R Z190 u67 67),Z1437,(R u120 Z2679 120),(R Z190 u67 67)⟩,⟨(R Z647 u69 69),(R u106 Z1752 106),(R u121 Z2937 121),(R Z647 u69 69)⟩,⟨Z906,Z2214,Z3551,Z906⟩,⟨(R u71 Z1175 71),(R Z2434 u103 103),Z4022,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z362 71),(R u93 Z1532 93),(R u62 Z2762 62),(R u71 Z362 71)⟩,⟨(R u71 Z742 71),Z1865,(R u57 Z3012 57),(R u71 Z742 71)⟩,⟨(R Z966 u67 67),(R u60 Z2243 60),(R u3 Z3899 3),(R Z966 u67 67)⟩,⟨(R u120 Z1227 120),Z2486,Z4106,(R u120 Z1227 120)⟩⟩,⟨⟨Z522,(R u93 Z1590 93),(R u120 Z2836 120),Z522⟩,⟨Z795,(R u101 Z1938 101),(R u121 Z3143 121),Z795⟩,⟨Z1019,(R u101 Z2313 101),Z3948,Z1019⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z2565 u58 58) u178 178),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1391,(R u60 Z2649 60),(R u65 Z65 65)⟩,⟨(R Z593 u74 74),Z1653,(R u57 Z2919 57),(R Z593 u74 74)⟩,⟨Z882,(R u106 Z2148 106),Z3263,Z882⟩,⟨Z1125,Z2388,Z3992,Z1125⟩⟩,⟨⟨Z287,(R u93 Z1487 93),(R u120 Z2686 120),Z287⟩,⟨(R (R Z676 u30 30) u142 142),(R Z1761 u97 97),(R u121 Z2941 121),(R (R Z676 u30 30) u142 142)⟩,⟨Z910,Z2220,Z3663,Z910⟩,⟨Z1210,(R (R Z2461 u64 64) u176 176),Z4033,Z1210⟩⟩,⟨⟨(R u71 Z367 71),Z1540,(R u120 Z2780 120),(R u71 Z367 71)⟩,⟨(R u71 Z751 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3037 121),(R u71 Z751 71)⟩,⟨(R (R (R Z992 u19 19) u28 28) u148 148),Z2254,(R u3 Z3909 3),(R (R (R Z992 u19 19) u28 28) u148 148)⟩,⟨(R u121 Z1265 121),(R u121 Z2519 121),Z4113,(R u121 Z1265 121)⟩⟩,⟨⟨Z529,(R u93 Z1595 93),Z2843,Z529⟩,⟨Z799,Z2011,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z799⟩,⟨Z1050,(R u101 Z2322 101),Z3955,Z1050⟩,⟨(R Z1336 u122 122),(R Z2591 u122 122),(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨Z181,Z1422,(R u60 Z2656 60),Z181⟩,⟨Z597,Z1657,(R u57 Z2924 57),Z597⟩,⟨Z895,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R u120 Z3310 120),Z895⟩,⟨(R u71 Z1161 71),Z2414,Z4000,(R u71 Z1161 71)⟩⟩,⟨⟨Z293,(R u93 Z1495 93),(R u37 Z2703 37),Z293⟩,⟨(R Z701 u74 74),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R u121 Z2945 121) u122 122),(R Z701 u74 74)⟩,⟨Z947,(R u60 Z2229 60),Z3689,Z947⟩,⟨(R u120 Z1217 120),Z2466,Z4043,(R u120 Z1217 120)⟩⟩,⟨⟨Z386,(R u93 Z1581 93),(R u120 Z2792 120),Z386⟩,⟨Z771,Z1905,(R u121 Z3041 121),Z771⟩,⟨Z999,(R u106 Z2262 106),(R u3 Z3927 3),Z999⟩,⟨(R u121 (R u93 Z1274 93) 121),(R u121 Z2532 121),Z4146,(R u121 (R u93 Z1274 93) 121)⟩⟩,⟨⟨(R Z540 u67 67),Z1606,(R u120 Z2889 120),(R Z540 u67 67)⟩,⟨Z803,(R u120 Z2053 120),Z3211,Z803⟩,⟨(R u93 Z1058 93),(R u62 Z2339 62),Z3963,(R u93 Z1058 93)⟩,⟨(R (R Z1340 u74 74) u122 122),(R (R Z2615 u35 35) u179 179),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨Z186,Z1428,(R u60 Z2667 60),Z186⟩,⟨(R u93 Z631 93),(R (R (R Z1737 u2 2) u33 33) u42 42),(R u57 Z2928 57),(R u93 Z631 93)⟩,⟨Z902,(R (R (R Z2194 u11 11) u35 35) u171 171),Z3376,Z902⟩,⟨(R u71 Z1169 71),Z2427,Z4012,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1527 93),(R u101 Z2745 101),(R u71 Z321 71)⟩,⟨(R u71 Z733 71),(R (R Z1844 u4 4) u164 164),(R u60 (R u57 Z3002 57) 60),(R u71 Z733 71)⟩,⟨Z954,(R u60 Z2233 60),Z3854,Z954⟩,⟨(R u120 Z1223 120),Z2480,Z4067,(R u120 Z1223 120)⟩⟩,⟨⟨Z452,Z1585,(R (R (R Z2829 u23 23) u39 39) u56 56),Z452⟩,⟨Z788,(R u101 Z1934 101),(R u62 (R u57 Z3110 57) 62),Z788⟩,⟨Z1009,(R u37 Z2278 37),Z3940,Z1009⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2554,Z4157,(R u121 (R u93 Z1280 93) 121)⟩⟩,⟨⟨(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140),Z1634,(R u120 Z2895 120),(R (R (R (R Z570 u4 4) u11 11) u28 28) u140 140)⟩,⟨(R u65 Z843 65),(R Z2059 u103 103),Z3240,(R u65 Z843 65)⟩,⟨(R u93 Z1067 93),(R Z2351 u42 42),Z3974,(R u93 Z1067 93)⟩,⟨(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),Z2627,(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1365 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1388,Z2645,(R u65 Z31 65)⟩,⟨Z581,Z1647,(R u120 Z2909 120),Z581⟩,⟨Z875,(R u121 Z2106 121),Z3260,Z875⟩,⟨Z1121,(R u106 Z2373 106),Z3984,Z1121⟩⟩,⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R Z1442 u124 124),(R u120 Z2680 120),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,⟨Z652,(R u106 Z1753 106),(R u121 Z2938 121),Z652⟩,⟨Z907,Z2217,Z3613,Z907⟩,⟨Z1182,Z2435,Z4026,Z1182⟩⟩,⟨⟨(R u71 Z364 71),(R u93 Z1534 93),(R u62 Z2770 62),(R u71 Z364 71)⟩,⟨(R u71 Z745 71),Z1867,(R u57 Z3013 57),(R u71 Z745 71)⟩,⟨(R Z969 u67 67),(R u106 Z2250 106),(R u3 Z3901 3),(R Z969 u67 67)⟩,⟨(R u120 Z1228 120),Z2487,Z4107,(R u120 Z1228 120)⟩⟩,⟨⟨Z523,(R u93 Z1591 93),(R u120 Z2837 120),Z523⟩,⟨Z796,(R u101 Z1939 101),(R u121 (R u93 Z3144 93) 121),Z796⟩,⟨Z1020,(R u101 Z2316 101),Z3952,Z1020⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2577,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1392,Z2650,(R u65 Z67 65)⟩,⟨(R Z594 u74 74),Z1654,(R u57 Z2920 57),(R Z594 u74 74)⟩,⟨Z891,(R (R u106 Z2164 106) u122 122),(R u120 Z3298 120),Z891⟩,⟨Z1126,Z2409,Z3993,Z1126⟩⟩,⟨⟨Z288,(R u93 Z1489 93),Z2689,Z288⟩,⟨Z680,Z1799,(R u121 Z2942 121),Z680⟩,⟨Z911,Z2221,Z3665,Z911⟩,⟨(R u120 Z1212 120),Z2463,Z4035,(R u120 Z1212 120)⟩⟩,⟨⟨(R u71 Z368 71),Z1553,(R u120 Z2783 120),(R u71 Z368 71)⟩,⟨Z754,(R u101 Z1891 101),(R u121 Z3038 121),Z754⟩,⟨(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148),Z2256,(R u3 Z3915 3),(R (R (R (R Z994 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R u121 Z2523 121),Z4140,(R u121 (R u93 Z1268 93) 121)⟩⟩,⟨⟨Z531,Z1597,Z2847,Z531⟩,⟨Z800,(R (R (R Z2034 u8 8) u39 39) u56 56),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z800⟩,⟨(R u93 Z1051 93),Z2325,Z3959,(R u93 Z1051 93)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z2592 u122 122),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨Z182,Z1423,Z2657,Z182⟩,⟨(R Z598 u74 74),Z1658,(R u57 Z2925 57),(R Z598 u74 74)⟩,⟨Z897,(R (R u106 (R Z2169 u74 74) 106) u122 122),(R (R Z3313 u124 124) u126 126),Z897⟩,⟨(R u71 Z1163 71),Z2415,Z4005,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z295 u69 69),(R u93 Z1496 93),(R u101 Z2729 101),(R Z295 u69 69)⟩,⟨Z702,Z1818,Z2999,Z702⟩,⟨Z948,Z2230,Z3746,Z948⟩,⟨Z1219,Z2470,Z4044,Z1219⟩⟩,⟨⟨(R u65 Z424 65),(R u93 Z1582 93),(R u120 Z2795 120),(R u65 Z424 65)⟩,⟨Z774,(R u37 Z1908 37),(R Z3050 u124 124),Z774⟩,⟨Z1000,(R u106 Z2264 106),(R u3 Z3929 3),Z1000⟩,⟨(R u121 Z1276 121),(R Z2537 u97 97),Z4147,(R u121 Z1276 121)⟩⟩,⟨⟨(R Z541 u67 67),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2890 120),(R Z541 u67 67)⟩,⟨Z804,(R u120 Z2054 120),(R (R Z3232 u64 64) u191 191),Z804⟩,⟨(R u93 Z1060 93),(R u62 Z2343 62),Z3965,(R u93 Z1060 93)⟩,⟨Z1341,(R (R Z2616 u19 19) u179 179),Z1341,Z1341⟩⟩⟩,⟨⟨⟨Z187,Z1431,(R u120 Z2674 120),Z187⟩,⟨(R u93 Z635 93),(R u106 Z1749 106),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u93 Z635 93)⟩,⟨Z903,(R (R (R Z2195 u11 11) u35 35) u171 171),Z3415,Z903⟩,⟨(R u71 Z1171 71),(R Z2429 u103 103),Z4016,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z330 71),(R u93 Z1528 93),Z2748,(R u71 Z330 71)⟩,⟨(R u71 Z736 71),Z1846,(R u60 (R u57 Z3003 57) 60),(R u71 Z736 71)⟩,⟨Z958,(R u60 Z2240 60),Z3868,Z958⟩,⟨(R u120 Z1224 120),Z2482,Z4071,(R u120 Z1224 120)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u9 9) u42 42),Z1586,(R (R (R Z2830 u23 23) u39 39) u56 56),(R (R (R Z462 u2 2) u9 9) u42 42)⟩,⟨Z790,(R u101 Z1935 101),(R u62 (R u57 Z3111 57) 62),Z790⟩,⟨Z1012,(R u37 Z2281 37),Z3942,Z1012⟩,⟨Z1288,Z2560,Z4161,Z1288⟩⟩,⟨⟨(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140),Z1635,(R u120 Z2902 120),(R (R (R (R Z571 u4 4) u11 11) u28 28) u140 140)⟩,⟨(R u65 Z849 65),Z2064,Z3253,(R u65 Z849 65)⟩,⟨(R Z1072 u69 69),(R u106 Z2356 106),Z3975,(R Z1072 u69 69)⟩,⟨(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),Z2641,(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1366 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1389,Z2646,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z582,Z1649,(R u120 Z2910 120),Z582⟩,⟨Z877,(R u121 Z2109 121),Z3261,Z877⟩,⟨Z1123,Z2382,Z3987,Z1123⟩⟩,⟨⟨Z284,(R Z1444 u124 124),Z2683,Z284⟩,⟨Z665,(R u106 Z1755 106),(R u121 Z2939 121),Z665⟩,⟨Z908,Z2218,Z3635,Z908⟩,⟨Z1193,(R (R Z2456 u64 64) u176 176),Z4028,Z1193⟩⟩,⟨⟨(R u71 Z365 71),Z1537,(R u62 Z2771 62),(R u71 Z365 71)⟩,⟨(R u71 Z746 71),Z1868,(R u57 Z3014 57),(R u71 Z746 71)⟩,⟨Z970,(R u106 Z2251 106),(R u3 Z3903 3),Z970⟩,⟨Z1235,(R u57 Z2490 57),Z4108,Z1235⟩⟩,⟨⟨Z525,(R u93 Z1592 93),(R u120 Z2839 120),Z525⟩,⟨Z797,(R u101 Z1940 101),(R u121 (R u93 Z3149 93) 121),Z797⟩,⟨Z1021,(R u101 Z2317 101),Z3953,Z1021⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2588 u122 122),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1393,Z2651,(R u65 Z68 65)⟩,⟨(R Z595 u74 74),Z1655,(R u57 Z2922 57),(R Z595 u74 74)⟩,⟨Z892,(R (R u106 (R Z2166 u74 74) 106) u122 122),(R u120 Z3299 120),Z892⟩,⟨Z1128,Z2411,Z3994,Z1128⟩⟩,⟨⟨Z290,(R u93 Z1490 93),(R u120 Z2692 120),Z290⟩,⟨Z682,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u121 Z2943 121),Z682⟩,⟨Z944,Z2222,Z3666,Z944⟩,⟨Z1213,Z2464,Z4038,Z1213⟩⟩,⟨⟨(R u71 Z369 71),Z1560,Z2786,(R u71 Z369 71)⟩,⟨Z758,(R u101 Z1892 101),(R u121 Z3039 121),Z758⟩,⟨(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148),Z2258,(R u3 Z3923 3),(R (R (R (R Z995 u4 4) u19 19) u28 28) u148 148)⟩,⟨(R u121 Z1270 121),(R u121 Z2525 121),Z4141,(R u121 Z1270 121)⟩⟩,⟨⟨Z535,Z1598,Z2850,Z535⟩,⟨Z801,Z2048,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z801⟩,⟨(R u93 Z1054 93),Z2329,Z3960,(R u93 Z1054 93)⟩,⟨(R (R Z1338 u74 74) u122 122),(R Z2593 u122 122),(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩⟩⟩,⟨⟨⟨Z183,Z1425,(R u60 Z2661 60),Z183⟩,⟨Z599,Z1712,(R u57 Z2926 57),Z599⟩,⟨Z899,Z2170,Z3318,Z899⟩,⟨(R u71 Z1165 71),Z2418,Z4009,(R u71 Z1165 71)⟩⟩,⟨⟨(R Z296 u69 69),(R u93 Z1497 93),(R u101 Z2736 101),(R Z296 u69 69)⟩,⟨(R Z703 u74 74),(R (R (R Z1842 u4 4) u35 35) u164 164),(R u60 (R u57 Z3000 57) 60),(R Z703 u74 74)⟩,⟨Z950,(R u60 Z2231 60),Z3820,Z950⟩,⟨(R u120 Z1221 120),Z2477,Z4045,(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z431 65),(R u93 Z1583 93),Z2798,(R u65 Z431 65)⟩,⟨Z777,(R u37 Z1910 37),Z3105,Z777⟩,⟨Z1001,(R Z2274 u124 124),(R u3 Z3937 3),Z1001⟩,⟨(R u121 Z1277 121),Z2541,Z4148,(R u121 Z1277 121)⟩⟩,⟨⟨(R Z545 u67 67),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2891 120),(R Z545 u67 67)⟩,⟨Z805,(R u120 Z2056 120),(R (R Z3233 u64 64) u191 191),Z805⟩,⟨Z1062,(R u62 Z2345 62),Z3968,Z1062⟩,⟨(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R (R (R Z2618 u19 19) u35 35) u179 179),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155),(R (R (R (R Z1362 u11 11) u19 19) u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z1432,Z2676,(R Z188 u67 67)⟩,⟨(R u93 Z637 93),Z1750,(R u121 Z2935 121),(R u93 Z637 93)⟩,⟨Z904,Z2201,Z3417,Z904⟩,⟨(R u71 Z1172 71),(R Z2430 u103 103),Z4017,(R u71 Z1172 71)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u93 Z1529 93),Z2753,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u71 Z739 71),Z1856,(R u57 Z3010 57),(R u71 Z739 71)⟩,⟨Z961,Z2241,(R u3 Z3895 3),Z961⟩,⟨Z1225,Z2484,Z4073,Z1225⟩⟩,⟨⟨(R (R (R Z464 u2 2) u9 9) u42 42),Z1588,(R u120 Z2833 120),(R (R (R Z464 u2 2) u9 9) u42 42)⟩,⟨Z791,(R u101 Z1936 101),(R u57 Z3117 57),Z791⟩,⟨Z1017,(R u101 Z2304 101),Z3943,Z1017⟩,⟨Z1296,(R (R Z2562 u58 58) u178 178),Z1296,Z1296⟩⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u140 140),Z1636,(R u120 Z2903 120),(R (R (R Z572 u4 4) u28 28) u140 140)⟩,⟨(R u65 Z851 65),(R u121 (R u106 Z2093 106) 121),Z3257,(R u65 Z851 65)⟩,⟨Z1076,(R u106 Z2362 106),Z3979,Z1076⟩,⟨Z1381,Z2642,Z1381,Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
