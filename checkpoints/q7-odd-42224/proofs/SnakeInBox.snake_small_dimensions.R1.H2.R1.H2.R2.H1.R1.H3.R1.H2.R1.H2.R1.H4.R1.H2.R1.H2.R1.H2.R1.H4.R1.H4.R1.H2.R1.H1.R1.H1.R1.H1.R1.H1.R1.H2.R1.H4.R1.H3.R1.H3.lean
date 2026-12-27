import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2077240 : Store4 := (node (node (node (node (node (lf 286739) (lf 4362477615) (lf 130857454854342) (lf 12483354682)) (node (lf 14027202705) (lf 69823216672815) (lf 8523800679) (lf 1695808)) (node (lf 720662262378037388) (lf 1958095) (lf 3277079) (lf 720662262378037388)) (node (lf 1026915284316102818) (lf 139103322218715) (lf 3359063) (lf 1026915284316102818))) (node (node (lf 2483200005) (lf 417829) (lf 1908905) (lf 94568469331996)) (node (lf 86321931657349) (lf 55531042021381) (lf 2072811) (lf 16913129596)) (node (lf 14966579355) (lf 12544182333624451366932) (lf 3457321) (lf 14966579355)) (node (lf 100617059377319) (lf 53332690034775) (lf 3514795) (lf 100617059377319))) (node (node (lf 1122313) (lf 12416639129) (lf 139104127590573) (lf 126455112319016)) (node (lf 118207768879251) (lf 14564253893) (lf 1720444884563640382) (lf 138553901154406)) (node (lf 88521357631641) (lf 118761685827734) (lf 3473719) (lf 88521357631641)) (node (lf 58827831894059) (lf 12986944728738600517664) (lf 3178861) (lf 58827831894059))) (node (node (lf 1302673) (lf 532525) (lf 7449944145) (lf 139650191573046)) (node (lf 101715631349909) (lf 1679437) (lf 3350935) (lf 101715631349909)) (node (lf 2751766563) (lf 15101272217) (lf 3227975) (lf 2751766563)) (node (lf 4228259887) (lf 57731139018789) (lf 3375485) (lf 4228259887)))) (node (node (node (lf 1335429) (lf 3288670225) (lf 1908841) (lf 1695879)) (node (lf 1220629) (lf 105015911309471) (lf 7986798647) (lf 15301640256)) (node (lf 990879889489035404) (lf 12396644407632502292496) (lf 3473689) (lf 990879889489035404)) (node (lf 1368103) (lf 139103053766813) (lf 3539287) (lf 1368103))) (node (node (lf 10000375941) (lf 34638307581975) (lf 7315742821) (lf 10469531676)) (node (lf 954846693886673028) (lf 15369609413) (lf 1925307) (lf 138552693194836)) (node (lf 35736342749209) (lf 120960776315028) (lf 3309867) (lf 35736342749209)) (node (lf 127005875364007) (lf 69825498701855) (lf 3424613) (lf 127005875364007))) (node (node (lf 9740061023700435124228) (lf 4228341787) (lf 7449960551) (lf 102266124582956)) (node (lf 118209782210711) (lf 972891882010476680) (lf 17249067233) (lf 118209782210711)) (node (lf 123705863938201) (lf 48934106603545) (lf 3277119) (lf 123705863938201)) (node (lf 102816082665643) (lf 141302345490593) (lf 3408241) (lf 102816082665643))) (node (node (lf 1187857) (lf 368669) (lf 7047094321) (lf 12482895930)) (node (lf 7969714099905612644488) (lf 7315497029) (lf 3547567) (lf 7969714099905612644488)) (node (lf 55528357437477) (lf 12765570287955625000986) (lf 3260747) (lf 55528357437477)) (node (lf 7449600047) (lf 13134550210374361710628) (lf 3473789) (lf 7449600047)))) (node (node (node (lf 1335443) (lf 97318390276241) (lf 7047258153) (lf 17046757502)) (node (lf 1946361877) (lf 565315) (lf 17248755897) (lf 14227767363)) (node (lf 4228112407) (lf 5704933395) (lf 3178785) (lf 4228112407)) (node (lf 30239724216359) (lf 123709890863261) (lf 3277149) (lf 30239724216359))) (node (node (lf 73735) (lf 101717107859607) (lf 7315693613) (lf 125354795368476)) (node (lf 47830433718291) (lf 125908377247941) (lf 17249050845) (lf 138552827412566)) (node (lf 53330676293661) (lf 1761367) (lf 3391797) (lf 53330676293661)) (node (lf 22542605918217) (lf 9371950412022486253726) (lf 3359079) (lf 22542605918217))) (node (node (lf 10268844169) (lf 12550758555) (lf 7449927727) (lf 102266795671606)) (node (lf 1253401) (lf 745539) (lf 3187075) (lf 1253401)) (node (lf 1335331) (lf 14564384981) (lf 3440961) (lf 1335331)) (node (lf 1417261) (lf 7181475939) (lf 3539313) (lf 1417261))) (node (node (lf 3288604689) (lf 69823350956091) (lf 1657384043480219696) (lf 123157785346106)) (node (lf 7969822190145161560200) (lf 14832738445) (lf 3162383) (lf 7969822190145161560200)) (node (lf 6778363941) (lf 53332555817045) (lf 3244369) (lf 6778363941)) (node (lf 16040468655) (lf 127558718357668) (lf 3383707) (lf 16040468655)))) (node (node (node (lf 1089541) (lf 417827) (lf 15638257833) (lf 117657945423896)) (node (lf 5704491029) (lf 1614019) (lf 15571026104) (lf 16913031292)) (node (lf 12819112095) (lf 46734814781461) (lf 3309863) (lf 12819112095)) (node (lf 88859811084653856798556166) (lf 139103053717661) (lf 3408225) (lf 88859811084653856798556166))) (node (node (lf 1122439) (lf 855785096552431766) (lf 139104127639781) (lf 102265856147496)) (node (lf 47832447049751) (lf 12027664488512300269574) (lf 69826975227967) (lf 139653010145376)) (node (lf 53330676293649) (lf 103367511405016791359471638) (lf 3522869) (lf 53330676293649)) (node (lf 10920940892388331929608) (lf 53332690018385) (lf 3539303) (lf 10920940892388331929608))) (node (node (lf 112711552966797) (lf 4362559517) (lf 1144045712696787118) (lf 123157516910646)) (node (lf 10330573011789929414664) (lf 1679555) (lf 3260675) (lf 10330573011789929414664)) (node (lf 11476967587) (lf 15101272277) (lf 3547567) (lf 11476967587)) (node (lf 1062944631225090188) (lf 57731139264549) (lf 3252619) (lf 1062944631225090188))) (node (node (lf 10805715085) (lf 69823350956063) (lf 811091) (lf 139650460008506)) (node (lf 102814874558611) (lf 778319) (lf 3293455) (lf 102814874558611)) (node (lf 95119098552453) (lf 53332555767837) (lf 3424597) (lf 95119098552453)) (node (lf 16040583343) (lf 108203214782563847118798918) (lf 3506559) (lf 16040583343))))) (node (node (node (node (lf 9518817198302440767492) (lf 3288703017) (lf 130857454854310) (lf 524295)) (node (lf 10134659219) (lf 69823216672799) (lf 8523800663) (lf 14227767360)) (node (lf 990879889489084564) (lf 1712209) (lf 3375385) (lf 990879889489084564)) (node (lf 1026913085091496068) (lf 123709890977949) (lf 3408215) (lf 1026913085091496068))) (node (node (lf 4630814725) (lf 303125) (lf 13355938164705535475754) (lf 100066027552796)) (node (lf 117108525703317) (lf 11953868503918561476612) (lf 2072795) (lf 117661971955796)) (node (lf 12819095703) (lf 12544200348022960848916) (lf 3506473) (lf 12819095703)) (node (lf 127005875314855) (lf 69825498701915) (lf 3539297) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 12416524441) (lf 130307497500845) (lf 138549740404776)) (node (lf 100615985504407) (lf 13356277897) (lf 1720444884563509310) (lf 139653412798566)) (node (lf 123705863954589) (lf 999917878962077846) (lf 3506487) (lf 123705863954589)) (node (lf 10994520702001000833058) (lf 12986944728738332016672) (lf 3195245) (lf 10994520702001000833058))) (node (node (lf 1433745) (lf 532509) (lf 7449944113) (lf 12482773050)) (node (lf 119307817394325) (lf 5436448837) (lf 3449251) (lf 119307817394325)) (node (lf 55528088969251) (lf 15101272217) (lf 3342663) (lf 55528088969251)) (node (lf 7449485359) (lf 59930162274341) (lf 3391869) (lf 7449485359)))) (node (node (node (lf 1597573) (lf 4362477585) (lf 7047274597) (lf 14228185172)) (node (lf 1677893651) (lf 4362592305) (lf 7986667575) (lf 15435874368)) (node (lf 2214846487) (lf 15101206733) (lf 3490073) (lf 2214846487)) (node (lf 25841275035683) (lf 139103322218709) (lf 3359067) (lf 25841275035683))) (node (node (lf 11074183301) (lf 11437512784544503578662) (lf 8389501035) (lf 13087506460)) (node (lf 954848892909928580) (lf 15369674949) (lf 1794235) (lf 123159664394326)) (node (lf 53328528793625) (lf 118761551593620) (lf 3178801) (lf 53328528793625)) (node (lf 6715398561535624495238) (lf 69825364451415) (lf 3457381) (lf 6715398561535624495238))) (node (node (lf 84122371432581) (lf 11584834533905444192282) (lf 8523735147) (lf 11543248940)) (node (lf 6715326495144419672198) (lf 1044953874094915720) (lf 17249050849) (lf 6715326495144419672198)) (node (lf 123705863938193) (lf 53332287348761) (lf 3350935) (lf 123705863938193)) (node (lf 102815948431523) (lf 141302345474257) (lf 3441009) (lf 102815948431523))) (node (node (lf 2214731785) (lf 1024045) (lf 1657385143260479568) (lf 13893058618)) (node (lf 7969822190145161576596) (lf 15906513101) (lf 3178761) (lf 7969822190145161576596)) (node (lf 2751766533) (lf 14967087323) (lf 3342667) (lf 2751766533)) (node (lf 11879702699) (lf 13134568226422339960868) (lf 3506557) (lf 11879702699)))) (node (node (node (lf 1597587) (lf 97318457376912) (lf 15638257893) (lf 100065759117336)) (node (lf 1677893637) (lf 581699) (lf 17181769944) (lf 14228676692)) (node (lf 6375858207) (lf 6107619411) (lf 3391779) (lf 6375858207)) (node (lf 56628003282983) (lf 139103322218653) (lf 3318163) (lf 56628003282983))) (node (node (lf 188423) (lf 104465954168998) (lf 8389501005) (lf 126454307012636)) (node (lf 30238650343447) (lf 125908377182341) (lf 16980484317) (lf 139652339056726)) (node (lf 35736342700049) (lf 47834326425623) (lf 3424565) (lf 35736342700049)) (node (lf 57727112241161) (lf 1843297) (lf 3408231) (lf 57727112241161))) (node (node (lf 6198790635083801870468) (lf 104466155389082) (lf 8523735087) (lf 12214337590)) (node (lf 13745439023113) (lf 876635) (lf 3195139) (lf 13745439023113)) (node (lf 2617548835) (lf 15101272279) (lf 3473729) (lf 2617548835)) (node (lf 130304007577765) (lf 6778806307) (lf 3359091) (lf 130304007577765))) (node (node (lf 5436088337) (lf 35738356211743) (lf 974947) (lf 125356808634426)) (node (lf 1269787) (lf 8707854109071898083468) (lf 3211535) (lf 1269787)) (node (lf 6778298373) (lf 68725718605909) (lf 3342673) (lf 6778298373)) (node (lf 11745452199) (lf 129757741613220) (lf 3408255) (lf 11745452199)))) (node (node (node (lf 1409359877) (lf 417811) (lf 15638257833) (lf 126454038577176)) (node (lf 5704425477) (lf 1630403) (lf 140753059381432) (lf 17047249022)) (node (lf 14966595743) (lf 48933972254741) (lf 3375401) (lf 14966595743)) (node (lf 88859811120685952352403462) (lf 139103053652125) (lf 3440993) (lf 88859811120685952352403462))) (node (node (lf 1237127) (lf 104465886920854) (lf 130307900350637) (lf 11274813480)) (node (lf 84023517438318590189256710) (lf 12027736546106338197510) (lf 69826975096895) (lf 126459138850916)) (node (lf 87045020344130017658339344) (lf 103367511432038939215052822) (lf 3359031) (lf 87045020344130017658339344)) (node (lf 10920940892388331913224) (lf 53332689952801) (lf 3359083) (lf 10920940892388331913224))) (node (node (lf 253969) (lf 483373) (lf 7449976937) (lf 125356540198966)) (node (lf 10330573015638421454856) (lf 1925325) (lf 3285391) (lf 10330573015638421454856)) (node (lf 11476983971) (lf 1777877) (lf 3178821) (lf 11476983971)) (node (lf 1062946280693858444) (lf 59930162520133) (lf 3449251) (lf 1062946280693858444))) (node (node (lf 10805715081) (lf 69823216705591) (lf 811059) (lf 548928)) (node (lf 120409073885339) (lf 909391) (lf 3326223) (lf 120409073885339)) (node (lf 125905692598437) (lf 68725987057693) (lf 3473749) (lf 125905692598437)) (node (lf 8781505959783715651750) (lf 108203214782563847118798886) (lf 3539327) (lf 8781505959783715651750))))) (node (node (node (node (lf 1106053) (lf 4362477613) (lf 127558852591782) (lf 1105984)) (node (lf 10403111059) (lf 96111964126363120197550110) (lf 8523800631) (lf 14362001472)) (node (lf 990879889489084556) (lf 6510223437) (lf 3408153) (lf 990879889489084556)) (node (lf 1026915284114751620) (lf 139103053766869) (lf 3424599) (lf 1026915284114751620))) (node (node (lf 10000343173) (lf 169328146415636) (lf 16040960235) (lf 102265050841116)) (node (lf 117108525670533) (lf 11953940561512599404548) (lf 2072763) (lf 125358553464916)) (node (lf 14966579351) (lf 12544200349672429617172) (lf 3522857) (lf 14966579351)) (node (lf 100617059360931) (lf 69825498701911) (lf 3375461) (lf 100617059360931))) (node (node (lf 22541666230281) (lf 101717040758936) (lf 139104127393965) (lf 139649252048936)) (node (lf 118209782161559) (lf 14564253833) (lf 1720444884026638398) (lf 139654889193596)) (node (lf 123705863954585) (lf 1777753) (lf 3522871) (lf 123705863954585)) (node (lf 10994736874783114616866) (lf 12986944727638820388896) (lf 3285391) (lf 10994736874783114616866))) (node (node (lf 1433759) (lf 1024065) (lf 7449747505) (lf 12482797626)) (node (lf 101715094446217) (lf 6241787981) (lf 3482023) (lf 101715094446217)) (node (lf 6778298403) (lf 1777817) (lf 3195211) (lf 6778298403)) (node (lf 4228243495) (lf 13134568226422340206660) (lf 3416479) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 91880723694654925561987088) (lf 57731273498665) (lf 16912449543)) (node (lf 46730922074131) (lf 4362592289) (lf 17248887001) (lf 16912449600)) (node (lf 4228128799) (lf 5839167571) (lf 3522841) (lf 4228128799)) (node (lf 30239321546787) (lf 123709890928797) (lf 3178845) (lf 30239321546787))) (node (node (lf 13221798021) (lf 11437512784544503578646) (lf 8389501029) (lf 13892812828)) (node (lf 1237015) (lf 14295801989) (lf 2072701) (lf 125358687682646)) (node (lf 53330676293663) (lf 120960574849172) (lf 3244337) (lf 53330676293663)) (node (lf 8486285992611741450374) (lf 105784551419033653416149022) (lf 3506533) (lf 8486285992611741450374))) (node (node (lf 92919001325701) (lf 12819325099) (lf 7449960495) (lf 117659287601196)) (node (lf 7895918115861830975622) (lf 1044953874766020744) (lf 141304291885280) (lf 7895918115861830975622)) (node (lf 123705863905425) (lf 53332287332377) (lf 3375425) (lf 123705863905425)) (node (lf 129205167038635) (lf 8302034753247350751392) (lf 3457393) (lf 129205167038635))) (node (node (lf 3288473609) (lf 1024029) (lf 1657385143260479536) (lf 116560715481146)) (node (lf 7969822186296669536392) (lf 15906480325) (lf 3211529) (lf 7969822186296669536392)) (node (lf 6778331173) (lf 14967070875) (lf 3178833) (lf 6778331173)) (node (lf 11879702695) (lf 129757943210180) (lf 3539325) (lf 11879702695)))) (node (node (node (lf 1597603) (lf 450611) (lf 15638257893) (lf 102264782405656)) (node (lf 46730922074117) (lf 680003) (lf 17181769912) (lf 14362001475)) (node (lf 10805829787) (lf 1744981) (lf 3211559) (lf 10805829787)) (node (lf 56628540153895) (lf 139103053717709) (lf 3342687) (lf 56628540153895))) (node (node (lf 319495) (lf 104465954168982) (lf 8389500973) (lf 138548935098396)) (node (lf 47830836387863) (lf 8412670172895966150788) (lf 140754468831452) (lf 126458870415456)) (node (lf 53328528744465) (lf 103367511432038939215151174) (lf 3473717) (lf 53328528744465)) (node (lf 10920940892388331929636) (lf 53332690051153) (lf 3424615) (lf 10920940892388331929636))) (node (node (lf 95118293082253) (lf 532539) (lf 69826438324327) (lf 116560447045686)) (node (lf 10330320810210796666888) (lf 12175328519692063703106) (lf 3227907) (lf 10330320810210796666888)) (node (lf 87650737709102135901454371) (lf 1777879) (lf 3506497) (lf 87650737709102135901454371)) (node (lf 792728653582860428) (lf 7181492323) (lf 3391859) (lf 792728653582860428))) (node (node (lf 5436219409) (lf 69823350956087) (lf 974931) (lf 126456320278586)) (node (lf 10404368998033204142098) (lf 663631) (lf 3244303) (lf 10404368998033204142098)) (node (lf 95119098552483) (lf 53332555767885) (lf 3375445) (lf 95119098552483)) (node (lf 12819226791) (lf 1062977070777794724) (lf 3441023) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 3959873587) (lf 1908965) (lf 138548666662936)) (node (lf 86321931657363) (lf 1613893) (lf 140753059381432) (lf 14228774996)) (node (lf 10671579287) (lf 12544200349672429731908) (lf 3408169) (lf 10671579287)) (node (lf 100616656707747) (lf 9298167940976811344076) (lf 3473761) (lf 100616656707747))) (node (node (lf 1368199) (lf 101717107875993) (lf 139104127639725) (lf 117659019165736)) (node (lf 84023517546408279781031942) (lf 15503909063) (lf 69826438225983) (lf 138553766936676)) (node (lf 87046200935750735069642768) (lf 122060287959238) (lf 3408183) (lf 87046200935750735069642768)) (node (lf 8560118009301034123400) (lf 53332287299617) (lf 3391851) (lf 8560118009301034123400))) (node (node (lf 385041) (lf 483357) (lf 7449976913) (lf 126456051843126)) (node (lf 10330573015638421438472) (lf 1925339) (lf 3293443) (lf 10330573015638421438472)) (node (lf 93469629776035) (lf 14564368537) (lf 3227973) (lf 93469629776035)) (node (lf 1433647) (lf 59930162520101) (lf 3187075) (lf 1433647))) (node (node (lf 11879456905) (lf 69823216705583) (lf 679987) (lf 1597504)) (node (lf 981886983952621714) (lf 1695943) (lf 3211543) (lf 981886983952621714)) (node (lf 125905692565637) (lf 105181121531399715726917660) (lf 3490133) (lf 125905692565637)) (node (lf 1450033) (lf 108203214755541699262988326) (lf 10470088732) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 4362477609) (lf 1071984270166769830) (lf 1597575)) (node (lf 84672462880915) (lf 105015911309487) (lf 7986798679) (lf 15033172032)) (node (lf 990878240020267148) (lf 6510223377) (lf 3424537) (lf 990878240020267148)) (node (lf 1026915284316102788) (lf 121510733455517) (lf 3490135) (lf 1026915284316102788))) (node (node (lf 13221568645) (lf 1499191) (lf 1941613) (lf 10469507100)) (node (lf 702645114753925252) (lf 14295867589) (lf 2089147) (lf 126458065109076)) (node (lf 1318945) (lf 120960776315076) (lf 3244331) (lf 1318945)) (node (lf 127005875298467) (lf 53332690001951) (lf 3391845) (lf 127005875298467))) (node (node (lf 9739988966106397196292) (lf 4228341803) (lf 1957999) (lf 100067101294636)) (node (lf 118209782145171) (lf 1044953874766020804) (lf 17249067261) (lf 118209782145171)) (node (lf 88521223381137) (lf 53332287348821) (lf 3359035) (lf 88521223381137)) (node (lf 10994736881380318609451) (lf 141302345490653) (lf 3375473) (lf 10994736881380318609451))) (node (node (lf 927837191354318982) (lf 4362444829) (lf 7315529777) (lf 13087752250)) (node (lf 101715631349897) (lf 6241755205) (lf 3514795) (lf 101715631349897)) (node (lf 3020234789) (lf 6376104027) (lf 3244363) (lf 3020234789)) (node (lf 7449468967) (lf 13134568226422340206628) (lf 3441021) (lf 7449468967)))) (node (node (node (lf 1335431) (lf 97318524526761) (lf 7047274537) (lf 16912539772)) (node (lf 5704425491) (lf 1441187619047604256) (lf 17248886969) (lf 17046683712)) (node (lf 6375612447) (lf 6107603027) (lf 3277083) (lf 6375612447)) (node (lf 56627600613411) (lf 139103322218701) (lf 3195229) (lf 56627600613411))) (node (node (lf 7231862348606289805445) (lf 11437512780695877238806) (lf 7315693645) (lf 117658213859356)) (node (lf 30238247673875) (lf 15369543813) (lf 208915598770268) (lf 126458199326806)) (node (lf 53328528777241) (lf 990910679573102740) (lf 3375413) (lf 53328528777241)) (node (lf 1384489) (lf 9371954918371161129118) (lf 3539301) (lf 1384489))) (node (node (lf 10268778629) (lf 12819325083) (lf 8523735143) (lf 138550008840236)) (node (lf 7896026205551422750854) (lf 1044953874766004360) (lf 3162371) (lf 7896026205551422750854)) (node (lf 1008894837821472912) (lf 14564384981) (lf 3408193) (lf 1008894837821472912)) (node (lf 1053944579064422562) (lf 6913040483) (lf 3482023) (lf 1053944579064422562))) (node (node (lf 5435957257) (lf 1564735) (lf 1657385142991847472) (lf 117660227125306)) (node (lf 7969822190145161576584) (lf 15906611405) (lf 3227913) (lf 7969822190145161576584)) (node (lf 55528088969221) (lf 1810525) (lf 3211601) (lf 55528088969221)) (node (lf 12819243183) (lf 129757943210148) (lf 3359103) (lf 12819243183)))) (node (node (node (lf 873787397950718084) (lf 483379) (lf 1908967) (lf 10201071640)) (node (lf 5704458261) (lf 811075) (lf 17181638840) (lf 16912449603)) (node (lf 10805829783) (lf 51132995625029) (lf 3227943) (lf 10805829783)) (node (lf 56628540137507) (lf 121510330736797) (lf 3375457) (lf 56628540137507))) (node (node (lf 581639) (lf 101167352037526) (lf 110016824868412175078228012) (lf 100066832859176)) (node (lf 47832447000599) (lf 1630279) (lf 2089087) (lf 138553498501216)) (node (lf 53330676293657) (lf 103367511432038939215151126) (lf 3506485) (lf 53330676293657)) (node (lf 10920940888539839889416) (lf 53332690051105) (lf 3457383) (lf 10920940888539839889416))) (node (node (lf 95118293049477) (lf 4362559533) (lf 1144045712696983758) (lf 117659958689846)) (node (lf 10330573015638421454868) (lf 1695949) (lf 3252619) (lf 10330573015638421454868)) (node (lf 11208532131) (lf 14564384921) (lf 3522881) (lf 11208532131)) (node (lf 1062946280693907596) (lf 6913024035) (lf 3424627) (lf 1062946280693907596))) (node (node (lf 9731940489) (lf 69823350956079) (lf 974899) (lf 138550948364346)) (node (lf 102815008792731) (lf 647239) (lf 3260687) (lf 102815008792731)) (node (lf 125905692565667) (lf 68725987057749) (lf 3391829) (lf 125905692565667)) (node (lf 16040452263) (lf 1892455) (lf 3473791) (lf 16040452263)))) (node (node (node (lf 4630585349) (lf 3959840787) (lf 15638241449) (lf 139648178307096)) (node (lf 117108525670547) (lf 55531042086981) (lf 2089213) (lf 16912449615)) (node (lf 12819095707) (lf 12544200349672429731860) (lf 3424553) (lf 12819095707)) (node (lf 127004935774371) (lf 1826911) (lf 3490145) (lf 127004935774371))) (node (node (lf 1630343) (lf 12416639145) (lf 139104127590605) (lf 125355600674856)) (node (lf 100615582834835) (lf 8486466157489704943750) (lf 1720444884563640414) (lf 139653278580836)) (node (lf 87046201075363972919820304) (lf 122060287959190) (lf 3424567) (lf 87046201075363972919820304)) (node (lf 8560118009301034107016) (lf 12986944728738600517712) (lf 3457387) (lf 8560118009301034107016))) (node (node (lf 9961593105864873607174) (lf 1024059) (lf 7449976881) (lf 138550679928886)) (node (lf 101715094462613) (lf 1053962173398220994) (lf 3326211) (lf 101715094462613)) (node (lf 1351717) (lf 1843417) (lf 3211591) (lf 1351717)) (node (lf 3288719399) (lf 55531981545509) (lf 3219847) (lf 3288719399))) (node (node (lf 11879587985) (lf 69823216705567) (lf 1666396739890462770) (lf 647232)) (node (lf 88521223397525) (lf 1827023) (lf 3227927) (lf 88521223397525)) (node (lf 774711505958748292) (lf 105181121517887267174711324) (lf 3539285) (lf 774711505958748292)) (node (lf 3288719401) (lf 108203214782563847118569510) (lf 12482723847) (lf 3288719401))))))
set_option maxRecDepth 524288 in
private def p2077240 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x95c312425984b2099c32445cf815a115a2e6c4850455171625480148b87086410d84d48b7f03dc14482528b7b085411645bb842a08aa2a5c0130a95073634081cd00161a040e581cd0b43004c2c944598916116200bc60f002d164e30285a08a97182c34942fd8bfa164a17bc6110a950b7e30482de85370bf414d42bb85ee0aea15cc2f705710aee14982ba85730a4c15c42df8c0e0b7a00ac01505bd002e00582de8027004c16f40178d32005a2d0c67d002d164e31580168a971a6c00b42d985b2005a14cc299002d137e2a584de80bf164c02f40038b26000a26cc5c509b1145e2ec851689ff176427f45618bb215822b2c5df0ac9134e2ef84d28b1f177c2e145598bbe163a278c5dd09e114962ac852488ff176c23f45138bca144a27ac5e509e905562f281548b0f16842c344f98b9e13e22dbc5cf0b99162e2e785b6884717c421143698be20da223fc5d708fd144e2ea847e884716ec21144f98b7e108a27ac5bd08450da62c5836882ab144c0aa405f89f2017a278c4f100bd137627a805e8007137400144d989b2000a26fc4df00051526019876c8173122c05c44eb806213aa22cc3490a91115e1aa870c875f0874396419b806a066a0ccc03503310a9614882a4875b0be41d642a385220a8a024c0310091011e0188046857700dc15d42b9806e0ae2184c2f5061102f601980bc817700cc05d40538072014a066c03b0199033e01d80ce819700ec06541ad807a06b20d5c03d03550bfe17f83ae86030c0422b43b18602116215fc2ff07610a6e14d82be8f4b113c3d1c3cf07f51ce615e84008a930c3405b833689ef13dc02f44fd80061ce427e4285898211b40ff84bf08da044c10485490509134e26980028f4301d429545478be2151a08cc07f023115f62f8857c8f3f023c26b479d873e0cf2178c2ef05e2075a3aac08904461d5407845118a22017a09dc05f0276144627885dd0a211e6e15e83428f3302b402080e88a93152402f44f78b8a13da3cbc2150b011e563388679074a19ba02ac05502010ad614c82b48f270af419e4521844a14840da431988f20c641f44791861a0c7a3c7c36b06791e3622386dc8f170c3419c4789815a1e1e1cf833e8f0b0c343a3478382ea072c0ea4781839605723bfc31307420cd23bec055028e0422267c5dd099e000a2aec5d90ab913be2ec84ee8cc31b0c24486608ef71acc24586608ef31b4428d456b84ca1a3a16ac56b05a91dde26684968eeb05b420881ba8eb70f3c206856d0eb60f9a3b9c34f06511dc604b80dc8edf0ddc18f476d816602bc26b476b82da1da610a82248e13062411b4703844a11f418f45218e0614820dcc189037116ae05b848b045914ae106852b00bd143638485aa8a0f176c28344e989d21432279c4f300bd1d9e1ad84928ecb0f3c1fc476381460d741944121824203f23b0c41709251d7e02c81d889cb1394290451f8bb6147a2b3c56705a91d7606e85210b9e14223adc5a70a391d661db80d68eaf127c3a7c4a50e9e19e23aac04103751d4e04b811d869a04dc06b4085810a04723a8c3e908f20c823a7c2550d1d1d2e265874a8e9b0d5c24b474b86be1d2620e84928e8f025c190474585520fb20cec19d046515a615883f289b70b5426d85688e8701640ed450b854e0d3c193415b83e6056c0e7411d823a03f20a6c5a10a1505160a2814c8e83031411b473f857a1054202458189120654115456d881a06540da41878be216020c0c1810012061a268c05f09e213442b683088a9313dc2e285488e7b01fc03345ef8bde17c4297473b889e0e9426247398bbe134a39bc48504ea113c20782728e6b01b4035828e8e670c3419b4731879e12041fd472f88ee130a2bcc5db0af11cb6242827b04591cae12a84a50c711ca615583ec8e4f113c23545658aca0b52392c26504aa187425286148e4709d438e472181461c7e1cc83288e3b129425386c48e37113c2374719874a130a38bc20f00cd126e121842109351c5613082550c911bce1bb83c48b631bcc2d845d38ba60c82389c4c709251c46132861c8e1f0984132864e89370d9424d449d86c61272386c2bd06811c2e1ad84988e13173c2f4470785560fc20f7c421093104660f7811900cd1c16201868a8e07139429a47018b92169e2f285a68dff0f3c34546fd857a101237dc25d0cc51be620e84988d271a4c00b449d899612722d4c5db0b51199e3338601002d1bde20984928deb1b3428d46f38be2171a29dc0d70a7617c428146f188a21124377c05f05aa13cc2ef85648ddb08cc11b812301991bae1c683288b3f16842cf45e38bc617942cc46e98daa1722373c6e30b8d1b9637083fa8b6b176c2da454589d21512371c5f10bdd1b862da85db0be91b7e1d283c08dbb0e7c25f46db8bea14fe2ed853e8db30cdc36bc5f50b0b176c2c2453989d214e2298c5310bca14122e9c4e70a6d05360a680668afb174c23f44eb80be012427885dd09d513ee2b184e180be138427d44e789ce15f236ac5e50bc51b4e2d286d18be216c2367c54d0d9b17c429d44d78006017c26985df09e5135600184d709a91b2e2e785aa8aaf13a42ab45778bca15da299c00305aa13542ec856689c7138c29946c98bca14c2295c4f10bba14aa0a1c14b0286019a139c19507f611ec11540b981720e9c139833708fa08b2363c2ab064d) (q (ReplayFast.packedGroup 6 0x161c2a1481f861a0d241bb84af0bce15e404b831e818f031c3864817869a0ddc40b84ae8f230d243c846f3869a0c1c09a86f28de311c42368307060a1bc240ec27b043a206e38c86db0b551dbe1a6876e90331b6c30348178bce15e41924815857a1aaa190c3110641087e10f83110a2511360ff844c9027159c1e984d4900309ec26042a590020a920b1c3d302c5112622483f8902304cc26e47f3808605bc0dd402f80ae00ba226c44d08d915963f187f3085e15921f1c42f08520f8c16a84df06220234190469d8d4200540058013002d152e34e854a901f1284251867c901b02b438445e58bca192a3fdc283050213ca0b1c16307cd1eb623887ad060e13ca26dc7fb063e0b9c26d480b86e20f02404c0330062036a403c2f505f611ba402c1ff03ca07a40da83e308d9200e17a82f907852006021802303751ffe1828375077d0b9e18f82e70641136e26d859106f91ff614a829106411fee1878367063d0da6187837107460da227ec30d062213f405e47f9821a043c261413f8a2204fa3fbc2fb05f212fa3ebc3a90fad1eb6238846d060a1eb23fac27d08a613023f9c7e307d60a7c2b247ed88ae1fb431c47f186aa18f23f7c42f0acd1fb612a863a88af115c33b87eb84aa1a323f4c44f090212fa3f3c3c30fcb119426247e388520f441f347e1861e0dc418f47df88de0eec26247dd889610a423647d784fe130a20ac2a9082a0fb2032c1b50312100a030c06500c2084a3d7c6e708d91766137828e88af115c2ec866c8a97002c2a545d984aa1a0a22bc5d908ad16861f485af0b5a14e4273822508fa1d1a22bc7af0b42115c3eb47db831202b411d47d78c96096c331467d8d0219f222bc4570bc90bf600582fc8f9300cc01880d88b43115c2d0471b86be124a2d0c2550c21115e04b84570bae1a4c32986030cf619fc331834d042e1c6c0ff82090b42102420e868902da089429785370a6a1b8c27386cb0ea20a7c20b868b079e113c24087c8819303241a045a18e36080c325820903fe085c34985d7069a19fc33d8603012e1684344816d0822089429785370a6a061c37184e70d961d4415087d70d0a0c3424183a50e320cdc2be827f01620f4c26b47d7842e089429786e30d2619fc33d860306620d5424c87d90d16181c3eb827f09b91f6615e87bc8faf0f3c22784810f9d1c6e10b86930bae0d3433f867b0c06025c38d8409083a1a240b682250a4214bc29b85350dc6053427386cb0e5a1d4414f84170d160f3c227848103261f261f384bf08521db238dc2170d26175c1a6867f0cf6180c04b87c90d1205b420882250a5e14dc29a86e3029a139c27286cb0b6e1cb43ba875100820a7414f871b0d0a0c3424187190afa0c7c13e827f07a20dc4377471b86aa0b2c16782bd06061c6c34547d5856e111c20047c98d36168622086810942128c1f683ef005a0aa40bb85a088af131c265809704aa17fc33286690ce219e41a6871508ae1e5433784830f860c3405880b50faa19cc20e87c88fab120c09b820702da10443ae8043008a1f543e584dd051e114c2a686e309891f562b085c309aa0894290852f031e061c15d833488af0d3409b86690cca17fc10380970662115c204841d0ce605b43ae8043008a105c33a83cf089e12043e787cb0fa70a3c2a687d18dc6181a3e7c5610b860ae411283f90b1614d222bc71508ae1f363e4867288af0cc41a681370cd219942ff8207012e1d74021804508ae11dc10c821b0b86136428087cb051e15342a886e30a0e130c08e83a901791f2e13b827909b9115e04b8207026e0d343ae804102da0d5420882250a6e14d40a684e70d9616dc08e8751015a0a7422b82cf0cea0c0c38d475d8eba1dd23e4c66b0882128425183ed0552143a3e3c3cf081a0f9a3e2c16907cd1f0e186834d023a0cdc3e0c1870a051c06380846c8193032417f833c83eb07d40d647bf88260fba3dec40504620d023ddc7ab06aa1cfc118870c8f73100420281f707611ede0da818908091ed615e873f080207dc1d881ab084a055c1f747af8f5e18523d9c4bf0daf1b5c19a47b186e20dd416a47af84aa185a3d6c44b0ac91c6624187188f570d543d4c4170931181e240844f0981176630385d90d191d6605b830d069a14bc29b8187029a139c3ac47a7832a0f3c1fe475988b21d6418f466786aa1d222ecc6070cce198a287c00b0bb1092e23681c5888e17f207ac05f09ee14a428781c501ea092a3b6c3a307521bba396c045026a0372333c6070c2e199c13d87568ccf199c2f2869b84b6192a34cc311063d1a4e263868e8cfb0054009800b0b25199e10e85d7098e1a3c24286670a7e17d426184c1074a111c22786850d160af420b84008ccf16ac2c083af0d0a173c34545e5894612d4222843d0d02179400a85a08c5712140c884530456188636d84c08c0f181c12a86768c0f095430a86070c231c542edc66b0bb5182e20b860986aa124a2edc5e50bb5181e26584c70ce219e409b848504ea081c147854d0d9a1b4437187370cea177c20b872f09821e5422387388bfb105c20145f1860a1bba2f2c4b50942128c222800a8bbf16ac11685cf0cdd177637a81b48bb712d425084a3088a176600a80130ccd0bf600a801305f9152e00a854a8baf132c34345d58a86161c19c426788e2147c2e54259882e18ca12bc2590c42) (ReplayFast.packedGroup 6 0xd54337830d05ce0d9404b86148e130e24204848d0dba095c33184c70cf219c41d187090fca165c39888548fcb0f0c1df813706e2213a398c31307461b8c413844f104a19d2384c3a3109a165c1b2835b0c2a19b409b880a8bb302d420486dd04ae198c1c484c70cf219c41b2835506b6185433787950cda04dc2418709089e209c2fd85f90aae161c2cf873308b20f0c056865108d2176411a470986b619b41aa866f061a0d9430a81370bfe199433487090ace158415d883f0b12061c2ab85970dca17c41e147098906112c41387b30bf617e415d85570b3e158437283c3060e13720dfc441105102d61c48409091a1b7412b8663098e19e4338883d016a04dc1b28614816b17fc3328669037e0c1c182836506aa0d6c30a866f0cda0c34426854d0b2e1b941e083710e1202d42c285f509f609e43f2828e89f7120c39886ef0576112c3d940b586aa19bc241835b0cda0d9430a85ff0cd220fc39982bb016a13ea384c4830bfe1994334844f108e17e42fb85870b1611643998651015a02d437783d50e120fea426c3550cde120c1ad866d06ca185418385ff0cd2061c371883f0e6602d439882bb108f113c41347318ac6158427087cb08a613120dfc3c30b2e168c2ce86cd030e1b8c29285b7037e111c2278675108e06243988639040e06d4238815f084e1efc0b68672908f101c15b883f86aa0d6c337866d09061dc618683348e6306240d18651090a09d4397822a837f0f0c2d1859d0b6e13a42cb86e30da21314237827503fa081c10286510c7219240df804106ca0d6c30a87710cd906fe0de81bf0312068c0bd86750e6219ca41ec3890812095c263883b86aa1e52414c17b0f7d1b9613b8201051d102612b86630712131c33c86710bfe19943348499081220a420e8417084219cc33a8639079e113c24082070dca0e941d1883b060e0e6c23782b9108e15843f7c4290fdd20ee1038481089e0f3c13b82790f9620cc2b086d10572171c1cd87dd0be11b961c484c7093219e420b8675089e107433983cf105209bc37286510812120425f885d0bed20a624c884d093220a420e86729053198c1c484c704ae126433c883d105219e433884c507520e9410384090bfe19a420b867509020f3c41d846f0b8e17443688557106604e4147483b840e0c1c1dd883b106520f610384090bf617cc2fb85250b4e162c2db882908de0c0c20b867509020f3c430816d0eea0fa4020883e9053113c41446e58932105c1c484c70cf2198c13a84850932102433a844f0dca108431c819507f616d42fa86068dcb09d41e786070ce617ec2fb841f0a8a162c39b86388dbb095c3318389098e19e4338834509321b7432886e50cea113c2428409083a10843398639079e081c0ca883d07f60ef436885c708dd1b961a287a88dbb095c3318389098e0d1424c86e50dba19e4338841710b1217e1c2832890b3102433a844f0902218c42f839f098a10842fd85f70c72155c2db820710b1218e33a8409056e218420e84210b7219cc31c8557079e081c14783bd07351b7633c84170cea113c33c867104ea194420b8675090209e420486dd0b8e218c15b8861083a10842da86730c7217d41e7820707360ee61dc84be90c7120419884090bfe19a442f839f083a10843398639079e081c2378307106616d42fa84be8dbb19e433882750ca2105c33a84810da21b8c43086dd10bd218633a8409056e0fe420e83cf0ce5217e1a283430ba60314336834d0c291cee15683268dcb102433c86710cde107420b84210ce619d431c83cf089e081c37286510e7609bc42f85f7104d17c618385f090bf113c1e7848310bb162c1fd818904651cee227873b10b717ec2fb85570b6e216614783bd08dd1b96227848304ea0654372873a90af0e6431247c782da1f1a287c41909290e2633182630e2a18941c4843d0a1d0e6e1cd846e8d9f0a3c36785bc8ec70d6c363466b826e04c430a87630c49176e1ad87608a1f19ac2ed84450a1d211e2e485a7105916c609b828e873716c41fc43898cd612d41c4839b108d1c7e1a8871e90ab0d54337485386b619b2428c6110ce5213e336884b86ba1852308c15f02ce1efc22086488a1f0e24287425784ae198c26586108703098432442579096198c335838f07260e04287843d04ad212e265884a8b43025c2d0484d884218e2425c66b096a128c250838f0a1d212620e83ec908f128428747c1866e1f0406b4541881e0654227822f0a820fea411c4cb104516062c086cf051d20f62078207089e20f20a3c7af104d03b62638496815703bc07681470155154e2db8552908b097c33145d386a20cf2276c1730449007e00e801f0ba5012609b80af09a613b4422828f0aa21554283859f01ba0f0c0378048908b077c1058548908716ac4108458905720ac1e14841842a09d4116483f853a0b2241ec481032a09d441e483b90760a3a41ec28f07f620ee2c585528b4305b42d0847b08f2174e2e9822490730ae42b085668b4305b42d0483387f60fe40c98832906f098c3464835829a167c06b8789078120ce27d82b8906306542c083ff0a83162c2a044d7816a02c426b482f82d2080c218875a8dcf12fc373846a905b05b41f3482b8a0e166a414c4170ce9209e24183a5097d209624181870dc60cd43ea84be83ef101420081f70355208e1a984929043))) (q (ReplayFast.packedGroup 6 0x95e229844b0ddd082e1aa81ee819710b40654201895e178c1df41bf881612042278764832f102c3d240cb879e20b2024c049019619da098c2ab065d032e1328662816b069c11d40778a7616f2032c341067a049404180ca809302d41c484c70cf2198c12b86710092019431c8243047e18543288137090a09d403b866f0f2a0d2c05b8463078611a43674077816a019431c823f0ca208541c484c70cf2198c13a848504ae19c41218615026e0124248866900ee19cc20586750bbe0af429e85430d9a14fc2c686c9029a167c2a685f50cda0a3c3728097069a082c3f384ed01ba0ea427540778712131c33c8663016a019431c823f0ca209d424282570ce2090c30a8137091e04c433a8197040a082c1008649088205ec1fa82ab0cda0d3403b85fb0c0d065e1c484c70cf2198c05a823f0ca209d412b86710486185409b87d28263019431c8663037e0e02032c049071202d424784c7035e103c20886750ce6019409887bb0f6904c63318389040e06bc05a8491091e131c33c82570ce219bc241812d09c614fc2bc81310bf6155c0cb8127026e185412087150ca211043088275042a1efc1f685bd044a05dc056808903ee0b0c0744197871202d424784c70cf2198c12b8671051e098413a86490ca2110412083ed0c2a0a74155834b0f0a19b2098c2570ce20e242638679104e19ba096c5f5104d01961c48049081e19d42088673016a123c26386790cc6095c33885ff0cca19a4223845308c2100415b82bd0cde1e54241871508820fb414e82ab0cda0d1c18683350b06061c2c285770b2e17d418e83c30ffe0dc4096813909f501260328389016a124424784c70cf2198c09882750ca201243ec86748093198c1c480650092081c05a82570ce2131c33c813104ea1944120861506261c542fa85cb04ee09e419885ff0cca19a4227848108de0c1c0cb84dd0b7214e4292834308fa06d40dd818f0086135404587ce88fb198c38a8389016a123c0b687cc86270e24263867900ca0124331813104ea194428f83130cea120422785b509c602d4120861504f2081c198848f0bfe19a438a8343106601143ba87cc86870e2405a848f08f60f3c339844107de0fb40af82ab044a025c33641978902113c183830510660f543b684be8263198c1c480650092081c05a848f098e19e412b86710262090430a85b10a9a1544371851f032e0c4e3318389040e02d424782bd08fa1eda098c207035e19e43288485042a04c418987090b9617d430386750f6a19cc0b687df088e101c0c485dd04550c4e24282b7057a19d422788308263085424282070b020a3c33a8551057a1c22024c389016a124426386790cc6095c33885ff0cca19a431c8243047e18543288137090a09d410a85a30cda0d3404b81310a9a153c2a886cd0dc61b2428385bb0b7a0c4c11280dd015a054c00e8343073e0122098c275026e0a3c372820b0261168e1c484c70cf2198c05a823f0ca209d42428257048612442c682b7057a19d422783130bee162c1fc8263079e189433983990d8d16361a085d3024a0bfc065838501060ca2189c2bd032f181c33a4131890a17fc332866900ee168c2fd87e7073e034c1e284c1089e112c33a876d057a0dd42ec40d388ca130203bc2150cca19a429c84e90a8a16ec2de85df0cea065c2a48093044a007406e4065816a0e2426386790cc6095c338866f0f2a120c03b82b700ca081c31c8243047e1854328834b016e09d42de882106750196300807705360fdc15b8389098e19e4337848304ae1e5405a86630ce217fc33286690e620194336830d066a16242c181870b0a14942bb85970bea01ec3ff827504f209dc328823f048211f431c86150376025c02287e109f5019633782570712131c3ca860100ee0a6c39882b70cf2120c05a848f0cc619c425685ff0cca19a418a813104ea09e413b8651047e090431c8615026e034c2cd83c30782098c183830509e216341bf877f06261ecc2c484470a4a019423ec0b5047e18e40b6885081a704dc24184e30b0a0cec19a847d0dba011402180d309ae058411241318712131c33c84830cc6095c33884c30bf6155c147813110ae19aa398c389098e19e424180b5091e198c12b867106961854120865104ea1cc429f85bb0312100c223885b09891cc61c484c70cf2198c05a82570ce20d2c30a82410ca209d403d40778712131c33c866f0906095c3ca80b50922123c3318671095a01dc12182410c72194413a807b0e1309d429f85b50b761cdc0c484050ce901de338861500ee081c31c823f0ca2085413a881a8db314fc03dc5f50e3101de3388615069604dc36c828f04ea194411f863904c6189438480410dba166c1e183c106060dbc163802700a601ec03b87ed02120aac044875d0ce51c2633882cd06060f0c2ce85b708de111c22784010ce91b7628f850701ba088c0dd46d98c2a0d2c2a885550a0e147c2cf83c307820c0c1b782cd0082036c05b8651047e18e40dd877502be1fb438386728bb3174c3364409846608dc13780ad0db2131205ac389098e19e433182570ce21b7420480b50e121cc42ec8279075204b423183c308d221342a6828e88c7165c2d186e30aae1314231828e8e630e242048257098e20ec12b8671060a102436e86630e621ffc1e1866d026e212a398c40910a616642bb84090dba) (q (ReplayFast.packedGroup 6 0x75c2df84a700a612b405a40e58be61302070c09706ee0d3425785ed0bce14e42bc8702819b1d94378805302ea002425581cb0e6203840e980cd056a12b420b8403080a109415e801505e20bac2538639048a0d943c080e701ca0422066c4ad0396129c2df80b58022105c2018405084a0af41d881f90c7202d412080cc81c30384071c4ab0b8903860e5876503ae0b6c25387b50bf9018e20886dd0f8d014e00484ab05e61cf434681cb0eca0ef40ea87310d7a1e0c321815702be1bc42138011094e0a6c38e82f105d6038407b805302120224054806301c613341b286430926125c12084170eb5038e1b183cc80c70e7c15f87410cbe1c8c242876b0bde130a029c7650de2003c00484ab05e61cf40e583bd03aa129c14d82f101c2093c07b80f305d61c7425487830c861a340ab815f0e620ad435e86a9084e004407f80e300c6050c0a5835f03f6014c1648781057a0c02031c6430d7a129c34686b7099a053c03187b7024e08ec2fe875a824f187404b80ad019a047430585050d82169c3e340e3824e081c20886970d3e0544007877d0292019c35b81dd03f6111c180846d07ee171c2e885c906d2155c29285a70aca0a3c0da851504ea066a070c0090022041408380a90292038c0708776877b003c25581cb0eca1cc4179873d084e074c1de86430e2e03dc1298119053619261778104877b1a340fe83bd0d790ce618680b706710ef620881cb02da0ef43d7816d0a36147436685a70f8e0f9c360847302ba06240d385bb0cbd0ef60b681cb0e3a057413a81890cbe0e240d3851d0c921b02179c6f10956072c3b28731002207640eb815f02ae05d40fe84a50d52183434f86970d7a190c34684110f9a1b0425386c5089e1bd432f85bf05e609bc119823b04821874066809706620d541de851b0eab1b4437181bf0fd20adc3ce43bd89020f3c0dd87f3008a1f3c3e542f38956072c3b281d90536057c0eb81fd0e621af40ba86430d1a129c36286f50cbe113c1e784110de21aa43e9851b0a5e15342ba85a50b8e0fa4237829d06060a3c09382f306de0e4435b876d077a0d9412087550e051f4e25387d10d891bd613a86f48f9b1d940e581d903ae055c0f8c417080607c43dbc4a9094e0ec23dac1f107611d0612087408f6715442e587df051d1bd62b686f50f2d1ebe0da818902b915be2b783088f4b099432945f1833e17c238bc00f0f06084438b44658ad6181c23e85f3040e169c23286888de30d6c37847958c861e36132863a8f0b0994345475b8d1a081c3ad464584ca190a31fc63f0c8a0bb43204781859e0b2420b803e8e6305dc39881d88eb7190c32f86bd0eb61b022b4c177088615a23b6c76d051d1cc621d87308eff08542d5476d826e1c423b2c4ab00b2171239ec445087a0052398c44300291bc625586f10b891c5613286888e171c2c208840f0d751c2e31f840b0c811c2635b82650d0d1bc61538397064d1bb615680a506551a6634784c90d0d173613d85cc811b023434c445d88ba114c1e283bf026a19d2374c3a3097e11741df46dd889e1c02367c05903ad1b1e2bb87028d4b099432f467989560322328c7bb0d4914460b5816109a904f6288813c8be305d43c044fd890a2102096c34702590be63fe82f885270a4c3284295852a13f2142c7f70509136e40386f085f30be426d41139006044a17dc4111009095e17d825685eb0bd42f843a185f20e82139c48904e51506242854089af00cc26b401f8136007a33ac2f90ed9194617c86508197103c06544cf8522133a27ec03309f919ce11f84688bbb0994422429b8952177201fc03f05351126187831109be158c16a82b90891118e20784628cdb0aac195466b8d1e19a613287570d8919962a8828e8cb70e944214651874a0e8c41c464780761bb20d0c1a1050e08ca21ac1710862117a091c42d0cb6109c21a87bf02f6191a01ec237024608ca01dc03b007a08da2f1c42d06ee11b437484ae8b070af439c878d0679051e205844f028d102628985f3104d0bb62168582858b0d1c1bb83a50bce166c2fa84af077e117441342b585da0ad2096c30d090e0e94096844f03121022096c483025906f62108499034606f416285e28c93169c22f4467898e1252232c42d08bf0f3c20583e684030e94233882708ca117c10044678be617e436a859f095e119c1df43f588820fd2316c42d0c59065e24081968c73126431c84948c5b12bc240862c8c730d7c266462d889e17843688614825b113c30a85b5025918561e7840b07f50ee61a4868481df12042f485b70bc21b8c205844f07721c9a012c0eb004a03ba308c0070022060a300c26d106d17fe0d184190805178e0d1841908090bf631682fc8bbf104c25487b8822b045439e441b88360af420345dd894a12ac34e41b1836208ba10dc16d0436022c11243d187a2204a2adc44f07f5133e267855b05450ba61f483e705d20a8a089c1e1078a0f0403a811309b917660b284d48b4705b41f5406f80de01ac1e1458d86a212622c1c40b08f916062108492836306c406c453b853a0104165450f815a13ee15b834086d70d442e9834100ca0494194836b05fd11f6303844f0f5d11a620c849888c7081c0da43a7882612621d0c3a707421bba230c23f083e1252200c23f0a1d0e26208816d03690e0610d84d2868708fc189c4210e15) (ReplayFast.packedGroup 6 0xafe24f84a703790ad63c286c0817b1e9432f4001817a00040de42598e1e1a34135864a837b01242ee87ea800302f400084a7034106ce300863504ca189a0d0c56b0d8902f600080bd0317127c34741558c4e04c612e8048817b12b400082550e3a0122000c001090a02f424183550cad00062408001017a120c1aa86ae800302f41aa814b0906000411f81a30d0a06f412a8261009219340d08211007600f40334001800202f424187f0817b00042418485090204c432e86570c6e106405e86530247208c35240bd890a02f40988655012e000431b84810cba11d432c81550cbe0ddc3b785790bce048c2574155890a04c40fc86528263120409880010c8208fc241820b0d5d04c62408485090600040988031082e000433984b7092618ec39584cc817b12140c581550ca602f41c682630c4502f60aa84850002120424181310cba12dc06880bc82ab1204242848300020554098418b890212142418001026203443b981550cba0af4032415582aa0d0c3204155882e1f642c641318c7a1abc339865681b7062429a84e5036d02f615e836a80030004241848509021a2c3298685082e0d5405e40c988220f9a000c265000100c620b835309320d4c20b87d8800300042418481096e11cc23b803103f21ac436080c9040e036c09882250a6a139436582bd04aa01240aa84170d7a10443ba853b07d1055615e85de8263022404b81b281b712dc0af816d02ce1af432784130f7e10ec15e87b8819b129412a86708063000424180310192000424180cd06aa1aaa066c3530726098c31740c98d6e0d4c358403189061214240803101921ac4360865f040e098c31a838d0d52033435e83a70dee0f1c39f82310f35033604b847702da10442908189033503261c984810996124c131825880630004242865909061aac24086b5096e20543c780c88003120c242848100020d141a680310d4e1a8c32a8417017b0af43de849880630994000834d068a0ecc2418485090212dc05e826300620b741c282a2806300c406d83990d62033436040db806218cc31780cd857a032205ec3b300020d140688483090212dc23984770ec60c9c194829d0112095402480cd01b61ab40b680bc81b70af433c836a819b11cc23b80cd0d7602f611285350d9610441f4408b899a1bda000c25500920994000816d0906121424082d08003098400040318cbe19541cc86228003081c13280010122025c0448483090a120406d80bd06de00c4164808b073218bc31986230f7618c2045c6a702621a8a018c0010116024404b8089026e0afc103848308e61dd420883890062011413282b502aa16c42a785550b4e167c1f487e3078a0f0417184cf031619d20aac4bb078216642ce85a70b6e0554403855d0f9502f62418485090202f41c4818905a61a8c1ad832885a71dcc353819b882e1bf205ec0bd0ee61a9c098c6510ca9036e000808b0122025c09b82bf040e1474291851f029a167c2a885cb04aa200c147826509760f041e1830701b502f635186ad06b604c2000c137040e120c242848108ee09541128265009214dc29a84e3029a167c27285511012035c3968803051e09dc13c87cb09fe145c05e800103360e24168c4a505931ac4360865f0f761af215fc4770086024c06e853104490ad634a86290d221c7c34b42a38d5218d41cb83870d39071e1cc8385072a0bf20d9c6b10ee61aa20aac47305d1036e172827904ee12e409b88090b4e120c242847308ee1f2c27b84f100be13cc2ae84ff0b22170429480bd06fe036c16882d309a6071c151815503660fa421b846c84a708fc24c415d82ba0a3a10ec4cb092d084e26f8562840b0a0c3d041fd83f213320fdc6e30fd107e612a81f1894a01220eec0a1009e03c20e9c5110acd072e2fa87b28297052c340415d8aa611ba0a5c26505ae095414d8048808f011c27784dc824f08742e640ff82da06da073c20501cd038e25280e281cf10c407340e38d1a1a8403e80e281cf10d4205870081c70984327407d80fa020205ac11101ad020602981cb016a129c3b285bf010212ac3988717095a1e540fe826501cd037e36e845e8103003c0e5876501c602d42df808104de0b6c253830100a61bc40ea82f102ae08cc11d81fb00ce037c084877d0286072c0ea815f03ae109c13286830c2e038434340df8012004406f80a881031d940e580b50b7e1c5c253805309561cc40408127084e075c0fe82650d121a2c176868e8103057c0ea808101fd049e38584ad0f2a0994232868a816b038c029800f03961d9405a8127029604640ae81750e2e076407b864882bb014c05a878c82971e0c3c64127816a014c25681cb0eca094c07b87170f2903fe0fe863e816b014c25581cb0eca1cc404084ab03961d943988053016a075c2138265035e1c2c344868b0ca6117c1e781950912169436884a707f6113c34740b58956072c3b2873100a607f425380b501cf1a24345868f085a018a066c16d0d7502d6132805280fb014c25581cb0eca1cc4073807d010305b438a407d80a609940e5876500fa07f406681d480fb002425581cb0eca1cc434480e70822014c05a8653042a1bc42f884ad019a07540ec815d056a06240f685210426022403f807d01020424177839d01e70d7c20b82ce819b055c06640e78be21e3402940b5834e07c40e581a70eca)))) (q (q (ReplayFast.packedGroup 6 0x1b9414780dd045601b40cd41cd8fc20894381872f06ea13041d48256838f1b2436340d3826e034a0d0c6cd0dc608ac26084550331064613a852f0a6e138c371814d0aa2037439a8190833700740a98548803f007c0cd81a0833f10741f74099883202620cdc01f0e9d04ee3c5855f0575046e08d82fe8273082c34240d3851e034c1e240cd82720a3c03a83c48137026c27640ab811e0c8200fc365003d02660cf8404803f007c12181ee80a3099435b401f803e0144384408b84ea02e2028c0cd003f0d9400f813b0c760264346805103360ca4195836f053a022c344809d885a1044257850d0b45014609d863b0156194c34581950132007c1b2821500a21a140cd809c80a302ac329868b03360cac336829d0d1205b420683cf07d216942d485e700a206ca0cdc0a303650276195829d0cda1a240b6840d079e0fa42d286cd0da2027411783330f4d02761e7857c80a3014413d86630d1a028c194832b06de0e5c1c38259095e073404e84270335014610a8050813b027416485928337015c01681d8827707e40d9801f03f20d9413281bd01460ca41cb829a818b12840e3409986ca031400f406f894a0552028c6cd0dc608b43c484c2803f007c04c868d0156014434180d1099a0ddc3298281050618ec301867b0cfe09b40cd8685074a0d1c18682c5040201bc09d851f0af216143718599063e1ccc25f86d5044608a4257845b0369066e136837705020a0c301867b0cfe066c1d184bd0cce1a240b68411085a178c25782090bce1fec2d4856483370ddc301867f0cce1a240b68411085a12bc2f685e70bd614e42d4859f0ed60fac18d813a8133007c02880ab0ca609ec139406f8b2e15d429783bf02760c1c04c84dc80a3007c341806f0d1a0ddc1b280ab099a014434283a5068e0c3438c82c50be617e42bc85850daa167c18e82ef095e0efc14e82b7085a0c0c344841d058d014631d865301720144345406f803e02ac1b2823d00de1a1432986830c760a243458417061a0d1c0cd81890b76150c29f85870bea0bbc3ea84c48337105c2fe8405088e0adc36b84c480df007c0558365047a18ec32982890d16066c0c4806f04e71294331423d8c76194c1cf83a50d0a02e40e5c7930d15049e36c85bc803f007c09386448323095c260416f8b9e13f2093c01f0e5501ee2fd85450b79007e0fc82e503f205bc03d801e8173113c207860710321b84139407b874a0994358826500f6133402886c0803f07e400f816e80df049c36d84c2803f0d94266806f01720ad437b82f304ca1a5c306869f0d620d1c00f40b980de014415a407b840e09d43cb844f081e14fc0e5406f84ea113c26285fb0bee15142c58736803f0c3410a8275040e08f403d851f09c614fc2c283890eea1dac05c8191031a007c037879e85131e5c227853f0bea131211ec5970dc6130a0b7c0ab03f202f2096c1950f4503060b7812c805f013c017409d813a030204cc0990e060c7c188851082770f0409d83be8427028417540c181820afa0fac213057504b615083e881570d9405582410eae1dda017c2af02fa00ba055c365015608f40f740e7889e039a055c12d015603360668686815702ac096c365051102ae1b280ab018b1294390815481570d94120849905b61a0c0558663042e105c120836509321a2c227841d0d120f3c0628685061a1022062c0c503ea0adc0df85b50bea1e1c3f440ab85b60d941208499082e1a0c12084990d1602ac342812d083a1a22179c2650d790b6e1b281f9051309043bb41f5818a0d020d2c38505b5040607b81008157031401d8141046e08d40088009034a0a240338025015503961ea84550a2603920a0c23703ea08d209dc073027504060a08100807300cc01b833a804b00e40124055801a03e402a806685e31a1437181a30e3209bc11942ef874a1dc2127c0f70076019c12781a904650b7604e80a1002d0afe07c808683fb1b1424186b0805f0284017412385520fc2000c2bf0001014620b83570925009602880668003009416e841702460b740fe800105de208c13286c482470b7420b848505ba07f4000812305dd0b763308481090a19720fec68f090a194a000c41700020b74177835703fa124a177c77b090a120c32b42dd8c3e1214309425386ae00c62108252804b0b74012868f0902120c34580310d090bae04e8592804b0b7417582ef05e20d8c0d081bd036609641328483029201f435880c501d6009404e801685e3000417642ef85ba0004120861f05de120c018861885bb0bcc180849705fa0d5c17882dc8603090417ec00105de0bcc30f84830c161862179c2eb09990bb6388861685d70bac17684810ead0bb60fc868a85d70bac17682f186ca1ea2176c2eb05d90b7616e848109061aba177c61f0902186a176c0010c3e120c3d5861885d7000412087250c2d05560aa826304aa1892174c00d000a003c30782650b250b9634182650d510a8e18a81c7054501e60818107022e01e40a742b3888610520bfc00b02fd0ac615982b105bf0b7c171c013002a0a6216ec6c3090e1aca16dc3950cf90b5e1ad8580829710743b3407d829601f2040c14b01010b4e0a5873c85a3052c17940538296014a164c14b0de104560a581148017052c00540138296004a00ac14b002904660a58118828b052c0a240678296019a0a1c14b0285) (q (ReplayFast.packedGroup 6 0x7640e481ad049a08ca02ec40f00b9021e1af86f8804b0094021871106c61be2012c6450076010c132861d0d821af4103844f04aa01240438025050e08cc0c480ab8c2a1de41c4408781ce193c0d9807d05b901e63be824f020500961b0814501d603c4061802480ef0d7c339405d82d210c406f4043896e0c54001402381f201e404340038086007c30b86870d06000c02e868d02be1334011863b00ee1a24216881f0d0a02a6210860880ef1a0c3438617083e02a421383ee80470ddc301867b0cfe05b434480a9085610cc03b8579058a008a03bc34d012e01da054c81f004501de3f0808d03a5017600f8617012e1a1c1a6868d06ee071c2f9859901c21a3434386030cf6007c30b842b086610b4266845d0d12209c011c6670d0900260f283fa8007008c001801f00861a1c25281550cc609ec329827d04fe02cc31d823f042e057c13786170d060d34301867b0cfe017434481710c9601dc1b7837506e2002421380ab048e02a2055c37106ea05cc0b2863b0ca60d3404b86030cf619fc28285f3019a035c05580ad052a15d411c857d03461bfa066c135076e02e612b84be81571724282817302ca0d3404b80d701ba0a543a383e109d601b43d640a982e605942bb80a909aa0f44066407782e205cc0b2827b0ca618ec11f827f04fa085c1a680970c0619ec33f80770aea15ec2bb85b7015604d4279852b09a60c442be83d907ba09241b487ac816705b4344815f02ce192c220819e815718ec33f85050b32035c06e83c1078a04441d283070d0a13ac1058281015502be222867c8047010c341801f0d0e008c1bc862706de000c1378617012e02bc31d805d0d121294331821704f6096c11286530c9614bc29a823f0d9602cc213819a8167067400484a302f208d42c98085010601e2057c01f00460dbc05c40238086000c00f8683004618ec30b8097094a198c10b827b044a194c29b823f09ce01de3c8813880bb1294331825b0c9605ec07a40238d06185c343834d00ba008c344405d812e0d340e385050e5a17cc2e485990a3a180c33d867f08221684150829f05f601742bf857b0a721b2c11287e308f6170c06486e90acd01761a680970c0619ec33f87e10e061e4429b85350d0a1b2c1aa8565106a04ac27940238d06185c04b84a50cc6085c12d82250c9614dc22084e7064a0a74424400380861a1c00f805d02be1a0c30b822100460dbc05c863b094a198c12d864b01ea1a240b2817300ee17cc2bb863b02ca05cc03b85f30b4e17ec2a285f706e20dd41a686030cf619fc1f180a909be000c1e887b10a32144c22584f9061a0c5c0e0868507ca102c0cc820b0b7602ae11f86528153087c1ef80aa80ef0d3404b86030cf619fc26080b30986112c32983b70f6201dc05784de8013181425184a10cfa01643af874303d6073c00880090152042408a810681eb107c22083ee817312b4252845680470884343801f0c2e0d34301867b0cfe064431d84a50cc6096c12e80230aea15e436685470dc6166c3eb87f5098202cc261844b0ca60e8c17a83af045602bc1e28153026a03d2011c64b0c76057c1a680970c0619ec33f87e1063e0c940468791017211e414e80230d0a17cc2fc85f70b6e0684344816507c60a7c1f084df09aa0b542968355089613d43ee8835038204d410641a1883e0fd20c8c15f069a025c0b681670d12192c22087bf0d160644192829d07e506463e8857480bb010c341805d0c76064429786cd0dc606843298215003e185c343865b04561a140c4860709821a2c223841a83431b8c059419b88be1a2c10582f08323007c30b8097026f089410b82728167130430384470bfe1a2a02ec0430d06017405940d384b609ca05cc7910d0a130c3038355073e072a059c1af003e185c34382450ca6085432d80b90d0a1eac345405d803e185c343834d012e180c33d84a50cc6085c112852f0a6e1b8c0a684e70fae181c38c84c10e5a1f8412b868b0d0a0dd4192829f0f761a22021c04300a307e4172404383f206f40fc805100ba09d40fc826f04f209dc05982650cbe133412c828b0086118411f84010d7a08d411982b5015a062422787530c2a162c284404384ca1a7c34b8137069a025c322804302c205b40b586bd0cce1ac41d287c309ae0c1c415872c8087099434f860d0d2e04dc1a6809701a61af4208875d0086011427984dd0b86089429b853509ce1b2c3f0856481a7199c20e87490d620e943e180ad0476062406986c10bbe0b0408ec3ed08860a6a069c46303f6146a059c01f05d901760fc8051003e07e41768097099a09941a681370d2e1a7c0d0811d017a085403b805d0bf6155c29c84e90a8a066c3b4405d84ca085432d86b1012e04dc1a68077016602bc34f860d0d2e034c3b486670d7a13b40b284d309be181c360805d0a9a1b340b7405d8a2a04dc372805d09e5034e04b8137069a01dc059853709c6139c2cf85510fc2034c1ba8190823b007c26682ed03421914132809708c208fc35e8401056a113c20583cf0c0e17ec2fb84e90b16047440683fa8343099434f860d0d2e04dc1a68097040e1db42a6854f0aa21b8c36485770a0e047406e872d008607340b0816d0d7a199c35884c108a6135a093c0b7024d03362b3844b09e9017602e8137069a1cd406e85030a0e06842cd87b1019907be14f83248337) (ReplayFast.packedGroup 6 0x89406c80d7010e07940d8801d00d613aa075c001042e15f2073c2ad054e0b8a04cc0990c9503961d984b706b6020206fc45103260ffa06ac41d05561ca43838439002e069419740b3888610ec33e40af8996131c04040a7876613340a58080813310f4057408181021a3a048c35b0dd901e640e865280e708240ff86ee80bf025c04886830732189a015c35d01d9005e039802b002e01e40c2401782be029c34480170486185c0d780010112180c33f815102ea192c11f8653042a1da429785370a6a1b340a686cb086a1a2c04c85db057a1a1405b877f045e07940cc851901660d2c06b8087026a017a059c5d704b101e606a8017805606040c18157014e02240af80b300fa198c0de8017042e037c3438079044a123c34986850a5e0e9437188270fd2111c38240df873212d425182d2814f0c4c05340d5805605d42c9809f016701bc0d940a7814e01ce01580730366096404f81770b2501ce25084a3056219f41ca843f00e60fb424684b4814f00ac0c081830c22056405380a300fa06f425084a305a60e6433e84b500b2132c0eb806101fa02cc08240a7814e00040d9805d80ba033624f801e811f080c04740c786b60cba011c09f0045030e25284a301f902fe36280030d1902f621d83ee817705cc2ec40b586ea07ba045c0030cd2099412a808a816701fc0a740ab861e0c7a047c41102d206d2045c49f094e19da043c10d0169020e1a586de80f3128425184b10a16005200bc35f07161284251873b064e0a9c16f400383f2000c1aa82650c1e000400b86a9037a098c12c80830365000e132825900f2000c12a80490366098c307835b010701f425482a300ed01e6041835f04ca06f403c82588107099425b86a903fa005a001c001000501ce25084a300e5000e25b800281030004001407b8002049a03cc079036501de03b832880f3183c03e838d0dd601de193873b013e0a62016c02d053101ce158832680d30d8c000801e8047008c1cb8387004900de01b803507f9018e000801680bb0d8c10e4055861a015202dc20300b9012e244804a80870d1c021405588ea1122029c0010f9d013614b83d080971034096404389060bba00cc0010b75005e02180170e96006201ec2430939006600b801904ca1c3c0de817b0956067c221843b0d39005e00b80430032132c210871a8053143c0df4017837a0bcc00c8043002e099401e80290d8201dc32f82150032106402585fb0a8a16ac0b786b08097085404b804307661304261844708961ce4358830d069216ac131853d0aee0be2014c03d0032010c014865f042a181c2fd85f70a8a162c11685ab037e0d7c05684fb0d6100f600c804304ea197c014c35f0061005e00c801704861c4200bc0190086099430e836308d21b04073864f0366020416e814901e201340148016803307e400c40278482125a00cc01904ca190c01e802704c2193c0258413037a0474154829a8097081c34f86970c1a010c35e841104aa012402a87750082014c025405582da104404b82070a36147428f86e30d92169c10d822508f6086426080c109aa114c33281291021014e185829a804f00f41328643003209c402480270e1e0acc14d402784e2012413a865f012e081c30780430d7a104420b835f0e1e06cc146805305360c2c02580410eba0d2435880c7057a0b6401382c680970d7c20b82cd01e60af414e86b10692168201ec2650c861a7c34b860d0032010c30e8363007a098c38781b3037a052402982dd0096197c02a86bd082607dc02d8403088e018c05686210b79018e02982dd01d2018c0be82bf002d018e20982c307e1016e0d5829b03e607b422186ce80ab081c0348043076601542178207051e05b4208821500c6016c39a87750a36147436686e30d92169c2dd85bd09861dac04d8319031a023c2be84d907a214041d580ba80d315342a886cd0a3e16f43cc877480ab081c147805500c70854315813d0ff2042c03d4055840e0a3c208873500e6099c3ba404b80a60b740a4824100f20e4414d403d86c6183c13782750cbe090411982350352069c06180bf028a005c033804b01e2098c050863480770a4414b83e4805303e401481028033006413286430c1a1a5c34f86c10116197c12082550c3a012401e803b05c20a6a01dc261089e103c10380430766181c23e85fb0bee155c29285b7051e11bc0948133007605b40b58161044215bc2c784d3086e0c44072403d84ca006432186c10116197c120861d04aa012414d82e10c1a1a7c045865f040e0954024828d04f209dc1378263012e113c207804307660154022829b00c600f40dd86c90a36148c11286d1029a11ec1fd87db01a9018e0af816d0d7a1074091405584f209dc227840f040e010c1d987cb09e613842ae85590b2a15cc184846f0b8e17442e486d10dc614942bb87e900aa0d9c18783ab064620cc1e782a480ab0df43c883ac8077103c10384630376064c01d403d8a3a17240dd846f00770114268402987060e44012c4a9002500663228019056a022c05e40198c8a0ad4012804304ca025c043869f0d2e183410382550092113c20780d100760ecc35e80e7079e018c0b6864f084e10bc0d982d1005202ac0c48193007a08cc13782870286019c02a8069002e191c00c83310f9e15c426e830902520572014c2d10282020c00b80290056))) (q (ReplayFast.packedGroup 6 0x244012805701e2001c050810106de12bc2f085ed0d9a149403380cd009e06240748077019d00d613580be805f0244088402186ca01f43a4866b0006002c08b868d04da017c088802f0049006e051835d0042006c33580030d1a035403e401b81460084335801b00060424047868c803719ac001802101a200d400d80010d1a194c120805c80670974088401b879e085422785410066006a01ac0210cd6000c0a0868c80430d94256866b00060084341811f013202440784023837a008c0d94021806a028c084866b000600843a48688814719ac0018682806b12b408b4021889e120421683cf081600d41f285a50b521b8c2f385cb097e0084257403588160f3c216844f09020a7414880a3095e18b42f085e90bd603bc01a86d10dc616dc2cf8139022a0fe425f8607028611ac26d82b90776158408940a386de0dec19780a30221023e000808e81cf08fc00f401981ce11b40ef81e10031047e25681b28223022c313407f80fe044200dc40d0035025615080950ea10096012811e8023004408f412b8256047a059c0b3023d02f605e811e805f00bc08f415583a209620a9c569023d015e02b811e80b3016408f415182f2047a09ac175023d039e0f381e90031037e0ea811e815b194c056863a8047047c04c802280370654025816d0b7214e42a285250ed6006c02340dd88e2078c23540d9881e113c1838305074a0ea406e83d50cea0a4c06f40bb816e0d2406c407d8d7e000c3444025812206f4078807d01ce02ec012859281730c3405b85ab0692175203dc097074a0c34241834d00f602dc22c801d05061f042c282e70fc204d42fa80b8829f05ec08f4139885a04e20a5c3d7031e156a0a4c377095d051e2b08014828b0f3c14f805482870e8c25f400983d20022002c4a1094600141964141807a18ea010c3b508d5006e00d8021036d04fe142807588da11ac0f08075024d04f612f82848277065406586d3032d04e6100814681ff01bc06340ad84a602b43428255094e19ba070c08500fe009a056c68500061aca009c0d700260362038c48d0922007a035c16d085a0382033c21501fe1e64117405b86ca0334167405180a21a0a016c0790102124a009c06b0159002e252875700ce000c024800b02f61a6a005c06700e205dc00580670946128420e805b07da004c0164111810a125a038c06709461284038805b80160442023c05b008d024e02d8092803b016c00e413380b61fba039c05b00e504b602d8532809b016c026405580b60152093c05b0a55047602d84d681bb016c41940ad80b604fa031c05b0ac9005602d84dc8017128c250843f0026002c00a8757015a152c031859280cf128c250819f087e004c00a800b023a10741f84061804e194a008c4a1094a05540ed81d900c207ac0e7801100cd02b605684a109460ac43ab841f07da0fc4259832d0006005a056c4a309420ac420e84a309420fb41f8843f088201c600a817e808b1494274804501b203740568071037208da08fc08b0c95046e07a85d281bf103c06f4119890a200208bc3b3099904161d982fe81cf0e0c07340e58796039a071c3c901cd030e1e380e681770e4407340a9871e039a053c30b01cd02661c680e68123052407340878726039a042c36301cd020626580e680ff1324073407986b2039a03bc0f5001d01be1af80e6803f119c24a84cb003d00f62108365007a02ea02dc08b0cfd008e03e8076803f022c073806f003e029c344401f80de000400f80e700f206cc02d864b037a01f404080230122164a03cc06f0d1a10b42668001003e020430b863b04d60d0c08486530c76039c34786030cfe113c20580a90d0a0e9409381470dce0a04102406f895a039c040868f00de096c13480490c4e0e6407280e300ed01be03784a30002007c040864b094a01241cc80e70d1e185c04c84a1101e039402c8329002e027c3a1875f03d6056c033807f020a0214043811f00f101fe073868f0236046408b8079867e08ec03c868480cf030c033807f0209039e343826501cd04ae108820f00cd019607a806482530d3c07e41238b6606fa090c365018d0446154884881cf039c001868681cf1adc24f86b880db0d543aa810a808f065410a8001045e1e5c088856d01fe07840368046800b0014073402d800a00b203bc00500ed047600282988233001408c4067800a019a08ac3a90ff20f02063c761018d04362c180c682171eac06341098bb6031a083c60b018d03f638680c681eb0af406340cd882e031a01fc407018d003e20280c6801b0fdc01f4005801e0014006859300060bdc24f82e881570dcc05540c781161a2a05dc0010e26007a049c4dd0dde02ec3f1408f8996033202fc26b0d19016e218841100be1f142d78525011e062410185a90b96074412c849f0d1e016c23681c50d15017e1d984310822185c0b381d108f60964049852f0b4a03d411283eb0102022402f829d018d024e0c383cf0d1610c42088203012614d427285b7011e06241254093879e0f4c23c847b0c2e059c00086030cf60894044809300be025c24f86830d1e1dcc342834b074a02c207ac26b093e1a32058c337066a02c40fa40f1837a096403e821301e103ce255867c81e301f4084810300ae03e42c940ed816204ea043c36d0241007605b8097042a00042ba857f0d9a14e4274877f045e) (q (ReplayFast.packedGroup 6 0x129437d4007800601441ad8327054e203a001c00702aa000c0058688800f000c344800b037a000c344841d095212ac05987450cf9000e003800f0c2e000c31d800d0026032c34680090ead004e006800f0c2e0d9400380030c76104418a85a50b5e16a436685390a4a179c00a822700261a340578060802710b40a4400d801e185c1b2831500261a340de800d00a9004e05780c6801b001c256800f0c2e01740904007801e185c001863b062a001c057868d085a09b4017800d006e0dbc07284af013a179c14e85a90f8e013c02d4007801e185c04280030c761044003868d0026032c2d285af0d9a14e42928027002b180c32982150136011a009c00f0242185a003c00f0c2e000c31d80350ca6001c4178032801f000c31d816d082219ec3018097001e10b4217868d094a004c3318217044a14bc00a8007079e03043ab86d101d600840254015800618ec0b68097001e10b43468315015e12943318217044a14dc273852f030e004c21884110cf6180c1a687e10b42025409983db0ac2005400c8053089e1d5a00cc0970031005618a80af020e0aec34280430ead003e001863b012e05b42088001062a19ec301800f0d1a02bc00987c701920fac3f18163000e041c23d847905420a7c1a68685044a14bc29b8535030e053427385b700721cb43c883a1076a0372009c0970b5e14e409b400f800618ec04b816d001e004c3428015044a14d436587c702150056001863b02da11ec10b80c90cc6169403680548027003c001863b00d6025c0b68411000219ec30183490b420a8414f80130ed60894329847b0432170c06485710b4a16bc2d4818709d201142e5830901ba047400a80d7021e1cca007c0030c7612b404b816d082219ec301801d05420a7c00786850692004c10d822504be11ec10c85c302aa06f406485270b4a16b42d484e70b9602ac096844d0386108c225805480270d2404b816d0822000429785370a6a061c27386cb01561f1c064806301da0132007c01d053a000c31d806b00de025c0b6841100261f1c06480cd01ea11ec165800f044a010406d401381a2000c122863b00d612b400086030b4a16a4009401d81a2000c122863b082201ac25680010c0616842d183490b4a16a434280138b96097c0de86e3044e01bc20880130d32123c3aa828501ea03f42238231007d004e03781070eaa0152001c013000601540de4003800610840488689062a02bc01e80e70c12185c3298685012e1d643b4801d02e200663c8836f0bc9004e0018421062a19ec30180130d1a02bc01e86090c2e1a1403d80e70ca5004e00180910d12000433d8603095a0ddc216805d095e126c2f085ed0bce17a42f586170d9a1b8c29c85790b5216dc2cf8097069a097c38181150fc21bcc40b80b5011a05541f0809304ae006409f84c0801b0554012400380de10840488689000600c430b8653012e0854009805f00fe00340338069026a05442c9406980d204ac03984a904a219f402c80de80ff124c18a80af04da1a3202fc171044a14d43658435000e017a009c06f062a124c05781bc801b01bc0188653042a000c30b809708420244344800100fe1a141868349003a1d1c14e8013079e003404f401380fe1a1418680030c2e01bc0188653003a0d243a3829d042a025c210800101fe1a6400982c7014e00ee25584a90cf9004e05b8349056e021c01d858905020a0c274801280ff01bc0188653042a000c21080910d12000418a8609015e1a6434680a101ea019403f833c814310b420583cf089e1d542d285c70bc20f9423584af053a0c0c18b82c70a260adc0914091883e024400581bd02aa02f41f882a901e5027e2be82cb0a06010405d407f8186038c03f409980ba0152048c14f00160552043c0f507720adc07a83390d0901fe081811080fb02940884077813e044202cc059022101d61cb811080e703ec088406981ee0442033c0f90221017625b811680af12dc0824055894e19aa023c16d008d00e601c80b0809711e402a40138f92004a024c48101b1009601281b280470554011403b891602e200ec349003900de07881b2804312040a540038042000a01ac0e1000500ae01580028043090c03f401b870e0442003c08101fd000e00d83150cd6000c00380af00420482019c5e50152203a010c0350092001c0108037010e00ca01bc66b000e008401a804904b6020400185e4806b129400340218cd60084003801b0013113c1e78481000600242fb85f50b1600d4186847f042e07c201ac315015e1a141ab874d00c2090c025863a8013000c301844f0902130425f8143104e000c0048429085e1294024827b0fea02b40b680350b4a1b4414981be806b0ea4227840b079e12041f48291052601cc17a839a8013113c24084bf0752130441380090f8e00d2004c40b079e12042d285a90da2172c0df80090e4e0ae41838146806b113c20583cf086a117c01d83e502e6059401a85c700e900d620583cf09021b440df8145057215f41c0855e800f008400d866b0006000400380bf085a05242f085e70bd21b4437185a90b6e00d41e7840b089e10d406580370fd2181c393846d075200241838126806b001c0348117018d001e33580030d1a19ac0108035000e021400181b3012207740124007885a021400080030482090c329863b04da104409d8111037a) (ReplayFast.packedGroup 4 0x8b00020044002800300a204240118099037900060008689000a000c0288601037a0554003807700fa164c0a9803a800f00140de860100021a24008800300a2001c254867d056201d4197400780360ca2000c0070002001400180510022008c02e82d680030014346842d08160004301863b0f8e16942d486e30b96001c09d844f0279001e002868d04be01543314005800601441ad818b000a000c02880d50d12002431d80310ca6001c34284a50cc6113c08c85fb0bee15142c58029075d001e002800300a203540c580070d12002431d80310ca600340078616800f000c028800500f2035434480090c76020416b400580060144066802d019a007c0c5800300a2001431d800d047e185c32984a50cc620743428351002500160c584a5002a033430b800300a20d6c00080050a5e14dc371859f000e0dbc062812f0106043434240058cc6085c001805100161a240b68131044a03140448004802b000c028808f0211004e094811b00ca049442f80568023000c1ad8050801f2074139400d848600aa004c009081600343e385a90b96169437186d10006014406280010cf6180c06985e501021a4c2278727009212fa006c00300a203140d78427086212d440780710652016400b80108013)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2077240 : (runProg 6 (evenMask 217) (s2077240,get4 s2077240 0) p2077240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h56 h58 h64 h90 h96 h100 h122 h123 h124 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2077240 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z1191 56),(R (R Z2641 u113 113) u123 123),Z3908⟩,⟨(R u71 Z370 71),Z1571,(R u57 Z3010 57),(R Z4069 u96 96)⟩,⟨(R Z699 u94 94),(R u101 (R u71 Z2000 71) 101),Z3427,(R Z699 u94 94)⟩,⟨(R Z912 u90 90),Z2358,Z3716,(R Z912 u90 90)⟩⟩,⟨⟨(R u1 Z43 1),(R u30 (R u26 Z1293 26) 30),(R u124 (R u100 Z2693 100) 124),Z3961⟩,⟨Z477,Z1732,(R u125 (R u121 Z3136 121) 125),Z4129⟩,⟨(R u71 Z746 71),(R Z2141 u58 58),Z3512,(R u71 Z746 71)⟩,⟨Z948,Z2383,Z3763,Z948⟩⟩,⟨⟨Z141,(R u124 Z1430 124),Z2797,Z3994⟩,⟨Z523,(R u100 Z1846 100),(R (R Z3233 u61 61) u64 64),Z4160⟩,⟨Z785,(R (R Z2220 u105 105) u123 123),Z3577,Z785⟩,⟨Z1038,(R Z2458 u64 64),Z3810,Z1038⟩⟩,⟨⟨(R u71 Z320 71),(R u30 (R u26 Z1511 26) 30),(R u56 Z2865 56),Z4049⟩,⟨Z584,Z1905,Z3328,Z584⟩,⟨(R u26 Z866 26),(R u100 Z2267 100),Z3645,(R u26 Z866 26)⟩,⟨(R u7 Z1137 7),Z2557,Z3873,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u56 Z1201 56),Z2647,Z3920⟩,⟨Z440,Z1591,(R u57 Z3014 57),(R Z4073 u96 96)⟩,⟨(R Z704 u94 94),(R Z2033 u36 36),Z3436,(R Z704 u94 94)⟩,⟨Z917,Z2365,Z3724,Z917⟩⟩,⟨⟨(R u65 Z66 65),Z1358,(R u56 Z2754 56),Z3966⟩,⟨(R Z490 u90 90),(R u100 Z1750 100),(R u125 (R u121 Z3149 121) 125),Z4138⟩,⟨Z764,(R (R Z2166 u105 105) u122 122),Z3524,Z764⟩,⟨Z961,Z2392,Z3778,Z961⟩⟩,⟨⟨(R Z164 u36 36),(R u30 Z1450 30),(R u56 Z2807 56),Z4001⟩,⟨Z538,(R u100 Z1866 100),(R u124 Z3296 124),Z538⟩,⟨Z797,Z2227,Z3610,Z797⟩,⟨Z1051,Z2471,Z3827,Z1051⟩⟩,⟨⟨Z334,(R u30 (R u26 Z1517 26) 30),(R u56 Z2878 56),Z4054⟩,⟨Z594,(R u37 Z1911 37),Z3339,Z594⟩,⟨Z877,(R Z2299 u61 61),Z3666,Z877⟩,⟨(R u7 Z1149 7),(R Z2565 u58 58),Z3877,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1220,(R u56 Z2660 56),Z3938⟩,⟨(R u26 Z452 26),(R u37 (R u1 Z1666 1) 37),(R u124 Z3097 124),Z4085⟩,⟨(R u7 Z722 7),(R u57 Z2074 57),Z3469,(R u7 Z722 7)⟩,⟨Z922,Z2370,Z3746,Z922⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1375,(R u56 Z2766 56),Z3974⟩,⟨Z497,Z1755,(R u125 Z3187 125),Z4145⟩,⟨Z774,Z2170,Z3564,Z774⟩,⟨Z973,Z2434,Z3784,Z973⟩⟩,⟨⟨(R u100 Z185 100),(R u125 Z1493 125),(R u56 Z2813 56),Z4034⟩,⟨Z546,(R u37 Z1882 37),Z3318,Z546⟩,⟨Z811,(R u124 Z2252 124),Z3616,Z811⟩,⟨Z1076,(R u57 Z2493 57),Z3832,Z1076⟩⟩,⟨⟨(R u7 Z342 7),Z1557,(R (R u56 Z2885 56) u64 64),Z4058⟩,⟨Z598,(R u101 Z1940 101),Z3382,Z598⟩,⟨(R u26 Z882 26),Z2330,Z3691,(R u26 Z882 26)⟩,⟨(R u71 Z1165 71),(R (R Z2591 u113 113) u122 122),Z3881,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨Z35,(R u57 (R u26 Z1244 26) 57),(R u124 Z2682 124),Z3952⟩,⟨(R u26 Z459 26),(R u101 (R u65 Z1692 65) 101),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4100⟩,⟨(R u71 Z739 71),Z2126,Z3505,(R u71 Z739 71)⟩,⟨Z940,Z2374,Z3759,Z940⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1392 u123 123),Z2784,Z3983⟩,⟨Z512,(R Z1787 u36 36),Z3229,Z4152⟩,⟨Z778,Z2194,Z3570,Z778⟩,⟨(R Z995 u28 28),Z2440,Z3792,(R Z995 u28 28)⟩⟩,⟨⟨Z293,(R u30 Z1503 30),(R Z2856 u120 120),Z4043⟩,⟨(R Z570 u28 28),(R u101 Z1890 101),Z3323,(R Z570 u28 28)⟩,⟨(R u65 Z843 65),(R u100 Z2260 100),Z3620,(R u65 Z843 65)⟩,⟨(R Z1127 u94 94),Z2545,Z3854,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z362 71),Z1563,(R u57 Z2926 57),Z4064⟩,⟨Z631,(R u37 (R u7 Z1973 7) 37),Z3388,Z631⟩,⟨Z902,Z2342,Z3710,Z902⟩,⟨(R u71 Z1175 71),Z2615,Z3885,(R u71 Z1175 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u56 Z1195 56),(R (R Z2642 u113 113) u123 123),(R Z3909 u96 96)⟩,⟨(R u65 Z415 65),Z1572,(R u57 Z3011 57),(R Z4070 u96 96)⟩,⟨(R Z701 u94 94),Z2011,Z3432,(R Z701 u94 94)⟩,⟨(R Z914 u90 90),Z2359,Z3718,(R Z914 u90 90)⟩⟩,⟨⟨(R u1 Z45 1),(R u30 (R u26 Z1305 26) 30),(R Z2722 u61 61),Z3963⟩,⟨Z479,(R Z1734 u36 36),(R u125 (R u121 Z3137 121) 125),Z4132⟩,⟨(R u71 Z748 71),(R Z2142 u58 58),Z3514,(R u71 Z748 71)⟩,⟨Z952,Z2385,Z3764,Z952⟩⟩,⟨⟨Z155,(R u124 Z1440 124),Z2798,Z3997⟩,⟨Z525,(R u100 Z1848 100),(R (R Z3234 u61 61) u64 64),Z4161⟩,⟨Z788,(R Z2221 u123 123),Z3578,Z788⟩,⟨(R Z1044 u5 5),(R Z2460 u64 64),Z3811,(R Z1044 u5 5)⟩⟩,⟨⟨(R u71 Z321 71),(R u30 (R u26 Z1512 26) 30),(R u56 Z2866 56),(R Z4050 u96 96)⟩,⟨Z585,(R u37 Z1906 37),Z3333,Z585⟩,⟨Z868,(R u124 Z2268 124),Z3651,Z868⟩,⟨(R u7 Z1139 7),Z2560,Z3874,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 Z1202 56),(R u56 Z2648 56),Z3922⟩,⟨(R u26 Z443 26),(R u30 Z1608 30),(R u57 Z3015 57),(R Z4074 u96 96)⟩,⟨(R u7 Z710 7),(R u100 Z2048 100),Z3437,(R u7 Z710 7)⟩,⟨Z918,Z2367,Z3733,Z918⟩⟩,⟨⟨(R u65 Z69 65),(R Z1363 u28 28),(R u56 Z2755 56),Z3967⟩,⟨(R Z491 u90 90),(R u100 Z1752 100),(R u125 (R u121 Z3150 121) 125),Z4140⟩,⟨Z765,(R (R Z2167 u105 105) u122 122),Z3545,Z765⟩,⟨Z964,Z2394,Z3780,Z964⟩⟩,⟨⟨Z178,(R Z1473 u61 61),(R u56 Z2808 56),(R Z4002 u96 96)⟩,⟨Z540,(R u100 Z1868 100),(R u124 Z3302 124),Z540⟩,⟨Z799,Z2230,Z3613,Z799⟩,⟨Z1054,Z2475,Z3828,Z1054⟩⟩,⟨⟨(R u7 Z339 7),(R u30 (R u26 Z1518 26) 30),(R (R u56 Z2880 56) u64 64),Z4055⟩,⟨Z595,(R u101 Z1934 101),Z3351,Z595⟩,⟨(R u26 Z878 26),(R u101 Z2304 101),Z3670,(R u26 Z878 26)⟩,⟨(R u71 Z1158 71),(R Z2567 u58 58),Z3878,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1233 u96 96) u120 120),(R u124 Z2675 124),Z3943⟩,⟨(R u26 Z454 26),(R u37 (R u1 Z1672 1) 37),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4086⟩,⟨(R u7 Z725 7),(R u57 Z2076 57),Z3479,(R u7 Z725 7)⟩,⟨Z924,Z2371,Z3756,Z924⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z1389 u89 89) u123 123),(R u56 Z2767 56),Z3975⟩,⟨Z499,Z1758,(R u125 Z3192 125),Z4146⟩,⟨Z775,Z2185,Z3566,Z775⟩,⟨Z980,Z2435,Z3786,Z980⟩⟩,⟨⟨Z188,(R (R Z1494 u89 89) u94 94),(R u56 Z2815 56),(R Z4035 u96 96)⟩,⟨Z548,(R u37 Z1885 37),Z3319,Z548⟩,⟨(R u1 Z814 1),(R u124 Z2255 124),Z3617,(R u1 Z814 1)⟩,⟨Z1115,(R u57 Z2497 57),Z3833,Z1115⟩⟩,⟨⟨(R u7 Z343 7),Z1559,(R u57 Z2920 57),Z4059⟩,⟨Z599,Z1957,Z3384,Z599⟩,⟨(R u26 Z884 26),Z2335,Z3696,(R u26 Z884 26)⟩,⟨(R u71 Z1167 71),(R (R Z2592 u113 113) u122 122),Z3882,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u26 Z1245 26) 57),(R u100 Z2683 100),Z3955⟩,⟨(R u26 Z460 26),(R u101 (R u65 Z1698 65) 101),(R u124 (R Z3103 u123 123) 124),Z4102⟩,⟨(R u71 Z740 71),Z2132,Z3508,(R u71 Z740 71)⟩,⟨Z943,Z2375,Z3760,Z943⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1393 u89 89) u123 123),Z2786,(R Z3984 u96 96)⟩,⟨Z515,(R Z1788 u36 36),Z3230,Z4153⟩,⟨Z779,Z2195,Z3572,Z779⟩,⟨(R Z996 u28 28),Z2444,Z3801,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 Z304 7),(R u30 (R u26 Z1505 26) 30),(R u56 Z2860 56),Z4044⟩,⟨(R Z571 u28 28),(R u101 Z1892 101),Z3324,(R Z571 u28 28)⟩,⟨(R u65 Z849 65),(R u124 (R u100 Z2263 100) 124),Z3632,(R u65 Z849 65)⟩,⟨(R Z1128 u94 94),Z2547,Z3861,(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1566,(R u57 Z2927 57),(R Z4065 u96 96)⟩,⟨Z635,(R u37 (R u7 Z1974 7) 37),Z3390,Z635⟩,⟨Z903,Z2345,Z3712,Z903⟩,⟨Z1177,Z2616,Z3886,Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u56 Z1197 56),(R (R Z2644 u113 113) u123 123),(R Z3910 u96 96)⟩,⟨(R u65 Z424 65),Z1574,(R u57 Z3012 57),(R Z4071 u96 96)⟩,⟨(R Z702 u94 94),(R u56 Z2025 56),Z3433,(R Z702 u94 94)⟩,⟨(R Z915 u90 90),Z2361,Z3719,(R Z915 u90 90)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R u26 Z1312 26) u28 28) u58 58),(R u101 Z2729 101),Z3964⟩,⟨Z484,(R Z1735 u36 36),(R u125 (R u121 Z3138 121) 125),Z4134⟩,⟨(R u71 Z749 71),(R Z2143 u58 58),Z3515,(R u71 Z749 71)⟩,⟨Z954,Z2388,Z3775,Z954⟩⟩,⟨⟨Z158,(R (R Z1441 u90 90) u96 96),Z2799,Z3998⟩,⟨Z529,(R u100 Z1853 100),(R (R Z3235 u61 61) u64 64),Z4167⟩,⟨Z791,Z2223,Z3579,Z791⟩,⟨(R Z1046 u5 5),(R Z2461 u64 64),Z3823,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 Z330 71),(R u30 (R u26 Z1513 26) 30),(R u56 Z2869 56),Z4051⟩,⟨Z586,(R u37 Z1907 37),Z3335,Z586⟩,⟨(R u26 Z873 26),(R u124 (R u100 Z2269 100) 124),Z3663,(R u26 Z873 26)⟩,⟨(R u7 Z1146 7),(R Z2562 u58 58),Z3875,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1203,Z2651,Z3935⟩,⟨Z444,(R u30 Z1609 30),(R u124 Z3095 124),(R Z4077 u96 96)⟩,⟨(R u7 Z713 7),(R u57 Z2067 57),Z3439,(R u7 Z713 7)⟩,⟨Z919,Z2368,Z3742,Z919⟩⟩,⟨⟨(R u65 Z71 65),(R Z1364 u28 28),(R u56 Z2764 56),Z3970⟩,⟨Z493,(R u100 Z1753 100),Z3158,Z4141⟩,⟨Z768,(R (R Z2168 u105 105) u122 122),Z3547,Z768⟩,⟨Z966,Z2404,Z3782,Z966⟩⟩,⟨⟨Z181,(R u125 Z1488 125),(R u56 Z2810 56),Z4009⟩,⟨Z541,(R u100 Z1869 100),(R (R Z3314 u96 96) u120 120),Z541⟩,⟨Z802,Z2236,Z3614,Z802⟩,⟨Z1058,Z2483,Z3829,Z1058⟩⟩,⟨⟨(R u7 Z340 7),(R u30 (R u26 Z1519 26) 30),(R (R u56 Z2881 56) u64 64),Z4056⟩,⟨Z596,(R u101 Z1937 101),Z3352,Z596⟩,⟨(R u26 Z879 26),(R u101 Z2317 101),Z3689,(R u26 Z879 26)⟩,⟨(R u71 Z1161 71),(R (R Z2588 u113 113) u122 122),Z3879,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 (R u26 Z1239 26) 57),(R u100 Z2676 100),Z3944⟩,⟨Z455,(R u37 (R u1 Z1677 1) 37),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4087⟩,⟨(R u71 Z733 71),Z2117,Z3500,(R u71 Z733 71)⟩,⟨Z926,Z2372,Z3757,Z926⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1390 u89 89) u123 123),(R u56 Z2768 56),Z3978⟩,⟨Z500,Z1763,(R (R Z3210 u94 94) u122 122),Z4148⟩,⟨Z776,Z2191,Z3568,Z776⟩,⟨(R Z992 u28 28),Z2437,Z3787,(R Z992 u28 28)⟩⟩,⟨⟨Z287,(R u30 (R u26 Z1501 26) 30),Z2817,Z4041⟩,⟨(R Z567 u28 28),(R u37 (R Z1888 u5 5) 37),Z3321,(R Z567 u28 28)⟩,⟨Z833,(R u124 (R u100 Z2257 100) 124),Z3618,Z833⟩,⟨(R Z1123 u94 94),(R u57 Z2499 57),Z3835,(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z344 7),Z1560,(R u57 Z2921 57),Z4060⟩,⟨(R Z621 u5 5),(R u37 (R u7 Z1962 7) 37),Z3385,(R Z621 u5 5)⟩,⟨Z891,Z2340,Z3707,Z891⟩,⟨(R u71 Z1172 71),(R Z2593 u122 122),Z3883,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1248 57),(R u124 (R u100 Z2687 100) 124),Z3958⟩,⟨Z467,Z1712,(R u124 (R Z3104 u122 122) 124),Z4115⟩,⟨(R u71 Z742 71),(R Z2138 u58 58),Z3509,(R u71 Z742 71)⟩,⟨Z945,Z2376,Z3761,Z945⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1428,Z2788,Z3991⟩,⟨Z519,(R u100 Z1799 100),Z3231,Z4156⟩,⟨Z780,(R (R Z2217 u105 105) u123 123),Z3574,Z780⟩,⟨Z1021,Z2453,Z3803,Z1021⟩⟩,⟨⟨(R u7 Z305 7),(R u30 (R u26 Z1506 26) 30),(R u56 Z2862 56),Z4045⟩,⟨(R Z572 u28 28),(R u101 Z1901 101),Z3325,(R Z572 u28 28)⟩,⟨(R (R Z859 u89 89) u113 113),(R u124 Z2265 124),Z3635,(R (R Z859 u89 89) u113 113)⟩,⟨Z1129,Z2548,Z3866,Z1129⟩⟩,⟨⟨(R u71 Z366 71),Z1568,(R u57 Z2928 57),(R Z4066 u96 96)⟩,⟨(R Z651 u69 69),(R u101 (R u71 Z1997 71) 101),Z3424,(R Z651 u69 69)⟩,⟨Z909,Z2353,Z3713,Z909⟩,⟨Z1182,Z2618,Z3898,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z1200 56),(R Z2645 u123 123),Z3914⟩,⟨(R (R Z436 u89 89) u105 105),Z1590,(R u57 Z3013 57),(R Z4072 u96 96)⟩,⟨(R Z703 u94 94),(R u56 Z2031 56),Z3434,(R Z703 u94 94)⟩,⟨(R Z916 u90 90),Z2362,Z3722,(R Z916 u90 90)⟩⟩,⟨⟨(R u65 Z65 65),Z1341,Z2753,(R Z3965 u96 96)⟩,⟨(R Z487 u90 90),(R u100 Z1749 100),(R u125 (R u121 Z3144 121) 125),Z4135⟩,⟨Z758,(R (R Z2164 u105 105) u122 122),Z3521,Z758⟩,⟨Z958,Z2389,Z3776,Z958⟩⟩,⟨⟨(R Z163 u36 36),(R u30 Z1449 30),Z2806,Z4000⟩,⟨Z535,(R u100 Z1865 100),(R u124 Z3291 124),Z535⟩,⟨Z795,Z2224,Z3589,Z795⟩,⟨(R Z1047 u5 5),Z2464,Z3826,(R Z1047 u5 5)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u30 Z1514 30),(R u56 Z2875 56),Z4052⟩,⟨Z589,(R u37 Z1910 37),Z3337,Z589⟩,⟨(R u26 Z875 26),(R u37 Z2278 37),Z3665,(R u26 Z875 26)⟩,⟨(R u7 Z1148 7),(R Z2563 u58 58),Z3876,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1209,(R u56 Z2654 56),Z3936⟩,⟨(R u26 Z450 26),(R (R Z1631 u28 28) u64 64),(R u124 Z3096 124),(R Z4078 u96 96)⟩,⟨(R u7 Z714 7),(R u57 Z2070 57),Z3446,(R u7 Z714 7)⟩,⟨Z921,Z2369,Z3743,Z921⟩⟩,⟨⟨Z87,(R Z1365 u28 28),(R u56 Z2765 56),Z3972⟩,⟨Z496,(R u100 Z1754 100),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4142⟩,⟨Z771,(R Z2169 u122 122),Z3563,Z771⟩,⟨Z970,Z2432,Z3783,Z970⟩⟩,⟨⟨(R u100 Z182 100),(R u125 Z1489 125),(R u56 Z2811 56),Z4015⟩,⟨Z545,(R u100 Z1870 100),Z3317,Z545⟩,⟨(R Z809 u96 96),(R u100 Z2251 100),Z3615,(R Z809 u96 96)⟩,⟨(R Z1075 u69 69),(R u57 Z2490 57),Z3830,(R Z1075 u69 69)⟩⟩,⟨⟨(R u7 Z341 7),Z1553,(R (R u56 Z2884 56) u64 64),Z4057⟩,⟨Z597,(R u101 Z1939 101),Z3353,Z597⟩,⟨Z880,Z2329,Z3690,Z880⟩,⟨(R u71 Z1163 71),(R (R Z2589 u113 113) u122 122),Z3880,(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 (R u26 Z1242 26) 57),(R u124 (R u100 Z2681 100) 124),(R Z3945 u96 96)⟩,⟨(R u26 Z456 26),(R u37 (R u1 Z1678 1) 37),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4099⟩,⟨(R u71 Z736 71),Z2122,Z3501,(R u71 Z736 71)⟩,⟨Z932,Z2373,Z3758,Z932⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1391 u89 89) u123 123),Z2778,Z3982⟩,⟨Z503,Z1765,Z3211,Z4151⟩,⟨Z777,Z2193,Z3569,Z777⟩,⟨(R Z994 u28 28),Z2439,Z3789,(R Z994 u28 28)⟩⟩,⟨⟨Z290,(R u30 Z1502 30),(R Z2853 u120 120),Z4042⟩,⟨(R Z569 u28 28),(R u101 Z1889 101),Z3322,(R Z569 u28 28)⟩,⟨(R u65 Z840 65),(R u124 Z2259 124),Z3619,(R u65 Z840 65)⟩,⟨(R Z1126 u94 94),(R u57 Z2503 57),Z3837,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z361 71),Z1562,(R u57 Z2922 57),Z4063⟩,⟨Z628,(R u37 (R u7 Z1971 7) 37),Z3386,Z628⟩,⟨Z897,Z2341,Z3708,Z897⟩,⟨(R u71 Z1174 71),Z2594,Z3884,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1254 57),(R u124 Z2688 124),Z3959⟩,⟨Z473,Z1729,(R u125 (R u121 Z3132 121) 125),Z4128⟩,⟨(R u71 Z745 71),(R Z2140 u58 58),Z3510,(R u71 Z745 71)⟩,⟨Z947,Z2382,Z3762,Z947⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u124 Z1429 124),Z2796,Z3993⟩,⟨Z522,Z1817,(R (R Z3232 u61 61) u64 64),Z4157⟩,⟨Z782,(R (R Z2219 u105 105) u123 123),Z3575,Z782⟩,⟨Z1022,(R Z2456 u64 64),Z3806,Z1022⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u30 (R u26 Z1507 26) 30),(R u56 Z2863 56),Z4048⟩,⟨Z575,(R u101 (R Z1904 u69 69) 101),Z3327,Z575⟩,⟨Z864,(R u124 (R u100 Z2266 100) 124),Z3644,Z864⟩,⟨(R u7 Z1135 7),Z2551,Z3868,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1569,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4068 u96 96)⟩,⟨Z679,(R u101 (R u71 Z1999 71) 101),Z3425,Z679⟩,⟨(R Z911 u90 90),Z2354,Z3715,(R Z911 u90 90)⟩,⟨(R u56 Z1189 56),Z2619,Z3907,(R u56 Z1189 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2077240 ok2077240)
