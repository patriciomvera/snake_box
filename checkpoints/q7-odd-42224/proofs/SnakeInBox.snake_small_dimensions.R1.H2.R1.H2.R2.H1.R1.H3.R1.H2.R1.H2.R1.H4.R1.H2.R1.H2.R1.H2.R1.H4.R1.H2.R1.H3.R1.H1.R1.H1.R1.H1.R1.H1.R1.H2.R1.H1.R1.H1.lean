import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 127005875314855) (lf 1925315) (lf 15906726059)) (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (lf 7449600047) (lf 122610110882003) (lf 13577312605488510795824)) (node (node (lf 1253401) (lf 116560447045686) (lf 1253401) (lf 1253401)) (lf 855784546461073558) (lf 8265136760400524181660) (lf 3416479)) (node (node (lf 106113677910173) (lf 126457259802696) (lf 106113677910173) (lf 106113677910173)) (lf 12953452704) (lf 131407277777123) (lf 3227975))) (node (node (node (lf 2483134469) (lf 11543085063) (lf 2483134469) (lf 2483134469)) (lf 128104984289445) (lf 13758931085) (lf 68726792429613)) (node (node (lf 5436088337) (lf 15302099044) (lf 5436088337) (lf 5436088337)) (lf 35737416605737) (lf 123709622509721) (lf 15168323762)) (node (node (lf 1269787) (lf 117660227125306) (lf 1269787) (lf 1269787)) (lf 68723839311917) (lf 123710025162911) (lf 3358995)) (node (node (lf 8265006124671490523280) (lf 16643981391) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 125907840344261) (lf 66528037642343) (lf 3342673))) (node (node (node (lf 1368199) (lf 14362001415) (lf 1368199) (lf 1368199)) (lf 129205167022243) (lf 62128917192721) (lf 139104127590605)) (node (node (lf 1269907) (lf 117659019165736) (lf 1269907) (lf 1269907)) (lf 97318390276241) (lf 6241869851) (lf 16712007896)) (node (node (lf 14832378013) (lf 125357211287616) (lf 14832378013) (lf 14832378013)) (lf 140200686117051) (lf 123710025212113) (lf 3178789)) (node (node (lf 55528088969251) (lf 126458199326806) (lf 55528088969251) (lf 55528088969251)) (lf 8486466157489704943750) (lf 108807456308923179341512744) (lf 3440993))) (node (node (node (lf 7379382255801213173892) (lf 92369177608216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 792728653582860428) (lf 8855446076609906966672) (lf 110621361578709332299202606)) (node (node (lf 954848893111255172) (lf 116559775957036) (lf 954848893111255172) (lf 954848893111255172)) (lf 12550856883) (lf 68725718556749) (lf 8523604031)) (node (node (lf 10671579287) (lf 15302418532) (lf 10671579287) (lf 10671579287)) (lf 9371806279240076607646) (lf 59930430971973) (lf 3359035)) (node (node (lf 15369314469) (lf 131956831289446) (lf 15369314469) (lf 15369314469)) (lf 8560262142083443769480) (lf 128108474212521) (lf 3342703)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 6715398561535624495238) (lf 5436448837) (lf 1941613)) (node (node (lf 1302673) (lf 11544002604) (lf 1302673) (lf 1302673)) (lf 11745452199) (lf 119311441649815) (lf 132507192107185)) (node (node (lf 153933775577110) (lf 126456051843126) (lf 153933775577110) (lf 153933775577110)) (lf 1414163272302936090) (lf 1826911) (lf 3547567)) (node (node (lf 123708011454623) (lf 139651399532616) (lf 123708011454623) (lf 123708011454623)) (lf 1630403) (lf 128108608413863) (lf 3424585))) (node (node (node (lf 13221568645) (lf 12482723847) (lf 13221568645) (lf 13221568645)) (lf 1044931881915957384) (lf 8707854109071898083468) (lf 132507057873125)) (node (node (lf 14026940557) (lf 16912711804) (lf 14026940557) (lf 14026940557)) (lf 62126769446957) (lf 136904298930389) (lf 991287)) (node (node (lf 1270064576834289691) (lf 131953878499386) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 35738356244511) (lf 140202699579551) (lf 3375385)) (node (node (lf 1306066984232058915) (lf 17046683727) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 125908377182341) (lf 66527500754985) (lf 3473749))) (node (node (node (lf 22541666230281) (lf 15301640199) (lf 22541666230281) (lf 22541666230281)) (lf 59926403964965) (lf 132505178579145) (lf 9298240007368016167084)) (node (node (lf 14161240211) (lf 131952670539816) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 14832853147) (lf 208915598770268)) (node (node (lf 2214846491) (lf 138551351017536) (lf 2214846491) (lf 2214846491)) (lf 140200686117039) (lf 1013431976714764448) (lf 3309863)) (node (node (lf 55528088969221) (lf 139652339056726) (lf 55528088969221) (lf 55528088969221)) (lf 57729259970569) (lf 128108608659625) (lf 3391845))) (node (node (node (lf 95117487743109) (lf 105563317338136) (lf 95117487743109) (lf 95117487743109)) (lf 1062944631225090188) (lf 14698569875) (lf 140203907735783)) (node (node (lf 47830433718291) (lf 126455380754476) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 123709890977949) (lf 17114710238)) (node (node (lf 14966579351) (lf 16643981379) (lf 14966579351) (lf 14966579351)) (lf 35738356162593) (lf 1603338648727093284) (lf 3350935)) (node (node (lf 15369281669) (lf 136355548954736) (lf 15369281669) (lf 15369281669)) (lf 745551) (lf 136904835670185) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 26940786663433) (lf 7315628109) (lf 59930565189677)) (node (node (lf 1433735) (lf 1278019) (lf 1433735) (lf 1433735)) (lf 16040452263) (lf 999917878962176150) (lf 1085498367919587536)) (node (node (lf 10805780631) (lf 139650191573046) (lf 10805780631) (lf 10805780631)) (lf 104466155454634) (lf 53332690001951) (lf 3195149)) (node (node (lf 123705863938193) (lf 14362992726) (lf 123705863938193) (lf 123705863938193)) (lf 55530505183301) (lf 1044962122311188646) (lf 3162443))) (node (node (node (lf 13221798021) (lf 548871) (lf 13221798021) (lf 13221798021)) (lf 32438613270563) (lf 909391) (lf 130307900350637)) (node (node (lf 11879587985) (lf 102265856147496) (lf 11879587985) (lf 11879587985)) (lf 62126769446929) (lf 136904298930377) (lf 843863)) (node (node (lf 120409073885339) (lf 12885450816) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956087) (lf 1843297) (lf 3490073)) (node (node (lf 15235063971) (lf 125358553464916) (lf 15235063971) (lf 15235063971)) (lf 8412670170696942895236) (lf 62129454227497) (lf 3490139))) (node (node (node (lf 92918464454789) (lf 16107233392) (lf 92918464454789) (lf 92918464454789)) (lf 90673421238059478307651596) (lf 132505178579089) (lf 9298240007367613317292)) (node (node (lf 1745043) (lf 100067101294636) (lf 1745043) (lf 1745043)) (lf 132504104607889) (lf 999920078253867162) (lf 1711436585126035516)) (node (node (lf 4228112411) (lf 1695939) (lf 4228112411) (lf 4228112411)) (lf 140200551866551) (lf 15504023779) (lf 3457321)) (node (node (lf 125905424130211) (lf 136354475212896) (lf 125905424130211) (lf 125905424130211)) (lf 12101532530700077006856) (lf 136904835915977) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 10201194520) (lf 112711552966797) (lf 112711552966797)) (lf 3288719399) (lf 22817767509) (lf 140203773452463)) (node (node (lf 84023517546408279781031942) (lf 139649520484396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228309015) (lf 139103322218709) (lf 140203706269886)) (node (node (lf 53328528793625) (lf 17046683715) (lf 53328528793625) (lf 53328528793625)) (lf 11806208975238779502624) (lf 130307766132901) (lf 3473729)) (node (node (lf 30239321546787) (lf 139654620758136) (lf 30239321546787) (lf 30239321546787)) (lf 12175328519692063703106) (lf 9150666052578913616040) (lf 3375481)))) (node (node (node (node (lf 873787397950718084) (lf 1277959) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940888539839889416) (lf 15906513101) (lf 62129722662957)) (node (node (lf 927837191354318982) (lf 1695900) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 123709622509781) (lf 1085497268139327664)) (node (node (lf 119307817394327) (lf 109963645616186) (lf 119307817394327) (lf 119307817394327)) (lf 855786745484361882) (lf 105785658223678075989245982) (lf 3244303)) (node (node (lf 123708011454609) (lf 15302516836) (lf 123708011454609) (lf 123708011454609)) (lf 55531042086981) (lf 62129454243941) (lf 3342667))) (node (node (node (lf 319495) (lf 1105999) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 1958095) (lf 132507057823917)) (node (node (lf 1204243) (lf 109962437656616) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 8265118743802991411352) (lf 25233924200)) (node (node (lf 10805813403) (lf 13893107776) (lf 10805813403) (lf 10805813403)) (lf 96114251522628260181950494) (lf 1585320401457348640) (lf 3178785)) (node (node (lf 15235113123) (lf 138552693194836) (lf 15235113123) (lf 15235113123)) (lf 98531217821735768159698950) (lf 66528037642313) (lf 3277151))) (node (node (node (lf 92919001391241) (lf 16912539772) (lf 92919001391241) (lf 92919001391241)) (lf 130304007577771) (lf 132506252353681) (lf 62129856929839)) (node (node (lf 1745049) (lf 13087637548) (lf 1745049) (lf 1745049)) (lf 1499315) (lf 68725718605909) (lf 16980476124)) (node (node (lf 10805829787) (lf 14362894422) (lf 10805829787) (lf 10805829787)) (lf 140200551833759) (lf 15504007331) (lf 3391789)) (node (node (lf 11611218085) (lf 131956697071716) (lf 11611218085) (lf 11611218085)) (lf 8560262142083443769540) (lf 132506789388489) (lf 3309933))) (node (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (lf 4228243499) (lf 14832836821) (lf 1974385)) (node (node (lf 118209782145171) (lf 13087719478) (lf 118209782145171) (lf 118209782145171)) (lf 104465887019174) (lf 139103322218653) (lf 3227907)) (node (node (lf 53330676293657) (lf 116561655005256) (lf 53330676293657) (lf 53330676293657)) (lf 12953567408) (lf 1044961022799544484) (lf 3178821)) (node (lf 100616656707747) (lf 1925325) (lf 7449960491) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 286725) (lf 286725)) (lf 100617059360931) (lf 1925339) (lf 16040943843)) (node (node (lf 647215) (lf 138548666662936) (lf 647215) (lf 647215)) (lf 11879702695) (lf 119311441748119) (lf 13577312605488242360368)) (node (node (lf 18143619768329) (lf 117659958689846) (lf 18143619768329) (lf 18143619768329)) (lf 1531963) (lf 9298167940976811344028) (lf 3449251)) (node (node (lf 123705863954589) (lf 131954818023496) (lf 123705863954589) (lf 123705863954589)) (lf 565315) (lf 128108608643239) (lf 3342663))) (node (node (node (lf 4630814725) (lf 11543830572) (lf 4630814725) (lf 4630814725)) (lf 792726454291169416) (lf 15906611405) (lf 59930162339885)) (node (node (lf 5436219409) (lf 15436316774) (lf 5436219409) (lf 5436219409)) (lf 26941055115281) (lf 136903762043081) (lf 1040505)) (node (node (lf 50029859659795) (lf 123157785346106) (lf 50029859659795) (lf 50029859659795)) (lf 1564735) (lf 140202833862815) (lf 3391763)) (node (node (lf 1335331) (lf 16644694136) (lf 1335331) (lf 1335331)) (lf 112713432342661) (lf 62129454243913) (lf 3375445))) (node (node (node (lf 1630343) (lf 14362402902) (lf 1630343) (lf 1630343)) (lf 1053937981860438178) (lf 101553310987325458780586000) (lf 139104127590573)) (node (node (lf 1728659) (lf 123156577386536) (lf 1728659) (lf 1728659)) (lf 132503030833321) (lf 1558297154291458074) (lf 16712007896)) (node (node (lf 14832345229) (lf 126456722931776) (lf 14832345229) (lf 14832345229)) (lf 106115691372719) (lf 123709890961569) (lf 3227941)) (node (node (lf 55528357404707) (lf 131955757547606) (lf 55528357404707) (lf 55528357404707)) (lf 1646665) (lf 132506789404901) (lf 3473761))) (node (node (node (lf 7379454317793297612932) (lf 94568200896536) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1062946280693907620) (lf 14430150867) (lf 110621361574202983892762670)) (node (node (lf 1237015) (lf 117659287601196) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 12839366271999406669900) (lf 69826438225983)) (node (node (lf 12819095707) (lf 15436636262) (lf 12819095707) (lf 12819095707)) (lf 1581121) (lf 59930162274341) (lf 3211583)) (node (node (lf 125905424130181) (lf 136354877866086) (lf 125905424130181) (lf 125905424130181)) (lf 8560262142083443753096) (lf 136905372803273) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (lf 8486285992611741450374) (lf 6241787981) (lf 62129722712165)) (node (node (lf 1433745) (lf 12215091254) (lf 1433745) (lf 1433745)) (lf 12819226795) (lf 122609976631447) (lf 132507192074417)) (node (node (lf 153933305790472) (lf 131953610063926) (lf 153933305790472) (lf 153933305790472)) (lf 1414164371814563866) (lf 53332690034775) (lf 3178761)) (node (node (lf 106113677893785) (lf 14227767375) (lf 106113677893785) (lf 106113677893785)) (lf 1728707) (lf 131407143297191) (lf 3457353))) (node (node (node (lf 1155205) (lf 12483354682) (lf 1155205) (lf 1155205)) (lf 1044931881915941000) (lf 663631) (lf 139104396091627)) (node (node (lf 10805715081) (lf 17046929534) (lf 10805715081) (lf 10805715081)) (lf 35737416572945) (lf 136903762026697) (lf 1040487)) (node (node (lf 102815008792731) (lf 136351925076026) (lf 102815008792731) (lf 102815008792731)) (lf 69823350956091) (lf 8265145767599913156766) (lf 3408153)) (node (node (lf 11208532131) (lf 17047347326) (lf 11208532131) (lf 11208532131)) (lf 8412670172896167502018) (lf 57731273269289) (lf 3490133))) (node (node (node (lf 40133852274697) (lf 15301927012) (lf 40133852274697) (lf 40133852274697)) (lf 59926672416805) (lf 114912724066449) (lf 8855504637150434525356)) (node (node (lf 10537345171) (lf 136350717116456) (lf 10537345171) (lf 10537345171)) (lf 106114751733905) (lf 14967070931) (lf 208915598770236)) (node (node (lf 2214846487) (lf 139650862661696) (lf 2214846487) (lf 2214846487)) (lf 140200686117023) (lf 1013431976714698912) (lf 3326247)) (node (node (lf 10773348923200854310916) (lf 125359358771296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12101532530700077023300) (lf 136905372803303) (lf 3424613))) (node (node (node (lf 95118293082253) (lf 10201096216) (lf 95118293082253) (lf 95118293082253)) (lf 1062946280693858444) (lf 8043744303020015894674) (lf 132507192058031)) (node (node (lf 30238650343447) (lf 131952938975276) (lf 30238650343447) (lf 30238650343447)) (lf 1458340) (lf 139103053766869) (lf 17114710206)) (node (node (lf 14966841503) (lf 16644595832) (lf 14966841503) (lf 14966841503)) (lf 11806208975238779502624) (lf 13134568226422339960868) (lf 3375425)) (node (node (lf 8412490009117514285188) (lf 138554572243056) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 876623) (lf 9150666052579048063176) (lf 3506545)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (lf 26940786647049) (lf 7315496973) (lf 68726792478765)) (node (node (lf 1433759) (lf 1597596) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 972895731106496662) (lf 1085498367919587504)) (node (node (lf 10268893321) (lf 105565599039546) (lf 10268893321) (lf 10268893321)) (lf 104466155454618) (lf 69825498701855) (lf 3326221)) (node (node (lf 123708011454621) (lf 15033172047) (lf 123708011454621) (lf 123708011454621)) (lf 55531042054213) (lf 1071984270166769830) (lf 3195211))) (node (node (node (lf 1105927) (lf 1597447) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 1712335) (lf 139104127639725)) (node (node (lf 14027071633) (lf 105564391079976) (lf 14027071633) (lf 14027071633)) (lf 97318524526761) (lf 123709622395033) (lf 843831)) (node (node (lf 120409073868947) (lf 13087801408) (lf 120409073868947) (lf 120409073868947)) (lf 69823350956079) (lf 53332689952801) (lf 3522841)) (node (node (lf 11476983971) (lf 126458065109076) (lf 11476983971) (lf 11476983971)) (lf 8412670172895966150788) (lf 66527500738633) (lf 3277149))) (node (node (node (lf 110510650499205) (lf 16643981319) (lf 110510650499205) (lf 110510650499205)) (lf 90673421238057828838834188) (lf 132506252353737) (lf 1957999)) (node (node (lf 10537345157) (lf 102266124582956) (lf 10537345157) (lf 10537345157)) (lf 7084346957107568115856) (lf 1810525) (lf 16980476124)) (node (node (lf 4228112407) (lf 14227767363) (lf 4228112407) (lf 4228112407)) (lf 140200551866543) (lf 15772459235) (lf 3506473)) (node (node (lf 11611185315) (lf 138553498501216) (lf 11611185315) (lf 11611185315)) (lf 119310502125765) (lf 136904835915945) (lf 3309929))) (node (node (node (lf 918820095555379332) (lf 13892780056) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228259887) (lf 22817710148) (lf 8855513644349823500462)) (node (node (lf 100615582834835) (lf 102266795671606) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036613654) (lf 123709890928797) (lf 3162371)) (node (node (lf 53330676293663) (lf 17047249022) (lf 53330676293663) (lf 53330676293663)) (lf 1441187619047604256) (lf 130307497435301) (lf 3506497)) (node (node (lf 56628540153895) (lf 139654889193596) (lf 56628540153895) (lf 56628540153895)) (lf 1695949) (lf 1925227) (lf 3408249)))) (node (node (node (node (lf 872488965) (lf 1278087) (lf 872488965) (lf 872488965)) (lf 10920940892388331929608) (lf 14027432077) (lf 68727060930637)) (node (node (lf 1187857) (lf 14228357204) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 136903762043093) (lf 1859795)) (node (node (lf 10805780617) (lf 12482895930) (lf 10805780617) (lf 10805780617)) (lf 35738222026797) (lf 123710025195735) (lf 3260687)) (node (node (lf 8264866511433774596240) (lf 15436734566) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042021381) (lf 66527500755045) (lf 3178833))) (node (node (node (lf 581639) (lf 1695879) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 1712209) (lf 139104396091597)) (node (node (lf 1812127763) (lf 11274936360) (lf 1812127763) (lf 1812127763)) (lf 132503030849705) (lf 9150562459341049888920) (lf 16712007896)) (node (node (lf 10537361549) (lf 116561118134336) (lf 10537361549) (lf 10537361549)) (lf 106115691405495) (lf 1585320401457250336) (lf 3211553)) (node (node (lf 8338730055520019054755) (lf 139652204838996) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 127008023060679) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 110511187435657) (lf 17046683655) (lf 110511187435657) (lf 110511187435657)) (lf 130303739125901) (lf 8855446076609906966728) (lf 69826572574823)) (node (node (lf 1286277) (lf 109962706092076) (lf 1286277) (lf 1286277)) (lf 1532083) (lf 53332555767885) (lf 16980476124)) (node (node (lf 10805829783) (lf 15033172035) (lf 10805829783) (lf 10805829783)) (lf 7084410014100092207262) (lf 15772442787) (lf 3457325)) (node (node (lf 95119098552453) (lf 136354743648356) (lf 95119098552453) (lf 95119098552453)) (lf 7969930299079227113608) (lf 132506789388457) (lf 3211631))) (node (node (node (lf 385041) (lf 125354526933016) (lf 385041) (lf 385041)) (lf 7449468971) (lf 990910679573217476) (lf 62129722695729)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 104465887019158) (lf 139103053717709) (lf 3252619)) (node (node (lf 53330676293649) (lf 117661166649416) (lf 53330676293649) (lf 53330676293649)) (lf 12953567392) (lf 1062975421309026468) (lf 3195205)) (node (lf 127004935774371) (lf 1794255) (lf 1630363545496281130) (lf 3506553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875298467) (lf 1053962173398220994) (lf 16040943787)) (node (node (lf 9961593105864873607174) (lf 139648178307096) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 122610110881991) (lf 13577312604388730732592)) (node (node (lf 1261025489527685128) (lf 123157516910646) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1414164371881812010) (lf 9298154428528259072156) (lf 3482023)) (node (node (lf 106113677910169) (lf 136352864600136) (lf 106113677910169) (lf 106113677910169)) (lf 581699) (lf 131407277777095) (lf 3375433))) (node (node (node (lf 1122437) (lf 12214255623) (lf 1122437) (lf 1122437)) (lf 1044931881915957412) (lf 14832738445) (lf 68726792233005)) (node (node (lf 10805715085) (lf 16107405424) (lf 10805715085) (lf 10805715085)) (lf 62125695672361) (lf 119311441666201) (lf 991335)) (node (node (lf 50031738707987) (lf 125356808634426) (lf 50031738707987) (lf 50031738707987)) (lf 35738356244535) (lf 140202699612375) (lf 3211543)) (node (node (lf 2617548835) (lf 16912449615) (lf 2617548835) (lf 2617548835)) (lf 125907571875973) (lf 62129454243881) (lf 3391829))) (node (node (node (lf 1122313) (lf 15033171975) (lf 1122313) (lf 1122313)) (lf 1053944579064422562) (lf 101553901283135817486237712) (lf 130307497500845)) (node (node (lf 10403111059) (lf 125355600674856) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 14967087323) (lf 2072701)) (node (node (lf 990879889489084556) (lf 131954281152576) (lf 990879889489084556) (lf 990879889489084556)) (lf 106115691372703) (lf 1013431976714764496) (lf 3211559)) (node (node (lf 24741763391493) (lf 136353804124246) (lf 24741763391493) (lf 24741763391493)) (lf 57729796874309) (lf 136904835916005) (lf 3490145))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (lf 8707655931444491223180) (lf 14698602707) (lf 132507192090855)) (node (node (lf 17044108140563) (lf 123156845821996) (lf 17044108140563) (lf 17044108140563)) (lf 12282388627) (lf 123709890978005) (lf 1720444884026638398)) (node (node (lf 14966579355) (lf 16107044931) (lf 14966579355) (lf 14966579355)) (lf 35738356260913) (lf 1603340847951945796) (lf 3277119)) (node (node (lf 11611185285) (lf 138553901154406) (lf 11611185285) (lf 11611185285)) (lf 647245) (lf 136905372803241) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (lf 8486322024707295297670) (lf 6241755205) (lf 68727060930667)) (node (node (lf 1695889) (lf 12483526714) (lf 1695889) (lf 1695889)) (lf 16040452267) (lf 122609976533143) (lf 132507057856689)) (node (node (lf 1261025489527685128) (lf 136351656640566) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015911211163) (lf 69825498701915) (lf 3211529)) (node (node (lf 123705863938201) (lf 14228774996) (lf 123705863938201) (lf 123705863938201)) (lf 1859779) (lf 1071984270166999238) (lf 3490121))) (node (node (node (lf 1351813) (lf 12885426183) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 647239) (lf 132507057873069)) (node (node (lf 11879456905) (lf 94569274638376) (lf 11879456905) (lf 11879456905)) (lf 62126769446953) (lf 119311307448473) (lf 1040471)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 35738356211759) (lf 9371954918371161129118) (lf 3424537)) (node (node (lf 11476967587) (lf 117661971955796) (lf 11476967587) (lf 11476967587)) (lf 7822338331541218279556) (lf 66528037642341) (lf 3539285))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 40134926082057) (lf 40134926082057)) (lf 90671650296583557193433100) (lf 132506252353741) (lf 9298240007368015970476)) (node (node (lf 1253523) (lf 138549740404776) (lf 1253523) (lf 1253523)) (lf 132504104607913) (lf 14967070875) (lf 208915598639164)) (node (node (lf 4228128799) (lf 13423370312) (lf 4228128799) (lf 4228128799)) (lf 105015911309487) (lf 1013431976446263456) (lf 3408169)) (node (node (lf 95119098552483) (lf 126458870415456) (lf 95119098552483) (lf 95119098552483)) (lf 12101532526851584983048) (lf 132506789404873) (lf 3457381))) (node (node (node (lf 112710479126669) (lf 13087473688) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 1744981) (lf 140203907735727)) (node (node (lf 47830836387863) (lf 136350985551916) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 121510733455517) (lf 17114579134)) (node (node (lf 1318945) (lf 16912449603) (lf 1318945) (lf 1318945)) (lf 1441187619047702576) (lf 130307766132963) (lf 3408193)) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 876611) (lf 8855486620552901755048) (lf 3539313)))) (node (node (node (node (lf 1597587) (lf 10200743943) (lf 1597587) (lf 1597587)) (lf 10920688686960707141640) (lf 14027432133) (lf 68727060930661)) (node (node (lf 1695903) (lf 13423050824) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 999917878962077846) (lf 1085498367919390896)) (node (node (lf 14563877015) (lf 12482797626) (lf 14563877015) (lf 14563877015)) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3162383)) (node (node (lf 106113677861009) (lf 15034081376) (lf 106113677861009) (lf 106113677861009)) (lf 46734143692805) (lf 1071983720075411622) (lf 3244363))) (node (node (node (lf 73735) (lf 1597575) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 1695943) (lf 139104396091621)) (node (node (lf 14027202705) (lf 11274838056) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 136904298930329) (lf 712759)) (node (node (lf 981871590655615122) (lf 109964048269376) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823350956063) (lf 53332555735073) (lf 3195163)) (node (node (lf 12013854883) (lf 131955623329876) (lf 12013854883) (lf 12013854883)) (lf 1630279) (lf 66527500738601) (lf 3211615))) (node (node (node (lf 92919001325701) (lf 16644104312) (lf 92919001325701) (lf 92919001325701)) (lf 90673421238059478307602444) (lf 123709085524113) (lf 62129856929895)) (node (node (lf 1286297) (lf 105564659515436) (lf 1286297) (lf 1286297)) (lf 8855234388183685070992) (lf 53332555817045) (lf 2072812)) (node (node (lf 6375596055) (lf 14228676692) (lf 6375596055) (lf 6375596055)) (lf 140200551866527) (lf 15369789603) (lf 3522857)) (node (node (lf 125905692565667) (lf 139653010145376) (lf 125905692565667) (lf 125905692565667)) (lf 119311039013063) (lf 128108608430249) (lf 3359083))) (node (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 186923151433796) (lf 9372026984762365821102)) (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 139103322218701) (lf 3187075)) (node (node (lf 35736342700049) (lf 13422420040) (lf 35736342700049) (lf 35736342700049)) (lf 1441187618913386528) (lf 1062977070778040516) (lf 3522881)) (node (lf 88859811120685952419553286) (lf 1679555) (lf 7449976939) (lf 3424633)))) (node (node (node (node (lf 2483101701) (lf 11274616839) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331913224) (lf 14832738501) (lf 68727060930605)) (node (node (lf 1140957193) (lf 14362574934) (lf 1140957193) (lf 1140957193)) (lf 62125695688745) (lf 123709622509769) (lf 1859763)) (node (node (lf 14563942553) (lf 13893058618) (lf 14563942553) (lf 14563942553)) (lf 68723839311931) (lf 140202833862875) (lf 3293455)) (node (node (lf 8265006124671624773784) (lf 16107044943) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 97926090784102505085681668) (lf 57731273498697) (lf 3211601))) (node (node (node (lf 1122439) (lf 14227767303) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 62128917192781) (lf 139104396091565)) (node (node (lf 150634838016019) (lf 13892911144) (lf 150634838016019) (lf 150634838016019)) (lf 132504104607919) (lf 1794139) (lf 2040040)) (node (node (lf 14832345243) (lf 117660629778496) (lf 14832345243) (lf 14832345243)) (lf 106115691405487) (lf 1585320401323032608) (lf 3326241)) (node (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 7896134315035445444742) (lf 62129453998121) (lf 3375457))) (node (node (node (lf 110512261177481) (lf 17046757502) (lf 110512261177481) (lf 110512261177481)) (lf 130304007577765) (lf 8265082710607389065360) (lf 62129856897071)) (node (node (lf 1745053) (lf 11543371820) (lf 1745053) (lf 1745053)) (lf 1466531) (lf 68725987057749) (lf 2089087)) (node (node (lf 12819112095) (lf 15033983072) (lf 12819112095) (lf 12819112095)) (lf 9371810785588751483038) (lf 8634112179769926238370) (lf 3522861)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 8560226109437932765320) (lf 136904835899593) (lf 3285391))) (node (node (node (lf 647185) (lf 126454038577176) (lf 647185) (lf 647185)) (lf 4228243495) (lf 1761367) (lf 13577312605488510992464)) (node (node (lf 6715326495144419672198) (lf 12214460470) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 100617260679318) (lf 139103053717661) (lf 3326211)) (node (node (lf 10625756950164884619280) (lf 123158724870216) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 106115624206496) (lf 1062977070777794724) (lf 3227973)) (node (lf 100617059377319) (lf 1925327) (lf 16040960235) (lf 3539321))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 127005875364007) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 1187975) (lf 11275567144) (lf 1187975) (lf 1187975)) (lf 16040468655) (lf 122610110881943) (lf 132507192107241)) (node (node (lf 1261025489527685128) (lf 125356540198966) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1414164371881811994) (lf 9298167940976408625308) (lf 3514795)) (node (node (lf 123705863954585) (lf 138551887888456) (lf 123705863954585) (lf 123705863954585)) (lf 1614019) (lf 131407277777063) (lf 3408201))) (node (node (node (lf 11074084997) (lf 12214919222) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 15906480269) (lf 110016382146554406048989228)) (node (node (lf 11879456909) (lf 16644276344) (lf 11879456909) (lf 11879456909)) (lf 35737416605713) (lf 136903762043033) (lf 991319)) (node (node (lf 1270064574955216914) (lf 126456320278586) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 35738356244527) (lf 140202699612319) (lf 3277079)) (node (node (lf 2885984291) (lf 16913129596) (lf 2885984291) (lf 2885984291)) (lf 125908377247941) (lf 66527500755017) (lf 3424597))) (node (node (node (lf 22541666164741) (lf 15033491552) (lf 22541666164741) (lf 22541666164741)) (lf 1417261) (lf 101553901350691461298487312) (lf 139104127393965)) (node (node (lf 12013723795) (lf 126455112319016) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 14832853203) (lf 68726792364093)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 140200686117047) (lf 8302034753247350751392) (lf 3227943)) (node (node (lf 55528357437477) (lf 138552827412566) (lf 55528357437477) (lf 55528357437477)) (lf 44535120437257) (lf 128108608659657) (lf 3514795))) (node (node (node (lf 1207006482650996740) (lf 102264782405656) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1062946280693907596) (lf 14430134419) (lf 140203907735787)) (node (node (lf 30238247673875) (lf 125355869110316) (lf 30238247673875) (lf 30238247673875)) (lf 12550824099) (lf 139103322218715) (lf 140203773386943)) (node (node (lf 12819095703) (lf 16107724912) (lf 12819095703) (lf 12819095703)) (lf 35738356260897) (lf 1603340847951945764) (lf 3326271)) (node (node (lf 15369347237) (lf 139653412798566) (lf 15369347237) (lf 15369347237)) (lf 745549) (lf 132506789159081) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 1384489) (lf 5167947789) (lf 68726792478821)) (node (node (lf 1302663) (lf 12886179904) (lf 1302663) (lf 1302663)) (lf 12819226791) (lf 999917878962176198) (lf 132507057660081)) (node (node (lf 153933775577096) (lf 138550679928886) (lf 153933775577096) (lf 153933775577096)) (lf 855786745484361882) (lf 69825498701911) (lf 3178765)) (node (node (lf 106113677893777) (lf 14362001487) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 1071984270166999206) (lf 3539273))) (node (node (node (lf 1613957) (lf 12886007872) (lf 1613957) (lf 1613957)) (lf 32438747504683) (lf 778319) (lf 139104127639781)) (node (node (lf 14026940553) (lf 100066832859176) (lf 14026940553) (lf 14026940553)) (lf 62125695639569) (lf 136903762026649) (lf 1040439)) (node (node (lf 120407060603027) (lf 139650460008506) (lf 120407060603027) (lf 120407060603027)) (lf 35738356211743) (lf 9371950412022486253726) (lf 3473689)) (node (node (lf 12013838499) (lf 123159530176596) (lf 12013838499) (lf 12013838499)) (lf 8412634141899923931268) (lf 62129454227529) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 16107044871) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 90673421238059478307651620) (lf 123709085556881) (lf 9298226494919463764140)) (node (node (lf 1286291) (lf 139649252048936) (lf 1286291) (lf 1286291)) (lf 132503030800529) (lf 14698569883) (lf 1711436585126035516)) (node (node (lf 2080595991) (lf 1597519) (lf 2080595991) (lf 2080595991)) (lf 105015911309471) (lf 1013430876934635680) (lf 3424553)) (node (node (lf 11342749859) (lf 131956428636256) (lf 11342749859) (lf 11342749859)) (lf 12101532530700077023240) (lf 132506789404841) (lf 3506533))) (node (node (node (lf 95118293049477) (lf 109961363914776) (lf 95118293049477) (lf 95118293049477)) (lf 3288719403) (lf 186923151433796) (lf 140203773485287)) (node (node (lf 47832447000599) (lf 138550008840236) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 139103053766813) (lf 140203706269886)) (node (node (lf 35736342749209) (lf 16913031292) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047702560) (lf 128108474425509) (lf 3440961)) (node (node (lf 25841275035683) (lf 138555109113976) (lf 25841275035683) (lf 25841275035683)) (lf 876635) (lf 9150634525732254580904) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 10201653272) (lf 1597603) (lf 1597603)) (lf 10920940892388331929636) (lf 14832771277) (lf 62129722662989)) (node (node (lf 1695919) (lf 1278031) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 999917328870719638) (lf 1085498367650955440)) (node (node (lf 88520954929289) (lf 13087752250) (lf 88520954929289) (lf 88520954929289)) (lf 102816283967642) (lf 105785658228184424395685918) (lf 3211535)) (node (node (lf 123705863905425) (lf 15301640271) (lf 123705863905425) (lf 123705863905425)) (lf 55530236715013) (lf 1908841) (lf 3293515))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 1827023) (lf 132507057823949)) (node (node (lf 7674638256168252833928) (lf 13087604776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030849709) (lf 136903761928345) (lf 2039929)) (node (node (lf 981886983952621714) (lf 12885549120) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216672815) (lf 1585320401457348688) (lf 3326235)) (node (node (lf 15235080355) (lf 136353669906516) (lf 15235080355) (lf 15235080355)) (lf 56630687899719) (lf 57731139051561) (lf 3244383))) (node (node (node (lf 110512261111941) (lf 16912449543) (lf 110512261111941) (lf 110512261111941)) (lf 97318390292645) (lf 132505178546321) (lf 69826572574827)) (node (node (lf 1253509) (lf 11543273516) (lf 1253509) (lf 1253509)) (lf 8855301943827497287824) (lf 68725987057755) (lf 2072796)) (node (node (lf 6375858207) (lf 14362001475) (lf 6375858207) (lf 6375858207)) (lf 140200551833775) (lf 15772475619) (lf 3375405)) (node (node (lf 15369281699) (lf 126459138850916) (lf 15369281699) (lf 15369281699)) (lf 128107668906183) (lf 136905372803301) (lf 3457387))) (node (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154468903) (lf 14564368595) (lf 9372022478413690945710)) (node (node (lf 118209782161559) (lf 12214362166) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 123709890863261) (lf 3195139)) (node (node (lf 53328528744465) (lf 13893173320) (lf 53328528744465) (lf 53328528744465)) (lf 106115624206496) (lf 1062977070778040484) (lf 3547567)) (node (lf 88859811120685952352403462) (lf 1794253) (lf 7315742763) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 11275395112) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 15906480325) (lf 68726792429645)) (node (node (lf 2214731785) (lf 15033663584) (lf 2214731785) (lf 2214731785)) (lf 62126769446959) (lf 136904298930391) (lf 1728691)) (node (node (lf 972865490711134344) (lf 116560715481146) (lf 972865490711134344) (lf 972865490711134344)) (lf 68723570860077) (lf 140202833862871) (lf 3326223)) (node (node (lf 8265006124671624741008) (lf 16107823216) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 97926681079912863791333380) (lf 57731273498665) (lf 3244369))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 62128917192777) (lf 132507057627309)) (node (node (lf 1237139) (lf 116559507521576) (lf 1237139) (lf 1237139)) (lf 106114751766697) (lf 6376104027) (lf 2040024)) (node (node (lf 10805813389) (lf 123158187999296) (lf 10805813389) (lf 10805813389)) (lf 106115691405471) (lf 123710025212121) (lf 3359011)) (node (node (lf 24741763391523) (lf 125358687682646) (lf 24741763391523) (lf 24741763391523)) (lf 8486430125394151096454) (lf 66527500509225) (lf 3408225))) (node (node (node (lf 110512261243017) (lf 10470227992) (lf 110512261243017) (lf 110512261243017)) (lf 130303739076749) (lf 8855378520966094717072) (lf 69826572574767)) (node (node (lf 1745029) (lf 13892943916) (lf 1745029) (lf 1745029)) (lf 1466515) (lf 68725987057741) (lf 8523735103)) (node (node (lf 14966595743) (lf 15301640259) (lf 14966595743) (lf 14966595743)) (lf 9371810785588483047582) (lf 1876069) (lf 3359031)) (node (node (lf 11342749829) (lf 139653278580836) (lf 11342749829) (lf 11342749829)) (lf 8560262138234951729288) (lf 136904835899561) (lf 3309935))) (node (node (node (lf 253959) (lf 131951596797976) (lf 253959) (lf 253959)) (lf 7449468967) (lf 1540282755446259734) (lf 13577312605488510992432)) (node (node (lf 7895918115861830975622) (lf 13893025846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 139103053652125) (lf 3350935)) (node (node (lf 10625756967207516225552) (lf 125357748158536) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 106115624206496) (lf 1892455) (lf 3342661)) (node (lf 127005338443943) (lf 1794243) (lf 15906726115) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43c384c7090e652e7e1548aac8e2f1c5c0424b9d81ba22aa5cdc165026d2cd62e886ba956301c4134475195621d42380c70116692e662228b97810a1e6c3ff8714972b080417c4aad955a1ae25c9c6a71391287650e821c8e9f1fdc3a74b9183c20baa5c7ca430af52e362e185768e632ab457e470783da1cc410d87070ea52e2e4f889ed1446233a5c4c21d06e6287650e874e970f10fc0bc83d106e62e1650e8788970710fc29e47c98e021f225c0c0f905f91e563ca83f096ff1fcc35c47c98f9215a25bec88516f703544554b798d6227225bbc2ad009a08740878a478ea21fa439747a5948e1e925baca910e992dce0de82ea96e30e4c2b4470593fa1ea438287cd0ad12dbe3e687050f5211ca5b6c0f709252dae2cb856696d30e4c2d7856a96cf05e40844b658c32159a5b1c39308e52d8607b82fa96bf129c35f4b5d871e11d25adc4b115012d66026810e96af17242bb4117822e088a5aac1f905f12d4e354891096a3071410e4b4f86360db25a6c6a513cd2d2e038826a96930a240d98244968b013435c8b4502152d1e35c8109168b1fec5a1c7c70e610e961d2857896830bf417c80e3064604241b58b21943a1cb20f1cb2103c6089c2bb8579083e00a41d64b3f8b7a10fc1e74b3d81ee0bf259dc5510776171c2c841a18ba2068259cc3250d962cde517836c966b1f242b34b338b3e07cc10b4b3183e616ac10c4b2f8bae1af2596c17914ce1b2a3d7c8130f5d2cae06084c902692ca616d82ea8ecb021419c871b0fba1d92593ca0b0d952c960f182269647057c05880989643078c1d48578963f19a42c686e90a3e0ef258ec51b08ca123a58dc0f501312c660b6836e962f0aec04c4b158c52154c2ba4b13962a2c4c4524b158d72165c2d685bb0b4216e44508887114622542a886a70d52227444583bb04021642589c6b9162622542cb86a30d4a1a9c35488ab114622744458669077616342c98551040222842da888696271ae42cb85bf0b66169c44388a11146154435186a91156222c588c6690402163a587c2d1057a0262586c45701311e46058828701311bd637a879107e12c2e07b8aae96130ac42208684960f0f042ea83bc960b0c4c26686f0960717f433a8293051a0c420d0c3bb155e1a6c2c8419d833a02240d04b0182ca13342964aff8d46277a57ec5bf0d712bee40487a78fee1e9a57ccaeb013204ac1a7831295d708dc5754af78cb619f257ac3bb092d2bce43a8af181ba217a577c5550aed2bb654986848f271e4c1f84aeb869a0c42574c31b12592b9e4e9832111c92b961ba876d15c71c043d2847295c30d4c1aa809895bf147c3764add84720c5a550c33d15412b6e1a882fa95b317a45664ad7910e03544304ad58bc61aea569c37b15a30d241a58098959f08e41314acd896e1b0a565c5510ae92b260f38ac78c8615da562c6a50d4e231c1dd88c09587074c1754ac18aa215e255fc6350aed2af63048abb89a61b4a55cc35905f52ade35286a710fa0eec43b4ab58cda0262559c6690dd52ac638287f8955f0eec2494aad943e0dd2555c6210d951d6e12a875b0d952aa63f4880a954f07e417182fc954b0d1c3754aa3870e0e241ef4aa1867e026254fc7cd0fd21ea254ec1fd15370d0c17f4a99850a057404c475b90161fa43ad4a0994121f2254bc2b901312a56342856b15271f8c548c8070f912a3e0e782ea951b0b741754a8b8c7a1b52544c3e107be10541d947038a7a1c0c3e04a87943e0dca39ac8010e691d66403875894bf297c3d24a85857e07641114a3394661f22541c6430da92a062ee86c094ff0764473495592aa0062256c4b7095a26da53ec83f131a0262501c94d106e280a3e5c7f70f9529ee48b882b003129e625b84a5138929de2f081e1044d29d62e286ba94e7059409a465d89361afa32ac65d0caa29c604283f10e2e20043c94a6f85f20bf40b380fe94db175c35d4a6b89fa1b5a534c5c50d79299e517837494cb14e4531c7730f8b1f1c3e24a618a7220164028a5f900e1efa52ec4630925296e51687e29023204c4084a5985b20bea52bc7f70fe929562a885c90b1d294e0b080c501f9294616c820105f216442c98557052619d2527c6090da929360bc8372949713dc27484049493118c2474a47900e1caa3c1c085009e1c543ff870a8e3f1e0c37fc0850dfe1c7a522c18903320262521c38f08e5290631c81e70aed28fe50b8470947b129c4bd4a3b82f20dba3d5c7070f5528e651188b8946f09ac13381ad048928c60bc8a30946b28bc1b74a33900e1db2518c36f0d9a28be3b68a2d900e2012515c6b112f528a625786be8bb707842ed4a2788b2152a3afc8130ebd176e2ed82cf045602bc34c4a258012004c0f54a238bca1af2510c36f143f1fd450ec7f70edd1bee00280850dee200438b46f9800a1bec37c4a1b8fd21f3250cc465092d1dd63848774942f1db450ac8070f49284e2698470942300141f886f90fde1e52507c7010f4a11c2282c4030a09283622c82cf0d2d1bf600286ff0df9282e4028a09900e1fca2f7c26b03b2079c2f74a0783b20baa186c30d04cd28160c881830131280e0e781df003128062e78201045127fe48c8925123e27f61c9846e8803100400c49fb9212168448549f993f2275c2d089d893f316b42cd89e093ef241c2d6890a93eb0c6c19282a906d9) (ReplayFast.packedGroup 6 0x29c2613c5b7184d313e35a8990989b051406781369897172c35e4c4982f22d62623c015002e1ec2622c76f0e5a2d62621c3bb0b1a1a6c2474c41809a16f41568b6916ea08725a7c2a1169d30fe00b801514f530f600b80150fad30ee35d86d713ca17444c34b3f809a2cfa41ac017106930e636b88a8986f1ad444e4c35802e00543ff4c0f838e159a5dbc1c716652d961528684968b1a14583c74f0fc91c7e216871f070925ce0e38b6492df0aa4342496b9112259e18d888c92c717142a889618af215dc20f83ac92bb01341ba89599642043a4aac5cb0d75254604482d4929f071c10e494d845e0c12499c66f0b1923e64e585b51185236614f860d14e122de2a986a091270ba417383fe90db0b841a883109077231430a88c890730b9c18b413382660ffa41ac015103520ce2df8b448033214400c4813908e204a403c859100d200640b88008fff21543ff47f7904e1fda3f7c82f0fdd206e41f89548fd3210c3f447e7909a1f9a3ebc81b0fad1f5642587d48f8f21743e347bb903e1eea3d8c8230f611e5e41b87968f2710d45834405907610123c6c8390f191da601987688713010c1c443c1886a0f021dec43507790efe21a83be877320ec3c94385885a0e141dc4405906a101200bc017080900360068404802b0054202401992ce0062409c95d0031201e4b78018900321b400c47ff92d600623fbc8f900311fbe49980188fd3256400c47e792c600623ebc89300311f564b080188f8f25cc00c47bb916e00623d8c8d900311e5e4a680188f27254400c478d929e00623b4c83300310ffe1ff801887130e2400c438b871600621fac3f500310e1e1c38018871b0e3400c47678ed21d9a3a5c7690e951cf63b4873c8e6f1da439b47138ed21c4a1f8c7bb07e102163dd80848e8f1fbc3a347438fde1d0a3c0c7ef0f011dee4008792800b2004002477790021dea388c8010e211c563ff87148eab1ddc3aa475d8eee1d723c4c7f70f111c76403871c89871f1c261478b8f8e1e32390c7e90e411cfe3f487e68e471fa43c545fb902617ea0d4c813035102f640980bc8bf71f542fd47218fae17ea261c7b109850fc63cb83f083531cfc0d440bd8e4202f238ec7230179021638e80848e2b1c5404247198e320212525ca4b181d2dde01b8bb6960716f45bb41e3801a078a57cc2e115f11c0e2dc8702954710e45814a8995462a223c1c0350f0530ce17082fa94970b1c5254917923a245a0d0c4a303412c1e1c48b0695d70b845754a7780be29da330c4310cc107de01c81f683eb00e40fa4445885611121cfc383073d198e21886628a3310bc28c4515885e14521cec3830739013e01a804e877300ec1dc44438856110a223c42b088d145e217851681e300dc0784677887219da618c3510de11e4621c8790964710dc5914ac385ba2b0a1d6c3870759018601e806088bf10cc22f445d88661172230c43308c1116e219845a81ff00fc07f40fd807e03f2105c041041519ce21c867284130104104420d80820832296c4370a5911ae1c5846a87570e1c1d543af870e0eba1d8c387076119d621c86748abb0e342ae452f886e14ba295c4370a550f061c483c0877b0e241de43bf87120efa031c03d00c52f761468bdc823700f408d4b2b827a2caa580c4371601294e01f8a52985f0d1c1bf4c2d91f616e44854c2b8a3e152238dc3bb0b191bde38d8084800b1bdc0024c29848a0982613c393079930960f98218984716d42dd89d88ec3204c3b04a9981622a62610c0f905f5307e16482b70131307611c8310983703ec17d4c19898a1bb260bcbb10d9930565ef809905c20bde01f804105ed2f7e48e8bde982717f43744c1185c208f41884a0b94161b2220bc41708461a522bec6390af9303e5258341057a2c3c095831506260b9c5ee86ea981b19a43494739810a1c543ff87389817022c0448360981319bc3754c078ca61a0a602c5bb1181300e21b84330a991f761dd84948e371f7438d4c018d462d4a5ffc4c906252ff635386a91205143e491892f0a1e24825fdc63f0d290ece1c383b294970d041be4917922e292c4464bf98b9a19a434b4bf78cce18b434a4b4d8d462d325fac345068602625f9c0410086164a58fc6690b8615442c78bdb00820e2421a8b1e97e32fc42df85a7118d2fc645c85a913012fbe1658a9697db0d5c1ac809897d703dc08f4be980b202da282c3f90a092f9e2d6856697c721f45f1886e8feb1fd43fb88090d992f96310861d13b12c9621f86848a0f17642ba45038a0e0fdc281405780ae2c925f1c20116752f862a88bda97bf20ac04c46778aa2154c33b4bdd8c0a090a379c7ff0de600123bec7ef0ef92f6e334858c97b315643504bd793ce2f56359891097a7272435a891097a30afc1bc411b8156009408d8060979f179436147998f320fc25e6c10d16420dd2599c59f16662f2e5ba85669793182436c4bc78b5a1854593cb270d712f165de8afb0d992f0e18e86ca97830a845564703887e1ae438187f4977f0e4c2398a9f0ac92ef626e84709777178c5dcc4b10d852ede07580e70df52ce618e8b38976b0e4c2b24bb38d9e2ec657d8470975f127c35f4bad840a29ba5d5c6cb1753296c3424ba783f229ba187c33f02560c3a5d2c2c5056a02625d1c7cd0ac92aa636487cd95521f325d0c6150d951cb63fb872c8e67)) (q (ReplayFast.packedGroup 6 0x69410d429590b2269c35186a90d4a0c2c4f9890f13ca08b45f6866d040e0a526b9c32902de0dca68dc1791a35341e0fb821a999f196433f4617999e086a305c60b1a0e185c3bd4d71821602ec1844d6f8d4627ca6b6c0e5168d35ae354890e9ad30b641a382f89acf0d1c17d4d658ac611ca092c3ef07ce0ab46378217043a011c0248d3f0d06110c3cf879b0e2a0c9c0f783730df2040c092871c9a7f09fc04287df0d4a198a5cbcb9708850b5e4d38017001a00544034137906a26340388145019e036c09b881b0126022416b8d3e9ac71a8c4dd4d619a4e1dba41ac98d1069357e31a86d29abb0a8c10e4d5b889a152a6acc63d0c8e35526abc6350c8235564cf8017001a005400c4d53893a30aa321c63d0c853546229854a9a9f16ec1568d4d82f22ab26a5c2a5055a23526a4c6a3125d07060e085669a8f033c6a2c0db14f5350e0b88153168d35060248175021d34fe0e98b4b002d34f610b801d043534ee06780db100134e600286f90e2e19643ca4d3791ca079c4e54d3586562d3a699c4d50a7134c601b8035021934be21584310d0534b6194816f150d34ae205840908e9190e32189d89a531df41cf4a878b760ab454386b89a4f295c35c4d1d8ffa1fec3ba87c51a3a349638a86f70f361ee422285190a75348e1c5838d0d41348614e86830d0a09fc2b182169a3f08d41854d1d8536346e19383728e6b10ac217853a8047011c011821c881b11c420684728e4b02ec07887250e6a049a68cc38308e532262e38c889a2f05bc194836e8003332c38a86f70ef21c9c1cf8001008e03c40854d1585360c9c1b64d138c861b62688c2ab02ea0dca687c16f02aa0422686c4bf08e1342e38a877908e211cc206839e9a131ce40bf4d078c1615ac1cc877a820f041c67fc6d711992b0645e8ac09683036c3dd4ac1801a005c00a87ba820f2b0436b890f1372220c4f78b4113d6041c4a48d05130e1af435f85d70b9627744f28cff15c705e41c9804d021e2b8c3954c4582f231141b74d058bc61af2681ccf513e5041e42c89a70d7a2cbc35f85970bc6172c4ee898713ca339c1c9804d0ad21f443e787090f161eac1e883cd08ea0edc4e3849f13a614d408380e314b20e04680c345161d33a6222853a9683243c496888313721af435f859719d225241568cf71682261c0268cc10f5a2d8c4ee8a6913ca33ec67fc9d3093e33f635889c699f70ab40bc8c9306e92d0625885dd13a62d044ee4ce99372220c67489f319db0d1c1bd4ce98d7e1af46748ce719da274c24f8cf58d5a271a676c59719da33d25a0c949055a33dc0bc83750ede1d3c2d882d9168207b4673821699f312c459a4cf78636323c47788a918b307940e98c5899d3277467488a899eb261c026839319e710fc1e8878719e32a4463b4cef835600b462c4ced8ba233ae35589e499d3323c0f481d718b1339e0de8c8e99cb1d1c0fb4ce386560db2305c60b0acd3386071810899bf13542384cdd8cae182c33f45078742141a66dc49d091d336635689c499af18bc36c4cd598ca229a41ac00d1069334e1c0837b068a2e92668c48905f9333e0f680e3060131ae49c8c6a999b16544cd4c3d801a30f2665c037006a042a64fcc9f0925332619983350e311f263e483cc998f2a443c34cc58e56330e50a89fc99831d543848cbf85b2086c0f682fd01c6042a65ec6ad138132ee2fe867299730be417e8167196f02fc07f4cb582f2227a659c8ff002e003400a87f699630ab40bc8c9306e532be35689c2995b07b45a04cab942a11d2654c76d038e18643804ca785fa0a3c652c1ab0415328e21f86830fda1c245ac4ca1952619fa64fc0fb0a5a123a64dc2d903ae07a43f780f91935327606787ee8f931f243c34c9b85f60bf464cc28f0415325e2a885c50aed32560f483a499271dbc3968c4899230dcc3b7872d0e9e085c0f682fd01c62d9a647c2d905d532363568902991716342c882910ce932261dd8551167616341488675041217f40d58576990b1cfc6424a95854a186421f8a94990f1824642c6530cfd320e358887c990310ec2a54b6f96de2da263fc6ad10ed31f61c98c390f9e15a261cc3930f5611ca560cac10dae30e263dc7890fc931e62518a8098ef16dc5b84c3992921abc4f98859134e0e041bd8ad10696029c61c814501b6033c403813705ba133c1758c7583621a8261fc00d187d31ce2e8858e986b003461a4c71809205dc0874c6f809a16f410e40e78b2e16f42c683bb130902f607380bc98db237c475863b188f00346234c6b802e005400687ee98d309741754ac19582319e36b89ee98cb036c06787fe98c71ad44904ac18dae24b456088ef11060c945a786b5138e1dbc3968c630946127c4c38c4913a5318e1928b4f0d6627943b68a91137229d435d89dd0b9617440e389eb130e318630c8b6895832b044544c5f8ba230ee25186ba9583036c4dc8325110630ec35a86b3138e2794251849f130e274c02681790d5e27cc5608b8713d6172c0678b59100e1cbc2ac872314822f6c4ee83b50b6e0f325c3c04d055a16f45c34ac1871e0e4c4ee85c503ce2b0262ec95906e530ee19288830d6a1acc4e38c3b13ca013435d8a750b96165c4ee89eb07260ab45c389d30a921abc28f89f298b71ad44e34c59819e201a62bc0cf0f2d3156067881a98a7033c00c4c51887a) (ReplayFast.packedGroup 6 0x345468b8d1d1ae6267444b89a7934e365606780db0f19269e216842b03ae15542bd8577071e17641e58974800333fc68480011b4e1ae43f88d7d0ffa1c243f98a150ff61e2c68586c70eea34546ca89a69afb1a8c4d449a78d721ff43ba8d171a2a368427084d90fe628543848d72800333fc26e8d091a1600044a2888f127e0adc46a40018d8e342c35c87fb0f161fcc50a87fd0e121dd43f88da11a2a345c4d384e109b2137436388dd000235ba4d3c6b90fe21fcc50a86c70ffa1dd46d08d151a2e35f427084d91a161fec3c587091b2a269a6e3c819112229c24d3c6090d721fcc50a87fd0e1235cc4ce8897134e34740f380cf01b635fc3c649a78d72269c3f94da38cd234fa4d3ca1508e60e4c4ba86a708a6269c4c74d9589c2137436383eb000317dc3078761000135f627084d909ba18244c98da30c1e272c69b8d7f1b31342e6be861d11aa18544a081e70c121ae43f98a151b2a223a684c6b90fe628b467f86cb0d920c7418f84dd11aa223c49f8d09128a369c15bc82f12721ae43fd878b1a1618b415b843b08a624d402683d1071e0e4c4a081e70aa615ea15bc54b17ee0adc6bc4d0b8d721fec3c586b71a16152c2a4843b08a6113425d893518d6013441983cf08ca038c1da84969a1714742918c6b00e23132684c6b90fe628b4365831d0d92138426c84dd127e223c4168931126e1fe439f82111b02033c06d87ef0346342c14e8d090d46052c4a588330d4e24d46a9893c85df0bbc10d4dc58542370e0bc83749b8336fc538816f066a0dba6dfc29b06660db26dec16f1ad936ee2ac82050b1d36e635488f29a8b0bac16f82dd1a8936de0f382ea9b6b2a441cd81c90ad136ce2aa8d3a9b631a8c4424daf8d4627b26d6c6a313a936ae35c8a0f0fe536a635c87fb0f8a1fcc50a87fd0e12337c3538c7113fa1dec3ce87b5088a14f429b81710a311dfe0f380cf01b61dfc2aa87ee9b4f1a8c4a54da5909e25945384da3908a256c5384da18556367e0ba83748003350466586a70d521a94182847306521c54000871f0f36013422383ce81d705c4075810c9b3b1aa44804213808e34641094d9b829e0c1a6ccc89f1b2f033c06d88129b2b033c06d87ef1aff15545c742118d721fcc51686c909b21fe439f8d83142a34646c98d7f0421364e2708d918c361b226c0c2af01421a122fcc6b90ff21cfc6c187fd0e12332c3f887610cfe36042fc814d02920c2a6c7c2d91b1b0bac6c5c1e903ce075c6c4c7b1019e22223a1c42b085e14da390c2df0fed19661c1846e846b1aa45fe8c01120a354c47d42118d721ff4384810f008e2d643f98a150422084e37a8d8884231ae43fe8709021e01245a38b591a621fe439f87f10ec21d0c11a87210cb2362c38a879b08861a1410982110351362e0a9814f06151d0e35c87fd0e12043c0248047168e2d6469887f90e7e1fcc50a87429b131de46964d8788ea008e011839e9a371ae43f98a91038228543fe87091996346468d4d858f36110a6bfc6b90ff21cfc3f98a2d0c2a1b2426e84d909c235fc6c1c42b086219f26bfc6b90fe62a440e087fd0e1234c450a8d191afd342e35c87f90e7e1ff438487f30d0a19fc0508d8102960524419810b0886011c6c1477f8c121b1c5ae857a8e871d0c14e8d0b1ada1bf43bf8d2d873e11ca68dcd1b053a0abc684814b1a5a042a68dc6b90ff21cfc3fe87550fe6346c342867f014236040a581491066110c6c1c79f0e3a1be26c0c17f1a121cec32c877a9aff1ae43fc873f0fe62a443fe870916b22d1c087804700921d0c696c2130acd1d0e342867f08861e7c3ce879b0df21dec07286590e2904de2a885c70aed04966be898b107e254c41e831d055a0d8c33c86b9178e34b455687fd0fe61fe44d8889b02ea1dd43aa8a2d0e7e0db468a86cb064a1c6438b86090c3a186c30689010e861dec47082d9097a04940f38137019e036c2a98401034608ec0e581bb03da34f26bec31d055a1ae46968aad0ffa1fcc3fc81750eea1c2450a8a2d0e7e345436586cd0c36183426c8d2f1ae7332c68c8a709adf237441088d714e134764cb895f109229c267fc10719fd0a5623286a0820f041c36b8d6f020e1b5c14a8d1c9a030e04680837a96a3011c5a84d1d8d4625244f986a919da243a2fac1750e310a5608386d70bea220c35c87fd125a1c243ba87f10ec234740a3832902de35cc3518b59168e0a5c4f98987029e0a524d3c51f0a950a5642c89a70d4a27945fc8457052a026268ec1070dae26e42fa88830d7234744964d7b875a15542bd44138bb20eb2126c1bf0462093c126841300cd35e6291851d013201ac6264d1d8fe628543fe870910b2269c35186a70d521a9420689f3138e243c4f286691a3a2d640bc89d31a7f147c5138bed0ddd34764f98669138e1ff43848d410cf21fcc50a89a510ae1ba428f89d302f2337c68e45f58d46220c49685f513d5346e02381c9043917d64f986b90ffa1c246a082ad1a5a1fe439f8755134a215c35389c71a36274c28f854b0a9210ec24e86830d0a261c2fa804d1a7e086a68dc857134a1aa448786b90ffa0b6435289e50d4e1c246a082ad115234b43ba81791a362d9c54386f701c60c8c393830101e2081405c8d7781b6201a6b7c5b513ba16a44f285510b7627ac2df89870b2e35bc5ed83bb1aeb1a9c4e341a5843a))) (q (q (ReplayFast.packedGroup 6 0x189e35188f085a71544334858f0d221a4c22c828305a517ee2da85bf0b5216ec05086cb101e1dd435186a70d521cec2fd8935127e189c49e473b93aa26244e48453093a153a2fdc5a90bf62d3c1918ab317e22734330c9c10c4f147c6a845fb9046237c47288e911c6368c46845f98d521a9c35189991096275c47c89df137e368c48340858142251447589d91306305c4f0855110a2136427088a5010a18242fc40858d46267442786cb1006203c3ba8da11a2a345c0428da50fbe08cc33085fa8bf304dc2ba81e903ae033c1c344e389ba2f12260c8090f4e2ef21f7c2a116590c264de897d139a09261dd8be0825316d42df85a90b7602842cb81290d9a1b2c26e860900460c241248afe8613079c520857d0aa21554017824d9146033c3f342498b2e25fc4eb88f908a619a434842038aa22902011c9d91306008c4f041298b6a16fc2d485bb0142165c4078809101a1dd43d387c50d461a9c35481291282265c4ec8999109621244eb89df137e241c6d08d151a2e19a438a879b040634fc47c420382f2137429e846f08121112094c1e708e60e3c2be85790aa22782050c31d063e250449a8943128a235431c802383ce04da000c00119fe0924011824d11a620ac48e86b90fe628b4365861d07dd008e000891f19fe219c35c87f3145a092436684e109b21b2c3fe87751226368450a87551236245441480a111a60a843098621155a0db437a816f0ef229c413e821b009a008c23940a1800233fc48f88670d721fcc51682490d9a1374491888d09c2136436587fd0eea244c6d08a150eaa246c48a8829048e080c37a87990e820c24497812912520ab45e38aad06da05bc5388d4704fa068c69e80a0861336846e042038c1a183c4948203124909260008cff0492247c48e882b049a234c18483ef925234046dc43098d721fe439f87f3145a187415286c90d0a137421d89230a963524676851f18c623ca15bc92516762462126c91d1056334c6dc4249800233fc48983210002093444642038492351a094c737000222344898867123e1ae43f98a15122a20a410188f31a8e04a40d182490dfa36d449241298d721fc46de81290179080e1018d46849b000410988d28493074c48f86391afd084e5618d46840724744158203144e2fb4376420385ba004c48e882b0a3e148c6bc80ff06ae080c18041cb8d721fcc0e2c4dd141d0556353892082970dec1c082c515a102860e58216800333fc00080a110e6205c0aa814b10fe34040a4414b90e6205c593861d029505564398817063e052e4318cd302931aa443241258296055429c40a190ea21a418e86b90fe628b436684e109b2137442f86cb142a1ff43aa87750fe21d84092887f01420524438886b10f2345440a8a7101360aac1ba836d013e0c8c195821b110a07b40e2832510c90716439881705b20c0435388771a7e03ec55a4149865205241b740a18c1221d4307861301410496304885f10d20c745e3861d014321ec43181e71b662e3a000ccff0002028409289b5107e26346808d9c824b07144c6883f0c3a04920e2c6b9131a20fc3f98a2d0d960c7c092c8e119a63672050c00119fe24ec050893b063a26d435c87fd0eea345c41e898b1b42345438a870f0fe628b436586cd08221c5c3aa875d0fe21d844a98125038a184c1508a7106ea13045a88213049a0012109c71d0612040c124821c8423036c62a41c592761ae43fe87751a2e20f44c58da11a2a02143ec84110c4e0fbc351883d13161ae43fe87751b42345c68a86f70f661fec3e2870909c6262c41e8179021e01343538d24824b20f44c5841112a6183c53884d7135e20fc4c686a30d4e1aa435289bb135a24046d189b281430ab418e86b91a9e1ff4092877519c5000667f80010422028435c87f3142a11c410986b9042218241b187fb0f161b1c26e84d909c20adc30981c5133a225c4d38996838b1ae43f98a151a321ff43848ccb0eaa1fc43b081c4873f09fc13a821684271ae43f98a1508e2084431084dd0bf1028635c87f3142a0284238417f83ce15ea050c61b0c3a185430684dd09b21ae43f98a151a321ff438483630ff21cfc35186a90d4a11cc3bf877b04261f6c0bf80a100f60abc331868282ff34643bd873b04260e7c023817f0296042a3bfc9971b1e23f21cfcd190ef61bd4109873b0ef205fc3bf839e84231ae43f98a2d0d961b2418f84dd04220adc2fcc6b90fe628543518b630bf10ade35182b70e791dfe419814b16b11cf635486a5046a3004483890b120a24241e18b1e8bf308d415bcced070223c416389ec84230d8c15b86b90ff21cfc6c187f3145a1b2427084d909ba28543fe87091a3208443bd86f51a36360439d877902fe052c419810b008e34b21f6c29d199d0ade1f686b90ff21cfc3f98a2d0d92138426c84dd06c608446c085f9052e0e02000c6b90fe628b450a8cff1a12342c00086cd063a0c7c44788d50efe2504307861f056d196633386e8856f23544a289370d721fcc50a86590d46252c6d482b7127d000667f8d091a16182435c87f3142a1ff438487550fe21d8436384dd09b2138400086210c26369c49b8931105a07163cc8dc90e7a012415181a5043a09240e28d710df93726109814d02930524183473d8f321cf40bf8213821e2d641094da78d721fec3c587f3142a1ff438487751b42) (ReplayFast.packedGroup 6 0x1a6434882870ced2dae287892916d6312c493473380620eb2287c733116229ec489850f0552234c0ec8d451119143e6e889190e6622c46fe89270b46375c491843f14f6244c33c86bd0bbe2494692886702f237fc34187e30fd62a443e2853b0a7a14242698deb0dba143c32e891f149e2ed26f5c92f0dd21bb436985fd1bd537fe53d89131bae248c692886702f21ccc4588dd1123237f449385a3087e194c32d892f0dd2142429d87c30e7e293c3424d258e6622c46928dfd8ba61af26fbc6e90dd61424191853b1bbf298c1b94dd18e6622c45b9c5e90d792a5e28486e893ff186433f47338e6623cc53d89131bae248c4ff891f16e61b543048a971bbe249254bc8d3055a16c40e38d71124e2e3c48c843f0d0a1fb43aa8a96971f12ac59a49ff93fe22323d2c7a516cd27fe4ff89190daa37444928b8f1bfa247436b86471bed37f636a89ff123224945c786791bc3192c631c4230dad2e3e39988f30c66234c6b8892718be318a4ffc6d50c1229ec48982ad1bae248c21f85bd0d0a22343f18dd115222e3c49247338e66165c35e4733949e1af453d8913055a375c491873310ce1afc51484b7123e246421f888d0d0a1b5c3f18dd109a627fa399ca7b12260ab46eb89230e6624642ee85d1124a249c6fe867f0ca6196c49786eb064629346f0876c9bfb1f8c6f0ca9119ce159a399c179055a10fc02686850e661fb2692c92716d71afc57bc4a71a492a5e6e98a2910cd29ee35e859714f6219c5b58929152e2dcc36a88d30c1237844928af7124e174c2e888b112320a940e38dcd809a2f2e5e5821c952f1af46eb8a9714f6373448c85d11bf334944934dcd878637325b5ca971bae29ec35e85e316d6373625c86be9a9f1ad44794b6b8daa18ac6e64ad3869219ca53dca7b124a37444464a7b95a622c435e8d4f0f52286c53d8a4f16d529ee0e388d3158629ea6a7c6bf095e247c25b8b6312312bde54b8d2495a72a5c49086bd0ba6353a54bc6bd0b2e375c491891d105637e445885df0bca17a42e9892512522464493865d087e247c1c9888d1bf61b5430485650f961f9457b892f15a62b440c08a9706f137ee0c782cb0701374636b84ef1ba21b526fcc6bf0cba128c48f8919111a351436b81bd0d7a134c36a86090ae236d449249ff942a27fa6fbc4ef187d37d60268ba29baf375c35e4deb852619ca6ebc6d50c12165c6f2891f1bae24945df8deb123137ce2b28df1953e11ba6f7c7d10eaa31ba6f6c4710f4a04224ffc46d13fd37ae25886be94f7035c0668a7a9bd3351c4464de781a2037c53d4de589521afa6f1cdc90cfd378636a8ddf8c5e37366e686d696e71b5436b86331b992c0e5b98b02974f0b745d34dcd923a13ac6e64ddd8c6a1b526edcc9914b137663b7836a9baf1b5c36a84e71ba1375639187c29ba70ab46374dd1923a18bc3208c3e9b9f15442c84a1d943a0dd26e6c4fb187d084e18e82129b9717a4360437186e21a146e4c73f0ee1370651786ca9b7b126c5244291851e0a443754db5872616dc4fe8a9f0ad52c5e1448b169b6704b44038c1d85ce3072096c2e9025a0c4a58bc1b304850b3e1678b169b631aec2e585e3077d36a60ec8b289b4f00b40704ca7994e29626d1c2910ce536060ad80fc875f00bc1d74b1b97ea0be417d8207163518463088c0e9af30b8c17283868df703b407486fa9ae3071c152861916652fee164845117f5354653386d09a9f1ac44934d49814e313269fc0ef174534f63658a5b0cfd3496358892084270c8446982131119346e64781d31a8d342e35988f29a13323c0e9821099c70b1c1be4ccf98a6188464eca1b10161b2a63dc1bd0429315626e86cd10121e9c4fe4c538c42303a615c5910b1a2fc61488208978b127c35d4ba388e61e94085457d83ce15f25c7c3930b6e1592593c55514811cde4728c8f03a63662093c30701760c1418385f7024e1cdc3cc40a189b202843664b1f893e30aa57fc61d054a2eaa55bc9cd175e27022b7c2d9191e15bc350424d9146036c1264ab59116036c3fb4a3181b61e5a507c0f908ce2aba4d3c42b085a34bc63d83ce92631c8c3d4491585be0b743ff46558d0a19fc220843d0ca920b630a85b1009a0e4c26e843f0d920f443c488089053323c01681d31939205e64781e503a6314a3edc6150fb30e4c3d9cba30d951dfe3e58564810b137451840018002165c2da85bf0b5216ec0428925124e24a448c8d490aa22f6c1dd81548cc311a416f86a08c4f28b436642498d461a9c5a68c0110ba26ac4c489c90aa2114c24e8b3b077608142c683e1163a0f643328029070e0e8400a42358d4e270a042c0010b7616a42df85b50b2e02144d889b5136615444bc86a313762f6c35383bb1359021667f8001010a16ec2d485bf0b6a165c3308741049208d4313473b819e1f1a313c6a30d4e1cea11acced046909263138ced0e7a1aa45fe8909049223ea3a0c2c707011cf635489068c4f13745e2831f0c4d198633088eb063e138c351873d19da27b2330c99f10a2334c2fdc6a9121517e626e82d38d92028640487a708dd021600085bb0b5216fc2da8597010a21ec437887d10fe1544050412986461bba050cdb1156e2f6a042ccff000216d42df85a90b7602840948c170b2e16d42df85a90b76021426e85fb0c121a8c35385f90e760c24169866117e1)) (q (ReplayFast.packedGroup 6 0x14b219ec33d062e06b41214f0585ca1ffa781c2cb1cdd3c0619d8eff85c20be21ebc49707ae124202bc5e100ad3bf67788dfb17e93bee31786d49df3134c4fe4a6f9d8629ba6ffc5510b1a322c1fc85fd1bfd0ef602183bc9def2fd460d80989deb0b840fe834d05f13846708846e9de713fc36d4ef186f20dec15c8e3c9ddf15640fd858e974f004c5d340619cce0182776c46701f2125a113caf109ba21d2030c061044d3bae17e816705f111763498697083202cc22e4ee991423b9e06d8ea29dcb037c3eb4ee386a21baa770ca8f019e036c1dc4edf87020de41a48e3c9dbb0e4c21f8e1113f93b6e3768ed98dd20a4c33985fd0da93b5e23586a09dab05a465b437182f210fc1b84bdb97b619a41de8ed3890a1ba2768c4e909a13b3e06880df10013b360b5852a9d971374764cec517693b1e0e781df07153b163e686d09d8700fc02082fc9d8307f41ab82f89d7f0894013822896ab0b8c5aa4ebd84020bf20b0c61d0d95031606281609d77185426e867f1d73296c3644eb79652084a75ac0db111d3ace0e781df0f8d3ac606780db0fd22a3e16e8a8e9d5f036c3f74a9f953e11c2756c6151a793aae5ee86f09a13342444d4ea98ca61a02753c89b1a122382752ca430af13a8e3ea80cf11413a8644580cf1d3a3a7e16e8ab49d3b222c06782eb039e2ad274dcd3b10bd2afe0f08abe9d33134c36b4e9786422aaa41fc89b107e033c5d382109d2b24ec15488e09d2718545548e869d23185464e8e869d1f1fbc067888e976718845d94e8d86760de2745c0cf0fed3a261a4866d0dd53a1e30a8e858b32159a741c0cf11393a0640d8e7f819e226a73ec019019e229273dc93b1cf303744474e7789ba39d626086c89ce703744454e7180be08aa737c05d045505860b080fe9cdb14743764e6b85c6081417e402980520eca734c2e30711399e11280ad044d2e061728b809ccb0b6c1894c3d913230f2731c9a30c5e190461a4e61934618ec3158c349cbf17541dd85929cbb0a2c14781ba9cb7002c00986d709d613bc0704e59812a025c1b04e57886e10e43744a8d83ae2a3272ac3ff0fd20e2401f8a189ca7101400a801707160e243f4851f092e123c25080fc8c1f183c3654e5185960ae45fa809901ea0bfa586ce3315662c3c1a48b0c9c9f1bcc3bc839c9c9b19c41a486ea9c9703d408f4e498a1e1ae44954e478b862b2a101c5c30405391627f863b0db1390e13582610c5a091271ec18f1c79390633285570e3538fe287892b0b2e1a9435386a90d46249c49088f3125e0adc49486691c7e154449285b30b6a246445883bb0402164a71fc5970a1e24ac38d858f123208042df88b0856f143c49585bb056e08044584e39923a13bc71c42b78a1e24ac2dc85ad056d38f60c080989c77154459d8bf10e352c365fc8e33161938e627f8c3e9c6f0d1c1bd837902be1e42569c4c518322b4c3744be18b862f8271ac51f0dd138ce33486e902d61baa106c6bd0bd237f415f814b03b20bac1bc82dd02360d2410682229c63184c3654e2f82f20dd43b68e2d945a351626e86cc8a1f143c458888d1a8a073c6a34e2b85960ae4568837b16461bb2030c02500c1342e0c9838092630714395482b82da0e02287c82b11e61ad44908d0b124e2ebc4918c5f12321afc24d891f0d7a342c49389310a1e24b42e585c5125220b44924e2987262e8a713c5cb1c41125628f848f092a119c07e81670dd928fe26e8a3f149938960bc8e2389ba14e2710c66915662f6c2c985591c3f0a3c1044df988c6126c7014de783ce325a6a7ca910ac90bbe384875505de0432685c82b1a15349628f849f0929346e2e88acc998f159466383ca977f177c3604af78ba61b02498c86712622d7c49049319056353a288c5110a1629c2415c6bd0d7e20ac2e5892715ee1af441585cb124e2cbc49285e31232288c45886bf0b2e01345df8923175e12a4490891f076e0e4c1e6893108e52efe4158b2f124a1af42e589270bc624642cb86bf0a1e24b435889210936247c1c984dd13fa1ea450d8ce70ad12bde57b8866975b1eb4239482b8d7a1afc41589190ba2128c6fc482b92522efc35e83c31c3e24942f68d1b1a4a323c0de882b123e2dbe1c98b6e90570b64415865d01a22eb46f34e1f991e075c6f44d1b8a1e346c4964bbf8d7a17a448c8e1b124a143c49686150b2e387c5df891e987330e43e74e1f945219744158de701a22e9a56ac4ab15a938763458aa482bf057c3764e05831e06045fa8e049c37177c35e4ba997521b4270cc333066a29c232fc5e90cbd385e30686ca91b32364365465f89561b0232bc65f0cae29c2530ca610d99346e30e8d1a9c2b076c037826b04c218041224e138ba6164a370c4dd010a1b3440687c50dc214e2708c93107a1383e30a83930bf1372e2518dca9c1b1f345da4e0b8b460edc1e748058d92201429b4d1b91a6346c4464e0986420db2703c2e3040a0c02702cba506f1380e249848f02d202fc07e4e0194c614ea6ffcc970e671ccc2ba470f8e2a1c3c0334deb887e14ea6ebc4890b21297e52f846e9ba3118c23d4d2581aa2232628c045052e088a5b5c5570d4129ee2208c508a1f2dac4338a7b1226143c49486bd1446165c2eb85e3116222344928919009a349436a8d4511a618240de82a1179534962878a8b125119de2f18c3a850f) (ReplayFast.packedGroup 6 0xee66348470812f083c21a809708721a7416c82dd11fe08243598ccc811b083c4cf867907f6025c04683fd07e6266c1dc8c3d0326342c067837b05aa3d245948e56877326544d58e59012b267c62789771e86266c21a83fb012a0ff421b83f31b7a263461e80cf01fa125c34f82eb005a3d241dc88df151a099c4cc4c4f933623fc35f84a3189d266e7a286bf0d7a083c1fd83fd07e604047a78c3c9323128c2e8899b13213d3e16c899f0cf210d421c80cf191e036c1dc81ab151a06c45378595094617b27a6c3930c2a0b4a7a5c1b3041137266e4868293371ac44cd4ccf8642333a0edc4dd0fe901be0ed806e9e93074c0f283b89e8b21cc7a1c3fb07fa0fcc7a1499f933e268e4d186a31355267e4cf8f451896266a554caa919ed3d1e1538a709cb31ab44c84e579cae39627a2c6ab13553d0e06a8c3c9e8313fc277801695db16bc21f8aec935710e421b86e913553cfe7758ef501313cf6258849f07793cee5b485af0f961f9421f867c9e730c8426e8d50945f0c847048a2f15553cde2e8871a9de71ad449e4c239192308c4f44e9f81aa21fa74ec6a50d5627c2745c1530211117622e8e849cbb1acc4574e5b89ba1b226c2c6b31215353e26e84ec9a731ad44e046078d6a2302038c23900e2074c303826899cb14fc3744a17942e2ef2634c7ab0ea5181e11c807105ce31a43034ce39a9e1d32523c04d0436291c0854ca18bfa1a842ca83bb08d51c2e10282f88de71bcc3854c638ab206ea57ccce5199120e637a8d848c0f074c130407180e230722adc9db13d218544f743d591860ab44e7435f8cf22b742d788c484bf18c463140718472004400583d505ce01c4035801715422b842ad883902c62be41af8e5d0526097c3034c7d8c8e18cc00b4c638c8a005a328c65111812b7656e85b10b7a25fa56ec9d90b6e260a505c6150ad5224e25384b707791c9e63186d48ca31ab446743d58262224c56e430f94161ae2074c0ed01d234e2186c5bb0f96159a031c727019e018c0de830d1d3a035455a88af035a2a340d881ab120e0f543ad830f01fa00244858317026216c4236865118fa23ea3adc34106211946350846b12221aac48481a11e75117632d8ca087ab002448580cf00c606f41868e9d115e036c74588d1156a2a3448381b107a9109e27c86d687ab035447985b10c322ad41bb890f1d320f546d5890c86ef0c7c1bb43d58d7e11b472d86a11d3211ac6da84a311f50dde2d88cce861b033c74f426787261942031ce9f05d5002641388ff001206040c98e3d031e2c3c1868ad1051e0a4c4888267121a018c3558908861b002447f882703022c3c1bc426791fe209c79b8c0080cb1a5c20c869280c7172c2c9869708ba0f5435d400980ca338c0048065058e099c41388ff154201ac0a2830d026218fc3168cb2804b02dc012806280130194163882711fe109c0048f3706ee302c0b1809902763a2c1458260884f0194133814500561c8474582ea80cb0194168838087f3090441c4287819e2ad203ac4dd08e90196133882711fe01944798aa11e720ddc0a28315057a00ac03a83f9048606b45944065870223fc4138f3711a2099c14b82cd161e22bc1bd8163028a019401580750842109c20d8ef3121e0c7c3ad8907050e3cea3adc621038e1d6a143c5d7050e15d279dcc0112193ce6550812b161e0dda79bcedf1d920604587406f80de09aa390c2dd0e413b261c0837b05a22b425d9c6211d9113b651686c8882715ec2bb841d0825099e13388d10282134c06d80dd019e1fdc797890f1202209c47f838106f62c3c19f88f3063e2a345d9890684cf13b41334e8b819e074c3fb44ed884618b465984e9120a13b4480863d121e18242698e7484cf036c163814304ce09ac0d68e8a9e6b04c41894f338c020c42004c00b00122ad2798c4ef0dad3cbe36b86d51c8a13bc796c62b19653cae31586d48e4f037448040f18dee1c9c0784f2993be0cc44834f279dd60be40dd828b06b91ce62c9858d0ab22a94726820882fb1ce40be4dd98e9e3762792c0cf151e35da791c1d303ca201a790c9c71e3f1ad44874f1d86461bb278dc6b31c4e27924a7c5b7129d3c66359890e9dbb18fc31682d69d9704c42684c9b8d3615d2282c08b0a092a560f08c9a8ca3071c54a46498c920fe432848d985622362282c0430a0919566978654994716f46514d39886234e2690c5b11a412a562de8a949c9f16bc76e4e478b3a3b2a569c40315a5195e218865694f710ac53d4511885e144237dc0370df538561c18e4e9b8f002c70a4da5933a36920f1c8971b8d041e107810681cf16ec073405780ae078a585c4a516152e9e0088ba682bf0d640af4e3b8b8e38ea6d8c0431b6133de2ce8bb4971b15445c645078c6e141a38fc31d19ed00ee01d871e98db355c6364e418b9a39026acc6351c8d084606e82109a77035469d4d578c663562623c62f1aad24ce2ab8932987f237c623491d923a30fa61ac9a318691e4e02187928783010c1e043bf80860efa495c50f12553c364d5800d1e193c5e0d9820a95f72bec3684f158b3a31f237ec755042d0e561ca86fc995732ac3c34f138c661b52788cb2102113c3e0e987c69e1b26ac00b80150f8d37b60778dec9e17033c5478f0981b61f1a282c673077e11542a6854503221412246c48d090e0f6a783c16b0996)))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c36a8f331f2125de01f8041011e02447ae897706b9402e358893ca0131ab4471500781ee39ac7ee5005899e11aa7f5c6530dc93c1e78383129a67167c62942c185c23faa159c50d1a6507360e6822305660b0404c5003839e077c40d500181aa228a7ffc0cd01ae206a7fec0d5111d3fee06a889e9ff3035444d4ff78daa1b5c39389cf0c5613bc7c14ff58c72307c1354c9985c225dc64c82fa9fe718ac6464ff1914e12bc44d4fef85c20c4478bc2f902fb0a2478b409f813e05f27f6c4ff1e193fae7f38fe480b700f402d4fe98c6a17642bb4fe7860206cc1884fe586020c44144820a9fc703347f0c0d70fad102e29c840b09aa1dea20ec41d1ab218d41d6803117193f7e06a88a69fbb033406b87fe9fb71f342b54dff8b8a37fa7ecc5971bfe0d7a7ebc0cb01a61fa26cdc1cf03be1ffa093cd9b024d1b860bc86e09e4f080416c8559039e3c9a7e0ca8f1f820baa7d2c5591f49009e013803107b93f565468ac310f6099c4314fd393761ab44d64f7580263dd27e8c6ad12f53f3e4558fcd8d5a22727e5c0d101be348a7e4c7c70d5a1fa27e3ccd913e13efe7df86ec802b129400a47f58fea1ae27e2c02f0af13ec621b80171f613f0e33883570de12c2e017857a802b03dc1dd8b0b141e171c59d87dd126611940208207040a14a41c58099002a10da5fcc45717f12ae607a8ab89ca308047284fc1805a1ffa7dfc52901313ef629286f09f7706540c280989f7327cc357890e995f32bc4f64fb799d627ca7dac6370c5230d27d9c5250dd12b1e7c888a683bb07745634fb1831a20027d7c32d053e0db27d6c437031a005c3ea4e2b886e38aa7aac8871eaa22b27d5c8e50c663e0a303c607115d3ea61678a009f4f1a4405a86929f4b08142c84fa381322fb460d4e0d9c1a2e82641cc8310ed14462f985109f433b0c5f682f905f6081c07a809880b7016c04c4f9f8a561bc25ebcbd70d561abc4844c8d89de3c325e9cbd30d5e323265ec8850d5e21925b6c5d30bd20efa2c4cb3d0b122db263fcc7f11090f8e36b87270daa22ac1f188f096f32de43558cbc9f3b2214355887c9f0f12747c347938b2a1e4c2c74f9b8b9e19a42c94f998cde155c2ca4f9782ae1d927cac597168d3e4e27784ff19651c960a787249f2313bc27f8c349f1f18bc2bd4f8d9f1a1a9435389c09f1b271435889e29cd31a7410085911d7e39a27c5c35105c20c027c4c4670d4139a61728e68875312641d48dd09f0f0eec24a4f85886e063400b87e89f07063421b801710253e062df85b512fd0ea61d483a7080a063400b83869eff19bc5524f7d8aaa1a827bdc3bb0cd2173439c4f798cd238d266dc6a711822b1466d4adb85c22b6a7b8cf7113653dde5fb8c349eeb08145374f738b760c244e74f71935a26d47b7c3bb17c13d9e1568f669edb005c3cb4f6b85c21a82782c2e31e093da62df85bb13053d9e2dd8aac9ecb277c12489ec892700fc02184929ec72fb437686eb0a523d8633680988a0b141404c4e379c6e2a927aec03f1eb93d7e1a386ed090e0bec17f82e30522082a7aec04105fd375e6eb8cd29eb726242f488ce9eb326bc27c889a9eaf19e436a86d70d0e18ac63684c50dd13d56277863315812de65bc89e69ea727347a8c6b312093d3e0d582089e930aa46e14f458d6226b27a1c6690b1d3c6678c89e49dc3240435989b29a733b8469c4f41913a3cfe35888a29dfb28ac4c04ef7920e1ad44df4ef39de622e42ce88c69de716dc2cf89809de3278435889c29c0305e4700836e9dc31acc7654d399a72242276fc8e30d6223a2765c6b112053b261dd8932897f14f425f8518811b02347a04e59811a3cfa038c08d00e12fbe0468bee98fb023463e425f811a097a72bc08d1dbd394e0468ec89ca302347284e3d811a3bc2715c08d1ca538160468ef69bc7023477e420d811a08326ebc08d1c0937260468e2a9ac3023471e4b0d811a2c32669c08d19a5052e046814a9637023458d42cf811a0b3a680c08d1a012e960468ba4802f023400b4bf5811a2fd254cc08d15312fb60468bec95c302345704ad1811a2b42525c08d149530560468c14983f023460f4b0f811a2c3a522c08d14892a860468aa094a302345284099811a0262502c08d1409342e44586b31145112e77988f487c713bc3198f0c802b014c1d1844b07c500360468bff002a00342028d2288f700bc23d40af815e02d41144ccd8ba6174445c4c6988ca3b2a627cdd705f9300e2d8856696071864549c5b1181d26ae36b84f509ce3c4c61a49a38bae2f124cfc6531bc5266e5ba8dd293332dd42b4499593de274c24f89c69323278c4e289851676276a4c6c9b7114e13f44f7440b8a72102c29d497785c20bf249cc9e30bca278247fccf7152619f246fcdc906e522f6192836c913305e45cf487382f60ac41ba408d91323b8404688bc812f0aa404b44398c361b4221bc0db1879023604689a2886b0ab41b64433881629c21fec61d06421b2a19ec33d06250fee6b0836c87e716ec35c418d819e30f204bc61d1a7902361fd83fd07e6023461e40958ba23292046c6bf01aa1af44c8808d132a025406e84b8811b023449c8433086e10d40c68873012e25dc25881410a89025e4cf809702da2c0a21ac08d127210cc21b8c030a9612c425484b512ee26344398097133e134c17581bd1ba6) (ReplayFast.packedGroup 6 0x4242874c64b0c020b6c18b80c102c5439e3208c3e95f32be421386ab11453db60c684371ed932b635e82d90b2e32b410b50e399e21d3280cc8db18fa406286ec96b0c8f191c36b90dd0da9191e27a864696c704045b1890713ae0b645d78f751dd12d8e5b190e2a1cb0c8c80882db1cca0c4436b86d50e4e13243008cb2a1c7109c4454b63809a2b7408082d9175e323c65c81bd03da08645b1874c975b0a846608baca1c30ab486fd0d906d92be657c8a74a1bb18cc2738c3ca1b7409c24f8a74932b1af44ca85d713b926561c985b7009a1adc2988c4b05b2279435f88a9132a31641db88ef079a0a843c7ccc10f1d430e356898e9b7f209c4458a4111a12d463aa82a116a21dd438487551b42069437d810a9a2f1acc48347859146430c4744433809a1dac3c288031b42345c6df83d10d9a183c21950d9997e1dba518c0cf1461435e067807121ab036c3f445f582de17d2683c1a51a0d26662d883931332374a6bbcd77115132a62d88ca8997f1cb43a78cbe990f325c643858ea1a7416445250d18dba11b46958cf913b2260c56e8393193a42ea867c80f1012202c3aa87a70e7e086c5cb8684a0fb228483e88e687070e0c2b250cd9d46239a80bcc8f19f206f4016907f1882225446d80cf202d3a8e64781e503a63a8a865d08b11a134ae53a8b5b15f33cf46ff40398c2a0ab4365880f0eea368440487cb0f4e1d5419a8333066216c40e08bab172e086c01c8af8972f00d46958b96a193013410d4b97809201345cb50c7a14621fa862ca8d0499430e038824ca13b0b6c6db404b82ea012c5e64a2f855a0b64647824d03ae074c0d589d711d20be41918a2e8e0f169484e410d86460d9c17c87070219025e1908096a16f42dc4f450c185b20bf405f8fc09cdf179c1678e6f03fa0892737c5e7059e39bc04c47db914e16bc1b18c650fb63c9c85fc32120ed42f62d790830fb5282e2d78a0aa17723ac40b88a4907722e446488c510760d7c3ec50b989ea1b4a7efcfdf110142de36b84e7216b398436a50b3819a42623d9c3930c2a16bc3d94e979d2e188440487cb19ed42c615489fea15f406c0b184cf062d42b667c87969fb707940e987fe993b3a5c31081c71fb5282e1c98615193a282a855c1cf100d42a606b80cd0715429e06a88a0a14b13843bd50a381aa2292850c4d90d99427e80d8b29018600b41c5509d838e186422e509b9b36232a809c1e12025303e2cf8c0ea13342640ec81cf03be1ec284cc8ad03ca074c3dd509789b2305a84ac3931395424e5aa8d98a12305d438b4aef827a0fe2134c1d715dd08ee6478a5905f200b405f81ab1025050e0a184ef011a31f411d826896cf1cb45b3508f91a24236445908b819e01c455a50899b2a225a843c321063a3aea62ccc5905d5421617580cf005a074c6914cef91520b6c67782ea81e300dc07850838642084c1759055005a42066d48a8f1b1141fe45088e700e23a8a83ec0711dd141ee0f39079827e09aa520c0711482036c067838ca0e7217c19090730425124623380f9092141de83b88ec9aef033c6bb5077a0ea229a75dc8a711da41d449542d387260b4a371c4dd0c2a16c43648ebb101a1b8c3e28e24a0eb01c4632507390c601c469d50718a1e41be16c8e6520b60c426cbca8f1b2d410e27f90429e233c441b9506d951e3662835c89f20d301c46cc506783be073c00c5065819e29ba831c8b915da2312750cea1168322b44438ac316813a868298ea0a0b7030482d50619d4222ba73eca8f144639f282fc90b1e5e222a82ecc1d1569416e6478977005a06b4691505980e2415e06780db0031415644388ad00e22d060678b408ed3033c06d8768a0a72a3c6478a07005a362200dc01b0e1d281e16c8a06a0a31b5c7898f90a09f0a844a7504d8be628da531ca6306dd31a62778c689bb702fc6ed8b809fab0b6417588791a76033c7c78a8d0356074c43f887b14de218c6a58fd50c3216c4437845d18be21f2825ca8f1a7541265c080e0a08f3e3c42f5045839e077c40050438c821b627a3c4ff09de31aa6afce311e8d3566023810e883b357c20e8d58a0831b5c3938bff0a0140fe26d843d0a7940f627f84ef1f613e3e72286d70daa13bc7c750398aa615da7c7c62b1f61314627f86478c8e1b62379c783009e03943794bbf821e31441b94abf8aa63e3a510cf2b139d14b65108b1289d7173c55f43afa072372c6de8a5d177e05a429683f709d60ebc6e8503b81aa222281ccb6d0d8125be2d78619087e25ba81bc8951b96227281ac5510e352afe2a88abe9fff2a3c7ff5033886210bc3724aed8c320aa45768c60a0632394817cac31b31058e1888163062d40b6477831d11a532ae2d7839319560f2a783cac31e0e0baa0b1c163026940ae0e987d6a05318ac41a5027877a258a567c1d3159d00c6544803107bd40960eb81e90ffd3c1e0f287e6960307943cb47dd8fba2abc580869f1e0d3fa606a888a9bd70eec2e3855119122fc47f44ddf855a377c6f550238b8e15445645021819a035c56187d692c717144b1501f854238225f8c5910b1a06ac5f8501d83d2204a2b8c5710da9406e16d86a0a03318cc0c684370f2d258e2a88c2b0b22002c0d58962a02f01c43cb501591ce0e4c46d4abb957614e2809c1e903ae1eea808c331065623ca5b1ca1516c5403e2cb822aa01b)) (q (ReplayFast.packedGroup 6 0xe3c1ef83d9008a10ec6908d06866b00e402986af21c9039e0298d5f007219e436e86ab0d5e2f5c5e9890d178a17442e28b6311f5014e15680391abe039c35586ad0d46278c19a805313a232c4526876d1522229c82888ed1606177c4c84053866a039c35188550d56278c36e8fc70d5a357c15680390d8a04042368053069a13e4083816d140a0dcc103876d0ede2a4439689ab11da2c0c5ac8990869b1a8c07388a680a7215416c867908da014a19ac6a301ce1aac4f186dd1f8e0b6401c8d5f08da0c8c195892b066a40348204053866a0d3c1a68099114e13e450286d920ee182455185df00a626141d1851b13b50e8e0e38c4080a7215422a83bb093a283c2a38b1d0b2a1c1c34d8559071a30d455783a300a612322efc20518c9146e731851b18d10cd616c810108da177c2a883351942406c233846501c2398c58545df85b20c4433c89db114e13e479a86d90c123ccc5518c3518a223b458b81c7188226141dd85950ab23192064c0c920090d7621b80171a450cd627c8f352086335c61a410d9f8a2582073c2d905da357c15686dd0d6e1aac35680e712560cac0868335175e317c1ae897d02f229343b587730ec21f1415985df06360c1c3928f108bbf225446d80cf191e2b0c580435d866a2ebc35b86dd1abe1aac073892b06563a8c658831b20610cd636e8d5f05b21aac35b80e712560cac7aa810d855a2de45d789cd196229344c0876d18f22a444eb8b03114623a40678f0681cf0d8c4bb82d9055a083c59481bd01ce3d545d78c5f20de0c8c0868551151a427a086c2ad0cf22b74086897d02f23242086ccb11332272a073cb791fde2ebc19189cd02f23c440718c9903560bf204bc61521d500e635186af0dba00e45eb890d012e37f4457409780721abc351890d0dba2f5c48782ad012e40444958335063a23441b6876d145a1b2c5d086091bce241a04bc6af0072243c04b8335211d025e357888b05b6083c351890d0dba2f4c5eb867908da0c8c36f8f3501ce3ca42e28551191223ec2de809711a2079c2ef40e78d5e16c4667908e807319e435186ab0dba0d8c16c810d13de3f1c4f18039119608045c082f91dd6366c073892b1e4e0d7418e87ff05260a1452a8e5f1d7e276c2ad89850b2e3832073c2011cb2399c2e485d513b61f6c4c240398cf21a8c355810d13c627bc23682ad114e00e4495832b063a0cd41b688ed0ed61db43b08a2d060a1b2c11686090ab615440f380db026e15ec55883ac8073043435189ef060600e419a90768073357c35189ef055a1aac01c8ebb01ce18741908b2c8073357c15686a313de1aac4ed86e30071043616c86790d5a04345178dfd1182233462f908314d220ea517c10d05b21aac36e8fb716f2231c6e58981217a386c4eb410d8dba0d8c4bb82d90d4628bc086892b06561c7c5238c5f1d4622544c39085066a236a751cd5f0b7a01348704a478d4624ac19586ad0dba271c7e78335210a238a086ca2f1abe1b747aa8c5f021a291c0678c8f037a036c75189870f2e0cd403888da9d4719e4236804d1332374c3a98b430216038c73583891bfe3ba2523c6dd1abe28bc0868f5518be22a444a83351962222444f909d1d46185480b410d945e1b746af86791eaa317c156820f05b211b419182fb05f2038c07c81ed040a043406d83890f2e3f64523410d9abe28bc36e8f5518be0b6419182fb01c61b7c15688a9112a16f40268097021a2224756909d1d453d560808edd1f9e033c647802d1f9128be35586dd145e3eda6afcd5f0d461abc35586dd1eaa3f9c4864f559abe1abc7f48d5f0d561b747ba4d5f8d461b747ce888120421abc43286a311021b7463f8d5f175e3f526afc6af10ca1a8c44190730dba357c7aa885ea00f3f1c4f19007121940866fe88609fab0d8c42f8c8f037a3f527f3cfe71eeb0d8c16c89771ee93f9e7e3900713c53dd606a8fcf1146162607b84a71cd61b0485485889eab323c0de8d3b14162a3443d4d5f9f3a31fc4408c5f10dd32862a88f8920492bfe57f896a85330a646af47078aae3282186c2a50e0d00d630a830c803700d400d4e5985c239626afc3211abd32862018ca09e970b6482d440b8e6a102a47fc2db215d11762cc845c875f168c47f409d89360eba00dc09d00353cf61718fe68b13129c2c44e599d863962000c20f000108ee16c823a839b00440e64edd85c63dd26d8c4231ea91c2e171870a9a1b13bc689435f87860d7a664c63d1db92cde79e8db085130a247a5472185b21c8257fc0d52041249e44085bb10c11e8606a87a0856f0adc49347a185c2399418880cd1eba2ca406b81ad07fe04d407a8c3281f700fc07d80988e8f011408544439a1e34346b9440782ea0ac41b9433586420cce1548b3707f906968598c8e81cf278c2a888a71342214c156832306560cc4199833512563aec16d832107fa187479a880f10161dd439f8da119921bfc3a387a1034a165c0738407186a3ccc09690250aed039e2de84430d02194c0738cd8834b20243d3880f0eaa187457f90cf172e06940fb403993420cac01c90bf125543ce3c28926813f00d404f4c8189a632027f2c2d91fca0314732502ba0562222518ca311129177e2bb89610c8a18c421b40618bbe078403050f1a0ae2292800d00110f943be2ff855ca1db182434850eb872616bc2b2509182de) (ReplayFast.packedGroup 6 0x1a842a883bf116e13c41d4405381420cc402990e48143084c28d80a101f60784647422585c22e4207dc225042627bc07d892b063a0cac2c488cb014226144d0885312d226dc01c808513d2229c4e88af7057623b431c885503ce319406d8555082615ec1d68421082a3fd429081830a950aee195831d1a6a1dac3b6876f0ec228b439686cb0d9a38c420884d90ef62d644a6909081f7089407d427f8c4a184c3cc40fb81f6084c46580a113de26144db8af708fa162401c89e9060601344d0885312d23aec19082a1203e02143b5876d0ede2044516872d0e9e1b2c3668e310c12104426c877b0f6a2d640b790910a2a1aac37289e304fe31ec5c640fb81f6089610986e081f7084c4c28589136e27bc19182e10606232c02680a11342214c4b490bf114e3aec15080fb02ea033c63290250aaa04342cb90970216203c71886cb0c4a3862085c7090eaa185c08540fb92ba232a050c2130142291c109851b042600e44f4820f05b22bdc35589e31d7a08042e780fb01f20aec84d82248143084c465851b05da084c5238213092624ac19589db13de16244c2804d0b6e0c744d0885312d20e4c05084330ec22bdc23e83070e4a2e8a249c2130a36124c10989db042627bc4c28af7148e3bd4170803913d203ec52e89e281f7083c75e82010b9e03e407d909b1ccd2bde1098cd894bb3a5c83b4a0f838e283a249c2131196084c4c289db0926291e4db86e181ba229a249c5b713de0e4c64e90768427084c70d84930dc2084c2c486dd119a297457b892b1f720cac4c389d302f21c7c5234af78dba3ee467585510b8a0b843608cef189d29762498cf48dc3124c36e8baf1a05124e37086be88f7118c2498a5d1b7a327c07c84c51ba211ec1c38d791ef922de231849305c20efc52e8dbd193e02fc2628dd108f61a842aa83868dc322dc3704aaf8d66273245bc49b07dd0ea62318b1d116e0ea2551c2ad0aa2171402685bd1ba6086c0de81ed190d1e163598784943b03744444959809a32fa370c2131c362874109858912b224ac195831d0dc225e44d78c45117d291e649836e8dc31abc52386e11209291e35686ab007202144de89cf139a0b642eb85510d7e313c1028d9892b32a8c5238979135e22fc0268179213a23844ac901e948f1aac3578aaf120a242452380850b8a0c846df4aaf95ee2abc0424af7913e033c6478a8d20392a8e1918331154625e44d788bf1202013452c8179213a038c470832105422f32551c3310d562a8c4828909148e080c3708ab186422342551c32315462abe1908d8e95471b8411d4a5189ba298250ec2131c3629445978a1d0072232435590d113c1294636e8a5113462f4a528ca470d5e2402523c039145f1abc4854a1d8dba1aac69589b2941f0a8450e49ab85b6420a4cdc2ad167e2e1452643ef8d5a0fba4ccc0dd01a2037c81543cf8a7637541e7499181a23b924bbc6af120920ee06e88868427084c41d86af1ce524e606e88a2907720ec32e821290771aac109858902020b6406f80d101ba32e43eb820511451d2e06e889e87df037444e421384261d2c2c486ab07de37f44d943ef8d560fbc6fe89e487df1abc10783ef120a1b84841888b01b61c821f7c6ab041e0b6484186e11bfa2732109c74b0d5e162410989b9136222fc4d7890107de3a9a109c6af0b12084c4ee88cd121e261c16c804d072616dc4548c59175a23ba109c6af0b12084c48388af120a1b841f7831d11a2222c845892a84270b6410988c51172230c8418c548427084c4e586e106424332109c83b127225f437082131d6e225403881e518ad24e61c984730f52286c6738c76907720ec46d83ef12f920ee1c985b7193a239426e8c5513fa3adc3d481bd143631da3f0c2eb05ba08421f7c3210c420fba3a5c74b14461d2c3558707093e1b0457b89b3007224e23a5c5890dba1d2c3edcc4b175e2de23a5c74b0fb600e44ec88c90d5e071c85d890a8fb726e44d888bf136a071c30a82ad11c234244808b39123e226c03882108e971aac357874b136a23244f0890b21a227aa3a5c03912f226e44d888bf0c2a266c60147078dba3f4c01c8cae878f18640e3876d0ede1dc4548874f0e7e15ac10e83c70d09162638380d90b123fe438347458b3e333a383c58915e5169e2d3859b12fd1b7e0ef90aa8b131b7435586af0b12401c44045898d5e1ab435580390dba0d8c36f89770b12312c7ce8b5f16f1162616c887f138616244f046e38e961f8236fccbd121a2f5c5e9890b094e2552078c14f017603c201cc6a30071177e17d82eb151e3d7407c8547805a348a073c2db0622399407382eb151e3d7401680c10801039e5038b1705fd00e607380388a371abc486448d91962a3c632403980721abc83040e781ce0b6401c88cb05670acc453434d893a0efa159c0cf1f81039e16c82ed007219e436e86ab0d5a0acc073834d019e3a846479013037a0f7c62f848d0ba6080457b8cd114a1123683188c287bf231c1a7ca8f04990d364518dfd110d0cd66fe8b7885672ebc073c6bd1182174c5bc40538dba0d8c191832b20e100e635180531abe0ab410780390dba039c35586af17ae2f4c47b88fd121a24140bc83351962293447d876d0ede1dc43b985d11bd6128c1dd8a1515221d3c39f87c5120e40fc15985b119ba1dec3a2834d0aca35942b4434d8b62))) (q (q (ReplayFast.packedGroup 6 0x1cac50a86cb0c121bac5ee828d0c0a002c008809901c23cd409d8017089e290c214423b847624120a8c151101d094e019827300fe0cbc1298bb1072b42841ca84738c4a1b421e4cbdd0dd5094e1978033054209cc153807f0e4a13642708395101e1c243ae86b5003b13741918af90dfe138426c84dd048e0b6c19184c306221e6413f85f3162e00720e1cd9711850076116824702020424087801b04a600745bb87830346070c1e18bdd0dd6233c4f8806113bd0e5615082a7055238c46d2824b0532214c511881c849725a451188b483eb271451188c080ff00cc191872500fe09cc1ba8aad0eda1dbc3538a15145a1cb43658d450c4a188471890a10986043c2398795003e0f24694407f80661c9403f83750d521db43b786a7145a1cb43658d4521420c0c19184c304fe1d9c745833880ff00cc181872505520a9c15086a900fe203c3848d311d161d9203fc07f0d990546384810880ff38c485083030646138423f807f02a2054c35384e109ba38c485082db09860c441f88799045a1d243e98109168e1ca43958a150d4a1b2c38e847303ea188412581a9072a1702261c95b098625c223fc3390eca20c43b142f18afa4152019c2db064600cc1368273065a0dd43b6876f15221cb4178857d20aa41dc0e28b5908fe296464782f9047602fc01681ab215a082a23fc8d11116241447d87af00e22eec82b42f186ea1dbc52b876d145a2ab458986a50d96165c30480db15ca0e3c2b0907f159609a41264033864600cc2be905505e2051c197815302ae187c23f90768f5f1da40de81e720fa16c430a856688ff1c9408081090e521cb43d7876f06ea0ab4424847d196e11fc3588a59076a24244888e271215212657b90d30ed2074c6cc86bd175e172c7f789028ed3323c846461f838a1efc711460fa142183c53884e10c3e1b42261cadf12ad0f9e26c84c285e31c942be905506062c04178876510422064038876885e31c9419182f11a621cac0e286b515f10bc61f3880f0e120bc233dd097081a29c21f3c0330e4a15f482a867b16021bdc3dc87150f360f9c42483750ede1cb4178c2f102112126850907706460a5c17881090e56285435a8d1915ee212430786cb0c122b3c77481e7192e1acc126484994e2138436643e796021c9426e81c50e561efc0848b591c4a14f4077851907ce111233dcb01055a0dd43b6876f142a28b439690a11c2e10e46b9457d9b522a3c01bcd8901b62222019c3230e4a00cc0a98109168e1cac3968b430b2e285451681c50ede1fec353837516261b2c239867b071e158457b807120ae15f4774403386061c945648f67160200cc3548764806700dc01988211032213c5a385970b6a29044244b019a822c846d04ac986461aa482a82db0d4a36a45644af990b6211456f884095ef23c4574c8e515be238a571c5b50d7110e62708438959323445ca88e894db017405b4a5d8c5630f24d1c0c101c11bee2da8d1908e21bec36381c0933725dc5938d77063a37a24bbd02d06422ba24aec16d16b11cce3998576906320c43bd494da0e6220a45bc2691a7520ee2f386968f6b003c00388008e4b1a8c01c4707972a26ca372cff910e91b8616c8b608a1b06ac65c4053855a0aa44658a0711d900e628686e10a1a26dc28686ab13c61abc4868053007227a42e686dd1f8e0eec7d28cd48caf232c5d38cd48c2f0b648324095991e0b643608cb909260252309c0131bb516261dd8e028a1b014c195850c8ac700640e988ea8a4332e42498ca48a1b1b745e985890202323c16c802d197206ac36e86ad1d063f22249c2d91972024c1478413996e29621c8c2a911910cae25186be8177071c2b540a181760422029c0a100a6124a050c32b00a60e440508413130a16244db803913d21aac35789e3121a0b6428689db0c6a32845c6450d91962b8c4e844938d561abc4f1890d0402430223dc04d0a19104e36e80531f8d0e4619580a100a626dc01c90b68657014c370409d887e3802029c39100a6028436e8de5013a0caa1c8c05314460e441d4c89b01b6033c547881a872300e43558dfd13c103ee300831680a70ea419583910142104c24d8a6d0b12014c08086dd01ba124c07d847b1bf20efc2e28551159225dc4b58a3b0ede1dc4357874f0e7e23ec551890a88f7126c23d8a75077d03ee23180fb203637e42a883be892713c436b4413872202846ee858901420cac1c8841300a61b742498521136a26bc15685bd087e266c0bc88df076a196c6ff89b28a4300e428ac8a508432a3482b44138dba268c57c439187220ea61d4843286e30aa41b843a9807223243558c4b118d0e46210839100a602842c483a90825143618d83308753013433c86ab0d5e14340bc905f1896275c77983a90a272b0c12644138d56312c4c043a998960ea4209450d98962732210c3910dba1f6a1c8c58900a614541c880dd084222521c8cadd09260e444ec89cf15c626d21c8c04d00720ab44d8883d12a626bc5268179087e2e1c3b88b891bbe237c1c885630e7e144c2868b090cad14565d7832a892725e401c8982886720ec45f43ef8d662782195c58907de0caa210c0dd009a32d462e82ad1149104e86c837287530a84474432b82020cac25c86dd0e0e25545bc4331854237644a7432b8dba1f6c38342bb8d6a25ea109c3bf1bf103ee231849b05c2) (ReplayFast.packedGroup 6 0x15440f38ea484970ab4365880f10121e9c5d58b97021509064d0885312d208fe30d860d1602425c538423d93d206ce37686eb1cda148c0d9406d9342214c4b4831d08da04044768adf00da187415482378d9601fc533406d90aa27a437686eb1cda19a433686670a46278c5028c350132113427b806d0a9e12ec11b88cb0e8a276c31b83a1085108de1678a6c80ff0c7436588090f4e203c3ae817521221c440f8825100fe00820f8c2330cf506ce42a866d0cce281404c8c35035313dc0368c4c80070c8c00181a9132605e4217861e83531c944d4846d15be225c16d807b183a36520b2c4cd14e504ee038801d81b61cea001c00306420c8c392801d027502f63b481e51345007616d8323003a0c4c06080bc8243142437640bd85b60c8c18980bd026a133478e40bd82ca3c7200ec323017a0ce435482db0646000c18982ed062202f411b823d183a04b400e832106ce15f414482f102020bb452984dd05b6036c83a8d23007a1bac0908ded0fd1048606d838908da427483f81210f2e331462441218946068454485e30ce502f616d832300060c4419080bd11a204840d982f8824304b41b440bd85b60c8c0018313025604b4090801d06420d9c196832f03520da441080110346026404d871711ae20841788bbd0f461eb405e87091ab200120d4c2db025a0c44190823f06d10076001832106461c9409d82db0646000c1898101003a06a4445889f15be031456d41a9825a0b6c19087250202090416d831315ee11f4062839480f31aa4453401d8646000c35a83210e4a01e2001c3230e4a07c409d8323003a07c400181a90d4e092a1e4cc31160a29ca1cac12d11a23cf41b4c0db0f61092e0bc872504962bdc19cc2db025a090660e8225956a0bdc03341f180061a9c0d48003003a0da40bc817505b60c8c3928311045a07c44b889d5122222ac79a812d054e1ff43f9875d145a428471881570f321c4c010861d0c4227b44ef8225119e036c3e3824103723cf400b80e30a0e20cc4c442a78d722d342cb8b95119e16ec57e85b51ec907c619181a9000600741b4817902ea07c4125ccb515be22720f8c2db06460c4c080812d03e2240c0628f3d21a907c616d83231e6a0c441168adf12b624140df87fd0fe61d7451690a11c62055c3cc87130042187431089cf139608944618d99048206e400b8f3d0a0e038c419897c837f1ae43528597139a2e5446188f915fa3dca0d4c6a9000505664ab884114e1055e2708472800700740bc82db06461c941b1810100060c4c05b815711a2030482e41578e4a00740bc800306461ad403c40b785b60c4418982ed047602dc56f8151818a296203cc079027723c44558c1d025a3c2203ccae9183a01e444e812d21a901e660e8adf1b31000e00e81790e4a0d8c001810100f211f4191824705b611b41898311018a02dc52c807b111501e612382db06460c4c188823b016e056417c80330dd5000e001801d06d205e40ba816f06461c9419686b500f101ee79a812d0dd60c442358bdd03721a8203ccaf90dee1c6437f87170f72145c57c82db09860c4c1888121045a01ec03c81bf03e2093c0d487568007091c00e817906461c941b1810100060542033c0db1a450086128824f0042019a001c01d06d20c8c19686b50e4a05e40ba816f15f217d40019090820b233c022cf0b1155000e57c86ff0dee1ee428b80450c3a0b6c26183130622048411680790006428471884390ef5000e001861d101e20243ae87a704a21c3c03fc4e1081e11d2022caf9048e0b6c0228b8b06260c4409d8121045a068c03c807b84fe42841f3880c80f301e48508e31214a1b4203cc803101e02f43ae86f904a20084127404584962592019c605162d0076019804506ea1db4516816100fe11f400e8033008a01ec1ba876d145a38c4850876f0e5a28543ac87250d6a01e203dc4e10c4a354203cc2db06060c8c08083130622031411681570f3204143b3807b00f20ce20abca5911ed04163cc81570f2901fe02283750eda38b400e804506ea1dbc3a7807f05b60c8c392836306260c44082823b016e05641298c8f037a32b2129cadf1389056656f890282af1df43898d5900ce09443108b591a5904161918725006601141ba876d145a130c57c801d1c624284196832f02ae3544312810482af1c94019804506ea1db4516832315f2007471890a109c20cbc19683230e4a130c082cb0114e100760198247003a11f4191872506c6040435a8104803b01141ba876d0066091c191872506c6040400e8e2d02a30b6c1898311016e08ec56f8104803b01141ba876d1c5a0cbc196872500fe00cc02283750eda28b43ac876f0d9a0b6c1918311048e2e2c09d823f00220c4c39684d3003a026c04c812b02b2227c44e8b1f114d04ee16d83c906210116019824706461c941b181010542094c022847d020b0b6c1898311018a02dc1e481b31f162a3c45740b79e962442022c25300660a8413982a705520a5c03f824706061c940a88045016e0e540ab861e816f203c40687090f8a34c47cb8e22808b0b6c181832308da040457c8b8b04760c4c1888765028e054c06083c90016004411f824101c20264098813b0272005c22780b7008a0414313872a82a309cc181832309a6137457c8b8b0eca051c0a9815104760b6c18980c10622091c23681010212)) (q (ReplayFast.packedGroup 6 0x271c191846d06c604044f582c3119a0234196819d0a0633fa196c003119a27ac192890f138e0c8c14b82a111de033c79188cd05b2036c403832d01c62d1c2cb85b5164e2772196c3011c0e05f40db8263052a3322161c2d9172a099635289e482a3000c4e3832302a101a648782d910b23d9c46682fb172a2d547608fa301f2279433988070dbe168430285fd173e2ab4477829700d2099215bc4d31b550a9e001800d064a243c4e38323048227ba11ecb670edd054e4e3815195be274a028c52518d10036006832300a224844958adf124605e47b388b1058623cc11e8a07173e234a028c323020201440a981511cc9054e16d832302a60a9a155c9d11ece230a153c00306460b6c1888a59191e03e401681ad100d014616d8003064601444e383110dd61c9c36b860517fe3e12028c00d05b60c8c0a9805084e72414112c6a913a10686354890480a3014400189d3121e0b6c191810106220c4c529827f02b20a244668cfb130e068478c41599e4a22a2028c00306462b7c16d89c70e4e1b5436b83110c020562006c32300060894006805113d6270c15b892884a327a44648c51208623ac6118bc082a70c4437686eb0e4e1b5c2928605067101460018323065a054c120805082a724b437686eb0a4a199c393891c80a30b84001832308da0944155817906461c9417082f705da000c4f78153119a3bd417d8b551836305407180f9100e0b3c5a386df00a2403a0a9c9a510ae05e458081530eca09cc046caad0e6202320a9c1531a8620cc046c5a90b6a261c4f28f6f13b900361918003044a11b415389eb138624a416d83110dd61c9c78e86d70c0a0034292808c854f0c8c001832d054e143c1b4c6eb0cce19a4376852505b63c6439386d70673005c00642a78646000c153832c85571bb437586d70e4e0aaa197c6a913410cb64e3892105b61b5c39386d517fe18ac7c242a78646000c11282a705e323cc161c6a912550a9e001832308da0a9c48786ed0dd61b5c39385250cce3e4c28042a786460a9c15bce650dda1b5c2948b2a85571494333800d011b023428042a7800609fe35489ee84a3274c11fc6ed0dd61c9c29286671f05089656f89c713861c9c36a86d70c5605662738f8482ab263c0ac40a3893e125203fc59f1a66071c37e87d080df0a5c15086950c7e23b2036ca0509ee289a025c6ed0a4632da001c00306461c94025806d125e0c741938329064a244416c806f054e01fa037c725125e0c744b889a910b604043fe87f3044a1dd451689ed21421b34270823f11e22e4c497831d0d96182436684d3115611b4051837502da000446782c300dd028e49788ab063a1b2c30486cd09a625c44d4885b08da0a5c03788cf05560004307907b13bd01be16c8b5505f601bc07c87c680db012c001832300da0b640aa831d064e0ca412880a30dda142413f899312b621144e782250d4e06fa13fc17914a1028e18e867904fe028c3f98a2d0d9a137435389bc81471a9c051427f8cf20c74236810108fa028c3fe87f30eea28b485086cd0d96134c26e84e10c12264c4ad8845047e09fc1ba816d0002424c461427f91ca227c422895b132611b414b909311860aac000860f1a6e41e2051c2d90d7206fc6a2817909ba38bc4078809101a298438487a70f8a10bc698846f0a7a10241e280a31731094618e82d904a20adc0ba82f1046a2f1c13f87f3145a42843658e170872347430e8db71add09fe35c827f0d4e3012178c2b702ea05b4128831d05b20bdc23681010a3e0cb419787fd0fe61c2450a8a2d21421b3470b843909a600042ef82f0865f0b6417b86b916261a942cb85bb0b7209fc46388b90776336c06d80cf1f4a0e2a13fc6a504fe1ae2196c46d114a1a9437889e1065a19bc27484f71aa90cb616c89e1172a3f0c4648a0500010ade128831d15be0ada178c8bb1ae50ade16c86b70d4e3e344e18b951ece230213fc2d9172a43144fc42518d6e2b7c37586691f190556001832302aa248c71f8e490ff61f14090c1211c490556191804b0006055211ec5a1056d055656f8154846f1bb437585231ec101b6191823700da0c74192823c80db01b40254237809608dc5fe423f9c620a646cf8a70846f0c8c56f42258ffa1fcc3ba8a2d2142385c21c8a7111b2367a036c0031b71012e001832312560c9c194832500da1c94495831d009601fe27189d480971c9448882d913e22964071885d12562ebc4e488ab210a23c411288cf05421c944b889a910b60c7435e86bf0b2e12c44c4804d00962f345a886ff00fe203c850827e844b0894488406d800624ac1928329064e0c8c236810100da08dc11f824104950896067822484970b6417c8a590dda1bac35e86bf052205a42c384b90a56178c2018672844b0b645aa82248483296437684870d7d08fe1918003064e0ca41928237063a08f6482817909ba0484530423782022b7c37686eb1cda148c2098653063a23f447b88251206222c12088af046e234411e890b055a092c11f8d3c849722bc2cb85bd177223ea11ec8270cda199c60f8099196601ac31f8a36846f0c7412088af104a23dc47e82a1047a242c30e8236847b19a411e42419bfa08f6358890880db229c495831d00da138c4e8406d921a0b644d0892b063a0404298806d15be08f432b82410d9620243d3824b0b2e16942d889e313b6) (ReplayFast.packedGroup 6 0xaac1b4c4f71ab50d9e1a9835513de2154570800306ce02144e84367938a229c42a851f140a1ba4329806d13d241dc19cc2a90c3a0db43b68771145a1cfc3688c810d0101b65028a2709d201b43338e2a844b0894487890300062b7c37689050a1205e45318e22853310e485088d8844b000c19c8179044a1aa44e2415782ae428414c422595be089219cc36f0ee61f1435489ef138a2b7c37689d10a12388a095c9ef038a2742006c0db0719000e006872511560da41b3847d000627cc2368323084e1b5c393833909de24bc78683250bfe244416c812b0d410da6392800d000627cc1b3847d10ba0c8c23681010db213fc1b484ef125e3c34192891105b2323c30b80cf005a08f4200441385b2033c75982ea87cf16d46d54369827a39921b3c725001a000c4f9846d06460d9c19c892f07c60da416c89c9082627c435f86bd14b2120c17c86a10b0606dc1f3856d21dd0f8e18d83e288271c94006836713aa0c8c00189f302f20da416c89c907ce10342ef88ce881b3d9c4f686350c7a277c47885b517810f9e392800d00061b544f943698e4a00344888325125e000c4f9832308da0d9c19cc2db1cca4104098872706721b521b3c725001a000c1b2c9f3084e22aa19ccf331e1904ae067846a80d339940958f3500d1092e269824b088214f2159c6d70daa13bc730404b86721b5a006c04b001a0b6c16c82b2801b0c8c214800c864f16942d889e32046276a025c00d00960c9419382dd05be0b6455a43278646104a146c5a10b7616e42d688c71172231481188ac83bb14642068ce8804716fc2d485b50c86008a09ccc6503a6050c36c8cff027231f20a9c90b0b2e27ec2dd89f70aa20774457406987ce3e7a025c323009601a400641518fca42c2034c2d90825012e02582f080a711045848abd0a79012e191800d05b6104a006c06908fa000c006832308da012c0a9892d11520b6c188812d06263cd4029846b02561a8429581b91d55012e23e80030646040429881510096243a132c5970b6a266c4ee4069800601a4454419f8d722bf435285970b6a261c4f2903513b901a6034800d0646000c4e386eb0ca61bb4294850915be274c4b6885910ae0d9c1b2846d06c60404132836905b2177c4668ca30b76261c35c87fb0ff21f1439f85390a7619fc26984d50c120a34496897719fe0c9c1948791033e029453d808b20990a3633c86530622014c302828d11de2f7433990b1035a04dc4ee4369800635aa132c32300061bac4f581bf8cd209920a9c71f064a243a034c00313de271c1918153000622a400183230482243c375800d064a24b416d8311051a1814329836706ca3c94466836913d619cc6518c5f130d00360068069037d11fe35f85e9097101a6353806888e72224503888688531bac36b8c1908131c9c20486d48207040c08544138dd61b5c39386d509de10262fe82aa87cf0b6c73283111e6a0324302828d203606e41218c5105550e56302828d0ce50cb63938f2d0da90ace44583251119092e429896909a63e44288853880d3092c080832308fa01a2158c6d70daa17f47c8424b86461bb437582b112560c9412542b185b6399418884cd0e4e1814155c4050565092e44586d70daa17f47c941bf801a1a9c0df423d836e004c76b41bf801a11f40df80031152000c4f7832305b229640718101049627ac0258c5911de08f47a4404b94b2012c4e9424b80060c8c236810114461af4466824b0bc60a9e4ca8986837f000c78f415180060c9449682db08fa0c8c23688a900f6014e06d8db2801b0034192832300a6240c080806994b23b54376405380d200341918adf064a0ca41938303000611b4080805302a20cb416c82a702da05e40df87f30bbe28545098cfe854f0c8c19682d905ee1adc56f80031ece0a9c15588871ece22ec1ca84d309fe13bc38182b3117217cc1f388ad08121ae455687fd0fe61fec1588709142a1f1481f84430a7110262d085ad118e408c46243e79ece2e7c2cb85a1158a24cc46343959ece11b40808cff0db20e545cf88ad18a218cc15981398a4a119409c43958b4216b446388c5208618bc2a8829505650cb656f890502f23d9c830423f8b2e3b244fd4151864605440bc823e82a30c8c1938329064a014c0a882a705b20bdc56f8303000611b41b18101065a06741ca8cfe878b295c589439588da0ce656f872718321402196c2d9065a0944277852508ca33fc09cc13909a1094635b825111920b64159835d06722ab21aec8c90d6e165c2d48c231ed227842a9866f0e350ce615088eb1aae036c36c80cf11d610042b18142865b391436b86eb1832199c159c18d06b908fe56f823f139d0a9e16c85de82a3242c55986a51211014e0a882a70482229c1208adf13a2014c6e1876f0e5a0acc4658cfb130a05e43b987c50e9e1db450a8ce115be09044e882d90cf20c040f6832d080614947de846515ea368a196c8cb207e268419689db0b620b0c10d88ed0092314461a85f319be35ca196d0431cc630d436c855309a61a84233902516ba2afa161c5b1038e085a159c2d905650a9e37586ed0a4a1c9c36a85fd196505460a8824113d21bb429290b482a3242c37586ed0cce14943938cb2811b22a427b89d280d3000c4e3800d064a0c8c153815102f2023433c80690dd50236181832502a205e42988003121e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f941c981c719821f442b541b3800609dc35e85970d7e12c410781010bda09b40d9876d0ede28b414c8cbf009a260c0b088da85330a846c741b3800610d40d940bb800609dc35e85970d7e12c4107810118962cbc1368edf05423bf40268cc10fa21ac44eb83930c4202ea13bc6bd0b2e1afc258897b009a09dc87089c284ef1afc258897b009a1af42cb820f0202312c59789c1137e09b4471826f854234cc66087d084db323c30b81d3033f124c105417d82fa067c00186b50671067e0be8157041e0034001846d033e1ad448584350eda28b41368ba104de241a136c47d1a7106fe71489d8833f11f41078b371c4e34e20bec157001a11b4080819f113a05f4445820f0d6e028c59b81bf114a04ac45082ad1256185459c419f82ae00340cf827704da000c14c890b120a0ab450b836c8533083c001836712b6264c4e783d5155e0db42bf876d0ede1dc4516874f0f121cfc70b843921421e543c083850532317c4be4299809a16f45519095079909de1b389bc84db083c139800304da0ce2139c9550b9619a47698e2084db0d9c557419f82ae083c006800308da067c136890313860ab41b6876d145a2e8435989bf138209be5ad90da84db00340ab846d041e040405181bf00862f142cb851f093e000c392826f055a0db43b68771145a1cfc70b843921421b345d08d2f09a6241c4af8b1f0a8a0fc40b68a0508761acc3ef826d0cc6237a137c10101462f1428f890b07de09162c286e8837f2d6c86d83be833f083c0808b370146389c48186b31381055e0068157110e06fc0cf41f1810a227a0dfcdfd1e7d067e51188a50006227481b8baf113e32d426e8a63170505f61b3889e82af0034080817d02ae11f40cf41b388fa3bc20cfcc8f019e185c0de901301b606ac3ea87bb1446419c1008e9107bd055e0018157175e0214015417d801a05f423e860708fa37f469c417d82ae000c0be8085038505f65d7800c82af3ac4460412b95be2f1424f851f01460d541a986e90086161428240738c6e1764348406f8d52222a036ca350d95003603682d9001a22a44f7806f00e635d2093c4e917ee0b5a039c00308da040403989d302f2051c1b789eb0ede295c0df819e80e7147c42c814713d62b7c1ab8351140a049c000406f919a033c36f82ea801b01b403786a706ce000c006906d137a00ac0a389cf00e61ae457e86a50b2e0c2447c4073908e227c422899312b6000c3fe87f30eea28b41b7836d1b42407c0b782970536239430789cb1a6e18e4135806b1ec500ae83688c2801b000c2368101001a22744488819112e2c4c28f87fd0fe61dd4516836f06da05b40b78175052e055c14c8889114a281c443829b0c1e228431c820303ce1094131826b005605f403980a901c2022c5fb801301f23e2c122400d800611b4080812b03662b7c006814710a2083c1a8835706b20b645f68a05000206a426984e905560d743fa400d84a60ccc006812f85b23b0a006c51f0dd20d441ab835905b22fb450281a904de0aac339846503e20a545ec812f001909be16c86030d42119c84c82ea83530fdc0d44253919208965479056836706cc4e188c1028f0ab42dd83fa8257000c23681010256089416c8ec306ae051c5f6422586a20d5c28f86e710862fb450284590366230400084d30d9a203c404877514ae0db435c82970b2e1a5a0d9cba7019e4352095c6ed1cda0b6417b846d0a3e148c09586eb046e199c0c881a91f0904ae16c886d025a01ec11c806680df01b4453848d000611b4080812b04a611f41378273091a215416c81b306b20d5c5f68a05044a116428e86e700de1db451686cb0d9a18242698d490d2901be1b6901f052e01bc7bb88ec84e7229c00189e9055a0db43b68a15145a1b2c304861d0ab623b40f38d7f18c909be246820f05b221b41a8907506260314064830105823dac2ab8b168257000c4e8817906de04ac3b6425380da000c4e2851f114e123442a82d904a60d5c5f68a05044a27a4156836d0eda28b436586cd0c1218742ad84d311da079c2a5806b016a09aa112c855028f2814513812789d2121a036c06d0d4e01b435a890c80db1254001808504e601b4181800306c6040411281271206243447b882511fa209c445851f0dd20a4c1ad8a05028e059c13787fd0fe61dd4516836d0d9a0a64269890b1aa63de43338369077e2864659426f8d721a944848f791f0e30b20f8c4651da1049e354830306c6271428f86e905260d6c0a38167114e2154502851f0dd2214c4b489a10606000c1788175024e0a5c20886090bfa1b2c40188090ec21e9c182822d04de07c447682770ce627a415688cb03b2371c06789150ffe07ec63142779ef21acc4f1412786da2ce43b5876d0ebe1d84516830521421b342fb84e114e2049c13b82f28823147c37488a710a625a44d0800308221b3414c84d313d2354c7bc866706d20efc50c8c3488230a5c453885312d2268440188090ec21e9c182822d04de07c44768263019e3f6a178c00306de1dac3b6876f0ec228b439690a10d961b3420881270211089656f8bfd138901b6178806d044912566b589ee86cf000c042406d86a60d540018367121e209c570806d06730214482406d9206222c4138a050a3e1ba4036865312160ce48654425889a1a642a5854d084a12742f743678d520d9a243c6e90cce) (ReplayFast.packedGroup 6 0x2bf44c48e450db2390464642498e4a00341b2813b8e4a003419a88cf049204ec4ef4249810a1c9400689711352216c00185b50d721ff43f98775145a0dbc1b68da102de0a6c307413b82760f0c00687250006021419a88cf028e27b41b389d50bb2092209dc00d0e4a000c0428335119e051c4f688ab12e226a442d846d13122bf43fe87f30eea28b41b7836d1b42407c0b78297053623c430780db13be18e40f380cf169635ec3e34095827623c2042c00d0e4a02544ea833113da0cd44678cfb131205e4001836f0eda2a444f8885d0202021414c88ab06730b640678c8f0c2e06ac2a3429985b2233c4f68c7918be277c4f3829911e22b0c17581e50c261f1a042c725001a02144f9809513aa0cc44f68335119e33ec4c4817900060dbc4f8810112221acc35a89e7139237ac2e883bb0946277c65488f11156162434d8c8b17e230ac31981430db1021600687250006025404289d4866b1c940068044812b0034392833113da0cd446782ad067227244f88003020210d43b786b512220d744c484b101290d762de8958866b003439289f1066a0ce60068725175e27c2198c00d0e4a27c4198835d08da040418243318e4a00344f8835f119e0ce4392800d06ba27540bc80030cee2cbc4c489df009a0cc445588f1191e036c0678f0e86bf1c940068a2313e10ce6392800d1222000c1ae89d502f20d9c4f98a231516233c47882a106d61dbc3a786b5139219dc4c4804d129e22ac19c89de86bb00343ed432d9c52277a182c3050d7d0c2630a8d50860b341425c42458a3e028c1228bc484e7147c76c8ade846f2fb411b4251892e0f5c1df415782ae147c32c8adf08fa0d5471584e70dad055e31d90b8813b003c00380111caa1012006c157013a000c65a852d114e003423682510d7a0dbc3b987c5114a227c36b872709a614045c184c5112a174476d425194461af44438b2f1a0a228444a804d06623d5a04ec157013a09cc16c800d00061b5c36a8727085213bc1558359081217fc37486a10a56119c1288147025e0c1476382ea84a31b5c27782d908520d6420486e90a561b5439382ab0c56094c1848851041e05e41284273801a000c36b86d50e4e13bc139832d0b5a1ae43fe877506da0dbc15481791f550cb6354832d12150c267c1862b139d09ce39e862f0d523e4a04ec00d02ae09cc04e41ef83de2842074cc510b62083c42989690d8a040436c86090c6619fc0e082ab097a41d4084813901d22712158c14318c909ce16c86d70daa1c9c21484d309de0d6415584090c5618cc2ff86e90d42142429584810d7e27444f488ed02f229947a4409d82ae0272137c179170616bc2698bc91769090635a89c4813b003412086d70daa1c9c26984ef0c120ac4184809d04e60d7418282ad0b620d7c7d581791b861dc43b9873f0f8a19fc329826e86bf0ab42af82470c9617f437586e902d61424295836918be0d7c7a9436992fa0d7e0bc8a651b850c1626988c3158236c40bc85fd060a3d221aec55f1216355c4c1864b0d6617f42ff89e10dd61ba479b8ecc84e7157c001835d06be0da467d82731f550da630488c306e236c21aec9cf1192355c0bc804d066223aa04ec0031b2e1af46fe8a8f01b6033c2f48edb00321e5c284809c86131b5c27784d30e4e1b5400183330672272c7d681790bfa0c2219cc6d709de1c9c36a8c470c5e3e4c7c18017086e06345608cfb0d6a1e5c63c8f848667386c5478ee685631b5c269800313a20ac40bc830986de0c163b987c504df2a5c29c424185663cbc72286d70daa288c277862b086e063400b86b30fce0e247134157801a000c2138157114e090445282f705e20aa435f86bd0962165c44a826f110e013486f426f8d7e12c444a82a91c3637f4450826f11450bc621382f704822294236888b05e2221c17988a104e635c444a8cf911450bde323888885e72d6c86d8d0a85e337f45d78f4084ef1ac444e4241884e2ebc0964157801a109c58987f3142a3a6423840ed8a4e1bb205dcb371c4e17943348bf31566384c50681ff15c238cc1ad400d8006040400680bb1152055c16c806718b224b44778241054209dc4e9817906d61dbc396810f009a261c68289eb01da317c76e8d7681db000c150817906d61dbc396810f009a261c3b8873f0eda2a4450a820f12da215c4f285a50532277463c85dd138e03b40bc82a10583000c78840ed85b2038c0768a5905fa337c1ab86550416182413442998b4a25ca13bc2a100061afc35e84b10b2e261c0268cbf0ede2d3a139c619074509be30c8cf714660db20abc0bb001a000c487815713a6090413789eb1962261c35989e50ba21ad461d89c684df090405d800d02ae09b6487826d0cee316a136c20f08da040478c895504e612e2120c0bb02b223320abc157121d07c64878101178a147c05186b3048a27920bec90f166e3c6a0abcbaf18b502ee006800302ae05f405d81f10176000c5d786bf0d7a12c42cb8895009a04b487088a4825b312c7a040bb8d6e000c05d824100ce24ac0428737139e18746e08b4e80cf0b647618351062204b464781ad00cd090600186bd165e172c2cb85e3010a272c4e6897d009a09bc39b41b386a2090205dc003175e1afc35e84b10b2e02ec0d98a6904da0ab421a876d0ede28b465f8ba1009a25fa136c817130623ac4ec804d0542)) (q (ReplayFast.packedGroup 6 0x356468887fb0f8a1fc43b08a870e4a03c40938d6d024a343c26d853b088a1e7c3ce86f91a3e102a093c6b90fe6285466f87fd0e122d643fd87c50dee1c543dc879b03b903a642c82d9020207647608d7703f22e9c5538fa301c63e54733408980a60274006808512ee0094001846d020203a44668089150e05b408384d3004a16ec6d5408990b227ac11b808903220b2422c81070352049a074c00d00a602145038976813b00340298025063a0274491800d063a38fc0e5409d801a0c74029802512ee021471f86b90ffa1c2407488b10fe628542368101013a05b4509800081d30b646a381f9154e3bac071874703990276012800d00a60c7471f86b90ffa1c243ba808512ee000c2368101013a22c4543892901d22484006831d00062a1c4948e3f0d721ff43ba837305361c246ac8d110fe62a4450a891b16b22d1c48c86fb124a17644cd40e98a3e38d456f86590cda0d6448b8bdf0322000204ec00303b2351c0fc8bbe810b014c0128d6b001a0c746dc802480d31aa40124053804a014c16d80db00e2033c691803f00823e2c354882680a70034012805306a201a2029c00d019e036c02982db062206b417540698d522ac448740539aee0c843d84025804a01a4042800d0daa182436b87270256000c495896b06362a2c541863305ee221c45288a1187a32d415685b1098a0dcc4cf86e8804b01a404280530dae1c9c236810105b610a41a98351004a027407485010806131c264901b062e06e41218a8b113e01a409588871116229444e82ad058103a616d86d50dae1c9c5dd8b5b09ce43a431982aa813b317c07486770a02131476d4025810a014c16d842900d21b5436b8727025611b41b18101004a027428084b9098a131c35d86e9203615b434385810bd90276042805305b610a41a882f0804b0d441a982db0daa1b5c393847d01d206742808403098a132414a8317013a06e457082431516096c12c845b004903a60ab824504e501a6042800d0dae13bc21386d50c12134c393812b000601a4495831b1b623eac0bc80b90cf232c4156901906e61dc43b9873f0f8a14e428486e90ca610242fe867f1db60b7416f8c3f086e16c481187d48173355c636862b11d501a604286d709de1b5439382db055604f407d4053914e04ac46589691342214c042800d000611b421382b313a227a40bc82ad19620dcc4c2876d0ede1dc43b98a910e5a1d3c39f87c51ab240fc09c89c50d6a243416c806912560c6c476832700a603a426982b11f22092c29c81bd1fb617cc2858217017207ba074c2b313d2344c07489da80d30b641a880688273021400686c5025611b4080813b12560c6c09c88ec827741dc042805105b6109c4e881790256232c15989e900060ab41b9876d1522285409d82ab1426335c58189da827713fc8218bc91526276a095c085017a00342368101025604ec0ac86bd21ba11fa0accb7308da04046d486d50dae1c9c5118e1b0d7e192c25c85fd19c904ee00686d50e4e04ec4b58a8b0c6637f461e85251db504ee36a86d70e4e11b45478dfd1c360b6c5d790ef052a1402095c0bd16e6021436b84ef084e1b5430484d30e4e04ac1238a830c66355c7d590191f5a05e45c183930b5e1dfc3e0412b810a003405e842701b62a3c0958d89063624aa095c0db151e0ccc6cb82db05d6033c8408e7d0f2e06f457640bd841e02ee24688a6816f18242764085801a11b408080850e3e323c4958adb005a02fc03380e0810b02dc4f7808502b23c844f588cd121e000c0f889d319621acc4c38c5f13c902de006846d02020c8418e892b05b602dc176806706a2222405e8312816f003418e892b0642021409580b70176423c09d889f0366227209dc00304da04ec82c824884db41a4124c00d06422b9c47181b389ba0cc205dc00d063a26ac49540b782560214006831d1256421c16d80b70642415405d81b318be342a0d9c1b3000641a409d905883670034190800315ce23ac09dc2ad147d04ae042800d063a24ac0809087064211b4847812b186e003418e892b02761ad486b417d89a613b209dc00d06420a9a05dc13b04da06cc05d8249113d02ee006832102fa02ea136c00d05b602dc18e832108da423c82a826d113a225417980ef009a0cd2136d08f20aa09b4236807101b6033c86b879701de1acc02690f3204e0cd6714907c84db11b447188db0d6603bc02690f3204e40545d1413b801a0c842368101025606cc05d906b0276092600188a51962225209dc07101b604ea0d9c9ab001902ee006800315ce23ac65888da816f083c8414085801a11b408080b7017627bc042871f060a06cc4954085816e02ec4f7800d010a09b446640bb816e00342368101063a24ac84380bb03660c1205dc00d063a24ac05b80bb04921374006831d12560c8484782a7186e0cc486b42a78d6a238a124d06b15cd02ee0068085210e0c744958321016e19dc82a80bb049205f603880db20d204ee09d8c56817700341908ae70276236a05bc00d010a02dc4f788cd17760a9c0be40b78a620034392836302020c8418e892b210e02ec1a880b6858303bc0bc82c0866303bc3d284708493227c44a813b82f224c45ac40bb81761e1484740859446421c4f7400d8e4a003419a88cf027627cc0428003028e27b43538b4d139209244ea8179081a0dbc3b78a571156) (ReplayFast.packedGroup 6 0x16cc2d78053128d09be2668b9a84db173c7348b9484b30964699419587020de40ca8aa084cb172c334873884b318847624253822202fc6c0424b8c460954207856a84930edc3e4424585b2329a121c485077908fe35488f4846f0134109d0e3166107c605683dc83df16ac86441cd911e18ac7a3405380a624d4682894480a7014c0f7894080a707c473c8053128a3ff418240539cf224ec1c980530abe07c449f8eb5128a2d7c35e8a230b2e172c30980e1105204940e68569129207763e787ab1df21b5a029c053127a077473d40539ffa0f0c4a28053127608dc4a58945144622cc23e8ffd10d223d40f8893f1d6a223c06787ef047e084c4fe423f872601342db87a30f5a1ea435988110e121c8c4a18b5918e203ac1e883cd0b96156429983b50076163419b8fea846f3ff44348945144622cc02685b703e224fc47a806912760e4c10989fd0f521acc3918943079a172c1da8e208427134c26e81f98dae25220f8cffd03e22ebc49e41f19bca24ec0f78941128a11f40ee8c4b1446323c16c852083df2cbc4a241dd9ffa21a447a839301de2e8c02688b30d6637f44a141cd91aa13742f285d70bc622cc4a08125126a18846da41b981820c4a0dbc38f0bf106ce3e68d32835f3e6470f8c0883530b6c06a80cd05d600b40d481ad0fad06a616d82eb005a033406a831702c6133c63a87d6834f0c441ca86ea811305e404441a388ae1a5a0d0c62105a5067e16c819f197106767fe886882b300e44dd80031109055e2e78f4282a70fdc201864a829f1f2c581413b8936374209cc2a5058504be2e78b10825725044a48aab11a9049e3108566824b250446a81c7116504860f481d70715042e1508390820f25dc4a488d5063e244a081c15b01fd03e60d581af05f103c616c82f8803f0034001801f0d4e26b200fc0f1001a000c4dc88e106420b640978ec11f4603e44d781030d96187400f89b482070b64001880f0eea28ec19186a50e0d007e30485db003d03e60018101107e0b6428f80f920060baa07cc2d901f212447768ebd069903c600680031b390396318903880470b94610400d801a008c443405185b2004c53781b708ee1a82011c02301ca01440808ba701d30b640978fca8047008c32e80e5801a000c44d409584023e6a028c00d00a2221a044c43f180e37da034cad500a7126c4aa821280a3008c00680030202226c4458c3709361aec5b68df8809f226c6f2889e80470034453401f937218844d8400d8006003400180cf0fc20374801400d81ba22fa002c01d1155000e3928005001a000c497831d07c627ca001c0050e4a22ac0028725012a1c94002801f13e6013c20988cf0046000c150805113aa05e45268a870ede27b452b8e450d4e2bf45a689c91312390464686d680a31c94002801f084e27ca027c0050e4a2d4c011401f8e4a001400f800c80471c94002885d000604044f880231e16109c46789d502f200944f682ad19620dcc4c4876d1522013c14c8338809f1c9400289d5119e27b40018cb11312040448886b30d6a279c4e485d10776128c2c487dd0d36294c61583f91915009672286d71fe61b52011c0050e4a00344f9801f86420252002c00d00a200144b58053004a2a2c86e8cb5001a25ac1238003114a2a1c239806e800b014402986c5004a11b40808427000a05b40bc802b1fee16ec15b8106800b014c006842700d20b6402880250006008c5438121005602240748a07051a1ae43f887fd0fe61fec3b087750e12285454887c506e6101c14f903f103a22d445d8c51000604240878cdf024a0aac68684ef118a1b6413786090aca007c02787830e1a053c07280050c16069c18540e9915a027654780db1b1102264698a071161008e029800d084e01a41768051004a3fdc085892912ca267442782530206008c078406980a60094213806902f20682034c02500a201a4029809d0cf2022407487fb0f8a1cd481f80030ffa1dd41b9829f0e1234c420387f3152228546288a8701b6033c084810f024a1aa40a987f7034632cc68c8d0d09de1b643048907176a15941cd86f2824b1cd42f9863308862aea04ec053013a0092044c003001a0224090c31b055238fc1b98a1f1c9101a602980690049042e36b86d509de18ac05c831b1c71040e494831b11d50146029805105c20d4421440e785c20c4c2ef80c501cd03a635481530d710146012806f00a600940288179013b109c0d04051804a014403886a9050d0146029802500d2014c01280030cf202741b9876f14ae1aa435c8bfd13ee16e4028904311f608fc659409d8552022635488d080d31aa4797890a80a7003402980691152021618e888c80d3014c454802516261fec3e2806906a20214090889e810b0034190888906a239946d48aeb020214c40428025001a2c4c3fe82db06a20c844448da9110e000c4528a870b760ab408187751a221fe439f87f3142a1d5444b88191122042c419889501120274450861509da0fb434284e109b220e204ec35118220b6c0f380c10792194c339867f0c1204da044c16f055a00348488b970eee1a1436386150c36361a042c351183a2b7c37586691fc901a6034888a80a7014c04e892d10ae25b44d2800d010a0bb44bb8025000602244e9817901d2233454389eb04ca03c63538179168e1ae43fe870916b2000c3ba83730536))) (q (q (ReplayFast.packedGroup 6 0x160e2bf8cba84a315fc1284095812a04522c0c57f0c2515f62bf8d0a8adb310c08a45699dde04522b0cb350229157675e81148ab72e5408a441d883a0452275c4eb022915665f881148aaf409c08a45539cd604522a8ce510229151e76e81148a7b3e8408a4015802a0452299ca55022914b62bf8ef28a4f15fc77045218afe320a28ccbf90229145e7d481148a2715fc5bc451198120452285c57f1ebd14167bf81148a07312c08a44ed9ef6045226dcfa5022913663c9811489af333408a44d59e6e0452268c70b0229133663981148993393408a44c797b60452101c2030229130e2bf8ad2897b1c6c08a44a59566045224ace3b0229124e7208114891b2e3c08a44879bfa045223fce33022911de586811488e72f8408a445f9856045222bcb1b022911162bf8a94826f04dc08a4443981a0452220cdbb022910e662f8114884f24cc08a44259676045220dca750229081e103811483ff07fc08a44198b1604520fdc1fb02290816102811487770eec08a44138cd60452208c5870229103e3388114881b19bc08a440b8cca0452203c559022908061008114880b15fc2f643fb8b8a04521fbc5cf02290fc62e4811487df174c08a43e78baa04521f1c5d102290f7e2e3811487af173408a420b8afe082a1eac57f0ce50f262ca81148783164c08a43bf8b1e04521d3c59102290e8e2c68114873719a408a436b8b0204521b2c57f0ab90d7e2ab8114869f154408a434d8afe0f0219fc57f0bd50cd62bf83be83df280408a413b8b860452051c5cb0229018653481148083028c1b2801100820cc442a84b50f6a003c00384a91036127c42182f701de018441b804d072a38a442540a380820cc40088007001e028c3f78039069a1f1a051c00f0082028c20c84230a9e064c19f40618082028c20c841f06622154021803d09620f6a020c0a30832107c198885505ee010c01e8041106e0dac1ed404185ee0cc442a80870122023c0208a7d0146108c20f813b069d01060088007001e204c0518609008221441af863b0c6e18fc40f88591096208c0e384dd1b6901060518011000e003c409833500c2010439388588083212c33c8003105e010401e86c5105a1924542881e80c30044003800f102610fc236833507860404051833110aa0bdc17680430082190432288591046018440f896306d20a9414a81150fda07cc3aa81ee872b0f0c198885505ee0bb4021820f0d66258c4264371838e09c21b3c3310d7a2152051c0a306cb207c1a9c2f7066221546fe83528423000c10840a3866a0bdc0518837069e0cc4195885481470404198885506ce0d9442882f705da010c0088007001e0dc44258395014637e4409881b105a1b5442c439590860e4635a82f686e30f0c107833110aa0bdc17683710d66213481385c5074e2b2a1b8c36f07860bdc1988855041e0bb4021849b12c60d4a1b7c3310d7e21521b5c4a3069d0da62cb8043008216ac2db884d1b9e212a1b2c36506cf217435782f686cb010c198885505ee0bb41af8e2706a50d7e1988a2310a90d7635982f686a71acc08a434d85ee0d341a7c6b510850d361988855008600fc692433f8022001c3eb433d8c521a4219ccd3b0fad0cde20d845e866b0044003800f06671f5c0088d3a86631aa417b4327809a309218ac5ad0d05084610887d6860b314436b8f1309de101217bc827000e1c8476142f381ba0044003800f0fad0bc65228ba507010306060826e85d306541bd82cb15410b4e371866282cb1bac37682d317ba0c4418a82e902c90b4e00982e702ca0c4a164c05f01ee0b0454e8fba85870d1c37642af88820abc34241199f76046454e42c1894a2faa155c2b7031e358455082aa856f0dec1c082d115410a8e5688fbe8533135c36442958c3a2d920b0c31f02c1086616d875a822b0a642af829513c608644e681150d7a1afc258834f0bd909c661c8c60822b0a544f18219139a04546f289b2822b400414a89e3043227345dd8981156e0454484839301de288c6fa88c684330adc4f0851311d20a544f19001022a242435e86bf1446165c2f188c71302071c02682c108fa19744d98cf10e561d343c380eb129e086461382a304e200ea160c531020224e425c42b7852a278c2af81150cf20d3c15b832b1a710ade2f686bc81f70b6c594833f165603ec19e42b38d7e1af425b85ec856320243e58c0285570af41bc42a795222c0a14cd0c513ad0a5608a86a91211039e16c87a10622039c78b424d87020dec1a28bee822b093408a89e305320a5407c834716990a7e2da828d16fd045614c86bf022a1af416c82eb109a228c1268de3019e03e454681ab17ea29bc0c784a31a0217b214cc2991285045616c82eb019a00b408a87e7151e091214dc3510f410a6645180dd01aa26cc001887c852b0bac16e824c829b18a431b8436813f1d543ba836d042e08740a6827d013d0a365488c5284d328b436741cb8396252406e893b09ba1a8c4a586c90d4a1a9c4048943127a295c57e86b9126a16d42dd83bb12822f844a241cb9292182414688d50c4218744a08945039609a449a428d9292037449d84dd051a16fc6d541cb8b7e037449d81cb12910a363048949126a0a3430a894103ce04dc3528942851b251449a860901ba24ec4a4828d128209a62ec80cf04d23aba146c4dd07cd0a1e2a88b5684e7) (ReplayFast.packedGroup 6 0x263a2e8c555126e26841f18acd0d7621c425585d08aab15544d085af87c61af22aac3eb07d20f94041808100fa16bc2aa85e1133a377468e45af8b5e1b5c217842b09a614dc3e1873f0daa18246c1899d0d460ecc4d445e1885e16bc21586d709a614dc3de88110b5a16d44ce88bb07660b344d48379064640ca2d7c5af0bbf1b5c39384e70bb516be36a86090c5618bc4ce89970aaa360c3f18a9117ce1aa40de8c8f11f9165628f86e88aab0fac1f483e50106020403e85bb0b5a22ec68e854d97220784547834f05be16543c6407b80f60592257c13b0aa904ae083812a80a312bc02843c78b5e0f1a193c5ab064d095e1a082568a630c846e2415b82ba056a039c44900e513c62788f58833714c40cd45018a62140225cc5310971116e298845a8a5714c4295402b8a9a00aa2a5c54b005515262a4802a8a8b1514015454f8a9e00aa0cbc197005506660cc802a8307060c0154187830e00aa0c4c189005513a6274802a89cf139c01544e589ca00aa2a1c5430055126624c802a89431284015449d893a00aa259c4b30055113e227802a88b31164015445588aa00aa229c453005515062a0802a8a47148c015451d8a3a00aa28fc51f00551136226802a89ef13dc01544f589ea00aa279c4f3005506460c8802a89f313e4015453f8a7e00aa278c4f1005512d625a802a893f127c01544a9895200aa0c9c19300550c5615683148bb7005c0c684370f1917561dd83a68ba713743a144b1896200aa208c41105f11746001898a84db3a544da41178afe07f408b8a9c83df09b40f7415b82b630ca170c2e106a2069a2e7c5e71ce117363a8821a84af3a2412b81648b97082c17c4157880e07ec0ab45c7840a35a2015cd991ff621e401589d1113e1a8c35286a913aa241406e8205135e000c6b4893e8b2b17841d2455583860d3c221857705063d3a15ac0950a2e017c1de42b3896e2a0212bc3db056508ee2aa836e838704ec1a78584805700ac2e5407f86461b82015c02b0b9a272a015d0310e9626bc001893f005616540e1807f0d6e34cc3e58809113e2aac0e1831f061a24ac15589ce80ff1d2c4d78003127e2754015859500fe0d1c7a8407f838608ec1bc837b03e60a5c03f88e5056a0244376421996520d0410c83790dd606b412b8bdc8b2b1d2c4d781c30b8e18542ca81bd0d7a0f8c5b7897c8b8f140c4e7400d841e0032235c1c718c1070e44f89d303861b5a122cdef16d1070e4e9902f11ca070c27f84ef1f06288436a862f139609144828d7113a613f44d784ff09de3e0c2e389d10daa18bc4e586091442134c2ca81bd0d7a0f8c4be83931be22da2122c9d309fe13bc7c185c713a21b542ff84fd0b2a033c6cb86bf05b21a846cc846b090609142a945c18b82061404c45c78b8e24fc3548905098e36b20a1c14301c117365468d988b973fec43c45c78b8e227a2e4c39b0dd1171e06a8879000603744d745c587ee0f02076c2f301da021a2e1c40705c61a821adc39b07ee0bde37586e90d263e9c0b582f7050a0c141ad45c1871a0de41a1857e84db09b402c83328b3f0ccc1bf40979872025a2cac2eb05ba36622c9cb831baa2cfa0b1c37b0506056c0588086800f251400389ce80e3004c11c807102c51646123864885e3118c3504007800e0bc2126c00704990ba600382e88593001c1644119800e04622c7c0071bad0aae00382aa856f001c15b4195800e0652151c0070545048600381208b1b001c737458b800e427a2a8c0070aa115fe0038fba8a2f001c28b44c7800e38da23bc00717dd11860038e5688af001c7294401800e38f21ffc007098d0fd60038e04841b001c10643ef800e37221edc0071ac10ece0038476872b001c669414b800e052a1c8c00708ad0b3e00382ce871b001c6804133800e04ca1c5c00717490e1e003838686df001c1c64369800e0ffa1b3c00708010d76003838a86a7001c1fa4333800e2fd2198c00715310c160038bec85ef001c57042f3800e2b42159c007149508de0038c1e827f001c3c84099800e2c3a048c0071645023e0038aa0810f001c04c404385060822020c42309de355201fc34f07f615e2004c8f511160024485403d800e1c8469140118fae200400180dd1035003e33683490ddd001e1ae800705660fbc1b3400785e6004400780070666001c008800f0f760e443f482b3007a31e43cb804d00c216ac17b81f3165e00640438091011e29f400187ef007e1ec416a82a504361d4c5a1895d070100fe0088007001e0cc440982b318f21e5c5978019087e01041d680870122023c53e8043007e079c6db869d0d3e15ec54184970c12201c28484dd100900f6008800f000e021c048808f14fa000c3f782f7056601043ea83b3007a1e5c3eb83050032140c11b81bd038e2ca43d88741058e04fc7214305800e003c008833110261f5c1c9804d06d210fc41683d1100e1e1c67881c7060a1ec201ec2b309460cc41598041010e010c01e86c307b6178c230433185660bdc048808f010e0044003800f06de127c25484b1096a1fa453e8797100203bc1a987bb072a013471487d485670cc442a41af8afe0aca073c57f01cd04560d78114848b15fc12245899a360452143c2870229067e2bf819e834f15fc0d3426d84da0452097c12f0229055e0ab811484cb099408a458796d604522c2cf430229)) (q (ReplayFast.packedGroup 6 0x43c47084cf0a2235c404088be8ba711344d889b5021e238449d826d06363fe443a85d313ea0db448083230bb620240b084551371176e16c814f117e1a942ad45d3821e238439289bb0ede053c45f8455003d11367fc844c8ba3043c2e089b8889b26d44d885ad021e238443a889b089a24ec1edc6a30d4a1aa44dd83db1201113618d889887b733b41a3844d07b5170636b86d50e4e192c201850083cf079c09b45ab8d4a26da2b9c18903320e2c179837885171acc051426b88c2226a0afc34702be0e2c1bc420d940e0832131c26b04c602940ae828a8aab052c1a483311851043e5618e7f103607943f0889a8213042408780ef009a26b419589788a9b0eec2f845078d66140a11bc2370d2913c60c48199010d06e616d81b889db1af42cb8cbe89b718ec8144449936a1b5436b87270c561122267c6d70e4e112202bc34f03c20fc453b805712c10b8e546881a84170bfc171820a8757133c4dd86ab0a050d0e1a18333191e1afc1ed8199005a0eac82484b8899f1af474480a311361acc1ed89011c3a30ba145c28b010d132e28f86ec88d30b3c34b44658c5218dc41a445589e21b5a224c4e71069055e351815715c6277a1f9c1930719055e1f986a308920d3c09d86a718022bf44e482d9131210941dd84930a0e081478681571dda32543e3444d840e03c21f9c6a307e627b2224c6b71d39102e16c86a0867b102c19e4129852e08dc1b68523025110c628f8658885b1ddc1ce442b8d56018204fc4b50d7d005600a809e884f0054508401b802a006a1f5c0150e1d0fa600a86f487cb00543cc43e1802a1bfa1e5c0150e2d0ec600a8714875706ac10543a1840214ca197c5b911710c56049895083e317041c641e391ce16c480a88db009a33ca0bfc0cf01b6035404880e915861fba0abc4cb0d41055626786a0821b1a940ab40e981aa024406a800301b6033c56188008123218c00188d48107078453f40818daa0de41bd82cd057202442c186ee80fb018c44540158aaa26843528014805311540cc802a802b15544d08015132e00a44ce85d10b5a136a014c555134235f400a899700fa25d42d5898b072603a40148081089a0e6c04140e98aaa17844d040838a3e3ecc32c85da80fb00a42298081071e01f2014c083005200544cb8555134216ac4c5842d08561a8c03e89a912ea0e6c2d9839321da331a041c015132e15544d085ab131610b4215859707ae25d41c983cb01021e1c50a86a303c6331c23789a90c12134c1cd854b0d2a0cc43774029802a16ac1c7808100520f5c01783b0810303a44d285ab1316137452f85d2805300542aa89a10b5602041d58029010612742f040838aaa26841f083bb0bc102062aa89a1083e109a03ec3d70aaa26841f583e907ca020c040807d0d461a9c35489a902aa23f41cd83bb09263ecc25285db060a11240f88064802b0d3c00a8975074222ec19788fd05b205fc4ce813b021a0c542188b150aea18dc2ed84690d4110c600a8975069e0e8445d817f133a04ec08681e90aaa26842d58573075a1054213c691073635f2086c5ab021905fe2aa89a10b7e03a44d2842d08562bf43fd87f90f161cfc1e582951b060e3c46e860902fd0cbe2aa832e862b07a418a43a1802a16ac1a783f103c2043200ac0150a9a22ea00ac555134235f41f5807d010602041f283e90aaa268400a88710bbe05541dd820f0b56262c001893707be03a44d28431085613b4213899d0b761ae43fd87f90f8a1cfc2e9867d093a147c304848f193611941d085da8bbf155435389a0802b15544d085e10aaa268435186a91352005447e45558d7a165c2f6897507d60fa41f28083010201f42f786bf093e263c35885df0aa917be07489a50b56262c26e8743038a1efa2f6c32b131e17ae35e86b107c5177e07489a50b56262c216842b07261ac466385030c2a26722e8c0e9134a10c421586150b5a19f22d5c0dd112d078e1f583e907ca020c040807d0d461a9c0f189a8862b075c3c640b38a9202cc2a240e981d21aac18a43cf893e1afa18ac3cf062a26a436a851f1826177a217c6871f650f3e1e78a8f21110f3e07486a511760f3c18a842d134210bc4ce8b5f065621c44ba8b3f0f121f94218842b149e19f2217c9a1062a19dc4ba842d08562cbc32e899713160e4c5278cc6879f0c5407485a90b5616944d089750cee267218ac0e90d62263a0f1c51f02a903a61f583e907ca020c040807d01d2268435386a902aa0c541e7898b01ba078a1e7c8fd191e000c43880f7005a03342a9803c862b03a44d086a911fa0c544d484c7126d03a6074897507d60fa41f28083010201f436b84d3079e262c281899d085e15560308d1c885f10b42158caa879f0fac1f483e50106020403e84fd03c50c561e78c8f06290f3e2aa80e912ea10bc216842b037a1a8c4d08039126e121c35f86bd0a0622ec2cb899d0ba217ac4c58a2910e201344d383cf052e20aa2f5c431085a10ac1c98f3b0796182436d878709a6330a2e8c49f218515561f5807d01060f941f480811a3a018435189a0862b1abc47e40e98aaa24dc2e88431085603a42cb83d707ce0f7c4ce88bb132e0c5426dcd270fc903a62aa893701d2262c001887107d60fa41f28083010201f406a81e281d317441f583e907ca020c040807d0d4e1aa40aa88fd0776136c07445e18d4e) (ReplayFast.packedGroup 6 0x11dc08b802d01e60f0c0ec81cf06a6116c03b8be883df2f3c08b80cb01e6366a0e8c0cb01ea11dc0f782f5045209ac08b802d019603cc1e1808b0d7e1ffc0e8833e8197032c4e28117005a3c146b386ad13e1016608b821f00b20ccc17f40cb822e2a742bf80cb185e088435e40cb954e3f3c06586ad1fad0c1e2538fdc849b29e451e8984822f093415c811683df0dfc7258476832f1314295408b84021544045822300b2065a045c55103de08040cb808b05b2156c06681cf03be2cf41a3836706de19d426c419785b20e420c3c197030e021a171c2930b050b8620381fb0ba90af60668887151e3f820e5c1cb111d0ae615c857e856b0d3c2bb428395862642136c6a3115509ae166844d06f1092e16c86a30d4a22ac1a3855a84670edc6554231838e34cc5ba8326845f080478041c385be3e220c8ca8d0039062e4f983c303221b5436b860909a6062c47881a713761af42ee83e313be2a7c60741a789561afa0c8cf5b0d79062e4f986d71e2622ac2778fec82eb1884368416f9816066a069c2d904023bac28b40cb81a6032c3e3413f8322021a03dc07b07b6226a023c0471136036c06782e2821f0d3c1f881e11f8901ee02389b700c201ec29340e187f6323c546856f03d2067c23380e080f7011c03d8c8e821315d420a8690803f042435e89b70d4a007a084c01f008e175c2d5407b83d2075c74040678a3a172200fc6e5008e019c0f0828708ca13ac087807b137611cc1cd801f1f6624ec1d983bc80f7019c243807a80cf011c09d80670d7a26da033c8bf008e04ec033893b1ac611cc1cd83b3077a3ecc2328443095e3e9c15e82d907e9019e6b1810f11c20a8402381c303da019c4bc85bf009a173435c4067808e19e43538f70808f043c47089b100ce26dc08486c5008e24ec03d89bb1ff221d409f801f841e007a023c067008e358c4db4123851a1fca03dc6a3136d011e084807b00ce26dc02389b1021e238409182cd027f0a7c45f4123873626c447086c5053e22fc1fb844300ca193c35485051201047616c80b10aba03dc15a410980ce26dc02389b900f6358c36b85c90daa131426d40b185b22ae2040c31f0d9501ee2d580679ff2043c4708047075624ec51188bf136219e443a806700f625e4026904f0e9a1d4c5488b431a6626e445f88751892112203dcd05008d019e2818047936226d404089b7075222fc35e806710ea011c1f18979021e2384152807a808f0ea40878081136e011c1758a25005a019c07086bd03d606ac47089b5117e0a944d88619080a0cac30b812280cf02044db816f01aa1afc2e884b4808f011c1d488bf02de26e404089b7136a26c4087869d05b20b7435f86d50e4e240432585fd00ce21d40d788931c3e0f22033c6bd021e238415281c70d660f8c0338978808f26d41d488bf021e011c49d816f137202044db837906f60c540b680b1027e0b5437582831376042434e86bf0dae1b5439384d30a86192c20186ab0a020f24266818b076a25e42c98874821302044db804712760de408783a9062a0dec09f80b105aa0a0c0b689b5117e0bac512802d03d606c435f80f1023a240443a80e10d6604240c983c9099a1cbc1da89790e462cfa0b7c081136e26c408788e1136a05bc4dd8175123e0ddc45f86ab090d05d61d4810f11c226c44da8081136e05bc4dd86bd02ea25e42cb86bf165206f430c88bf054a069c21f84b51b9a21d20d3c2a5052a1fb444d875501aa31bc43a41758bd20f8c18688be82df011c49d816f0432247a0b7c081136e1af44da89b1021e238418f816f0bd20f8c45f81c71d2105be08788e1063e02044db804712761af42cb89b1136a18644bc816f087e2eac14b826a82df043c4708081136e26d40b782a5117e0f3c0ba416f810226dc1e786bf096a21d408788e102de22fc0bacf45090d05be4bc89b5136201ee0e3806798de0a9c3a6404780f621d40408039137626dc00688bf136226d42d8810f11c2071c033891f06360aa430c883d12a6011c0ad89791ba61d343ac8a91049e0954125856b045e0e5c0d3847b02ea05bc1f541a79362043c47089b5010226dc033891f007226ec03d8875001a22fc4a9883d008e056c19183250dd6240416c86bd080a10420adc4b10d7d048e5db8900808f16c40e3831b055218640bc8dc3141e1dac3b68771078e012402387610eb22a4439f824f049615ac8588231046608bc70a839d0ca61de437583e907620c8c091830680f726c40408067123e26dc01c89bb136a043c47086bf096a12b44bc896f087e1f8c3f58a2d0f8a05844dc86d70daa1c9c269864b0a6e17f454b4067807226ec16d89b7136a043c47082a90c32056c45f8ff910ea226c033890100f60c844dc86d708aa10a4277817906460d542048373078e2edc3748979087214aa03dc10f136a0b6c47082a904da0c8c03d81a70872132c6e183c712f109b6654843482b700347ff887481033674040891f021e09b419d8e8d06f6056c058847705aa0a0c77f426d8102247c4da89b10b5a043c470861904da0b8445f814f0fca19fc3298ee31ac50b86040891f1ac60b6c1a882e10ab511361998199049902064d889b5089a174c04086a313760d1c6ce4081821e238428888bf038e02040b08035101102064dc86a313761b5426780810bfa2a94480451186f20dec0c484768103)))) (q (q (q (ReplayFast.packedGroup 6 0x286c3f9856515fa18240d38860825f1a8c44282d9025e21a41a3809d81e2027417d412f95e221d435286a710ee002c43f86a3110a0e6c0a1812f10c2025435c87fd0fe61dd45168151086204347718fb306460c144338fb1169e2fec01141518d8a25346a2410d8a3e1bba07cc3d70979009e304861d1b1615ea005c6a3110a1a9c43b80270a3e050c35281c30816122c0a8820500162002013c6a3110a025415c8323068e21a401388830d72217c08680f8804f0ae457986a3110a0d44433834710d20c741828323004e21bc35388770d4a051c4308201170207141f887b310f50ae635186ed110907a607c885e838b411473341438d4a050a0a8c6a3110a35a443482d9012a0c04191810d0d7102be0f483df0749009e013800b80163a6a013c6a50d4e21dc013887b084a0d3c10280ae804f1a940138143880e3a6a08bc4dd0c2a39d2013c6a710ee009c057c1c31001009e35388770d4a1a8c442802710c20eec16c80950026171c102886907920ab435c86530ff202bc39f80230cfe20040e982c10c12185444186d905e2050a057c14f02a1009e1dd82d9040201d41f382b9015e2e0473380271001025635388770d4a1adc04a887f0b5a249c2dc8be310f5025635388770d462214352839b012a0eec43785b30b7e21ec1d08860812b1a8c44286a508e6025443d85b510c1043642f87fd0fe61fe43ba873f021a219c50a80dd10ea045c0e28882822f037443a8cdf06c603a469d86b7102a21ac7c7887f05520dcc0b9831b1792045c23885350d0a1a042cb86530ad2249a18dcaef207904363fe877510be1c94442836315e221d40748d3b06362d3c1b688610552043443f43439586008a19fc639004509d634282750cf900ae229802a866713ec369432786be18ac2fe83c90a9a0efa101c20300450c1e01288aa86070eac4da42ff82b200e45ce42f793be00e44a042f591261b02177c0031fbd079e0f3802283ab075401142e9802e10dc0c6838885af000c43d42c1880e0dba14ac877000626b20c4c1c70b6e0a9421f8188852325e426e8986830f187414a8a5b0da102360c384f50119061e16b84f9187905a630e867e8223044416086ec8057061c01540ff89be3642063c347058605a4295840307aa0a4454d82f9018e03fa0b4c347012605a4105c20b1acd0b8630a8b2485930d3c1fd83a2858f0b1c01142c18a4611da15cc30505f1068626e81a085670d045e88164843f07bc2438dfb08020bcc355804483df07bc453821f04d70f3c13b8486843f0c0c0f7821f1152229c119c233090e197413b424b951e2642119c8a10c2a39dc44d421f914e1b54243821f04530f3c13b421f8cf21b5c5478991084614040a987270dae083c15e82bf140e2f44789820d070205746058c3d0336139a089c3b70b320e4c0898232842712a435f41ef849601ba0f1c33b01ce08ba0eec499149105ee0b9817b0795020e33380830cb106a623f839b0d26026417b41a788fe0e6c1fb835b08ee1a4a09fc183027d01ee06e807b1275062630c8b4518dd05e637486eb069614aa0b1c35f1bc21b5208fc2b905d1045e2d0865481f313e436b40838dd605ac295403781060a1a011c02311a21aa401b405b80b60b02011c02303520d1c47886a3006d008e647811701f2008c01687b0822f00dc35388e281230dec0488378813b058c1bc40918312026203ac3e705c100de08b8101023e11b403a88eb03de23b401b821f0bc6022625c86be806f047c03a88eb11da045c08080910a060224456867711b62cbc473809d11a20b64236803705d603ce1c6834301f1027608b804d042606f444480cf05d6036c16e87b0811323b403a8a2311d501d6044807511b60cac476408980ea236c476821f07c608a444481170202323c01b81ab0c2d01d604488d5013a23bc0f788ed00ea22b407988e71c1e238432e900911e20fbc230888881e723b403a8e1b115901d603a83c3023e4054546803680eb16f408b804d03de10fc04e88ef07a21e1c50a8075023d02260f781170072003447888ad055a03cc02685bd02f216f4156808882f3045c00688ad11da07bc0bc87ed0fca1dd42768a4d05de2342079c11711da000c47081a711b5027644488ed04d6239c0f78117019e027445682b311b6037406d88e10f620b7417581bd03c623ac28181dd01e50ace476832b0bd6238a135c8890daa1b5c277826a851715c4647426b8c5e439a0f7c1ef0d7e23b2114c6b311a107be47681ef00c21acc6c788d083df23b424f88e303de22b4358848683df07bc47684b111b612a44709015093e238c33c81170202083c0268d3f11a21af42028547006d0886107847d07861acc20d84a90aad07be47581a9043e07bc46883f31111087e35e88ec83df0a2c47641d1985e387435e41a9822e0404048811f943a238208cc1a9020d045e81d886282272af4663411189e20dfa07ac6b90ffa1dd445e888c819716141cd83d7077a0f22045c03916f501de39280b116f5016616c855c806301dc0188059022e0334501405f89ba3a4a018c1170116017c16485e90cbe0acc25b834d006101de1078117019a426a02cc07701ee2a7402c8aa70afe0c1c08f4077819603d403b8119011611dc617851281e716745b84077819603cc088807681e7044c0654077819603d423b859f03a207bc06a80cb01ea) (ReplayFast.packedGroup 6 0x40c0e840ef868e082a009c01305ca172a073c15d119102de00b82d6800b0d0c0028d3b1fc60d0c74d8005800a02dc35e86ab07c502de1a18a3102fe02dc1a18309008e03bc0a5834513fa039c3d48503058e04d450d8cf706f2182413140e78d6e05fc0a58b29125602dc2af800501de0c24023834302be039c36a86d71c9e013410f8db082bf35dc7a68018829702dc184804707261af42cb81bd0e0a03bc1848343068a011a05bc3431dd210ac002c343000a083435e8343016e0fec77440b781de0404184817f0d7e011c1a186bd041a052c0af831b0972094c0b683451a2e362c6c683050d3e35dc12885090a5214e413087bf06f202dc131431b8bba3ba2106c31b01de0c240238343068a0834199434589a6137436b8d76863705fc1a1830901de00140a5831b08c20604130431b808e040435f84b9000a1af41f185e302de0c6c00c420d82fe0834022433386560d0c5188b410612011c4fe87ad0e1205fc1a18b5902da052c002417f8612011c0bf888f0612011c001817f10be0d1419988a8868b033406b830901de0d0c39386d706d21402199c309008e03bc26e800310be035c06687d703663adc60b432d91ea2404001886481171adc045431b822e35da18ac22313610c264cc846d0fc20a0a171c0dd0af90b5e0c6843700210ae6156830884bf097c06c8ece84bf037c0688210832b0e4c67140ef8d7e12d410980ef008e05fc0ca885e84470b5c4a041958006223a077c0ef02b70c540a5411b9c3622ca077c15b04261afc25a804704be050c07781951682066c28881e5070213c408d828f0445065624f820f032a1abc03e419586860652077c25f008a252c467898904261afc1e789bb096a27241a1888501de065616c82b9033e065465c40ef809a244411080ef0659097e35b82130d7e12d40ac40b984be15da020c46d038627a44f5815d1192039c4f690a310fe000c4a286d50d7e131c36b8609121602e4123842108c23cc402089d9052e17f40e381790dd22ccc2428481022a0b742c342478dae1c9c36a850102a6131460c806105c61ba2073c46d038627a44528a2f05b2035435f8c8f20ae06ac0d882fd0c2e120c350402381ce008a0a9c24702a5058e12381628233091c08c43158ae6008a0afc15f004508de11b8022841b083401143059506008a141c283004504a6094802284af091c12b426384c6008a180c247062901c6038802285e32f4401142d59e26008a0b2c24702c90b161238a24820f091c083412b848e04aa092c2470249039607280228067091c019425f84be008a15fcc1d00450ae61ca80228297052c01142a3848e352a130c38b00450976542802280d701ac011425b84b6008a11cc2470c990896123864e840f091c32541eb8472008a0f2c2bf0045076612381ea83a7091c16a41c58c8a008a0dfc62d004506ce0e980228337076401140e1858a008a00cc1c3136a27ac003801913da14544f4815d13b21abc485819b0d7a260c07083e3004607145618c8f03ca067c2c085628337068485d40e193b213740ae88c903422f944c186c903660f8a00cc9b513d6001c26e81c313d2006435e81bf13b2066c01180e1063e086449541bf838627a403084c71b0903862cb815d119209645d983e3130500664a288a5136a000c74f4007838627a44da80071216057446486bf079e12d425889c310fe260c077804d044206fa003c1c313d226d404f887f000625140e189e90d7e12d416c86bd079e0574647802d197206ac00c9057033e02fc070820705f628941a28006838b033406b8ac30031070e86389b5038617ea05cc0b9114901260248d5c8387000c4a284c71b5d066e56190f0832b081c27841858b1e008a088c4c9022105be36b84c30211057611288a481733cc405c86d4823f047c0ca415184c2008a0a1c17f111d04d63a08022801f003c22b4133897e14ea007c57f030a003c0cb86d681f704cc09a404b8dae03a444086bf08f2012a074c07b0291012e03d87270dae1afc35e80fb01d2012c1fd8efb09863ec2025c0e904321afc0f4815d097201ec35e80fb10fe21d443d814309920a8c0b781090b82012c2018ac302a2052c052855482df121c43086d50c121b5c74c903d1e26008c0e3819a82bb1af40a183e281f71b5436b81e915163e3c34685e30d0e04241bc83810972057407d8fb302dd050e03d8142833736d443783e3153e3a120a8cac30d7a01ec36b84c51e621b5420181e903ca09744008379070219840ae836506d6066c3748c0a82131b5c393850081d332f403dc00b11020424074850310fe1af41f1886f02a2018443d836310c2070c03d885e838707a413380230b1e217a074c00b11020424074850310fd03a6434800b110204240a8886103d21af41fd83e310f621bc42f80dd10ea099c0744109a08e0422028c4b900a2067a084c1c310f61b5c77d81088387002c44086bf0d7a05442af8405094614820dcc2eb0a1a067a0d4c2a513fd039e19d8c1d191e039c2c581e503720b020d3c61916c90546825885e82871acc432412f84020f9c7334109a07a217a04ac6370211002e35186a50d4e0254442887705b2002c43f839b025e220c7d9815110de050c43a84630b0e3ec431d833282a30e6c7d983d7092606a431d8fb082871a8c44286a51d3211b41e1841d10f60e4c4fe87a9142a)) (q (ReplayFast.packedGroup 6 0x5bc447408b8106000c42f8b5f04ed020e03088a10106226c35e83e3112a165c0068887001e229400282a5038e1864133809f1b9a217a041ca2910be0014109848d112a0184450800d110e003c0c488a4809f013c4508061001e229400688870b4a013c45080050c3a0a9435b82290d7a1afc2ee8895164a1f8c041885f1a9e3fc2041c00f114a00344438005054a187411485a5009e228435e85dd112a2c943f287890fc628b421f804d1c16227432e8e5b113501a635588aa809f003c452800d110e0014027830d115601a444a81c71d0e1f2c40487d10eea157c35f81af0962217c2988161111e08644464069801e0034027855f0786101435e404f801a221c002800f114a0a9435e83e3112a01a442f804d129e0034443800f114a16c400282a50e9a1d3c54887e508d60b8402740698d7e003c45286b7013e383c7f84065801a003c2be80c7154900362438065111e1adc006885f01b2386c4508065111e09ac35b800d10be226c0348ad9112901a600788a5087e383c4548b5f02262272032c06500d21ab41e7889c80d3386c00788a500ca07bc44688ab06820444265827680cb386c00788a503de22345b980651152047c0f18487149e01a415988aa80d30cd400788a5112a10fc4508fcd0cb637e41d7889a80cb386c00782331149018e125889a80630c84154861d0da22ea440585a30e7e3aa416440138c2a0ac45d0400f801e0f3c03180130cf200c4029800f165e21ec32e830300ca022c0d08004801f018c009800f18fd018e33c803100a6018c1d580dd0cf200c402980630756197409640638a0601940348063011613740028621155101a6281808b078619e401880530026020c59780a3041e03bc4df865d00d23ba2077c6ad01e5028e59780ee810703cc59786af120d018e33c803100a6020c35e86790062014c2eb80a300c6345c1f988a080c7022c1c980a30bca165c03286790062014c00283cf0c4233dc3e7878b0206221c35983f300c5040e0268231079a01f41db83f31139023e0478199056d03ce04586790062014c009800f110a2cbc4ef80f304260c0c1c986bd0b2e179405188cf009a00141e781c704922722079c6bd00ca19e4018805301e6197418184dd001e2cbc4ef808b0bca233c0028621038e36d2079c00f0cf200c402980f3173a0eaa079c00f1392022c009888500ca2cbc4ef83c308da13741c984b908de2f3c36187a9119e028c391804d076e309a045cd0501162cbc4bf408b80ca1adc33c803100a62254155892b003e00140678503155620243e58d331172036c54787968107084c1d540658a061aac032406981e6323a032c00f00d100c600786b700720414018800f0d6e00e4009888500ca020c29880048107003c35b803900d30c1c4f94031801e1adc1b18b2f05ee00e4009815915aa2624442876f0e9e00c4467804d209e0012018c00f0d6e00e40224013965e004a00fc31f0009004e28385030026007c01888af179e129c7654031801e1adc0188b5f0ca1007e35b8013001e19e402980390209004e00786b70d7e28a425b84a7008e004c4c486ad0499004e33c800f0116014c00981f11205004e007800502961ab44ef400f80262cbc853801300d21afc2538503000a007c2368d05001e07440fa80830232040a041c083112a39147988f6c83eb052c00241d18026140c35f84a70d6e1ac40fa401f802628a402340138026011c007867900a601a400f801302fe082c26e8003000a074410f86d10c42083210fc00f0cf2014c00f801302fe082c511800310c2140c00281d110121f2c699820d90be0c542eb88b684170c8400241d18c12288c33c800f00a6000c43081d1003e004c0bf806909ba140c68280ed0416391c36882a1062a203c31b86290eea02dc1b685251e39082e304833f1c8e0c520e8c0130a0619e4007805303731ac414a40138026288c28182d90cba06e2009c0dd0025014659482c51b4d007e33c800f00a6007c03d8003008e007c5118d0500d2140c32e80510d7d007e00f850314d615f200fc679001e014c00f8003208d05fe44180031371057e441887509ba2bec23741098d660cb2076c86f000625e2034c679001e014c032c09f0a061afc109849f003e000c290400f80ca003c34586bc801f003c0348d05147101a6682820f00ca0e6c0078a2b165e003c03488fb068e0de2032c6eb069602645528461002715f4281400f80ca3a2407682d102be1ba47d9851d0026003c084415f8d7a1a1c0af40138d7e140c51183c300260b8c25c414b838e3c52032c6bd0a060194343868d154a11842be40658d6e001412b892b0a062cbc51183c30daa057c55286eb06960bcc04c80650d2a11640bc865d00d2052a0afc6d50d6e001412b892b0d7a140c35f8b2f14460f0c34580650212057c32e849f00d2142c0a5c3ab0296243a0afc4610a06288c009857c82132cbc03286b7000a095c495850314460f0c514809f16be0eac0a58cfc80d32d7c03282ed00d20eac35b80050cee0f3c28186bd04ae24ac0a58461021222a20a5c52d000a137418f8259176622e2084c6d5085e0422081c98705220962032c37900ca03be51188c480cb0bcc10781030736028c28c80ef00ca3ecc7d6835f07fe1afa081c3471a2d03be13285190779020e2018082802734141a383bd154a0994336801301de) (ReplayFast.packedGroup 6 0x52e2d881a6828f16c40d4402b896600aa05cc1d5017104360cd810c80e30b9c03840af869e02ba09fc13b067904b619882628253139c36b4123801e3ed2090c2d90ab5047e0ae8c22823b003c73040ef9f0203ba054c0a9066d04664c2800f1305045628e801c82272204007887e813b0b6404e4111883e08e206ec51f003903561b1800d01ba035411140dd81ba26c2086c1e502a1042e26e831f0abe26140778bb2820b0a84146876d1c11040e18e8d4481f7104c14783c081f321ec2d8887e81ef2f9473b40f583020032079c31f125503be56e800f130a16dc4ed40df89d2003206dc4ef0019035e12e81e516920542068c69d058200b417540cf8106011a065c17f1291030e36b80c309ce1b1404640c7827e0032061c62b0da6028e27c800c811724d40458948813f0a8415189448117007c4a2407f928e072c45940678072251a02fc05f116500c604188bf000a01fc00780e70d6e022c459800300ce218404f88cd06421374368880910161f2c39f80311172162456685dd118a3a1c0de8c8f1cb9027e04188bf011622cc00188610d6e00e400e8067001e001406a82468117020c002800f0116007435f86bd013e233436a87270dae131c05182471e622b0431785ff0bfa05e437484810656090c350840505ba0452051c4e70a7e304c560409f8d6e022c00e82191256001418f8083117e138c045801d079e00340c98ced0c0d022e04188bf013e2a3446282dd05d606f4045409f813e028c04790128147027c0278004813f0bac16f87bb0137036c006408f819e0032045c005001e039c35586bd04e2135a03fc00f01ce182430e86d5119901e603f88c080cf232c001809f10c100c6465800f01ce383c462843f09ba001430e800302162c94430859705ea00c2032c4dd0da1018e35488ae80bf000c21940459e620032012c0670039008e279800c803f0a9430e8078803b008c00689df00be00744a5801f008a233c04582ed00ca009403189ec8117300400f401d801a0d0c00e40858326003202fc0831376000c5be401f96fa27c4080805f010a277c17f894b0d7a01841098bd513760a2c4f9801f0019021602f89f1000a0114467800f13da071c35f8213096226ec138898881070374006405f93e2001402288cf001e27b4006819113be071c30c80dd1376003c4f686bd010a27cc707805f0105021636286d70316134c6da898881070f8c4c440798b7a2c9200fc00f13da0b6406a80cf05d6064400e81bd13be06ac7808a6f0a1e007c7488a0b08722622037c3f30019019603289df00472a340c8802280d30354006406593e6055c2da8123030a0032031c2a50c3216d40a786a50fca19fc35c80518c32071c3fe87f30eaa2a4409c839f0c22070416981f6809f00b40ec4037811e0242006c00d114e00dc35186a50d5222ac44585c70047008c4c8889a807b0c840ba4037801a229c352802311360a0c01e8887111e013c4468967006e0c8c192888b05b2014417c4037854200da028c88f0046226c102825e809f008c44d82db01b20344175885f01be084416081ad11fd00f60118062806f00dc3b7836c806f00341e288a68047003445386a3115601a4447800310be0034453805100462234032806e804701a4447800310be014400688a716261fcc51687fd0eea008c454803d009e224440c831d17861aa46c990a11c2e2e84304888b07ca228401b82d90a7a221c04d84351a2a0ca41f0406980a2056c01188a9001a229c01e8b130fe628b40288e5b0c2a22846c7806e80a300344538b130fe628b401e80231152028c45583fd111e008c454803d145a0584446834102c900f6028888f0006217c02788a5007a221c00688a70e4a22ac08e806e80a3013c02888a4807b2294027803d00a3014405184a51155014600688a704da0034453834700dd00f6452888f007a228401188a9001a229c58987f30b6a0a340288085000601a442f4051804622a400688a716261fcc452803d114216d4146804f0e4a22ac1cd800310be1ff43ba81db02521a9c44e8fb30862014420b8c3c80a30434250851f06462c642a4403d8006217c00688a7004622a458987fd0eea013c1a78203203e1c9419188ab08e600f41e183bd0dc201ba01ec04f11560e6c00688a7112a03e4353889c8047013c03c888b0162013c03c888b007a11b4028888f045e008a028c079111600f4001872510be0a6c45540238676008c3d0805080f3003403c403d807a223c041808a81630d3c647840b01860482051c00d0d46229a045c00d04da229a041c6d50dae1c9c02786c5001a229c04184e7011a17f4282859517f9020e236800d114e140426282c300dd00f602780830e4a22ac04588a50006217c15e800d114e16ec15680f50079022e2e486d70daa1c9c2628a5c807b013c39288ab0006217c00688a711160b6406682eb01ae0b0401e8553040a13440e780f701960c8c44381471149020e0018aff10bd01a60378725115601961a88e65019a0afc06b80b101f5013e00686a5114d003604180690106013c454800d001e1af435f806509621014145857c80cb013c45486bf0106003c0328895096e12ac42f889b0006028a032c6bf001e229400688870106169435b843f0116226c7f8865d10be2274032857d009a223c70582ad0f1d022e007804f1152020c236808b0147))) (q (q (ReplayFast.packedGroup 6 0x1c043f940498c421a942da81c7009a0e4c2b586a703e61f443e787c909c21d543c5838500920f443c0879f088d027e04f89450b6a071c01a87e502d21a9435c80518d52014200ac069024e028c00a817f810605fa00ac069002a03e610d80ce802b01a4093818d019e027400180f90029077e0f48882831b01a40c68143036306c406741cf8d4e0a52008c09b002106c6001846d03571aa4005832c8287050c067418d80d2033c0938183800600144404127805e251a00ac321038e0a8400a87d1024d00563ba801506e9030e0c180c282830604188407185ce01c209ec181036903de0fb81ca8057152c015869481ab063c043409d813a241c07b86a913b5027606a8941013a03544a080f713b61a8c0bc40f7801e00140a080f7079e01a435f86bd0962101409e8c8f0a8e00b416287d4829b02141bd413d81ee0f3c77b40f7810626c409e89dd001e03dc0024141951e3ba209ec18d014603544a0800f000a0bac034808f1dd205340d581b10dae036c0f1813d02823eb41bd838107f20c0414286d50bfa073c0eac01d0d7e1a842408196839f075435586bf19720bf424185c28147028c36b41bf810a023c2a5826f0019063616e8ee882cf056c17d414d83be073c3ea414583260be207ec4dd0fe902260ad8089062200ce01982f8818707dc02a40ad80561642049c0dd039502461a782b5047206a4046c3a303ba0ef202ac165036900de0bc809c8057005c35180908047000c023401780aa077406f80fd08a6108c30484d30186005c10589c71f0a26fc0df808d127a0c8436888090f96008c0a288c1181e00da011c093035a00ac0118294802f03f422984230c5217640a682e9002e063434b838707b20f7429f84b3015a06bc0fb80b681fb108c0f5862900aa037c0a68017031a0d7407e820b1f0903f60c682e901ba123c24b84a1035e059c05b817901f9082e353809083d701540f5809103ba1a9c4df41eb8122082c2d385b31f0205940f588b884170244105805503ba1a9c4bd420b8046182426981f3808e0e4c6f941dd81ba007201bc0c3084608942fe860909a600740da80dd064609a43b68037203e24f209ac0dd03b902460468023001e26dc034821a811b01bc01b8363001e19e404686a900110236359890c806f023401b868d03f1023602a845307ae1a5c0f981a2806f082c011804706c6015426980c3001e19e401b808d0d2e0b1c168813500de002404881f704fe1a8c46589db130a03cc0778bb2826b108c02a834f0c52009406f86a30245023634781f880ab108c2fe868900aa037c0fc80b680ab1a240fc8219084617f40618135044a015408086870c12134c06f808d086e005c0c68c6b158208ec1c3832105421a8c2bc86d11aa205940de880f0b52005202ac6890bfa1a1c061820d00a904d62fe8423001e04d40378221186a01a410d84e5008d088635182118d4a059209ac0690bfa108c1088135016e1394023832d04361acc3518164843f1acc0b2421b801e19e40898003128d0846007829302ea1a8c048806680ab08ac2e780cd00aa03641084219884617f400780df1869084611d8960841b0784112819a84170b340fcc085070107de0d381a1010d07ae1fb801d036a15040b58468826b13c409a4025804a07aa0fac09b06cd02de05b8c6a83e701bc33c83630d5e00220f5c2e90745068e0b28099034e06d20cfc6a9196503ce07989ee808b01140b281b5003a069c0d081790132021c0cf86d70daa1314315843705d2063400b82c107460f241fb8208833f18ec2288694808b0114795800f033e1a8c61a419f8c76078c36d418387ae068a0acc003019d025e04b8940824b01ac00640c982b606d2038c1eb00e204c418b408982b606ba017c02f1cf5014e35080c9062500fe1af81a9003a0f2406e83bc805f02240028ffd00a600bc647803f128202fc5478547116610e41b88934817f00b40ec87ef017e016201fc02f024a323a017c02f007e2504092c1d7023500fe01781bd02b200fa017c159000a00bc4a08125007f0224029819d11660014007809f0c32091449a83e3007e060c203811a83070e9c1d181ed0ca604e45838146807f014c0ce8005001e027c30c8245126a02240c1402f811211b41fd82b5005e00fa0c1c3bb089500be017841f075a0d3c1fd8005001e15841e983a30bfa07dc11c4159951e046e04d8e8e8113402c19580888117187426080648113060c0448159023502260c18053126a168c0ce800508da003c04481f501160b6422282ea811724d4026809f11ea07cc10d874f0fca07dc04540899ffa02220acc20f030624d47fe83cf127a056447a8a8d033d07de36b87271df6036c63541f58236060e49a800500a6250430c839319ee1ac43e7893d0f560f3c23a8e0f09a607e2059c5490166060c0434145859e20ea006c1450019060e0c1800c83e313dc006406b80d6003209ec13d001905060a0800c831f063c00641ef89fa00320f1c4ff001904c6098800c83ab1b741b041d18dba14ba00ec6e90039072e376801c836b1bac00e41af8dde00720d6c523003906a6206801c834f0d2c00e41a1869200720c9c357003906461ac801c8317149400e4185881e00720c0c341003905e61a3801c82eb19b400e416f8cce00720b2c39b0039056e1a8801c82b30bb411041578c5e0c9a0a8c1b50479) (ReplayFast.packedGroup 6 0x3d41bd405d800619e401b86b300a9016e1bc805b07010146352805080b7063c0fb4051800600dc000809d00a200c202cc9e90d7a1afc255840480a31b5c36281ef0022011c02080359ae201f2018c0490e4e1b54008820700432a3c00ac08f03e9004636a86d701b60472001c003002200d400a86a50d5223d46478a8f017d000e03480110042020c023800301d1004600a812700d22a3c0084021804200c403481b080630054018815d004200d4000809d01062524310804709ba014436888090f4e1f2c35488f505b2031402c859b04e6034c100893500ba3bac0434059808e1aa447a82d909ba1a9c2b389fd127a06f449a80590b19014608386a911ea056c5aa811a806302740108035000201a4018817f0b5a0aa404183211a9a06aa018c021002a25240418047012e24d435386a5006224f2010c0150042057403480f88043049c00a820f0002027401080bb00d2020c023832d0196383c0768dcb174e0042010c083024e00d4154809d0c320004023800300d2220c40a832100ca203c3ba875d1f5e21cc1b683751672057c0bd832312560e64388809f045a008201ac035002a01a48298083065900d601a81590d5200ca01ac015024e414c11f403180ea046a00ac01500be2b5c00ac015013a00d402d806b00a2056401840518b6a0a940a786a50c321ae43f280510cfd01ae01a81590285016e0938159006b005404e8035038e016c2da86b90daa18240f1405b802a000402d86c50dae1b5406d81ef023a0104023405b810606740008015006a027402382670cf2000404e86d70e4e1b5400b82070bfe01a4440807b01da21940da801d1ae205ac26a8196806b067403483430023023c0084031928a1b5c0e686d4802b00540ac80348037078c35c4015802a2bc406c8015813a00540b6801b11662334430805b006202ec0d2862106421a9c03c806c80b722bc018808080ab2434007890a807b194c0b281470031005602a8035008e000404e801b119a218401880bb00ee069419080ad11721a943538ac501fa23042cb80150dc203ec02d401b806a011c000809d003601ac2da86b90fe628b414f810300d201fc433401b80aa00d40238001013a01ac01981c705420b6426e8621064200f479c880f101205cc3ba875d0eaa1e9c7048255049e0c8c13c82f903da11bc10a83990035015601a809d00020154044809d008e00040358099121a16d414f86b903b60c7403f88f28133137404c82a1038e188401e83211672203c3ba875d1c12093c191822d013e0a7c495409f85b60c4204cc03300d2052202ac047001e00c4002801904ce01544c380cb121e35c42c44035806a0002044c8af01031aa4465407f80e2023c04d833880d701a40654055855a16c402a861500661ae46a787f280ab071c30c85b1064213741468105007a0ae40c3874d101e05cc21e8139043a1d7413e801b04a900d6017807e805706140da40178daa1c9c2fe8206802b1adc04e85ad023d00060518001029a0052000c001002a069c23b81f88003005401b80891ad6022400a8017013a00040448015005601ac02a81af042200ac0d780350d4e270c35281c301e2106409a40558112000404e8015005600d406e82350d4a0152035c09d002a00ac03581af0422005404e80350bf500ae01a8179034e07dc0cc80810d4a17ec22c8165013200aa040c17900d703745fe4035838e00d43f281470ca606d431081c7006a2024040818102f236e2000c0890002005400bc03700c500060448015000200dc00a801700d606bc04f84f106fa0b1c2fd409f82ea36140c2406b835a09840644017802a06040d381f7002a0d8c041806b0012070c10f8459046e005c0df4001813a18540448001013a16d400a80c9052e09840d686b9035e32143fc40018112027c04e85b502022dfc04e8615002a07dc0cc8181010605f4000409f813e0054034803710c90326042837c816706a40da409f8d5202260418015011200dc03e408981120054042809d008e027c4658069110202cc014c029048102ce04e89ef0c42071c4c280ef009a0e4c11881950ad608743e78297054a1e2c4f483d102ca10ec01586b501ba271204fc047001e00c403483cf00321afc25882a50c32071c04f82450575027e138886e811300540448005006e2432014c0dd093a00a407b4089800a090406e81cb002a069c13081f8806700147ef4015810600cc0238003002a0274044806903be02cc05680ed0192037424e809f05b212440628059208a021c352812e819300cc0348047002a073c059c0031102121c35f849f037102b619086210b661f62044c033008e000c03480890016011c044809f80060522044c183008d00ce04180a3006501660c88c1a806700cc4a289490192050c00a809d0112037402c89350bce114c24e80ad0a89016606e8621024e16cc35281f304020164090816509a6171424481930165022609386a7127900ce093809d0b5a032403481430d721fcc16c8a2d0256059c019809f0111032611f8126815b050c06f81f1015a31ac0b78690818b07f40a2409f81ba0312019c0c902b600cc18c40498062232a00ac069002a017c4304015809201a404e818d002a0a7c0ac81de809301240518948809301a404e8015031a21a404f80830cf2011c3528165009224d41eb86a7127a127406e856c83c7)) (q (ReplayFast.packedGroup 6 0x7c11c40138076059400d801308a6006402a8024803f07dc05940138076059404640038006016436b805d158d000e02c8083136e000c002c2ef128d000e0418059136e27bc26e805b119601d40018005130a004c00f89e88027020c01d816500360e8c02b83bd002600740c58064800b020c02c89b700b601d44f7800300be245400280f309c5002e018803b005a12f401c800b035204440074005810600ec0c0814100a60a24010400380b2232c04189b7121a00ec019800313d201cc4c2804d0b7a10fc038880f1012202c40687090f121cfc3e280eb167e0f441c7802704ea1ad40024071887e16f402684dd007601c2039c05900c6020c4db803b006201cc028407580b2146a00fc01f0c3a3ae2039c609036e003a038ce5b004e0e3c708405b817a016602c806900e1013e02780cd03f6016c1c340718106010e354832c807f061401f4041800e010201cc03b00620eec2ac8038807f07fc0214035807e00c401a406f8076117a036c1bb02aa096c006406b9ed2039c7b4832e80030244000406781620002032c1230001018e6c5800080c302e40004027804e000202fc0af0001017677d800080b7043c0004057812a000202ac13f000101460f38000809f015c000404b80c20002024c3f10001010e299800080830a1c000403b869e000201cc137000100c61ef8000805b12540004021884a000200dc13b000100660398000802f039400040138e660002008ce630001003e2bc80008017075c0004009838a0002003c1e1000100161c2803b0f0205dc3db81328007080c000c0010d46000c0028003000e323c0d98cd4800f146c000400380021a8c04e80030cf2000401c81270026003c10781c7000e00241e78213008e02140fc837b06020a140e980a7016a002c5058f4d063e134c495800d0a9604c40e8400b8002004c004800b079e3f42004c083013a003c00180070012383c00c86e48013027400780030b62001c005861912f2396c40487cb18a5001e00980070006003c152809d038e002c30c80690d7e077c2548047048a005a003c003013a003c004843f000e052a004c0130002004403480090006003c152809d038e083c005861911f6117432e8c8f0a8e013a008c01300020024001800f054a02740e3820f0016186433c804708ba099c4c388fb0d7e323c0b1802d002207641028553079212241de40198006062404e40178146261a007c0490026003c24340138106002c4c280030cf2000404e89b70176083c186846b0be21f2c3f281470ca61abc486844119a900460018679002d003e355800080170004001800b16e6012404e830d0b5d002e04e8003000200e409380bb041e0c34034800900fa323c1628cd501a2151c10283bb0792194c0a38007854e1f8a001c00b0006020c003400b80021a8c001800b000201bc35780548017000400786a300cd000e00186a30001000e001800b0d8a020c00c400b8082033a001c00f148e000c04e86211ced0026357800080070044018400180160004021804b013a0084001801300121aa42da86b90fe618546a78a9107061ff43848083011e026c66589010e42206c0bc82fb00e2038c48f8833168e05c400d40098006002435480438086004c00280210002027408b8a468087004c00289e90086000a025c00100060084009809d0086039c30a8e770106023c04d83431035002e000802100260274005804b00d2089c30a80330b6a0c3a025c01300c600ca005c0130066000c35286a900fa002c028805c803716b435c87f3145a185436480ff0ff21cfc1578299152207046a787fd0e121fc43b0801b0392016c025829d07da19fc213827b05020284185405b82ee14d413a804b879610b42b2401b8c2a16b400d404580b6038402f826080870b1c02d403d833607941788381030207dc09680a50156043430080d68043008400983431aed0086001801300421b5c39382d5006e036c0cf402180260014010403586be06a41df402185aa2b1c36b4013808a004c04e80210b621ae45048b028027020c0228043013a1b1401085b1038e00d4001828d0fc600f409e892b063e004a021c0cf00ca01a40108045054a027430c81c70086261c122888280870194001803700d2008402282a5013a186433c81c7041e00d400086d502c6012c00b86d702a606d400e8245034e261429586bf03aa121402d82dd00860f22032c03500ca11b4246898d18cd019601a804700ca16bc4f740658006008402282a5013a16c433c81c7041e00d400086d50dae1c9c00b815309a6081c0da801d034e14ac21c815703da0ee410b4045808a018e00186a900130d8c01b8008808b027401081c7006a000c0348113008a1b14310806313d2006435e848d0b2e0464026805b052e2f2a031c045000600d4007809d000200845238165027a24ac007810b0346030a022c0350006000401886d5008a005c0da801d02a627a402081a70d7e011c24d852a806327bc00789ea8043000404e8021006223343108e770865017635386a9118222bc0bc86e08063000c01a805100620166354807c80a305e4090403180ca000a010c03500061b5436b8045084600dc10380310042018a015c181027a00ac3298169052e0df407a80d4806b1a9404e800300a20174032820f00b200dc01a405980b20062032c04900b60b2c23b805f83ee) (ReplayFast.packedGroup 4 0x1a400080070106008c29080050006001c0418023079e2202002c0050106002c00480ca8017001400080070106008c03d81088013020c0238003000e008c08980090642022a004c00300660564003c005005e000c4a34005800a00dc3558000800b01f4359800080071a94000c04b00ce000c003800f000e020c4db800500d2001c001800b0002020c00a8017001207c461a81a9006a02cc0ee815103420822004c0030016002404280130106004406e84bb0a9e02a4060800c8023000c0058015010a004200bc0030016001c014890c802b021408a80df0396152c0fb80b503f100460058003000e00740e5854b035207dc2278c34801f04a400886d48017146c003c0030146001a004c08300760b6c0c0809300a5001e6b580690106000c35180070086020c00981c3001201ac35c87f30ff228b439f804502c200ac6dc4009802600240058bfc801300c4042803b00120b740308155022a037c09280f68013014400480310076018c007801700be01bc1c3866105d1001e041803b0092001c007804f00061a8c0008041009200ec003800f083e004c00c8239035215a400a4019807e031c02080490076001c007841f002e02dc06f86610032026c1b440198082001c01d82dd03f601b2000c041009200ec003800f083e004c01e80011e06))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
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
  intro h14 h28 h44 h58 h59 h64 h74 h90 h92 h94 h122 h125 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z952,(R u101 Z1899 101),(R u101 Z2736 101)⟩,⟨⟨(R u7 Z315 7),Z3957,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1149 7),Z2197,(R Z2883 u64 64)⟩,⟨⟨Z546,Z4041,Z546,Z546⟩,(R Z1393 u123 123),Z2377,Z3331⟩,⟨⟨Z787,Z4109,Z787,Z787⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2621,Z3645⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3901,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1009,(R u101 Z1938 101),Z2771⟩,⟨⟨(R u7 Z343 7),(R Z3974 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1193,Z2256,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z599,Z4057,Z599,Z599⟩,Z1515,Z2415,Z3401⟩,⟨⟨Z810,Z4126,Z810,Z810⟩,Z1750,Z2652,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3923,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1067,Z2031,Z2796⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3991,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1220,(R u37 Z2285 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u74 Z691 74),Z4073,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1583,Z2463,Z3488⟩,⟨⟨Z868,Z4142,Z868,Z868⟩,Z1817,Z2670,Z3760⟩⟩,⟨⟨⟨Z189,Z3940,Z189,Z189⟩,(R Z1123 u94 94),Z2061,Z2831⟩,⟨⟨(R u74 Z488 74),Z4008,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u121 Z1274 121),Z2346,(R u59 Z3230 59)⟩,⟨⟨(R u71 Z742 71),Z4092,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1605,Z2553,Z3589⟩,⟨⟨(R u90 Z905 90),Z4158,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1869,Z2689,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z964,(R u37 Z1906 37),Z2753⟩,⟨⟨(R u71 Z320 71),(R Z3961 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1167 71),Z2205,Z2889⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4045,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,(R (R Z1472 u25 25) u61 61),Z2382,Z3339⟩,⟨⟨Z794,Z4113,Z794,Z794⟩,(R u101 (R u65 Z1698 65) 101),Z2630,Z3654⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3907,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1021 u92 92),Z1957,Z2780⟩,⟨⟨(R u71 Z364 71),(R Z3978 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1197,Z2261,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R (R Z623 u5 5) u14 14),Z4061,(R (R Z623 u5 5) u14 14),(R (R Z623 u5 5) u14 14)⟩,Z1556,Z2427,Z3432⟩,⟨⟨(R (R Z833 u25 25) u49 49),Z4130,(R (R Z833 u25 25) u49 49),(R (R Z833 u25 25) u49 49)⟩,Z1758,Z2656,Z3712⟩⟩,⟨⟨⟨Z158,Z3927,Z158,Z158⟩,Z1083,Z2049,Z2801⟩,⟨⟨(R u65 Z431 65),Z3995,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1224,(R u101 Z2311 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4077,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1588,(R Z2484 u128 128),Z3505⟩,⟨⟨Z880,Z4146,Z880,Z880⟩,Z1834,Z2677,Z3776⟩⟩,⟨⟨⟨Z285,Z3945,Z285,Z285⟩,(R Z1127 u94 94),(R u121 Z2109 121),Z2837⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,(R u121 Z1280 121),Z2359,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z749 71),Z4097,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1614,(R (R Z2565 u49 49) u58 58),Z3613⟩,⟨⟨(R u90 Z910 90),Z4162,(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1879 37),Z2693,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z976,(R u37 Z1913 37),Z2760⟩,⟨⟨(R u71 Z328 71),(R Z3966 u14 14),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1174 71),(R Z2219 u123 123),(R Z2906 u128 128)⟩,⟨⟨(R u74 Z573 74),Z4049,(R u74 Z573 74),(R u74 Z573 74)⟩,(R (R Z1495 u94 94) u125 125),Z2389,Z3373⟩,⟨⟨Z799,Z4117,Z799,Z799⟩,Z1724,(R Z2644 u123 123),Z3661⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3911,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1028,(R u37 (R u7 Z1974 7) 37),Z2786⟩,⟨⟨(R u71 Z368 71),Z3983,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1202,Z2266,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z635,Z4065,Z635,Z635⟩,Z1560,Z2435,Z3437⟩,⟨⟨(R u65 Z847 65),Z4134,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1762,Z2660,Z3739⟩⟩,⟨⟨⟨Z179,Z3932,Z179,Z179⟩,Z1100,Z2053,Z2805⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4000,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1228,(R Z2325 u125 125),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z719 7),Z4084,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1592,(R u121 Z2516 121),Z3512⟩,⟨⟨Z894,Z4150,Z894,Z894⟩,(R Z1844 u44 44),Z2681,Z3783⟩⟩,⟨⟨⟨Z293,Z3949,Z293,Z293⟩,(R u7 Z1135 7),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z2850⟩,⟨⟨Z519,Z4016,Z519,Z519⟩,(R u59 Z1360 59),Z2367,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z765,Z4101,Z765,Z765⟩,(R Z1630 u64 64),Z2580,Z3617⟩,⟨⟨Z919,Z4166,Z919,Z919⟩,(R u37 (R Z1888 u5 5) 37),Z2699,Z3858⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3897 u14 14),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z994 u28 28),(R u101 Z1934 101),Z2766⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z3970 u14 14),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,Z2250,(R Z2911 u128 128)⟩,⟨⟨Z579,Z4053,Z579,Z579⟩,(R Z1499 u125 125),Z2408,Z3385⟩,⟨⟨Z804,Z4121,Z804,Z804⟩,Z1729,Z2648,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3919,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R u101 (R u71 Z2000 71) 101),Z2792⟩,⟨⟨Z387,Z3987,Z387,Z387⟩,Z1213,Z2271,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u74 Z679 74),Z4069,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1579,(R (R Z2458 u44 44) u64 64),Z3469⟩,⟨⟨(R u65 Z856 65),Z4138,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1791,Z2664,Z3754⟩⟩,⟨⟨⟨Z184,Z3936,Z184,Z184⟩,Z1106,Z2057,Z2810⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4004,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u121 (R u90 Z1265 90) 121),Z2335,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R u71 Z733 71),Z4088,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1598,(R u121 Z2529 121),Z3528⟩,⟨⟨(R u90 Z901 90),Z4154,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1865,Z2685,Z3816⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3953,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u7 Z1143 7),(R u74 Z2156 74),Z2859⟩,⟨⟨Z535,Z4037,Z535,Z535⟩,(R (R Z1389 u92 92) u123 123),Z2371,Z3321⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2591 u122 122),Z3632⟩,⟨Z945,(R u101 Z1892 101),(R u37 Z2716 37),Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,(R u1 Z6 1),(R u1 Z6 1)⟩,Z954,(R u101 Z1901 101),(R u101 Z2738 101)⟩,⟨⟨(R u7 Z316 7),Z3958,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1161 71),Z2200,(R Z2884 u64 64)⟩,⟨⟨Z551,Z4042,Z551,Z551⟩,Z1447,Z2378,Z3333⟩,⟨⟨Z788,Z4110,Z788,Z788⟩,(R u37 (R u1 Z1666 1) 37),Z2624,Z3651⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1017 u92 92),(R u101 Z1939 101),Z2772⟩,⟨⟨(R u7 Z344 7),(R Z3975 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1194,Z2257,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z612,Z4058,Z612,Z612⟩,Z1553,Z2418,Z3403⟩,⟨⟨Z811,Z4127,Z811,Z811⟩,Z1751,Z2653,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3924,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1072 u69 69),Z2033,Z2797⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3992,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1221,(R (R Z2299 u41 41) u61 61),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u74 Z696 74),Z4074,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1584,Z2474,Z3491⟩,⟨⟨Z871,Z4143,Z871,Z871⟩,Z1818,Z2674,Z3761⟩⟩,⟨⟨⟨Z191,Z3941,Z191,Z191⟩,(R Z1124 u94 94),(R u121 Z2093 121),Z2832⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,(R u121 Z1276 121),(R Z2351 u14 14),Z3231⟩,⟨⟨(R u71 Z745 71),Z4094,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1606,Z2560,Z3608⟩,⟨⟨Z906,Z4159,Z906,Z906⟩,Z1870,Z2690,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,Z966,(R u37 Z1907 37),Z2754⟩,⟨⟨(R u71 Z321 71),(R Z3963 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1169 71),Z2209,Z2892⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4046,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,(R (R Z1473 u25 25) u61 61),Z2383,Z3351⟩,⟨⟨Z796,Z4114,Z796,Z796⟩,(R u101 (R u65 Z1703 65) 101),Z2639,Z3656⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3908,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R Z1022 u92 92),(R u37 (R u7 Z1962 7) 37),Z2781⟩,⟨⟨(R u71 Z365 71),(R Z3979 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1199,Z2263,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z628,Z4062,Z628,Z628⟩,Z1557,Z2430,Z3433⟩,⟨⟨(R u65 Z840 65),Z4131,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1759,Z2657,Z3713⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,Z1089,Z2050,Z2802⟩,⟨⟨(R u74 Z467 74),Z3996,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1225,(R u101 Z2313 101),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4078,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1589,(R Z2485 u128 128),Z3506⟩,⟨⟨(R Z889 u26 26),Z4147,(R Z889 u26 26),(R Z889 u26 26)⟩,(R Z1839 u44 44),Z2678,Z3778⟩⟩,⟨⟨⟨Z287,Z3946,Z287,Z287⟩,(R Z1128 u94 94),Z2112,Z2839⟩,⟨⟨Z499,Z4013,Z499,Z499⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2361,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4098,(R u71 Z751 71),(R u71 Z751 71)⟩,(R Z1627 u28 28),(R Z2567 u58 58),Z3614⟩,⟨⟨Z913,Z4163,Z913,Z913⟩,(R u37 Z1880 37),Z2694,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,(R u37 Z1915 37),Z2762⟩,⟨⟨(R u71 Z330 71),(R Z3967 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),(R Z2220 u123 123),(R Z2907 u128 128)⟩,⟨⟨(R u74 Z574 74),Z4050,(R u74 Z574 74),(R u74 Z574 74)⟩,(R (R Z1496 u94 94) u125 125),Z2392,Z3380⟩,⟨⟨Z800,Z4118,Z800,Z800⟩,Z1726,(R Z2645 u123 123),Z3663⟩⟩,⟨⟨⟨Z88,Z3912,Z88,Z88⟩,Z1032,(R u101 (R u71 Z1988 71) 101),Z2788⟩,⟨⟨(R u71 Z369 71),Z3984,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1209,Z2267,(R u59 (R u57 Z3014 57) 59)⟩,⟨⟨Z644,Z4066,Z644,Z644⟩,Z1562,Z2444,Z3439⟩,⟨⟨(R u65 Z849 65),Z4135,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1763,Z2661,Z3746⟩⟩,⟨⟨⟨Z180,Z3933,Z180,Z180⟩,Z1101,Z2054,Z2806⟩,⟨⟨(R u74 Z477 74),Z4001,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1229,Z2329,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4085,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1594,(R u121 Z2519 121),Z3514⟩,⟨⟨(R u90 Z895 90),Z4151,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1846,Z2682,Z3799⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3950,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1137 7),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z2855⟩,⟨⟨Z522,Z4034,Z522,Z522⟩,(R (R Z1362 u25 25) u28 28),Z2368,Z3317⟩,⟨⟨Z768,Z4102,Z768,Z768⟩,(R (R Z1631 u28 28) u64 64),Z2586,Z3618⟩,⟨⟨Z926,Z4167,Z926,Z926⟩,(R u101 Z1889 101),Z2700,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3898 u14 14),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z995 u28 28),(R u101 Z1935 101),Z2767⟩,⟨⟨Z334,(R Z3971 u14 14),Z334,Z334⟩,Z1187,Z2252,(R u121 Z2942 121)⟩,⟨⟨(R u74 Z583 74),Z4054,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1502,Z2409,Z3386⟩,⟨⟨Z806,Z4123,Z806,Z806⟩,Z1732,Z2649,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3920,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1056,Z2011,Z2793⟩,⟨⟨(R u1 Z398 1),Z3988,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1215,Z2273,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u74 Z683 74),Z4070,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1580,(R (R Z2460 u44 44) u64 64),Z3470⟩,⟨⟨Z859,Z4139,Z859,Z859⟩,Z1799,Z2665,Z3756⟩⟩,⟨⟨⟨Z185,Z3937,Z185,Z185⟩,Z1112,Z2058,Z2811⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4005,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u121 (R u90 Z1268 90) 121),Z2340,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4089,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1600,(R u121 Z2532 121),Z3531⟩,⟨⟨Z902,Z4155,Z902,Z902⟩,Z1866,Z2686,Z3820⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3954,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u7 Z1145 7),(R Z2164 u122 122),Z2872⟩,⟨⟨Z538,Z4038,Z538,Z538⟩,(R (R Z1390 u92 92) u123 123),Z2372,Z3322⟩,⟨⟨Z778,Z4106,Z778,Z778⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2592 u122 122),Z3633⟩,⟨Z947,(R u101 Z1895 101),(R (R Z2722 u49 49) u61 61),Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z958,(R u101 (R Z1904 u69 69) 101),(R u101 Z2742 101)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3959,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1163 71),Z2201,(R Z2885 u64 64)⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4043,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,(R (R Z1469 u25 25) u61 61),Z2380,Z3335⟩,⟨⟨Z790,Z4111,Z790,Z790⟩,(R u37 (R u1 Z1672 1) 37),Z2626,Z3652⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3905,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1018 u92 92),(R u101 Z1940 101),Z2773⟩,⟨⟨(R u71 Z362 71),(R Z3976 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1195,Z2258,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,Z1554,Z2420,Z3424⟩,⟨⟨(R u1 Z814 1),Z4128,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1754,Z2654,Z3708⟩⟩,⟨⟨⟨Z141,Z3925,Z141,Z141⟩,(R Z1075 u69 69),Z2034,Z2798⟩,⟨⟨(R u65 Z424 65),Z3993,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,(R u101 Z2304 101),Z3158⟩,⟨⟨(R Z702 u94 94),Z4075,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1585,(R Z2482 u128 128),Z3500⟩,⟨⟨Z876,Z4144,Z876,Z876⟩,Z1830,Z2675,Z3762⟩⟩,⟨⟨⟨Z247,Z3943,Z247,Z247⟩,Z1125,(R u121 Z2102 121),Z2833⟩,⟨⟨Z494,Z4010,Z494,Z494⟩,(R u121 Z1277 121),Z2356,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4095,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1608,(R (R Z2562 u49 49) u58 58),Z3610⟩,⟨⟨(R u90 Z907 90),Z4160,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u37 Z1873 37),Z2691,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,Z969,(R u37 Z1910 37),Z2755⟩,⟨⟨(R u71 Z322 71),(R Z3964 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1171 71),Z2214,Z2898⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4047,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1487,Z2385,Z3352⟩,⟨⟨Z797,Z4115,Z797,Z797⟩,(R u101 (R u65 Z1704 65) 101),(R Z2641 u123 123),Z3658⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3909,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1023,(R u37 (R u7 Z1971 7) 37),Z2783⟩,⟨⟨(R u71 Z366 71),Z3980,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1200,Z2264,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z631,Z4063,Z631,Z631⟩,Z1558,Z2432,Z3434⟩,⟨⟨(R u65 Z843 65),Z4132,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1760,Z2658,Z3715⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,Z1097,Z2051,Z2803⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3997,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1226,(R u101 Z2317 101),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z713 7),Z4080,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1590,(R Z2486 u128 128),Z3509⟩,⟨⟨Z891,Z4148,Z891,Z891⟩,(R Z1842 u44 44),Z2679,Z3780⟩⟩,⟨⟨⟨Z288,Z3947,Z288,Z288⟩,Z1129,Z2117,Z2841⟩,⟨⟨Z500,Z4014,Z500,Z500⟩,Z1341,Z2362,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z758,Z4099,Z758,Z758⟩,(R (R Z1628 u28 28) u64 64),Z2568,Z3615⟩,⟨⟨Z917,Z4164,Z917,Z917⟩,(R u37 Z1883 37),Z2696,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3895,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z991 u28 28),(R u101 Z1932 101),Z2764⟩,⟨⟨(R u71 Z331 71),(R Z3968 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1177,(R Z2221 u123 123),(R Z2909 u128 128)⟩,⟨⟨(R u74 Z576 74),Z4051,(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R Z1497 u94 94) u125 125),Z2404,Z3382⟩,⟨⟨Z801,Z4119,Z801,Z801⟩,Z1727,(R Z2646 u123 123),Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3914,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,(R u101 (R u71 Z1997 71) 101),Z2790⟩,⟨⟨(R u71 Z370 71),Z3985,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,Z2268,(R u59 (R u57 Z3015 57) 59)⟩,⟨⟨(R Z647 u69 69),Z4067,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1563,Z2450,Z3443⟩,⟨⟨(R u65 Z851 65),Z4136,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1765,Z2662,Z3752⟩⟩,⟨⟨⟨Z181,Z3934,Z181,Z181⟩,Z1102,Z2055,Z2807⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4002,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,Z1231,Z2330,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4086,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1595,(R u121 Z2523 121),Z3515⟩,⟨⟨Z897,Z4152,Z897,Z897⟩,Z1849,Z2683,Z3801⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3951,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1139 7),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2856⟩,⟨⟨Z525,Z4035,Z525,Z525⟩,Z1384,Z2369,Z3318⟩,⟨⟨Z775,Z4103,Z775,Z775⟩,(R (R Z1632 u28 28) u64 64),(R Z2588 u122 122),Z3619⟩,⟨Z942,(R u101 Z1890 101),(R u37 Z2703 37),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z996 u28 28),(R u101 Z1936 101),Z2768⟩,⟨⟨(R u7 Z335 7),(R Z3972 u14 14),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1189,Z2254,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z585 74),Z4055,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1504,Z2411,Z3388⟩,⟨⟨Z807,Z4124,Z807,Z807⟩,Z1734,Z2650,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,Z2025,Z2794⟩,⟨⟨(R (R (R Z410 u10 10) u25 25) u41 41),Z3989,(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R Z410 u10 10) u25 25) u41 41)⟩,Z1217,Z2276,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u74 Z685 74),Z4071,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1581,(R (R Z2461 u44 44) u64 64),Z3475⟩,⟨⟨Z864,Z4140,Z864,Z864⟩,Z1813,Z2666,Z3758⟩⟩,⟨⟨⟨Z186,Z3938,Z186,Z186⟩,Z1115,Z2059,Z2813⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4006,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u121 (R u90 Z1270 90) 121),Z2341,Z3211⟩,⟨⟨(R u71 Z739 71),Z4090,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1603,Z2537,Z3534⟩,⟨⟨Z903,Z4156,Z903,Z903⟩,Z1867,Z2687,Z3823⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3955,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1146 7),Z2170,(R Z2880 u64 64)⟩,⟨⟨Z540,Z4039,Z540,Z540⟩,(R (R Z1391 u92 92) u123 123),Z2374,Z3327⟩,⟨⟨(R Z780 u14 14),Z4107,(R Z780 u14 14),(R Z780 u14 14)⟩,(R (R Z1656 u94 94) u128 128),(R Z2593 u122 122),Z3635⟩,⟨Z948,(R u101 Z1896 101),(R u101 Z2729 101),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z961,Z1905,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z319 71),(R Z3960 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1165 71),Z2203,Z2886⟩,⟨⟨(R (R Z568 u10 10) u44 44),Z4044,(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R (R Z1470 u25 25) u61 61),Z2381,Z3337⟩,⟨⟨Z791,Z4112,Z791,Z791⟩,(R u101 (R u65 Z1692 65) 101),Z2627,Z3653⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3906,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1020 u92 92),(R u101 Z1941 101),Z2776⟩,⟨⟨(R u71 Z363 71),(R Z3977 u14 14),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1196,Z2259,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4060,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1555,Z2424,Z3427⟩,⟨⟨(R u1 Z817 1),Z4129,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1755,Z2655,Z3710⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,Z1076,Z2035,Z2799⟩,⟨⟨(R u65 Z427 65),Z3994,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1223,(R u101 Z2307 101),Z3178⟩,⟨⟨Z705,Z4076,Z705,Z705⟩,Z1586,Z2483,Z3501⟩,⟨⟨Z877,Z4145,Z877,Z877⟩,Z1831,Z2676,Z3763⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z3944,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1126 u94 94),(R u121 Z2106 121),Z2834⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,(R u121 Z1279 121),Z2358,Z3257⟩,⟨⟨(R u71 Z748 71),Z4096,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1609,(R (R Z2563 u49 49) u58 58),Z3612⟩,⟨⟨(R u90 Z908 90),Z4161,(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 Z1875 37),Z2692,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,Z970,(R u37 Z1912 37),Z2758⟩,⟨⟨(R u71 Z327 71),(R Z3965 u14 14),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1172 71),(R Z2217 u123 123),Z2901⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4048,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R Z1494 u94 94),Z2388,Z3372⟩,⟨⟨Z798,Z4116,Z798,Z798⟩,Z1712,(R Z2642 u123 123),Z3660⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3910,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1025,(R u37 (R u7 Z1973 7) 37),Z2784⟩,⟨⟨(R u71 Z367 71),Z3982,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1201,Z2265,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z632,Z4064,Z632,Z632⟩,Z1559,Z2434,Z3436⟩,⟨⟨(R u65 Z845 65),Z4133,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1761,Z2659,Z3716⟩⟩,⟨⟨⟨Z164,Z3931,Z164,Z164⟩,Z1098,Z2052,Z2804⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3998,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1227,(R u101 Z2320 101),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z716 7),Z4083,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1591,(R Z2487 u128 128),Z3510⟩,⟨⟨(R u90 Z892 90),Z4149,(R u90 Z892 90),(R u90 Z892 90)⟩,(R Z1843 u44 44),Z2680,Z3782⟩⟩,⟨⟨⟨Z290,Z3948,Z290,Z290⟩,(R u7 Z1132 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z2843⟩,⟨⟨Z503,Z4015,Z503,Z503⟩,Z1358,Z2365,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z764,Z4100,Z764,Z764⟩,(R (R Z1629 u28 28) u64 64),Z2571,Z3616⟩,⟨⟨Z918,Z4165,Z918,Z918⟩,(R u37 Z1885 37),Z2697,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3896,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z992 u28 28),(R u101 Z1933 101),Z2765⟩,⟨⟨(R u71 Z332 71),(R Z3969 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1182,(R Z2222 u123 123),(R Z2910 u128 128)⟩,⟨⟨Z577,Z4052,Z577,Z577⟩,(R (R Z1498 u94 94) u125 125),Z2407,Z3384⟩,⟨⟨Z802,Z4120,Z802,Z802⟩,Z1728,Z2647,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1051,(R u101 (R u71 Z1999 71) 101),Z2791⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,Z1212,Z2269,Z3052⟩,⟨⟨(R Z651 u69 69),Z4068,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1571,(R (R Z2456 u44 44) u64 64),Z3449⟩,⟨⟨(R u65 Z853 65),Z4137,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1773,Z2663,Z3753⟩⟩,⟨⟨⟨Z183,Z3935,Z183,Z183⟩,Z1103,Z2056,Z2808⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4003,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1233,Z2332,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z725 7),Z4087,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1597,(R u121 Z2525 121),Z3527⟩,⟨⟨(R u90 Z899 90),Z4153,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1852,Z2684,Z3806⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3952,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u7 Z1141 7),(R u74 Z2147 74),Z2858⟩,⟨⟨Z529,Z4036,Z529,Z529⟩,(R Z1388 u92 92),Z2370,Z3319⟩,⟨⟨Z776,Z4104,Z776,Z776⟩,(R (R Z1653 u92 92) u94 94),(R Z2589 u122 122),Z3620⟩,⟨Z943,(R u101 Z1891 101),(R u37 Z2710 37),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,Z999,(R u101 Z1937 101),Z2770⟩,⟨⟨(R u7 Z339 7),(R Z3973 u14 14),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1191,Z2255,(R u121 Z2944 121)⟩,⟨⟨(R Z597 u92 92),Z4056,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1509,Z2414,Z3390⟩,⟨⟨Z809,Z4125,Z809,Z809⟩,Z1735,Z2651,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3922,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1060,Z2028,Z2795⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3990,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1219,(R u37 Z2278 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u74 Z689 74),Z4072,(R u74 Z689 74),(R u74 Z689 74)⟩,Z1582,Z2462,Z3477⟩,⟨⟨Z865,Z4141,Z865,Z865⟩,Z1814,Z2667,Z3759⟩⟩,⟨⟨⟨Z187,(R Z3939 u14 14),Z187,Z187⟩,Z1121,Z2060,Z2815⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4007,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u121 (R u90 Z1271 90) 121),Z2343,(R u59 Z3229 59)⟩,⟨⟨(R u71 Z740 71),Z4091,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1604,Z2541,Z3572⟩,⟨⟨(R u90 Z904 90),Z4157,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1868,Z2688,Z3824⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3956,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u7 Z1148 7),(R (R Z2192 u41 41) u44 44),(R Z2881 u64 64)⟩,⟨⟨Z541,Z4040,Z541,Z541⟩,(R (R Z1392 u92 92) u123 123),Z2375,Z3328⟩,⟨⟨(R Z782 u14 14),Z4108,(R Z782 u14 14),(R Z782 u14 14)⟩,(R (R Z1657 u92 92) u128 128),Z2594,Z3641⟩,⟨Z950,(R u101 Z1898 101),(R u101 Z2732 101),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
