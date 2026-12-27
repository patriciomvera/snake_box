import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2468318 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 125354795368476) (lf 548869) (lf 548869)) (lf 8560118009301034107016) (lf 647245) (lf 811059)) (node (node (lf 1695889) (lf 12482797626) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 1108007568553951382) (lf 9445881521099734106334)) (node (node (lf 120407060603027) (lf 138553766936676) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 130307766132901) (lf 3309885)) (node (lf 55528894308389) (lf 140200686117023) (lf 139104396091621) (lf 3441023))) (node (node (node (lf 4630585349) (lf 125355600674856) (lf 4630585349) (lf 4630585349)) (lf 97318390292645) (lf 1679437) (lf 974903)) (node (node (lf 11879456905) (lf 14362869824) (lf 11879456905) (lf 11879456905)) (lf 3557187619) (lf 9224371956933029675162) (lf 3195139)) (node (lf 120957017759884) (lf 9224227823600260169882) (lf 131407143297191) (lf 3244363)) (node (lf 125905424130181) (lf 141300197744825) (lf 1957999) (lf 548871))) (node (node (node (lf 1368199) (lf 126455380754476) (lf 1368199) (lf 1368199)) (lf 7449468971) (lf 909391) (lf 8523833451)) (node (node (lf 1243008891726479364) (lf 15436636262) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 3557187605) (lf 8523604059) (lf 3326223)) (node (lf 14966841503) (lf 8389140509) (lf 132506789159081) (lf 3359079)) (node (lf 100616656707747) (lf 680003) (lf 140203907735727) (lf 16912539772))) (node (node (node (lf 86321394720901) (lf 138550545711156) (lf 86321394720901) (lf 86321394720901)) (lf 62125695688749) (lf 1522266157645053970) (lf 141304224653533)) (node (node (lf 7896026205551489900678) (lf 15301640271) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 7181492323) (lf 3457321)) (node (lf 87650737709102135901454371) (lf 34638576148511) (lf 62129722712109) (lf 3408249)) (node (lf 1333091880732491784) (lf 15369543813) (lf 132507192074417) (lf 15436284006)))) (node (node (node (node (lf 1204357) (lf 139648446742556) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 745539) (lf 2023635)) (node (node (lf 1695903) (lf 13893058618) (lf 1695903) (lf 1695903)) (lf 106114751766673) (lf 1794139) (lf 9445881518900173848766)) (node (node (lf 981871590655615122) (lf 139653412798566) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 1062977070778040484) (lf 3522881)) (node (lf 88253503491431971867082756) (lf 140200551866543) (lf 139104396091565) (lf 10470088732))) (node (node (node (lf 11074084997) (lf 139649252048936) (lf 11074084997) (lf 11074084997)) (lf 130303739125925) (lf 14832771277) (lf 17114783975)) (node (node (lf 7674638256168252833928) (lf 138551351017536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 8389369933) (lf 3326211)) (node (lf 4228112407) (lf 8389140539) (lf 9076843046387410583718) (lf 3227987)) (node (lf 125906229436549) (lf 141300197695665) (lf 69826572574823) (lf 1638535))) (node (node (node (lf 84122371432581) (lf 100067638165556) (lf 84122371432581) (lf 84122371432581)) (lf 11879702699) (lf 1958095) (lf 16980599019)) (node (node (lf 1252017190627065862) (lf 16913031292) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12349513906) (lf 140202699579551) (lf 3211543)) (node (lf 4362346525) (lf 8388976669) (lf 1080992018976014504) (lf 3285391)) (node (lf 127005875314855) (lf 1728707) (lf 140203773452463) (lf 11543969836))) (node (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (lf 62125695672361) (lf 14698602707) (lf 139105000063196)) (node (node (lf 101715094462601) (lf 16107823216) (lf 101715094462601) (lf 101715094462601)) (lf 9076626847213796245654) (lf 15772475619) (lf 3178801)) (node (lf 15235063971) (lf 69823216672815) (lf 62129722662989) (lf 3506553)) (node (lf 101716705222823) (lf 127008023060679) (lf 9445818464107210014928) (lf 92369446043676)))) (node (node (node (node (lf 1335431) (lf 102265856147496) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 1794253) (lf 2056371)) (node (node (lf 3288473609) (lf 131953878499386) (lf 3288473609) (lf 3288473609)) (lf 132504104607913) (lf 14832853203) (lf 141304358904001)) (node (lf 1946378261) (lf 138001528610971) (lf 1892455) (lf 3227973)) (node (lf 99517413499043) (lf 7084410014100092207262) (lf 130307497500845) (lf 12080021511))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 792728653582860428) (lf 13758931085) (lf 16577781943)) (node (node (lf 5570224147) (lf 647235) (lf 5570224147) (lf 5570224147)) (lf 12148170899) (lf 14832853149) (lf 3211529)) (node (lf 10805829783) (lf 3959791645) (lf 128108608659657) (lf 3440993)) (node (lf 1368103) (lf 1153027620231119024) (lf 110620845065368920025317422) (lf 1695879))) (node (node (node (lf 110511187370117) (lf 13087703092) (lf 110511187370117) (lf 110511187370117)) (lf 11745452199) (lf 132505178579145) (lf 17114816731)) (node (node (lf 100615985504407) (lf 1753288) (lf 100615985504407) (lf 100615985504407)) (lf 1499191) (lf 778321) (lf 3359011)) (node (lf 106113677910169) (lf 11658900732827557789724) (lf 15906726059) (lf 3408241)) (node (lf 6715398561535624495238) (lf 13758963909) (lf 9372022478413690945710) (lf 12886147136))) (node (node (node (lf 918828892453732493) (lf 13893025846) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446953) (lf 14765670596) (lf 14093884496544902529086)) (node (node (lf 101165338640520) (lf 17047347326) (lf 101165338640520) (lf 101165338640520)) (lf 101717107974313) (lf 1876069) (lf 3359031)) (node (lf 12013887651) (lf 106115691405495) (lf 68726792429645) (lf 3375485)) (node (lf 128104447385737) (lf 128106595147973) (lf 9445818464106941382832) (lf 102265050841116)))) (node (node (node (node (lf 873787397950718084) (lf 13423149096) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430763) (lf 1794243) (lf 1126035161941164210)) (node (node (lf 9731940489) (lf 13087801408) (lf 9731940489) (lf 9731940489)) (lf 8855234388183685070992) (lf 16846151899) (lf 141304291786944)) (node (lf 87971467575436) (lf 1126004372998078634) (lf 13208400242012120989734) (lf 3293511)) (node (lf 95119098552453) (lf 1581121) (lf 8855504637150434525356) (lf 12482723847))) (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 1062946280693858444) (lf 1695823) (lf 8523849851)) (node (node (lf 14161240211) (lf 1753155) (lf 14161240211) (lf 14161240211)) (lf 12550824099) (lf 16980353181) (lf 3211535)) (node (lf 12819095707) (lf 4362510365) (lf 128108608430249) (lf 3391845)) (node (lf 56628540203047) (lf 1153027619828400288) (lf 140203907735787) (lf 15301927012))) (node (node (node (lf 110512261177481) (lf 14362771508) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 1080978823360118984) (lf 2072701)) (node (node (lf 118209782145171) (lf 16913072252) (lf 118209782145171) (lf 118209782145171)) (lf 11437512780695877238806) (lf 1859683) (lf 3309863)) (node (lf 106113677861009) (lf 35738356211759) (lf 15772442795) (lf 3359091)) (node (lf 1384489) (lf 13490495621) (lf 1657386792662171696) (lf 1245263))) (node (node (node (lf 647215) (lf 131953610063926) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 1802436) (lf 141304358953151)) (node (node (lf 10404368998033204142098) (lf 16913186940) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107875993) (lf 1603340847750348836) (lf 3359035)) (node (lf 55528088969251) (lf 106115691372719) (lf 132507057873069) (lf 3473789)) (node (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 974899) (lf 13423050780))))) (node (node (node (node (node (lf 548883) (lf 126454307012636) (lf 548883) (lf 548883)) (lf 10994736874783114616866) (lf 630851) (lf 13651140118577370775602)) (node (node (lf 1302663) (lf 13087752250) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 1108003719927611542) (lf 9445881521099734106302)) (node (node (lf 120409073885339) (lf 139653278580836) (lf 120409073885339) (lf 120409073885339)) (lf 864792845495992488) (lf 128108474179749) (lf 3277119)) (node (lf 55528088969221) (lf 105015911309487) (lf 132507057823949) (lf 1245191))) (node (node (node (lf 2483200005) (lf 126455112319016) (lf 2483200005) (lf 2483200005)) (lf 97318390292621) (lf 6241755205) (lf 8523800679)) (node (node (lf 14026940553) (lf 125357211287616) (lf 14026940553) (lf 14026940553)) (lf 3557187603) (lf 1810525) (lf 3227907)) (node (lf 1302559) (lf 4362559541) (lf 9076870068535266394310) (lf 3260747)) (node (lf 99517413499013) (lf 141300197744817) (lf 62129856929895) (lf 1105987))) (node (node (node (lf 1630343) (lf 131952938975276) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 1712335) (lf 8523833435)) (node (node (lf 1243022086335799300) (lf 16107044931) (lf 1243022086335799300) (lf 1243022086335799300)) (lf 1387137825643986964) (lf 8523603999) (lf 3358995)) (node (lf 1318945) (lf 3557138461) (lf 1080992019110461640) (lf 3424615)) (node (lf 127004935774371) (lf 811075) (lf 140203773485287) (lf 17046757502))) (node (node (node (lf 95117487743109) (lf 139650057355316) (lf 95117487743109) (lf 95117487743109)) (lf 62125695688745) (lf 1761491) (lf 1153060609606910172)) (node (node (lf 7896026205551422750854) (lf 15302516836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7010591510958326464662) (lf 15504023779) (lf 3522857)) (node (lf 11208532131) (lf 69823216705591) (lf 68726792478821) (lf 3424633)) (node (lf 97318121824421) (lf 8412634141899923931268) (lf 141303419347177) (lf 16107372656)))) (node (node (node (node (lf 1335429) (lf 94569274638376) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 12175328519692063703106) (lf 2023603)) (node (node (lf 1695919) (lf 14362820666) (lf 1695919) (lf 1695919)) (lf 132504104607917) (lf 6376104027) (lf 9408965512754617893054)) (node (node (lf 981886983952629915) (lf 138554572243056) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124557991190806554) (lf 1044961022799544484) (lf 3547567)) (node (lf 95119098552483) (lf 140200551866527) (lf 132507057627309) (lf 11275395112))) (node (node (node (lf 13221568645) (lf 98967589650476) (lf 13221568645) (lf 13221568645)) (lf 130303739125901) (lf 15906513101) (lf 17114783959)) (node (node (lf 1204243) (lf 139650862661696) (lf 1204243) (lf 1204243)) (lf 12282405043) (lf 6241755165) (lf 3350935)) (node (lf 6375596055) (lf 3959857197) (lf 9076870068535266164902) (lf 3277139)) (node (lf 6641602578041397330052) (lf 141300197695649) (lf 62129856897071) (lf 647175))) (node (node (node (lf 92918464454789) (lf 102266661453876) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 1712209) (lf 16980599003)) (node (node (lf 87421443301523) (lf 17047249022) (lf 87421443301523) (lf 87421443301523)) (lf 101167217918116) (lf 1004422578034032798) (lf 3277079)) (node (lf 4362346513) (lf 11658630516849915559964) (lf 16040960235) (lf 3309935)) (node (lf 127005338427555) (lf 1859779) (lf 8855513644349823500462) (lf 12080840756))) (node (node (node (lf 112711552966797) (lf 13087719478) (lf 112711552966797) (lf 112711552966797)) (lf 62126769446957) (lf 14430134419) (lf 140754468831452)) (node (node (lf 828750302635278472) (lf 16912449615) (lf 828750302635278472) (lf 828750302635278472)) (lf 9076653869361651826838) (lf 15504007331) (lf 3326257)) (node (lf 11476983971) (lf 69823216672799) (lf 62129722662957) (lf 3539321)) (node (lf 128105521160359) (lf 7896134315035445444742) (lf 9445818464107210014896) (lf 94568469331996)))) (node (node (node (node (lf 1335443) (lf 105564391079976) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 1925325) (lf 1859795)) (node (node (lf 5435957257) (lf 138550948364346) (lf 5435957257) (lf 5435957257)) (lf 132503030800529) (lf 16846135515) (lf 141304224686273)) (node (lf 6241361941) (lf 102816351084699) (lf 13208400242012121219142) (lf 3293509)) (node (lf 125905692565667) (lf 9371810785588751483038) (lf 139104127393965) (lf 12080701492))) (node (node (node (lf 882795696314450053) (lf 11543273516) (lf 882795696314450053) (lf 882795696314450053)) (lf 1062946280693907620) (lf 15906611405) (lf 16577650871)) (node (node (lf 82814444134824463330082835) (lf 1695811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550856883) (lf 139103053766813) (lf 3227913)) (node (lf 12819112095) (lf 8389091373) (lf 128108608659625) (lf 3490145)) (node (lf 30239321546787) (lf 1153027620231119008) (lf 110621361578709332567638062) (lf 1753095))) (node (node (node (lf 110512261111941) (lf 13423247412) (lf 110512261111941) (lf 110512261111941)) (lf 12819226795) (lf 114912724066449) (lf 17114816699)) (node (node (lf 118208171548823) (lf 15302459492) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 6376005665) (lf 3391779)) (node (lf 88521223381137) (lf 1564735) (lf 16040943843) (lf 3441009)) (node (lf 8486285992611741450374) (lf 125907840344261) (lf 1974385) (lf 1245251))) (node (node (node (lf 918828892453707908) (lf 14362787894) (lf 918828892453707908) (lf 918828892453707908)) (lf 62125695639569) (lf 1802450) (lf 14093884496544902398014)) (node (node (lf 828750302635278472) (lf 15302574180) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107974297) (lf 1603340847750594628) (lf 3408183)) (node (lf 15235113123) (lf 106115691405487) (lf 68726792429613) (lf 3391869)) (node (lf 101716705222793) (lf 110514274869385) (lf 9445818463007429755056) (lf 105563585773596)))) (node (node (node (node (lf 1089541) (lf 11274936360) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 1925315) (lf 2023543)) (node (node (lf 10805715085) (lf 13423345728) (lf 10805715085) (lf 10805715085)) (lf 8855301943827497287824) (lf 14967070875) (lf 141304157569216)) (node (lf 120957017759898) (lf 1126004372998078618) (lf 131407277777123) (lf 3342663)) (node (lf 125905692598437) (lf 1441187619047604256) (lf 9298240007368015970476) (lf 12483354682))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 1433647) (lf 663631) (lf 8389615723)) (node (node (lf 945853788618670227) (lf 1753283) (lf 945853788618670227) (lf 945853788618670227)) (lf 12550824083) (lf 139103053652125) (lf 3244303)) (node (lf 14966579355) (lf 8389140533) (lf 132506789388489) (lf 3424613)) (node (lf 88858040197222780681601030) (lf 1597507) (lf 132507192090799) (lf 15436144742))) (node (node (node (lf 110512261243017) (lf 125356405981236) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 941365585509941392) (lf 8389615709)) (node (node (lf 118209782210711) (lf 17047289982) (lf 118209782210711) (lf 118209782210711)) (lf 11437512784544503480342) (lf 6913040483) (lf 3326247)) (node (lf 864779649745649808) (lf 35738356211743) (lf 9224444023324234498218) (lf 3391859)) (node (lf 1333091880732508196) (lf 125907571875973) (lf 1657386792661942320) (lf 1695896))) (node (node (node (lf 9961593105864873607174) (lf 138550679928886) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 122609976533143) (lf 141304358887647)) (node (node (lf 102815008792731) (lf 17047404670) (lf 102815008792731) (lf 102815008792731)) (lf 106115288703145) (lf 130307497681093) (lf 3195197)) (node (lf 55528894275619) (lf 106115691372703) (lf 139104127639781) (lf 3359103)) (node (lf 8560081976655523119240) (lf 1044945627757707400) (lf 1007715) (lf 10469629980))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131951865233436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10994736881380318609451) (lf 745551) (lf 2056439)) (node (node (lf 1433735) (lf 13423296570) (lf 1433735) (lf 1433735)) (lf 97318390276241) (lf 1108007568553853078) (lf 9445881521099733975230)) (node (node (lf 102815008776339) (lf 131956831289446) (lf 102815008776339) (lf 102815008776339)) (lf 833265998702641304) (lf 130307497435301) (lf 3350935)) (node (lf 55528894341157) (lf 105015911309471) (lf 132507057823917) (lf 1245319))) (node (node (node (lf 4630683653) (lf 131952670539816) (lf 4630683653) (lf 4630683653)) (lf 130304007577771) (lf 7315628109) (lf 8523800631)) (node (node (lf 11879587985) (lf 126456722931776) (lf 11879587985) (lf 11879587985)) (lf 3959873587) (lf 8389369947) (lf 3252619)) (node (lf 2214846487) (lf 4362559533) (lf 9076870068535266394278) (lf 3293515)) (node (lf 125906229502117) (lf 141300197744801) (lf 69826572574827) (lf 1597575))) (node (node (node (lf 1122313) (lf 138550008840236) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 1695943) (lf 8523833403)) (node (node (lf 1237015) (lf 16107724912) (lf 1237015) (lf 1237015)) (lf 101716973740197) (lf 140202699612375) (lf 3178773)) (node (lf 4362346527) (lf 8389042221) (lf 1080992019110461608) (lf 3162479)) (node (lf 100617059377319) (lf 1614019) (lf 131407411994799) (lf 10470227996))) (node (node (node (lf 95118293082253) (lf 102266795671606) (lf 95118293082253) (lf 95118293082253)) (lf 35737416605737) (lf 1794259) (lf 140754468946156)) (node (node (lf 88520954929289) (lf 15436734566) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651925158) (lf 15772459235) (lf 3195179)) (node (lf 11476967587) (lf 69823216705583) (lf 59930565189677) (lf 3449251)) (node (lf 92919941079177) (lf 1630279) (lf 141303419347121) (lf 16912679036)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 1695949) (lf 2056419)) (node (node (lf 927837191354318982) (lf 125356808634426) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833297) (lf 104576584825608357357961242) (lf 141304359002353)) (node (node (lf 981886983952621714) (lf 139654083887216) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911276699) (lf 1062975421309026468) (lf 3178821)) (node (lf 99517145063587) (lf 140200551833775) (lf 139104127590605) (lf 11543085063))) (node (node (node (lf 11074117765) (lf 100067101294636) (lf 11074117765) (lf 11074117765)) (lf 130304007577765) (lf 14832738501) (lf 17114783927)) (node (node (lf 1543675923) (lf 1638467) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 8389369885) (lf 3482023)) (node (lf 6375858207) (lf 3959857181) (lf 9076870067985174806694) (lf 3391835)) (node (lf 8412490009117514285188) (lf 141300197630113) (lf 69826572574767) (lf 1695751))) (node (node (node (lf 110510650499205) (lf 105565196386356) (lf 110510650499205) (lf 110510650499205)) (lf 12819243183) (lf 7583965261) (lf 16980598971)) (node (node (lf 100615582834835) (lf 1638479) (lf 100615582834835) (lf 100615582834835)) (lf 12148162724) (lf 1144036915530023070) (lf 3326231)) (node (lf 88521357631641) (lf 11658900736126495391788) (lf 15906726115) (lf 3342703)) (node (lf 127005875298467) (lf 1613893) (lf 9372026984762365821102) (lf 12215058486))) (node (node (node (lf 918820095555379332) (lf 13423263798) (lf 918820095555379332) (lf 918820095555379332)) (lf 62125695672337) (lf 14698569875) (lf 2089087)) (node (node (lf 87971199107208) (lf 16913129596) (lf 87971199107208) (lf 87971199107208)) (lf 9076653868811560468630) (lf 15772442787) (lf 3391797)) (node (lf 12013854883) (lf 96111964126363120197550110) (lf 68727060930605) (lf 3187075)) (node (lf 101716705222821) (lf 8486430125394151096454) (lf 8892402629997261095088) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 11274838056) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 1794255) (lf 1859763)) (node (node (lf 3288604689) (lf 139650460008506) (lf 3288604689) (lf 3288604689)) (lf 132504104607889) (lf 14832853147) (lf 141304291885296)) (node (lf 88521223397517) (lf 138001260044443) (lf 13208400242012121219110) (lf 3211591)) (node (lf 125906229436579) (lf 9371810785588483047582) (lf 9298240007368016167116) (lf 12214255623))) (node (node (node (lf 73735) (lf 13087637548) (lf 73735) (lf 73735)) (lf 1062946280693907596) (lf 14832738445) (lf 3080310)) (node (node (lf 10403111059) (lf 1597519) (lf 10403111059) (lf 10403111059)) (lf 12282388643) (lf 16980353229) (lf 3326217)) (node (lf 14966595743) (lf 8389091357) (lf 132506789404873) (lf 3514795)) (node (lf 30239724216359) (lf 1153027620231053472) (lf 110621361574202983892762670) (lf 1753223))) (node (node (node (lf 92919001391241) (lf 12080242740) (lf 92919001391241) (lf 92919001391241)) (lf 16040452267) (lf 132505178579089) (lf 16846250171)) (node (node (lf 118209782161559) (lf 15436677222) (lf 118209782161559) (lf 118209782161559)) (lf 11437512784544503578662) (lf 761937) (lf 3178789)) (node (lf 106113677893785) (lf 35738356244535) (lf 16846282987) (lf 3457393)) (node (lf 8486322024707362447494) (lf 112713432342661) (lf 62129856946225) (lf 1597592))) (node (node (node (lf 647185) (lf 125356540198966) (lf 647185) (lf 647185)) (lf 91880723694654925561987088) (lf 1720516) (lf 14093884496544365527102)) (node (node (lf 101165808427144) (lf 15436791910) (lf 101165808427144) (lf 101165808427144)) (lf 106115288719529) (lf 1603340847750594596) (lf 3424567)) (node (lf 8338730055520019054755) (lf 106115691405471) (lf 132507057873125) (lf 3416479)) (node (lf 128104984289417) (lf 1044949476249747652) (lf 1007735) (lf 10469531676)))) (node (node (node (node (lf 1409359877) (lf 13892911144) (lf 1409359877) (lf 1409359877)) (lf 1417261) (lf 1925339) (lf 1040503)) (node (node (lf 11879456909) (lf 12885549120) (lf 11879456909) (lf 11879456909)) (lf 1466419) (lf 14698569883) (lf 3162371)) (node (lf 990879889489084556) (lf 1126004372998013082) (lf 128108608643239) (lf 3162443)) (node (lf 99517145063557) (lf 106115691389105) (lf 9298226494919463764140) (lf 12885426183))) (node (node (node (lf 1122439) (lf 14362705964) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 647239) (lf 8389615707)) (node (node (lf 29139004465171) (lf 15301640259) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 1135028616763637916) (lf 3260687)) (node (lf 12819095703) (lf 4362444829) (lf 132506789388457) (lf 3457381)) (node (lf 88859811084653856798556166) (lf 565315) (lf 140203907735783) (lf 16107233392))) (node (node (node (lf 6198790635083801870468) (lf 126455917625396) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8781505959783715651750) (lf 1080978823360118928) (lf 8389501021)) (node (node (lf 6715326495144419672198) (lf 1753167) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091735) (lf 7181475939) (lf 3375401)) (node (lf 1335331) (lf 69823350956087) (lf 1941613) (lf 3252619)) (node (lf 1333088032240467976) (lf 15369609413) (lf 1657386792527724592) (lf 1753240))) (node (node (node (lf 1302673) (lf 139650191573046) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 1108007568553951430) (lf 141304358756543)) (node (node (lf 120407194837147) (lf 126459138850916) (lf 120407194837147) (lf 120407194837147)) (lf 106115288703129) (lf 130307497681061) (lf 3244349)) (node (lf 29140078370853) (lf 140200686117047) (lf 130307900350637) (lf 3383707)) (node (lf 8560118005452542083208) (lf 1044949476249747592) (lf 1007667) (lf 13892812828))))) (node (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (lf 102816082665643) (lf 876623) (lf 2023651)) (node (node (lf 1433759) (lf 12482895930) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 864792845495894168) (lf 1062977070778040516) (lf 3440961)) (node (lf 55528894275589) (lf 140200551866551) (lf 139104396091597) (lf 10469212167))) (node (node (node (lf 9463472261) (lf 138549740404776) (lf 9463472261) (lf 9463472261)) (lf 95119232770189) (lf 14027432133) (lf 7986798647)) (node (node (lf 14027202705) (lf 131954281152576) (lf 14027202705) (lf 14027202705)) (lf 3691405347) (lf 6241869853) (lf 3285391)) (node (lf 2080595991) (lf 4362559517) (lf 8781695141208057757862) (lf 3342667)) (node (lf 125905692565637) (lf 106115288670369) (lf 62129856929839) (lf 1638407))) (node (node (node (lf 1188959098322862084) (lf 139649520484396) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449600047) (lf 1827023) (lf 17114833147)) (node (node (lf 30238650327059) (lf 16912449603) (lf 30238650327059) (lf 30238650327059)) (lf 101167217918116) (lf 140202699612319) (lf 3227925)) (node (lf 2214830097) (lf 8389042205) (lf 1080992019110232232) (lf 3211631)) (node (lf 127005338443943) (lf 1630403) (lf 140203773485231) (lf 11275534376))) (node (node (node (lf 112711552868493) (lf 105565330604086) (lf 112711552868493) (lf 112711552868493)) (lf 26941055115281) (lf 1728659) (lf 140754468946140)) (node (node (lf 101715631349911) (lf 16107044943) (lf 101715631349911) (lf 101715631349911)) (lf 9076653869361651925142) (lf 15369789603) (lf 3326251)) (node (lf 12013838499) (lf 69823216705567) (lf 68727060930661) (lf 3473785)) (node (lf 128104447402149) (lf 1468216364241534982) (lf 141303419314353) (lf 17046896766)))) (node (node (node (node (lf 1204359) (lf 100066832859176) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 1679555) (lf 2056403)) (node (node (lf 1187857) (lf 126456320278586) (lf 1187857) (lf 1187857)) (lf 106114751733905) (lf 14967087323) (lf 141304359002305)) (node (node (lf 1286173) (lf 139654889193596) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 1062977070777794724) (lf 3195205)) (node (lf 125905424130211) (lf 140200551833759) (lf 139104127590573) (lf 11543830572))) (node (node (node (lf 13221601413) (lf 102266124582956) (lf 13221601413) (lf 13221601413)) (lf 130303739076749) (lf 15906480325) (lf 16577781975)) (node (node (lf 1812127763) (lf 1638595) (lf 1812127763) (lf 1812127763)) (lf 12148170915) (lf 16980353243) (lf 3547567)) (node (lf 10805829787) (lf 8389091381) (lf 132506789404901) (lf 3318163)) (node (lf 8412526037914533249156) (lf 869299194036617376) (lf 69826438291503) (lf 1105999))) (node (node (node (lf 92919001325701) (lf 12080144436) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 7583965201) (lf 17114816747)) (node (node (lf 118207768879251) (lf 1695944) (lf 118207768879251) (lf 118207768879251)) (lf 12349513892) (lf 778333) (lf 3195163)) (node (lf 106113677910173) (lf 11658900736126495326236) (lf 16846266603) (lf 3375473)) (node (lf 127005875364007) (lf 1459208065340948484) (lf 9372026984762097385646) (lf 12483493946))) (node (node (node (lf 918828891648401540) (lf 12214460470) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416572945) (lf 14832787653) (lf 14093884496544902529118)) (node (node (lf 101165808427158) (lf 17046683727) (lf 101165808427158) (lf 101165808427158)) (lf 106115288719541) (lf 8634112179769926238370) (lf 3522869)) (node (lf 15235080355) (lf 96114251527134608856825886) (lf 62129722466349) (lf 3219847)) (node (lf 128104984289445) (lf 8486466157489704943750) (lf 9445818464107209818288) (lf 100066027552796)))) (node (node (node (node (lf 1597603) (lf 13087604776) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 1925327) (lf 1728691)) (node (node (lf 5436219409) (lf 12885450816) (lf 5436219409) (lf 5436219409)) (lf 7084346957107568115856) (lf 14967070931) (lf 141304291885248)) (node (lf 121506840682651) (lf 855786745484361882) (lf 13208400238163494748198) (lf 3227975)) (node (lf 99517413531813) (lf 9371806279240076607646) (lf 9298240007368016167084) (lf 12214919222))) (node (node (node (lf 188423) (lf 13423181868) (lf 188423) (lf 188423)) (lf 1062944631225090188) (lf 8707854109071898083468) (lf 2056315)) (node (node (lf 12013723795) (lf 1695939) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 14832738461) (lf 3162383)) (node (lf 10671579287) (lf 4362510381) (lf 132506789404841) (lf 3375461)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 132507192090855) (lf 15301640199))) (node (node (node (lf 110511187435657) (lf 13893009460) (lf 110511187435657) (lf 110511187435657)) (lf 12819226791) (lf 132505178546321) (lf 16846119099)) (node (node (lf 100615985488019) (lf 16107765872) (lf 100615985488019) (lf 100615985488019)) (lf 11437512784544503578646) (lf 1585318752055590944) (lf 3211559)) (node (lf 106113677893777) (lf 69823350956091) (lf 16040943787) (lf 3482023)) (node (lf 8486322024707295297670) (lf 15369576645) (lf 1657386792662171728) (lf 1638552))) (node (node (node (lf 647199) (lf 126456051843126) (lf 647199) (lf 647199)) (lf 97318524526761) (lf 14765670596) (lf 14093884494345342271550)) (node (node (lf 1269787) (lf 16107880560) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 1603336999258325028) (lf 3522871)) (node (lf 1351717) (lf 140200686117051) (lf 139104396091627) (lf 3441021)) (node (lf 6789194545579406164104) (lf 936859236700815496) (lf 974947) (lf 13087506460)))) (node (node (node (node (lf 2483101701) (lf 14362673192) (lf 2483101701) (lf 2483101701)) (lf 7315267629) (lf 1053962173398220994) (lf 974951)) (node (node (lf 10805715081) (lf 13893107776) (lf 10805715081) (lf 10805715081)) (lf 3691421747) (lf 16846119067) (lf 3187075)) (node (lf 120956816408716) (lf 1126002723126591642) (lf 131407143526567) (lf 3195211)) (node (lf 125906229469349) (lf 106115691389089) (lf 9298240007367613317292) (lf 12886007872))) (node (node (node (lf 1237127) (lf 125355869110316) (lf 1237127) (lf 1237127)) (lf 7449485359) (lf 778319) (lf 8389615675)) (node (node (lf 29139004465157) (lf 15302418532) (lf 29139004465157) (lf 29139004465157)) (lf 1482805) (lf 1826911) (lf 3293455)) (node (lf 14966579351) (lf 8389140525) (lf 128108474212521) (lf 3539301)) (node (lf 88859811120685952352403462) (lf 581699) (lf 132507192058031) (lf 16912449543))) (node (node (node (lf 7379454313395251101828) (lf 131953475846196) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 1728595) (lf 1711436586065690716)) (node (node (lf 7895918115861830975622) (lf 1753295) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 100617327796375) (lf 6778806307) (lf 3408169)) (node (lf 2886000675) (lf 34638576148527) (lf 62129722712165) (lf 3375481)) (node (lf 1333091880732508168) (lf 13758931077) (lf 132507192107185) (lf 15302066276))) (node (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 999917328870719638) (lf 140203773386943)) (node (node (lf 102814874558611) (lf 131956697071716) (lf 102814874558611) (lf 102814874558611)) (lf 101716973658265) (lf 130307766132933) (lf 3277117)) (node (lf 55528357437477) (lf 140200686117039) (lf 139104127639725) (lf 3408255)) (node (lf 8560118009301034123400) (lf 1044949476249731208) (lf 811091) (lf 14362574876))))))
set_option maxRecDepth 524288 in
private def p2468318 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3542404ab181aa03ba557c0cd01d52ab609e808c89231244247847c939318744e44aab885a10a41fa4aa98c2e1202553c37b06f20232552c449088e21c440e88e50d0e0d4c5154aa3830a05f441049838c1e1a021c7c28f13050e361c6838f01192a8606a80f28d13015405446878d1218143434a9f8892110c2f84a9d80a2151a54dc0c509012a662718a84952f031454ac4bf09012a4e2ab82169523062c1048230951f08240ba4a8d852601640ff4a8b8c7219ca544c06502a6048234ec76d0d3a0012388c75d0e212a1e02d81fe8ecb176c3b1c7630eca1d4a359c75d0d652a1631485bd0a45264617a89909507120c242846909992a0614183b094ff10d40364a7d85f60b3a53dc33b11551c9e393840a94f3118c23a4a77855a0b3253ac18103c129ce0d882ec948f136c5138a4709e929c62ae866894df0a7c16c4a6d8c1211c2535c4b908e5262e17482e704ae262a534c3f308e9299e23a861705992996309852c94c70b2c530c61708e9297e02d83fa94b7011452d4a5d8302266a52dc1b103bd29660ab89928ef30a2413c808c8d6f09d435b807a8e7b197c3bc873c8d731ae403d491d8c8e247446d4a5789b6144a52ac06b046d269e3b586af14551b864d386e08d5b1ab43704a53819e02ea528c1c905c9293e0d282cc949b14bc2844a4b81b20ba2524c62110f91c86390840a948f260436f4a4581aa120a521c1b103b5290602281e0946b02d451a4a3f81aa0b9a4e4c61f1211039607281f68be715042f9491d8c8e232c47889c90c92183c48e4a3d8c3e1884484887d147703544d24a3983820b92391c3dd0a191a9e20586a70e4528de035823886bf06d41af82d4940f183c5034a35826e0432519c3db0a1528c610682369423138c2998a10945f03541744a2d89c618bc1f485310a5128ae31381b705a928a601b803905b1289e0db81da944b04dc08449c7938e199421689c8942712bc5094a2385660dc418d4a21892a042250fc2ad058d1c0e35e87490e051b1609a80a50119030600280c10d3a1db43624a1d89c60f5c298850a943706841f0850a943316dc2748522942f11a423e4a1581a20232509c46508e128460c7850884ff09fc0464a0f8aea2836272850694170f5c23a4a0980a20f641fd491d923a281e1e88470940b0a54140808c8e3b187431a424f814a093c046469f8d3e1c742054a038f8a18d430d861f0c42200c3ff87ef14031fe423180d507d2120a4ffc4db09e927f622785dc93f70fbc29c83ea938f19ac33385770b0e271a33bc13b0936133233ac6770bea19d24fcc5f90bfa19ca4fbc62506c60b5a4fac9e3011a27ce07d83850635278e10389e293e3095c0ff49ef87ae141a4f6c5a90bad27ae30686688e6b1a3c39a49e987d2121a4f3c0ff1105279638f840a93c70e0c18c49e1833e0b2a4efc62d05cd27761c4838b0119276e1b188aa93b3082418f49d786a60d744e8831a93ab12e44e9c46308e527463268653121d264e1b98992939f20b44df8830939b04bc4dbc31b063e04cc4db49cb8c2611ca4e4c649138f192c20f49c5935226624e1c337064620ba4e0c37f070202324afc1ff02c608023a0c95f0e8126fe1b882e6937b0cec3f249bb841208ca4dcc337067621124dbc253011926d6231862b09051ba631086e89367138c28346e98c6a1ba44cd49b183220b324d7c58f0a1126b60c882c6935710bc216866293531cf431a89a78d5a1d9a4d2c3e90c5e120a4d1c46708e92686302831a8ef31d5c3bc499f87ae142a4cec1c1056a0ba24cdc29f0585266626d84f6932f0df43168682932b00641e283c707f5264e1ba808c932307144c4c98906f2263e30582ea931b09344c5c133011926261bc82e2930f09f40e281fe8e73110c22283fc8ddb1bb439c498587ae25dc285498384fa02323a8c75113031dd439c497f831a0b1a4bec377063525ee15782c692f3119423949778c2611d24bac1650359247e31a891f073525ce1f485288d9f1b243b786ce92e325c41418287114d25c6418829110851b5e10186e50dad25be2c786648dcb1dbc372496d85fe0c04426488388ce02ea39dc7650e751e6e441879b003125ae17e82ff102525a614885f092cf1bc436e496589da18624b1c13b0211258630582c892bf1df43a7495d86c619ca4adc5ab0b46256603d840b0d721dbc38f4957883a12f24aac46312a70f3423a49518972199a39ac6470cc91cce39a8732929f118c241494d8ef61d3a4a5c2b105911d0e3b287428def0f8423b46af8d5e1bda3bdc77d0ef525263a187650f01251e3268618928b1d943b1494389c614cc292494192461d7a49fc137016a037249ec463090124ee25c86688deb1e043b286f4927306dc28a46ef8d5e1bba49bc46308f924d623384728eb31d6430149338c4e145430082d89263019411c46c185fe0b3a355c07b0d561b02497c065015124b60b581d6925716140d28508925308e411a816504351dce3ba8772924f1bc43af492588da1862491c77d0e811bc63be86f09243002400981ac923f1d8c3b287068d4b001403d86a10ede1ae2351c0050d4a1a8a384c6af0e11247625784b5083d246e06282d692331dcc376c7750ec11ba63b087750dd91ade35b876d0dd1245e0b282170837106c00c4915836e145430082d4837306e42d5851492272344488c3d708e1) (ReplayFast.packedGroup 6 0x5a430c4b21801a2c8259dc5890cd52ce626084c312b129965328486966f20ec421858701f3003407c4b35802a1cba599c8570cd6199c2bb85870c962cc600b8015001a1d6a597c017002a00343ae478b8cce192c33585930afe227c36780170f152c8e4448b22965b0abc3ba4b238d9e2c8a595c4bf16530f9423f46cf8cce19ac324864b0b26003207cc015002e1ca2057c0af01f21b3c0644b278c2611f2592c017002a1dba591c6670cd6192432585931643005c00a879a963f005c00a8744963b09a42ee4b1b96361fac19287f096370c9c19e882e9633189416a4b178c52170c2914b15826e02d40714b1380ca08c2588c60f08e52c3e2e184e90ab52c261b882f7161a0ebc13c877901a22c22586c28306020eba585c3e10062165411c4b0985660b8c17386050c620c6410481d2960f0824497801695cf0aec56f8014959f119c2384ab98cae12824fdc47f090218bc1f649e589ca18624e6c2bb057210624d0c05708ae02a24bec1030cae288a496c8cb15ce08d42188476919710cc464c42f08ed231632b87c3063523061598387117f194c18c48bb8ca625f245bc2790512226235fc60b1341001626087270d4e1afc00284df0eb122d615d8882915f20842b3882481970aec23380cb020a02ea44cc993011a03ec18b452b892a195c295886b85720c7a428c60f08e920d630b8476902f1fa40c088008fef0a7c16b47d5853e0b52295c65708321f0c15d831e8a4f149c303852a8f87041c20c47bd8c2e0ae43dcc3c508ed1ebe10382090e3202323d4c02f00d91e9611a82310af2161400b800d035d1e3e44f820d001a227c104820d0f1700543ae47898d222ae23c2c083139900663de80188eeb1f043ba476f8f0a1dba3b6c7970ed91d763cf875c8eb71e4c3ad47578f6a1d5a3aac7bb0ea91d163c487448e5f1ee4397472d8f861cb2395c78b0e551ca63c787288e4b1ea439247a3888a27ea20fc7b1083d1c163d78704878f010c1e343bb8f460eea3bec04112590fbe22283ee87d711141f543ed888a0fb238cc7b10e310f9e21e83bf07cd107e3d2841e802f005c20f400d801a107a00ac015083d006646280188eeb232400c476f8faa00623b6c86b00311d7644c80188eb7214400c4757917600623aac8c100311d163fb80188e5f22fc00c472d91960062395c81700311ca641a80188e4b22bc00c4719916e0062382c8b50031106620c8018878f0f1c00c43bb877600621e4c3c90031103e2078018878b0f1400c43cb87960062002c70500091bae38286ea8dcf1c1437346db8e0a1b6a366c7050d991ad638286b488171cbc205407b8e5e01ea389c72f0e251c5e397871888c31d7423046c78eba1b1a387c75d0e2d1c2e3b789e48d431dbc35046fb8ede1c3a371c76f0df51b4e3b687448da31c2c37146038eea180a246c77509191aee3ba86ba8d871d5c3aa41618efa0582059c77d0165180e3ad8602891b1cb424644618e52118235fc72b08c1102e392840a82c31b440b046bb8da60582059c6c3016501ee35f807a8d531aec03d40058d52001255ccab9159d1c0e138870293eb0acc4fa45b1888216c24e3c3c5138d28f630e8a3c939b02244e64b058c3e18d20dcc62703712ae61458ab8951b15045464a318afe28c24fdc3c713f5278e15989e296070abc4d849f7854a27da4c3c2f5130d06fe01c81be837700e40dd41bd807206f2230c3c108c116ce22085b28b6b11042da43cf877a0f3a023c035008d0f9e01d83e6819300dc06446bd870e1af2127c449049d1b1622386c4935b0abc4d6405f807a017a02ec03d00b9116e221845a88bb110c22e44598886116206fc03f01bd038e01f80e281bb00fc06e40e1807e0382496c2511259075602081d483a701040e945cb8892172a0e8c04103a1075e02081d6899b111c26643e3878a0f8a2e6c4490b99173e22485ce89df0f2c27744cb888e132a1f7c3c707dd0fae1e383ea8ba311242e843ed878e0fb2549c255152519de2238676927f00fc49f4b018b522bfe26d851495fb121c46f4afb8c5e0fa42914a5f87d2297a18ec31d00f52ae63488ab88d7b18b4329868a86db19c42ec82630cde176409682730d7a0db2350c6a100092be604b86b695ef175c2ee85a504e6256237cc77d0df12636052898c95eb139c0ba4af3850a02323acc77d0eb109ee146827b01192bc61048318925f195418c471f80ae24ba105c20b02e916c620585b10e3e1dbc3a34aef8ef61d7a4e7c2b310620bdc168863301aa273a576c63301b60b9a575c6110d092ba6249848f0d092b9e219843504692b9601f80410f8618b41764ae381aa11fa570c2b315bf19541068318923318e438e89190cbd2b763e381810fbd2b6e0c088fe95b3013c0754ad38caa152c2a88ad30d052b3e5678ab895af05bc0b6c16d0c312b561a3832f0fe12b4e305831895a30ddc3434acf8ca60ddc1408691140a03ec18b831b0c160ae45498682959b138c317852c890b06dc2d4851888ff11fc3048484959718bc1f484848e93031402280ec8e07098c139836f86de1af6381807a863b1d2435e4317863a184418b4ac98aba197a563c28b02ae24ba524c61d14912b160c0883e95870a7c5154ac18926125418d4abf8c4221ca497c457125d2af6032811895770d4c1da4ab986ee0ed255bc30107712ad606784809567)) (q (ReplayFast.packedGroup 6 0x3420f82bd16ed04461ec8a66800b1f3c00282c1110a0ce443f8347112604443cc8661000a0c041a1882f0506016c50a819903161e6c07880cf1115285611981f7040214e43be4799868620bc1a3889308e622243078465181619a226ec4dd17791c3630784768c070f3423c42eb86020a3c13e8aa7011a0344175448d819a03c2160c88b18e22212151c62918e500163e78811000a2212150c631142900160c0834711260a843b58761000a1bbc4c084a308e6183c1518a7109e90a8e0c0860102260b0a150c635160a31ac4474005868e224c002811186863024417400583021d844c0800509f20f3423a8463111500160c0834711260ce443f8693112215a444087990ec226045b0868f112a18743b586d10dde1d7c3bd8887000a0b0c2fe860105420a8c27b869d0042078413982630baa2ce2002c7610ebe02f408880bf0582180c2fd85ff09be0014351848d0e41180e4c084f7079a0f3c23a870d08be1a7c32186028d3b1a7438683ce98e717241bf868298e3016c17c8c6f81aa03c2636c2f901a203ca635c621111631544324c698c5e24da633c0f5026203c20bdc17b0d45319629789b298c7060427c492b8a5e24aa630c4bb0b0e19a262fc239046215e410d4c5982ae316262ec5b709d22bea62dc5b709d2149262bc8890966315a62cc14f011928b62718a2d17962bea55bc155156d315e25d8b2095d70df431683b307622bac1274a998a5e2a6262ac3e917b9314e2de86290d02050434144a181fa1282352c1b503661a92628c13f01b9313e31c865e989b1bc449182d90a2e312e06283e50905312615782b10f352d6e5ad867097d3159c5f44c47968216a45ad4c458c1211d2621c981185d31062b38c1295d704c409a8aea987f13cc61ec5fb0cbd30ee0c081da98730f3423b4c378b5a16944ac4c35833201a411c82311867154410d4c318c4616a452b4c2f879a13ca575caeb05cd30b615a8631039a0bb259ccb390cdd30ae5a085fb0a2530a627281ae984f11fc2418a830c2e05045764c25832e0b1a5b3c55f16cd308e23184708c8316a45a086750c822ce23a8c75109e53086062847e983f13a430c4c1d88ea306e01580f0983312bc2394c178c8619ba60ac3d908e9304e0c089fe982315ac2ec4c0f8c963036257866696472c8c4174c078e82144a602c889180a15dc2c38bfb180e2c82605c5930afe2c82604cc05164615fc5fd4c078c96199a602c6650cd619245fdc889095e2fea4e3c5810cca271c30685069807064c0d3841a97eb0b2c53182b1055e2fd2600c4e30a512ffe06284bf13f52ff630b847297f712d45904bf985e61f725fbc2cd0c2a0ac4157850d17eb0f841e24bf386760ca44254bd186522f425f6c25117d92fc65f7877515e30ae45784bef857603fc18d4bed82d6085a13fc29304fd2fae14f835d05ad2fa65a584f297cf065c50f49bf856626fa5f2c3e70e1e1c825f1c0b701c52f86428842d16212f162fe8670942b0bdc55382e505ce073c50a45658aca2f125efc2ab05e60ba25eec63301aa253a5edc2b5056e0f125ecc17f04d215ac5234bd7854e0aa435046b18042011c1e786fb0d612f56337894d0bad171e2e3868297a706dc0ef4bd186760cfc425882f059e068c0c8894b0f352f3e14583b4979b15cc5a74bcb84b207425e4c1a90e512f1e06c846b1349256e2ee85d9089e11344ad46f5854a0d8c51586f5168d11b623682b10c3124ae271892a92630a244984bc589ba2d3a5e1c245047e076a5e0c23f0b612efe26e84f286bf0a941af4bbd8e42137c3514bbb8f0e1fd44ac4bb98c6213ac0e68524976f0ca4197884c976b0a945154bb386ae2a2a5d8c3630ce1277e1be89de975f0ac43b641278252049c1854bad94521e525d5c43b0882175a5c2c4df17092ea627185310a112e9e234861893d318bc4f44ba589ce14325d1c62d17430aac177837d05c92e7e2d0855a973b23b400b800d002a1dd25cdc4bf0ce52c9632586490fb600345924b998bee18d25cbc5810cc52e56324864b165d2cd65c78b3497272cbc2c388a6972316242c98b8c971f16042c68b8d91d2005c006801500312cd647f88e30b0e005c0068b3496f316245bc4b8b8c92192c598478b8f1620c25c4c62110912e1e1b583690d712e160bc84f497070aac17782c6964b1f6c324864b16492d0e2ee8b43089e1ae200fc1db003e077a5c0cb6b054a21a25bfc2ab05de0b225bec2cd059e0aac1834b7b887611042ed4b798b1e23fa5bbc3c9079618625bac8ef0d1e22725a2c62f0a622d125b9c25f03b52dc65b888ab0d1a229a5b8c68f0d2624325b7c58f0cd12db6220843f0cdd2dae1e083c30eb10d9e32284c306cd2d0e2ee85d9089a2d0a1b2c64506ca16b433849eb93d614325b2c81d16c92da60d182ce96cf15a43904b65801a005c00a872a96c716a4311866e96c3157c26e84f496bf176c269867486cf0d9c33943d387a614c42834b5d89b213d25adc94d0bb12d66324857b0cd12d5e1dc83b306f61de2597c89f165d2d5629688e4963f003458f4ac582fa2b125a9c44b07f12d462c6857b1663215c5984b4f82fe13d25a6c871002e003400a876c96971d442ec4b4984ae074a5a3c64516812d161f484e3145a148c12c85cd03a2152c0b18508968716943854b418c4616a43384b3f8c4e06dc26d8516967b) (ReplayFast.packedGroup 6 0x217c138880c9ab3355c19d885b10922034523885c9aaf209c43d8901148e241a6aac2b904120c6418f8139174e004400589d904f62c4c3d2472383261644391486b8412004400589d9023a21ac25b80169a9715f46a54d53937a1f2a5d3c2090022002c4ec82b900d6019400b899313ba13b44358655027227d41ca8ba704b608bc2ad4b138412004400589d90572062c5488b1300d6005c276886b174e354609c808c9a9f004400589d90c9a12e43348d4d8b2615fc00b47a5846a162c3d24d4b8b22005a6a4c24d1a911abe14f86af1455352645b83949a8f004400589d915e22f845834d458ace13e26a1c3d11a8312dc2384d3f8cca10cc333407b88821ae403d86a10e96007c13885b29a7b046c08f809b00dd34ee1b18b189a730ab416449578826255a69bc4af096a2d324ecc1030cae27344ec4d358e7625145cccb9909e9346668c82ce917f0ddc45f4d3386e60c5a5a5c5a9169534c61f08834885717c421585ea8b7716ec697c47308c621ca696c21310d534a6081811c9a4f06541664d218aee19aa68dc06904712ebe1578bae8b7716ec42484b11a2a346c6948d27055e0ac43b687cd05fa0b3c6838d21005a03ac09b81189a4f16ec69388489a5701ec3a54d29855a349e68682c89a4b1954691c37304220c62690c2cf0592252c157810d0eda347e01681189a330b244a58617055e1db444cc03108e916ee68c879710e234542dd832f068a2194416828b0af2083411a8065113116ee68c85bb1a2934764a286348b7716ec03f879710e20cbc1a28865105a19544c98211063215e430a855a9a3705543e64d19897221ea435c65510d5345e2ba85089a2b12dc2588b4c9a27081c1184d118cae343e081831a925f1544497406182ae01840904d0d85fa1f32685c577169934262bb86649a0f00f4167894b0052106c682c2af05912ab601e83b9076609340508aac956b11ac55a42a38c52149c291860d09d6265c15181d09a07160c2ba8b9c9a03011c35a871a99ff0bdc1734cfd8322068c3ba4cfb93f228aa547c2b909d6062c5474ca588e63294651473f97c22ef2357c6af0e7d2fae3128bea99f3162c2bc8b9c99ef040c08f4cf5841a15e42db855a9573040c55c4cf393de33c61eb897699df12bc3314ca1860201540754b0b87be2c2a5f2c3bf17c9041e00781069757194c32786511641167e22284490a4d165e2cb84130b3d0db65b6836c95ef2eac57b495b96f6256a585c02f161530de2208c368d4b00e435249158c4e24524b9c2f512e52f9621f8be481af003c06b469d877a1a7261ac00b18692eee3fd8bba960f0ae4583498b9942262a0d0c533034133b63108634945b14c451647bd85761ef2083c657020d33063058cc080a714fc0294c858d223212522c633148929362718a4c99d70ac416643d389c60f4a529c46b14a52cde5c88b368f0b01f43c24a4b8c66292a658c6331961317629a8c5c98cb16046324b918afe2e425c7c57b171d2c3e3278b0e99d31a4c59d4b1789d22c5a07cc83b01f12c864448b20977b19545de4c49855a31223d4c4310f511e8e02187a287df010c1f743ed80860fb2673c6050c0e094c12d855a99cb048408d806901fe1cb2667c8f1001a333a671c16b03a5338613881da99bf06741654cdd98ce038a66dc09f00bd3366106831e99af00740604cd58afe1992669c1ad0599334607180f2999f23c400b80150e5933360318009006200a41108229063602a421b8117021132360a08497099923161b9831f02ca085a083c1070576004c004841d118a323418f4ccb839218c46004cc98b1e08e2645c37105660b92617c55d185d2bb63198c7692e714e431881c907d225cc294828f04fa2bb24b9c1c90a72322c4b94be589822f92645c6150c0e072429c8c8a998f14fc2834a0d87ae14fc50649eb87c214344f584e5095e12d40064c018a663002662c57b0cc9330e3a18781168d330630b82df090d2bb630a8aec87d7010c1f54aed954e2bb40464cbf856607141c182e4997b12ec3354cbb85ca32e630b847c996f06142b589fe996b0a3c0258200996713ac0e18524996311ac06c8486995f0ba409e82e4995b1f943e5833b0fa132ae31c866e980f301c2eb4ca988ce329c30b82ca994f06340ce83c8916b03fc45a4ca5896e12c40064ca388ea11cc21683e2994300fc02082e8993f0cd43f94c9d85620b2a64dc177059532660fc802903fd28e615a8a388e831d042ec405380a60f6c1fc4c97992a21841958844992b0cbc199882a98ef02d463b4c8b99160b940ff8059154d324e31c8567188d25fe157897e9923193458f4c8f914a09ac4204c8d84a6085a645c03d008207fa644c3710761321e2a88216990b0dfc2e086829907159c4ff4b878c4a2e1c35c84c30ce532063118b0081af0adc55380d698ff0ac43ae40d781ae023263ec449088e1a0263dc54b0ba1035e06b82e698f3016c1004c77826e037a63ac2b5039a0ba2639c00b03a531ae15a83c69817002400981ae83fb07e405081fc95e709345794c09868e0ce44544a4b856e292a0d0c4e30342063c1e38528963f0ab418d498f8ffa2c7a171c98f05c525a63498968977b193432b8b9c974f094c12b81749673163c39a4a158ca218ac5d34983888a111c224862b1306121a4bdc19512f51e6615882c185fa0b2215ec017002a))) (q (q (ReplayFast.packedGroup 6 0x1c740c785a911661eb421c82b90ebe1d9c3bd86c30bb2175c12f826d04c2113432088cf06a614fc18c816b03f12a4618087da9483193444f89d911e221ac42b812b107632dc4c087610e3927663478c7c92cf06c4645486b85f625fa383c61f135232da095c4db0c3e227c3d684390c9a0ae410e820903162bc414188bf06a60dc411988f110e215742d48b0310ae0a7c31a875f0ece1bc4491877b0d860b5c0dc86750bb2175c0958af88dff096c2e746df8ec61762357cb4b13fd17e613d858b04690b6e47e818110b90b4e16d85f905a51a9e05680c0891718042fb82d48623195432985cc83972a5c33940c78e0e1d4c5af839a80f7004400589d9041229646ae821d05720c240ae810f1362353c03d84eb0efe1abc6a38353039605d40bb8311046a1e942ae848b0f7e23ac46388611202242c353890f0c3a1c743af876b0ec21d9c378877b0e121bbc4c086c30b46318c30085fb058619c401285ad0dbe22a41a7837113261bf437f887b011e1a8c18e80c70fed1b7e33982710736134c2ee46a7918e1efc45f88c1115221ec138862119da1ba43af876b0de21b443fb81e1015a335a245c011001627641048a591aba01ec3bf82b913620c443d28d4709d6072c0ba8177046a1574245885f0dbe357a245c011001627641048a591aba01ec3bf86af057226c41888d4709d6072c0ba8177046a15741a9821d021e21ac42d848b10c622fc46089dd109a212469a82710c4233b43a985dd123e1dac22581430da22904054448b86a61874245884d1a6a09c448f87530f0217742698a8a8917187431c8855109e0d4c18483991a6a1c7448c87810ec20d2c545867113021bfc24585a51a8a108c353486b841229641888d47046a15741a9886b0c3a1c7448c875f0ef6133c545486b80f61dfc52c86af00220ae4104800b13b235746a384eb039605d40bb8311046a15741a9815d021e1b7c53d88c11ab20cec3ce889710ce188437486350ebe1d8437889810fee318c056802501811b7e45f8371132629240ab8d6916250c4615c820900f613ac0e581751a8e29644d88011001627646ae88b7045a2634435813904f60c4409084a3096e1b7c58780168dbf1b7c54889670676216a548c33b10bd259e2b389191acd1b7e45588a3114e1ab62b38918862300446a38a59131a21ac09c827b06220ae4104807b09d6072c0ba822d116e097c1a98d4f00162764454890b0d5a2304487861d0e3a247c3af87670ef61b0c09084b7002e2e7c5af46ad841200446a38a59131a21ac09c807b0016276415c84eb039605d41168d49161e005c25b81208397351c1a9807b0efe29643578d4f057226c4008800b13b208246ae81b102c6072c0e68231046e097c45b898d0aba21ac09c808d0d5a2184480887b0c4230ec4b387d48d5b2a446ac818103b61b7c35689810ece2e62548c8490c4218d43af87610de21dcc16a85fd0cbe1f2c2518a888d3b008434e4a8f8676219a52cc011001627640358ba7160d1dfe0e18a8e8d5f00441048d4f057226c440688270d5e0ae44d8880d1a9e209c008800b13b208246ae8235046215740bb877f1052187419d88131626128c09081550f8d1dfe45f8d628d5f22dc6b1407b80f6351a2d1c23504621574092c17709e901ee5d38d4f024a01ec008800b13b208246ae82b91362168c11a82310f4a15740bb86af117e1a522d1c07b002208245d38d4f057226c44c688b710d60c446aa869a824b2e9c0088a91050a26341268d5110d501ee5d380111ad62964435813900f62bcc548407b857226c45d38d6b14b221ac1888d550272004400589d9041235740ae877f02ee08c412f824d116e02340478adb1aca0d4c6ab8791109e216c430884d10ba324c30f8b0509b6218c48f875f0ed60e1c37889230da221245158915037206dc15485a305b6049403d4d57830235b256dc82515b6217a3bfc2b913622e9c6b58a5910d60c446aa81390022002c4ec82091aba1dfc2ae8235116e355c6b0890a9aaf004400589d904122e9c6ae82b91362157411a88b71aae216c6b6c9011ab30cec4514d578022002c4ec8209174e0ae44d88a5910d60c446aa855d046a04e4126808d014e08dc0b483530ace209c4308907160a136c3af87610de2260456184f710f60f3446085cf0ab6005c21bc4b7086d1dfe6b586af0ef235b2357c3530efe0e1c35788211046203c4ff86ed19d91abe6ab8d590d5e229a6b4c4a30241355e6ab88268eff35944e4877f1202320c483477f93921dfc47f89051907320c31a477f9ae21dfc6b44d6d9ad60dc445f899307720c1454484a313922c4c48089071aa72c14641c6ed13fd2c4e31a876113021dcc32f85fb0c7213d44814a598022002c4ec8209174e357415c89b1131a2c4c11a82310f4a15740bb8a5902860d4c64189dd070e054c3e387e31aa6229443b8621188d354e6a987e499073594099814306a6320c0a9808d0706355c6b68d610efe35c642e8d6f867622926b6cd69121d35ae326895099071f946418d699156359e19d8862990735943f1877f114a2724623c271123d1dfe31c8b41188e1dfc13889811906228a6b2c80d104e358e19d88128d5f1abc4524d6190be357e19d88a69aa7354c357c84d1146219c3578c409aaf22a448582711aad35760c98d4b046d35666ac8d5b0676209c138890a9ab7) (ReplayFast.packedGroup 6 0x23924c1c19103461c621fac3f511c5178e2228a4284570dc41d941e391d208ac0f183f58a76233a0f1c22b03c623a447183f5113e178c41d817f1509178e0f183f5113e238c474822b0bc6260c2ae8415172233e45a581770302215c6a882ad160d260e22284470892186c30e861f0c4223c4472887111be1a1c6b989830c1a0b842964a8591c615742228417081a112410e82650b3a2e9c31a8c830ed61d8447286d11302076c5a781b109b214b43188a84974f186c30e8d7911e12d2e6418ad1974e239254fc0c5090d2a165d385e590e218840bf8c8311c90fd611688710c4218d4474855d03c608ac2f1822d0bca0fd24b4c2d50c1a06c429645e584562e9c47443f591c61d844c0875f0de221c431081d9082a105c20688e5036e304c4ff885702ee0a8c4788b9914ee2c82151c87115a22a941528888845b1114542422b83c608ac2ae88e9088a105c223840d12d208b415185e50d221a4c47888ed0b3a2a7c47283f50c622c6649b88de87eb167c0ec8445011611240e8816f07e92a7e30e88e30c72105420b840d09b62a7c6af817703021ddc42b865f095a08c45c1898f00d221c41668c49036e2e62151c8e30aba110c22485f104be0a2c41d817f05462a7c47242a391c620ec0bf81d9088a1124151859f11e206c430e81db0dc218d254fcd5311c52a163ed8a4397ba237a116c1e312d2238c0ec855d11d2111420a808b088e11245218b9119f208b44788a9f11ca2a142cf86290c1a184c275868b03a20b8457e4a9f913e022c04484470892187c64181770302215c6a8860b0c220aac15683910d1508b6474841503c625a45218b9119f2227c19d8857082e10341948b21055a110c2248a9f0be208b46a84a9f91d210540f1896914862e4454cc66d0d2d290e44f88e303b215740458081082e103441d859d052e05fc1328a9f0d1a23c430e8c830c6a23943b5859f0da2290a4b4c1e30aba23a420a8585171e20ec4768969067e227a4b4c83b12d223c43488ad1066622224b4c63910762a644b488e51aba20ec20a8081082e103432f834506920ccc2518857131e2c8415682cd059206a41d58ae380de04824b4c445089225a254cca99088a110c22485f104be2c642228447169621c43ed8ae311bd2d2e20a8417081a06dc31a8b990ed60d1459086d110ae0ab40ed8177169535560c081dc83d303fc38c41e391d2078c40e8287088611240f488e90bc635520f5c61f0c4207aa644c0ad05b1078e0f1881c9533111430e861f11e22a6447247398e72233a0f1c8e903c6178c6ab473980b61ce258cc8e512d3138c1fac5230c5e237a0f5c8e5039221c20f1c8e9088611240f1889f052207a658985f083c723a41fa81e91076078c19b885683d307ac0f48a9e83c72c4c54f81e312d20b1c222808b0892185415582af0a46075a4b4c1e30c160b1a27ec29f06ba2c621fac83b11d2105c20689690b3a322427e83f49913105c206859d1ac614f4222844711be11f43098c889ac7181c1fac53d088a110c46783f50a0a32224b4c8e91ac6239420a8417166a35a44b48d709af7031457e4d798c8e1a3463e4d7785560b226bac63311bd35ce3168c7c9ae32224192889e92d3110c22489689ad315746b44969962625a26b4c4db0c3e35a442b82ad059a05dc6b34d69830a359e4d484f49ac319b41ca422b91d21054045841704562e4459b8b35042e2fb40b881651ac1359635e88709ac315746b0881d02fe359c2cf8d649acf20740bf855d174e35966a988e49ac335844728d638a6e167a6b0c55d0c3e18d43b0898113fe061442b82c719af0bfc3ed422b91d2022c20b840d0456085c2ce816502e6335a6aacd571039353e31588de99af233c649c53b133d32264cf88ce96970d146a7422b992623a45a588ed0aba105420b840d04520894115858511c6136c6448a9f19ae1a44478863914ee215c6af87770cbe0d1c2518d549abf1114221873b09e60f341fa88ce99af23b41148cd71695322647688e904522d2c6498c8919ad35763bb8d59928a2c1266bccd7113d351e58988e899af0cec6a882ad10ad32262ae8229044a16142f18c8910e208ac56888f10c4e18d43b0877319ad2b46223844915a1335e31c865f1a8e335a644c8e3088e112415986bd11e2188c6a8889f19120bbc17a8857103a26a46094c93882e103447488e51ab216741148b4b11c615746498ba70892111c35e88f10c3a18c415984450b3e148c0e484d9103a18d43b0898109ea06046a74d59882e16142978bed0b3d324e47288e91926207429b8d57919e1ce402d87da9aab263c0908d479a8e1f6a6a8c33b1a9f0b3442b4c93882e1034278859d1696082404581d903a2324a6a4c62918f9324e4728c9311d129963178a6499af128c20a8417081a0ed4187811d19ad351e20a8417081a055466bc4ad131d2d2e476808b082e222410d817102ca2c1c5a5889e9927167c5d3c535119d2d2e5a58857173f0b1c17e87da97330a9469d8b5f924e18d25a5c32f11d92c4e2a088ce960f0ca44444af380b6233a130c4bb0966005a095c89f11ca04ac54882608257227c104818b050604ac119858f11c5098641d8449088e2a5c478886b10ae2bcc32682610aba24ea579c83b0e0e238a54bc37714831a3c34348b3913e29044718a91097219344ec88f10cd215742c7883b04c3)) (q (ReplayFast.packedGroup 6 0x2eac3458af10c521c64472806918822b0c0db88e305b2351c09483e10e0600cc02281de83ab23c437986390fb605540f488571a9221c414f8417082a10340858b210e7218d43b087730ebe1bc407f81d50cbe128c34b8739088a111c57887af8c1e18145aa850f9af60b620eacd49082e1054206810b16421bcc0f180ff0fb607643d8808b011202042ae856711c6351c28787af0e320ae4273817503aa2ea4467450f83b2078c2e9806907c2143c286803309c62a726a4c1e910ae105c20a840d02162c846c183711a91360e3798d658676227a6a4c417082a10340858b210892111c35e86f303c61f6c32c85d302aa0bdc34a83b283d3105c20a840d02162c840f48739888e112430e86211aca23c20f4c1e30c6a1dac3ed8417082a10340858b2103b2174c04580810e7235240aa82fd075e0b3c0f482989a931b440f1889f04e2352239cc6f303c61f6c20b8415081a042c59082ad01fe19642e9830f059a31a44c1859b03c61bcc0ec85d30116020444f829b067e1ce26a4c7db082e1054206810b16420ab407f82cd0bce05dc532887103b62d5418c410b8fb61bcc20a80890612042c51a8d8310ae3524194889e9b070cbc3794d4982aa2c1e17e80ee96030cbc1998857149e20ea566c3450de52a5e37981e30e3a1d9c361876b0da205dc4c1883b04d215b40ed85d9036216a45a588e494cb022c20b81651306085a51fc1e30ba61ec40448081082e10343d78069047235e42ca47399076260c11946f3947e227c379873910ad290e2228447089229924b4c44708920d4c1b18a4111e11ce639c87db0c160b02379c22d10e2188451f889f11da111420a8089082e111c2068449053e1bcc5908a970c9a23c438e875f0de2290c566883b16de237c39c87db12d211fc3058353019e0c6c25c8108959b23b45218a3f113e08b443881e30892111c20b8415081a1bcc5908a9711e21c743b586d1088a09a40be81db036206dc4728acd11bd290e47181e3045a21c43108a3f113e23b42248447082e105420686f316422a5c478871d0ebe248c5528a4311c92a960db8b0094872c1c46f46f3845a21c414f86210de6290c47846f3845a21c414f8a3f113e23b40ec868f0c8e35244728aa50e6a1bcc2ae898118260cac4718b391075355e22284471aad2bb61728aed05c5358e17b8b1382aa0eba51fca3f16252e9e222844902e605ac2964a3f83c60e6447685d30c4223a4478869916be28fa58cc75f0c6928fe1ae862103c609c420a8417081a28fc4c78149123d2b461eb8a78947f18844a88d6b16aa222415282d491d3237c31587388d2f1c64303c069024117960ca81a90bc7119c1e4416189be05821fac4450116112430a82b903a214b214bc16b03a1078e0f187da844f0aac17982ca83c70fd447684490886078c47482270bda178c34b883b052e227c148881d0e72181c46788df15f633cc47185730bc91ce6222844716310a5e045808107321ce414b469791d2089c0f18443089217b42f483f5088a111c14586971a9e2c624d3c96911bd0fd611381e311d2110c22485ed0bd21a4c34688f1113e022c1fa888906ae0c94191883b10ae0a1c40e87db1606179c43881d1054a167c47289a71609179e1558d5e87eb089c3ed81e311d2110c22485e90d261a3422284150116022422388df0bc611fc1ca80cf13aa24dc08486be854718cc51f422791d2089c47682a303c636043af876b0ec21bc4384898107ea08b46c188570bce23c43238a9f8d1a19922f3c8e910e236145d3839903c610540458089082e10343368395153e2b4433281490bce263c6c38bef130629da568c1e311d2361454f8ba70736097c6c38b1f1af229dc0bb89830172358c5684d878116105c44482a511be25a4581881d0436065c1194a9f888a111c30786050c9a222446f8a9f13ed3616223844906a60d74478868d0d0d360e151822711da360c0f18415082e103433484b90672263a6c1c64d064622226a3c1a703261c621facd810ed623a41fa86d111d20a8c41d8d47103a05fc6c146b3808e1acc3544d83919e1f6c29a85410bc6239440e887104ca289a6c0cced162535fe65888de844f0a8c1138d7d8676215a6bcc1a514ed35ce593852c9ae30aac3ed8d5f85e60b22113c2a31abe23c46a382269ad3052c35542278732105420b8447081a112419f8329068220ec5908bab131e1af41568d5113620b240d183070e32119c07f80bb063e039c11381189ac7238c4a989989abf0a8c4748445088e187431a875f0de2233c46f87db08fe14d42a085e3018a239440e887106ba35760db82d283d308840c881a303d20c5a589c22d10e10a8e47482a3162620726abc0d5090d346e0cc8d1a9a770bec4a58a7d12fe067438c4c7d832e29f25aac6050c1a111422481b1036e2d525a5c44508921834302852c950b0a9469d42a3950a1f6c474889f045a21c420b8415081a0a8c59086210c6a1d7c37888df1696215c634c2ad05812e66222844708fd2d2e3108445088e0a7c61082d8950b23a41168a8510e12c1e222844718d12a160db8ad092d31114223844914560b5416b88e50362031453242a390e2188431a875f0de20764222844708920a9454288f10d221a1c151862918fa0d4c4b44a85854a1884521c6350ebe1bc4222844708920d8c5cc89f7145606c406288df14ca) (q (ReplayFast.packedGroup 6 0x20615982e880a7014c0ea87da80a73604029889f0102215c09580b711120c9441d808904be022c19387fc811704940cb808b19d630d458187188113020442b81250ed61c24029889f025635c443880b711120c9441d819706aa1054044839b064e050c3fe8ceb021a046a05bc0b711da10345de8669024a335c15681e30ba6049420b840d17ce0b1c0cf85988257020442b8053016e23b425c87fd113e04ac1938888825702dc47684b90ffa227c095833d107504ae092810b832e29da040c053113e02dc476808109720ce43fe40818102014c44f810b06a602dc47681e30ba6111c22486670d321a2c3048472821702dc47686470c9a23c41ab888881031d7c378808110e20a7c16b80c503d502060f180b711da014c44f83390ffa0c8c4448d6b0ba6111c22486bd0d31014e05b88ed00a623c43238d4f13b1014e02983530ebe1dec09281e301160224336808111120e5c5a3810b11c90206029866d11be020442b83530ebe1bc4222844706e221c461087f681030494045808905f62dfc69c839680a71f6c09588f100a635d4040412b816e23b422384491481020643880530ebe1dec37880b711da078c040888912d207a44fb8b47036203144728a4311bd020609283010c0a182c1cc80b711da02040f184150116022420b8319063608b45f68217002604240aa812b075e167c31781f519a108b6092841501122c340aa8109016a07ae5cc88de80a702dc2228447081a014c0f5822d11122ef43ed83f508860c6c30b8afc8887049418080b7081a2ef420a808908860c6415c82bb02121c640aa8ad88887237c05b88ed0732049404081e3088a10540458089082e111c2438a4308d6239408488b302aa2c3410b43f5824a02dc476840d177a0e6404081e3082a022c044841707ea2c5405a810902aa2c342218319042e2e9c0954443888a111c65c43f5816e10345de84450112111c18d861708fa2f8a116c7db016e23b4029887112d21d7c378822d10ae1fdc06283f515e6049221cc15516190fd6092830101e108b60928301045907ae02988710ebe1bc40d881eb03d22222116c86b0f321c6410dc19d059d07ae3af86f100a61f6c4388c6910ae0a7c0d88445088e0b64062847f11bd07a605b88ed054a25a416a405380a61f6c46f8445088e03546608cfe80a7049417a81e911ca28e43b08981088a022c20b844319160b9410d82b705561c6442b81eb00a6238a0f5c12503c6136c65b883b050606642d1802703ed07a609284450892072417286150a5902de05b88e911e1075609281eb0c3e188447288df10e2035452140b783c619642e9866d0d2a075444f81251522237c05b88e3045a215c31c81e303aa227c09283f50c5e239438e875f0ef62d041a9834503d20ec21fac445088e24da116c7b103aa227c09282fb033e2fd205bc1d5113e049405b8d3b10ad02de46f8463016e21c43198d570fb507a6141883a816f078c2b388df08c6187431c81d5113e049404087ad087218d43af8767068a0d1c19786f112461dec361883b0ffa22241418ab7016e23942d484db1682175c2ec81b906d62be205bc29f05a2111404484470c5e121c062893f01ba1fdc16c80b706a606c45a5831a83ab0494194833b067e222442b883b055a065c6a8412581022072029c053119d042e0e4859f0a72233a040c6f303aa227c6be81e9107602040ec81e30ba6022c0ea829b113e08b4092810b0de6196420a8089082e10344c183410652263c5908a3f055a0c5c18f8653072907a60ea889f067e1bca0eac1250216105c0ea885703d20ab445d88f10a1e0fd45328a97118a0c5a287c12503aa215c4c183f583aa215c0f482ad173d07a60ea88570de6078c11688710c4218d43b08773024a042c20a8417081a222431f8333066a20ec4c7898303d2238c2b383f483d304940ea88570de62224199883b1306103420a8417066a263c31f822d10e2188431a87610ee6042c0f4855d07eb197c25183f50e320abc16643f580d2047a0f4c12503aa215c3798889066620ec4c187b117ed075637981d5065e22220eac22d10e20a7c31086350ebe1bc40ea8697045a21c431086350ebe1bc408581d9088a111c18d86bf0c2e0fd447281b70a1d07561168871053e188431a875f0de2111422387ae824b105c20a840d0de604941978b210576075431a875f0de2042c44180c50fb60334438829f0fee0b641a98b55063504960f488570562042c37981e3082a105c2068125131e0cd41a083491642227c41d8d791176238c35688f0824b07a442b82b10de6078c0ea86350ec21dcc4c089a711c6159c32f85fb024a0b324d3c2b10026002408586f3082a022c0408417081a2c045278b21059220ec10b806f067e0c5c08c839f113d07a642b82b10de6075431a8761130200240858415082e1034251865d03d2263c69e8a4f11c60ac423382cd08ee05dc39cc3cd09f107a625686f283ab111422386211afe21c2085c6f30216075442b8089082a04242068417131e1f6c1a08799113d075620a840d082e263c1a386f28217105c20a840d02162c8439c81e910ae18d43af86f11a9221c414f81d50d2f0d4c4d341d583d2215c3798d65082e1054206810b164207a442b8acd10763524438829f0e721bcc0f186350ec226043b586d10ebe1bc407f87ad0872111c22481d50cda) (ReplayFast.packedGroup 6 0x360e6c186669b1b279c03d8a891b0e1c6430786550cae11dc1e283df0019361e00387569b0719a46a8c5890d3131d63188c74937326e4430833f1055335e406833b104d270e4e1884b064a20aa613cbf3174e21824fac9f510192e4e326866493cf0acc06689e696af097c1184ae58c62073c1c182ec890f0adc23580d9090e02ea558c649183d2ab62758cd6939f00a401883f893932164206c40d1726187c31088770fc203544e4861b139e0df417b8cff0c2e0adc55849cf881a187c45286210fc227245c9861d0c36273c2068b930c3e275419c8802881b1884556840c957f03fc05d440d8c36360c55f87cd081a203c43683e900b614e452f8b1707fa109c5a684c5142d2ac615a80d517ba30741e34a8f88c628ec40c49d98646222a24cc4b5157110364ec8621151e2ab443d8abf081a360c31085f5065e0d1c1a288650fde20b41bb807b02aa16ec6ba88790eda01a409084a308c634546bf8d4910ea157424c4aad951e10344ec8d8306fa0bdc4e38aad01aa26245584aad91f22ea41a383450ffe20f40aa8870951f27642068d830c4218743e687e506fa0cbc1a383450f9e1f143e48653056625f403d8ae11aea2b9455c876f155a1c624ecc9d91b06103434786470c422a3c60489d516ae1fba604c37d05ee271c5fa4a8f93b2360c206868f0c8e188430d87cd06fa2a3c6048d3f1573003400b8d5093b3360c206868f0c8e2afc3ee837d05ee271c4ec4a3f8c9e194400b49cf8b3e0354613440d9b0e360c310861d0c362ae4450886701aa10344338a3f08862e9c2248387056601ec5728d751b1a1d72206cab91b0e360c32388a10c42219c06a861b08c627544ee848108e61fcc5cf84c5096a0d0c1c382b3139e2bc42064c27947e0cec6c74ab99b0e360c3108ab906760ce42cf8443174e11243e0838715c2022c6134ab98cb236446c1862106720cdc1918ab91b0e0ce462a89d50ff136466c38d911b270cec47c4d91957e360c30e8339066e0c8c3ff883d111612e41c382b315ca309a6c7cba7088611243e0838717e2363638c8d8b809236260a980ec9b0f1f7423187d1186a0ce453587c49b0b15f4286498985ee1cf40e789889b07187447d87e7149236062318a3b11b535fe1f084749afb07241754c098ca230226bdc1c905d607fa23dc47b0d1535d63298bee9ae30f846b7c1a70a191cf60ac81510119126639e8498937f03544df4d6580ae03d26abc651098a1a02053c0a708b526be0cd89ae9aa300543b74d4f81de03d40698055011935360a9808c9a97003400a80170e5d35261068b0e9a8f12c41ee4d438b921e8a38fc4b908f10a3614681530e3d34ee2f480a70bd5309e3298c2699af07342944cd193ca0f72660c04901e9329602b8c6a9933015c0464c6b82a603d262cc8ab0c4a219a628c04f01e130d64de87d0984f2a2438c4c09898a1a123d1c52d0f4614925dbc5c309d214b25d3c2bf174e2edc19d887e974f2e9c4544b9f973e300619c8bf786461fc25fac68f0c8e27625d4c8f9065e222a51fc2bf0c1a183c3238653147e22a45db887e974f0c8c4494b9f90fe0cb43f94b2b818a2caa5ccc57b0a192e4e30f88f496af0d0c3338665105a15fc69b4b558c2a07242948c9915992c2629984e314362c2430c4b4b8d1a199a55cc46310f621943f78125105a191c33485930afe2ae45a64b0983922b346004b018112022a57ec3cd14252be61ee850a9573131455c4af388c6350a575c4b515cf12bc6674ad988d61862566c2b718d52ab625b8060951f193c5474aa7865a201a551c00d002a005c3ab4a9d801a06aa1eec3e107ba107c54bc015002e0f12548c015002e00343aa4a8f8b86265a541c68f12a129ee37684f6893317dc24c4a6589ce186252cc4b70889290e1ec8478940b194c5024a41802e1c9251fc33b0646167c44989d1140b0acc30c49f5864620424f5c8a70aee2e4a4eec03f0086120a4eccaeb132d271e01f804105c5270648e8950936f0f344c549a789c6066c285499382c607424c6c4b5165d262e251847893072a8c562880a92e7314423e426188c62442029c05304c117e602985f892d3014c55648f180a63292476c05312e50e3e029838e91d3014c6a648e580a6352a3d2c0530f4901ee029807a91c7014c52c48df80a627aa175c05305d50af602982bc81af014c06b48cf80a6309a462c05318b122de02989c68543014c150427f80a609fa459c05316ad0036029800c802b014c00a46cf80a61b3a44fc05315cd1de602987789113014c45b401780a6005a438c0531611215e0298aa69077014c4c6438d80a60e3240ec05313b91ff602989c08f13014c3c4427b80a609ea3edc05313151ec60298a828f5f014c50247ad80a626da38cc05313e91bce0298992811b014c04646bd89c616144f746979ade241a2cfca8f10f5143e4238345121d12660c0856709e9121e33b8480889326e445483451061111e02683d508a60ffa222c3df08f1110e6048807082f0cec3f9441594f6243a206c05315c22b9c0068b7687eb12e4044820d0fd50eae05180a703fd0e5e53884f285d309542e6422d893218620fac4e90caa33d20f5c3ab074a0b9a0f4c4691571078e2fb856b169d075620e84af011504ae2748cf4824b21ec25c87ee816f0f5c23c408b900e12dc2588b9c811312e425784b5131d))))) (q (q (q (ReplayFast.packedGroup 6 0x26ea54dc60b053927e63bd86f113f10a7614e861715360b5a023c01f008d32fe44c82ad1af20b340ca81a90eea0cfc39449f987d22b2c169c0c505a5091612282d4863b0c7458242d38c5e0b4c16b81b10bfa27e433884bf0b4235ca5a2c3e90c5e14c42718b45157e367a65cc60b197132be0a28d68994b00dc01c82d2993336545ac860f0c9631be1ee847698d719346c14bf7805e0f8a44cc2bb019e22625cdc2bb11312afe294852302c62f2a4ecc2ad133a0b3426c817709ed14062808664933b0ab44a348cf8b1e2e4a05dc0ff17de183c05d46cb8de21dec67d431d86ba0c72364c1a9032a1caa261cd9105990c763b586d10ebe1dec49186f1036e28ac6ae89150916145c15489f9006e11042d783bf0986032436486cb17ae0c74137801e913311ac55f47a39132328a1f9c2f30556027c47d404187e601046c088fa87e701041f988fa80a70aac17c803d0f45010602082ab00a60be4467803d80b6013c01e82cb031a067c2f18ca2919f0104155805305f21e8e246808581e20b2c66f803f031a329c1e284748103248c3bd85150bf62d8a020c053119e014c17c80810c6201040428da50c620be44ce80d111a22164652808d197e2762040c0810f4636324cec2f901e203bc6a6804f0fb6185c5ed84748f471e8c029408180a60204467c8cf010a2282467c05311421e8e17c8633119e31c41f640818f46020402980851b491e8e029808105f218c40208085039218c417c84b914d6272c30b87a3195e0b9412d808d00aa31aa042c1c90c620be406a88cf1496267462883c68103021404086331b49271e02d83d70a7e0fea042c0810c1229aa040c085010236921c9c5411735020602982f90102016c637408580a6020402d82f900822aa46528c67011a32fc4e1408180a60be41f688cf11a1010601f8041010602144e3808107252a5654a8b629737115c1fe498d8c8a2e6a467c0d5119d1f06257898c80a71f040298bf711492aa625c8aa9162232625fbc8a118aa226a5d9c803064e223a547cd9b17ed1f063e0881f0f82014c54788228f8318d42f387c1176631ce0878d9a97671f045fb87c11b5a1d7c3bd87c100a618cc06a89d508c6120425f8c7310962ecc4304c738ebe1dec31980d508c6120425f8c7318aa0c8c4424c73920e2ecc4474bf797ee1fb23e0c2b31abe014c63987c09b0f0ce41a0886098e70ce4500c85d10b218c406a894f07d2214a3e0c63500a61f0440187ff0c622802572c4631562022423947c180a61f0442e88590c62035424389d505662b944dc807b0eb6001c6c347c180a631cc6c9863301aa121c34b82b315ca26e419d807b0f821dd46c3c0691b1602346bbc0fb1b4d31ce3b0898113aa361a029cd7700a6144463988a09b6306a40ca83d713461d72639c63301aa233c04f80f118e60fb26c4c09f114135de6c480530a220fcc6bb8dad93b221626cbc6570c3136260298d8905660b24159809f1b1b23e419d88589b13014c159809f103e014c15982c9013e21645828761130236946c3c64d0e3e12e46ca8669079a23cc6a8c55d18c531ce0288acc813f18cc06a80f101de027c3ed4aa989722c44334405380a614441f988a093cf14ec679405385e61444029885907e703541f9405380a6279c06a89d893cf014c28889d907e718cc4a7846307da12042398475091e0fcc266813501d9238e4ea883b897220f45888d8285bb0cf433386691aa220aa029c2f300a60b743d8c0d510b10b76179805305660b744308b050ebe248c3bd88590a2218cc4a7846307ca0fb424084bf15160d4c17681b10a2e136c505885a85bb0bcc02982b30a22193442c8633090e253c231861900860fb4240847308ea123c25a83d9078a13b4598416b86721fa2029c2f300a6035416e8da505e605ac4dc8ae111c505ae159864d06360c6408188d10e3e12e41e886690aa22a8a029c0530886014c58283370ebe0bcc6d2864d0a2218cc6cb89e31b5e0e143d883e500860fb4554808d157a03b441d809b06722014231858908e60fd411a405385e614440298d930a2205ac4dc48e3821e0cec0458d8c82d701ec159863318e6238c1768dad02d5238e31983851b12010c3d8405380a6361c46889e70e3e12e407683d907a2048402b875711c601ba029c2b30c9a27cc3198c730f62014c0218d889b5f19340b5c2b302d536b60e9860f0cae021c26684809b130e141c1808d157a36226c3c153066e0c8c41e888b0c9a01ec6c34a458c2e2b345224c8d977a1eb2554c5a90c66248c3bd85130a3217ec0d88b410cde0d4c25f8aa905d931ce06a863307da29143d8847f0c2e021c03e814d191a03b41768c7300bd36ae0c581f704ee0a1404647b987921ee26a6c05502a603aa5efc14d1a992d265a48bde9b53161413d823899c70acc18c82e504a2338a029c64d0566014a6d3c14d0231365633486670b021a62029c0531b2905ae0b58d949b4b21646d1c3390ffd32666a8866680a7193418d83190206084c02980170cce318434c4abd807a3262007c00f01fe2af40464da18b0e2cc26cfc5810a7614226cec58f174905ae176816b0631366e1938b9f109536666cc882b067a1fb26ccc3371b2f0ce43f54d9585da0c6412881d29b2306540d4875c9b1f23e43ab833f034620f238bc7170db1361e38c800f1b0d2fee5fd83270111) (ReplayFast.packedGroup 6 0x1a641438233046a062c0cc8a7f0e8a2a3e03f807d072a227a512cda5107a222c4bac4b918d5245e17f8197059d1e5e17f82c889870bfc4f04493888210fc33a448b84ee344a169c7971609072e378877b03961fda095c12b09160b4c45087f311520d1c426879f08c611cc23a842d097a0cd424a8493069221fc41882ad14ee294c18f816503461062169c12b114204ac409804110ce118c48b884d08e611d425784b5165e1924169835306c621fc15682cd063200c4261820d12e927e65ff867285a7118c020879f10ce18d43af86f10ef60b4c43f8645054a27dc3398a2b018a12fc4528acb13f50b4e2318473095e118c23a83cd0082219c15682cd02ee00c426188a3194618d43af87610de21dec4c082d313322292261c2ad08c61e7c6d884c30196033c26689fa922f118c24580410256204c43382bf0606245c1a9836310fe193423984af096a1fcc1a1883115e2227c3c7875d062e289460e49178082219c231847308ea12bc25a8b2f0c920f343f98343173e20c42bf8b930d32245c45181810c6a1d7c3b086f113022b0c27b88a509b233d248bc3d711351e5e4938ac2891701040958aa9114222a4409879f10ce118c31a875f0ec21dcc3cb884d08e611d425b84b1165e122c1a9836310fe22641568655059a0c64018820d0422245a245c77b12461bc42318a8b097e353454d848b09860b3445289f90f451e5e23188a90c721e5c1b1887f08c622a42398475094612dc25884490cbe1e3c5b5855d151d1e5e14f879f0de21dec3cb8ac305a622925b5c89900f61d72554c9d511412a3e0348031046d255e463863916d5238e326861708ca119c2f483f5041a19a42c9898e8bd30c646c0831e89fb03e45ac883e853b13ac0b5c2b9128d04ae0b5829d0256216447c84fd06821ffa27ec8f9067e0ca441e888b14ee06446c7846708e612dc2588aa3063b1954610412b853a207c27e835d053a05ac18e88590c6a1dac38485e902562a3c53584b911c6183c23286670cd20c9434c85870aee2c82095c64d055a0b344ab87ff02920cf41cd8271025611cc333866908ca357434c412b8c9a12bc25a88f5107a2a8c09588f692af1934535871f09722aa46b58465006219a434c81ad0b0e15dc00b45e98bd2255c547c7ff064e222a4abc4b9193117a63268d790bd20cf441e45e99b2a12e43ff44fd89fa0a760b58463053a17a4413880d06821fa42398475096e12c45b28beb1042255c4d8c3291021255e2318899055a1954166817700621cac4d88169101618642b9862f1906208a2f4c29d02d601042f447978de21dec16b8bff151517a62318797063a17a40878341120e18bc239847512ae10b45ce848f08fa0fa446c45e9863a0d742318bb308e611d421685e9100e12f450188030652123c3af833f0fe227e43f58d790f4629da2f4c5e90c6a118c18e835d0ebe1bc43bd8a8f1b2632fc1698ca31b0e118c23984b1034601a41668a9b0cee369c2664cbf920e0ca44474a8f8ebe1dec378846308ea0d7444c82ad059a1e8c0188a8f05a726941f482d2951f241c3aa833f136221022f4c46308e612c423a8d7f151e0f72053c5e9014e17aa547cd150c5e277465f8d931b0e06945278ceb151d364e19f83251125361e4228329105d345618e8907065232fc4474bb3863a0d74430885d0c6a1d7c3bd8a8b097e27e4429479788c621ec42484730f2e0d04194833f0fde21944168d1500f6226415682cd0346106a14ec16b053a20342318473095e12d45b2847513aa1fa45d988230c5e2ac415882af0e560f6440c4bb388c611d41e68bb310422c143b08981064e26644088bfb82ee29da5d9c46317d52b9615882af0e5e0f644694a8f855e106a41dc07f07290a76020816b10760d7418e829d15ca18d40a489d508c61dac3b0870913020c9c19e839b04be09c4547847308ea12bc25a83cd176618bc4ee8d871722364c4488bfb18ba1e8c5fb82389b272c0c53b864d055a068c558801516ed361e41f89d9105d2ece47e884117662e445818a7713b2068c3aa889f002a032c6738394951f05243b58709073609c442e8a8f10be366432682dd095e12d40958b3095cb20ec1ae831d053a18d42318d7f029227543b58709064e0cf41cd8ae5189211cc23a8a4f095e21041ee862f15612b9642e8a8f1b32356c271864d16de319467a898d895e0f7214ec9d50fda280c401875f0c5e2b94378877b055a0a744c687f09077275423188490fde11d41e68d9f10ea18d43b08981107629dc4ec81770c5e266443b483b864e21920b5c16b1b2605ac6d1816b066e20ea27ec04110e505ae02082bf02d613f466b4beb88ea0f5c40c44fd88c60afc2cf8dad0676361c4038337057e231c3df88451202060431a86e90ebe309c378889900f62fac27e8775015a06cc00d80c09b5b11d41eb833b11b1367e23a83d710d905ae4ea816b067201044ea8d9f066e118c15f83030fd60c745018c0110061d7c326862f0de2360c57289dd17d6022415c82bb018a307420d4d9f86721fba040c5a90101364602880329b0304e4084492585762492353c1b30d4d35ce2bb8b309abb15dc59b4c21857603fc66c8014965306dc28c893307ca3082245c1b71aba122c0628b290a2d35a60db8afe9a9b1e7c23580cf113227ec4d2887f114a33ee0db8a84978b2f1416a49bb8322)) (q (ReplayFast.packedGroup 6 0x166a0bdc18702f5128626384a09c0b35643984e03867a0cdc3f64e01868237fe19487f092371bc448d409b823e026c08d4b3797222cdc2bb8842971f30f427a404b8096066401945f388ae17ca59acb8f166a15dc47f4dfd911e1eec38c8840935726ac2c689b2845f08bc080811e9bb30b346ec82c89bf71d4c6c64b5d8ad62d7430c4df986aa21ea574c6830cce2ba46fbcd3f0cca152c6f94df58aae09542e54d0b9a7e342c3324df3883e00545bb4df182fe076a0f4c4c503d137be3238653112537b609d849b0995081646e820492c7126c4b14deb82ca2a4a102c8b90f6625620b0c20502c137a66ae8a769bcf137427b4de58b0219926f1c577131d375632a8dd499b3195466c4c8d80d208da4d8c11f023601ac0328c8c8987130c6f089b1104d37860cf86c089870ab42618827067e35e44054ddf80f620b26d5c07b0ea932b61cc87e51b5632b26dccdb90cd5377615582f30545376e31989469bb3065c1834dd7803206444214dd1853a37426eac551063d374e2578b309ba3251c6e7c2bb078d37362c185069b97195c1ee4dc988ce328a6e3c1af006211da4fcc77b0de219144fc89f69b8b252c67eccfd1089370e5fb84789a2f139468b49858a7e26126e0c64d0cd136fe3268b6e9b7b00c41e24dbb85662b846888ab89b73161c5924db791d219a26dac4b71b6712c46104dab86520cfc3e78d790f91361e02d804f19452e060d482ca8e9b06746c346db8db61d32440c8810c8a2e0245ec3bd078613dc45e44ef8ab205cc2774b77801a005c5bb4b9b81b22e6a6cec97f0e892e7e5cf87ec978b1dec37885ad036a2f1266fc2ad05fe337c5f3894b12fe1ca24d7c533135d35361798d4c8e2f1c5c1f34ccd88223332594c6271651031e3c080c68d5f09a43574d298c6234a269ac5671a6935a63138d6894bf14e452f4c73873231ca6bdc1931b3926fe31989be9507191c54141cb881a072a666c07d19992676156899c9a530bd46bd40818c4602024eec41313b90b7631182dc89bb0f0c26e4b098c622c22672c07b19c9001e0038d28802300446d540bb857602ea6bec6311af92d563058b54954b188c55249f3856627ca1c9c0590725337e17f8cde9697191c5a54db18c9a0c6a4dfc2f7137d28163168a04934f14cc4d346bd8a5e1af2650c15919411c8e27387228fef10343fb47d5881a1f526d6c40d0c6934563198d14984f0e646134d578c56355a5dbc629176d2ab63188aac9b530bf41674cf98b1233e2681c5811a052fde2188bf6852f094414b4baf85562eba4d7c4e3135d13f627e8c83107d036e01f80db011935366c98d4c945f18cc5174da78b2215f45984da58b122e4a669c5990aa20ab42f480090026334a6d1c58d01f1290600a800d1481367e324864b131d366e0d18a76837b057c0de4d95877a0f0c2794d0f977a343c5ce429b840e0a6a610cc210caa00526c9c94b1ab9363e02a80f49b1b09ac608499d8c9a26742f4849d063d361e0c687749b0706540d480188d5f05fc2b586ae9b031fa40ce87448d93067c3644d7389b62d3a528c63114a135766ae8197031a06743944d5d9016068c0c8872a9a9b0aac1634d29834e36a268ac46b01b21202641c4bb1905344e0ce818d003133d615887289647199c3268b22984b0aac1788c2483d312cc0f44ce18b0e19aa65fc18d033a1dba243c633090d090e1218514990716343344c6f8c9a199a635c57f041a08ca630c4b31a5130ae2728508983315dc55c4bff89762fae2c98668884b190c2608672810b108c21284f8808302144558041121e2fac431831d86820cfc1948809108e225453b807b03461cb4233847308ea10b4258831d199d2fae042804108292f4630786570caa31ba5b5c8fb08c6282c46d439592960b3c1648617055e1e8c60a872c808302145b5886300820e522f2c3d70bca28724e0c3d714ce17962f28474872b22ac4e08809064e0cf444a88470c9a29dc5818d83034612bc25a872d199e032c44f857f041a0e5403f824d14fe08d24e0c4b913821a645128b110cd231842bb8cce976706dc6704b9993aa23ea5b5c085151f22ac19b884711560ce4191880912ea225216ec5a912461dec61541fb8316070c0fd412b89ca2e62042c12b010a0b743c9c79311410b76042884d05ba2284231889b182a11242218b6b174d0b7604282dd114128962328c1885bb010404289d508c604ac23984af096a0b724eec57f041a28c4119828500d90b7659786490fe60d0c5cf88310f1e15fc3328699050e08cc11a818b033201b4547875c810b04ac16e808510770bfc3cbc797059e252c4bf819d0ee91e5e69c8bd08f270bfc2318475059e0b244a5897f033a182c4ee83c4810b0b746c682dd0256021443083410fda2fcc4dc889900f61d6c027819900d200cc1ec8852810b0b74095833b088611245d3807b11321dd4027819900d200cc1ec88d8807b0bfc01e808485bb01040958a2505ba0bfc16782c9032e185c1568a6b16350b763c987970fda366c19e864d10560b7425784b5166215fc1068b930d320a1c11a82330316066420d806d019620ec44f479794d612e43cb860f08ca1a643348c611ae51e5e25c89510cd61844307864b0c92232c3cb8b30944b0afc095804106720cdc1918bb313aa28925d9c7eb173e19346c184af096a0fd4044857f1726) (ReplayFast.packedGroup 6 0x2fbc699837306ea003a5a9c45700fe15042f88c7b0be52cf6032806900d61bcc3aa8d1f17dd28fe4628d33040e045411a48839c8e19922c1c583100623f451f88f50aea118c6a3458391fa235429d85830b0233ca2c1c8d507ae043c4f3847508f2160c23284bc90ef03140784545873208bc42e869706720c8c19b8803111e210432685891275092640189d511e908be4418d41120e193472188770c42092445282ad045e12bc25a84b91522200c0a4833d108215fc1068b93063229dc1a98dd9032e0104411868d188e2412117c8831a82241c32682ad0492390c3dd8c6f1b8238c4401822f1b8e0b247298e0b152215144978577033a00b434c830702420e245ef4545910635044838e3110063704326822f0492390c43b8dc71ca605dc2ae8c6f055a2a4469e8b59125e15dc07f88fd120a1a643aa8ced191e19e40c6876b0ec21d9c59e88230a8a1b444c086c308c6078427c85dd07de01141e68b5311a9394e2088cf7020600b469e4e319a82241c4418dc10c9a092445282ad067a21042c9857f1c61350672188770c42220c1568249114a1eec1a0833f100621046ec8d410082032c6ba838917be003a728c0cf01e1350644182ad0492229419f8d411081323629d89ee91070924452888f0652241c47a89d5064e200a162c2b1110508be48388030972371c646857f17fe0b141178a908493092417e87e08c7b18f4252865e9c9f15b458e4bc586d22f12726c02901512576322895c9c970ab445f422f859a08bc6a04e4999c2391e3258649152134163158682849334144a587bb059e0b246de8a608443088412482169c8b0ee41d9837b071d1ce62ae87389c87179c3f04b4985e60aac00980cd16920b9a6d5c8991b5535066a082cc9b8f241c1668db38c2e29aa6a0c1a303221d52646c94b135a2da43aa411d9a66047218acc8d104619643dd8345068e0cbc34b88411006223c03d8d1f00d60c540cc875501fe12dc08f431580d60a0c51b848b046210cc46283150239347e32b86551521323632c85f9068e0cbc401888f0cae1954548860f1b9635022fcc1d9120e347c6468905081a18dc3dd8635068a0d1c19787611082200c44787730cae195432f8a91094617e268fc8fd057e241c3dd855d0ace15cc4828841068e200c1978697111e0a2c03d86570caa2a440358a37046a06bc1038315118a347a646c8fd057e0b6c31b860f1b5a34d43b087771302197c6a284a318711c7e1eb871e96af2d641f08a13001923964728ba4947f279c46a4965855e06341664959896e0f4423c479f947e21340ec879f16ae1f44450889b1146118c2398475096225941e68a9712b2229430f8c8d1c1a27124acc3e914762c5c4ac4c8d88c611d41e68c151606179c3ae886719d6033c3108177134a27144524a3f947e228c5abc8a115a2226a51fc7d11152103431a876b174e1d841a2883100f62604368879f16ae2f7c0208389040e194c6ba831706321d7408b81030c2e01ec27882bf03b220d46e383cd07be354451f4b5780f6103415f81d9191a010425b84b11b661e3c3ae88c100d20c0c07a804500522d5c53a4c8d80f6048408d806901fe1d7251fc07b18421e3c646875c92cb118c23a83f117ba2564231847507a20fc460a879f0c5624dc23584c50eba2a5c51f8463182a11d41f8846b078a0abc4b24e41881a11a423e84c50081294629b8b5514a111ae23580cf090538fe1be8ddc9c7b0ee41d881590de538ee0ac83b89c73040c08f89b100d22732064c2d905aa04a40644e1f9c3e1f8271bc6171be52a5e1ec83d1152d171e32785c69c6b261429f89c71436063c1e34aa79c6a2b545534e3590c20cd43f64e33907e271442046ed8c6a1bb4279441f883e005c00680150f7138c651284731c5f18246f946d9837e0f3c38986d89c5b183c325864908ee232c00683e29c570d8c4fc4bb18c8a2ec2714c17d03b517e6035811f062a03ec2fc48b78a7622da713c3530fa9346e10e89711a35372e32a8dca98b32fec43f495998b20102131c27304c6256231dc63b0ac6197a712c4570be1388e32a86189c4311cc23c846707b21dba2f1c4e3143a244450d818f0bc525d633683230f9e0ce44ba87c49c3f1f5c33687dd0c5e118c1f489a5126e04fc2668e1d891e11ca61ac4990ccd2bf62ae857f18c62bf455c497587320cdc61a89750f91126625784989c371bcc4974e19841a222411a4d33918a081c69949e185560bc44f04e1784260c62474c19111d208e270ac56b1aa5384e2c8857d002917562ea8a268e7719ac333864b11d1078e39d894503c618d2708c6550bd11676208841d0b3937c61348df09c1f01043e84cbb92461dec6408c3116822d8c0d883e506a612fc65d401183820042243c4870fb9337666e80f09c1b228c418817f1025350e0e38d42976b0d545da4bf983522fe25cdc2ab17360b22705c42f08f12fe60ca83c897372e6c4e98bf8973712e45bf85e71c1a382c5cd87cf0fca0ca43e84e0b855618b425b82cd1c1a118c59e85e71c161dba706c5e70fb9382e15582cd006229e259eca3f1679382650e819503520f1a06fc13101bd307e3278c1e9c0f1cf40204d2b85560bbc17245b3888234ac2d94b919726199c2578b9099ef12c467b4b0b80d200cc585820d0461351e23a8d4708e530ae2be8c2a9b9b0f746e641878866))) (q (q (ReplayFast.packedGroup 6 0x93e01f824e8f5b00fc3d746c5807e1b1238cc03f0f591bde01f87188de700fc379408d807e02320c3c551030e1bdc01f80190f860054217c433085e2b3a0c3c5510412061c2cd842f184623da37bc3130aa20ddc37b825588ca095237bc8cb171a165456086f696171a3c1bb8653117e182c30b82b905760064585868b0a9635fc4658594961722fc15d82b90032185c1bb83170276258c23a803f07c200c401585970ef22c2a112c8a706ee194c5698225117e0c5c30586170d0a126c2f1c8cb1719089645383770ca6089434386850bc618a2112c8a706ee0894569849b04ab2e342198e0a844b00fc1bb86530d7e0c6c34182b904aa2a4c11283b50e7a1f8a629c43315822e32616c0d505ee03ba0f4c1e9112110de1ef8436985321946ef87ee8b77219c3f785bb10f1307e01f841b16021ee236dc76f073219b436d4bcf84d217624b9c97309052d4e2e0837f0d0d14462888b52969314445a444ef8a2213ba2f1c5111be908be2f1822e978f350c1174a5194a208ba5dcce09045d2ede60f822e971f144471949ab935608ba5aacdd1045d286650c822e968b32cc1174b3d999608ba4d7c9af045d17962f2822e83f707ec117429d853a08ba58bc5111b5d2c3e2888ce2957f2afc1174b09968a08ba57dcc55045d2b2e63a822e95632ac41174ac79afa08ba4a1c943045d2ade6a4822e955b2d541174989931208ba548cbb7045d29fe584822e934f269c1174a5f955a08ba52dca5f045d2936694822e94772b2c11746bd8d7a08ba476c8ed045d07d60fa822e93d327a4117477f8efe08ba516ca3b045d06860d0822e925724ac1174a1d95f608ba4d9c9b3045d2846616822e934b28b4117490998ba08ba483cc5b045d2416526822e91fb319411748bb98a608ba150c2a1045d22965e3822e87a70f4c117488f977208ba441cb0f045d217658b822e908328441174823943a08ba401c9a5045d073e0e7822e838f071c11745218a4208ba0e1c1c3045d07360e6822e87d30fa411745bf8b7e08ba2e4c5c9045d170e2e1822e8b6f16dc11745c58b8a08ba275c4eb045d07260e4822e8c5318a4117462f8c5e08ba29bc537045d14ce299822e8a7314e411746318c6208ba298c531045d14d629a822e8efb14443be41d38a22074a2e5c5110b95075e28881d68a5b14b411745278a4e08ba292c525045d14a6294822e8a47148c11745bd8b7a08ba28dc51b045d147e28f822e8a3b147411744e989d208ba271c4e3045d0fbe28883ee8ba314442e845438a22150a1f6c51107d914be297822e8a8f14442a347e186ee194c68247bb855a22ea3dac3b507660a0c1824755822e0c5a37fc1a509ca3612041c68f0ccd010e1e683e309e614e426d822e807f020c021803f0f6a253c23f862b099a123c4e946db8c3a010234bc3011c7a0ecc14786f284570bdc11545f98db616d22e7c6530d061a142e78a9306320c5c15d89628b9f004c15c896306350c5602d80d51542264439e42db8c5a191c1be868f0d090a3617b83af04be1de406880eb14b60b8a124c64d10e2278c39e422f8fc217e4117885d0f7609244838697068e0cbc1a28803111e21040aa807b121204646bb849501fe1de43aa831508662a44106823103321f84117885d04921a5c48385f9068e200c0aa832f111e0d1442089090232125418a8433152215f447e855d051a2414251882305b636b469a87610eee12ee4c08b8e862b0c542fc42498bf212d445287e10bf212ec117885d0492043c1a1832d1082223c2e784af1521173e2fc828d045e15fc1068ab7110629fc2e78013158d173e20e85e90c2a156c37f85cf062e021c5104ac7956e08342bf841d0012227c37f83a30ab630a46354a7f841a15fc180828318d608d4016818b14fe1d540ac8055057603ac05a8cd8956f1a3c1bb8ad30e692296117885d0bf2229419c84b9100512ee117885d0c9a391c44784bb179d220e25a8882947f0dc415983189263113c13985dc921301ec3dd8b3c91eb055418088d580b603d22fcc47308c623d2100c05b060208022c1c353161915161dc83b305121bca146c28d11a90c5603d87bb1b6a12dc2588755152201a470c428d845e21742a288a5051a1a4c483840d0c6a0cbc44787610ee60d1c401834510821a4448486390f760c542ae85790b16197c54884a3020634cc08d4315845e21742c1831510461514452828d0d26241c1a38803068a2104197888f00f60a2c27885f90f7628fc4988dfd0de60ebc55b8304926324c40d78029158d2ade2a288a5051a1a4c48388f5045e21741a38803068a21042318c151b560cbc447428d845e2174146888f156e2f3e1968802956f08bc42e828d111e2adc1978906956f12e47248950851b23543f08545114a2adc3dd828d10822f3c6b5890698f703ec6d84bcf845e0d1442e428d82aa0a343798bce956f200c2e98ab718f6241a55bc22f068e217218ac545114a1eec1488315156e223c64787e0956f15144528315052208bc42e832d10062adc3f04c8f860238f263dc22f10ba35ac32688030cce19941a184af166d311e2068b1897df03fc6da811a862b15144528693120e08bc42e85d30f760cbc1a38345111e200c420807b062a1d5468d819900d2162c2bc848b152223142588606862b08bc42e834510820d1c401832f111e0c5445287bb01fe) (ReplayFast.packedGroup 6 0x20e45ba81c709261cf42c14bd58d260a4464741fb8eca233429c832b10720a0c3ec88dd00b608043178a5b08d607ec62e47638ec6175a5b6c62f07d214a259cc43f088210ec31c8bd4940b136c6034765919a2db44778c4709b6238426c8441087a10ec20683d71ab2239c582875f0ece248c36185190bb6175c2ae8cc70a1a206c3b28269036e227441c886f1672069c0c988eb0e0a0cbc2338a05110d356664685810b0a23ac1a2883896db103462385fb16da35643c04b1992462c626d8c75f160936be1488a86988f10346d58923188d1d962068b050eca1d7c4918daa8ecb1d9447383371072161426c8c8d11991d96220843b04e21d945824dab887a11042894ab78afe2ada573cd3f0cce15fc5734041881a01046be87d0977b183c5de84b707be11da6bec40d008235f46c5c3390f8935f620680410fba35f44ea87e49afb0cec6be4d858fba2b443eb4d7d881a383a6a7c1810c3e1c744e286e90ebe1dac01286f10da20242564c61507c220d428684a31591352617e8b68911322241184277850a09dc04640e58e7a071407289908137026c38c811a98f3150463c4d47841a15f411b4d438c62322a5d0c629039a2e826a0c5a10a5934ce0ac8d8e8f5f05643d74a8d82b20a82526c53900b62932528c1c905ea0a44546881d14a10ffe216842907fd271e1eb89c714f20fba694c4e707952a1e1808a868447138c30c411d91121de411180fb0239347e62e84749193232468dc1510f59338e549852c9997068c166446b87d211aa5a4c62d169124162c0890497030bcc1558b8098e316f43404c538a6e149a4d9c57b0a6626ca344c64909d216dc2ad42eb8af628320e0c301038228e41758379103a257c39e809901461a225bcc4eb0c620ad430c4aef98e20fb45ee4adb8c9a24ea561c8c109de28121c8c6830d0217ac69d81410ffa09341c6839081bb037409e81310769244e379831a91931dc41d883790e791dc617b83b307720a5440e46ed84d238a2359c30107460e3c2a8c0d105c514ae2d4840d176210be5778634873f0ebc18d80fb071d0956068808c83db071c04640a58766092c09880a50119061e19786ed112102460db829f081a0b645618129144e355411e80910d6505be2a28c5b02a21de2038c28f0d1101860c3889102d2229c030855100e207b412a88cb08e62e342cd82090a5501c648581ed00e20064233816f085e2e342cd8657063e0c6c103822906ea0e7c53b885f068e003c40245e38026082403d85e88aa3229c030890b00e2154442f85e300321bb61a38345100a01ec42145e380e207b4009846702de178c629831b0cae23245c645e388ce232c1ba859b0ef21a5462d87e28aa30b1c4a58d831bae111610e8596844b26fc47b41699122229c0c3806103da01c411284450aa2184c5858c6f0c9a01c42ae8169003205bc47b8a530fc505be3e185e282d313c40b4816f02e613ac18c8d530de60e8c1d08adb03f207dc02c85428aa323fc5bc8b3509ce041c00c4225830e243444888a700c207b45858225166a119447f891311fe098446b444585821f8a186c63105d90896585861d0c9a01c42ae88f708c618643178a6d09b60f3437641ed80e2157420e854f0a9a07b459a8b370fc60894160885e844b06146a988f703e7118c317861883db242c03887e3058201c46ea85510a9e107442f81ed003217a403d8345108507b642f80ff194d01c615c82bb0031018622282250a9e018418f8617199501864538445044a107420980090ee215fc67180610212021c03e812f00e2384409c8835061a19841da829903da07cc019430d861a20d433083b280c312e40304ce387b2235a3b8c90b1a36217c3b883e1006200bc2cb82311112329e1a388048ee315742a78a3f10f2242c48686390012338c03084a30cbe1dc43788a611a36217c4978ca706a61fdc3f180c51b15018641a8061194d338e20e8a611c21089622288a719c6089268dc009055a0b346c181a30b2d338e5858c6f19c60e8437983a519821f8a671c64d16162ff418c4445888a1544585864d0016002467184110b26085c043825314b204245fe831a99e706146a94ce38aa22c2c4bc8b8c961712d42578b8c888b1544112c225171a16542328d7e844b10cc2224187914e22443298377044a1a3c58581870636185c15c82bb0032332e60a88d6807f00fc7224697807e1a5a18ac03f06290a3601f828c849300fc1244545807e1512647c03f191d047601f811c996700fc7034ca9807e3862117c03f045d2fe601f8bf8994f00fc70d4c75807e38e254bc03f152d2f7e01f8bde98cb00fc7154c5d807e36f262dc03f1c7926c601f89b096ef00fc5bb49f9807e27e22f2c03f0bc9270601f89c098ab00fc65447b9807e1ee25fac03f17e92b1e01f8ac68e7b00fc39e4c03807e353a4c4c03f1311293601f8a4c91db00fc476438f807e0e3a175c03f05d52f6e01f8ca6918b00fc4624acf807e2f6a4fdc03f18050a8601f82a084ff00fc13f48b3807e22ca3e1c03f0f85273601f89cc8ef300fc3bc47bd807e1ef21e2c03f07890f2e01f83ca883300fc20c4995807e265220dc03f08350f2601f83c88a5700fc2954889807e2222207c03f081d21c601f89fa90af00fc438481d807e215a1c6c03f07191ff601f881c8f5f00fc3fe4789807e1e2213dc03f04f5)) (q (ReplayFast.packedGroup 6 0x287e6238a1f18e325ac3e882fb0f8d311e4088a7d10fd301e66f87c897b315dc24c4bd38f9620344268bd510bd29ae2338a6a978b287c4494bbb8b0219a25c3c9ad170d2ec60208da4919f292402088ce972f09bc5e94b8792962da43a24b759a3221225b3c2f50392350a287c659065e0d1c287889515f2202256cc2b115b11aee15d8913020a0232153c6a309ba05e415381b30d752d0e39e80f496830a240318238967308342be84e51a8e08cc28682890f512be603d8af9082610741068c210e5a01a465488890afa15fc2bc81771206243c4868b39094617d257ccaf9167333940aa87e695f312dc2588cce95cf2474573866494df252c5b489ad0e591d262068a6e8bdb0a7c6aa874905b1148629085ec95ef0dc45118d6315d92a8629f899e94931a6446747db949218d23c4caa101aa1e243ed44278f12056a03bc2ff00ed0fee1fe842707f51c162b48704953b076c0d88524947b08b4662494d8de60c62288c2930a211b860bf8265160a1b84513478582fe23aa3a5c9ed129a2d1a110c2fb055a0ec41d9838f0f0a04bc32a8317143e25fc11047138df61c2e5ec826902fe15ac67681e30ed61d843a986d1130217742ec81e11786159427c844d004216d41e787130e951bee134817f0ad61c740f1875f0ed61d843a9878113661b444c085dd03c22d3c27c844d089e00842fd83cf0df61c2a516c3e90a911656208841d0b29281e31783e909211dde30e8a8a8beb159c69a87770cbe17d42fd8d66926b08b45cb48ef80821a62475c5731aa5239e1168de48aeb18e4217c42f1681026e32b8103013506ae27185b71a2e283c2ba86550ab607d40d5816518b9238602b881d0545237631a87e7081a292443188fb05560bcc15188db1492035430f8a3d147611a40a084cc919b345c57c48c9855618c430c489d8c5231c2437c22d16b2320c00a4855821217a40438c86903702640fb47d98c5e118c2494771879e1c4424e40838c8e020a3b1c9d3126a337203ac0751a9d024603a80908ea301d45b3426380ea098a393c0751bcd137603a84dc8e4301d465746b780ea1ada385c075170d190603a86408d4b01d4352436f80ea0dba382c0751685102e03a840a8d3f01d434f470380ea1c2a35cc0750e4d1aae03a86aa8d5301d435c449d80ea1c8224bc0750d51110603a870282c7058c0e941ab8012004c0d541eb823e048451a81ea887b12d423b4407965e005400b800d0db510165928499140d100600b8a9c845b192432583dd10a10816464877083f7125c11640e7893a127c30c407981ce0b2a03bc19f193901d62038405080201e403b807503f6187c310820510de118c4668a2d0fb107ee46688dd03f6227221dca05139507ee1e6843d0c26136438288e108e607ec40d88e683f707ec47585670ea210ea21ec70511c207ec4758407080a100403c807700ea227457b88e70ace1d8c59c843d119a2154477820507b211043148a1508c62edc54b4af7880e01d403c8077080210141028463113a233438288e108e6206e5028b191035281631783e91212124454b47058e0a22762038405080201e403b807514f20812382c3d71199110615882af0e0910ee0fd88eb088210ec2b385d69037136c6d54763888210ec3b18dac8ecb14c427189ee887b07ec4758441087a10ec2b38a0489270fa423e443f833a29f20fdc8dd03f6101c202840100f201dc03a843f0876124c4ea8bbb13a605242518e0509ad124e0fd876510aa2bdc44e41fb919a07ec44e8407080a100403c807700ea110421d8bb116ea14d429c88e71036124c3a9894519da21bc1028afb0fb12ec631788dc96eb23745ba866d07d2118c2418937027e2dee51284cc96eb23bc51288dd07d2118c42e8b53952e11d20fdc1fb10aa2bde2038405080201e403b80750fb2081416082fd0f32059e23182cf08ea059c62e49f98c4a27e2553c4b11ca526ce3128bc492bb10446e648e3843a238a072c30101c9232617b88c89163055409048878a8236ba41cc3011a6501c60ac80708ff718945d847ab8c4a257218ac2f7062900fe17a803e8f1301fc659458386122a9a020c69300810f4e3c48691118a2d4c3298c850c16055c48985c10fc237b20fdc3d3113a07ec40d84410876103431a87670d860c8c443849311ce01046b587fb07a60ce444e40418d1a0102249c2710bb50f4e0fd881b119a1d94220843b081a0afc1cc88b10a6a14c431a88e70ebe1d9c3bd86c30f56176c1e9825f04d212e425a84af10721fec2c18cd5065a2dd4443849311ba31ac10683530c5e0fa42318c0b062e258c23e48b18eca22c432484e913660f4a538c57b13dd26ce25c87fb03f623343b2832d110e1f6446e862f15f62db450e8463053a2f2a458c40d0c6a1d7c3bd87ab07a612d425785828f5710fc22086370c8e19bc47743d38cce10340fd881b0c6a1d9c361839911621014200807900ee1eac21d869316ea239c5388af6845f16341e941fb83f61d9427188cd0fb208bc1eb8e35096a12bc4d98014845f23343b281fb0a7208ba2c1c017002a003438241fb83f622742c18887064e1fec4ea88dc8b0723340fd889d0fb21d940208629066e20e455b88dd07d2296c7208a9683f723844668765081a07ec44387d9073214e4220843b17aa239c31a875f0ece1dec3618b7b0bae097c2b58c8f150e) (q (ReplayFast.packedGroup 6 0x8143e441eb891a196415f8c97105e293441e413b8276211c246840d0c6a1d7c3b087670ef62604361843d108a07ac41f8567065e246441784a305b62d9c4c3880a85b718e4246839905a21e342ba85a916c604b41b641eb827610f416f82db03d50db61b685d90bae08f427dc0970d6d0b7e42282b307a507ae20688470c6a1d7c49181eb09fa16a427d81b10a2a136416f44fb89f6123227ec4e303e620f221ec13b103610f442344fb85ca0bdc3e4443d85b607ac24684fb0fd60cb441782b3144610f433482a31396039a27dc4f1097224ec64184fd08ca11dc5ab84fb159e039c69e481b8276211c0f5883f0e3a1d844c0881b13060b6c46e84b9127615744bec60309f12376246871d0ec226040f587eb065a20bc1598a23063210f4334855d125e354c27a8bed09b20b9417681f305ee31da21ec2b3063212d425780f90ab20b7e18a861885b718cc41e41eb85b6192432580f9096a1814306860f0c22251c417822d091a0cb43f5843d119611dc65e8bf703d50b6e15f8c971036202c38e87611302211441786570caa03e41a387eb096e183c5e88477107e0f342b38c628277206c16f862d091a0df4517882f17560acc16d8845027603e44be88dc85b71a3c574413b85be0b6c5178bab105e0acc316848d0276279441f841d1086202c1be8dad0ec2260462083470b861fac34589f3099629364df87c882771074159862d06fa118c52685570d16132c03e813b1225293615988be945f0afc64b848d15060cb43f54997857e325a16fc2df0c8e194c1e9884485bf12344cb882f13860acc209862d06fa23045f682df05c9265e2468997108a270e3478d3e932f0afc64a43d3865e20ba16dc48d05b621141e988dd868e1faa1e9c2bf07a6325c41742db891a1a442e9864705b6265c2dc88dd098a20f246ecb3701f212d433148b593a620f2246c48d057e20c445a883f13860acc22482bf106236641168c831386237425c809b01f122d645a848d1062103431a8323105e0afc4dc8761130236644c8c64d127612e42ae89878c06318a48bc1b115fe072246ec4490af624ea45ac80b103703943e440e181c229da21ec60f0c92192c54b843d01f11d2e66384788e2f06545e446b38a72070a2a8c4e7154112363e4882b05560bcc225c09f10790fbe2748e22862b118c41e40e1906e05dc070861b138231141e68b8f0c5e20f2070c0e102ee270430f883d12aa2e3a070caa701c220f417cc46305c70fa440182e3126d038655382ad0ca60fbc07085e505f21a0c6f5831885f32e6c69c838b0ffa0be43e440e1855a2a9c1f785e501c235d418a43ef88c62bcc5db80f8862b194c15680e106360c6407d816518ba2a4c23c8aad0d1503865cd8d3907420e2c3fe82f9060e03840ec88b51ab90be617f805702a6248407180ec85c704fc26642a38af6368a12bc9b70cbd050606a8bdd0c66118c1f68c1d09022b341518a2f0f12095c0a08abc85bf0bdc17787c904bb1f9412ac3450f9508ee38e88dc81bf185c304846708c6037c17341f18336206c66441ef89d2156a0f3cc150f4507061f5852c83770aac179809f11f1058e46885e511e504ce17980d1010e0aac1658163026603ba0b1c2e305ce058c318418f8c2e30543ad40e581ca0be40dd818f145d06ee07280d505f23144522418f95de07220aec859122e20f2072c05310b203943ff803f11420cdc19d8323107a23e4445864d09722a2437b40e581ca014c42c40e5807e0ce4450403f82ba016c01f80e5031e07c40e086090f45039601f815d01ca035406680290ead05760ae8a4d15de06ec46841e586f615420ddca4d15de0fbc0f289870e7a0be45048c6d132a0e3c4af415d949a00fc17c81ef04aa0c542a0853f07de0b7c246815d07ee112c0dd81e70eae00fc0bb8a4d031608ec1a9837104ba1acc4798a710ad620f2359c9ff120623fc3a5888c84bb1cdc3bd8b468477056466741e7903a1174207842914da28e20ddc2f906fa18b451c83c908e9057617c848d0a7e00fc0f381ef079a31740ae8165062a293401f817705a2076435981590e7a207411d825d0b4223cc30f84db13321cdc49185130a2a1c5c0dd46b385f2235216fc3ef0062290c41c83f7085211720f2c0cd03c9095652683ed17ba23420f2c2f913221cf407540e5807e0be40f28055103a0b8a01fc255007e311c072425585be071439e82f91072095407742df85be0be43598a2f03ee016c4684b4791ee23ec5a3888a995f23dc47d8c8111e52b1e46b88d31902236a556c48f09950b7e17c8aad158e07dc07282df01e52b1e556838f02a231b2556c2b7056a013c02d8724949b0be452681c9158e2ab40fb804f00aa0a8415b82b50e492ab656382f9195e01540f88aad054132be17c8caf02b203d2667c2f9075d32be1508617056e0ad468f4a7191ae0c5447b4a5599e229c221bc337086d28de23383c8886f210c1918339067622444028caf12150a6e1f08069006633dc6a3800d0b2210dc52a8a3701460a6a657c64d0cb224ec25c8c75195d331e23383d90791070e27581c316d92c9e5938b6d147606c4662c0c50e9132ce02880ec995f0cdc59b4ca985fa252c3f4886b1b0229f208ec805108604744484c878602321a3cfc79f0fe5321e14883ae990b34e44084b1385fa2c4a623c27d0e79215600a801710a9) (ReplayFast.packedGroup 6 0x2c9c09d882d0e3a1dac3778a5d07d21b443af89b30ef6174c336803110621884419878d097e19dc3d5882f0c9a03840d8852716da154c2e6861506e60c6a070c6f11876123400e827301c1020649186f10b5206dc040434d901604ec416866d006220c417e8717107e1f6c3af8923154a18bc1f48abf0c2a0b220e1c34f105e0d3417485d303861f221a7c66d0ba61a541a781ea8387070c1f4862f006220c452d846b00b60c043948c5d07f60ff465a845c869f04ec416834f05ba36c21a7c5a90cda174c34a864d061207641748659006220c409d882d0c4220cc3c6835306d60da41d6883f090a2c143af87690ece248c39986c30a2611a41f283e70aba11fc38a871b0cd212fc37186ab09460d3c227814709ad12162d4871d09b200c43c687670d8611a42ae89ee88ff32e423f8319063624fc09b877d0d410eb62d4866d0fb61d7c3b389230ef61b0c1d68c3085d319b4018813b105a20cc3c682e903b214fc29c883f0b52136c3ed875f0ece248c3bd86c303720b74618836b075b0f9c234870f0abe15a43a88be50c862d8a16ec77b0de216a4310842f0bfa0b7416b8b2b0ce90d3609d882d0c420d8c322842e85d319b42e986950cb200c409d882d10161adc1a687db0ebe1bc43bd82e90f5627dc25f80c514750ba6336813b105a1f6c3af86f107d218bc0188831105e0ba41d08375090a1fdc06283ad147512164178d3910550d3637a82d3069a1bf438783e709091ade405866d0ba61a5409d882d06a60d8c417864d05d21adc18d86770dca11fc1f284848dcb04ec41680311062031449f829918d220aa35bc13b105a182c30b82ad10560a64625848485d31a54326813b105a18bc1f487db0ebe1bc417486150c2e0ab415c8cb9100620ac33b80c50e920c5c0d88ce285d30c6418d86770d6e155c17446b78c5e11f465c86130c1e14b414b83188d430e3c54344858c421c743af8923090919760e38a868b2f00c46d4883089fb119c23180e289f700c441887c905fa0b2418ac6170629125e17e8057168511ee31584630c320c5660a84fc8547021c1bf8d05155a1a1a122c5d312e215042f541eb944a05ee31782f8813b118c31781ca806300c41cc844902f607ac04e882e82f700c442283410fd5058636881de81d30d6412240e18de20a7c3a487d502521aa424b86e50d4205ec0b04047808e077a018c1eb105e0a8c07088430d1a010441582ad107a118c3e482cd13a611d45128177096a00c407c80e919461c5c06580cf16f621c2074c3cd027620b431083d7171e2422070c0e1106e2b4441e40e1854603a433080e10ba6382c2cc40e181d2174c0f5882f0c9a104c20e831501c21fac66983391055038618a880b027620b441f8ced0ec226040f5882f01c22644415431581d20a8c2e981eb105e0e6423d882b06721fac6d9839903d620bc15185d301d211ec415854d125e13ec18a894689f70a8c1cc867911dd11ee2a682ad125e10444a386790d3110462338bdb059903a609d882d19da1dac38481eb105e193449d87eb067220ac0a480e9073609c4603880a81d307ac417864d12761fac19c882b180e07ac417813b105a33b43b5864d12761fac19c865910560ab44eb83531b8212bc25a80f90546174c1cc86990da2202c53b817712422ecc4b1862901d10a8e0f5882f0c9a199441b847b0ba607ac4178d6b0fd6193420882a3067220ac69f8c0719a5104623d85d30822107425784651222166223dc1eb105e193423d8c0d166d11ee0f58b93105d0f4e17f88d483d707ac194884483d70c9c0f540d388ea0f344e2409d81c220aa03ac5570a59009e09d882d0c42027418082fd101620ac01384a308f22c4441b83cd07ae20fc56286350ec2260427c855d0cba24ec4224027813a0bf441583011016055409d882d0c42009c23c89cb162220dc1e683d107ae0f6441f8ac5138a01d4076805715c501d60628837027620b431086350ebe1d8437889810e9213e40d8855d023624ec58a884516da17d429a8842804f027417e882b0602202c0aa813b105a12e425884b701f2009c07680c5107a034c41b829907d220dc484880b027601d4548885d052e14c42cb8882853306dc58289270e9101d641b813b105a1e3442384cd126e311431783d700ea20fa074c5c30d15009e41e809d096e12c407c84b9108a0bf44158155053203a4197882f1a5a04640138728853312e4422889907a503a6231809d01d212dc25880f90972211417e882b07a60a6402b804910e21ca433b82b909f50a6632a80fb011a348c15c847500561ca204ec8b5107a27540aa80ef01a6031407a813b105a12c425b80f90d6e206c3af809d0de228d43fb874912d219541a981b1075e0e3c3d680a110161a5414c81b70c56172423d8a90903704ec676882c8d6f341c415409d827620b43af86f10fee0d4c08d8119075e12dc04e802700dd020604084bf165116d64b282fb14fa252c62e451589ce0ae430c44fd855e33d227dc213117d008e2798bbf09b616d200ec01d00460772246c2a9191111a62ec84fb0bad112e3108938887b08b433343ad890611a4266436d845a088a052c0a507610b7e51f82b3075a23141288af68277123409d882b05de0aac22587c885b70b043e4413b827612341b8882f132e0cb40f5c7eb13aa20f209dc13b108607ac4228041091a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfda178c61b0c3e10343e5861d0fce1f741f48a91055614a429386130b920bc43b7830d05da036c1b384c5088e2ae21b3c61f07d2186c23e430d87d219fc23e42f181b232c433f830c83fb0fa415582f103921acc29c83670756292c0fe89cf0edd084e10985e885bf15dc2c3840684770b7c3eb823b060f1924202423b85be08ec3f183070f96010461a83070f960b7c11d87e300823422183c42f1c3e0c1c11d87e305be0e5c24c85770fae28343ef87dd08c6305425c87c5096a2c9430e89c50c6a05dc3b58709090e33ac3b7448788c6052415784ed0c3218cc3e6835d064e0cf41cd87cf004e097c4dd439785be387c30e87dd18461f5c1eb83d10fbe2c9426d86350ec226041cb430785be08ec3f18e1f0c3a19b41cc87c712ea1f2c21783070fba308c3eb83d707a21f7c59289c502fe009c2c48668860f12d424c8b250fba118c3eb8c150d521dbc50582b1090e1f7c1838c9b13891aa623185770f8e0abc2768c8d0c321f7c31989c5060e05fc33ac9ad004d10f659d8026885f0f3421e42df9c3e1f9416f8cad0cea0f3419f8027073210bc581847516fa068c51b46758fbe18741cc89c502ee2b745be87ca85bf0b7c3f246379b0a1f7a21eca790fb910be19d87ca85bf0cec33a87ca8477387c2d482df0fca10f43ef856706761f2c33a866d0f8e09c436f823a85bf18dc70f82df0f9e0d5c21746a196de009a217c61d085d0b7e31b85d31c3e19b41cc864d0d2e0b7c3e6443d8ba610f231bc6a10f9a18e43f286450f9e18dc2e9866d07320b7e34c82df1726199c2a684988d43387c38e875f06ba0b743ee46978c3a0d742174675867e1546194810b804e042c3e741a188c6119c51b83eb0342154221eccad0cda0e6434c843d147a12622c2c585004d173e39a864d06ee1a3c4e185cf15a631bc30586bf095e2152321c0b908ed08fe2ee823f0bad190630f8a568c4f0394424460389d218bc2bb854b0a5a28b429245f18c92152c33245b585fa1e646c182ce8b4b23f44c689348b2f1af401341938326009a2b7ca0b016e185c233846508662dda2b6c017001a00541e34569946e11ca2b0c4eb0795157e3138c4c88b708b44b7419b8336009a051c5f10856116c1d5807f0146075e4af81d68ab3103c20c84bc8aa715b42ec453f867e2132289c92309f71d7c67644c188ea11cc1e684a3187d123632987fd0d1512166b7802688ff22cc013447b8ca60ddc341428b8516009a22ec5771b41107e13d87a48823008c2ec4367871a0b921b2c389063109461c486830b4217243a08d6882bf0c040af873d06fe09f41d84215952608541288524815f02bc2c1830b85f60764164894b055e3604167415f87660ee41c0838e815f02bc404815f0f8906f63338cd50111057e34781d9060232a43f6832b004e0a0c54087af077102be20887ef06c61914152862103b21f1465487ed0a56280c3af86f10df21dec4fb87d50f560d9c1b287fb065613042d280af0616057c36b81bc882300fc3e2412f85ea00fc15983710c9a28fc5118aed082204bc5f6857b141a1f5a208c03f0c9a28fc5b384ef05bf0acc3ee84631bb504be5b782830336332421a896f05ea0acc1b88a2305be31ac56083af025e005408443fd90c22f4c425413b8fca1f2c3e284b902750fee2608c16829705140a586a88723209c123c81f13aa1fa2121c24704850d3e45d86290b7a17ac3d6839085d303bc66d80f080eb0aac309860908c6119c2328bf90a1214341ee83d707c2106c1f58547039a01d457a41cb9026039443341c388c62282080c4b9004e040444d81c3045a2d6464181cb144a0f720e1c8d31506236c3d384b903861a4c46b83fb10a60d3c17486fb10310fee54188db03861a4c46b856b0c3a12e431a8761130205cc1e6847708c62342080c4b912b204044a886490c96107a080c101004e1c7c25c83ad1276157425c89d313922164479863509721d844c0860302e509b613689fc875b183c324864b152e11da1cfc2610fb9040625c80270202274c5548a830d260ba41a788f7073e23cc40f87b30df50e7e481870b10510d3e5bf8d0d1a310d3622686d8862b16a41f3871b0e1e0c544f685d9012e1134355836b0c810c562b0856f17ca305c24e42df85ea0b7c1b882b3073d0406116893b09722d646418b57039634f41ee850502020b3415787b885d316d409d42db838e07da0e5c4b916ae2d64509847710de005c1e441c3897210f43358e2d12a105ce0c284f8827711dc41a8410804f009c41b40f98caa0ae470b4027804e20f2070c60d09d2199469f85988103311c34b403183961d7c38e4027804e118c3f580310c2a182c18a882b068e0cb4422882f02d60aec60a872880631fac0188831010220bc19680f88103020432680e081031fac0188831010203e616d882a810302040188831027620b43108347108a31bc3328d3f095e2cdc07c854b0a9a24bc31a87e103e60d4c3af82dd108d020601888310102211c347884508c6009c3f58335068e20bc4158e4b0f76194c60a847b0ab205cc3e18b52804f00c40138830810300c4418808110861a4c070c4fb105621140188831068e1fac013c0270f91020617481c3010220ac3e480311062165c3cc834c8103070c405813b105a0ba433685d30d2a1c743af87610de22604040862f07d22c2441f898316c2) (ReplayFast.packedGroup 6 0x35c2048ca3708e9011e5fd8998803b060400e8090807706dc310826f09f6248c3bd844b1ad2146449985fb07ca031401d8b29097e19bc02389b51205011e0238621036e13ec491851907ca09bc49980c50076112c2fd877b165212fc337823d03d6076413981e8847b26d445541e989f6248c22585fb0c421dec137803b165212fc33781b71266180428c83e70e361b3406480ad015603141f28ced0ed61bbc231894f1afe18ac43188db0e5a266c287826107ae05dc0be890f095e2394013403b84de06dc27d89231266112c300862103d614641f3871b0d9a032405680ab19da1d9c361876b0da21bbc0f48129007613646b4804711e6228446883d7061a21644cd8177192608f447b430d85fa298c5fc847484e7118c6bf8a0b11360bf417441e984de07a2023c26f008e07a62898914808f06dc310804716321462023c6210c6a07a43b586d1008d09be3108b5e83d3188468e8730808f0f9c38d835b00760d643558b97012609bc39083550c422c640db81db02ee112c6b48ced09b213843af87670de21b0c02381e909ae12fc59488f311ee324c46841e987ce1c541df839909460c5438184ab095209cc1a7822d1776326418688f703d220121a7c8f904c2236218ac4a3091212942538273061a242c46c8d0319190c361168b350cd109ce479890113aa200211ec047047a09cc355871b07cd011e2ed83e7089e1c6c35a8046854736a4589817716e5020e323868f01060bf41d983b10e7a054412782a2860f1394646885285db239c2da88a685cb118c315894f14160fb20fec2af1a4d07ae31b85131ad107160e284b503fa07ac02c8ab90af613943ee8ad908c61864157876f0352237a0fec4af038b07143ef87dd04c21f5a0e2c0590106199c3f38693038907ae3ef81eb05ca1a4c34781fc85cb0ab402c8d3f0cca37dc55c847b0aee07f63f381c58fc607143eb41eb8fbe1f3c0f5868f00621f9a0f5c0591a7e2ae466a80270cca15dc3f1800b0f9a1e0c0fe87130f8d071611d87d103d60714170c00b0c661f720f5c66d03d509d6318800a83d707ac3ee41c58f9a07146768941154907163e6862507321e0c3e986350373136c2d486250ebe1d9c491877b0d8630c40dc83fb07ce0c5438d870f0dd61d442eb85d9089e09d2018c059038a009c07386930fc61f5c336800b0f9a1f7423183630c8a00c40f587cb0dea08a60fe87c6838b01640e287e301431a4c0508bd90cc9071600587cd0fba118c1b186450f061c4c3e381c503fb0bec4a58cbf14f9071601887ca825f1bc43bd8a850ce206c46a040e799aa30d206fc23b0fa1036e1348c10801707f400581010f8a009c3e88b7f06861f2a02cc3070fad002e3eb805900161f7a02cc22d07ae163c5b78d7b093213940958d7113f6004651b82b70c31002e0fe87d116fe1f2c3eb800b0aba00443e7837115c212646e04011865a1f1425c83ad1275002e005801103fa1f445bf87cb0c6a1d844c087d701b61f3c3e3832d0f8a12e41d6805881b713c43268a3f06e20acc5118ae1093237045f5822915722e0c07387cb09b22b7427a40d78ad62c7202ccbff15fa24ea008c0110fae0bac24c839e802307f43e8812f0f9e0bd43ef82ed0fce19143eb8011103a28e402c82e10362071406b876f07b2036c3f182910d260edc06f847481b732043ee874308c6036c3c08a9485c3207417a8a3905ca185c15b82e080b323b43ee40118fae07f43e882f5051e016400881c90a7207fa008c1fd0fa20bb43eb830d0fc60164147807d025e1f3c3f386450fbe0bd400587dd19760c1c39b874f069e15742b58027002219a425784cd1a2a1dbc0cc8b40869f16a44ff85d702ee13440fb866f1292245a186c6930a222942176c1fd0fa20bd45fa42e1982a1dba0fec23b0fce191c17087cb05da1f3c1c38337004e07f46c542ed85c20c8c3e542e185c20c9c170823b0fce191c3e78387067a009c5708af11b3612642b442e184761f9c5cd87c483fb2ffc6dd40d9903a0ec2050cdb90ccd002e30e861f0fce1f7400587e301421f943eb85bd0d1a355c323853512120d3c2c38ab88143187c20687cb0fba196430e87e71736028427587d708c6200c4e980d9182a1562050c61f0c3a1f9c00587e30b7a1f743eb805d8a6a2872005c00b0fad01360d2802680171f7430e87e70c3e186c1f4805d00160bb40e781fd0c1a184c274851f0a3a0b8426484c5011a003402683d501410b864f482e10d1507f60fe861f081a1f2c3ee82ab03e50bc60d48531146507f630f805d00160bb40e7861d0fce1f741f4860f0c9e194400683d503fa1324046804d08a60fda0fec61b0c3e124c3ee40a188a60fe202ec61b0c3e10343e5861d0fce1f740fe87c7114a1dbc5d087d107d207342b0852d0b42297c29887df05e2009c155819102ea08243e782710bee0d9c186805d0132028419487e5142a23a21b3c7df079a2fa43f2864703e50c3630e87e70c3e186c3ee83e9039a14b42e48a91081a1f2c15583f7061a284406d8453142a2ae2186c67f0fb10bc60f18dfa85db0bc4176876e85e3187c45287dc85db1f7430f861b07d20bb4296861318290bb6178861b0c3e18743f387dd07d22a4428d85c905da0e3433f830d142e2ae2186c04d0c3e1f741f4830c85db10343e582ab0c360bb406d804d142a2ae4186c45307aa)) (q (ReplayFast.packedGroup 6 0x1c5e66580268e1f2da401346ff9a92009a37bcd9b004d178e2f180268deb2224013427784ee009a375cbef004d100610e84008dcb269c01346df95be009a36cc77f004d1b5e66a80268493092401341f583ea009a367c92b004d1af63da80268c0f181c01345458a8a009a146c28d004d167610e859c8d6f087449046b598ea009a354ce13004d19fe6db8026887310e4013420b8416009a337c73b004d18de10e8e0c8c4b3764013404b8096009a245c48b004d186e5c880268bf730ac01345f79362009a2f4ccd9004d176e6df80268b9726bc01345b597fe009a2d9cc6b004d168e4ee80268b37238c0134007800e009a2cccc25004d164e10e89b8801f003c01345919842009a2c7cd7b004d112610e844880f701ec013458b9af2009a2c4ca4f004d15fe67c80268afb1e9401345798b46009a2b4caf1004d156666680268a871c8c0134107843a041a293ca81004d147e62f80268a3b27ec013451b97e2009a28cc78f004d144e36780268a23227c013450f961a009a27dc779004d13b6674802689c324b401344d190ae009a255c21d1635129e10e8a9284f709ec01344a595c2009a24cca89004d124e5188026890f278c013447b9606009a22dc6f7004d0196032802680c7018c013427984f2009a039c21d00e50836106802688a708742cd444f8afe009a225c57d004d111e10e859880d301a401342098412009a141c283004d06b610e81ac80df08740374217843a085a10cc21d043110de4948026846f08dc0134235846a009a035c06b004d019e0338026885f164401344158b26009a119c233004d08e611c8026880b15e401343fb8b16009a1eac589004d0eae2c780268333066401341918322009a0d1c1a3004d069e0d38026850b0a140134287850e009a0cbc197004d0a26144802680330bf43cc8d49135a00621cfc64d06310d9e1b88b0e84430bfc62d8221051e1bca0b4c7e302d20eac42f4169873e242c3f18437114e0d9c47b815f0c9a0c240b482010cd10e7e1cf83d510bd0e7e3f1836705fe0e7c5f38026873f0e7c1a4880487ab0e7c653436787aa0d9c1fd887886cf0f542028891073e20141b3833512150d9e3f1836710be22442068415121a18d447b875f08c61bc46328a0b1b0e21dc4fb44158fc6057c1ea436787aa0bec1b3440586021f8a1fdc03f0fc50fe663e802687ef096c2e543d5914e0e7c402832711210eae17f8366841713b4105439f8fc60e7c17f8301072d0e7e1cf885f06cf0d9c167439f886e229c0aa88d511ad0e5e453838d886e217a1b3c94b1a250d8622d80268427330c6404201897212bc25a864d0402004c15c8213002d08061808463107211d410386f30402016c60a80f1019e0f12103c301010e05446014201899a0234043846310e2033c51086bf062e24dc108800d078d062e103802681030204647415f8d1e057a021c40d0c6a1d844c0875f12461bc418084f10686009c1b0818b03f2010c0d88e270761062e20681770332062c4e28a3712a5010e347830101ca13c40fc81b10efa1d246578ac70466031423182010aba164c3308c1d008611c20fcc1f703f2016c2a1436197aa0d6e1968004803b0a7c206875f0de228a43b586d10dde06dc00e8a5c85d721cc4368463182a21b43e68367101e0bac43d83470fde23d42cf42eb86ce203c1ad887308c621b420689d513a634dc175887501a61fbc4078177030a009c4ee836086cf21cc436835b08c611d420683cd07ae21d40c089c486b721cc231886d182a1f34439886d0c5e11ac3b6856106ce21ec1a2835a86cf118c4ea816b0fde0d86196886486b70cbc1a38c28846308c4013434f8c5e11ac1f4805b0a721acc504899485db039440f881908c6035457d8c1d028229144ef42e5878a11d204ac44f0bb6025426b42a38b5200ea137c6590a1e1052071cb1501c601f4489423d98360ba20c3c1870031020e31080830c6906960d283d719e2214437f8c450ade14320f4c2fd0f3225ec18683e10789020e13781e9010608f431081b70ebe0a9437882d9018a28ac1a9803b0b420bb415188070ff21ffc197862b08c6253c3f682fd14d203c2151c1b70ebe0a943788a2b06a61dac36882a3069e18ac0db875f054a1bc416c80c508c60b942af84db12020d66197885a869f216419788f885db191c3478d0515061ffa11ec0830ebe1bc45da879f03d72aa43f9408383d209bc152875f0de228ac1a9832d069e191c0f5823d01061a3c66a8d3f1ba6199a11ec621036e1d7c49182a50de20b640628a85176a213444d89c111462cfc1f2823d114107ae3af876b0da209bc0f4832d069e18840db82a50de228ac1b082d1175a0b64542835f176a1d844c08359109a009c06281b703b207ac0ed8e0d05ca22820f5c03b04d207ac5b8856505da228a1acc1e90c8e09bc3af82a50de228ac1a9803b0b42020c3478d0510b10d3e19a86f1176a2184454834f04e70bf45b48b030f321dd20f4c26f036e1d7c3788a8504e6202419681b70de22a141528a2b03d2218c17e8a6f069f0cc40134273836e1d7c3788a8504e60c565cc890e84e70a943af86f1145607a413781b706a62a143b586d1066a0cbc40482a310c509be0db875f0de22a143f3875f036e0a943ee87d70c56118c2af84db14161f7a0f5c26904ce16ca0f4c35513b5017e02f802b12ee) (ReplayFast.packedGroup 6 0x2b0c4774133900e021404488010fe60c8c3f8859b14061fe43b0898108ea305400e83cd07a228943f48999131e05dc2d14089826602140a587e901121fb4026858b0fe2020c11187ee8113052c3f48133010a1fcc2218c0106ae08b41d585db0e620fd404488c109ca1fbc2ad85a10075052e099819b130a1fe2099c14b0fda1f140998de10fd104ce09987ef0fe6052c3f68a030ed61b443af86f1010a09945da81b70fe22fec0ed413382961fb44f081330447089c3e241338fe61fa4132808502961fb4501876b0da2187c0bb8195035207843a280450f8a2d2413c8133084d052e19b87f2810b1fcc0428e030446200404287ed0fe6280c0a583230fe21d844c08351100e0b8c2cd837507e2022438f869887e3370439c847686a3021420b87ec844702143f687f306461fc41118442829702143f68443010a1fb40a586170fe60c8c3f8835111de0dd65c9878118dd0d4619187f10cb21c7c58084728297052c3f483fb0fe602143f68a030ec2260419d84431802172c2cd880107de251c580835086af110c3918c0086a313646e0834d8aba30e4279430f88461dc20a5c177010a1fb40ec814a844702143f687290bb61c7c044414b902e208c3fc4085810a088c0a582e3087a280c3af877b0fe61fc4346880906ae0fc2171c3d50cb207d45808dc08447201c042814b0d9e20043f983fb06521fc415681f504a6088c32b8be1131d088e53b8177055a280c3b089810c3213640b2c4f7079a06420a5c7f3010a052c19f8806829712ac15683750c9a0b341fd87ff08c6088c3d18a2505c50216501876113021fcc4028085064a1fc419f88070c9a052c15682cd02ee05940ce819f146e20041fd8b5c82cb1fa40b281ad146e0fec111416584d6280c3b586d102ee076c3b386c30ec226043c3801b035220046c6856b01ae1c4c5e18b85069a13e20a5c7f3100a021419287f1067e201c3c3801309d60abc166818d032a05943f48801133a1c4c31887ee810b1c3c04287e905fe1f12042c7f3100a280c3b089810ed61b443c38271061e1bdc53b847b02ee1d140f080ab0296162c4008567170a35142fa80850d39052e402830f06121fcc13882bf100e0d4438086e302960224227871f0d322e4a0a5c8070c9a1bdc50187670d861dac3848dc10e861574227898f0bba1764244840b02960e6c1a98c910ad21f0a205c7f50b4e1134205414b8f0e052a187c7f10fe609c450187670d861dac384875f0ef6200c1cd88250bba0c3c30e864509a619ca187c7f10d6e201c1878415089e28944c748258aba280c3f8875f0ef60c3c1f8c6450ff2187433984bf0fb21ffa187c7f10d6e201c0ec88090c52191c33487c501120c3c2e1888309d20a5c292852d0ff20fc40c88a6690070d543f785e70f8910463b386c30ec22604208470f8e821fcc69c84aa8d67118c40146778a72016c359846b1329190e02780f48bab1dcc4c08bcd0ae630f221ac067088510c612482f712ce1bb21bac64d06e90fee31787fe86eb1a3444e8b4b0cca34fc2478de286e7065c17f8c9d0e1e3672187c7f309562e7c15582f30e2e252c33a874484f30bcc5574257807617544ff40b985ee11fc39e837904f20ec205ac9810ee6095c6314067868e0d14145837314061d843b980b9076a019c348855d016a09bc2518c4e81730d1c1cc85d315aa0d141b984d10b76280c3af877b0de21fac206835306ee1f5416b826f0362031431c8a8b0ffe12fc23180b880cf019c1a38ad5068a0a2c18b82090ffe118c08287450576294a082cd7f182a11d43d18bf70471019e1a3882500cd02e604e8871036e221c3f440b5868e0d142c288010aba0dcc50187611302321c4c387e880cf0d141a380b500ce10141fd898e816b0d1c56a834506e6258c0848375026e1ffc2318871196612043a286050ad1019e1a38ad5068a0dcc14580b501720414033823503160c3c04683b513421a4433b88710ffd019e05a83470732174c56a834506e613442dd843106a61bcc65080670fd2263c16981f488632b541a28511086a10c43214373868e2b541a2873d02a2062c1b983171056042415d88bf063219dc3028ab50ffd20ae56a83450e7a062c1b98317068e209624a89d30ffd206e26882b3151906460c88474887b0f5433286490c962474302861106c210f460284b5080e352c160803090171cd430a85888ff70ac42c447eb87320a7c2dd47e18fc2316c14a86f28fc30ecc68d8c5a88c3118424e47c9878a142a0ebc1d703fd1eee47c863911f51ee60b488248f6b11ec3da82fd0dfe312416447b58eba1bdc43f43c987920b923d7c04d075614323d3c44f0f811e962b38c3e8f1f20d412984768223068c08841918346064451b478d8c1e1bdc2f18a3684a711ec12982cc8e971d2c2394781889e0222129c1a3146d0936129824d04611b5e32486d68d6f0ca464f45cf83223172013c6b71939006600c8026834b0694013427384e6009a02fc05f004d039e0738026843b08742e7441f883e009a10ac21d042907c60f880268eff369c0134101843a0402070c21d01c11de66648026837b06f4013475195f2009a3a7c21d192d1d0e5f580268e832e1c013473b9672009a39acd71004d1cc652480268e5b2b9c013429b8536009a394c8cf004d1c8e5d880268e433694013471f956e009a0b7c16f004d))) (q (q (ReplayFast.packedGroup 6 0x944186869b06ad0c3660a8043063a0c342a4833b06ba1494169882684a30ab4251884d10c22464128804286e701a4108811906261bd46bb8243055a0acc046804906170c0c07a424384ee066411842118422090c69884b70962003214dc1a70535094615682b30c22182c406884910be356c430885b0d36159c12842f98a7e2182137c18b083d090e1088617182a23c2108cbdf02aa043c121826f0616084417c81f4862b10345c442f9855a0be42c9831c85f3182c30a81c70a6e1492108c30b04de2f7c10886110c2a090c2ad860b062a071c4a1844500d20be218ac15506162f7c10886110c2a090c2ad81430c2e35fc18a43578ffa171a18ac55d05660ab4186869b021e0c741ab831510b50d5e087831d062a35b218ec79f10250c5631082ad0c22182c1c68cd704e2094448f835d00850c362cf884886172f7c10886110c2a090c2ad841d02a60534305830b0aee055434c8d6a84df2f7c1088243083a054c0a6860b04de010c185c7fd091a1d544e984ca85f30664245426f883a053433684cd17be084430886150486156c0aa82ad0566185c3058c1507da24dc1378d6b0aee1a62137c26f080a164c450426f8cda21cc45087bb0d2e23da121cbdf0422096c3aa8bfc84031bcc18b41bf845a14020bdc0cd05d1057e1558e3f0c6623843c4413d962a0c7c18b813d17c504b614183b8816b090c09684688087010c3f340af845a1a82021c1bf121e02d44318223016a218c021882902f6240c0df890f0e5a010448680b510c606040af82d10fb61d844c0876b0da2095c46d80af11f505ee0df890f016a218c116817b044608041d586a104de013c57584b5095e22ac19688950e76083428e8511074a0e841d186f301ea026411a4223866e088a137c0b510c60e641918729112908f61eb89a31c69072631786768087010c0e4421d9b1e1bca021c1bf121e02d4431821d0732010c111c3430202013a021c1bf121e087418084f10086013c25c8a6b02aa10e43a888b10236235409c8bf714260432021c8db016a218c0df890f043a0a0c0af804300b60a0c1808539150e071c5a1421d816a2a3c43141c996d6240a0d0cb3d0a660724271863114fe286c0d04201845a12e4350415f82be013c18a81bf816a09bc431417b845a199c51e8aea82bf21f40af890f016a218c19c832d068622ac44a82490fcd057e05a834710c502d65b588db016a22ac3f382fd072902d605a890282831c8421e40b58fce0e6405a831d121e050434c872c8283174c1f9887d016a33b43b08981173224745128b3708f6013c3348111146e0c9c5758475112a083434483cd008d02d619f890f17320cf402740858ad605fc3b587610da226046f88bc30aca2e142fc81be80cf0e64180896b1019013e02780670fd1013e027830b0fd9019e111880100ce201402787ed010a1e1c05a87ef0e260c3205ac0b51012013c3f68067100a088c4008a030ed61b4404282ef174606c46f88740816b013c3f68085061a088c4008067100a013c3f680850f0e0c2c3f486fb16fe1fba027c2231002019c4028a030ec22604042804f065632dc1a287f1100e08743fc80af0ffd013e02787c4815f118c3ec8e1d02f5013e04280b5100e02bc3f7840d05ee302402781410ffd013e05787ef02be013c04282f70ffe2bec06a823c82bf11d423187fe816b088c02788170fd22004033880514061d842b385f50cb602d2057c067100a013c3f48a030ec226041118801102e1dac368825707f6080440487ff08c60c3c4038a2505f21e8c0af80af0fe10d461d485b2861f159c31c80b48403280c3b586ef009e1fa4111880114ba019c40287f50ec2260440b8b6102be1fc43b98201100e159c6a285f50c7a00941874201810a1a3c1ba415f857e02142c1815f1012191c34781bc82bf019c402804f0fd2280c3b089810446200440b876b0da2095c3af864506c602743ff40af9406013c11188010ec2260440b8085015e19642cd83f1160216cc24982890f5211d2057ca03009e088c4008067100a1d844c08817100e35144db85f4809f019c4028085015e1fc43e2830102be201c1a2828302de0804287873d0d2a062c32988bf062e15a430582bb12c61d14345804f033209640fb420186ee1a520afc0850f8a019c40280af0fe2057c3ff8463040211ca033c06706a20d5c32c87410fda10d43e2406786ae02143e282fd00ce1fb21a8c357068a1fb404283510fe20ab416087c486a30d441abc085100e1a4c1ab86650cce15dc5804357810a201c34986491b3e2c04670430b861602121a8c32f0fda0214199830d8e820bf43e242e38d26199213ccba504120ae46e5894d051208ca111c7f915a21ffa0a5c2af14c9034e1eb89a30619022603f8496810b1f140448801010a1fcc06987f9066e1fb40a5861f04461fa437085e70fdd088e17f83d300b6319c213414b8fe6022440080d3067e201c323814b0aba15ac54f88048297022440080d314061d844c0808509b633cc6b984f509e61fb43f48177079a1f1417f8a62826711943c640d381a61f1409988070fe6280c3b089810ebe1bc40448801010a0dcc2f387e90fde2ed43f8859b12a6011a069c7f302663804156825301122004042861f029605dc069414b82661fcc53b8dfe82671fcc3f6833b0fda04cc3f78807011202145cf859b06ea) (ReplayFast.packedGroup 6 0xd1c3cf45a3874625e2104c20903ca040c18f459f893613322cdc67f146d124e5fb84928b271acc3ec813f144a13322c8c78b0f4e1992241c4830b0704fc266456581fe17a21fbc1030235014602880f482b7134c1fb84ce8233125c264410f821e056a039c10f00e501b6087806c8213043c084404f8232013a08fc11f009d046e08d804e829b0534027414f829e013a032c065009d01a6034804e82af055c027415382a6013a0aac155009d12e625c804e80d701ac02744b7896e013a081c103009d045e08b804e81fb03f402740fb81f6013a08ac115009d03fe07f804e8ab319b434c451b8cda1a52266c66d0999140633685d089cf19b42e640438d16010a269c6810085133e342804289931a0c02144c78d0e010a262c5c3008512f6263804287130e24021438b8716010a1c0c38100850dfe1bf80428967131402144b18992010a255c5c900850dde1bb8042894319e4021437d86fa010a24cc67d0085125e2e08042891b16e4021446b8b7a010a22dc67b00850e1e1c38042883f1a4402143f38d1a010a1c2c68f00850d96314804286431944021430b8c9e010a178c62b00850bb6316804285ab194c021403383aa00ca14dc2f705d905ee004817a852715ec30141f1850607c20d5c52f03550a1615282d484f3064c13c426f877a1dc20afc2f302bd05ce2b58172823b0a2c08e424d8c7219c2121c61f138908f632b892483df19540f741e58572178a0a2c4e305e1012e031804a82670a4c2f9412189ca0fca063c2ad026502ee17b81e4815318bc235409b99e208f203dc20d062d00be25a8742801f003c1cc8d7c801f003c19b8339009e00bc191833b1bde24ec2278415157212cc019c04f0d6a1f3a017c00f0672013c1918337005e026c0198339009e00bc0a9833700ca003c191809b18c219341cc807b001e0cdc1918339009e00bc04d864d06762c0405d409b8136315c24c402f801e0ce40278323066e0e64017809b18ae02a44778b228153003c1918339009e00bc15f83370136315c19d840d1bde1a8444686350ec226044ea893b0b6a15745908465142612841e6808d18c613cc4fa84d909b618a45e3409b8c92113c49d402f801e0ce40278337005e00ce2278ada805f0ce4027802f001e193419b83990066040c07d808d06ca01ee02185b5080d00ce19c804f005e003c326833700f60cec18f8719031602340658b010c0e307a007c339009e0cec19b8399174e26f401780c7001e21ec019809b0152048458085f6824301ec07f80fb0eea0234034818b048502a603280550932054c14281190152040c2148b9c806700bc1a9835d13ae343c02189d101f601ac1b283190a362f7c0468121009200ca04dc2bf19ae0cec0a2890b04e2031c1cc8ba70672013c4de802f066e1034126809b173a01ac0908143123d093619d8339018e022a0a2c0c7137a0e645d38339009e0cec19b82bf160200bc04d84990bee2e7407d806b04de0232019c4290ab210b4019400f809e01ec007877501162ef424c845a818f0e645d38339009e26f4017833b066e01ec3df88c7081a0afc209841d041a17a436f859101f60d4c3ba80690486335c20f890b04e20934047830b10f6123402186350ebe1dac3b389450ef61c24361829b073624040638425028a16b43828c3686170e6419b8339009e2e9c03d833b082610742c8877500d208344de802f0bd203ec121824d02a6012416882bf07320c2a126c2bf0672013c19b8399174e01ec19d8413083a16443ba820d137a00bc2f480fb00d2090c66b841f121609c436f83530caa1034046845b049a00a4181891f028603d2173cbf3068200bc02740a585de0aac69580a505cd085e2658ded010e085c19043838826257201bc03700721d243ca40bb805e125a007c0cd01760e0c1c28bdf001d125e1b28499092d0b561aa82d4892f02343fe8c7a86cb062c1b2448d870e1292079c13f01e5122e267877683df08340f7448581e21bc46624445888a0cf421ec43d009d111619f89008887110c30b847515ca110e16087de887b27544794439835e08c4619823884a7185c129443588e62ff41294427962a03b2211c121009d105e17e87e08817026407543fb89ce06544cf43f58cea252c1e4402785fa009a1f9c44b0e690fc614b855a85d3033c17443db8966013a0c8c5cf03210ea61598d96874712c4027412f8c12184c322812e805718c401f802b0e7a05640e782a10c2a185c29685291afe16fc2a4402b85ee330407a82a1005629821cac2f7131203ba1bac09d10a5087608784bc813b1f5c04e881906020d141978885068e013c0aa821d087102761a2837510da0a7c3eb871d0ebe1bc431c839506a628ac04e88d0872b0cbc4428347009e055403d802f0dd61c9436f8d1114b229021bac375065e22121bac7d7137e23421b9c75f06af0d8c4fc425190e621b43b684631829079e1ed8484820318bc1f5402f85760ae401783c514c100be0f3802f02020942186c30104fa0eba128c1e7055a185c60a825110a5084643d803b104d00be108830d097220d40178120861b0ab41cc81e705f209461a28617182a2362125c3010c8508de60a889a83cf08dc0d3861703cd08de03482110242046424a8313055a35dc121841f0566185c3058615021e08dc11886f50aba10cc00684930896152c1b9807f0496)) (q (ReplayFast.packedGroup 6 0xc1c34988ff070a062442d87df0ce6208401f887511e60b74446852b069e19bc231837285bb0c1c1c287df0ce6208401f887511e610f434988ff0f6e1934337802f0ebe1d9c361866d05060e642d482dd06a60dac1b4850f08d2056439e855d0316180a339c43d0312216c339832d111919ce183869311fe0e141248875054623cc0fd88d28a9b15342a58a1c84130ae4104467186ee1322183c18910b6088c183844f082a303c6a5465d836e1bb2183c3070cb919be582866d869e234a32ec64b1a9612d4331860f08e20f44469464b8c9633ba32dc7ad1c75110e30b82af1a3d06260c484431145194e15781ac8ca3107c17e815507660ee41c087ac8c9f168401d846a8c93195c32a8d4a8c8f0ab4203838b09f602340ab83b48c5b0b5426384c905e237b2035c4b700d6108a315c0690e5d11fe48980fb011902961be82ed0149036623f814f02ae13ec06c44a182ae0232222c28f0ba1062622284a10682128432c847b0c561cbc37b8189111918ae12984a105621834194888c8c1b00242b285a308ea2a5c651438b85aa0e2c306440785aa0e2420344a18fbe240423d862d008e2474129802f0c56352c227866511a630543978327111a144424c84a1156a23ca316c901008e24743168643897219a2316c901082a113c6a5862b944a24020a0c3f3028118a608180ff1a961cbc10680690469183607d831a8c0f01940464603846a08cc016806c8827119459840c98e2a1c6c5eb86cd01910c1e324866485c71074209821d060e15dc32482e28bf3115c2f744fd86fa0bb42644307883a104c10e8577060e213420e8413043a15dc3248659008e0fcc332446f88de0f845678cd0802313940c9873500221472098c36508d61744275851280f30bfc02d805307a6026c0788131120213f423a8c15079a137c121817700f1137e1588b2c89130abc158876e847f37e4449418986522402011c6110cd22df42ae844f03b205a427984f9177e365455c84df0312122436a86d30d3e113411f80230bad0c4e034861703320a1c11c823111961014189800d0746047a2f1c2bb05721d6a214c46b0991036e1b284c506160fc4296406380c610cc2148e4d0471021631a81e3010a1d4c06d459f86fa377447c4561852a107c1db451388d6107c26444ef80d2108a203c18b06310c4618882bb01fe0c6a1cdc65d0e790e5e13e873d11aa2362191c40d0c6a1d7c37888d9007e21ec180805b01ea03c40aa80c5065a0d0c3a48893036205bc443851a85bf21ec01f87e48273370c2114047808e04e410dc00f10c104e6023813910a6234c1cc821b05be0e5a18fc4b90ccd0b7e1cc80410612289416f43098cca19ac6078649096a101a10dc3990ba60cdc2ac85f3043612e433786670a2619ac60786490db6105400a421b864600120a1ca250cfd04e611d80470286003c42c864d08c607ec10d82b301ca18cc06a893d128e13bc58b831f0272167a0fdc463182a160c3ec80a90c5e27342b081fa8437003c424835d08c630541cc821b029219341848b050ebe1dac19e82dd0e1200bc1cb839b07aa097c6e084af03ca101c36d85b302ee11d41e685e28437193425c85a3043619a20a1c047028517de007885a8287050c1918859064e17a623184b908e5050e007884a808f011c0a184b9162219a425c839908e6183c232821b8436199a0a1c1430bd20c9c44245f38c9a00bc5c98c0f089e101a29bc5370f46118c5ed881e8bd30cf437b8143018e328a10dc2df0ab1050e0a1839901be0bfc4bf894b04361b6a0a1c143008d109e4e98a070b05050e11d85f30bd228941cc85e7067a0c9425c886508f231bc6e08a970aee156204cc39b02860cf4211811b00de026421345f38bd228942f989d3067a12e22f9c39911e6207c3d9871311ee0b7c19e83250972370444545e9944a0e6423d85e7022210d412986db096a12e423a82b1002a0f341668649089e05dc3328559002a113c19385e3802a0e642f1824311e6223406780cb0a2235842668ce71279178e05481f51115011e30e89010bc6209c31a875f0ec21bc44c088d90fca17a42f985e9064e23e402388928be7168c2f3887b11f2011c2c18cfb112517a619e85a30bce21ec370858311f1011e2318475079a29dc02380a919f9178e2f187968bbb177446c45e385fe1f922eec8f9069e1f9229bc0091b91040629b8c530202241a1e5c00d0ada005c00a83cb0a5914061b284c884b7096c28081d700aa17461c0837f0119173e190830b1a95173627188c889d70d943068321061615b429144558d2603741b2891d08d61324269838106fe0df43d6808d08aa199c332848f0aee00342b68015002e1584291852d0a6e074222ac58708aa17ba0b6c4eb02d9172e1d883b50e7a0c1206ec5cb0d26303c2e684b501ba19942bb8aa30b071acc2c187d881bb1a4c2e585cd096a303c45b85350c1a18143268649180a352c2b68015001a005c294852304b2173c0e882910eae1acc1a780dc8b9f1a4c10280308b9b303c6908667152e1c322e5c693181e172c2c385771481172e34986650cd619242e4c4b51481117659984b5095e2e2c22e86648b4b12bc52040a7845a16942c0852f135616dc05345c78522170e1808155077117060278239181604322dec5351c4916e625f80c513d116d603284228b5b27ac33245a79152) (q (ReplayFast.packedGroup 6 0x12a082c049020a01ea0e1c96518fe0b32082c1d90fa204140cb896b0596327462a8125855e08dc3ae4105915221341a38105109a1f445d3897102d20b5409284b707462cbc28c8405091a068e11a855b00ca18541c5412582ca0c4c3de4105915207643e885b50c6a04143b0404b86d2130430b8a3707160f6402541058ee626042b381c309810126092881300921964082833d07210416092881300f61f1c024891d048e003c4068d4d101e094c676876113020c9c0828810831f01a46c84149805e19946078468824b068c0a4833d0092063c03d8149123a049425c866713a60fcc47b412582fe19642b58d5306ca1c2c09285e7001504960928d2e831f068c0a4833d031d06461b28428831f01ec0a481a30092247425c818f071a0fcc333418f82fe15ac3858d5313a6272404241498346012448e807b031e050410081490fc6179c129887919da1d844c08327112204161568104829301240d1818f040205240c8842b064e1f3a0c8c2ed001505260a4891d005e01ec23d85e704a609ec33484af04ca0644088847508360f3415882cd02ee090c1b28ab0832309c44368621123e0d4c1aa88850a22064213dc44f04f6198421a427b88f600bc6078264840312e421a418f8092068c48e807b04f6063c1c683d507e6186c325866306b612d41718b30831f052448e833904e20a14639802f0cd212bc0f28b3110a608041068315123e0d4c288818f073d0a1619c8415089e2cc4257833913a6216213dc91d00f612e401786670cd20fcc2ae844f071a09c425c89d3139218d43b587610ece1b444c086c30bb2168413d81810b462cc213dcd5303b613e41b281b1079a284c1e54265801a00541e441c18cca199c1ed8b3683471f440d181c1047e1754024807b0f3a219c3898b71123a28942d6423f868621320e0c1a30fa201240e080490282229c03d85e710ce33b43b08981123a11ec1298475079a09942ae86690f8209ec0bb823f059909ee03d8ced0ec226043b586d104ae13dc1b284c509d213642ad80db05620a5c1e38525182a1522132c3cd09e6136411fc2b1046e0f120e0c07b109a0704433823f0aba247433487c104020d6a11fc181081a2474017835b0c6a08041598761165e260423284d909e9070642681c10aba0604206891d0b2219a45b887c106b618d43b587610da2260412b81df898a07ba0e0c84d0302354c1b2889b1142118c60a818106b6354c14e80a90eb9068e0f5804882cb077c16e404982ca012441381a3068206ee19f832904a62044156860d1bd1068e0b2804919ad022e408881906d2022c30b82bb182a1caa045c1df1aca0e2a024c16500921f9410d81bb00f621ec67687611302022c193833d11260b5415680c7020b29dc26c817712a613da045c07b10f633b43b089810ed61b443df810504ca05fc3708713064a076c1b2890b112606c432782ad0116184c1fb81a281170b541b283ef09b2022c61c84f68347184c23181c0820b21ec676875f0de2188421a825303aa2c0418581a3047e224c041828506ca131427481b10c32149429684df182a15241f5857f15360414258827a8347094c156860d032101260b280490c520aac315833f068211ec16681a30ede10f416a838701fe2c7a315c0490bce18a60248165067e18a41a0833f04a60ca44328ced0ec226043158c49182a2212315c47b04a601ec166871702ee1e6c44284750b460f341e8801509ee0c2c26c4629855a031c0c883410c1906460c88a7680930594024854b00f6003c31583410c52309a315c17f11d62802314c2b3070e0b540ef8201063601ac0818b3080930c0c61380490a97003c3e5404985ce0d0419f81df067e0da41c58065009e03fc07a8049001e1d6a0b2c31d11521f440b2854b0bab0aac1798d888a970d1c4264165902601ec256886719da0d1c19a8761109a21fc2ea82d5055a031c5fd816509b3136426d83650c3105962568ced0ec217541a3884d066a21fc53b898102c9077e0a9838a8127024c0ef45018b4e204a255c4ab0a01074e3328d3f0a96111a05dc0d10176074c15a8cfe8c4b0d9418584c50991181e1ad884a8c070ddc32340d985ee03622fbc5990c49010e2d0804287170e2c203808c8b9f065c36045b58c42072a2a2c96b059d11a62278b64887b0ca43e7442b855a18921fbc5350a490e261a38848822f045c046436985aa08221acc2d5041203fc3ad42dd8716101c303842282330b541c481188313107c29a85bd085604c203dc18910b60b7448083470312216c16e8901068a01ea183cd8f0ba108ae2e884c880f7062442d800f00f508061c384a480f70d64451843d00f60c1c16e851b114601ac10083a307ed08061458d4b0caa083420281e5046a18a4032820080f7228c21e83590fbe228c2a2822b060201ac43a882106d2192403d4369860e23cc451818910b60d4c1b482d30746160c4694307914610f4183411785aa15a40c58407062e0aec08b8115106a31741184307860e0d661ac888c860f228c03585cf06ee15a418383a30a22352c397820d00d20c5c18c80fb0c2e13ec68f8230887b05543ef407b9146055421e83b5074612dc27d8d4b01f601ea1acc2dd120206241ac443d8ad20554183437387660e0427d43698b6a1bca183c11b084603fc31542dd85ba228c0c485f685bb062442d843d0686) (ReplayFast.packedGroup 6 0x54e0a988d882bf0b54338415388d6107c29a81890f5a0a541c08153026104d60af810f0269057e00d8155021e0d143a7882711260c041bb8397075d054e5f08190821f0d0c07cc10f0035021638580848177107c05d40f3923a0e141b2805b1072174425584cf0e7a03cc046408780f6021c0a980f902fe23ac3f24141876205041dc4153803601ec1c2891d0cca157430f80f9135235ca07cc01b01f2021c114414182ae174207cc08701f2097209ac3450fc9046620f837705aa03c41da860b0d7e055c18c862d08fe083c25340f9810e088c3e540f1883e0b541bb8119076a133c09a84a081130e642a240878112021c00d82fd05820b3c30b87a2817707041d88d1b07650226043808910a60d1446c408980f6021c044870710a50226043808910a60d0c0ec801b070a01ec0aa814106fa0bdc1d940898036021c044834310a502260248818810f01ec043856b02a603c4044882701f2006c17e83331909022607c80870ba6006c17e8385123a074c04489610455021e07c80f1003601ec0ce821f02fe08dc04383491215021e30f841f082e075c11f82ed06fa057c05d81ff0992131c0438321099508fe198886483af107c32781530aba15cc0eb84c711f20bc425984b109921eb418585ef08a22e7211bc2fd070a247433380a5046e21e448e83851a16123c0e083b30762131c0a8824e846f0e1448e86650aba0bf4523825f076202242e8421f81e203e40ce801b0f72107c20b8331102107061c0865b0ba1067600d82fd02aa0b3c16080510ca503e6078807b033a070407c421b883e08120ffc4970175070600d834310be070409941d7870217443d685f883830e1422e40bb85ee0df4176873d0ac202ec04640f981e201ec07c819d8ad61c1c406815382fe354a07cc01b02aa03c403d80f910be05041be82f702a60d144854153870a0eca0a0c141021f0e1448e831e81f3006c0788155083e043c176837d05ee03e2087c01b00f6043c0a0880d0f0a21820a0c4db030a1fac1758345104e23e40db82f108c6157c36e8737144e087c5a7410f8036107c111845c81f30edc3d68281017503c600d809901f2043c0a0805b06020d2447c80f118aa033c4358c1505c9050600d8301070a2474332866710d610cc21f894b0836111a087c07b03b203e43dc870700360264087813386922182087c07b03b203e43dc8707021e05dc42c891d0036016c18082f108c6305409981f915ae39443ad413385e224741c2828f071e17440a0410f80f6076407c8e150f7103e600d805b060200fc148841f0a8203e41d840998602012e0aa88d4809305541808385076611142e1401b8132226c04c801b009201ec02587d1007a0d3c450403d8fa21c1c426805b12da03c462a8475182a2284067803d00a70abc1e2404b81321f44024810f02d2012c00d80530096012404c810f02d20fcc0ec896b00b605a41e98a2518ce27ac099410f8132012c11f801a80a7016c17f854107a6014c633876307fe09fc087821d03fe01fc22b83930b3a075c29041418962133a099c133021d03e64f881d68133012c19e801a809702643e880990096012407c84b912ca38843eb413b87b6306207cc09900360cdc3e54099813207ac025409980961964024809905fe2594167894b033a307a04cc04b003601240ec84b913a627240a087b9066e09ac31a80e50ed61c24192884b10a6290c23c874b07a204ec04c835301f1050602584b9123a0fcc33185870aee042c09d83e312f2003209dc5a3152d0176231805d087611d2025c01b009604ec19f87e482771f44025c01b0092012c19b883b05f1012e45483450f26213200dc04900f6012c48e8153003605a40a083f30276186c1938606827705a41f9891d0381006e0a98049003604ec10d85990f99086e2a5813b8b9e08dc313410b942620d471784768037054c00d804b009201ec193813b0216152a09dc00f19da0c9c3b08981123a00bc2e7884b0276136c123821b166219a4232834c848f173c48e841d089e08340f2866510a605741788463182a178c20d839f09322ad209dc91d005e003c193813b0436274c0ae421b895e059600b8264827704142e786068037012c0a9891d0cb2012403d801b09b605946768761130212e40078669185e04ea0b2c07b09b6012c168891d009212e4334855d19da1d844c0816509e6182461c40238576159200dc04b05a2054c2e9891d0cb2012403d8365097200bc67687610ece260436181650a96003c0cb85f702760ac415783cd078a006c0114165923a12e4334844f005e173c08f8a250579047e08f8165001a1ef207ec0fd0235047e0818165023e01a44e641538fa2054c0248793109a228410d824704e30cb443f424780f60124231804b048e066460a847308ea124c3e04247923a118c4e98475144a1f041e681e504861d740bb80cb04ee16ca10dc7d1040322841a7889a82a707ac025414d82a605340464105889e077a025c1050092012c3f285cf0435012e082804900f60804025423781ca0baa0d1c8ad069e22e2025c24702d20d04025855d0b9e003c0d1404b801e08dc007804a83470a1c194884b04e20b5425b83a31662123410681a284e3212c0b283130bc50806082804900f60804123c00f046f15443e54201801e159c025c3410b9e189c429832919da212c3b089810ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x1bc4016839902aa012c3c8884f1092038442f8567170a18f404581770306042425184a901f201a408d80f706b2212c31f82a506be26dc3b08981170a1d7c37c84f3177e17fc26e8703093a1ae43a386c70dce1044061820304c6049c05941098c6a1d843b98567109e1e444c0865f0f4a18fc1e6884b06960da437e86a301561d6c0c78852811718d43b085671302022c4db8d4481f3128c21140e18096006c0aa802d0516107c1da85d100ca2684429404b80f6016c042801b05ee0c5431a87610ee626043b586ef0302012c2b38d450bea2d8445e84f50c7a12a4300849d05861c4401283ce809701ec02d808500360bdc18a8635065e055401683990b760074025841f112201ac03081df023e02b61d18b8c809701ec042805b00360bdc18a8635005a0e642dd801d03021dac37787eb05860cbc3af86f1006e05543b08981015a012c6ca84f90116009425180f9023a2aea025c085005a006c0ec855d00960ed414588d6809700b400d83770ba20dfc1ce804b00ca107421b40ad86ca055404a889105aa0ddc0af84cf09560ed418884fb030e04fc659408b8ee612ea042c05b010a022c056805b0cb200b400d807b068e203414180bb01c2181c1bb850f0e7a0544203818b0bc60aec18b81990212165411940e1866a016a045c05b010a006c04580ad868e1f2a045c34700cd021602d802d003602b4042841f01161f2c3e3828301820cbc3e740c186ee03841d7408b82260cbc04581550181044e0aa880d0183143c46a85d100d611640328070815b016c00d802d00f602b43e587c7081a0a0c17a86350ec226043b9832f0f9e03043dc8567017d03c618d8319020603c205fc0bf0fb903c61068ab881c30ddc0a78157022d03061bb841f01e21af43058157071502b602d802d003601ec1808067081a18d43b089810ee602b4457881f017f118c26040b98c16057a056c155083e0a2c1da8377065e2042042c0a902820a0c3e3405b805a016c042801b04e61f92054c14102aa0dca042c91d00360e140168d3f0dae303c0b2405b805a006c03d80b9015a016c0ec88610fca021420f835b12160b541bb8569015221ec17682f7017b0d9c40d40a98302103431a876113021dac368825711b223e423180a9182a1dd2042c7e510c2021443d82f702de0d6a042c7e510c203041b28181081a231c46c8095121618d41ad86e90ed61da43b382d506ee044c05f80bd0da21ccc361808481830b440ec82110b4223e4178815f06b5016e00d802d01721f940608861104e1f941808177007e21ec14188d9081a016c0fb81b10c6a12143af40c18172218400d8827060202b403d840d005a18d43b08981065a181c1bb850f11b21cf407984071332185c4a940ad81721f94016801b01722184206815501c2209c31a876b0da202b443d837d051902b605c801b005a218403d80ad0182236207ec36509d2131429240f98faa1a9c3fb40c181c2209c20686350ed61b443b089810302107c48582570ebe1bc40aa806b0bda06c447c83650fb20fa422d84b30a5a13a45ce40ad80f602e4430801b005a0384413818102aa103446387bf01b221ec07c86350dd21d7c3b086f1130203f41a985d10faa1fdc03281b3015a108c06081d5004a354402540fd82aa01ac31283b516022e7407e84fa81f3036443d840d003a18d2070c15506020c1c28740b9805a006c1c2891d01ce00b400d83850dae303c48e802f002a005c00683bb166210343328b370aba199c25181bd00f602e40708d37029218d40c0835b0ed61da43b386e91aa60ddc36887330d8602fc05e8365010b12ac39e808481d7123c0ad40e186020e14096852702b2174204ac46b05160622043c2830b85021626484cf076a168425f825f09f6025461d81230d49012e016801b06ee0e042e884fb00ca1702016c07b0096021c0c88087009601ec042801b0e16038443d859f0fc900a617e8155059234e416782af035a00a401680eb0846013c24a8a34810f021c46b80870fc6021407c804b03b20d240ce4087810a021c00d815303821f5a0e8c399014a16ea0e0c01b010a03e41a4865082a7107c23581890f5a0a041c084c7027e1b142588b070fb903e602581d9010a021c1b2801b01f2242c1c2891d0cca199c60781d31616029426484d307020dfc2658463052605b40e840f9810e006c22a81528097012c3e3801b010a012c1cc896b004f009c1648443059d012e070804b010e03e43eb85390fba1f641f48463096611cc555821c81f3006c043808505f603e462a88d102671e8c6c3820701ea0e3c16d873c81f30bec079c53911aa1cf413e839a8097006c0428229003602141cc85450a6e021400d82fb00950386042808706ca006c1c2891d0cca199c22a843301c202940e984470992134c1c0837f155a2b640f982af083610fc0e88292810b03e4042807b010e006c0798133070a247422a885f0ad6078c3a98bcf0b4213f4385884881e703e404280f30265043e01f87ca81e70214043801b0f96203403380f310a503e6042808706ca006c03d80f910c2043c3a7884b05aa0ddc289885f032305fc0f185f50ea61354727410f810a03e4430810f003504d646a8852821f1f2c406815500ce0ccc42582d506ee0c341d7828f08fe092c2f140858686043c03d8087003604d41a2840d032202144854191868a) (ReplayFast.packedGroup 6 0x22c43582fb01ee252c21f875681ef0bec07b8177058e182c0e240f781ba18bc0e240a5811600f43cc80f7011600f43cc82fd0032011c435843f0e4a1d5c0e480dd02ee038450f403d8032011c02e807b1136204c45080df007a0d3a045c05d003201ec04586af014a2184429859310b1035e03d805d0df60062052c07b00ba0064134861d0ad6078c31a87530ed61d8413680d70da226042268a750d6205ca045c0a500ba01ec2b5808b01f2214c46c881910da06146a9803f04e903e604580a501f22034087884881f3017400c861d00f615ac0c28d5301f2042413a882711da23e2084c87b020f164c43940f985360baa045c08b10a6088c46c408b80320294023805d00f6022c3c8884f10c221642c981b90e39038600c805d0b52174c30e807b0ad619141b1821316b606c412f81f881bb017470a807a81170064168805d00f615ac0c28d530656088c41388f911260c8c04540bd92da03ca052c019008e02944264061943a15345b6825909cd017602e87e300ba05a405e833f114e0184014c349005102f602e87e300ba006402388a700c205a417e802680bb01741a480bc817f03541ca40bd80c202fc07080a101f2028417e8019017a037467688f90ebe118c4e98475140a0d5c3d18bc481431f9402c80a081f3018407c887b01f70aac16040f98d26303c10282c10c22342a05ec019008e01ec05e8c71004e1f1a05ec17f036e33b4121875f0ed6248c3688b3f017a289a07bc2fd103e059c16040f18106224a070c0bf00c2006402388a901be18dc06080c3018b01ec00c8ced11421d7c3b0846313a618bc4c08475079a28144ec835710fd030e2ea8866818301ec4508955048502fe0308019008e076463880c30032011c030879301bd02ce1f480b280bb0184060807b00ba15cc00c861d018a00a431a876113021dcc05f40c585f6030e53e818d18aa252c68f40c180ba018400c80df0cb2030419f831c81830bfc4b28c551296347c16740b38ef61bc41b187ab13ee04bc2dc405d80ba02cc3f2869300b2199c69f813b0cc902ce030805d016603040ec802881830bf41678155104e23e43a680cf01dd02ce34985c7005102561f48abe80c301841a480950f9601ec04a8019008e213442f886108aa02cc424803f101a05fc12183cd14f22162059c07b012a0064023884d10be218422a861d0c6a1dac368875f124602cc406817f036e2cfc5138243017b07741f3826700423402059c0950032216403d8047109a217c43084550c3a18d43af877b0de2136c0ec83fd0c8a27dc1528a850f5603143ac81b1097e117c4438870812b0d0c030c061012a1f2a056c7b101dd025603080950a7e006403d85730c3a02b40bf863512321d84251898112f902b60aa880d00ce04d204ac06110be00640238861109a0226349845c80c30d1403080ad0fc602b40428089012a0062056c0ad0446242a056c0a502aa022400c80dd015323e446c80258b0600943ec40a58032011c11188a88113022411187e4811301ec00c861d0c6a0cac023801d011216ec0528225112102960528893137e23e2052c6930409022603d80190c3a18d43b089811826157402388a71152010418440618112018400c87b9010a025606e87e48117118c31783e90b06041c4b9408980f601843dc8185010a354c2ae87e50d2612e4335408581be0062030c05d00320e44111832280bb006402381eb1151016e1da831b01f61eb2016c4b707be1e3a012c3a30936046a00dc2f1064212cc2674019803600b4012807b00b6017403080190fae1f7417880890fc6044424484ad0109022620f8095014a1f34327808302be1f3a00cc2fd0176006437f82fd095a17d419a817718920b1a031c6ff07e9017602e802d004a01ec02d80630fae10d408884a30912021616681770be9018e00d802d004a01ec02d82fd059e05dc2fa84a308690176016802500c2006c00c841f0ca2180c02e87ce803300643f1405d883e19440e887dd0fae193c041805c80c300b4012801b00970e64638804307f21f1a021cd930111009602d802d003601ec042804b004a1f2c031885f00c2076419a884b05aa0ddc02182ed0179010e19a884b05aa12b42fa81830ace213c3c88659062a212431a875f0ec21d9c37889810ee61b0c31e863b0f4a010c32f406380c2107c0b783350c0d01860308155094603e403285d102360ebc27d813701dd0186030885f02aa0e642fa8177030605e408489c9185a0c52012c3470302103431a832f0ec2260401287cf00c21f8c2fa8d4509460f34060883505120e2a030c41f05160502012c181081a18d43b586ef065e1d843b9898100c2159c2fa8d4516c218f427a84a90c020b0c012826e80c302a420f8155073222441bb84d1075e16ec030811d003a01ac0ef80ac8097021402d81d9005a006c02587cb060a0d1c1be832f0f9e0b541b482b314460e2c07880ff051201940ab840f00c6108a025c08500f6016c32c802d00360bdc18a86350ebe1d843b386f113021dcc361804b095a0e2419a863b0c0e0b541bb83470f22213c045885f0ace17d43d2863d0cbe060c021c5fd01660d941e6826f08f21084226821d0bae123c02140b3836e28ac16c81290882256a045c37705aa076420f828b0c9e172c264860b080d012e03d805b010a006c17b83150c6a1d843b989810ebe)) (q (ReplayFast.packedGroup 6 0x12dc1d18b4d0652219415686f70aca0292018c923003201ec1ae8b3f17ca1b2a012c003001201ec2b3801f00322a6430e87b9004a18d43af89230ef6003c18e807b0ae2158c2ae80190c3a009c44d82450b4219045f28caa804b006400180df001201ec2b387b90aba007c54c861d004e009401085cf050e2c14424875f06ba1dec12685a10bd6150442940218006002403d85670aba009c18e884d12e2065c0e180690471007e00c80030012187401380210f3e18d43af877b003e246419d84a3086a21241ae848a803f000c010879f00120ca4013800f003e21244328253055a1bdc30680a4803f01ec2b885630ace006430e86350ed61b443af877b0de21d841ae8ca5049a10945e085b1093a03a40da82410552007c15340218006006406f80210062003c1004031801e204a010c00300120084012c003102606ec4064021804e173c04588528013006402388a88007002400180a90fa5000e00483bd00f6231c0018b7f109e00c401088150302090a010c009000600fc3e94003803218e4004800190d2006430e807b0812100c1e183bd000600043d083c119da1d7c3b087591102260414f872717f6213a009c1a30fa5002e1d18b208013002c00480a905c1002600581010016009c00c80d902aa0bdc01f84d10a362dfc14583af06f220741bd80650846013c1d1810d0012004c21c400b8016009c00c80210cb2009402c87cd097200bc27686690fc6113c1518ab9009600cc29587ca804b02a4010c0190016188c03d84db004e0e6401287830fca008402587c70f960a0c31a8039065e1d843f187cf130200d407f814f02ae0234379818b062e04542bc4035850610742028655041a01741198235033201943b782bb1299008600c80250f9a002c3f2807b0f06188c013810319da06dc04187cb0ebe1dac3e786f112461b4437b8a7708f62cfc0bb876f0486077405583e700420322012c00b0032188c0138155006a012c0438099004a0a7c41386350602143c3af8353123603ba04cc155101a019c42c84631b0e03d2043c0270732021c00c4025803218e403d802702aa188c26d8399053e18d43af86f10eb200dc19780390f72009409c8155013200f44084025804e0a2c03d80190c6a1d843b9875f0ef61bc40aa806b09460e8c48c863b0aba15c4012850f06a60b5c21280b108c100960138811004a2d9201ac00b004e01ec01a887b04e633b400e8860806b002c03d80270732040c06e8ced01061d7c4918b3f07ca00d4061c2fd12961ed201ac155004e006442c884b08c600f401a8605188a214c1ec80c282070064311839900f6060431a8d53003a159c2dd4025841a0174119857d00d206ba005c0250c6200c4054800a8063009401881018fca009c5bf87cb065e1f3c1b884a501fe053c0ab84fb011a121c0c5860f0cae138455c4031804e006406c815505ee00fc40d8b7f0a360a2c1d78379103a0dec0328423009e0e8c51a810d1596302c28f4025804e006403d80250cb212e40548059005e19a422787dd157218bc0188032815312e40138155084613bc0548bf7142611dc307859a815312e41d681430e95009605481010f8e1f7401287d681ff03fc03581030235009600c80250b0614e40a781570746272c0f68b6c820302a408040878b76021c4074101804e012c0878101072223e404c83010211043e406806710b20264084c46302650406080881f01322342080c02702aa01ac00c84630c5e009409c84a3074600d4197856d020e1ee40fa85b71022040418081c71805041e00c86ad00f5021e04385d30a3502a605487dd08c611cc00c83a30b061f5a081c103157103fe25b83a3157102a600c81550152055403d8399003203fc2dd88730ace009448c84a3027103fe0aa8027003203fc0318853004a216207fc02702aa01ac00c8ced057e03fc1ba802511ee2ea40fa803d07462a8a07fc07b0ec20c3c00c40c384121d6c2f180ff1226019406140f9804e01ec30386ff0cea1e643cd40bd901a02f442940f7803201ec3e687cb154a071431787dc81bb212417e8b748187055c02740b590b226fc303406385fa018a052cc290ed9017632a81e4807b2c44104842308f2046c03480ff078900e603d80190c3a18d43b386c30ebe1dec49185670c72009c26d85a90aea02d45b14035892200a6241847c804f01ec02e8019004e1abc70f8027006a00f401c81d9067e00a4061403d80ba00e4013833f00f600641a2884d0f221f2c199884b0df621244df8858804f029401382290079029601382550071009e01e80dd05fa009c02e85d3003200e405286590a360884199888481bb00f401c80dd01c30d1440640dd803200e41ba80a586920262045c34f10b100f601e8039067e204a01ec01901be00e41a2853f067e1e4a01cc08b00ba006403d803d0d5e029401c80d791b2109c47c403980f6017400c86af007209d401a807b00ba0064357810710d900e63cc80fb006a094415782c0806b01741348ced01ae1dac01a803902c1029601e807b00ba006435780471136109c450403d8032011c052803d11520b7c413403d814a022c01e80dd16fe203a06ec86b01ba1f7443580dd038a18cc3e640dd807e1e6421f876c814b00f4052882711b21f9404582fb003201742e9851b057e011c05e822101ba224c0bb80e0814b02943e380a5007a) (ReplayFast.packedGroup 6 0x3a6297800081cf2fe400040d98d52000206ac5fb000103262618000800f001c00040c78d920002062c9c10001030e4f38000818304ac00040bd8b1e000205acd7f000102ce1ee80008163150c00040ab91be0002054cb59000102965a880008143286c00040998896000204bc57b0001024e2858000811713fc000408983520002043c1950001021629d800080ff10bc000407b8b1a000203bc505000101a6281800080cf0f8400040638a0e0002030c50900010176286800080b3139400040538b0a0002025c53d0001011e2c0800080870f5c000403190c200c4426833f000a00c44308001109a18c42718329109600e43bf876510a500c600280310f9500e623283a8800b0014430802d11b100d600084e30a1a036c1ee402d8bca0002002c005002600b401a8033067e0d2418e40338002138c2998a1b05fe067c03b80330a1500d60008013000a00b40d28035007200f61a0889a80730c74194800a806b000402684e30a66286c17f86e500ee00ce02982ca805b1f4419f87d1004210f2009c0050026009e0f48000804b000427185331436067c03b886b0f91004e3ee802500261f5a012c001033e208c3eb40218b160002002c7cb000a0be40104005804200140008365062a138c012880d0012217c13486350ed61d9c42986d10d86208c298855302ee168454e400580420d2442c800510a50096000809b10a50086010885300020d943b2844b0efe0c842b7402190b2214c00fc00109c61d94298859700c10076000836509c614bc235838309d6148c0f9861907d6119c5dc4019800214bc68b4013800214c41fd89a4801700042c4858b0ff607f43cd81211a6200b400540098002138c297838306ca11ac20f813109d6149429184d300fe0a542de899307d612cc46640058002160c1d18260800713c4000c001004e01ec0028003077a225c0048b7f109e1f4c01f881503020d6c121881a80130014001889707860ef41df80190c3a01ec01388690fa6018c427829f0026205400486350ebe248c440895718622f54461401399da060453d4009800a004c0014005803200041a080468007000c03d8001000a00742ea884d003e00041a38008803f00941ad401d800a000c03d8001004e007400f824906b5007e00e801f00020d1c47c401f800201ec4df835a803b009c07d82f70032000400f80210492022407c885f0c8a007442c801900f6118c31980d517ba12041f284bf186225245b14031817e216200fc0fb00f6000419a80b4803b03ec5004005803e001400e88a9004a00e443f4025804e00cc00c401d868e0002002c01f05d6000400f80050032187403d86350ebe0d1c013835b03b20afc001801d0e7e00c4512802f03ca00944688aa3089e1b5c0f7820d0b8a04f439e8cb301de06bc1a84025944a009c231802508ea1e8c2498a40806323e446c8025857e00c2002c01f05d6000c00f80250032187403d8001004e00d431a875f0de200dc01c80050e4606e43dc40358032000c00f82bf0c3a18d43af8035103e00c440c4039865a000201ac0030032187431a875f006a0c0407988d0806b0c0415f8463006204ca012c01900020d1c1918826803f000c00c8027003e213443388a108c6274c23a842d004a00d45ca85910ab203140418c59018100d64e9846308ea10b400080270012087419a849510fe0ab452987b4804b2134013881312d6065c64e81250595007e00180190c3a009c00f80250c6a1d7c3788923006a00e437f82c1018633ec5d74039803201ec4248089154a217a01ac02700c6006430e86350ebe212442c88530063006430e800100f607ec0598606804b009c00f80030032187403d806700861e444248089101a217c31a815d0372118c1a78132803f000c00c861d0002009c03d8031095a018c42988590f22212400f8635066a24643af876b0ed2181c2b1857112461b443998025167e35a40db8be507ce16bc365871b06d61aac0a384d7012e024a00fc027000212b4083806310be0a2c42c846310a601ec03380bd101a007c63c403184e62182012c1fb0031000e0018025006100ce39185590be5009617080248063000c00c861d004e01ec01280590f9a1e0c07380410fba1f8c31a87d70b2600740dc402580020d1c3f24003810a000c5bf87ca8043009c43082ef1b8a2e0a001c01901be000c32c80190c3a008431a875f124603dc05087e2804308a43e540038fca000403d802700060cd43e587cf018e0ab4166801f82ee254c12140038fba1f5c21380188003000c00f88970002003c42740018006008400c801f112e011c31c85e70001007e0018027003200940018009003e0cec01940218006021200fc0210006002400f8019004e00d401889190652128c2f3884b162200f4243814c8063007c01880358006009c18e859910990086010800f0067007c001879f05a200640e580de8043000c004801f0032187403d8021006a136c31a875f01be248c3bd85e705ce216431980d517ba00cc1f2835314e6145a01ac0030032007c06f85e7140100ce00c877710b212fc2318ab2806308ec00c401f8006009c00c801f004b196425c80470f16156402084351099007e012807b003e136c00180090032187431a89191316310c3b0402580f6007c00180090032187401385630ae200943cf86350ebe003c0188849086a))) (q (q (ReplayFast.packedGroup 6 0x48c0818463016a000456c814b05c9000601180050206000c1b2801d0012118c05a812303e60044000800d002a12d415e8097098a156c00b80db02e20c0c17483c6802f040c08381010429005661180a90165003615c82bb0e490026011809b002d000e0068003001a00040048004801b001409181030c5e118c0f980b5001a2b6415782e4801b0014213800d000100460028011070a0d940118015004a006c01682c105fa0abc1f582cf02b6035200dc00500220d9400a802500520e14091810300620fac00d807b012e0af423284af08e2022c294816d01a900c60008005008603e407b810d022e284c2004029870a048c0af85f1181e34fc5514025800a0e141b284550002048c0118103004a026c08380a1010201241f580ff0a5201cc291845904b201c426285d1011a0af425e84ce802b0014008838506ca048c0118027002a006c03d8097057a007625789d28037001400cc1230cc9005e08180f9012a03da00ac011002a0014081812308c60e141b2801d02d6057c2f88d3f01e6290200ac02308c602d40028027070a0d9422a80010246026c0838081009203fc22c807300e2174400d86250579004600280010046004401380088023109c00280010046009c006c22310a500261118858800300140048087000202c419c8012800300140a380090c62048c0118103017e02bc25784b5000201740088aa280130014004800d0206017c00981470256214c19c8270802712e4057400d800a051c095800d0246041409d802f0b4900360048103000a017c0a3812b10a600342ac8144801b01040534009800a00240a38093025600341968884801b02bc25a84af028e048c0a280670206050c0118165146e00343ab80cb0a22005427d86f307420e941068235027a102a006c1030c5e2d5401440098206017c0a3812b10a50016006800500120d1404c4009800a0afc0068031001200641b2802302060acc01c838705aa004c0f9869b0c4a133c265821701a22842006c009000a00c400c8ba706ca040c159803905aa186400b8121028601fc00640318012008c05f88f9006200240028023103602fc5d44009807a0024067401385aa0d94081846b01d2004c00e80768027040c2918023013602845a280d707d5002601e8019002621ec002800900fa0266195889280fb0014310890b0c6a1dac36882d50bba209c37681b111b20d9409580f901fa04fa009c03d068a004a004c02300120c0405d403d80fa006401e88d8803b119411e801d016a106203ec005003202645d3809906ca01f4007850080fb040c08380a102a204dc36c807d047a0f1204cc03d065e0d1c442802302aa01ac01e810306d202640a181df146e168c05984748133026408f83a31481035e6e781f281ab040c2948bcb0a4500f607c80f7007a119409c40cf8892001203bc10301d205e403b40cd81ca008a060c04d044d02c60918631044602bc0a384af0f82000400880c0813f01ec04b8df2802f119451b80b1039a050410580168127048c3214075824605740bf846700ea039c08440878206017c091808701620ad40e681410416104c5bc40878206051c0a1805f0c6228dc3ad82b7025901de08d84010239019e1c2814480bf051c0a1815702c211ec1e2404b809605a201ec153028205441b28103157e0f1c06c806301660c2c26283f101f9008e3ee81250fad007e02e847510a2026471b401981ae001400c8449000a008c0a88347003d008e07b803d000a040c2d1807d020e007e007831c8033035c002801900ce0d141a381550282054c03585a3065e007c551888b00461d5a00fc153028228dc0a8862f003e00a423a83c700ee017a033c067000901f604980d50165019e15f80f706e9017e31780cf156a168c07684cd00fa017a00cc7e5003200c61a28004803b195c09840198fae007c3ee4005800a00c40c282ab1abe0aac00c801d00ce1f5a00cc2ab0032019c06f810f05e6027c11383eb010e28dc0bf818300d211d2033c12b01ee03e40b38135009a28dc0bf88cb0a9e114a00cc2ab0c62040c074817900ce006451b80df02fe00b4179809f019a0fac50c8a40803303ec07482ab0c62040c04381cd111e05d400c811d0b7e00e410c406780ce02240494185800a2dfc01840cd821e127c20c80cd0589060e31881030a52148c0e7855509cd00062378000814f029c00041819a5200020bfc5cd00010046008800082f30e0c0004121824200020b9c1e7000105be698800082cf0fec000416584f200020b1c80b000105863fd800082bb0684000409b813600020adc1bf0001034e06980008297052c00041578f5e000202fc05f0001054e0d3800082a3066c000414f99e200020a6c5890001052628e8000828f0eac000404d809a00020a2c3610001050e39a80008283064c000413f8ade000209dc5db000102be05780008273282c00041378dca000209ac1450001000e0018162826707c400041318a2a0002097c779000104b61b6800082571d940004127947a000203ac075000104965688000824708b4000411d919a000208dc1ab0001045e52a8000822b271c0004113941e0002088cac90001043e5c08000821b08bc0004109920a0002083c5330001040e27180008203210400040ff9356000207dc6cf000103e6298800081ef208c00040f3934a000205bc0b70001) (ReplayFast.packedGroup 5 0x62003c0130006007c003821b11ad001e009801f0012001c008c003068e2362003c00311ae0004004800702aa000c015801105d6206404188848023107c00d81190fc2178400840078006235c0aa841f00a60a2c1da8377070217441bf8065047208d421b80070282155c69d8069012100ae000841f00060c040258291076e028c246825a8027004c00f800100060fb45ee800311a100a6001803f0fad004e014801f0012004c015800305d600042d4803b103100ae01480090446000c0a2869311ad004e18082230002048c0a38013005e0a0c0a8812f015608cc036877d026500a60048003013a236200fc0030fad002642980038012034c0018043024a007c0148858804b053c0218024801b0e14091800d00560ddc63784950d7e000420e80ea800b00040338385024601240028667024e34fc58283db169a1dac5b286d10cb900ae0528b93001900a61a1814f0086000c012c147017a05cc048401f897211e200ec14700be05840b18180802b311402c80148007049447c800901a6000c092834710b1005e09280090002045440f40038002002400b82bf05fa179c16782c90006037404480831891004600d811905aa004424b85df052a1aec30a82b900c231740314017802e002200dc0bb083e02e400840178002055400e8861022a006c413890b160a1dac368801702fa09a437681e1036e011443d82f701e9007600b8001003e0bdc00e81d902aa010c4288c45016e168c02880ef01ea0d9c25b8a3500ae01bc027401f803a076400f83450019007e0aa8043024a11d44288c45016e168c30b8467096e37cc0718d2501da015c23f401d8136038200dc0850086030c0898851188a04fa00bc1550086053c09c8851188a01ac2d1861708ce37cc00ac149003d004608c841f06ee0b541d3805a801b0004424880d0106212a004c1250fb900160918d3f0246049c33383db1661000e3cc80c7059d00060008009000a000c31882ab002201d2004c00910a60014000800d002a12e419c80b0802b002400080150c2e0ad415b80b50e4900560048023000202fc1f582f7019a001409180030c62003425c84b5054237cc0ac817b0056106c0e68c8b015a0cb4445400d8002003430b82b5056e05bc1e28470801b0014000863100060032008c123013d000e318812308ca12bc5bc812d056e005a000c00306ca00140118001002200b401983eb002a006c2e48023006600541b2801b0166048c23b810b08ce039c03d80348037048c0818465095e11b4096814b002f05bc20c40158206025c06d401180120004468400d824619a4054807b1be50026011809b006100060018365000a)) (q (ReplayFast.packedGroup 4 0x314002c009001e001419e8003109a088c0064005801e001c002801106720094429401186722182002c009001a0094002400f8022003c00388610bd22162008c003001207ac006400b8bd212e405b88d0800f0044003800b06820044009800680170004001861f0cb2002c3cf40078046004432c80c9000d002e31a87610ee60cfc000804d0016053431f808302222eba009c0030cb21e7c19a887f06920082008c6590012003400780090cb200341a080090cb2003419f8853008602dc09c85a3096e119c00a8b30801b000c2d3884c8013005c003800f10a5001e00180230002204c08a889a800b226c001c003004e007a001c0070026000c00282ed0012019c00f8853000200fc0018819160a1dac368832b08622212004c0050026003400f8009002200040aa837d0006236440c8345160a1dac368828c801b00a4002c0070ba6004c00c80670036003400f83430009006e009801900ce002400f83430091006600080070ba6004c0018009003e00642a38b050ebe1dac3b386f10da21b0c01b800100060e6446c886d10320d141a3803b036e020c14c82d30b562214094836f0882023c49881db071615740bb861500c1006600188d9068a0d1c000828302a20c040aa850f0ba2015403281f70efa08c2003c00311ae001c0098385008e) (q (ReplayFast.packedGroup 1 0xcf40018009113500060008023000a001c006882700f22362006c003000e002c454833d00460004003800501820084078887a8017001c00588d90013) (ReplayFast.packedGroup 0 0x14000801d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468318 : (runProg 6 (evenMask 217) (s2468318,get4 s2468318 0) p2468318).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h48 h52 h58 h60 h64 h74 h94 h106 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u60 (R u48 (R u44 Z2229 44) 48) 60)
  have u36 := (R u60 (R u48 (R u44 Z2240 44) 48) 60)
  have u12 := (R u60 (R u48 (R u44 Z2242 44) 48) 60)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468318 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3974,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1022,(R u37 Z1873 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z322 71),Z4051,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1217,(R Z2219 u108 108),Z3258⟩,⟨⟨Z632,Z4156,Z632,Z632⟩,Z1437,Z2580,Z3603⟩,⟨Z879,Z1589,Z2790,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3993,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1103,Z1905,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u71 Z366 71),(R Z4071 u43 43),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1244 57),Z2325,Z3319⟩,⟨(R (R Z704 u74 74) u94 94),Z1499,Z2639,Z3665⟩,⟨Z906,Z1639,Z2806,Z3911⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4012,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1974 7) 37),(R u57 Z3116 57)⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4094,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u30 Z1294 30),(R u48 Z2385 48),Z3390⟩,⟨(R u71 Z751 71),(R u30 Z1516 30),Z2692,Z3784⟩,⟨Z945,(R u37 (R u1 Z1677 1) 37),Z2841,Z3936⟩⟩,⟨⟨⟨Z284,Z4032,Z284,Z284⟩,Z1186,(R (R Z2086 u42 42) u43 43),Z3198⟩,⟨⟨Z544,Z4120,Z544,Z544⟩,Z1384,(R u57 Z2499 57),Z3512⟩,⟨Z833,Z1565,Z2757,Z3859⟩,⟨(R (R Z996 u28 28) u52 52),(R u106 Z1758 106),Z2892,(R Z3955 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3979,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1054,(R u37 Z1882 37),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z331 71),Z4055,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1222,Z2276,Z3262⟩,⟨⟨(R Z647 u69 69),Z4161,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1447,(R Z2589 u122 122),Z3619⟩,⟨Z885,Z1594,Z2794,Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1109,(R u101 Z1933 101),(R u121 Z3036 121)⟩,⟨⟨Z386,Z4077,Z386,Z386⟩,(R u57 Z1251 57),(R u48 Z2343 48),Z3327⟩,⟨(R u7 Z722 7),(R u30 Z1504 30),Z2644,Z3701⟩,⟨Z910,Z1650,Z2811,(R Z3916 u36 36)⟩⟩,⟨⟨⟨Z178,Z4017,Z178,Z178⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),(R u121 Z3136 121)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4100,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2427,Z3424⟩,⟨(R u48 Z774 48),(R u30 Z1520 30),(R Z2699 u124 124),Z3823⟩,⟨Z952,(R u101 (R u65 Z1703 65) 101),Z2850,(R Z3941 u12 12)⟩⟩,⟨⟨⟨Z290,Z4036,Z290,Z290⟩,Z1195,(R u121 Z2102 121),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z580,Z4125,Z580,Z580⟩,Z1391,(R u121 Z2525 121),Z3545⟩,⟨(R u65 Z847 65),Z1571,Z2765,Z3863⟩,⟨Z1001,Z1799,Z2906,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,(R u101 Z1891 101),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z340 7),Z4061,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1226,(R u101 Z2307 101),Z3299⟩,⟨(R u30 Z658 30),Z1489,Z2594,Z3635⟩,⟨Z895,Z1600,Z2798,Z3903⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1123 u94 94),(R u101 Z1938 101),(R u121 Z3040 121)⟩,⟨⟨(R u1 Z402 1),Z4081,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u121 Z1271 121),(R u106 Z2362 106),Z3352⟩,⟨(R u71 Z736 71),(R u30 Z1508 30),Z2676,Z3760⟩,⟨Z917,(R Z1654 u94 94),Z2829,Z3920⟩⟩,⟨⟨⟨Z182,Z4021,Z182,Z182⟩,(R u71 Z1167 71),Z2049,(R u121 Z3143 121)⟩,⟨⟨Z525,(R (R Z4106 u36 36) u43 43),Z525,Z525⟩,Z1341,(R u48 (R u44 Z2440 44) 48),Z3477⟩,⟨Z790,(R u30 Z1525 30),(R u101 Z2736 101),Z3827⟩,⟨Z964,(R u106 Z1749 106),Z2858,(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4040,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1200,(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3233 u64 64)⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4131,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,Z1422,Z2541,Z3572⟩,⟨(R u65 Z854 65),Z1580,Z2770,Z3873⟩,⟨Z1012,Z1847,Z2910,Z3964⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3987 u36 36),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1073 u69 69),(R u101 Z1898 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u71 Z361 71),Z4066,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1231,(R u101 Z2316 101),(R (R Z3315 u112 112) u124 124)⟩,⟨(R (R Z699 u74 74) u94 94),(R Z1495 u94 94),(R Z2619 u52 52),Z3649⟩,⟨Z902,Z1606,Z2802,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1128 u94 94),Z1958,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z431 65),(R Z4087 u43 43),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1279 121),(R u106 Z2374 106),Z3384⟩,⟨(R u71 Z745 71),(R u30 Z1512 30),Z2683,Z3776⟩,⟨Z935,(R Z1658 u94 94),Z2834,Z3928⟩⟩,⟨⟨⟨Z186,(R Z4026 u43 43),Z186,Z186⟩,(R u71 Z1174 71),(R Z2058 u112 112),Z3158⟩,⟨⟨Z535,(R Z4112 u36 36),Z535,Z535⟩,(R Z1365 u28 28),Z2488,Z3505⟩,⟨Z801,Z1558,(R u101 Z2745 101),Z3833⟩,⟨Z970,(R u106 Z1753 106),(R (R Z2881 u52 52) u64 64),(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4046,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3244⟩,⟨⟨(R Z621 u5 5),(R Z4145 u43 43),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1428,(R (R Z2567 u52 52) u58 58),Z3589⟩,⟨Z868,Z1584,Z2783,Z3877⟩,⟨Z1018,Z1867,(R u57 Z2922 57),(R Z3968 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3975,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1046 u5 5),(R u37 Z1874 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z327 71),Z4052,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1219,(R Z2220 u108 108),Z3259⟩,⟨⟨Z635,Z4157,Z635,Z635⟩,(R Z1442 u124 124),Z2583,Z3610⟩,⟨Z880,Z1590,Z2791,(R Z3895 u12 12)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3994,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1105,(R u37 Z1910 37),(R u57 Z3010 57)⟩,⟨⟨(R u71 Z367 71),Z4073,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1245 57),Z2329,Z3321⟩,⟨Z705,(R u30 Z1501 30),Z2641,Z3666⟩,⟨Z907,Z1641,Z2807,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4013,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),(R u101 (R u71 Z1988 71) 101),(R u57 Z3117 57)⟩,⟨⟨(R (R Z466 u12 12) u42 42),Z4095,(R (R Z466 u12 12) u42 42),(R (R Z466 u12 12) u42 42)⟩,(R (R Z1312 u28 28) u58 58),(R u48 Z2392 48),Z3401⟩,⟨Z758,(R u30 Z1517 30),(R Z2694 u124 124),Z3787⟩,⟨Z947,(R u37 (R u1 Z1678 1) 37),Z2843,Z3938⟩⟩,⟨⟨⟨Z285,Z4033,Z285,Z285⟩,Z1189,(R u121 (R u106 Z2093 106) 121),(R Z3205 u122 122)⟩,⟨⟨Z545,Z4121,Z545,Z545⟩,Z1388,(R u121 Z2516 121),Z3515⟩,⟨(R u65 Z840 65),Z1566,Z2758,Z3860⟩,⟨Z997,Z1761,Z2896,(R Z3956 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3980,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1056,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z332 71),(R Z4057 u43 43),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1223,(R u37 Z2278 37),Z3263⟩,⟨⟨(R Z649 u69 69),Z4163,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1473,(R Z2591 u122 122),Z3620⟩,⟨Z891,Z1595,Z2795,Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3999,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1112,(R u101 Z1934 101),(R u121 Z3037 121)⟩,⟨⟨Z387,Z4078,Z387,Z387⟩,(R u121 Z1265 121),(R u48 Z2344 48),Z3328⟩,⟨(R u7 Z723 7),(R u30 Z1505 30),Z2645,Z3703⟩,⟨Z911,Z1651,Z2813,Z3917⟩⟩,⟨⟨⟨Z179,Z4018,Z179,Z179⟩,(R u71 Z1161 71),Z2011,(R u121 Z3137 121)⟩,⟨⟨Z520,Z4102,Z520,Z520⟩,(R (R Z1338 u74 74) u122 122),(R Z2430 u112 112),Z3427⟩,⟨(R u48 Z778 48),(R u30 Z1521 30),(R u101 Z2729 101),Z3824⟩,⟨Z956,(R u101 (R u65 Z1704 65) 101),Z2855,(R Z3942 u12 12)⟩⟩,⟨⟨⟨Z293,Z4037,Z293,Z293⟩,Z1197,(R u121 Z2106 121),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R Z593 u74 74),Z4128,(R Z593 u74 74),(R Z593 u74 74)⟩,Z1392,(R u121 Z2529 121),Z3551⟩,⟨(R u65 Z849 65),Z1572,Z2766,Z3864⟩,⟨Z1005,Z1813,Z2907,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3984,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1067,(R u101 Z1892 101),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z341 7),Z4063,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1227,(R u101 Z2310 101),Z3305⟩,⟨(R u30 Z671 30),Z1490,(R Z2615 u52 52),Z3639⟩,⟨Z897,Z1603,Z2799,Z3904⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4003,(R Z87 u74 74),(R Z87 u74 74)⟩,(R Z1124 u94 94),(R u101 Z1939 101),(R u121 Z3041 121)⟩,⟨⟨Z410,Z4082,Z410,Z410⟩,(R u121 Z1274 121),Z2365,Z3353⟩,⟨(R u71 Z739 71),(R u30 Z1509 30),Z2677,Z3762⟩,⟨Z919,(R Z1655 u94 94),Z2830,(R Z3923 u43 43)⟩⟩,⟨⟨⟨Z183,(R Z4022 u36 36),Z183,Z183⟩,(R u71 Z1169 71),Z2050,(R u121 Z3144 121)⟩,⟨⟨Z526,(R Z4108 u36 36),Z526,Z526⟩,(R Z1362 u28 28),(R u48 Z2444 48),Z3479⟩,⟨Z795,Z1553,(R u101 Z2738 101),Z3828⟩,⟨Z966,Z1750,Z2859,(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4042 u43 43),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1201,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R Z3234 u64 64)⟩,⟨⟨(R Z597 u108 108),(R Z4141 u43 43),(R Z597 u108 108),(R Z597 u108 108)⟩,Z1423,(R (R Z2562 u52 52) u58 58),Z3574⟩,⟨(R u65 Z856 65),Z1581,Z2771,Z3874⟩,⟨Z1013,Z1848,Z2911,Z3965⟩⟩⟩,⟨⟨⟨⟨Z35,Z3988,Z35,Z35⟩,(R Z1075 u69 69),(R u101 Z1899 101),Z2999⟩,⟨⟨(R u71 Z362 71),(R Z4067 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1233,(R u101 Z2317 101),(R (R Z3316 u112 112) u124 124)⟩,⟨(R (R Z701 u74 74) u94 94),(R Z1496 u94 94),Z2621,Z3651⟩,⟨Z903,(R (R Z1631 u28 28) u64 64),Z2803,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1129,(R u37 (R u7 Z1962 7) 37),(R u57 Z3110 57)⟩,⟨⟨(R Z436 u74 74),(R Z4088 u43 43),(R Z436 u74 74),(R Z436 u74 74)⟩,(R u121 Z1280 121),Z2375,Z3385⟩,⟨(R u71 Z746 71),(R u30 Z1513 30),Z2685,Z3778⟩,⟨Z938,Z1659,Z2836,Z3930⟩⟩,⟨⟨⟨Z187,Z4028,Z187,Z187⟩,(R u71 Z1175 71),(R Z2059 u112 112),(R u30 Z3168 30)⟩,⟨⟨Z538,(R Z4113 u36 36),Z538,Z538⟩,(R Z1366 u28 28),(R u57 Z2490 57),Z3506⟩,⟨(R Z808 u112 112),Z1559,Z2748,Z3835⟩,⟨(R (R Z992 u28 28) u52 52),Z1754,(R (R Z2884 u52 52) u64 64),(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4048,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1212,Z2214,Z3245⟩,⟨⟨Z628,(R Z4146 u43 43),Z628,Z628⟩,Z1431,Z2573,Z3599⟩,⟨Z873,Z1585,Z2784,Z3880⟩,⟨Z1019,(R Z1868 u108 108),(R u57 Z2923 57),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3976,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1047 u5 5),(R u37 Z1879 37),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z328 71),(R Z4053 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1220,(R Z2221 u108 108),Z3260⟩,⟨⟨Z637,Z4158,Z637,Z637⟩,(R Z1444 u124 124),Z2586,Z3613⟩,⟨Z882,Z1591,Z2792,(R Z3896 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1106,(R u37 Z1913 37),(R u57 Z3012 57)⟩,⟨⟨(R u71 Z368 71),Z4074,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 Z1248 57),(R u48 Z2332 48),Z3322⟩,⟨(R u7 Z710 7),(R u30 Z1502 30),Z2642,Z3668⟩,⟨Z908,Z1642,Z2808,Z3914⟩⟩,⟨⟨⟨Z141,Z4015,Z141,Z141⟩,(R u7 Z1148 7),(R u101 (R u71 Z1997 71) 101),(R u57 Z3118 57)⟩,⟨⟨Z493,Z4096,Z493,Z493⟩,Z1316,Z2420,Z3412⟩,⟨(R u48 Z768 48),(R u30 Z1518 30),(R Z2695 u124 124),Z3818⟩,⟨Z948,(R u101 (R u65 Z1692 65) 101),Z2845,(R Z3939 u12 12)⟩⟩,⟨⟨⟨Z287,Z4034,Z287,Z287⟩,Z1193,(R u121 (R u106 Z2096 106) 121),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨Z577,Z4123,Z577,Z577⟩,Z1389,(R u121 Z2519 121),Z3519⟩,⟨(R u65 Z843 65),Z1568,Z2760,Z3861⟩,⟨Z999,Z1765,Z2900,(R Z3958 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1058,(R u101 Z1889 101),(R u121 Z2939 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4059,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1224,Z2299,Z3292⟩,⟨⟨(R Z651 u69 69),Z4164,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1485,(R Z2592 u122 122),Z3632⟩,⟨Z892,Z1597,Z2796,Z3901⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4000,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1115,(R u101 Z1936 101),(R u121 Z3038 121)⟩,⟨⟨(R u1 Z389 1),(R Z4079 u36 36),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 Z1268 121),(R u48 Z2345 48),Z3335⟩,⟨(R u7 Z725 7),(R u30 Z1506 30),Z2646,Z3735⟩,⟨Z913,Z1652,Z2815,Z3918⟩⟩,⟨⟨⟨Z180,Z4019,Z180,Z180⟩,(R u71 Z1163 71),(R u48 Z2025 48),(R u121 Z3138 121)⟩,⟨⟨Z522,(R Z4103 u36 36),Z522,Z522⟩,(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2432 u112 112),Z3430⟩,⟨Z785,(R u30 Z1522 30),(R u101 Z2732 101),Z3825⟩,⟨Z958,Z1712,Z2856,(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4038 u36 36),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1198,(R u121 Z2109 121),Z3211⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4129,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,Z1393,(R u121 Z2532 121),Z3564⟩,⟨(R u65 Z851 65),Z1574,Z2768,Z3866⟩,⟨Z1007,Z1814,Z2908,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3985,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1070 u69 69),(R u101 Z1895 101),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z342 7),Z4064,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1228,(R u101 Z2311 101),(R (R Z3311 u112 112) u124 124)⟩,⟨Z680,Z1493,(R Z2616 u52 52),Z3644⟩,⟨Z899,Z1604,Z2800,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1126 u94 94),(R u101 Z1940 101),(R (R u60 (R (R (R Z3074 u28 28) u52 52) u58 58) 60) u64 64)⟩,⟨⟨(R u65 Z424 65),Z4083,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1276 121),(R u106 Z2372 106),Z3359⟩,⟨(R u71 Z740 71),(R u30 Z1510 30),Z2679,Z3763⟩,⟨Z922,(R Z1656 u94 94),Z2832,(R Z3924 u43 43)⟩⟩,⟨⟨⟨Z184,Z4023,Z184,Z184⟩,(R u71 Z1171 71),Z2053,(R u121 Z3149 121)⟩,⟨⟨Z529,(R Z4109 u36 36),Z529,Z529⟩,(R Z1363 u28 28),(R u48 (R u44 Z2446 44) 48),Z3488⟩,⟨Z796,Z1554,(R u101 Z2740 101),Z3829⟩,⟨Z968,Z1751,Z2863,(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4044,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1203,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R Z3235 u64 64)⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4142 u43 43),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,Z1425,(R (R Z2563 u52 52) u58 58),Z3575⟩,⟨Z859,Z1582,Z2780,Z3875⟩,⟨Z1015,(R Z1865 u108 108),(R u57 Z2919 57),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3989,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1076,(R u101 Z1901 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z363 71),Z4068,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1235,(R u101 Z2320 101),Z3317⟩,⟨(R Z702 u94 94),(R Z1497 u94 94),Z2624,Z3661⟩,⟨Z904,Z1637,Z2804,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4009 u43 43),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1137 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z3111 57)⟩,⟨⟨Z446,Z4091,Z446,Z446⟩,Z1282,(R Z2379 u112 112),Z3386⟩,⟨(R u71 Z748 71),(R u30 Z1514 30),Z2686,Z3780⟩,⟨Z940,(R u37 (R u1 Z1666 1) 37),Z2837,Z3932⟩⟩,⟨⟨⟨Z188,Z4029,Z188,Z188⟩,Z1177,(R Z2061 u112 112),(R u30 Z3178 30)⟩,⟨⟨Z540,(R Z4116 u43 43),Z540,Z540⟩,Z1373,(R u57 Z2493 57),Z3508⟩,⟨Z811,Z1560,Z2753,Z3854⟩,⟨(R (R Z994 u28 28) u52 52),(R u106 Z1755 106),(R (R Z2885 u52 52) u64 64),(R (R Z3952 u12 12) u43 43)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4049,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1213,(R Z2217 u108 108),Z3247⟩,⟨⟨Z629,Z4153,Z629,Z629⟩,Z1432,Z2574,Z3601⟩,⟨Z875,Z1586,Z2786,Z3881⟩,⟨Z1020,(R Z1869 u108 108),(R u57 Z2925 57),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3978,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1051,(R u37 Z1880 37),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1221,Z2222,Z3261⟩,⟨⟨Z644,Z4160,Z644,Z644⟩,(R Z1445 u124 124),(R Z2588 u122 122),Z3616⟩,⟨Z884,Z1592,Z2793,Z3897⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1108,(R u101 Z1932 101),(R u57 Z3014 57)⟩,⟨⟨(R u71 Z370 71),Z4075,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1250 57),(R u48 Z2333 48),Z3324⟩,⟨(R u7 Z716 7),(R u30 Z1503 30),Z2643,Z3670⟩,⟨Z909,Z1649,Z2810,(R Z3915 u36 36)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4016,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z3132 121)⟩,⟨⟨Z505,Z4099,Z505,Z505⟩,(R (R Z1336 u94 94) u122 122),Z2424,Z3415⟩,⟨(R u48 Z773 48),(R u30 Z1519 30),(R Z2698 u124 124),Z3820⟩,⟨Z950,(R u101 (R u65 Z1698 65) 101),Z2847,(R Z3940 u12 12)⟩⟩,⟨⟨⟨Z289,Z4035,Z289,Z289⟩,Z1194,(R u121 (R u106 Z2100 106) 121),(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z578,Z4124,Z578,Z578⟩,Z1390,(R u121 Z2523 121),Z3525⟩,⟨(R u65 Z845 65),Z1569,Z2764,Z3862⟩,⟨Z1000,(R (R Z1787 u36 36) u43 43),Z2903,(R Z3959 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1060,(R u101 Z1890 101),(R u121 Z2940 121)⟩,⟨⟨Z334,Z4060,Z334,Z334⟩,Z1225,(R u101 Z2304 101),Z3294⟩,⟨⟨Z652,Z4167,Z652,Z652⟩,Z1487,(R Z2593 u122 122),Z3633⟩,⟨Z894,Z1598,Z2797,Z3902⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4001,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1121,(R u101 Z1937 101),(R u121 Z3039 121)⟩,⟨⟨(R u1 Z398 1),(R Z4080 u36 36),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1270 121),(R u106 Z2361 106),Z3339⟩,⟨(R u71 Z733 71),(R u30 Z1507 30),Z2674,Z3756⟩,⟨Z914,(R Z1653 u94 94),Z2824,Z3919⟩⟩,⟨⟨⟨Z181,Z4020,Z181,Z181⟩,(R u71 Z1165 71),(R u48 Z2031 48),(R u121 Z3142 121)⟩,⟨⟨Z523,(R Z4104 u36 36),Z523,Z523⟩,(R (R (R Z1340 u74 74) u94 94) u122 122),(R u48 (R u44 Z2436 44) 48),Z3443⟩,⟨Z787,(R u30 Z1524 30),(R u101 Z2734 101),Z3826⟩,⟨Z961,(R (R Z1734 u36 36) u42 42),Z2857,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4039,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1199,(R u106 Z2148 106),(R Z3232 u64 64)⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4130,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,Z1421,Z2537,Z3570⟩,⟨(R u65 Z853 65),Z1577,Z2769,Z3868⟩,⟨Z1009,Z1817,Z2909,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3986,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1072 u69 69),(R u101 Z1896 101),(R u121 Z2944 121)⟩,⟨⟨(R u7 Z344 7),Z4065,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1229,(R u101 Z2313 101),(R (R Z3313 u112 112) u124 124)⟩,⟨Z682,(R Z1494 u94 94),(R Z2618 u52 52),Z3645⟩,⟨Z901,Z1605,Z2801,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4005 u36 36),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1127 u94 94),Z1957,Z3105⟩,⟨⟨(R u65 Z427 65),Z4084,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 Z1277 121),(R u106 Z2373 106),Z3382⟩,⟨(R u71 Z742 71),(R u30 Z1511 30),Z2680,Z3775⟩,⟨Z926,Z1657,Z2833,Z3927⟩⟩,⟨⟨⟨Z185,Z4024,Z185,Z185⟩,(R u71 Z1172 71),Z2056,(R u121 Z3150 121)⟩,⟨⟨Z531,(R Z4110 u36 36),Z531,Z531⟩,(R Z1364 u28 28),(R (R u48 Z2459 48) u64 64),Z3500⟩,⟨Z798,Z1557,(R u101 Z2742 101),Z3830⟩,⟨Z969,(R u106 Z1752 106),(R (R Z2880 u52 52) u64 64),(R (R Z3948 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4045,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1209,(R (R u106 (R Z2168 u74 74) 106) u122 122),(R Z3236 u64 64)⟩,⟨⟨Z599,(R Z4143 u43 43),Z599,Z599⟩,Z1426,(R (R Z2565 u52 52) u58 58),Z3579⟩,⟨Z864,Z1583,Z2781,Z3876⟩,⟨Z1017,(R Z1866 u108 108),(R u57 Z2920 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3991 u43 43),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1091 30),(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z365 71),Z4069,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1239 57),(R u101 Z2322 101),Z3318⟩,⟨(R (R Z703 u74 74) u94 94),(R Z1498 u94 94),Z2633,Z3663⟩,⟨Z905,Z1638,Z2805,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4011,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1973 7) 37),(R u57 Z3112 57)⟩,⟨⟨Z457,Z4092,Z457,Z457⟩,Z1288,Z2382,Z3388⟩,⟨(R u71 Z749 71),(R u30 Z1515 30),Z2689,Z3783⟩,⟨Z943,(R u37 (R u1 Z1672 1) 37),Z2839,Z3935⟩⟩,⟨⟨⟨Z190,Z4030,Z190,Z190⟩,Z1182,Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z541,(R Z4117 u43 43),Z541,Z541⟩,Z1381,(R u57 Z2497 57),Z3509⟩,⟨(R u1 Z823 1),Z1564,Z2754,Z3858⟩,⟨(R (R Z995 u28 28) u52 52),(R u106 Z1756 106),Z2889,(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4050,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,(R Z2218 u108 108),Z3257⟩,⟨⟨Z631,Z4154,Z631,Z631⟩,Z1434,Z2579,Z3602⟩,⟨Z877,Z1588,Z2788,Z3882⟩,⟨Z1021,(R Z1870 u108 108),(R u57 Z2926 57),(R Z3972 u43 43)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2468318 ok2468318)
