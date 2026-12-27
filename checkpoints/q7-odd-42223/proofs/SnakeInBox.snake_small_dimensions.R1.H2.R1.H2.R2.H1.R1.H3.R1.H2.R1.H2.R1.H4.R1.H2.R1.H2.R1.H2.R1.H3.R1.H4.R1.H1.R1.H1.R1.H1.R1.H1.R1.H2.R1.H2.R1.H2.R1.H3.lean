import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2478315 : Store4 := (node (node (node (node (node (lf 286725) (lf 8486285992611741450374) (lf 17114587355) (lf 3219847)) (node (lf 385031) (lf 4362477609) (lf 68726792429645) (lf 139648446742556)) (node (lf 84628054252200188107210760) (lf 35738356244511) (lf 69827243532351) (lf 139653278580836)) (node (lf 2214797329) (lf 1925315) (lf 3522861) (lf 2214797329))) (node (node (lf 872488965) (lf 32438747504683) (lf 15369789603) (lf 10201653272)) (node (lf 10805715081) (lf 1482931) (lf 7449927727) (lf 13087637548)) (node (lf 120409073885339) (lf 17114325167) (lf 3162371) (lf 120409073885339)) (node (lf 11476967587) (lf 8707854109071898083468) (lf 3522881) (lf 11476967587))) (node (node (lf 13221798021) (lf 11068532859376786243596) (lf 1892455) (lf 15301927012)) (node (lf 29139004465171) (lf 99517816152213) (lf 16779067570) (lf 12482797626)) (node (lf 990879889489084556) (lf 581699) (lf 3244301) (lf 990879889489084556)) (node (lf 55528894308389) (lf 14899789974) (lf 3457357) (lf 55528894308389))) (node (node (lf 84122371432581) (lf 12819243183) (lf 7449960491) (lf 125354526933016)) (node (lf 12147957909) (lf 1531963) (lf 17114816699) (lf 15301640259)) (node (lf 12819095707) (lf 1035941177349128326) (lf 3277083) (lf 12819095707)) (node (lf 125906229502117) (lf 8389369933) (lf 3359079) (lf 125906229502117)))) (node (node (node (lf 9518817198302440767492) (lf 31339370061861) (lf 6241853473) (lf 3441021)) (node (lf 1302673) (lf 97318524526761) (lf 130307900350637) (lf 105564391079976)) (node (lf 87971199107220) (lf 69823216705583) (lf 14093884496544902529118) (lf 87971199107220)) (node (lf 106113677910173) (lf 6241755205) (lf 3424565) (lf 106113677910173))) (node (node (lf 2483200005) (lf 10994736881380318601250) (lf 8634112179769926238370) (lf 11275395112)) (node (lf 7674638256168252833928) (lf 1532083) (lf 202317522370608) (lf 139649520484396)) (node (lf 1286173) (lf 35738356228145) (lf 3252619) (lf 1286173)) (node (lf 15235113123) (lf 1695943) (lf 3342663) (lf 15235113123))) (node (node (lf 319495) (lf 792728653582860428) (lf 13208400242012121219110) (lf 16912539772)) (node (lf 10182728842672787832836) (lf 99517749035156) (lf 8389615723) (lf 125356808634426)) (node (lf 4228128799) (lf 1630403) (lf 3260687) (lf 4228128799)) (node (lf 95119098552483) (lf 6241869907) (lf 3318163) (lf 95119098552483))) (node (node (lf 1155085) (lf 1450033) (lf 1941613) (lf 92369446043676)) (node (lf 12147925125) (lf 94905178124557991190806554) (lf 2072701) (lf 16912449603)) (node (lf 14966841503) (lf 180325813108744) (lf 3178789) (lf 14966841503)) (node (lf 8412490009117514285188) (lf 12839492372788972978204) (lf 3375473) (lf 8412490009117514285188)))) (node (node (node (lf 1597573) (lf 10920724715757726105608) (lf 193520355442720) (lf 3359103)) (node (lf 1433759) (lf 97318390276241) (lf 130307497500845) (lf 125355600674856)) (node (lf 32437673631771) (lf 12953575611) (lf 14093884494345342271550) (lf 32437673631771)) (node (lf 106113677893777) (lf 12249124504285601103884) (lf 3359035) (lf 106113677893777))) (node (node (lf 10000343173) (lf 102815948431523) (lf 59930162274341) (lf 12080701492)) (node (lf 10134659219) (lf 12550824083) (lf 974947) (lf 13087703092)) (node (lf 88521223397525) (lf 1441187619047669792) (lf 3350935) (lf 88521223397525)) (node (lf 29139809902627) (lf 1802436) (lf 3457353) (lf 29139809902627))) (node (node (lf 1368199) (lf 1062944631225090188) (lf 15503777959) (lf 92369177608216)) (node (lf 99516339626131) (lf 12752142486) (lf 8523833435) (lf 12885450816)) (node (lf 4228112407) (lf 6778560517) (lf 3227925) (lf 4228112407)) (node (lf 125905692565667) (lf 16846135515) (lf 3473761) (lf 125905692565667))) (node (node (lf 9887797121270329483268) (lf 3288719401) (lf 59930565189677) (lf 105563585773596)) (node (lf 10268893331) (lf 855786745484361882) (lf 1711436586065690716) (lf 15301640271)) (node (lf 35736342749209) (lf 745549) (lf 3408169) (lf 35736342749209)) (node (lf 1368103) (lf 16980353229) (lf 3482023) (lf 1368103)))) (node (node (node (lf 1597587) (lf 11342766245) (lf 6778806307) (lf 3473791)) (node (lf 3288473613) (lf 1466419) (lf 1067481769849749676) (lf 98967589650476)) (node (lf 10404368998033204142098) (lf 12953575583) (lf 2089213) (lf 10404368998033204142098)) (node (lf 1335331) (lf 15906480325) (lf 3408193) (lf 1335331))) (node (node (lf 11074117765) (lf 1053944579064422562) (lf 1603340847750348836) (lf 12886007872)) (node (lf 801725406134829203) (lf 1387139475112869908) (lf 811059) (lf 126455917625396)) (node (lf 88521223348365) (lf 12953575585) (lf 3514795) (lf 88521223348365)) (node (lf 29140078370853) (lf 14765555860) (lf 3195211) (lf 29140078370853))) (node (node (lf 22541666230281) (lf 7449468971) (lf 1876137) (lf 105563317338136)) (node (lf 99516339658901) (lf 35737953542185) (lf 16980599003) (lf 125357211287616)) (node (lf 10805829783) (lf 15369543813) (lf 3473689) (lf 10805829783)) (node (lf 125905692598437) (lf 1126021967399051418) (lf 3391845) (lf 125905692598437))) (node (node (lf 112711552966797) (lf 3288703017) (lf 7315693613) (lf 13892812828)) (node (lf 1302679) (lf 1126002723126591642) (lf 16980599005) (lf 17046683727)) (node (lf 35736342732825) (lf 1679555) (lf 3522857) (lf 35736342732825)) (node (lf 11745435815) (lf 1135028616763637916) (lf 3424627) (lf 11745435815))))) (node (node (node (node (lf 548869) (lf 1384489) (lf 17114587295) (lf 3375485)) (node (lf 647199) (lf 3288670225) (lf 68726792429613) (lf 94569274638376)) (node (lf 84628054252200188107194376) (lf 69823350956091) (lf 69826975227999) (lf 138553901154406)) (node (lf 4362346521) (lf 1925339) (lf 3178801) (lf 4362346521))) (node (node (lf 1409359877) (lf 58827831877675) (lf 15772475619) (lf 10469212167)) (node (lf 11879456905) (lf 12550840499) (lf 8523735087) (lf 125355869110316)) (node (lf 120409073868947) (lf 17114325151) (lf 3187075) (lf 120409073868947)) (node (lf 12013838499) (lf 647239) (lf 3547567) (lf 12013838499))) (node (node (lf 7231862348606289805445) (lf 97318390292645) (lf 61029808136231) (lf 15435874311)) (node (lf 29139004497941) (lf 12148162724) (lf 8523800679) (lf 13087752250)) (node (lf 990878240020267148) (lf 680003) (lf 3162383) (lf 990878240020267148)) (node (lf 55528894341157) (lf 14899789974) (lf 3227987) (lf 55528894341157))) (node (node (lf 92918464454789) (lf 11745452199) (lf 7181459499) (lf 126454038577176)) (node (lf 99516339626117) (lf 11585104751532957909034) (lf 16846250171) (lf 15302418532)) (node (lf 14966579355) (lf 5973270597) (lf 3391773) (lf 14966579355)) (node (lf 125905692565637) (lf 6241755165) (lf 3457383) (lf 125905692565637)))) (node (node (node (lf 1106053) (lf 26940786647049) (lf 193520355475544) (lf 3473789)) (node (lf 1433745) (lf 106114751783085) (lf 139104127639725) (lf 11274838056)) (node (lf 84122707067016) (lf 69823216705567) (lf 14093884496544902529086) (lf 84122707067016)) (node (lf 106113677910169) (lf 5167947789) (lf 3473717) (lf 106113677910169))) (node (node (lf 4630683653) (lf 96218878664867) (lf 1876069) (lf 11543085063)) (node (lf 1812111379) (lf 1466531) (lf 24696963120) (lf 102266661453876)) (node (lf 10478164982626875818004) (lf 35738356162593) (lf 3285391) (lf 10478164982626875818004)) (node (lf 8338730055520019054755) (lf 1827023) (lf 3375433) (lf 8338730055520019054755))) (node (node (lf 581639) (lf 1062946280693907620) (lf 13208400238163494748198) (lf 17046683655)) (node (lf 86321931657363) (lf 12148048020) (lf 8389615707) (lf 126456320278586)) (node (lf 6375612447) (lf 1859779) (lf 3293455) (lf 6375612447)) (node (lf 99517145063587) (lf 6241869851) (lf 3375457) (lf 99517145063587))) (node (node (lf 24740957921293) (lf 26941189365801) (lf 7315742821) (lf 94568469331996)) (node (lf 6641530511650192507012) (lf 105015911211163) (lf 1711436586065690716) (lf 16913031292)) (node (lf 1318945) (lf 180325813092360) (lf 3227941) (lf 1318945)) (node (lf 8412526037914533249156) (lf 16980353243) (lf 3408241) (lf 8412526037914533249156)))) (node (node (node (lf 1204359) (lf 10920724719606218145800) (lf 193520221224992) (lf 3383707)) (node (lf 927837191354318982) (lf 106114751766673) (lf 139104127393965) (lf 126455112319016)) (node (lf 32437539397651) (lf 106115691405487) (lf 17114816735) (lf 32437539397651)) (node (lf 106113677861009) (lf 14832771277) (lf 3277119) (lf 106113677861009))) (node (node (lf 11074084997) (lf 129205167038635) (lf 1603340847750594628) (lf 12482723847)) (node (lf 10403094675) (lf 1482805) (lf 974899) (lf 12080242740)) (node (lf 88521223397517) (lf 1441187619047604256) (lf 3416479) (lf 88521223397517)) (node (lf 55528088969251) (lf 1802388) (lf 3490121) (lf 55528088969251))) (node (node (lf 1630343) (lf 1062946280693858444) (lf 127008828350631) (lf 94568200896536)) (node (lf 10537312403) (lf 11946737814) (lf 8523833403) (lf 13087801408)) (node (lf 6375596055) (lf 11953940561512599404548) (lf 3211543) (lf 6375596055)) (node (lf 125906229436579) (lf 14832853147) (lf 3490145) (lf 125906229436579))) (node (node (lf 95117487743109) (lf 4362477615) (lf 68726792478765) (lf 10469531676)) (node (lf 10671562903) (lf 1126004372998078634) (lf 1711436586065690716) (lf 15435874383)) (node (lf 2214846489) (lf 745551) (lf 3424553) (lf 2214846489)) (node (lf 10846892702916925472774) (lf 14832738461) (lf 3506545) (lf 10846892702916925472774)))) (node (node (node (lf 1597603) (lf 97318121824393) (lf 7181492323) (lf 3506559)) (node (lf 9731940489) (lf 3959857203) (lf 1135037413527748780) (lf 102266124582956)) (node (lf 10404369013426501148690) (lf 12819325103) (lf 2089153) (lf 10404369013426501148690)) (node (lf 2617548835) (lf 13758931085) (lf 3440961) (lf 2617548835))) (node (node (lf 13221601413) (lf 1417261) (lf 15369789637) (lf 1597575)) (node (lf 1220629) (lf 11363446580124630417428) (lf 13651140118577370775602) (lf 138550545711156)) (node (lf 121506840682637) (lf 12953460897) (lf 3547567) (lf 121506840682637)) (node (lf 24741763391493) (lf 1818822) (lf 3244363) (lf 24741763391493))) (node (node (lf 1677860873) (lf 7449468967) (lf 15436906664) (lf 10201096216)) (node (lf 10537345173) (lf 35737953542169) (lf 16980598971) (lf 126456722931776)) (node (lf 12819112095) (lf 1026932878448541828) (lf 3490073) (lf 12819112095)) (node (lf 99517145063557) (lf 1810525) (lf 3424613) (lf 99517145063557))) (node (node (lf 918820095555379332) (lf 4362477613) (lf 8389501005) (lf 125354795368476)) (node (lf 1253401) (lf 9224227823600260169882) (lf 16980484317) (lf 17047347326)) (node (lf 2214830105) (lf 1794253) (lf 3195179) (lf 2214830105)) (node (lf 15503532199) (lf 1826911) (lf 3252619) (lf 15503532199))))) (node (node (node (node (lf 286739) (lf 26940786663461) (lf 1144036915530023070) (lf 3391869)) (node (lf 647215) (lf 4362477585) (lf 59930162339885) (lf 98967321215016)) (node (lf 84122774184073) (lf 69823350956079) (lf 69826975227967) (lf 139653412798566)) (node (lf 4362346513) (lf 1053962173398220994) (lf 3375413) (lf 4362346513))) (node (node (lf 4630585349) (lf 10994520702001000833058) (lf 15504007331) (lf 10470088732)) (node (lf 14026940553) (lf 12148170915) (lf 7449976881) (lf 126455380754476)) (node (lf 981871590655615122) (lf 9371810785588751483038) (lf 3195139) (lf 981871590655615122)) (node (lf 15235063971) (lf 778319) (lf 3342661) (lf 15235063971))) (node (node (lf 73735) (lf 97318390292621) (lf 65427854647335) (lf 15436144742)) (node (lf 29138736029701) (lf 12148162708) (lf 2056315) (lf 12482895930)) (node (lf 990879889489035404) (lf 811075) (lf 3211535) (lf 990879889489035404)) (node (lf 55528894275589) (lf 729113) (lf 3178845) (lf 55528894275589))) (node (node (lf 92919001391241) (lf 12819226795) (lf 109412288176133265261609002) (lf 138548666662936)) (node (lf 10537312389) (lf 11585104751532957909018) (lf 16846119099) (lf 15435874371)) (node (lf 12819095703) (lf 180325813108804) (lf 3490077) (lf 12819095703)) (node (lf 125906229436549) (lf 8389369885) (lf 3359083) (lf 125906229436549)))) (node (node (node (lf 1204357) (lf 10920724719606218145828) (lf 1585318752055656480) (lf 3506557)) (node (lf 1302663) (lf 106114751783081) (lf 139104127590605) (lf 13087604776)) (node (lf 87971199107208) (lf 11732417495893935505438) (lf 14093884496544902398014) (lf 87971199107208)) (node (lf 88521223381137) (lf 7315628109) (lf 3506485) (lf 88521223381137))) (node (node (lf 4630814725) (lf 102816082665643) (lf 59930162520133) (lf 11543830572)) (node (lf 5570207763) (lf 1466515) (lf 24696946736) (lf 105565196386356)) (node (lf 10478164980977407000588) (lf 35737953509409) (lf 3293443) (lf 10478164980977407000588)) (node (lf 1351717) (lf 1522266157645053970) (lf 3408201) (lf 1351717))) (node (node (lf 1122439) (lf 8707655931444491223180) (lf 13208400242012120989734) (lf 17046757502)) (node (lf 99516071190675) (lf 12013854871) (lf 8389615675) (lf 138550948364346)) (node (lf 4228112411) (lf 1613893) (lf 3326223) (lf 4228112411)) (node (lf 125905424130211) (lf 6376087579) (lf 3408225) (lf 125905424130211))) (node (node (lf 24740957888517) (lf 3288719405) (lf 8389501035) (lf 98966515908636)) (node (lf 1237015) (lf 138001528610971) (lf 208915598884972) (lf 17046683715)) (node (lf 18144022470681) (lf 647245) (lf 3227943) (lf 18144022470681)) (node (lf 8412526040113556504708) (lf 14832853149) (lf 3441009) (lf 8412526040113556504708)))) (node (node (node (lf 1335431) (lf 10920724719606218129416) (lf 6913040483) (lf 3408255)) (node (lf 1187857) (lf 106114751733905) (lf 1135037413930598604) (lf 138549740404776)) (node (lf 50031738724379) (lf 106115691405471) (lf 17114816703) (lf 50031738724379)) (node (lf 864779649745649808) (lf 15906513101) (lf 3350935) (lf 864779649745649808))) (node (node (lf 13221568645) (lf 129205167022243) (lf 1603340847750594596) (lf 12483354682)) (node (lf 12013707411) (lf 31339638464533) (lf 1007715) (lf 13893009460)) (node (lf 121506840682651) (lf 11806208975238511067168) (lf 3449251) (lf 121506840682651)) (node (lf 29140078338083) (lf 1605780) (lf 3539273) (lf 29140078338083))) (node (node (lf 1122313) (lf 4228259887) (lf 1892581) (lf 98966247473176)) (node (lf 12147925139) (lf 12752044182) (lf 17114833147) (lf 12885549120)) (node (lf 6375858207) (lf 15369609413) (lf 3408153) (lf 6375858207)) (node (lf 99517413531813) (lf 16846151899) (lf 3514795) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 35737416605737) (lf 8389501029) (lf 13087506460)) (node (lf 1253527) (lf 1126004372998078618) (lf 208915598770268) (lf 16912449615)) (node (lf 4362346527) (lf 876623) (lf 3457321) (lf 4362346527)) (node (lf 10847144907794593103878) (lf 16980353181) (lf 3539313) (lf 10847144907794593103878)))) (node (node (node (lf 873787397950718084) (lf 792726454291169416) (lf 15504023779) (lf 3539327)) (node (lf 10805715085) (lf 3557187619) (lf 8523735147) (lf 105564659515436)) (node (lf 102815008792731) (lf 12819325087) (lf 2072769) (lf 102815008792731)) (node (lf 2885984291) (lf 15906611405) (lf 3473729) (lf 2885984291))) (node (node (lf 11074183301) (lf 11068262641749675245580) (lf 15369543845) (lf 1695879)) (node (lf 15944596496403) (lf 1387137825643986964) (lf 2056419) (lf 139650057355316)) (node (lf 720662262378037388) (lf 106115624206496) (lf 3383707) (lf 720662262378037388)) (node (lf 55528357437477) (lf 1818774) (lf 3260747) (lf 55528357437477))) (node (node (lf 2751602697) (lf 7449600047) (lf 1925227) (lf 13087473688)) (node (lf 99516071190661) (lf 31339638497305) (lf 17114816747) (lf 138551351017536)) (node (lf 14966595743) (lf 1630279) (lf 3522841) (lf 14966595743)) (node (lf 125906229469349) (lf 8389369947) (lf 3457381) (lf 125906229469349))) (node (node (lf 139271) (lf 3288702993) (lf 8389500973) (lf 126454307012636)) (node (lf 84628054252200188107210772) (lf 1564735) (lf 139105000063196) (lf 126459138850916)) (node (lf 4362346525) (lf 1925325) (lf 3309867) (lf 4362346525)) (node (lf 15503515811) (lf 8523604059) (lf 3449251) (lf 15503515811))))) (node (node (node (node (lf 548899) (lf 22542605918217) (lf 6376103969) (lf 3416479)) (node (lf 9961593105864873607174) (lf 91880723694654925561987088) (lf 139104127639781) (lf 102265856147496)) (node (lf 88520954929289) (lf 69823350956063) (lf 69826438225983) (lf 139654889193596)) (node (lf 88521357631641) (lf 1679437) (lf 3391797) (lf 88521357631641))) (node (node (lf 2483134469) (lf 10994736874783114616866) (lf 15772442787) (lf 11274616839)) (node (lf 11879587985) (lf 12148170899) (lf 24696963180) (lf 138550008840236)) (node (lf 981886983952621714) (lf 1581121) (lf 3227907) (lf 981886983952621714)) (node (lf 11476983971) (lf 909391) (lf 3227975) (lf 11476983971))) (node (node (lf 188423) (lf 130303739125925) (lf 13208400242012121219142) (lf 16912449543)) (node (lf 29139004465157) (lf 99517749035156) (lf 8523849851) (lf 13893058618)) (node (lf 2214846491) (lf 1614019) (lf 3244303) (lf 2214846491)) (node (lf 88255274378863047984037892) (lf 6376104027) (lf 3277149) (lf 88255274378863047984037892))) (node (node (lf 684626317392527492) (lf 12819226791) (lf 15906726059) (lf 139648178307096)) (node (lf 12147990677) (lf 11585104749883086422042) (lf 9372081034554964132026) (lf 15436636262)) (node (lf 14966579351) (lf 1477229060987322376) (lf 3522845) (lf 14966579351)) (node (lf 8412526040113757855906) (lf 68725718491165) (lf 3285391) (lf 8412526040113757855906)))) (node (node (node (lf 1335429) (lf 10920688686960707141640) (lf 193520355475488) (lf 3539325)) (node (lf 1433735) (lf 106114751766697) (lf 139104127590573) (lf 11274936360)) (node (lf 87971199090824) (lf 11732696719070832476190) (lf 14093884496544365527102) (lf 87971199090824)) (node (lf 106113677893785) (lf 6241755149) (lf 3522869) (lf 106113677893785))) (node (node (lf 9463472261) (lf 129204361732267) (lf 59930162520101) (lf 12080021511)) (node (lf 5570256915) (lf 12550824099) (lf 1007735) (lf 12080144436)) (node (lf 10478164982626875768844) (lf 1441187619047669808) (lf 3326211) (lf 10478164982626875768844)) (node (lf 24741763391523) (lf 14832672917) (lf 3424585) (lf 24741763391523))) (node (node (lf 1237127) (lf 1062946280693907596) (lf 15504007367) (lf 85772107743256)) (node (lf 10268876947) (lf 12752142502) (lf 8523833451) (lf 139650460008506)) (node (lf 6375596059) (lf 6778626117) (lf 3178773) (lf 6375596059)) (node (lf 99517413499043) (lf 14967087323) (lf 3440993) (lf 99517413499043))) (node (node (lf 9887797112474236461060) (lf 35737416622121) (lf 7315742765) (lf 102265050841116)) (node (lf 1252017190627065862) (lf 102816351084699) (lf 208915598884956) (lf 17047249022)) (node (lf 35736342749213) (lf 630851) (lf 3309863) (lf 35736342749213)) (node (lf 8412526040113757855876) (lf 139103053766813) (lf 3457393) (lf 8412526040113757855876)))) (node (node (node (lf 1335443) (lf 92919941079177) (lf 7181475939) (lf 3441023)) (node (lf 1140957193) (lf 864788446912512144) (lf 1135037413930598572) (lf 139649252048936)) (node (lf 50031738740763) (lf 12953575599) (lf 17114587327) (lf 50031738740763)) (node (lf 864779649745617040) (lf 14832738501) (lf 3375425) (lf 864779649745617040))) (node (node (lf 10000375941) (lf 1053937981860438178) (lf 1603336999258325028) (lf 12885426183)) (node (lf 10403111059) (lf 1387139475112869924) (lf 1007667) (lf 125356405981236)) (node (lf 121506572230805) (lf 1441187618644951072) (lf 3482023) (lf 121506572230805)) (node (lf 55528894275619) (lf 14765555860) (lf 3162443) (lf 55528894275619))) (node (node (lf 1677795333) (lf 7449485359) (lf 1892521) (lf 102264782405656)) (node (lf 86321931657349) (lf 104465551376534) (lf 16980599019) (lf 13893107776)) (node (lf 10805829787) (lf 13758931077) (lf 3424537) (lf 10805829787)) (node (lf 95119098552453) (lf 14967070875) (lf 3539297) (lf 95119098552453))) (node (node (lf 95118293049477) (lf 26941055115281) (lf 7315693645) (lf 10469629980)) (node (lf 1237139) (lf 1126004372998013082) (lf 16980599021) (lf 16913129596)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 3506473) (lf 18143888220177)) (node (lf 11342766243) (lf 139103053652125) (lf 3359091) (lf 11342766243)))) (node (node (node (lf 1089541) (lf 1400875) (lf 15772459235) (lf 10200743943)) (node (lf 11879456909) (lf 3557187603) (lf 8523735143) (lf 11543273516)) (node (lf 102814874558611) (lf 17114325179) (lf 17047716032) (lf 102814874558611)) (node (lf 11208532131) (lf 14832738445) (lf 3506497) (lf 11208532131))) (node (node (lf 13221666949) (lf 11068532859376786292772) (lf 1062975421309026468) (lf 15301640199)) (node (lf 29138736029715) (lf 1387139475112755220) (lf 2056371) (lf 105565599039546)) (node (lf 990879889489084564) (lf 565315) (lf 3178765) (lf 990879889489084564)) (node (lf 29139809902597) (lf 1622166) (lf 3342667) (lf 29139809902597))) (node (node (lf 2751668233) (lf 11879702699) (lf 7315742763) (lf 10201194520)) (node (lf 10268876933) (lf 35737953443865) (lf 17114816731) (lf 139650862661696)) (node (lf 10671579287) (lf 12027736546106338197510) (lf 3244315) (lf 10671579287)) (node (lf 99517413499013) (lf 68725718605853) (lf 3539301) (lf 99517413499013))) (node (node (lf 647185) (lf 35737416572945) (lf 7315497005) (lf 138548935098396)) (node (lf 84628054252196339615170568) (lf 35738356244527) (lf 2089087) (lf 138553766936676)) (node (lf 35736342700049) (lf 1794243) (lf 3457325) (lf 35736342700049)) (node (lf 15503581351) (lf 8523603999) (lf 3187075) (lf 15503581351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x72384c3e30825 0x76c00e43818702 0x17fc2c1470b8396 0x181c2c3470d8a86) (w 0x1c4626684ec8e1f 0x16ea389c5350b11 0x241bb85270bf6 0xfac1f883848e2b)) (q (w 0x168629d85a08e2f 0x162c38cc5f10bb9 0x149a38ec4350e37 0x14a600485278a52) (w 0x21c29286010a89 0x1b408981110012 0x166a036c12f0256 0x5c0f441118bfa))) (q (q (w 0x3dc1694113801a 0x1c7e30985e083d3 0x1664390c6070c09 0x1c9614d82b88e47) (w 0xae4393c7130c11 0xada394c29b09e6 0x1d4049472b8386 0x21c298854c8e5b)) (q (w 0x13aa2a6c5a90a63 0x39c16445a987b6 0x17de2fb84ba8e5f 0x180a398c0cf0765) (w 0x181c2aa47338c26 0x14ec2c747358b0e 0x165a39bc2b90b1f 0xfd427e47398c26)))) (q (q (q (w 0x1cf60bc83368e77 0xb4239fc4db0981 0x35438547418542 0x1842385c2c3058a) (w 0x3d41df47438c26 0x184639c86108e8b 0x1ce615380d50589 0x14243a3c7430bd1)) (q (w 0x17aa3a5c4a90e93 0x181c2e6474d8e42 0x1d46206874f8c0a 0x174a21ec43d0769) (w 0x1d4e2cf85d38baa 0xed23aac723066d 0x168419b4757869a 0x151430085b88eb3))) (q (q (w 0x17a23adc08706ee 0x58c092475d8c26 0x1d8615082c28ebf 0x1d8e28487430b95) (w 0x1aea3b2c6110665 0x723b3c6ad0a3a 0x176a361c6c30c6a 0x33c00e45db8bfa)) (q (w 0x15ee300857a8ed3 0xb123b5c70f0b31 0xed23b6c2a7019a 0x4ba3b4c4210ed2) (w 0xa94161476f87ca 0x1dce0e582c28ee3 0x17ac3bac6070bb1 0x1de614680928eef))))) (q (q (q (q (w 0x159a2bfc5f10afd 0x14dc2c545678a76 0x1df60ad80928ef7 0xc5c16a426184c2) (w 0xc54049477f83f2 0x1e0e38d84368f03 0xb4a3c2c58f0575 0x182a3c3c1f70556)) (q (w 0x133427747898be2 0x1e3627282fa8f17 0x1e3e263848309d9 0xafa3c8c32305a1) (w 0x1e5619b87938ed6 0xb0a2b1c6070ac5 0x11e43418797839e 0x1e6e3b583368f33))) (q (q (w 0x24a3cec2650125 0xc44168479f83f2 0x17863ae85e08f43 0x103a3aec7430c05) (w 0xe121e6c3cd0796 0x8a23d1c4d709b2 0x8a611e824108be 0xbd417c815b0f39)) (q (w 0x8f6189878082b7 0x1e0626d84e10e0d 0x36c3cec3f50765 0x1e9e11882f88f4b) (w 0xbca29cc5390ac9 0x16e41bb431b8636 0x16e624f84a68acb 0xbd218dc22d0635)))) (q (q (q (w 0xc6c049811d063a 0x1eae25b84ee8f53 0x12dc21b871b056d 0x134c17147ad896a) (w 0x1444257850e8f5f 0x58c1eb84048a1f 0xaf439384ec8a23 0x131c27647b18536)) (q (w 0x1ed614284ac8f67 0x10d23dbc6010a49 0xa6c15b47b9882a 0x148c2db83768f77) (w 0x16de06f83b48a47 0x24a399c7330b21 0xd541c247bd81e6 0x1efe1d884d709b2))) (q (q (w 0x32429085ff0a9d 0x29c049454f8012 0x15242f385928f83 0xb0a187c087061e) (w 0xf4c09247c38546 0x79c00781ee8f8b 0xaa418882f483cf 0x60c3aa84ec83df)) (q (w 0x13940af81248f8f 0x13b23e4c2f305e2 0x18143e5c435096a 0x115c34145d98bb2) (w 0x10540e181c10d4a 0xb4a302c4330872 0x8cc12847cd81ea 0x1f4625a84348f9f)))))) (q (q (q (q (q (w 0x14dc30485dd09e6 0x14d62c4858b0a6a 0x156a2c4c1110aad 0x57c093455b8baa) (w 0x1f5603c82528fa7 0x14ae1bb852b0b79 0x8722dec1f7059d 0x5f419b4107820e)) (q (w 0x5ec02f81028faf 0x1f6e17e82ce8fb3 0xb4205bc0b70fa5 0x1a023e9c4bf05fa) (w 0x87c0be824f00f2 0x1aa43e982e30662 0x87e262826904f6 0x1f4e22b83610e89))) (q (q (w 0x15c23eec6970cce 0x15623efc4390eea 0x1f8608185750be2 0x16ba2ddc5bb06ed) (w 0x4442b947e38222 0xcdc3a984128223 0x1f9e2fe85728fcb 0xb3a088c1110429)) (q (w 0x14dc2ba47e983f6 0x1f6e25f87da8a6f 0x49a3f5c07904a1 0x39c162416382c6) (w 0x1fbe20a84468fdb 0xec23f8c70f0b59 0x1bbc37d84d70e2e 0x151404347f389aa)))) (q (q (q (w 0x1fd616d86de8a8b 0x1efa29dc53b0ab9 0x1bec26b86ef0e2e 0x3b410f455d89aa) (w 0x1c5e0c180fd066e 0x1aa434b81c904a5 0x1f5c134827b0502 0x36c0678681003a)) (q (w 0x15542cc87170cce 0x161c29e85330b22 0x13dc32682b90b0a 0xe6c1ab829b0176) (w 0x1bbc37d87a30fe6 0x147436f84db0d9e 0xb6c3ee471789aa 0x1b7c326871705b2))) (q (q (w 0x135437786fb0a3a 0xb643e986968e2f 0x1efe37d864d0dde 0x166419b80f5043d) (w 0x161c29e85330b22 0x5f43df82b90b0a 0xf1433380db0d02 0x13dc28e86df0e2e)) (q (w 0x136c367829b0176 0x135437786fb0f46 0x155a10fc4d50d7a 0x17c10a44f78bfa) (w 0x166c2fe85730a67 0x1f6c16f82810662 0x1c2c0d6819f0d2e 0x147436f817b0586))))) (q (q (q (q (w 0x3a43408667003a 0x87c07380e101aa 0x87e25f864d0dde 0x1f6229ec47509d9) (w 0xf142094557878a 0x161e3c485dc8ae7 0x1c3404345dd89d6 0xa2c049470b850e)) (q (w 0x11d4380470d8526 0x1e263a684ac8e2f 0x116438b47a389da 0x15d63bd85748e2f) (w 0x10d23bdc2db057d 0x12e427987bf8b0e 0x138c0f747d3896e 0xb44133877c83df))) (q (q (w 0x1cd415c477d85a6 0x181c2ec47358206 0x4042c483368bb3 0x181e0e082148b13) (w 0xdda164c2a30591 0xf9427743778b7e 0x17fc29080088b7f 0x1d40c681448a43)) (q (w 0x1f6e263850c8fb3 0x1f760e482310491 0x1fce07683fb0779 0xc8619083230125) (w 0x1a42191c2950ef1 0x24a3bcc1c30372 0xeea18bc319062e 0x7e416747f7879e)))) (q (q (q (w 0xb3c079879e8ff3 0xf4c17a479f85a2 0x70435143d187a2 0xbdc25f82f08ff7) (w 0xbde2f3854885e3 0x198225fc4c709dd 0xbca2a4c6510382 0xaa42f3c4e30466)) (q (w 0x1ffe07a83c08ffb 0x93a400c727057d 0xb421cec39d073e 0xfec1dd439f81f2) (w 0x24293855e9007 0x138c17945278232 0x201e11882f2900b 0xaea2fbc6130bed))) (q (q (w 0x3dc16848098972 0x203625c84349017 0x1642130c0a704c1 0x149400445918c26) (w 0xa740df85288a4b 0x1edc2a9480f853e 0xbdc04345538012 0x127c20a844885ef)) (q (w 0x14461d585108f6f 0xd8210fc4d5043d 0xd2c21443618692 0xd6e1a3835a8853) (w 0x802202c3ab0809 0x134033420180a2 0x19e1528796809b 0xd7a077c04701dd))))))) (q (q (q (q (q (q (w 0xcfc1a9435f8096 0xeb61a183ac86a7 0x7d20f9c04903e5 0xaa418d40498092) (w 0xc6e24587ce83eb 0x1da226ac2a905a1 0xa943cc47698696 0x1e6615487a88f2f)) (q (w 0x22297c52f0011 0x151c04340098a5a 0x150e2a180868a5b 0xe42043c54b010d) (w 0x170c1d643918b82 0x11962f28464875b 0x119225dc5f90975 0x17c42d844658c26))) (q (q (w 0x152e2f885e28a8f 0xe422d8c5f10bdd 0x17542d943918be2 0x16be2fe85ae8b67) (w 0x160225dc5fd0975 0x168c2bc45818b46 0x150e2ff85428af3 0x1592292c6010a49)) (q (w 0x17ec2d345658c02 0x15462fd85508b47 0x15b22b5c5fb0ad5 0x17ec1d6456d8bf6) (w 0x262e48008875b 0x14ba043c5c9010d 0xd2c00e452f8b2a 0xd1e1a3801c8697)))) (q (q (q (w 0x721bcc3790039 0xdfc00e43498692 0x1656350801c86ff 0x722d3c68d0039) (w 0x1b8c00e45c18dde 0x172633a801c8b87 0x722eac6e70039 0x1b4c00e45e38d62)) (q (w 0x17be32e801c8bcb 0xe1200ec6eb0039 0x441c240198032 0x6e00d83848023) (w 0xd7a1c2c63b0709 0xd821afc3a30682 0x14c1a443618752 0xe1631e83848693))) (q (q (w 0x169a2cac62d0b29 0x19342e045a78c52 0x170e32085c28b83 0x17522e4c6250b91) (w 0x18c42f145d58c8a 0x179631c85e48bc7 0x722f7c6210bdd 0x13343d8401d8c92)) (q (w 0x8cc00c85e48be3 0x8cc00886d70462 0x12040e345f98dae 0x148429485690b76) (w 0x148601d807a8903 0xdfa2b4c347076d 0xac417c41238246 0x48e272837f0246))))) (q (q (q (q (w 0x17ee33481c10cf5 0x48c2fec2af05f1 0xbc2091c3d309ca 0x17fe11e8093023a) (w 0x17fa300c4750d21 0x2a2145c28b0526 0x1384179429380c6 0x14a2309c2a9063e)) (q (w 0xdfa312c29d053e 0x1302316c2b1055e 0x13941ec463b883e 0xac42f3801887b3) (w 0x8c4402801a8bcf 0x10424a82528c7b 0x3cc26a449586b2 0x1356188833d0e1a))) (q (q (w 0x1906139846d0eb5 0x19161f2817d0255 0xd7a324c27b0959 0x17b22a6c3a30a9a) (w 0xda232ec4ad0fce 0x172233ac05f078a 0xda2346c01b0032 0x6436146a180be)) (q (w 0x9d419746b18036 0x242be82268da7 0x1b8e2a385588013 0x40a373c7e306d5) (w 0x15e42da46eb8dc6 0x6400885e48ddf 0x442f147a98036 0x1b7a3d8c01b0032)))) (q (q (q (w 0xdaa3e7c51d0a32 0x204615d88058fe2 0x1ae13b806b0481 0x9de02c81810205) (w 0x204e1fe83ff0eb5 0x1584113811905d1 0x46604382f70afa 0x17b2174c0110d61)) (q (w 0x127c28542f78b5e 0xd741b245618986 0x18442b0457d869a 0x18462698303065e) (w 0x1582358c2df065d 0x174c2f9481589a6 0x3e420283ba902f 0x206e3bb84a89033))) (q (q (w 0x10d240ec183066d 0x1ad43d8481f837a 0x1ec6140881c8d6b 0x1dd42d6482185be) (w 0x1c3c2cc881c9047 0x1f8430348258e4a 0xc1c29647e185ba 0x6e43ca4827860a)) (q (w 0x206640c83be9053 0x1c92415c76b0661 0x15d410a479b8f36 0x1fee0dc87fa905b) (w 0x20aa346c0110d19 0x1ea2415c7250606 0x3b416b46d78dae 0x14dc29947a983e2)))))) (q (q (q (q (q (w 0x148c29f482f8b16 0x90411f806f0446 0x20c63b582b68447 0x121e26b848709f9) (w 0x2460488089052d 0x14323a5c49f0e95 0x3b407e48338616 0x11ac20b8434906b)) (q (w 0x127c2618508906f 0x209614088249073 0x153240bc8170955 0x12ec30b483b87fe) (w 0xc24251850a8c2f 0xffc419483d89a6 0xd142fb483389a6 0xe9428443438686))) (q (q (w 0x52c286483f874e 0x154c077414b8292 0x154e24784fc81df 0xcba420c6a90e02) (w 0xcc2137c26f05fe 0x1042421c1710602 0xd2c2604845874a 0x21261d384aa908f)) (q (w 0x1b4a425c2a10589 0x5f419846d38606 0x34407186c2909b 0x6ce0d9843481c7) (w 0x213e13c82810d39 0x214626b84d90dad 0x214e1818281065d 0x7242ac1830661)))) (q (q (q (w 0x1bdc00d80110032 0x1ea63d482128def 0x84a42bc0490425 0x10fa0cdc2150336) (w 0x1ea408048598842 0x216e0bf852c8f53 0x1bc4370863f0eb5 0x6ce20c81b290bb)) (q (w 0x102a42fc3a7094d 0xe7c3864861874a 0x6c42924863867a 0xa9c2f748658a8a) (w 0x21a6024820e90cf 0x1d6a435c57b0a89 0xb92436c6230ce6 0x21be1808331028e))) (q (q (w 0x20ea438c417103d 0x102c1388283093e 0x174c1b484ad094e 0x182c30685af0b62) (w 0x1cf241dc4eb0c12 0xa84163473d8502 0x1d8e3b1840a90e7 0x21d623e82790f45)) (q (w 0x1e2a43bc483103d 0x1c9c15b48798e4e 0x21ee23a81c109da 0x1d36276874d094d) (w 0x21f638c860b09d9 0x1d8416281cf01c5 0x13dc2e740e38542 0x22063a384a690ff))))) (q (q (q (q (w 0x208c1b548838a12 0x1d563aa84f4910b 0x221e15582ad068d 0x1ef2238c47110e1) (w 0xc5c16782d103fe 0xed41cb83b28f7b 0xecc01f835a90e3 0x36c1d948898762)) (q (w 0x3f43f9840c9117 0x1634446c55b0ba6 0x110422d488f8576 0x21960df88649123) (w 0xb3a3d0c2a90f41 0x7543e148938542 0xac408f82f4912b 0x201e1578806912f))) (q (q (w 0x12b444cc5b10b39 0x43a44ec3331137 0x5d4198489f82d6 0x12ee25d86089143) (w 0xcda451c359068d 0xa9445141118222 0x228e16383b5054e 0x14ca44cc899066d)) (q (w 0x1742452c2df0502 0x72c36145478a8e 0x6b443948a783b6 0x22ae0bd80fc9153) (w 0x12ac19a85070821 0x13dc2d8859b0b9e 0xa0402f81030ab2 0x15661e282df0306)))) (q (q (q (w 0xdaa456c2790a65 0x221421c48af8b66 0x17862f08446910b 0x12ac109844306d1) (w 0x115436583c500be 0x195c445866e8427 0x12a2221c18302fa 0x1dac15c44a988f2)) (q (w 0x22c62f084aa9117 0x1ee2459c17d081d 0x30c2ab48b58382 0x1d1422882d4916f) (w 0x22e61e2865701ea 0xf1445dc7450cad 0x22fe31a8361117b 0x101406f83eb0765))) (q (q (w 0xab415581690692 0x114407a82d3077a 0x22e41e288bd0cae 0x42a45ec519117e) (w 0x22fe06f83b5006a 0x872211c4230981 0x12ac0d6805504d2 0x16cc2d8843706d6)) (q (w 0x185430d86190eea 0x168c1af83688c2b 0xcba460c5bb00ba 0x230e140861d0b42) (w 0x4341ae805506d1 0x195c0b580f50782 0x16842d786b1066a 0xfec25585f50bda)))))))) (q (q (q (q (q (q (q (w 0xf0614086cf0a1e 0x204c2a6834f06c9 0x15406d810e918b 0x16bc463c35f06d2) (w 0x16d405d87849193 0xcbc464859a8f0b 0x195c337852d0b46 0x5d40c1817d030a)) (q (w 0xa0431986c502d6 0x230c1e0849f0946 0x147435f86cf117a 0x230446248c98a32) (w 0x104423b83c707fe 0x16c42e984ad0826 0x166c2ce859f0b5e 0x128c24e88c9066a))) (q (q (w 0x1b1446183c1093e 0x22f436786330d82 0x147435f82810a32 0xfec3ff86568783) (w 0x1d0c2d0850f0d62 0x127c25585e90bea 0x1b2422a86cb06c2 0x1b3c31a82810782)) (q (w 0xf0628c851d0d7e 0x17a43a188030a1d 0x10ca3ffc49f0956 0x11dc1a785b90eee) (w 0x133c40948c1882a 0x230e24f85610a1e 0x102c464c3db0761 0x11ac30a8813069a)))) (q (q (q (w 0x16c422484a703e2 0x186c30c85d30a96 0xa1413988c11186 0x127c26184150ffe) (w 0x116436583610d92 0x1b141e0868708ae 0x1b3c31a86330d82 0x146428e86bf117a)) (q (w 0x104419584aa8783 0x186c30c85d30b62 0xa1440b84108657 0x60c45d4449830a) (w 0x12ac2f985d30822 0x1b2422c86870502 0x1344224875b1182 0x1b141958509099e))) (q (q (w 0xc1418386330d82 0x11041b084c3093e 0x11041b088030c6a 0x1afc1e088bd0c6a) (w 0xcae28c86cf0a3a 0x11ac23281b30449 0x23142bd841708e2 0x61419b42258a8a)) (q (w 0x1dd42d782250893 0x17d42f585ed0b42 0x140428384ab0bd2 0xc1c31986c10d8a) (w 0x19ba112c281060a 0x60c0be8657118e 0x16bc2e9841102d6 0x1a1c11285ed0be6))))) (q (q (q (q (w 0x1b2c22a86c908ae 0x209c2d188bd0656 0x1b3c31983c10d8a 0xc1e28e86bf0a32) (w 0x15dc2d9835f06c9 0x10b42178049041a 0x1262b685a30832 0x10dc15b83510c49)) (q (w 0x19bc07186ab0382 0x1b2431986c102fa 0x1b2c22b868708aa 0x83628e86bf0656) (w 0xd4620887590bad 0x11e434d8049041a 0x1c3c3ba8307095a 0x1a1c1128281060a))) (q (q (w 0x1b2c22a86c908ae 0x1b1441388bd0656 0x146436786330782 0x110a024c51d0d7e) (w 0x1734208840b07b6 0x115c34382250092 0xcac36584550d92 0x147435f88bd0782)) (q (w 0x12b2024c5190d9e 0x16c410a836b0862 0x173c2e885790b5e 0x61402e84110bae) (w 0x1a1c14082250092 0x1b2c22a84570d92 0x1afc45e86cf0656 0x1261e085190a3a)))) (q (q (q (w 0x1b22106c54706c9 0xd6a112c6ab0382 0x1ba183c03f06f6 0x212a037c5430a7e) (w 0x195c355832b81c2 0x115c34382df05b2 0xf06024851d0d7e 0x1a1c35588a70ec1)) (q (w 0x3dc32b82df05b6 0x18d41b083bf01ea 0x147435f80490782 0xf063a984108093) (w 0xefa20cc88b10a9 0x1aaa216c63506c2 0x10d40d681c10ec2 0xa0416f8212885f))) (q (q (w 0x16bc3f384590d0e 0x84e2ce85b10b36 0x10d4218c58709e9 0xd82221c873035a) (w 0x18d407a83bf1172 0xf3c1ad83b088cb 0xc64202845506f6 0x11941de842d117e)) (q (w 0x146c1e2865701ea 0x145c1de43198d7e 0xab415586c288cb 0xef445f851705a2) (w 0xf1432b851f01ea 0xc660248319064e 0x11c6261849f0fdd 0xf9435580e30cdd)))))) (q (q (q (q (q (w 0x21dc27a81c10d36 0x17ac3ba8721086a 0x146c35f8281095a 0x11d425a84c70d9e) (w 0x102a071c0490d9a 0x432267c4eb0e9e 0xce418b86c300c2 0xb4c16a82ad0556)) (q (w 0x18d41df842d08a2 0x1e8a216c0f50d8e 0x1a1c23a828101c6 0x1b3422a84570d92) (w 0xd843a240e38092 0x10b435f80e30c6a 0x14063ae87b2885b 0x1402283c3270a3d))) (q (q (w 0xd34464450188ea 0x1c8421984f50a7f 0xfec20885cd0eea 0x1b2423a84150776) (w 0x1b3431a845906c2 0x10ba2a1c6cb0092 0x1dd43648475082a 0xa0419b85990426)) (q (w 0x1b2c2a1868705be 0x195c18c818301c6 0x38e02486cd085a 0x1e8a109c74f09e9) (w 0x139c260442f88ea 0x1b0c1bd837d084a 0x394069835b110e 0xf941d883b30cde)))) (q (q (q (w 0x116c23a883b07b6 0x131c31a86330d92 0x139e34386cd0d9e 0xec430d834d115d) (w 0x20641fd83cf0a12 0xd8424f84c30776 0x17c27384550d96 0x195c18c86350d0e)) (q (w 0x12436684c7085a 0x38c35f851b0d9e 0x16e41fd87488633 0x11d424f84c30776) (w 0x115c36486cb06c2 0x131c31a831908b2 0x38c35f851b0d9e 0x1d32024c0490d9a))) (q (q (w 0x119c11c40e3893e 0x75c03b82530492 0xc663a884ee8473 0x10b615f880f0571) (w 0x119e251849d0eb5 0x1d6c273c4c909d9 0x139a2a1c2730c82 0x128425544e788da)) (q (w 0x10e43d6887c8943 0x13d22bbc2d90382 0x11d445a45d18f12 0x186e40682b68c2b) (w 0x2fc15c46338eea 0x151429685250c4a 0xadc06286248c6b 0xf6c1d9469b8ef6))))) (q (q (q (q (w 0x22a2361c0bb0d83 0x9fc22446c58176 0x81610282b684ff 0x13b41c683dd0b75) (w 0x132c277444989de 0x10cc41183648e93 0x12b417b836a8e9f 0xae436184ee8ea3)) (q (w 0x1d4e1a688848d87 0x15923acc87f0201 0x19022b2c3dd07c2 0x2fc292464188f6) (w 0x161c3d9475d818a 0x132423984ec8ef7 0x6440c4809288e7 0x1eb60e084388993))) (q (q (w 0xae23f7c1b70a51 0x189429280c18182 0xafa292c1b7038a 0xec405d834d0f06) (w 0x3cc08647838766 0x2ec40484368fff 0x20261d883b3069a 0x1e3a1efc3df0e91)) (q (w 0x3cc16a47498f7e 0xa5414683170126 0xa7c05f82ba851b 0x74c3b8478f8382) (w 0x99413381aa8ee3 0x136c27286f68357 0x17c1e2810284cb 0x55e0ab87c084cf)))) (q (q (q (w 0x1f0614082d9065d 0x7a233cc6790d19 0x131c2df41e9855a 0x1a361f283188b7f) (w 0x2036006801703d5 0x19621a4c2ab0691 0x1942407c2d905ba 0x203e407868905b6)) (q (w 0x43240bc45106c1 0x94a411c1090062 0x10e41cd8399035a 0x18161a6835b0c0a) (w 0x15e06280570205 0x40e0c182df04cd 0x4ac27881150c81 0xb6c2f24115850a))) (q (q (w 0xb6c36e412b8bc6 0x19063fa86bc89e3 0x1ee23dbc4c30f6d 0x3541a347f588ea) (w 0x1792413c3b30762 0xcf242ac2ab055a 0x9ec35148858992 0x9ec35248a78db2)) (q (w 0x146435448a98db6 0x1f3c36e48af8d4e 0xbd245ac8af04f6 0x1dca45cc4db0546) (w 0x76c2e042a5854a 0x133402447738396 0x72c0ed88669177 0x1b62433c2cb058a))))))) (q (q (q (q (q (q (w 0x8da45ec6b705b6 0x24c2ff815f03de 0x7dc442828f052a 0xc4416882cf03f2) (w 0xb6c36d415f8552 0x11f43d941ef8d72 0xa5615585bc846f 0x16f623a887d0fe9)) (q (w 0x11d42de88a90f45 0x229c23e87a28bff 0x226a2ffc5ff0d46 0x60c43ec33308f2) (w 0x22d436e86ff115e 0x84e1098412910b 0xeea453c17b07ca 0x17fa454c2950a2e))) (q (q (w 0xc7c0248885099a 0x8640ea82cf05fa 0x146c28c84ff035a 0x866150845708b2) (w 0x174c1e288030821 0x60c23a84ed0c1a 0x22161e288a68bff 0xb4a10cc2190ec1)) (q (w 0x4aa45ac04f00a2 0x2e009800b002a 0x4aa009c4f10d75 0x115c00583611152) (w 0xd6a095c51b0432 0x13c61da83b3072e 0x230616d88a70ce1 0x12435684cd0bfd)))) (q (q (q (w 0x34c168831f1182 0x4ac15684f10162 0x11d40058361078a 0x146400988bd08ae) (w 0x2e10c851b08b2 0x4ae46088a70cd9 0xd341ed84310865 0x1054218c3b50766)) (q (w 0x4ac07285ff88ea 0x7bc00583c508ea 0x146400988bd08ae 0x2e10c851b08b2) (w 0x115c33085ff0cc5 0x4ae28c866508b2 0x18342e98803081d 0x8662e884f5065a))) (q (q (w 0x34c07288a90bdd 0x11d410c83e50c9e 0x116422b866106c2 0x4ac28c86650c42) (w 0x2e005851b0cb2 0x4ae1f2817d0425 0xb52109c5e1094d 0x227210cc04f00a2)) (q (w 0x131c284432d8306 0x188608f81428bc3 0x222244ec3fb0ec5 0xeec40c837b079e) (w 0x116422b8361114f 0x70c23c87b89153 0xb7416f8766917b 0xf6c3a983b09183))))) (q (q (q (q (w 0x131c31782091076 0x1c842d4475388ea 0x12b41a685eb0762 0x1adc23a87530ea2) (w 0xb7402f83c508aa 0xf5440c45a9898e 0x13fc2d483610776 0x1d4e46082dd0c62)) (q (w 0xf3c1bf83590761 0x13041dd88190556 0xec2461c63109fe 0xeec40c88c7879e) (w 0xefc07b88c30876 0x80c27f845b06c2 0x2c41a548c38c62 0x232e1d883b3007e))) (q (q (w 0x230416e85a91185 0x3942f145a98ea6 0x230626d84fc8ea7 0x1a1431884ff1151) (w 0xe7c04948c38b52 0x5ec346439f862e 0x233e23a874c919b 0x234e24f88d1898e)) (q (w 0x22f446ac7770b71 0xb341e148d788f2 0x236602788a88787 0x236e0278053077d) (w 0xec246ec4ff1152 0xc1e1d98819060e 0x12b43ba82690c09 0xfc1b284750b5a)))) (q (q (q (w 0xec41ae8695069a 0x17b41d983070a3a 0x181634883c509fe 0xc1e183857d0761) (w 0xf1427f86050b5e 0x23122bec0fb101e 0x104c24e84a30302 0x16bc2d885d3094e)) (q (w 0x1824305860d07fe 0x131c23a84eb099e 0x147434a4605878a 0x15f41ed8605118b) (w 0x203c34586270d1e 0x15f6448869101f6 0xd6446fc8870981 0x20641d883d50876))) (q (q (w 0xf3c40c48e18776 0x23861dd88e111c7 0x18a427f844106c2 0x115434948e58afa) (w 0x230c46e857d11ca 0x2204287457d8b52 0xc4415482ce8a1f 0xe8409a81248b53)) (q (w 0x90c12382f50152 0x1cc00680410066 0x1ce23a85768067 0x1702121c2df0e79) (w 0x91e37d801b0032 0xbe22bbc72709e9 0x1b8c080473d8466 0xcdc02a889e8dc7)))))) (q (q (q (q (q (w 0x15d62ba82b69103 0x91a0d3c1a70401 0x14b2100c6fb0022 0xcbc19b82ff030a) (w 0x1dc08f85c0848f 0xd8237dc145027e 0xe6c290436180a6 0x99627182648a43)) (q (w 0xba240bc051102d 0x12c2a642e98d8e 0x128613884a08a9b 0x1df2363c2dd0f1d) (w 0xabc31e477d916a 0x1e3e33b886c8c7b 0x204a11cc00f0471 0x130c3a54813874a))) (q (q (w 0x119e1d384668e97 0x106224ac03b0929 0xa142a1441985b6 0x125c1be849a8a87) (w 0x126e16c8852892f 0x45224ac3570929 0x4841ec4115899a 0x214e090814287b3)) (q (w 0x6fe0df81b10a51 0x13d2436c3dd0eb5 0x6a4465489f87c2 0x139426083cf05f6) (w 0xeec40c804f0a22 0xbd20d4c2a9077e 0x230e27282fb8242 0x17f246ec22d0491)))) (q (q (q (w 0x16408045fd89c6 0x97428440598302 0x1dc12945098a1a 0x8d611a85fc91cb) (w 0xeca397c1e10e5d 0x127c40d48e78176 0xc4e18982f09037 0x104c20581811025)) (q (w 0x9c440948e98946 0x18b43d348eb8506 0x18923d3c12109ca 0xa8c16240c7818e) (w 0x1c843d582b891db 0x1d742a248ef8e1e 0x13b207fc05901fe 0x5e43ca475d895e))) (q (q (w 0x1f7c29948f18186 0x1b64344880f08ea 0x1f7e32c86ad0dba 0x1ada479c4750871) (w 0x1c3c3ba88f3057e 0x23d42b888a491eb 0x1954039866091eb 0x1cc16f88f480e7)) (q (w 0x23cc38d82be80e7 0x1cc3428691101e 0x1c3c3ba880880e7 0x1bfc00988a50ae2) (w 0x1cc34a86650d76 0x724134870d0fbe 0xd543f5824f035a 0x39c1d8834d0732))))) (q (q (q (q (w 0x1e408e80bb01b6 0xbc426d887107e6 0x3c3d388070c7a 0x1302039c231002a) (w 0x694130814105da 0xe5c1cd87eb049e 0x54007835b0732 0x6a130c231055e)) (q (w 0xec41f981370bfa 0x3c3d384f104c2 0x9860398231002a 0x10fc1f984890035) (w 0x18f621081d10762 0x17f412881610e59 0x18f41aa801b0912 0x9840e884210356))) (q (q (w 0x3c3d382af00e6 0xed2039c231002a 0x6a0d5c3b1026e 0x122c00d42618922) (w 0x122413045fd8926 0x18f6140868484c3 0x200a1d0c3f30741 0x11c441c871b86ba)) (q (w 0x1772238c71f0e86 0x7f416745dd87b6 0x1c6430487ca8e5b 0x1ae23d3c58b0e26) (w 0x1ee23efc6fd0382 0x54407e48099036 0x13f422c849882a3 0x1cc26d801b07de)))) (q (q (q (w 0x13f41cc83b09037 0x1302438c4db07ee 0x136c438881b084e 0xeac1dd481b855e) (w 0xeae40d83a98752 0x239240dc0e71095 0x9d440e487183ae 0xb260f082c891cb)) (q (w 0x12aa479c1b9057d 0x36416548f591d6 0x228e21e88a281b3 0x228a47bc3e509e9) (w 0x1d9440a48a381c2 0x1f4c15e47658606 0xa0416e835091f3 0x31c15f43518306))) (q (q (w 0x23ee0c7833c818f 0x13d247ec47d09d9 0xb9a1f3c47b07ce 0x11ec27a48ff844e) (w 0x227e23d889e9203 0x38a481c2730c69 0xa1419b40e3898e 0x6dc31a4185830a)) (q (w 0x241e15482f2920b 0x19e2169c2a905a5 0x19e61fa83eb07e2 0x19fc1f983ed0ded) (w 0x1e3c1fa86469213 0x204e1fe83ff1026 0x242e25784b310f5 0x20c62598831066d))))))))) (q (q (q (q (q (q (q (q (w 0xa040c183db0fc9 0x239c2ac47e585ba 0x239c15c45598fca 0x2422486c4b30fcb) (w 0x1562487c38307d6 0x222c1214559878a 0x222e16e84b30186 0x15d625985750429)) (q (w 0x24462588479103d 0x70423a871d0575 0x1c0a489c4b10966 0x237a48ac4550a3a) (w 0xec433e80e50876 0xf541e788cd0766 0xeec40c804f07f6 0x11541b083c5077e))) (q (q (w 0x130c27f84af122a 0x233422a86da919b 0x1042466c5590986 0xa0c3ad85d302e6) (w 0x140c24e84a30c1a 0x1ecc3d183e107ba 0x17c257883b0e9a 0x1e141d944a3878a)) (q (w 0x223a281c4b3060e 0xfd433880c302f6 0x1b740e0850307b6 0x233416e84b30db2) (w 0x140e27f8559078a 0xaec0e0851d0dfd 0xd341b585b50b1e 0x12cc1d983b10176)))) (q (q (q (w 0x30c0bd87348f0b 0xc4422881a88e6b 0xd3c40941a98b52 0x10dc205828304e2) (w 0x15e43ba85cf0a66 0x1a842da85ad0b5e 0x242440c845d06ba 0xf1427f84b1121e)) (q (w 0x70439a86e907b6 0x1e14259851d0dfe 0xf1428182dd119a 0x17741d9434f80be) (w 0x244c23a80bb086a 0x12bc36c81c10a07 0x1fc448645dd8962 0x23d2183c4ff060e))) (q (q (w 0x16c42e9840b11d2 0xf6c3c5860b0c1a 0x128c23d846d060e 0x1b840d483c50092) (w 0x13fc48586f10c7e 0x23341a785590bba 0x140c37e41a985ba 0x12c425781a90fbe)) (q (w 0x233416e84c30566 0x116437e41a9869e 0x115434843078d26 0x128e0d4834f88ae) (w 0x1a5426d87250d0d 0x1d3c2da86010b1e 0x113c26083c506ca 0xd3405d84b108ae))))) (q (q (q (q (w 0x2064029888706ba 0x128c215835b06f6 0xecc1d8803f09fe 0x14e159857d0352) (w 0x1a4c1b088d9077d 0x13fc26181a900a6 0x22342c682b880a7 0xfd433480c302f6)) (q (w 0xf142be86050d2a 0x12cc347868b0c4e 0xf6c0d484c30566 0x115c0d48053069e) (w 0xd8447183ba8353 0x14c27f81a906cb 0x6a626d855280a7 0xec4251c03f0765))) (q (q (w 0x3f43f984108a07 0xee61a683b88ab3 0x1ff42f38011108d 0xe1442345dd8752) (w 0xea41e880190022 0xe7401e814487a3 0x10d21cec0790492 0x49a21ac1c108ea)) (q (w 0xf4e09e814507a6 0xada2f3c48b0401 0xfd442046a18e3a 0x222c41886810382) (w 0x8ec02981830502 0x24e1d480928e3b 0x1e6211ec3a90479 0xea40ad47358752)))) (q (q (q (w 0x1df61d4877c82b7 0xc823c2c3a90f3d 0xea418b43218752 0x13561d484d4862f) (w 0xa2a00dc3a90035 0xea4386428b8752 0x661d480188e1b 0x218a008c3a90021)) (q (w 0xea43de47998752 0x13261d484c88f3f 0x57a1cfc3a9073d 0xea4146415f8752) (w 0x55e1d48156851b 0x17f2130c3a904c1 0xea419145fd8752 0x1ce1d480728647))) (q (q (w 0xea610f84f90765 0x140c1d8849306b5 0x1a0a3dec3f509fa 0xcc23efc7790ff6) (w 0x1b0a1e0c1830782 0x1664361c70f0e42 0xa0425784b3103a 0x12bc25986c28fe3)) (q (w 0x183c05d87368d87 0x18043ae87378862 0x1d7625884b3069e 0x15d23f9c3f10dad) (w 0x8422bac1b904ea 0x16cc29b8369088a 0x12cc15b858d0b16 0x111613d881c8423)))))) (q (q (q (q (q (w 0xea42ba871d115d 0x1c1c16e87cf00be 0x16222bac0530d2e 0xd441fd83bd01da) (w 0x60c140805f078a 0x146c36e86950026 0x4e15985750a32 0x15d61d8834d06d5)) (q (w 0x206436183cf0b5a 0x1c0422a83610776 0xb7425784b310f6 0x1a5c02983c500be) (w 0x221a38ec01300a6 0x173420847fb86b2 0x204e1dd83fb0d86 0x11543ae483186c2))) (q (q (w 0x60c3f883c51062 0x12840b980fe8ebb 0x1b0c2aa85eb0202 0xefc10880ed0362) (w 0x1b6422a83610db6 0x18dc43d805f078a 0x1d7436a86d10d12 0x203c00984af0966)) (q (w 0x4e07d871d0a36 0x18d207fc64d1151 0x210c1e0881d04aa 0x1ff421b8049036e) (w 0x22bc1da8909069a 0x22f405d80c300b6 0x14ec3ba80fd0202 0x175c2e685a10b1e)))) (q (q (q (w 0x12c416d81830822 0xf1437a86e90c8e 0x116437f80ed07f6 0x3dc00e8503003e) (w 0xeec28b8295077e 0x146422b870306c2 0x406029801301fe 0x1464080851b0db9)) (q (w 0x406009805301fe 0x14e009805301fd 0xd84080800b1025 0x60c07d805308ae) (w 0x140a07fc3c50026 0x11d42f284cf07b6 0x145c36c80f7052a 0xeec22c83bf07f6))) (q (q (w 0x12bc22b8361078a 0x4c02980ff0a36 0x12bc29e40138202 0x138415484c080a7) (w 0x40605880ea81ff 0x10d2108c7a7056d 0x442ea44358962 0xd1a21bc0190036)) (q (w 0xd541c280190036 0xab41a4435586b2 0x56404e81968693 0x2422250c13f0286) (w 0x137431d464d8cf2 0x1442d446c386aa 0x241415b415f82be 0x199c26186628e3b))))) (q (q (q (q (w 0x3d41b083be8ebb 0x1154409c75d0fe3 0x1f6439a48318026 0x11441a487cc8fb3) (w 0x1f0241dc745117e 0x16c42cd84ab0a0a 0xa0415b858b0e26 0x199c32c880f0a92)) (q (w 0x141600984b30ca2 0x35c085802f0285 0x22c1e78823032a 0x14440b48325080a) (w 0xb541698349077a 0x3d41df84510f9a 0x20c422d88310a0a 0x5a64858660805f))) (q (q (w 0x1d720cac0f51075 0xd82282c01308ae 0x20c61df875d88ae 0x1416282883b81ea) (w 0xba420c4570db5 0x5a4332402f8a0a 0x5a60098651101e 0x21b2282c2810955)) (q (w 0xcdc277825d0292 0x182428287c1030a 0x162c38985b10b36 0x218e14082d9095e) (w 0x1d14228846505a9 0x115428c816901ea 0x221c3614451805e 0x236c1da840106b2)))) (q (q (q (w 0x218c15c80bb0776 0xd843d1847b08da 0x196c32f84af0966 0x199400982810c3e) (w 0x14640098651101e 0x1fc40b444018fe2 0x19620b4c5190802 0x4c22881690fe2)) (q (w 0xc843c24169805e 0x11d439b4321916a 0x199422c866100a6 0x4c25884b30016) (w 0xbc0b4883b0a32 0x14e27087d8805f 0x170a0b4c3ed06a9 0x100600880190036))) (q (q (w 0x1dea228c0190bdd 0x199221ac43508ea 0x13c2232c013032a 0x1942258c3b5006a) (w 0x4c3338661086a 0xd2419c8822886b 0xefc40b87cd05aa 0x115c232843501ea)) (q (w 0xbc22a851b0a3a 0xbc009851b1026 0x64c0c580928027 0x10d62708896805f) (w 0x16da232c7bf09d9 0xe142ee44b386b2 0x4400d84508b6f 0x354074884688a3))))))) (q (q (q (q (q (q (w 0x1b0e073879c8bbb 0x1ad2211c4d70845 0x13c239bc3ed07e6 0x1e16163877b83b6) (w 0x1efe0e781df0b81 0xb643dd876b0da5 0x9d441446d38372 0x32c06b801c8fb3)) (q (w 0x126c3b587ba8197 0x31c15b40d785b2 0x89a24dc1bf018f 0xb9c20b82ff10d6) (w 0x105e2c885f705ca 0x69a346c17d0d19 0xbcc16781a784c6 0x20ac02442638552))) (q (q (w 0x72c0ed85e48ed7 0x20a614880929027 0x20ae0e4821d0512 0x1d12431c26502b5) (w 0x2843be43498692 0x3d4050c10b0212 0x21ae20a88768efb 0x302436c3e511dd)) (q (w 0xeca060c49b053e 0x1fca24dc4230cf2 0xa04308467987d6 0x1fce07082c48c23) (w 0x1a8625b84b50d41 0x23c10c82d30649 0x1460278051011a 0x2192046c0df0bc9)))) (q (q (q (w 0x23cc354408f84de 0xb4e39286cf00e6 0x1512432c1950fe1 0x74c2d345658aca) (w 0x47c05c41e583ca 0xee01d835a90ef 0x62445c4d30091 0x2236158811f0e7a)) (q (w 0x1cfa092c1610249 0xe6424c4161855e 0xbcc09282f88933 0x236067808c824b) (w 0x1eb21b2c3650765 0x223e23a84eb0b0e 0x1922454c28911b9 0x149406348bf88f2))) (q (q (w 0x2222063c5450a5a 0x23361bd852587d6 0xefc22c8167080a 0x1e1246cc75d0776) (w 0x10123c2c2c703ba 0xa4403d415d82ba 0x122c119831b0496 0xa9c06682c680f7)) (q (w 0x5be0b780c6819b 0x36606c876d0f7d 0x143208dc55f0235 0x13f22afc4d107fa) (w 0xaf23b6c3f70926 0x4842db47bf896e 0x1cc15487fd05ea 0x92a2dbc4db0eda))))) (q (q (q (q (w 0x2292125c48b0466 0x11142cd87e70372 0x198c22b865091bb 0x238e2ad855691bf) (w 0x23a632c82b30af9 0x16ea47ac48d09f9 0x124c36b4905893a 0x242e010806e9213)) (q (w 0x14401e81a1108d 0x22e442580b30ec2 0x12415184db05e6 0x23d2028c2fd0606) (w 0x3dc1de43f787ee 0xb4407b85a69173 0xb0c162803d039e 0x195244ac2a3112a))) (q (q (w 0x128405c48f58afa 0x73c2d340b9823e 0x1652250c68303be 0x12840ea81cb03b6) (w 0x7760ee81e483ab 0x79633481db0b91 0x12860de84791011 0x5fe0bf805b0b11)) (q (w 0x223644684e30031 0x243641f87471091 0x1bda14bc22d052d 0x178a17dc26505f6) (w 0x51409f8077023e 0xd1421946f780e6 0x66c42b490f867e 0x5c60b8885a90af)))) (q (q (q (w 0x5ba42dc19f0b85 0xcbc198828504e6 0xae20b7c5a10b1e 0x19410e4913853e) (w 0xee1cd803a922b 0x1cb2027c04f1195 0xac443b439b8556 0x5600a882a8e5b)) (q (w 0x242a37dc0730df5 0xdf403d482b812e 0x86610c879880f7 0xca1bec2db0d35) (w 0xb6c47840338112 0x1a6e16c87d88113 0xd423ccc0451055 0x9e42504351878a))) (q (q (w 0xce1bd80328943 0xde18d803700f5 0x211a03dc4ff0a0d 0x5c23ecc0110036) (w 0xb7c3d488570ada 0x13fc19380508f53 0xb7c16d868480a3 0x211e07a86649057)) (q (w 0x177242bc4e900f5 0x23b439f84db034a 0x5f43b286570f86 0x22d414086c30c9e) (w 0x3542f747658542 0x21f432947c381d2 0x1f0c425487780ce 0x193c330817d10ee)))))) (q (q (q (q (q (w 0x198c14086c308aa 0x215c33280510eca 0x115c33146c38656 0x194422c866111a6) (w 0x1d9446c86648ecb 0x1fcc36184ff0ca2 0xfb444646c38542 0x2e605c876587e6)) (q (w 0x1fce06980e50bdd 0x230243bc8c308a1 0x35c404865708d2 0x198410185490502) (w 0xfac1b088189013 0x202627f86631012 0x17d42f5858f0c65 0xb6427e8469095a))) (q (q (w 0x35c32b84db0502 0x18ce33082030a92 0xfc41f5842308a1 0x35c32b82a90c66) (w 0x35e10185491012 0x193c24383f710ed 0x1f0419b82fd02fa 0x136c25585f50b42)) (q (w 0x127c30886570552 0x198a1fbc2d90502 0x35c1fb845188aa 0x141424f845087ef) (w 0x5f419b859d0b62 0xa041fb83f50c9e 0x215c33282d901ae 0x13fc46c40d78caa)))) (q (q (q (w 0x35c32888570cca 0x65435c40d78d86 0x35e43280d687ef 0x1fc21dcc0bb0771) (w 0xd541d844518882 0x141627184e5090f 0x10ee1d8843b0981 0x12ce25983b1110e)) (q (w 0xec1ad83990499 0xd6e2418748849b 0x1fb22a4c0e70595 0x34c1a346118546) (w 0x1ac2319c3b10a06 0x1ac614086750fc6 0x72361c503104d 0x4423a4c73901d2))) (q (q (w 0x1e4c19847e384ea 0x1e4e16d81790186 0x12e025804506d1 0x1eca1a1c3430b09) (w 0x3940a247b388ea 0x18ce31983b29013 0x10b23dbc1f10f6d 0xdf4413c1bf017e)) (q (w 0x215e401883886fb 0xb6c1be48778e86 0x21f6272835486fb 0x140c2608421068d) (w 0x2c41e784e50762 0xd941df83bb1032 0xd9646d82a906c2 0x1f8a1e7c8db11c1))))) (q (q (q (q (w 0x70c1ad47e3837a 0x2066271863a86b7 0x23d2397c2a10e5d 0x22d607d82db00a2) (w 0x1a1435b805f0fc5 0xf143d448cb8306 0x90c2cd84f70fce 0x10a4336863d0882)) (q (w 0x1cfc40385b70ffa 0x232c154805f0d32 0x136c34286b30c5e 0x1c3c05d842c8b6f) (w 0x19f42b8849b02e2 0x128445282a90fc6 0x188c339867700be 0x9ec04486690cf6))) (q (q (w 0x109c24c41718ef2 0x18cc27e83b102c2 0x8ec0b883f502c3 0x40a0b8c8db09b6) (w 0x166c2fd84f70186 0x17c0c183370222 0x1f1402744278502 0x144416b88b901f2)) (q (w 0x1cfc17a836108a6 0x1a0c15488a7100e 0x582027c42709b6 0x236c26d83f50f7a) (w 0x16dc0b8804e82c3 0xc1417e84ff02c2 0x222027c051116a 0x13a028c27b0386)))) (q (q (q (w 0x1a6a027c4ff11b2 0x10741b241718186 0x12402782a90e7e 0x1ec06b84ff0606) (w 0xb5e0e087ba809f 0x121a181c1c1105a 0x1042182c4d709b2 0x174c1e286b10e36)) (q (w 0xb7c14083350b3e 0xcd606b804f0306 0x7543cb827b0659 0x7a427c87610d86) (w 0x116c22788170982 0x1a4431482a1114e 0x35c03d804f09fe 0x241428541d5866a))) (q (q (w 0xff425b86250e12 0x10640e285d70c3a 0x30c3c9816f0782 0x1daa0b7c0130306) (w 0x19a43ce81610176 0x1a2c313868f02de 0x1a4441583c50306 0x13c19a81d50d0a)) (q (w 0xd82027c0d700f6 0x5be1e7816188aa 0x13fc46c804f09fe 0x30c400404f80f6) (w 0x10842ee407b8b7e 0x18940da82b683ab 0x1cc2ea41b58a52 0x188403c888c83d3)))))))) (q (q (q (q (q (q (q (w 0x1e403a8862865b 0x1cf219ac143027e 0x131c37a436589c6 0xf5c3af4419907e) (w 0x109e16f88e4883b 0x542227c00b1055 0x18242a141498292 0x114e477859882a3)) (q (w 0xf4a227c0fb089d 0x643ec4487832e 0x10a42604499870a 0x65e05381968937) (w 0xf021b3c6e306cd 0x114c19844f987f6 0x18c0eb804289fb 0xe541cc82930262))) (q (q (w 0x1dc049829110e2 0x8b411986b5023a 0xbcc46182f50bc6 0x18e0398631112e) (w 0x2760a1809d027d 0x1fba031c0630d09 0x70c3dc4293838a 0xae405f81b48733)) (q (w 0x13d425b83e10b76 0xae4062847309da 0x12dc265870f0e42 0x9ec22287c70b32) (w 0x132c22441b588fa 0x171c1f444498b76 0x104420983c70a56 0x19222a1c183078a)))) (q (q (q (w 0x15c6222859d0b62 0x1ba42cf85d30a85 0x1114237847f0dea 0x11fe2b8812908fa) (w 0x3dc07282950b29 0xeec1df84310a2e 0x115c35284150eba 0x1a0c22c86a30d06)) (q (w 0x1a8c23a847f0d4e 0x11fc353868308b2 0x11f42b8447f8a32 0x13d22a1c67f0cd6) (w 0x15c623e84450e46 0x1c922acc3c50ab1 0x171e3c585b78e4e 0x12b22b8c3e50ae1))) (q (q (w 0x16c42b886ff08f2 0x111613d84450b3a 0x1e122fdc4751109 0x1a8a2eec2a10bba) (w 0x150c22286a70bf6 0x111623f851908b2 0x19a434185710d29 0x111623f8519088a)) (q (w 0x2ac1e580c50901 0x1e2c276819d08be 0xb8c17287250f76 0x16642c8870f0e42) (w 0xa6c26683310b2e 0xf841ee81508663 0x1c942e3879b0e26 0x9cc142830e82a3))))) (q (q (q (q (w 0x2640a686348797 0x1dbc322829d004e 0x163c2b382bf0572 0x8e2013c2550186) (w 0xcda04cc08b0522 0x158c390859b022a 0x3b407e855509ee 0x5e417e83010e82)) (q (w 0x5362c7871c822b 0xf0a0bcc2ad1015 0x1e4416a81fb06c2 0x264243840301f2) (w 0x1d4a04cc07702f2 0x20a20bcc073112e 0xbc412488a9023a 0xe0411981d700ee))) (q (q (w 0x18c403988970e6e 0xbbc0ab824883f7 0x75c03b88a90286 0x7ec03185690dee) (w 0x18c4039889702f2 0x55e3ae83ba80c7 0x18c45d417987f6 0x4ac1ed866d099e)) (q (w 0x1adc2f184750a06 0xa542ee86bb078a 0xfec289851701ee 0x236c3ae83bb077e) (w 0xeca031c44508b2 0x9220b4c3b502d2 0x1dc02184950466 0x8e61f6885283f7)))) (q (q (q (w 0x2e20bfc28502fd 0x1ff421440b98562 0xaa43f4845901fe 0x956222831f052a) (w 0x171c05d809909e1 0x236c22c863307b6 0x1d741dd8517052a 0xf9428185c88133)) (q (w 0xf1418c42ad87b6 0x133404c8183055a 0x124222832701f6 0xa541fd83bf01ee) (w 0x2663ae83bb0a2e 0xbfc180814d0bad 0xf040bf801f0822 0x1bfc00e8183078a))) (q (q (w 0x26437a86e90c8e 0x3dc1fd8517052a 0x1d741df83bb01da 0x954024829b08b2) (w 0x754164401f80c6 0x3942d340638546 0x103a04cc43502d2 0x20741e5814d82aa)) (q (w 0x13f447785990b9a 0x26433480c307ca 0x18c40c84210d0a 0x1a3c31484ff088a) (w 0x3fc15482e10c4e 0x1a54270831f0306 0xfcc1e84063803e 0xaa403987fd0c66)))))) (q (q (q (q (q (w 0x1d54013860e8133 0x30c1f284fd09ea 0x1a1430080990cd2 0x11140c18063112a) (w 0x189c345868f0c52 0xc7c270801f0d2a 0x13743fd863a804f 0x54405d8169076a)) (q (w 0x1cbc34283310602 0x1a3c31484450476 0x9c02486270d16 0x18e00f81830d2a) (w 0xf141dd811509f1 0xb1c22a80bb06c2 0x1a2c34782a103c2 0x171a04cc3e50c4e))) (q (q (w 0xf9404c86850186 0x1a5422280630cd2 0x18e0138049003e 0x14a412381851205) (w 0xadc06280bf036e 0x206c342829b0e4a 0x163c313868b0d1e 0x14f430785a11086)) (q (w 0x22143344099899a 0x18c34886010132 0x7c34a80270092 0x13c36e401f8a32) (w 0x9e18f83110e0e 0x18e0cf81a3059d 0x49a04cc4830f95 0x1a7208ac4db09b2)))) (q (q (q (w 0x520a8c04f0a3a 0x34c05c401583ee 0x55606a88128173 0x13020bfc4e30249) (w 0x9ac11f41d589ae 0x1604035806d0442 0x1334279860f0ace 0x5ec1f2806b8906)) (q (w 0x17d42bc853283c3 0x17c1e2875084ab 0x38432c83b1069a 0x1a7442786d908f2) (w 0x3542f281cf03a6 0x9ae0aa8689007a 0x49426d84e10a3d 0x21a2091c6390246))) (q (q (w 0x884043805f0ade 0x15e42ed823f0f72 0x5dc30786090b02 0x133403584f302da) (w 0x18dc36a86d10dba 0x213c36c84790cb2 0x1ae34e86bf0d12 0xfc41f581d50dad)) (q (w 0x9ac1ed812300d6 0x74c0e781a1034a 0x5542f286710332 0x38416080d501ce) (w 0x1ae01e80bb035a 0x1b72043c86501d5 0x48e35f829b10f6 0x24409381970281))))) (q (q (q (q (w 0xfd436b8079049e 0x48c26b84d90bfa 0x1cc40784c1098a 0x6940d1808701b6) (w 0x79c0f5880d0342 0x1ac356803d0db2 0xfc418240918d12 0x135c26c86d70247)) (q (w 0x34c0e885e4824f 0xf9423e86710d3a 0x55601e84ef09da 0xafc0b6c865101d) (w 0x6b40aa860f0b1e 0x131403586ad0176 0x55604881270dba 0x19c415f88e30b19))) (q (q (w 0x33c0698659101e 0x1ac35680bb035a 0x68c26041778d12 0xf40bb85e50842) (w 0xd92048c1550122 0x1b7a059c0b3016a 0xaf400584b906b6 0x1b7423c87a7057e)) (q (w 0x22f442040b58756 0xa6c15e858b0e32 0x73436c80b50d7e 0x6b406d80d30bca) (w 0x1ac356803d0176 0x5c04340b58122 0x2d4035803d03da 0x2d604884590d3a)))) (q (q (q (w 0x1efa0aac51911b1 0x5de23a85bd0f4e 0x115c36d81550dba 0x2d40ec80bb0db2) (w 0x1ac35681ad0122 0xb8c12c850a80d7 0x23a436f40918612 0xfd433840b58016)) (q (w 0x3942f241558186 0xc4a05cc0730172 0x1caa0cbc4c9045a 0x53c28641a38536) (w 0x194a0a7c30b05ca 0x2d440741cd80e6 0x74e23e84f4816b 0x24220eac4e310f9))) (q (q (w 0x2c40741d98916 0x124424486d683cf 0x5be28c816e83db 0x84435084b908c9) (w 0x9ae02f830284b3 0x1214120838b0871 0x641a383b0855b 0xb061c2801b0022)) (q (w 0x22163c1d90d39 0x142c230819d0156 0x24401487af05ca 0xcd403b862c833b) (w 0x74a0a1c1210286 0xf5c0b141d387ca 0x6bc0dd871482c7 0x6ee05f8912835f))))))) (q (q (q (q (q (q (w 0xaec05d81550765 0x80c40786590372 0x19640dc882f0972 0xb2613c8203101e) (w 0x12e416482110db9 0x11e4101880f0372 0x6e445686588423 0x84440f85df0af2)) (q (w 0x846101880f08f2 0x11d421942c990ca 0x1dd40de809885df 0x98442c40998e42) (w 0xc0e005801e84c3 0x1c12182c6930cc6 0x10da184c04f003e 0x502185c4e509c6))) (q (q (w 0x1dc4044313832e 0xb9439984ec8633 0x77c0e785d48663 0x7dc48a8320866b) (w 0x13dc2ab41f78556 0xc8612182df0b36 0x1b2a1adc47d1109 0x14742d4870303c2)) (q (w 0x1454382804f0db6 0x69434986fd0982 0xa940318771033e 0x175433186a50332) (w 0x1ce4070867d066a 0x1bcc37286430fda 0xb1401e80bb035a 0xb2a0cfc2a10586)))) (q (q (q (w 0x9fc04741e181d2 0xcd614d82e6811f 0x65c1168133049d 0xc4447d43658992) (w 0x39406981e8870b 0xeae05887a083d3 0x136c0d480b30935 0x166412140b38562)) (q (w 0x1c0c1f2830911de 0xeac36d81ef0166 0x67c35c80cf0cc6 0x2ce0f4867d0176) (w 0x2ca0d4c03f0761 0x67c0d48087002e 0x141422d408783d2 0x60c34d83088167))) (q (q (w 0x1ae428e86db03de 0x21c35280bb033e 0x98a0f4c8650cc6 0x2ce18882950166) (w 0x2c405981a90ba9 0x190c0da86db0f42 0x219433186f30dca 0x21c35281e90e06)) (q (w 0x1a4a043c19f0d72 0x15f416e87050016 0x67c35c80870167 0x1ae2043c8650cc6) (w 0x2ce331819f0166 0xc120d4c7b10611 0x1ae433180b3104a 0x13c38287f1033e))))) (q (q (q (q (w 0x153433a41b58176 0x14f438141e984ee 0x7a4349830711b2 0x1c1426980911066) (w 0x67c35c829b0026 0x182428d80b30cc6 0x16443a1855b0b66 0xae42c2858d0e26)) (q (w 0x6d436d87f10166 0x21c365829b0176 0x1302043c19f0d72 0x7a621081b58556) (w 0x21c3f883c50cc5 0x7be0988196810f 0x1e2a121c2810fad 0x9de18082ff0aca))) (q (q (w 0xd4c015802d0579 0x3c40c787c885ff 0xc4415484d5034e 0xeca182c5a90f42) (w 0xfd433e4087810e 0xd4e2e68572860f 0x67c35c80c3060d 0xeae14184ac860f)) (q (w 0x98a1e0c311120d 0x19f41f9815f0616 0x1e8407680fd02f6 0x171c2aa86cb0622) (w 0x1ae428e870311de 0x3f604383db033e 0xf6c1b088030815 0x12fc30685d3010e)))) (q (q (q (w 0xc1c381851b0e0a 0x3f604383db01fa 0x11b427784cb0b75 0x1c0c27a837d08f6) (w 0x166428c870f0e42 0x13c18481a90e0a 0x1ae437986e50c86 0x1b6c04383db033e)) (q (w 0x21c1e280fc810f 0x21c4328662810f 0x3f6269819c810f 0x21e04387f10165) (w 0x23f2059c3b906d5 0x107417a419d899a 0x14f20cfc017055e 0x11041b041a98b0e))) (q (q (w 0xc2622b8086860f 0x21a185c455010d 0x7f40434361884a 0x7fe0ff808683fb) (w 0x69a1dcc79f010d 0xd3c04341a78882 0xe6e1cd8086869f 0x21a0cac195010d)) (q (w 0x110413143c38846 0x21e3f4808684c7 0xba2182c4410609 0x2ec1ed85c701fe) (w 0xdfc1c083b50582 0xb6c1a58379068e 0x3fe46d804f0b82 0xdfc40d83f90761)))))) (q (q (q (q (q (w 0x178c2748379068e 0x170207fc8db01fe 0x3fc00e804f0a32 0xba606188aa81ff) (w 0x52e1ff814b0819 0xe82023c04701dd 0x3d441140ef86ae 0x1c340fd43498692)) (q (w 0xd640208035092e 0x24a01ac8db01ca 0x236c3b4404191b6 0x7ee46d823c8127) (w 0x56a11ec8db0e69 0x236c18b415b91b6 0xd2e46d84d4862f 0xa2a1abc8db06f1))) (q (q (w 0x236c1c0428b91b6 0xdfe46d837e86f3 0x1c321a3c8db068d 0x236c316438191b6) (w 0xee646d83b88743 0xe7a1e5c8db110d 0x236c146439f91b6 0xc8e46d8322851b)) (q (w 0xba1e8c8db1145 0x236c029402f91b6 0xf5e46d84b280a7 0x18ca201c8db0d85) (w 0x236c0cb440b91b6 0x50e46d8142832f 0xd92189c8db0625 0x236c0f7436591b6)))) (q (q (q (w 0xc1646d830483df 0x5c11880730249 0x103602d8368802f 0x10762b985470ce9) (w 0x6d2211c1fb05e9 0x19408641b586c2 0x24e06f8092884b 0xaf2181c2030605)) (q (w 0x47418944298a6a 0xa2e1458381048a 0x94221ac1610e89 0x4fa128c2330912) (w 0x1dfa04ec09d02b6 0x41e01781f9020e 0x56e14882890081 0x962144c7d30851))) (q (q (w 0xf02148c4750382 0xeda214c23309c6 0xc640c48365006a 0x1dd43e840358516) (w 0x148401b83b48633 0x70418d8689013e 0x27c18d4037835a 0x340ad804103d6)) (q (w 0xbcc0bf81f5063a 0xacc15d8299002e 0x174c2b9400d89b6 0x2d401b800d0b1a) (w 0x1964338817b0186 0xfc42fc867907b6 0x5bc36c88c107d6 0xe4278400d90ca))))) (q (q (q (q (w 0x34125824f00d6 0xfac33c85f902de 0x762006c8c107e2 0x13a405c88c10286) (w 0x29c0a0403787ea 0xef201cc1150082 0xef204fc15d02b2 0x27c0a080b702c6)) (q (w 0x1f543f5825f0072 0x1e41d9806b01a6 0xfd4163873b10a2 0xde432869d006e) (w 0x1a22006c73b0019 0x5bc36c82c911b2 0x36006869d0073 0xb1c24784930a49))) (q (q (w 0x3600680390d3a 0x156c2e985590cb1 0xa6c05a82b90b1a 0x19c432c817b0186) (w 0x161423881b48073 0x5bc05d86d90572 0xe41fa879d0816 0x34024829b09a6)) (q (w 0x3636f8865016a 0x12401c84d9006d 0xde432800d09b6 0x1a2438c88bd0611) (w 0x1b640d182110b16 0x136c0248037024e 0x147c43280b5001a 0xde1488706801b)))) (q (q (w 0x229a01cc3e10825 0x1c0204fc3070856 0xc1c027809f079e 0x6d42e0409f801a) (w 0x1c1c10f80e501a6 0x1db42f340a7809e 0x29c1d940b58e76 0x13c383809f07ea)) (w 0xa7801a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,2150098839976533167854894152990724),(5,140199075184697),(6,139650862153781),(8,128657491853445),(9,974901),(10,779215655207682184),(11,9224353924389826568355),(12,128657491853459),(13,128657491853475),(14,1134996176338190460),(15,1148453642865803289),(19,138551284424828),(23,106114550341785),(25,340316931007193313763440874919893052563589),(26,623988277841195943854265761925),(27,76776087272051184352272425),(28,1585335794217361440),(29,15302434957),(32,11678236816),(35,2435123356611209478148),(36,1523770),(37,22012428295),(38,83572548509828),(39,1040449),(40,3726535066005186781209),(41,77077138410093290701660308),(43,84628054252211733449089029),(44,84628054252205135909535761),(49,12752036003),(51,12148121763),(53,105564190449728),(54,25942680003081725013854013281011702741382419578886),(55,1582216129874555527191914881269764),(57,102815948365981),(61,38388006711013622291865625),(67,104465551401062),(68,2398315446753187569689),(70,864780199165861952),(71,3568225410830828503389960359224238358741008390),(72,945881095376892777165056524335),(73,1031449122392187029),(76,1878069770868596777),(78,75565981135577753012355220),(79,139650862473269),(80,97866803757204),(83,1144019869005479989),(89,1477301629962330120),(90,76776124724050014848131198),(96,983017480915924713164960407558),(99,419244659132234345646705926842945898676230),(101,9297888682611179692156),(102,99516809420947),(107,8523358232),(108,9371761236095299428478),(113,69827377856615),(119,8707800064223880511621),(126,4259869748676089639589028280855962115845038086),(127,729663412841750553),(128,6641530511650326749316),(129,1261043632543309844),(131,7121235938906043850905),(136,19647110820269304077090824),(137,1026915284316102803),(140,15768827496442123310264593983873584913044992463107832351424518),(141,14610226662232278917138),(145,139105067114701),(146,75565907348601459046580370),(149,563009332955324445),(164,84628054283738580041015316),(165,945892580172179116144431136799),(166,1585317650597412895),(167,945881095376892777165056524319),(168,139099764678700),(170,76472712416232191306178581),(171,1818793),(173,97318390276254),(175,106115422822557),(176,1876167),(180,128658229665940),(182,105564391022645),(183,2072805),(184,19647000126294062669209625),(187,4612149944717901332500),(188,1384543),(194,175926222979089),(202,1253478),(203,7121285480700766822554),(205,10920724719606218121224),(206,208915598368813),(207,9224376444037834760348),(211,94019519832167),(212,196271215165541),(213,13154623643),(215,17614096554156082120578501895277133830),(217,1603340847750127651),(218,16778551398),(221,1387139475112665107),(223,119988322805682997972582406),(230,6899816456628497383448),(233,208915598254109),(234,138004078829755),(238,1031423831544315944),(240,12148048005),(242,54709981492775205646696476),(243,1148523468296757301),(244,16779092131),(246,8744788135112649056320),(247,7121285480700766822549),(249,1324083581899038754),(250,137451504263341),(251,9408632204046028267673),(253,106115691405456),(254,11208515686),(255,11745419366),(256,1144042962843959422),(258,93089354384380973252157479),(262,194069708456004),(265,4353927056735005851718),(268,869299193633939616),(273,27404360062709763976092039114932252269254893764612),(274,8412553066102185599013),(276,6085460710890110692861538700902412),(282,129205166956698),(283,208915733127213),(284,986391133268639884),(286,1126002722790940816),(289,1441187618644893725),(291,8032626508247655956217065659154438),(294,68916040527927558104449156),(296,8671001141774105477260),(298,13613949354367812665369),(300,4612172462716239650852),(304,8449590678241492107427),(305,1126004372997996647),(306,138002401026172),(307,10330428905398617710612),(309,30527553913300803800866841),(311,11806208973589243617321),(315,63140865363450825238979918661263949830),(319,1441187618644893713),(324,37782916814591226429079572),(325,8117436689976502100125),(326,869292046204321945),(328,563005482517045289),(329,119989614136321549866778630),(330,12752068771),(331,58035339221018021035573392),(338,12148088995),(342,107605466447052119063502884),(352,128657626185932),(355,9335119974268372779052),(361,6247611080734191458175028751048724),(363,11363649245406799765545),(372,84628054252211733247762454),(375,1603350193599430724),(376,104466155389082),(379,3023177),(381,623992509487406483174860234876),(383,97934355033536117044846642),(385,1148510823913103385),(386,7121285480701236551783),(387,1630311),(388,1384550),(389,1876070),(391,311984466277949301900057903110),(393,66498041364285305107202188),(395,12953575568),(396,1878068671827189796),(400,292756517713813524),(401,106114751733918),(405,1482905),(406,66498963701488990584733843),(408,37783433354933995416469530),(410,11585104749883287748634),(417,1391679362986172466),(419,108312768168068),(420,12013797529),(421,869297544030847129),(423,6845923368),(424,423374102657835033),(425,228704592855065),(426,128658230165701),(427,112710814679172),(429,68722496872473),(431,21878325319),(432,15235047526),(434,71333744642745472147267741),(435,217898605625079597590298935304),(443,15053020595190753755202),(444,129203489095812),(446,983017480915965245561606709254),(447,120407396073604),(448,106114751766686),(450,869297544232149145),(456,15680218901995577704460),(460,13134568225872584024109),(461,12752019558),(462,61963942288379895728021637),(463,106114818883728),(464,120409074065540),(468,16980598910),(469,202317387603985),(470,218259098591250),(476,869292594886213734),(480,137451907014826),(481,139103992954982),(485,13221912708),(486,193520153657371),(488,15369412761),(489,56220954281838906400981132),(491,137454323204249),(492,999920078253678749),(495,208915598630941),(499,208915598516253),(507,98966314991668),(512,1053967671761666148),(513,14765432994),(514,139652943790238),(517,14765277341),(518,1477229060986970129),(523,2531773935528423506101384423571959977234200415936241074182),(524,1720513604644421711),(526,414369651376783385),(529,9224241334399142150288),(530,761196308224721041),(531,1441187617906696217),(532,129205569806509),(534,983017480915924713164960333830),(535,68727664844848),(536,666601471576154210),(538,1876121),(541,137454323204274),(542,15369281684),(545,54709354136817122010742876),(548,119697676230352540327837762),(551,1148516865388519449),(552,1253479),(553,11843372695856246857748),(563,314470320990737138909272211462),(568,1860056473280503909),(569,208915598762029),(588,1126028564334477490),(592,572013784303247401),(593,14765564037),(596,1657385142790258733),(600,15302033545),(605,14056968488198980911154),(607,208915733127260),(627,25502392427),(632,15302033540),(635,3449113),(640,210565000568933),(641,1802373),(643,17047715905),(644,14093884496544902397999),(647,572017633064108094),(648,17047478427),(657,14352044320389790793794),(658,139103523528908),(659,1825580282690812405835944039596036),(661,14794766178158820032578),(662,14610172612439680614406),(663,15089733908562725355524),(664,15089787958356128956422),(665,10920724719606218129433),(667,3481897),(668,3514653),(669,3547417),(670,208915598884965),(671,761925),(674,14462598659850004201478),(676,12148048029),(677,3481959),(678,459406197741830160),(679,163418362088262686699541282820),(680,3252501),(681,1139548160047939757),(683,10330428905398416384020),(686,139105067114622),(687,1720444884563484734),(688,1720444884832018494),(691,3547421),(693,3252517),(694,3252519),(697,193520220766233),(698,180334671626248),(699,169882935984220),(700,3547433),(701,3219755),(702,98964569792537),(703,3481901),(707,3121509),(708,217897094025047192737782349832),(711,3547445),(712,3383611),(714,774708206148550700),(720,3547457),(721,3252551),(723,756693807639068712),(724,12953542822),(727,3449161),(728,3481969),(729,3514697),(731,1715903897379708948),(732,202318663221351),(733,14610298737421724516418),(734,563017030543646756),(735,208915733127197),(736,1144003375592931454),(737,1026909785281298532),(739,4612100382032457539604),(740,729668911339962396),(744,68726725247024),(745,3514721),(748,1878069771338817572),(749,3449189),(752,14093884498194169970782),(754,864780198695960640),(759,729666712316706840),(760,4612172439626294001684),(763,15237560108916392214578),(765,68726254968857),(767,81372249907301),(770,2576175535504918545760010079772678),(771,89464237146016167670128648),(776,12550840477),(777,17114292394),(778,13134644787066249322537),(779,14130755464493819117618),(781,107605761626495690484391972),(786,14647012061241271173124),(794,3434420939639462207996009697555111797843869700),(797,137454725931186),(798,810740296265924657),(800,9371810779537410039833),(806,128657692524572),(814,19932217392),(826,180324604911641),(828,1139539363417817152),(838,4612235509264879722525),(848,4538385486421401444388),(864,1212509),(866,12147007509),(867,11363649242107258019859),(873,4685765761137155350569),(875,1053962173263904832),(883,176477522395144),(885,99437395542479395497345032),(887,2695465),(893,628940037776913478527738871934),(901,1582186420220897410657437207363590),(903,3416373),(904,208915598770235),(905,3449141),(906,2150158270771006118228631549427716),(907,1144007222541394029),(908,3481957),(911,3383655),(912,3416445),(914,1387141124581662740),(915,3121461),(916,309521886043754398440942379028),(918,842259452048605331),(920,14765203603),(924,1482899),(929,3383679),(930,1622169),(931,3137905),(932,1135006622772535420),(933,4686022493257306193968),(934,68727664918636),(935,3984951637365603483716),(936,486437142831431688),(938,37782916774043986577195040),(939,1212485),(940,106690950460167170545598472),(941,2150158270771006118235229424582662),(942,1630377),(944,1482916),(945,38387896309803696905748568),(946,995398333597196435),(947,98964368523316),(951,10478313601414578995212),(952,15369412771),(953,9371761233896812986494),(954,3416421),(955,3023205),(957,1026920232185536660),(958,11946631316),(959,106114617516182),(960,138001259675772),(961,8117022309874395422756),(962,99517749076116),(963,11342733462),(964,25569361968),(965,208915598639163),(966,8080529691030267969690),(967,386269332112014665571836854288),(970,19647110842791150504640532),(972,23576857594766550171230217),(976,12953542806),(977,68727664902192),(978,16979828889),(981,208915598639155),(982,13134568224770857803817),(985,208915733127269),(986,202317387800593),(987,1612380484343226469),(988,1603340847884836900),(989,1387141124581662756),(990,1139548159980445853),(992,1441187619047645225),(993,815240603197677592),(995,37783433354935644482568217),(996,57430876315712655801376914),(998,11946737817),(999,16979574848),(1002,8707786537483153735837),(1003,1441187618644951069),(1005,14093884498194169839678),(1006,6899875012220888047756),(1007,1026915284315185189),(1008,2048741263435771121737145893683208),(1010,1387229635267698738),(1011,3449129),(1013,8707786535833684967581),(1017,729669461498568728),(1018,1603350193733672996),(1019,14832853190),(1020,104465551450281),(1022,129205368479917),(1023,87971601784968),(1026,169880452628488),(1027,1126004372998037667),(1031,864783497632882741),(1032,217898000719434431604143063048),(1034,1720444883556614203),(1035,1630375),(1037,1482909),(1038,1441187618644951065),(1040,175926222856217),(1043,8052879203663255250247356195741702),(1048,1384598),(1049,1720444884563222559),(1050,84630378686081858195890196),(1051,195720251220004),(1052,1720444884832018526),(1053,1384601),(1054,1720444884563222575),(1058,193519952715808),(1059,138548599554072),(1060,24696709168),(1061,1482900),(1062,1441187619047669789),(1063,105564659392553),(1066,105565129834560),(1067,1720483917830504551),(1069,8412467489468834676836),(1070,564532698138107373520033136656),(1071,24696946767),(1072,193520221225039),(1074,153),(1075,815244451488366616),(1077,13134644787066249257001),(1078,15385147538217069944852),(1079,792376530320781444725915140127),(1081,12148048020),(1082,68727664386089),(1083,1860095506278989927),(1084,169882935853115),(1087,2892057),(1088,96719710939425371836514313),(1089,4686022498755334209630),(1090,68726724730905),(1092,15302623436),(1093,12483289211),(1095,37783433323425291303297065),(1096,15302197351),(1097,12752167078),(1100,1661864000386105376),(1101,21542830128),(1102,67402300466014331823947864),(1103,25502392397),(1104,1441187619047669791),(1106,1333101226581327897),(1108,6899870508621260685452),(1111,94566456721452),(1112,4353927053985891008560),(1113,1585318752055468061),(1115,10330428911996291489817),(1118,1603338098971156525),(1119,202316918038573),(1120,139104060407995),(1122,106114147385384),(1123,14967070916),(1124,1605725),(1126,16980410587),(1127,68727664918629),(1128,69827377872997),(1130,196271349268583),(1131,572013784303312941),(1134,2398328960301452828697),(1135,83569729142808),(1139,1802261),(1141,314468810017930061361174618118),(1142,12550840468),(1145,11363446580124294914068),(1147,208915598770205),(1148,762608847116608840564289601556),(1149,869299193499590809),(1151,52178243294709244506054344116218904602),(1152,208915598639181),(1158,572024230804840496),(1159,195720318328899),(1160,1603346895064113193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478315,get4 s2478315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a5c13481d704a5 0x4bc121881d00d2 0x163438985390b36 0x8041e182990572) (w 0xf6c1f883eb09f6 0x1a606181830a06 0xfec1a883090d2d 0x3fc27880b1077a)) (q (w 0x1c0402888af00d2 0x1a041d481b50616 0x199c1598641014e 0x13c383809f10ca) (w 0x13940244051801a 0x1a614c829b0982 0x1c02053c37b1111 0xc2418586970522))) (q (q (w 0xacc320809f00a2 0x3402788650cce 0x1b3416b8694801b 0xe9c22340518dfe) (w 0x12e4102409f8746 0xe8c009809f089a 0x1464006409f874e 0x2de37a800d8a3a)) (q (w 0x2e623a84150425 0xe9c1d184590de2 0xa0444c8848822b 0x10241038368824f) (w 0x16bc277844d056e 0x12d438f858f0e42 0x17d42f585ed0972 0x49c42488b10bd2)))) (q (q (q (w 0x1b541d383a30502 0x49e00980b70a36 0x24320a1c4e90831 0x18642c7854b013e) (w 0x131c00981430c3a 0x27e09386f9016e 0xe9c1d180130171 0x116437840b7816e)) (q (w 0x27e04f868f016e 0x1a3c005857d0df1 0xacc228865f05ba 0x146c36a400b813e) (w 0xc2204fc1830df2 0xbdc42f40b78016 0xc2c37884750cea 0x2c1d1800d0dea))) (q (q (w 0x219432f80b70d1e 0x178404f88448017 0x16ac2d787430b9e 0x1c42006c3a5074e) (w 0xfb41ec409f88d2 0x2e616c82d6816f 0x22da093c0fb0605 0xf14206414385ba)) (q (w 0x45608a830882bb 0x90a0b1c2db04d5 0x134c0a7417f85b2 0x2462698090829f) (w 0x1b520d1c4cd0661 0x1be20dac04f0a3a 0x233a0dac1b50a32 0x12bc0da86f5074e))))) (q (q (q (q (w 0x1e3c34686d483b3 0x130c37c881b0a36 0x214041807f074a 0x1bd41ba837306da) (w 0x12bc00586b3036a 0xf4432f83c50616 0x20c03f81d910ba 0xdd41b9836d010a)) (q (w 0xda203fc00b0d66 0x6d437a83a3001a 0x1a3a006c07f00be 0x1bd432f800d022a) (w 0x2182006c07f036a 0xed41ed834d041a 0xe8c00680e10766 0x197a006c00b0d66))) (q (q (w 0x1acc00683c50656 0x14742f2400b8016 0x6c008800d809e 0x1fe21f848d0032) (w 0xeda041c12901d5 0x135c01e801107e2 0x6c006408589b2 0xd54042855d0032)) (q (w 0x1fc09184d709b2 0x136426b84bd06aa 0x2c036400d8aba 0x6e005830e8033) (w 0x14b2036c00b0231 0x2c2dd407f8016 0x3ae0058544810b 0xdda08ac00b0a61)))) (q (q (q (w 0x2c29541198016 0x6d600585228247 0x1d6a0ecc00b0445 0x2c03741eb8016) (w 0x816005863480df 0x91a103c00b0c09 0x2c385420d8016 0x84e00584168423)) (q (w 0x31a10fc00b0f31 0x2c38a40c78016 0x6be00581ae8447 0x9da047c00b011d) (w 0x2c22442438016 0x14cc37786748017 0x166c41087ce848f 0xb7413c85330fce))) (q (q (w 0x48404e424b8372 0xb64148409d89ca 0x76408b82e484bf 0x88410f80970602) (w 0x9043d682ad004a 0x15fc38c8607047e 0x16142c585910a6e 0xb6435080b90536)) (q (w 0x138411e40258382 0x45e2668728812f 0x7661f481b50b89 0x6a10fc3011141) (w 0x1d1c40a422184ba 0xac15f423d8b72 0x384439402b805a 0x7842e0402d8ef6)))))) (q (q (q (q (q (w 0x8fe39c82a50ee6 0x90618b87f9073d 0x1a02135c1c304b1 0x60c0be866701b2) (w 0xfcc1f6820081b3 0xa662f584ac84ef 0x170410084930069 0x65c1b2811f0242)) (q (w 0x9dc14580730df6 0xe540548040806b 0xe740188253045a 0x47c08e85c1007a) (w 0xc603980790282 0x1d403b83a10845 0x80427281210626 0xa2c01a81ef0062))) (q (q (w 0x2d2018c42904ee 0x1a0436786a9016e 0x2240b1824b07f6 0xd60e0828106a2) (w 0x1f3c01a88650ccd 0x229433340358752 0x6f42fa832b0af2 0xa0444c403d917e)) (q (w 0x1b14452408985be 0x2a629d85790206 0x175c1b5853f0ae5 0x17c1e280a90b6a) (w 0x1aa406c832b0cce 0x1f3c01a86bd007a 0xf61d487bc806b 0x17ac3ba83990611)))) (q (q (q (w 0x1af4054c8bf08f2 0x21fc20840b7847e 0xf1416d82e901b3 0xeec33380ed07f6) (w 0xc241838451077e 0x1aa401e868102fa 0x1a5c11f86bd016e 0xd621587cf006a)) (q (w 0x1c1a01ec48304d5 0x184433440b7806a 0x7343f941638d0e 0xa5a0cbc6570c9e) (w 0x3bc3f587d5014a 0x8e412880110922 0x461ac80770086 0xa32052c1070691))) (q (q (w 0x1ffc052c0a50436 0xf2a077c3230316 0xb34086403f807e 0x294077821d020e) (w 0x902077c7cd014b 0x7e401780f5084a 0xb52052c0a501de 0x29410b8065062e)) (q (w 0xd5c1fc82c080cb 0x432052c37906fe 0x3d43bf8065005e 0x22fc3bb88bc805f) (w 0x13340d4843280cb 0x282077c41508ea 0x161c38840a18542 0x140c08083b2820f))))) (q (q (q (q (w 0x13c09386a88203 0x13c017869c821b 0x37c0fb85948317 0xbbc1a683b5019e) (w 0x18240d682690bb6 0x105429e85bd085e 0xeec28b819e8353 0x33c06d80df014a)) (q (w 0x131426680490bfe 0x1aa445785190352 0x1d7422c86a30316 0x114c0bf418b8612) (w 0x23e20cfc2d907ca 0xc2c35187df08ea 0x16fc307858f08a2 0x1a7428d86a907ca))) (q (q (w 0x2ec0c58683033e 0x36c33580e10d32 0x1a9c0a888ae833f 0x59c3fb840482a3) (w 0xc1c1dd83bf0766 0x5440cf84ff032a 0x97c1958698833f 0x62c341830b0d46)) (q (w 0x67c354851b0d3a 0x62e329845102a2 0x12b20a8c4e902a1 0xc1c42b40898112) (w 0x1a9c28d86a9098e 0x172c3a1830b02a2 0x5ec2fd85730d46 0x1a9c0c5866b07ca)))) (q (q (q (w 0xfc21d419f82a2 0xf5446387f702d2 0xeec07c84050706 0x146c1858307077e) (w 0x6a624f830882d3 0x11d4148874d0d06 0x15f426381690d46 0x1a640c5851b0d52)) (q (w 0x544353819f1036 0x174c0c1857282d3 0x1a0c0cfc8210b3e 0x5a434e818b021a) (w 0xdf4273800a839b 0xf84335881b0d32 0x1c3c39081cd07ca 0x43434188210b32))) (q (q (w 0x1a7c31581690d3a 0x4360a886a70316 0x111c225825b03e5 0x304273808482a3) (w 0xb3a060c3e707be 0x1eea0b4c0870f6e 0x564020418b904e 0x73632e853282b3)) (q (w 0x9e425641ef88f2 0xf1c20841f388f2 0x1d1432841f98826 0x7940f085c88403) (w 0x6a425341e58e72 0x11d43d9860b0b62 0x6a428d86808353 0x6a428e867e8353))))))) (q (q (q (q (q (q (w 0xa940f241a98cf6 0x231c20241e58406 0xc1c41883bb02ce 0x18242ed8433069a) (w 0x85e20a84750e22 0x86e1f2817d0ea9 0x8762dc84710bd1 0x14643b3804f016d)) (q (w 0x2bc1d642398d76 0x92e1f288b28483 0x94641d88910329 0x49c342863d0111) (w 0x13a419381830a3e 0xd9a044c23908ea 0xec41ae80ed069a 0xfec20383bb077a))) (q (q (w 0x99a129c3db078a 0x173c29d85af0166 0x17c1e284110bae 0xfc0fe82ce8167) (w 0xecc1d882fd0816 0x5cc0c084670a1e 0x1a1402f82530166 0xf841ed857d0612)) (q (w 0x81c1ee83e50cda 0x18bc23a84c7043a 0x1ab428d86bd0d5e 0x8e412886550112) (w 0x1d6420840898d6e 0xeec1df83fb01da 0x1a1402f844f060e 0xc2c0c183c5024e)))) (q (q (q (w 0x2ce28d86ad0112 0x114405983f70ca9 0x1012059c0b30caa 0x69c1dd85110f1a) (w 0xc2c22c80f9102e 0xc443d085a90552 0x1af402786ad0112 0x7a420540ed8166)) (q (w 0x10141ed83d50202 0xefc1fd81670ec6 0xc1c261849f0776 0x1aac26980890616) (w 0x3ec05986bd01da 0xc2c04440ed878a 0x226076865508a2 0xb2c2a480e90149))) (q (q (w 0x206c1fc40ed8e72 0x3b40ef835706fe 0x1792076c0670e72 0xcac39c85ef01fe) (w 0xd5c1bf83f881f3 0x81e195865883d3 0x20e210ec01f0ca1 0x7ba11cc4150c2e)) (q (w 0x90a128c1bd04f2 0x15fc304822908e6 0x8415f858b0e26 0x11400180010046) (w 0xa6c1a182428003 0xe00987bb099a 0x1c1b7806f0451 0x6a003c0eb0af6))))) (q (q (q (q (w 0x5d402284730006 0x6a001c32f066e 0xcbc2c587bb009e 0xcdc0ba80450372) (w 0x6e16c827f04ea 0x1c4c304804f0005 0x40038625056e 0x3ac03f857f0af6)) (q (w 0xcbc3eb81b90036 0xb6419b817504fe 0x12aa000c04504ea 0x43c32d40078b62) (w 0x1eac1ee83e10446 0x2ec011829f053a 0x162c23988f3056e 0x6e412e80070c16))) (q (q (w 0xcdc0b5881d065e 0x154022827505b2 0x1b4c3938002800f 0x9d400380010f76) (w 0x616c827f0372 0x1eea001c0ed0219 0x744086400790f2 0x8647680488037)) (q (w 0x8e2568257094d 0x103c1fd81610775 0xcdc1f2859f0ba6 0x11632c817d0502) (w 0x114037c4590ca1 0x3b623a812a808b 0x432095c5530219 0x9cc03f406780ce)))) (q (q (q (w 0x5860c2821f041a 0x19620e8c2790951 0x199a106c04f0a3a 0x92106c20d0a32) (w 0x1c84060402588f2 0x88e130810c8183 0x22114c2490219 0xd1a121c1b7038a)) (q (w 0x9261d887310a06 0x98a116c22d0219 0xfbc04e42538622 0x78e0f1810c84af) (w 0x4320efc1df0219 0x72408641cf839e 0x75e0eb810c8393 0x43212dc4930219))) (q (q (w 0x93c086407980f2 0x976147810c849f 0x432118c2310219 0x8cc086407780ee) (w 0x916122810c8467 0x432115c22b0219 0x1d4086422f845e 0x7d60fa810c80eb)) (q (w 0x432130c7fd0219 0xd2c086426b8fba 0xa2e1c0810c84ef 0x432146c23b109d) (w 0xcc08642198432 0xa3e403810c8067 0x432039c0730219 0x934086405380a6)))))) (q (q (q (q (q (w 0xa5e3b2810c849b 0x43214ec8a90219 0x7b40864015802a 0x44e11d811283db) (w 0x43211dc3050219 0x2d4086415b82b6 0x5e00b810c816b 0x43204bc0970219)) (q (w 0xcb408640118022 0xc6018810c853f 0xa7a066c1130199 0x3fc2f7409d813a) (w 0x44e28a84c0821b 0x100a14fc4df0981 0x14743b081cf0006 0x3a40ef82ca8007))) (q (q (w 0xe001806701f2 0x19e2b9887f04cd 0x20843e383190b31 0x193a07cc2df0502) (w 0xcd20e7c665008a 0x4c2c885f708c6 0x30c43641df8536 0x166c000821484cf)) (q (w 0xadc2c587130a6e 0xb9a000c1b904ea 0x106c22f85f70482 0x4541f083dd0232) (w 0x9fc3c5871100fe 0x166c304821f04de 0x4c2c287130b22 0x22208ac4cd0536)))) (q (q (q (w 0xc436741198006 0x87e15f87250372 0x170205ec0bd035d 0x39c06986bd05a6) (w 0x88a0d7c0bb01ca 0x1d5c447401b8036 0x147433f86c1098e 0xb64338851b0d02)) (q (w 0xe6c250823a8447 0x17c4052866f0622 0x88c05d80df019e 0x1a0428e867f08ea) (w 0x80c16c86710a36 0xe141e940a58382 0x63c1dc80a30136 0x26c0e985c88137))) (q (q (w 0x64c087827700c2 0xee40fe80f301e2 0x12415485a90f42 0x11640d4409b8e22) (w 0x9a446485d08147 0x37c0fb81e88327 0x64c1d88431019e 0xd3433f8475082a)) (q (w 0x172406784f08327 0x193c22c81c903ae 0x19c40278681024e 0x8c42e440cf8146) (w 0x3c12441a9849a 0x9a439888c90352 0x17b427a84ad07b6 0x10cc33785db0c12))))) (q (q (q (q (w 0x194067819301de 0x146433f8475082a 0x19ec34081270c9e 0x28c338804f08b2) (w 0x1940f280b280cb 0x28c338804f0d02 0x6f407c40658612 0x54c02340a388ea)) (q (w 0x16240cd8057017e 0x17c1e283510206 0x13dc0c182810ce6 0x19a4410859b0fce) (w 0x193c338808900ca 0x69c07b87c880af 0x16a418882a90f42 0x4041ed87628167))) (q (q (w 0xf141dd83bf07f6 0x193c00982b3060e 0x131c1858681093e 0x15a067c51b0d02) (w 0x19a432782dd0566 0x15e21a80cf00ca 0x19ec067c2dd0521 0x193c032866900ae)) (q (w 0x3bc052829081df 0x15c33d80650cd2 0x26604c829880af 0x224001847d04f2) (w 0x296032866900ae 0x19ec02b83d10111 0xc1c1dd40ef814a 0x9e4263874b07f6)))) (q (q (q (w 0xc23e80650cd2 0x109a07bc0570112 0x1a0428d86711136 0x9e4077864f01ee) (w 0x15c044800308fa 0x19c202bc0650cd2 0xc2a032c681009e 0x15e052867b00ae)) (q (w 0x19fc28e851900c9 0x3fc3e1405780ae 0x19607080d501d2 0x160e380050191) (w 0x11e03f804700b1 0x11f402cc78903a5 0x206c02b407f84f2 0x14741ad8706814b))) (q (q (w 0x2f2064c0a50006 0x22940fc83e308de 0x67c1e284ad0aae 0x13dc3f385b10ba6) (w 0x1f5c2cd859d0b3e 0xc13c86ed0c96 0x60c11f869705be 0x2f605280c90dbe)) (q (w 0x2f605e832b0ccd 0xef201ac0350e01 0x199c20783fb01ea 0x13dc0be83db0286) (w 0x5fc2cf85d30b36 0x199a064c0bd0d7a 0x324432812b02e2 0xd400687cf02fa)))))))) (q (q (q (q (q (q (q (w 0x30201ac0bd0d7a 0x239c2e340c18e1e 0x3261f280bd0d7a 0xb7406ac4510ccd) (w 0x2cc02480c901df 0x80c28386df0616 0x2f435e87070252 0x171c06180d48193)) (q (w 0xf6c38380bd0d7a 0xc2c059804901de 0x1af406485070dbe 0xd40948203017a) (w 0x3042cc817e8167 0x18540ca40c185b2 0xf9427a86090bb6 0x11d414882dd0cce))) (q (q (w 0xd438380b30e02 0x12b201ac0bd0d7a 0x16c4059c27908fa 0x36c04d40c98c16) (w 0x13b402484c504a6 0x1b7c10180c90e22 0x26e3e7870708fa 0xf4c47d8075062d)) (q (w 0x42407880f30516 0x26c018818f01b6 0xdaa04dc0570dbe 0xf1402f80d585fe) (w 0x1eec0d8852f0b4a 0x31405f858f0b5e 0x1e2c2e3860f0c12 0xb7414886ed0c96)))) (q (q (q (w 0x3be05e86bd0536 0x18242c785af01a9 0xb740c540d58c1e 0x16342d9857481e7) (w 0x2141e2805f01e6 0x12407783db07ba 0x11f423d846d0062 0x2f435e86ed0c96)) (q (w 0x3540b980388063 0x12b402f8271008e 0x6c429785a5078a 0x87c3dd80f3018a) (w 0x14ec2d885d30376 0x183c305860d0b1e 0x1bb4325829b0e22 0x1af416e82910062))) (q (q (w 0xc601a8057017a 0x69c0ea81ab05e1 0x1242d4831104a6 0x15c101830b0062) (w 0xb741488701006a 0x26c05e86bd0cce 0x1b7c01a87cf0e0e 0xe605b87008063)) (q (w 0xd402b87a50a0d 0xfd409540478062 0x227c005400d801a 0x1c3c390837d09ce) (w 0xa0416c881d0b32 0x1bb4325800d0e0e 0x3605e86bd00ae 0xaa412b84db0169))))) (q (q (q (q (w 0xb6405c81af0d9e 0x208204dc0bd0d7a 0xdc04d87130b36 0xb6402b800d0e02) (w 0x2372006c0bd0d7a 0x199c05e86bd05b2 0xc40238667001a 0x116434b400d806a)) (q (w 0xc62748039001a 0x85c367815f00ad 0x116438b8701110a 0x3434b802f0cce) (w 0x1a5c18480310e0e 0x36018851f001a 0x43a018c0db00ad 0x13c34440358962))) (q (q (w 0x146401bc51d001a 0x169a01cc47d0d2a 0x1ce43b881dd03c2 0x1a443c487b2808f) (w 0x3401b8695008e 0x146c01bc0030072 0x18c0d281128137 0x212c150876100ca)) (q (w 0xde01b809b0d12 0x5ec1f281990031 0x39c07480570b4e 0x212c313868b0176) (w 0x1a543d9860f0ace 0x194428d851d001a 0x1ce413e826d0656 0x9ec34480470d22)))) (q (q (q (w 0x660248003006e 0x3414f84e10249 0x14744428694806f 0x68401b804f0d12) (w 0xb0c07485a7034a 0x1ce4476861102c6 0x194400c82e10546 0x6600180390656)) (q (w 0x15a01bc2970139 0x75c14e403981ce 0x56c0eb8228808f 0x26e05986dc80c7) (w 0xb3c16881ff02b1 0x2ce1f68056813b 0x9205ac14500ad 0x12ec27640258502))) (q (q (w 0x2e628c800c816f 0x17aa05ec31f04c1 0x35623c88bf0bb2 0x89206dc0f10e59) (w 0xac401b408f811e 0x460f18010806f 0xe4c01983970085 0x184c18f806105f6)) (q (w 0x343c0809700a6 0x36c00e80770552 0x15c02780730196 0x10e05e800c8067) (w 0xb6c006819f003d 0x14e1d883db009e 0x17c41083c50dcd 0x3400f8053069a)))))) (q (q (q (q (q (w 0x2e200fc04f05b6 0x12029c01f01ae 0xadc2a8856b0052 0x16842c781610572) (w 0x1ba002c29b003e 0x4543f24029803e 0x187c27783db0616 0x35c00681e70cb6)) (q (w 0x124266829b064e 0x7c01480530cca 0xb9c0ef822680c3 0x6c42bd80ab015a) (w 0xae415b80eb037e 0x21bc0c2816104de 0x183c2c885a10b1e 0x133401480610c06))) (q (q (w 0x196c30f80490536 0xc9c06b800d03ce 0xa600f80530cca 0xdc08684590021) (w 0xa41708073032e 0x340f38045039e 0x14c332832701ae 0x12dc43a4011803e)) (q (w 0x35c00681e70002 0x116410e8327003e 0xc9c06b800d03ce 0x4400f80530cca) (w 0xa840434001886a 0xa600f81548023 0x90a00bc2af002d 0x130c11c40378386)))) (q (q (q (w 0x14e270800c808b 0x32030c4dd0019 0xc7c006406f8a36 0x3628b800c80e7) (w 0xc92043c4ff0809 0x13fc28f409789fe 0x32e08f8056817b 0x15a06bc13300ad)) (q (w 0x4d402b40db823a 0x3a6090805681cf 0x15a077c3f300ad 0x34402b407980f2) (w 0x34e069805681a3 0x15a078c3f500ad 0x63402b40f3831e 0x3de0c8805681eb))) (q (q (w 0x15a07cc13900ad 0x39402b40ff8262 0x40609b805681cb 0x15a03bc07700ad) (w 0x1d402b41038276 0x4260c4805680eb 0x15a086c18700ad 0x50402b410f827e)) (q (w 0x15e09e80568227 0x4561df8167010d 0x80c432880f0f05 0x1e0a08ec0f10382) (w 0x47208fc1c1082a 0x5ec033411d882a 0x219432c80c30243 0x5b408e811f07b6))))) (q (q (q (q (w 0x2334043411d8406 0x21e0ab883102ce 0x474344842b0f9e 0xec41e18678823b) (w 0x17c3a8834d0542 0x11e41848689051a 0x81c1e286d90006 0x47c0438890823f)) (q (w 0x482043c16f0f9e 0xa61ed80f10052 0xec405d834d1021 0x49614d811f8766) (w 0xf1401488c10d7e 0xc2c36c81c102da 0x196402f80870d5a 0xa6184868910ca))) (q (q (w 0xa4163825b0a49 0x5b4432865904a2 0x21c35683090d12 0x1042014c30b0db2) (w 0x1dd42e7883711d6 0x19c2aa84f707c6 0x30c0bd81430fc2 0x19e1e2805f0382)) (q (w 0x1ab40b7811d0db1 0x82014c029010e 0x860ce81d30072 0x11f418580990db1) (w 0xc14680290dba 0x11f44428206810f 0x26600180290dba 0x26401c843d10e5)))) (q (q (q (w 0x176c30480208133 0x21c04c86d910d6 0x21e00180290dba 0x1e1436c85fb0071) (w 0x21c34482a108b2 0x21e01486dd040e 0x1d4006826b012d 0x20c02683bb0116)) (q (w 0x5940ad8015020a 0x360078787052a 0x37c07285fb0cb1 0x1792007c0290dba) (w 0x20c2006c087001a 0x70c007800d0162 0xa436e80bb02ee 0x10c418380870d5a))) (q (q (w 0xa436e8475082a 0x3e4428658801b 0x562f280d309e1 0x8c400b80e905f1) (w 0x10ac0068890809b 0x179411a86be801b 0x34c07281010e4a 0xed404386ad0176)) (q (w 0xd341c380b30dae 0x11ec2bb834d0762 0x20e1c480290dba 0x22e01489010db9) (w 0x4bc31281470235 0x6ec01582b9025a 0xae061858f0ace 0x45c015860f0115))))))) (q (q (q (q (q (q (w 0x1b4431b80830186 0x11ec1b880870d5a 0xe2c1c480290dba 0xac22c880e8057) (w 0x1b6404386ad01f6 0x219432c402b801a 0xf8436e402b8056 0x116436c40838052)) (q (w 0x1cc131408b801a 0x1afc3a6849f00a6 0x21c35684b70536 0x25e01486dd08f6) (w 0x1b7423d808309e9 0x82425640838052 0x163c2d882b9057a 0x1ab4041860f0c16))) (q (q (w 0xa436e847b010e 0x2ec04580970d12 0x182c27a40838d82 0x1b7423d80830722) (w 0x1962041c02b0052 0xc1c1b583c50e8a 0xada015c02b0416 0x183c2c7802b012e)) (q (w 0x174427a86090b5e 0x20c1c780870d5a 0x1a2401486dd08f6 0x22c04386ad02da) (w 0x20e05983b28057 0x1a2204bc0ef0761 0xa436e845900fe 0x26604b800d0db2)))) (q (q (q (w 0x1ab432c880f0241 0x1b741f28689010e 0x116404980b18052 0x25c04c81ed087e) (w 0x3436c86d706aa 0x162049c06b0176 0x11a40f68689051a 0xa436e843f08b2)) (q (w 0x2c202cc00d0db2 0x3436c84590176 0xf5c05e8060812f 0xa402c83af012e) (w 0x1b64049841f00d6 0xa3412a4059801a 0x1a24407809b0372 0x1ab401484590036))) (q (q (w 0x2a00dc659010e 0x16b42c78721085a 0xf1402f836b0b6a 0xd340458689101e) (w 0x39432c85e50036 0x117402c803101a6 0x1b7436886370126 0x1b6404386ad0052)) (q (w 0x2e05d802b001a 0xf1402f88050571 0x21c3568659101e 0x1a405d88650d12) (w 0x1ab400686d90842 0xeea00dc00b010e 0x2c00d834d118e 0x3942f2400b860e))))) (q (q (q (q (w 0x2c04680b101a6 0x3436c84590176 0x18ec1ac88548017 0x2c00686d9076a) (w 0xc1c3fb83b28037 0x2c00686d906aa 0x180a006c00b076a 0xf6c25f830710ee)) (q (w 0x6c26283b300c2 0xa436e800b001a 0x1a22006c30b0017 0xae0e0801b8612) (w 0x18242ed87ad0035 0x11d400580870d5a 0xeca00dc0290dba 0x41c3d64059807e))) (q (q (w 0x21c35683090d12 0xa436e84750016 0x1ecc02940618db2 0x18435f84c10036) (w 0x18636c80290dba 0xecc00a808d001d 0x2c02c806106c2 0xa436e8475069a)) (q (w 0x3e251800d0db2 0x3c1ed801b09e9 0x1b7400686d908ea 0xed4006c34d0052) (w 0x1ab40158288801f 0x1b7423a80bb010e 0x3c18586d90052 0x2e00688c90016)))) (q (q (q (w 0x36089824505e1 0x186a007c0750225 0x81200ac7130bb6 0x6e0098091029e) (w 0x108a014c0cb0039 0xa3c00e82b10196 0xae03a807703f6 0x22202cc2a50e91)) (q (w 0x170a030c2a1003e 0x1bfa034c1db0396 0x13c33080b906b6 0x37442d82c280d7) (w 0x20ec3e680cd0efa 0x29400182a100d6 0x1ac28e86d880d7 0xb1444280d0810f))) (q (q (w 0x21c37f847d054e 0x1b6401786610006 0x1a43b0406b80d6 0x1fc348406980d6) (w 0x21c37f800300d2 0x1dc2e14069814a 0x3bc03c80b480d7 0x1b6402780b880ef)) (q (w 0x5c2e1407f8a3a 0x2d407480cb01ca 0x1aa00bc075001e 0x1ae08780b50196) (w 0x3a006c0db0019 0x3e0fd801705da 0x1ac06980e50b85 0x1ae12e833c802f)))))) (q (q (q (q (q (w 0x8a203ac06f0db1 0x1c20081ad045e 0xf6c05980ef0206 0x1fc37f80690d6e) (w 0x36c145833c810f 0x1e40778113001e 0x13427284e30802 0xf02007c6d9055e)) (q (w 0x3bc20084e30466 0x1b6400780170166 0x39c07f83b2801f 0x424020822d05e2) (w 0x1b64007833901ee 0xb9c1e68526801f 0x6c400d80090302 0x20f417e806b0d22))) (q (q (w 0x163c2e9814f01fa 0x31422e85910e86 0x180c307860d017e 0x1e2c2e380070802) (w 0x1b8431f83db0166 0xa6c03a84c70026 0x1a435b800f0d92 0x2194330807f0dfe)) (q (w 0x2603b83b30db2 0xaac04a83170431 0x53c41e84e703d6 0xf742c887430c12) (w 0x170c2c2871307c2 0x34c07287250b8e 0x1b8431f80090176 0xa6c03a86d90026)))) (q (q (q (w 0x1a435b800f0d92 0x1b22004c07f0dfe 0x10419d800f010e 0x1b6400480f70212) (w 0x182404f824e802f 0x1c942e187130456 0x2ec06980e501f2 0x1fc37f80690d6e)) (q (w 0x10419d800f0d92 0x1b6400480f70212 0x1982004c0170766 0x24432800f8afa) (w 0xd2004c06900ea 0x2400f86610062 0x23fa00bc0690d6e 0x6c407580ab0af6))) (q (q (w 0x21bc0c2808f04de 0x11742c885a1000a 0x1c20086030c1e 0xf6c077878b0b8e) (w 0xa6c00486e10c7e 0x1b2426680690d6e 0x7d2002c07f0dfe 0x3d4086804100a6)) (q (w 0x2400f8661002e 0xeca003c0690d6e 0x1c0188083000a 0x1adc004801f0cc2) (w 0x16004804f00d2 0x1e00f883b0cc1 0x1435b82d90d22 0x1bfa002c00900d2))))) (q (q (q (q (w 0x1982004c07f046e 0x1adc00f801790ca 0x1b6200dc07500d2 0x1e03486b7000e) (w 0x1bfc00d80c90011 0xd6002869100fe 0x182c2d885b9069d 0x1bfc002847d0012)) (q (w 0xd4101801b00fe 0x1b64017800e800b 0x18fc0604009809e 0x1bfc00286910db2) (w 0x1b8403486b700fe 0x50c00b400f80de 0x16fc307853b0d22 0x1bfc03486b7001e))) (q (q (w 0x1c007c00500fe 0x5ec1338352800f 0x1a435b802f0cc2 0x1fc37f800507ca) (w 0x6c0048007001e 0x1a12002c069001e 0x222003c01f0032 0x97c044400985b2)) (q (w 0x5e3dc8004801f 0x3e005800f0009 0x3c00181bd01a9 0xca007c00b000a) (w 0x85200dc02704c2 0x1c4c29b859b1102 0xc400d80510b16 0x6e14080050382)))) (q (q (q (w 0x2ec02a88470215 0x19940be87950222 0x882017c2810382 0x1f0419b81d102ea) (w 0x542cd85ed04fe 0xbc00d8479004a 0x199437486470502 0x1435d81c10012)) (q (w 0x38442380a08013 0x3c332800b0012 0x2b405582128013 0x21bc0c282b90a9e) (w 0x183c2c885a10b1e 0xa6c26687110c06 0x9640e281b70026 0x8041838194801f))) (q (q (w 0xbd2004c0090ca2 0x7c08c401b81d2 0x2c00280a3004b 0xc35d402f8012) (w 0x7ba00fc6dd003e 0x7c0de827505be 0xbc00486dd000a 0x7c0038688803f)) (q (w 0x1cc00d40078012 0x1e05c80068013 0x3bc1d9401b9076 0x10c15480090932) (w 0x124004c19700a6 0x6c32d861f001e 0xc044800b08ea 0x534063400f800a))))))))) (q (q (q (q (q (q (w 0x2134487883b0c3e 0x16842c785db0ba6 0xa1430786090c1a 0x5f410d84f504e6) (w 0x22423a800f07ca 0x14003800b0006 0x11d40188430801f 0x3b200dc309082a)) (q (w 0x15042b6815106c6 0xad43b7838b00e2 0x10cc3da81c5036e 0x159c2ed85b10fea) (w 0x183c304860b0e3e 0xf940be84f50c06 0x11d418484150036 0x2200dc2030026))) (q (q (w 0x2bc01b400985c2 0xc2420a85bd016e 0x16440d182e308c2 0x10bc30182730652) (w 0xa6c26687110e9a 0x187c32d801308ea 0x55c1fd824a803f 0xf9427a860d0ba6)) (q (w 0x6c00f80490012 0x1423a8007001e 0x2600580030112 0x24003883b0cc9) (w 0x2605c800b004a 0x1c00280a90111 0x6e005800f8012 0x7e00380390059)))) (q (q (q (w 0x219c012c0610589 0x7e00f801a805b 0x6c00f80390059 0x104200dc00b000e) (w 0x22fc2f985d302f2 0x7e0be8665078a 0xa5420a80650885 0x168419982fd0022)) (q (w 0x7c47b83e50c1e 0x2e423c827b1076 0x240be8007000a 0x1bc005800f0036) (w 0x2606b82f0800f 0x2a007c05911d9 0x46003804f0a3a 0x4434a88d70611))) (q (q (w 0x6e0448007000a 0x219401e857d11bd 0x131c04481c30b7a 0x6e00280070036) (w 0x1474238800f1115 0x1423c85b90bd2 0x13c005801b0032 0x6c00c8309000e)) (q (w 0xbf42b08308801f 0x131c00282a102d2 0x180c38f8743000e 0x3c00d80190042) (w 0x542be820c801f 0x140de8479000e 0x19942be8250802b 0x21940f985ed002a))))) (q (q (q (q (w 0x1c00780050112 0x20cc41e854c802b 0xc5c0248095047a 0x7c444985a905fa) (w 0x199402f8675041e 0x1dd42d789110022 0x17ac2f687430af2 0x21940f985e90bea)) (q (w 0x13c0058479002a 0x3c13c81bd000e 0x21d40074011800a 0x3e0088007098e) (w 0x16c0c086eb02b9 0x38c0034011878a 0xeea00ac00508ea 0x7e3fb801b822a))) (q (q (w 0x861d9803f0761 0x7606980e50039 0x2a015c2650055 0x1e4015402d809e) (w 0x36006828a8057 0x1992017c0cf0009 0x15e4303403390ca 0xa0c1d5805d0bea)) (q (w 0xd344474035800a 0xde1d983b507b6 0xee05a803b076d 0xc607880f30062) (w 0x1c26380370009 0xf600780030112 0xf405d85f1032d 0x3c00180890382)))) (q (q (q (w 0x199446f800508ea 0xc4106403d90ca 0x199201ec03d0063 0xc401e8865002a) (w 0x8b4004824e8063 0x3dc14581fb0082 0x18c1bc40098212 0x193418a80cb05d6)) (q (w 0x9ac01d833d00ae 0xbc201dc00f04ba 0x10411680470052 0xec08480f70672) (w 0x974015826b003a 0x8c41274029801e 0x2405a800d003a 0x96404440098056))) (q (q (w 0xc2be800508ea 0x1e82006c007001e 0x17d4024853b106a 0x7aa00ec023107a) (w 0x101c1af801d0022 0x15f4044801307fe 0x168c003800f0006 0x3640a44011810a)) (q (w 0x76193830d02e6 0x142400e85b70e21 0x4c26380110fb6 0x15f400284750112) (w 0x164c003800f0006 0x461f083dd0246 0x4405f82930019 0x1400780030112)))))) (q (q (q (q (q (w 0x361ee83e1010a 0x1f404082870f45 0x1c2638327001e 0x32008c00508ea) (w 0x3600380050a02 0x6d400685830021 0xc41e283e107ba 0x1c4688004801b)) (q (w 0x54003800d093a 0x6040258210801b 0x3c2098023095a 0xc419383c50296) (w 0x18242d786030e86 0x18342e9860b0b62 0x11d400384c709d6 0x224009800d000a))) (q (q (w 0x272006c00f0006 0xc2008c33d01ee 0xc044800d019e 0xc22006c005001e) (w 0xa4024829b008a 0x2200ac005000e 0x17c08f4009804e 0xa6c00281c1078a)) (q (w 0x5434a80090092 0x76426883fd0792 0x15f4234838d08d6 0xc0448031000e) (w 0xf6c002800f001a 0x127c0bc8882802b 0xa402484d30612 0x4200ec013000e)))) (q (q (q (w 0x122008c0270552 0x7341348011024a 0x1c2be83c500be 0x1a540e083db0062) (w 0xc0448015003a 0x8e002800f001a 0x8c00bc8d5002d 0x5400e86950382)) (q (w 0x340018089000e 0x55a00ac005001e 0x127c26983c5113a 0x1c01483090092) (w 0x24130864c803b 0x23ac3b14009804e 0x7c1ae8247094a 0x124269829b023e))) (q (q (w 0x11a423b846b0012 0x704003857d0c8e 0x1a5402f83c5000a 0x2240098015003a) (w 0x34018800f0006 0x6cc2af806c8013 0x163c3ba82fd0d8e 0x16b419e85910e86)) (q (w 0x5ac0b985ab0b6a 0x11741ae841d0cea 0xa6c08f864d003e 0x9c4008804909a6) (w 0x2401a81cd04d2 0x15f432383c500be 0x7434a81c1000e 0x2240188013002a))))) (q (q (q (q (w 0x14007800d0006 0x4400480168023 0x5400e86950382 0x3400180890026) (w 0xc40078007000a 0xf143a740098a3a 0x196c1a2833f0682 0x1ba423a800510ca)) (q (w 0xb400280090a3a 0x17ec0024009800e 0xc2432888c50012 0x36003802d10ca) (w 0xc1c00f80a70035 0x19a006c00d000e 0x2416e807b0c8e 0xc044800d0382))) (q (q (w 0x46002800f000e 0xf9414480bb006d 0x440198475098e 0x22400681c10012) (w 0x1c002800f0006 0x16003802d0a3a 0x224374802f0019 0x219432d800f0006)) (q (w 0x1c016851d000a 0x12003c459000b 0xc2c00240098876 0x2240008004801b) (w 0xf5401080088003 0xc1c1dd801b003e 0x16005806f001a 0xe00180018002)))) (q (q (w 0x1e1400c86c1033d 0x1403080010072 0x1401280008013 0x2c05d83208017) (w 0x400480070032 0xe43604007800a 0x17ac39081d309ea 0x834332847d095a)) (w 0x4002800704f6 0x8650006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h48 h56 h58 h64 h91 h92 h94 h100 h106 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u108 := (R u124 (R u107 (R u106 Z2252 106) 107) 124)
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u128 := (R u124 (R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123) 124)
  have u116 := (R u124 (R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2478315 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z966,(R u107 Z2420 107),Z3868⟩,⟨(R u7 Z312 7),(R u56 Z1200 56),Z2770,Z3979⟩,⟨Z571,Z1556,Z3227,Z4157⟩,⟨(R u48 Z776 48),(R u101 Z1899 101),Z3534,(R u48 Z776 48)⟩⟩,⟨⟨(R u1 Z36 1),Z1025,(R u121 Z2523 121),Z3896⟩,⟨(R u71 Z365 71),(R u121 (R u91 Z1265 91) 121),(R u56 Z2813 56),Z4004⟩,⟨Z635,(R u91 Z1597 91),Z3317,Z635⟩,⟨(R u65 Z843 65),Z1957,Z3619,(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1102 u30 30),Z2594,Z3928⟩,⟨Z446,Z1322,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z4051⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1672 1) 37),Z3375,(R Z702 u94 94)⟩,⟨Z879,(R (R (R u107 Z2221 107) u108 108) u123 123),Z3675,Z879⟩⟩,⟨⟨Z178,(R u71 Z1163 71),(R u37 Z2716 37),Z3954⟩,⟨(R u106 Z482 106),Z1447,(R u121 Z3144 121),Z4091⟩,⟨(R u71 Z745 71),(R Z1814 u100 100),Z3446,(R u71 Z745 71)⟩,⟨Z908,(R u48 Z2343 48),Z3784,Z908⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z981,(R u48 Z2448 48),Z3876⟩,⟨(R u71 Z320 71),Z1209,Z2786,Z3984⟩,⟨(R (R Z595 u92 92) u108 108),Z1568,(R Z3232 u64 64),(R (R Z595 u92 92) u108 108)⟩,⟨Z787,(R u37 Z1910 37),Z3566,Z787⟩⟩,⟨⟨(R u1 Z43 1),(R Z1049 u5 5),Z2537,Z3900⟩,⟨Z386,(R u121 (R u91 Z1274 91) 121),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4016⟩,⟨Z652,Z1611,Z3322,Z652⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1997 71) 101),Z3651,(R u65 Z856 65)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1123 u94 94),(R Z2616 u52 52),Z3936⟩,⟨(R Z462 u42 42),(R (R Z1339 u94 94) u122 122),(R u57 Z3110 57),Z4059⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),Z3386,(R u7 Z713 7)⟩,⟨Z891,(R u37 Z2281 37),Z3756,Z891⟩⟩,⟨⟨Z247,Z1182,Z2753,Z3960⟩,⟨(R u106 Z486 106),Z1473,Z3158,Z4099⟩,⟨(R u71 Z751 71),(R (R (R u36 Z1843 36) u40 40) u52 52),Z3488,(R u71 Z751 71)⟩,⟨Z913,(R Z2354 u42 42),Z3826,Z913⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z994 u52 52),(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3880⟩,⟨(R u71 Z330 71),Z1220,Z2798,Z3993⟩,⟨Z602,(R u91 Z1580 91),(R Z3236 u64 64),Z602⟩,⟨Z798,(R Z1931 u40 40),Z3589,Z798⟩⟩,⟨⟨(R u65 Z63 65),Z1054,Z2560,Z3904⟩,⟨(R u65 Z415 65),(R u121 Z1280 121),(R u57 Z2920 57),Z4021⟩,⟨Z679,(R (R Z1629 u30 30) u64 64),Z3328,Z679⟩,⟨Z866,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3656,Z866⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1127 u94 94),(R u116 Z2630 116),Z3940⟩,⟨Z472,(R (R (R u91 Z1390 91) u92 92) u123 123),(R u57 Z3117 57),Z4065⟩,⟨(R u7 Z722 7),(R u36 Z1728 36),Z3415,(R u7 Z722 7)⟩,⟨Z897,(R u101 Z2310 101),Z3761,Z897⟩⟩,⟨⟨(R Z270 u5 5),(R u56 Z1189 56),Z2760,Z3965⟩,⟨(R u91 Z522 91),(R Z1494 u94 94),(R (R Z3182 u30 30) u64 64),Z4120⟩,⟨Z764,(R u37 Z1875 37),Z3509,Z764⟩,⟨Z917,(R u106 Z2372 106),Z3830,Z917⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u116 Z1000 116),(R u57 Z2497 57),Z3884⟩,⟨(R u7 Z337 7),Z1235,(R Z2802 u120 120),Z3999⟩,⟨(R Z621 u5 5),(R u91 Z1585 91),(R u128 (R u124 Z3291 124) 128),(R Z621 u5 5)⟩,⟨Z811,(R u101 Z1937 101),Z3615,Z811⟩⟩,⟨⟨(R u65 Z67 65),(R Z1075 u69 69),(R (R Z2567 u52 52) u58 58),Z3910⟩,⟨(R Z436 u105 105),(R (R Z1311 u30 30) u58 58),(R u57 Z2927 57),Z4029⟩,⟨Z689,(R u128 Z1642 128),Z3337,Z689⟩,⟨Z875,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3663,Z875⟩⟩,⟨⟨Z158,(R u7 Z1145 7),(R u124 (R u116 Z2688 116) 124),Z3945⟩,⟨Z478,Z1405,(R u121 Z3137 121),Z4073⟩,⟨(R u71 Z736 71),(R u106 Z1758 106),Z3436,(R u71 Z736 71)⟩,⟨Z903,(R Z2325 u105 105),Z3776,Z903⟩⟩,⟨⟨Z293,(R u56 Z1195 56),(R u56 Z2766 56),Z3970⟩,⟨(R u107 (R u91 Z538 91) 107),(R Z1498 u94 94),(R u128 Z3187 128),Z4130⟩,⟨Z770,(R u101 Z1890 101),Z3515,Z770⟩,⟨(R u91 Z948 91),(R Z2379 u112 112),Z3837,(R u91 Z948 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z970,(R u107 Z2427 107),Z3873⟩,⟨(R u7 Z315 7),(R u56 Z1201 56),Z2771,Z3980⟩,⟨Z572,Z1557,Z3228,Z4160⟩,⟨(R u48 Z777 48),(R u101 Z1901 101),Z3545,(R u48 Z777 48)⟩⟩,⟨⟨(R u1 Z37 1),Z1032,(R u121 Z2525 121),Z3897⟩,⟨(R u71 Z366 71),(R u121 Z1268 121),(R u56 Z2815 56),Z4011⟩,⟨Z644,(R u91 Z1598 91),Z3318,Z644⟩,⟨(R u65 Z845 65),(R u37 (R u7 Z1971 7) 37),Z3620,(R u65 Z845 65)⟩⟩,⟨⟨Z87,Z1103,Z2613,Z3929⟩,⟨Z452,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z3010 57),Z4052⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1677 1) 37),Z3382,(R Z703 u94 94)⟩,⟨Z882,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3701,Z882⟩⟩,⟨⟨Z179,(R u71 Z1167 71),(R u37 Z2719 37),Z3955⟩,⟨Z483,(R Z1469 u30 30),(R u121 Z3149 121),Z4092⟩,⟨(R u71 Z746 71),(R u36 Z1820 36),Z3452,(R u71 Z746 71)⟩,⟨Z909,(R u48 Z2344 48),Z3789,Z909⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z982,(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3877⟩,⟨(R u71 Z321 71),Z1210,Z2788,Z3985⟩,⟨(R (R Z596 u92 92) u108 108),Z1569,(R Z3233 u64 64),(R (R Z596 u92 92) u108 108)⟩,⟨Z790,(R u37 Z1912 37),Z3568,Z790⟩⟩,⟨⟨(R u1 Z44 1),Z1050,Z2541,Z3901⟩,⟨(R u1 Z392 1),(R u121 (R u91 Z1276 91) 121),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),Z4018⟩,⟨(R Z675 u30 30),Z1614,Z3324,(R Z675 u30 30)⟩,⟨Z859,(R u101 (R u71 Z1999 71) 101),Z3652,Z859⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1124 u94 94),(R Z2618 u52 52),Z3937⟩,⟨Z467,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z3111 57),Z4060⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1704 65) 101),Z3388,(R u7 Z714 7)⟩,⟨Z892,(R u37 Z2285 37),Z3758,Z892⟩⟩,⟨⟨Z261,Z1183,(R u56 Z2754 56),Z3961⟩,⟨Z487,Z1487,(R (R Z3179 u58 58) u64 64),Z4100⟩,⟨Z758,(R (R (R u36 Z1844 36) u40 40) u52 52),Z3491,Z758⟩,⟨Z914,(R u106 Z2361 106),Z3827,Z914⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z995 u52 52),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3881⟩,⟨(R u71 (R Z333 u69 69) 71),Z1222,Z2799,Z3994⟩,⟨Z605,Z1581,(R u128 Z3240 128),Z605⟩,⟨Z801,(R u101 Z1933 101),Z3610,Z801⟩⟩,⟨⟨(R u65 Z64 65),Z1058,(R (R Z2562 u52 52) u58 58),Z3907⟩,⟨(R u65 Z418 65),Z1288,(R u57 Z2922 57),Z4023⟩,⟨Z680,(R (R Z1630 u30 30) u64 64),Z3331,Z680⟩,⟨Z868,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3658,Z868⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1128 u94 94),Z2636,Z3941⟩,⟨(R u106 Z473 106),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u57 Z3118 57),Z4066⟩,⟨(R u7 Z723 7),(R Z1737 u42 42),Z3424,(R u7 Z723 7)⟩,⟨Z899,(R u101 Z2311 101),Z3762,Z899⟩⟩,⟨⟨Z285,(R u56 Z1191 56),Z2762,Z3966⟩,⟨(R u91 Z525 91),(R Z1495 u94 94),(R (R Z3183 u30 30) u58 58),Z4122⟩,⟨(R u48 Z765 48),(R u37 Z1879 37),Z3510,(R u48 Z765 48)⟩,⟨(R Z938 u27 27),(R u106 Z2373 106),Z3831,(R Z938 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1002,(R u57 Z2499 57),Z3885⟩,⟨(R u71 Z361 71),(R u57 Z1242 57),(R Z2805 u120 120),Z4001⟩,⟨(R Z625 u5 5),(R u91 Z1590 91),(R u128 (R u124 Z3297 124) 128),(R Z625 u5 5)⟩,⟨(R u1 Z814 1),(R u101 Z1938 101),Z3616,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z68 65),Z1076,(R u116 Z2570 116),Z3914⟩,⟨Z440,(R Z1312 u58 58),(R (R u57 Z2929 57) u58 58),Z4032⟩,⟨Z693,(R u128 Z1652 128),Z3339,Z693⟩,⟨Z876,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3665,Z876⟩⟩,⟨⟨(R u36 Z159 36),(R u7 Z1148 7),(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3946⟩,⟨(R u106 Z479 106),Z1406,(R u121 Z3138 121),Z4074⟩,⟨(R u71 Z739 71),(R Z1761 u100 100),Z3437,(R u71 Z739 71)⟩,⟨Z904,Z2329,Z3778,Z904⟩⟩,⟨⟨(R Z295 u69 69),(R u56 Z1197 56),(R u56 Z2767 56),Z3974⟩,⟨Z546,Z1499,(R u128 Z3198 128),Z4131⟩,⟨(R u48 Z771 48),(R u101 Z1891 101),Z3519,(R u48 Z771 48)⟩,⟨(R u91 Z952 91),Z2382,Z3854,(R u91 Z952 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z971,(R Z2432 u112 112),Z3874⟩,⟨(R u7 Z316 7),(R u56 Z1202 56),Z2772,Z3981⟩,⟨Z574,Z1562,Z3229,Z4161⟩,⟨(R u48 Z778 48),(R u101 (R Z1904 u69 69) 101),Z3563,(R u48 Z778 48)⟩⟩,⟨⟨(R u1 Z39 1),(R Z1044 u5 5),(R u121 Z2529 121),Z3898⟩,⟨(R u71 Z367 71),(R u121 Z1270 121),(R u56 Z2863 56),Z4012⟩,⟨(R Z647 u69 69),Z1603,Z3319,(R Z647 u69 69)⟩,⟨(R u65 Z847 65),(R u37 (R u7 Z1973 7) 37),Z3641,(R u65 Z847 65)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1105,Z2614,Z3930⟩,⟨Z454,(R (R (R Z1337 u92 92) u94 94) u122 122),Z3105,Z4054⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1678 1) 37),Z3384,(R Z704 u94 94)⟩,⟨Z884,(R u48 (R u36 Z2241 36) 48),Z3742,Z884⟩⟩,⟨⟨Z184,(R u71 Z1169 71),Z2722,Z3958⟩,⟨(R u106 Z484 106),(R Z1470 u30 30),(R u121 Z3150 121),Z4093⟩,⟨(R u71 Z748 71),(R (R (R u36 Z1839 36) u40 40) u52 52),Z3456,(R u71 Z748 71)⟩,⟨Z910,(R u48 Z2345 48),Z3801,Z910⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z992 u52 52),(R (R u48 Z2458 48) u64 64),Z3878⟩,⟨(R u71 Z327 71),Z1213,Z2796,Z3986⟩,⟨(R (R Z597 u92 92) u108 108),(R Z1574 u27 27),(R Z3234 u64 64),(R (R Z597 u92 92) u108 108)⟩,⟨Z795,(R u37 Z1913 37),Z3569,Z795⟩⟩,⟨⟨(R u1 Z45 1),Z1051,Z2547,Z3902⟩,⟨(R u1 Z396 1),(R u121 (R u91 Z1277 91) 121),(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),Z4019⟩,⟨(R Z677 u30 30),Z1623,Z3325,(R Z677 u30 30)⟩,⟨Z864,(R (R Z2086 u42 42) u43 43),Z3653,Z864⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1125,(R Z2619 u52 52),Z3938⟩,⟨Z469,(R u91 Z1381 91),(R u57 Z3112 57),Z4063⟩,⟨(R u7 Z719 7),Z1712,Z3390,(R u7 Z719 7)⟩,⟨Z894,(R u37 Z2291 37),Z3759,Z894⟩⟩,⟨⟨Z264,(R u56 Z1186 56),(R u56 Z2755 56),Z3962⟩,⟨Z493,Z1489,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4101⟩,⟨Z759,(R u37 Z1873 37),Z3501,Z759⟩,⟨Z915,(R u106 Z2362 106),Z3828,Z915⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z996 u52 52),(R u57 Z2490 57),Z3882⟩,⟨Z334,Z1225,(R Z2800 u120 120),Z3997⟩,⟨Z609,Z1582,(R u128 Z3241 128),Z609⟩,⟨(R Z808 u112 112),(R u101 Z1934 101),Z3613,(R Z808 u112 112)⟩⟩,⟨⟨(R u65 Z65 65),Z1067,(R (R Z2563 u52 52) u58 58),Z3908⟩,⟨(R u65 Z421 65),Z1302,(R u57 Z2923 57),Z4024⟩,⟨Z682,(R Z1631 u64 64),Z3333,Z682⟩,⟨Z869,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3660,Z869⟩⟩,⟨⟨Z141,(R u7 Z1137 7),(R u124 (R u116 Z2675 116) 124),Z3942⟩,⟨(R u106 Z476 106),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u121 Z3132 121),Z4068⟩,⟨(R u7 Z725 7),(R u106 Z1755 106),Z3433,(R u7 Z725 7)⟩,⟨Z901,(R u101 Z2316 101),Z3763,Z901⟩⟩,⟨⟨Z287,Z1193,(R u56 Z2764 56),Z3967⟩,⟨(R u107 (R u91 Z529 91) 107),(R Z1496 u94 94),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4128⟩,⟨(R u48 Z768 48),(R u37 Z1880 37),Z3512,(R u48 Z768 48)⟩,⟨(R Z943 u27 27),(R u106 Z2374 106),Z3832,(R Z943 u27 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1017 u92 92),(R u121 Z2516 121),Z3886⟩,⟨(R u71 Z362 71),(R u57 Z1244 57),(R u56 Z2808 56),Z4002⟩,⟨Z628,(R u91 Z1591 91),(R u128 (R u124 Z3303 124) 128),Z628⟩,⟨(R u1 Z817 1),(R u101 Z1939 101),Z3617,(R u1 Z817 1)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1097 u30 30),(R u116 Z2583 116),Z3920⟩,⟨Z441,(R (R Z1313 u30 30) u58 58),(R u121 Z2939 121),Z4033⟩,⟨(R Z699 u94 94),(R (R Z1653 u92 92) u94 94),Z3341,(R Z699 u94 94)⟩,⟨Z877,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3666,Z877⟩⟩,⟨⟨(R u36 Z160 36),(R u7 Z1149 7),Z2700,Z3947⟩,⟨Z480,Z1408,(R u121 Z3142 121),Z4077⟩,⟨(R u71 Z740 71),Z1765,Z3439,(R u71 Z740 71)⟩,⟨Z905,(R u48 Z2332 48),Z3780,Z905⟩⟩,⟨⟨(R u7 Z303 7),(R u56 Z1198 56),(R u56 Z2768 56),Z3975⟩,⟨Z569,Z1553,(R (R Z3209 u94 94) u122 122),Z4153⟩,⟨(R u48 Z774 48),(R u101 Z1892 101),Z3524,(R u48 Z774 48)⟩,⟨(R u91 Z958 91),(R u48 Z2385 48),Z3861,(R u91 Z958 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z973,(R u48 Z2439 48),Z3875⟩,⟨(R u7 (R Z317 u5 5) 7),Z1203,Z2784,Z3983⟩,⟨Z577,Z1563,Z3231,Z4167⟩,⟨Z785,Z1905,Z3564,Z785⟩⟩,⟨⟨(R u1 Z41 1),(R Z1046 u5 5),(R u121 Z2532 121),Z3899⟩,⟨(R u71 Z368 71),(R u121 Z1271 121),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z4015⟩,⟨(R Z651 u69 69),Z1606,Z3321,(R Z651 u69 69)⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z3645,(R u65 Z849 65)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1109,(R Z2615 u52 52),Z3935⟩,⟨Z457,(R (R Z1338 u92 92) u122 122),(R u57 Z3106 57),Z4055⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1692 65) 101),Z3385,(R u7 Z707 7)⟩,⟨Z887,(R u37 Z2278 37),Z3746,Z887⟩⟩,⟨⟨(R Z189 u100 100),(R u71 Z1172 71),(R u101 Z2736 101),Z3959⟩,⟨(R u106 Z485 106),(R Z1472 u30 30),Z3155,Z4094⟩,⟨(R u71 Z749 71),(R (R u36 Z1842 36) u52 52),Z3458,(R u71 Z749 71)⟩,⟨Z912,Z2349,Z3823,Z912⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z993 u52 52),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3879⟩,⟨(R u71 Z328 71),Z1219,Z2797,Z3988⟩,⟨(R (R Z598 u92 92) u108 108),(R Z1579 u27 27),(R Z3235 u64 64),(R (R Z598 u92 92) u108 108)⟩,⟨Z796,(R u37 Z1914 37),Z3570,Z796⟩⟩,⟨⟨(R u65 Z62 65),Z1053,Z2548,Z3903⟩,⟨(R u1 Z405 1),(R u121 Z1279 121),(R u57 Z2919 57),Z4020⟩,⟨(R Z678 u30 30),(R (R Z1628 u30 30) u64 64),Z3327,(R Z678 u30 30)⟩,⟨Z865,(R u106 Z2161 106),Z3654,Z865⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1126 u94 94),(R u116 Z2623 116),Z3939⟩,⟨(R u106 Z470 106),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u57 Z3116 57),Z4064⟩,⟨(R u7 Z720 7),(R u36 Z1724 36),Z3412,(R u7 Z720 7)⟩,⟨Z895,(R u101 Z2304 101),Z3760,Z895⟩⟩,⟨⟨(R Z269 u5 5),Z1187,(R u56 Z2757 56),Z3964⟩,⟨(R (R Z519 u27 27) u43 43),Z1490,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4102⟩,⟨Z761,(R u37 Z1874 37),Z3505,Z761⟩,⟨Z916,Z2365,Z3829,Z916⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z999,(R u57 Z2493 57),Z3883⟩,⟨(R u7 Z335 7),(R Z1233 u120 120),(R Z2801 u120 120),Z3998⟩,⟨Z615,(R u91 Z1584 91),(R u128 Z3247 128),Z615⟩,⟨(R Z809 u112 112),(R u101 Z1936 101),Z3614,(R Z809 u112 112)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1072 u69 69),(R (R Z2565 u52 52) u58 58),Z3909⟩,⟨(R u65 Z424 65),(R (R Z1310 u30 30) u58 58),(R u57 Z2925 57),Z4028⟩,⟨Z685,(R (R Z1632 u30 30) u64 64),Z3335,Z685⟩,⟨Z873,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3661,Z873⟩⟩,⟨⟨(R u36 Z156 36),(R u7 Z1139 7),(R u124 (R u116 Z2682 116) 124),Z3944⟩,⟨Z477,(R (R u91 Z1393 91) u123 123),(R u121 Z3136 121),Z4069⟩,⟨(R u71 Z733 71),(R u106 Z1756 106),Z3434,(R u71 Z733 71)⟩,⟨Z902,(R u101 Z2317 101),Z3764,Z902⟩⟩,⟨⟨Z290,Z1194,(R u56 Z2765 56),Z3969⟩,⟨(R u107 (R u91 Z535 91) 107),(R Z1497 u94 94),(R u128 Z3186 128),Z4129⟩,⟨Z769,(R u37 (R Z1888 u5 5) 37),Z3514,Z769⟩,⟨(R u91 Z945 91),Z2375,Z3833,(R u91 Z945 91)⟩⟩⟩,⟨⟨⟨Z35,Z1023,(R u121 Z2519 121),Z3895⟩,⟨(R u71 Z363 71),(R u57 Z1245 57),(R u56 Z2811 56),Z4003⟩,⟨Z631,(R u91 Z1592 91),(R u128 (R (R Z3314 u112 112) u120 120) 128),Z631⟩,⟨(R u65 Z840 65),(R u101 Z1940 101),Z3618,(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1098 u30 30),(R Z2592 u122 122),Z3927⟩,⟨Z443,(R (R Z1314 u30 30) u58 58),(R u121 Z2941 121),Z4050⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1666 1) 37),Z3372,(R Z701 u94 94)⟩,⟨Z878,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3670,Z878⟩⟩,⟨⟨(R u36 Z161 36),(R u71 Z1158 71),(R u37 Z2710 37),Z3949⟩,⟨(R u106 Z481 106),Z1411,(R u121 Z3143 121),Z4078⟩,⟨(R u71 Z742 71),(R Z1791 u43 43),Z3445,(R u71 Z742 71)⟩,⟨Z907,Z2339,Z3783,Z907⟩⟩,⟨⟨(R u7 Z306 7),Z1199,(R u56 Z2769 56),Z3978⟩,⟨Z570,Z1555,Z3211,Z4156⟩,⟨Z775,(R u101 Z1898 101),Z3531,Z775⟩,⟨(R u91 Z961 91),(R u48 Z2392 48),Z3866,(R u91 Z961 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
