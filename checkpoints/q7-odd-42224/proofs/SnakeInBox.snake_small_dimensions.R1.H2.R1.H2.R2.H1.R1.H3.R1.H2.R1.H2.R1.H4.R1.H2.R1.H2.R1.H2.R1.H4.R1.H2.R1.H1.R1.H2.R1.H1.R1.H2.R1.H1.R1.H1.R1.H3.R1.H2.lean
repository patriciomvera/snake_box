import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2313460 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12482895930) (lf 286739) (lf 286739)) (lf 96218878664867) (lf 132506252353741) (lf 1007715)) (node (node (lf 1695919) (lf 117661971955796) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 1008925627771322520) (lf 141304224653533)) (node (lf 7895918115861830975622) (lf 69823350956091) (lf 9371950412022486253726) (lf 3309873)) (node (lf 106113677861009) (lf 7822338331541218279556) (lf 7449960491) (lf 105563317338136))) (node (node (node (lf 2508919334607006007301) (lf 117660629778496) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 486415151055323148) (lf 14430150867) (lf 2056419)) (node (node (lf 5570207763) (lf 138553498501216) (lf 5570207763) (lf 5570207763)) (lf 29140480991253) (lf 9224371956933029675162) (lf 140204578824415)) (node (lf 972865490711117960) (lf 106115691372703) (lf 141302345474209) (lf 3318163)) (node (lf 15235113123) (lf 43985364615176) (lf 68726792429645) (lf 105564659515436))) (node (node (node (lf 1122439) (lf 15301640259) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 121510330785941) (lf 17114783927)) (node (lf 3556974613) (lf 105015642742935) (lf 8389369933) (lf 141304224686305)) (node (lf 50579279872012) (lf 4362592305) (lf 8634112179769926238370) (lf 12080701492)) (node (lf 15369412773) (lf 1053962173398220994) (lf 139104127393965) (lf 12080144436))) (node (node (node (lf 3020005381) (lf 16107765832) (lf 3020005381) (lf 3020005381)) (lf 16174686383) (lf 8191327264458147414166) (lf 16980599019)) (node (lf 954846693886673028) (lf 434201) (lf 53332690034719) (lf 3162383)) (node (lf 14966579355) (lf 1630403) (lf 60480052314150) (lf 14362001415)) (node (lf 127005875364007) (lf 14832738445) (lf 9372026984762366017742) (lf 13087719478)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 123709085524113) (lf 811059)) (node (node (lf 5436088337) (lf 16107864148) (lf 5436088337) (lf 5436088337)) (lf 3959840787) (lf 8255152219) (lf 1153060609606910172)) (node (lf 88520954929301) (lf 69823350956063) (lf 53332622934048) (lf 3227973)) (node (lf 1008894837821472912) (lf 1630279) (lf 15906726115) (lf 13892780056))) (node (node (node (lf 10000375941) (lf 16107700288) (lf 10000375941) (lf 10000375941)) (lf 1062946280693907620) (lf 14430134419) (lf 1859763)) (node (node (lf 10403094675) (lf 138553766936676) (lf 10403094675) (lf 10403094675)) (lf 134152566751396) (lf 6510321755) (lf 9445881521099734106334)) (node (lf 3959644179) (lf 105015911309487) (lf 9445746397716005191840) (lf 3244399)) (node (lf 55528894275619) (lf 7969930299079227113608) (lf 132507057873125) (lf 13892943916))) (node (node (node (lf 1122313) (lf 1966147) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 9003002018649834406084) (lf 1144050110474928310)) (node (lf 5704425477) (lf 1107989974220161190) (lf 123709890928845) (lf 1157564759124345056)) (node (lf 6375612447) (lf 106115624206496) (lf 59380406698020) (lf 12483354682)) (node (lf 125906229436549) (lf 6241755205) (lf 9298226494919463764140) (lf 13893009460))) (node (node (node (lf 112159850864772) (lf 14228774996) (lf 112159850864772) (lf 112159850864772)) (lf 16174686381) (lf 9076798001593970114710) (lf 17114816731)) (node (lf 47832446984211) (lf 279255615845777434) (lf 69825364451415) (lf 3293455)) (node (lf 8191210140627843104918) (lf 46734412161093) (lf 1974503) (lf 15301640199)) (node (lf 1368229) (lf 778319) (lf 16175194349) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 138550948364346) (lf 1335443) (lf 1335443)) (lf 26941055131685) (lf 8855446076609906966672) (lf 2056437)) (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 12148170899) (lf 14967087323) (lf 69827243663455)) (node (lf 119307817394327) (lf 69823216672815) (lf 123710025212113) (lf 3244363)) (node (lf 3422871587) (lf 7896134315035445444742) (lf 16040943787) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 13423370312) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 51132995510293) (lf 16980549845)) (node (node (lf 14161240211) (lf 139653412798566) (lf 14161240211) (lf 14161240211)) (lf 134152566636692) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 120409073868947) (lf 140200551866527) (lf 1859683) (lf 3252619)) (node (lf 11611185315) (lf 1679555) (lf 139104127639725) (lf 125355869110316))) (node (node (node (lf 10268778629) (lf 17046683715) (lf 10268778629) (lf 10268778629)) (lf 1450033) (lf 9003002017000365523092) (lf 8389615707)) (node (lf 99516071190675) (lf 9076653868811560468630) (lf 1008927827197329612) (lf 3195139)) (node (lf 6375596055) (lf 1153027620231053472) (lf 15369789637) (lf 1105987)) (node (lf 10846928735012479320070) (lf 14027432133) (lf 69826438291503) (lf 125356405981236))) (node (node (node (lf 1187975) (lf 15302516836) (lf 1187975) (lf 1187975)) (lf 12953460881) (lf 123709622509721) (lf 9372081034554964132026)) (node (lf 100615582834835) (lf 549471593488007194) (lf 140202833862875) (lf 3277079)) (node (lf 6509830169) (lf 55531042086981) (lf 1876169) (lf 1966215)) (node (lf 1450149) (lf 1827023) (lf 16175194289) (lf 126456051843126)))) (node (node (node (node (lf 1089541) (lf 109964048269376) (lf 1089541) (lf 1089541)) (lf 59926672416781) (lf 5704933395) (lf 2056439)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12550824099) (lf 14967070931) (lf 69827176546366)) (node (lf 720660063086346376) (lf 106115691405487) (lf 141302345474265) (lf 3178833)) (node (lf 12013838499) (lf 44535120453701) (lf 1941613) (lf 139648178307096))) (node (node (node (lf 73735) (lf 14362001475) (lf 73735) (lf 73735)) (lf 7449468967) (lf 414377900465750036) (lf 16443416757)) (node (lf 3556941843) (lf 34638307581975) (lf 8389402717) (lf 141304359002305)) (node (lf 6241345557) (lf 9371810785588751483038) (lf 7181492323) (lf 10201653272)) (node (lf 125906229436579) (lf 1925327) (lf 139104396091597) (lf 139649520484396))) (node (node (node (lf 13490135177) (lf 117661166649416) (lf 13490135177) (lf 13490135177)) (lf 11879702701) (lf 51682885648406) (lf 8523833403)) (node (lf 117108257235077) (lf 532535) (lf 1135030266232471756) (lf 3285391)) (node (lf 12819112095) (lf 581699) (lf 61029808365639) (lf 1105999)) (node (lf 12282355879) (lf 14832738501) (lf 132507192090799) (lf 139650057355316))) (node (node (node (lf 1302663) (lf 1966287) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 123709622395033) (lf 8389607516)) (node (lf 118209782161559) (lf 1126004372998013082) (lf 140202833862815) (lf 3260711)) (node (lf 53330676293649) (lf 117111478853765) (lf 7449976939) (lf 94568200896536)) (node (lf 32438747504683) (lf 53331750363153) (lf 132507057660081) (lf 105565599039546))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13893058618) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 123709085556881) (lf 1007699)) (node (node (lf 927837191354318982) (lf 123159530176596) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 1794139) (lf 9445872513900345131228)) (node (lf 7896026205551422750854) (lf 35738356211743) (lf 1843297) (lf 3227961)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 7181459499) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 130304007577771) (lf 14698586323) (lf 2056403)) (node (node (lf 1812127763) (lf 139653010145376) (lf 1812127763) (lf 1812127763)) (lf 3557072917) (lf 1810525) (lf 140204310388959)) (node (lf 1269787) (lf 140200686117047) (lf 123709622460577) (lf 3342687)) (node (lf 8338730055520019054755) (lf 13490512009) (lf 68726792429613) (lf 11543273516))) (node (node (node (lf 1237127) (lf 15302418532) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 121510599237829) (lf 16577781975)) (node (lf 5704458261) (lf 135802505322663) (lf 123709890978005) (lf 141304224686273)) (node (lf 50579682525196) (lf 35738289045536) (lf 1876069) (lf 12214255623)) (node (lf 15369281669) (lf 1679437) (lf 9298240007368016167116) (lf 13087703092))) (node (node (node (lf 5167751181) (lf 138551887888456) (lf 5167751181) (lf 5167751181)) (lf 132504104607919) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 954862087049461892) (lf 532505) (lf 69825498701911) (lf 3211535)) (node (lf 12819095703) (lf 1728707) (lf 15503777959) (lf 14362402902)) (node (lf 8486322024707295297670) (lf 15906480269) (lf 8855513644349823500462) (lf 109963377180726)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 132506252353681) (lf 679987)) (node (node (lf 2951695242168969035784) (lf 138552693194836) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12282405043) (lf 8255168603) (lf 1139548161054703836)) (node (lf 84122774184073) (lf 69823216705591) (lf 53332622835744) (lf 3211591)) (node (lf 1008911880453079184) (lf 56630687899719) (lf 16846266603) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (lf 8707655931444491223180) (lf 8043744303020015894674) (lf 1728691)) (node (node (lf 12013707411) (lf 139653278580836) (lf 12013707411) (lf 12013707411)) (lf 134152566751380) (lf 68725718605909) (lf 9445881521099734106302)) (node (lf 6107389979) (lf 105015911309471) (lf 9445746397716005126304) (lf 3285391)) (node (lf 55528894341157) (lf 876635) (lf 139104396091627) (lf 116559775957036))) (node (node (node (lf 40133852209157) (lf 1966275) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 8117540287063797563540) (lf 2056315)) (node (lf 5704687637) (lf 1107989974220161174) (lf 139103322218709) (lf 1157564759124345024)) (node (lf 2080595991) (lf 140750441922736) (lf 55531914428452) (lf 12885426183)) (node (lf 1368103) (lf 7315497029) (lf 9298240007367613317292) (lf 116560312827956))) (node (node (node (lf 112161729912964) (lf 15033172047) (lf 112161729912964) (lf 112161729912964)) (lf 106114751766673) (lf 123709622509781) (lf 17114816699)) (node (lf 47832447049751) (lf 549473243359494186) (lf 69825364418591) (lf 3326223)) (node (lf 1318945) (lf 55530505183301) (lf 1892553) (lf 15301927012)) (node (lf 11879637129) (lf 909391) (lf 132507192107217) (lf 117659958689846)))) (node (node (node (node (lf 1597587) (lf 139650460008506) (lf 1597587) (lf 1597587)) (lf 59926403964965) (lf 1728595) (lf 2007267)) (node (node (lf 11879587985) (lf 126458199326806) (lf 11879587985) (lf 11879587985)) (lf 12550856883) (lf 14832853203) (lf 69827243663423)) (node (lf 88520954912905) (lf 69823216672799) (lf 123710025212065) (lf 3260747)) (node (lf 6644129827) (lf 8486430125394151096454) (lf 15772442795) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 1695939) (lf 13221798021) (lf 13221798021)) (lf 3288719403) (lf 50583239802948) (lf 16980549813)) (node (node (lf 7748434236364146507923) (lf 16913399932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1499191) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 102265185853586) (lf 140200551833775) (lf 6913040483) (lf 3187075)) (node (lf 12148056227) (lf 1794253) (lf 139104396091621) (lf 126455380754476))) (node (node (node (lf 110511187370117) (lf 17047249022) (lf 110511187370117) (lf 110511187370117)) (lf 35737416622125) (lf 9003002018649834291348) (lf 8389615675)) (node (lf 117108257235091) (lf 4362526773) (lf 1135030266232520916) (lf 3227907)) (node (lf 6375858207) (lf 140750441808032) (lf 15369543845) (lf 1597575)) (node (lf 11745419427) (lf 14832771277) (lf 13503516619794991923246) (lf 126455917625396))) (node (node (node (lf 1302673) (lf 15435874383) (lf 1302673) (lf 1302673)) (lf 16174817457) (lf 119311441666201) (lf 2072701)) (node (lf 118207768879251) (lf 855786745484361882) (lf 123710025195679) (lf 3244315)) (node (lf 4362346513) (lf 55531042021381) (lf 1974473) (lf 16912449543)) (node (lf 1351817) (lf 1958095) (lf 17248952557) (lf 16107618358)))) (node (node (node (node (lf 2483101701) (lf 12885549120) (lf 2483101701) (lf 2483101701)) (lf 59926403915789) (lf 6107619411) (lf 2023651)) (node (node (lf 1204243) (lf 125359358771296) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 16846151899) (lf 69827176415294)) (node (lf 972865490711134356) (lf 106115691405471) (lf 123709890961569) (lf 3342673)) (node (lf 15235063971) (lf 40136939708425) (lf 68726792478821) (lf 98967589650476))) (node (node (node (lf 188423) (lf 14362894422) (lf 188423) (lf 188423)) (lf 7449600047) (lf 50583239688212) (lf 1135041811574325428)) (node (lf 5704425491) (lf 105015642841255) (lf 68725718556749) (lf 141304358904033)) (node (lf 17593931038732) (lf 9371810785588483047582) (lf 6913024035) (lf 11543085063)) (node (lf 12148121765) (lf 1794243) (lf 139104396091565) (lf 100067638165556))) (node (node (node (lf 7379382255801213173892) (lf 123158724870216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783085) (lf 47834259308566) (lf 8255266875)) (node (lf 117110136316053) (lf 450585) (lf 1826911) (lf 3326211)) (node (lf 14966595743) (lf 680003) (lf 60480052543558) (lf 1695879)) (node (lf 15503581351) (lf 15906480325) (lf 140203907735783) (lf 102266795671606))) (node (node (node (lf 1433735) (lf 16913129596) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 1008925627905638600) (lf 68727664902236)) (node (lf 118209782145171) (lf 1126002723126591642) (lf 140202699612375) (lf 3309863)) (node (lf 106113677910169) (lf 125908377247941) (lf 7315742763) (lf 98966247473176)) (node (lf 32438613270563) (lf 12396576851988690042896) (lf 17248952529) (lf 12482797626))))) (node (node (node (node (node (lf 1106053) (lf 116560715481146) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 132505178579089) (lf 1007667)) (node (node (lf 1187857) (lf 125358553464916) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 6376104027) (lf 1153060609606975724)) (node (lf 1253401) (lf 69823350956087) (lf 53332555735073) (lf 3277119)) (node (lf 123708011454617) (lf 8412670170696942895236) (lf 4501501009324950700074) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 125357211287616) (lf 11074084997) (lf 11074084997)) (lf 130303739125925) (lf 14295916691) (lf 2056371)) (node (node (lf 3025491222364862709779) (lf 126459138850916) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 29140413874196) (lf 53332555817045) (lf 140204310388927)) (node (lf 2080595987) (lf 140200686117039) (lf 9445746397716005191888) (lf 3309933)) (node (lf 1351717) (lf 14027399365) (lf 59930162339885) (lf 13087637548))) (node (node (node (lf 1368199) (lf 15435874371) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 121510599237781) (lf 16577781943)) (node (lf 46732801155093) (lf 135802505322647) (lf 139103322218715) (lf 141304224555201)) (node (lf 1302559) (lf 141300197744817) (lf 59930162274341) (lf 12214919222)) (node (lf 99517413499013) (lf 5436448837) (lf 9298240007368016167084) (lf 109963242962996))) (node (node (node (lf 95117487743109) (lf 139651399532616) (lf 95117487743109) (lf 95117487743109)) (lf 12953460909) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 1237015) (lf 1405158271735988248) (lf 53332690001951) (lf 3244303)) (node (lf 14966579351) (lf 1859779) (lf 9076870067985174806694) (lf 15033171975)) (node (lf 11879637157) (lf 663631) (lf 9372026984762365821102) (lf 12214460470)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 1053944579064422562) (lf 8855446076609906966728) (lf 67076786634802)) (node (node (lf 10805715085) (lf 139652204838996) (lf 10805715085) (lf 10805715085)) (lf 12550840499) (lf 6376087579) (lf 1153060609204256988)) (node (lf 119307280507029) (lf 69823216705583) (lf 53332488618016) (lf 3227975)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 15906726059) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 1062946280693907596) (lf 1744981) (lf 9224480056518695862450)) (node (node (lf 14161191059) (lf 16108011622) (lf 14161191059) (lf 14161191059)) (lf 1098977826827436180) (lf 6241869909) (lf 9445881521099733975230)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 9445746397715736690848) (lf 3309935)) (node (lf 55528357404677) (lf 12175328519692063703106) (lf 132507057873069) (lf 117659287601196))) (node (node (node (lf 9739988966106397196292) (lf 16912449603) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040583343) (lf 9003002018649834406036) (lf 8523849851)) (node (lf 46732801122309) (lf 1107986125593821334) (lf 139103322218701) (lf 1157564759124213952)) (node (lf 6375596059) (lf 140750441922720) (lf 59380406452260) (lf 12886007872)) (node (lf 56628540137507) (lf 7315628109) (lf 1957999) (lf 117659824472116))) (node (node (node (lf 253969) (lf 15034081376) (lf 253969) (lf 253969)) (lf 132504104607917) (lf 119311441764505) (lf 16846250171)) (node (lf 84022336846697872777953286) (lf 549473243359494170) (lf 105785658223678075989245982) (lf 3227925)) (node (lf 6509830175) (lf 55531042054213) (lf 16175112393) (lf 15435874311)) (node (lf 1450151) (lf 1712335) (lf 17248952559) (lf 123157516910646)))) (node (node (node (node (lf 1597603) (lf 12885450816) (lf 1597603) (lf 1597603)) (lf 26941055082509) (lf 5839167571) (lf 2007251)) (node (node (lf 14027071633) (lf 16107880534) (lf 14027071633) (lf 14027071633)) (lf 12282388643) (lf 16846135515) (lf 69826438225983)) (node (lf 119307280490633) (lf 96111964126363120197550110) (lf 123710025179297) (lf 3293515)) (node (lf 11208532131) (lf 8486466157489704943750) (lf 16846250155) (lf 16107372568))) (node (node (node (lf 7231862348606289805445) (lf 14227767363) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468971) (lf 50583239802900) (lf 16443547861)) (node (node (lf 1220629) (lf 17047617662) (lf 1220629) (lf 1220629)) (lf 4228309015) (lf 6510321749) (lf 141304359002353)) (node (lf 119857371898002) (lf 140200551833759) (lf 7181475939) (lf 3219847)) (node (lf 15369281699) (lf 1925325) (lf 132507057823949) (lf 16107536428))) (node (node (node (lf 10268844169) (lf 13893173320) (lf 10268844169) (lf 10268844169)) (lf 35737416605713) (lf 1761367) (lf 8523833451)) (node (lf 117110136283283) (lf 3691421721) (lf 1135030266232520908) (lf 3252619)) (node (lf 10805829787) (lf 1597507) (lf 9003074083391570215076) (lf 13422362631)) (node (lf 12282290339) (lf 15906513101) (lf 13503584176538449985582) (lf 16107601972))) (node (node (node (lf 1433745) (lf 15436734566) (lf 1433745) (lf 1433745)) (lf 16174686353) (lf 123709622493337) (lf 68727664902236)) (node (lf 100615985504407) (lf 1126004372998078634) (lf 140202833862871) (lf 3211559)) (node (lf 6509830161) (lf 97926090784102505085681668) (lf 131956832239816) (lf 16912539772)) (node (lf 96768164659336) (lf 1712209) (lf 16175177937) (lf 138550679928886)))) (node (node (node (node (lf 2483200005) (lf 13893107776) (lf 2483200005) (lf 2483200005)) (lf 216197523944275980) (lf 5839151123) (lf 2023635)) (node (node (lf 1812111379) (lf 126458870415456) (lf 1812111379) (lf 1812111379)) (lf 1482805) (lf 14967070875) (lf 69826371108926)) (node (lf 972861642219094152) (lf 140200686117051) (lf 141302345474257) (lf 3227987)) (node (lf 11476983971) (lf 43985364631620) (lf 59930565189677) (lf 100067101294636))) (node (node (node (lf 319495) (lf 15033172035) (lf 319495) (lf 319495)) (lf 11879702699) (lf 121510599237843) (lf 17114783975)) (node (lf 46732801122323) (lf 105015642841239) (lf 6241820749) (lf 141304358904001)) (node (lf 50579682574356) (lf 9371806279240076607646) (lf 15504007331) (lf 11543830572)) (node (lf 11611185285) (lf 1925315) (lf 132507057627309) (lf 102266661453876))) (node (node (node (lf 1155085) (lf 125357748158536) (lf 1155085) (lf 1155085)) (lf 132503030849709) (lf 51682885550102) (lf 8255135803)) (node (lf 117110136283269) (lf 4362510361) (lf 53332690034775) (lf 3350935)) (node (lf 10671579287) (lf 811075) (lf 60480052543526) (lf 14227767303)) (node (lf 15503646887) (lf 13758931085) (lf 140203907735727) (lf 105565330604086))) (node (node (node (lf 1433759) (lf 17046683727) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 977398781112287384) (lf 8389492828)) (node (lf 118209782210711) (lf 1564735) (lf 8265145767599913156766) (lf 3326247)) (node (lf 123705863954585) (lf 125908377182341) (lf 7449960547) (lf 100065759117336)) (node (lf 58827831877675) (lf 12396644407632502292496) (lf 17248952497) (lf 13087752250))))) (node (node (node (node (node (lf 1204357) (lf 117660227125306) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 132506252353737) (lf 811091)) (node (node (lf 5435957257) (lf 126458065109076) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 6241869907) (lf 1153060609606975708)) (node (lf 144128933447761928) (lf 69823350956079) (lf 53332622934096) (lf 3350935)) (node (lf 123708011454609) (lf 8412670172895966150788) (lf 16040960235) (lf 109961363914776))) (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 792728653582860428) (lf 14698602707) (lf 1859795)) (node (node (lf 10134659219) (lf 16107995236) (lf 10134659219) (lf 10134659219)) (lf 99517749035156) (lf 68725987057755) (lf 140203773386943)) (node (lf 3959676955) (lf 140200686117023) (lf 8302034753247350751392) (lf 3211631)) (node (lf 55528357404707) (lf 14564335817) (lf 13429720636300764741676) (lf 109962706092076))) (node (node (node (lf 1630343) (lf 15436636262) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 121510330671253) (lf 16577650871)) (node (lf 3556941829) (lf 855784546461073558) (lf 139103053766869) (lf 141303419248833)) (node (lf 4228128799) (lf 141300197744801) (lf 59380406698052) (lf 12482723847)) (node (lf 125906229502117) (lf 6241787981) (lf 8855504637150434525356) (lf 12080242740))) (node (node (node (lf 112711552868493) (lf 14227767375) (lf 112711552868493) (lf 112711552868493)) (lf 11879686289) (lf 9076798002144061472918) (lf 17114816747)) (node (lf 30238247673875) (lf 1531963) (lf 69825498701855) (lf 3260687)) (node (lf 14966841503) (lf 1613893) (lf 1892581) (lf 15033491552)) (node (lf 11208532105) (lf 647239) (lf 9372022478413690945710) (lf 13893025846)))) (node (node (node (node (lf 1335431) (lf 16107651130) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 8265082710607389065360) (lf 2023669)) (node (node (lf 14026940557) (lf 123159664394326) (lf 14026940557) (lf 14026940557)) (lf 12148170915) (lf 4501428942933745877018) (lf 2089087)) (node (lf 88520954929289) (lf 69823216705567) (lf 123710025212121) (lf 3195211)) (node (lf 2886000675) (lf 98531217785703672605851654) (lf 16846282987) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 13422362691) (lf 11074183301) (lf 11074183301)) (lf 1062946280693858444) (lf 46734814781461) (lf 16980549861)) (node (node (lf 10403111059) (lf 138553901154406) (lf 10403111059) (lf 10403111059)) (lf 1098977826827436180) (lf 8389369947) (lf 9445881521099197104318)) (node (lf 102815008776339) (lf 140200551866543) (lf 9445746396616225063072) (lf 3342703)) (node (lf 55528894275589) (lf 1695949) (lf 139104127639781) (lf 123156845821996))) (node (node (node (lf 9731907717) (lf 16913031292) (lf 9731907717) (lf 9731907717)) (lf 8781505959783715651750) (lf 9002984002601856041108) (lf 8389615723)) (node (lf 83418980840614172431630340) (lf 1107989974220062870) (lf 139103053717709) (lf 1157564758318907584)) (node (lf 4228112407) (lf 1153027620231053472) (lf 15906676963) (lf 1597447)) (node (lf 56628540203047) (lf 3984911095072614285324) (lf 69826438324327) (lf 123157382692916))) (node (node (node (lf 9961593105864873607174) (lf 15301640271) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030833297) (lf 123709622509769) (lf 16846119099)) (node (lf 87421443301523) (lf 549473243359428634) (lf 123710025195735) (lf 3211543)) (node (lf 53330676293663) (lf 55530236715013) (lf 1974501) (lf 15436144742)) (node (lf 1368201) (lf 1695943) (lf 16175194321) (lf 125356540198966)))) (node (node (node (node (lf 873787397950718084) (lf 13087801408) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926672416805) (lf 6107603027) (lf 2007219)) (node (node (lf 14027202705) (lf 138552827412566) (lf 14027202705) (lf 14027202705)) (lf 12282388627) (lf 14832853147) (lf 69827176546398)) (node (lf 119307817394313) (lf 106115691405495) (lf 123709890961617) (lf 3342667)) (node (lf 11476967587) (lf 1646665) (lf 9224444023324234498218) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 46734747664404) (lf 16443547829)) (node (node (lf 46730922074131) (lf 139654889193596) (lf 46730922074131) (lf 46730922074131)) (lf 34638307680279) (lf 6510321741) (lf 141304359002337)) (node (lf 119859250970779) (lf 7084410014100092207262) (lf 6778806307) (lf 10200743943)) (node (lf 99517413499043) (lf 1794255) (lf 132507057823917) (lf 138550008840236))) (node (node (node (lf 110511187435657) (lf 116561655005256) (lf 110511187435657) (lf 110511187435657)) (lf 1369129474381430800) (lf 51682885648454) (lf 8523833435)) (node (lf 99516071190661) (lf 450613) (lf 1135028616763703500) (lf 3260675)) (node (lf 10805829783) (lf 565315) (lf 1892455) (lf 13422878792)) (node (lf 15503515811) (lf 14027432077) (lf 140203907735787) (lf 138550545711156))) (node (node (node (lf 1695889) (lf 1966159) (lf 1695889) (lf 1695889)) (lf 132504104607889) (lf 119311307448473) (lf 8389607532)) (node (lf 118208171548823) (lf 1126004372998078618) (lf 123710025162911) (lf 3227943)) (node (lf 6510092321) (lf 117111747322053) (lf 1925227) (lf 17046757502)) (node (lf 1400875) (lf 53331750395977) (lf 16175177905) (lf 139650191573046)))) (node (node (node (node (lf 4630683653) (lf 116561118134336) (lf 4630683653) (lf 4630683653)) (lf 486415151055323172) (lf 102157552558725185994768402) (lf 2023603)) (node (node (lf 3422724115) (lf 16107962464) (lf 3422724115) (lf 3422724115)) (lf 3557187621) (lf 14698569883) (lf 141304358756543)) (node (lf 972865490711134344) (lf 106115691372719) (lf 123709890896033) (lf 3277139)) (node (lf 12013887651) (lf 40136872591368) (lf 68726792478765) (lf 102266124582956))) (node (node (node (lf 581639) (lf 15033983072) (lf 581639) (lf 581639)) (lf 11879702695) (lf 121510330785989) (lf 17114783959)) (node (lf 1677893637) (lf 100617327796375) (lf 8389369941) (lf 141304358772929)) (node (lf 50579682574348) (lf 1581121) (lf 15772442787) (lf 12080021511)) (node (lf 12148056197) (lf 1925339) (lf 139104127590605) (lf 105565196386356))) (node (node (node (lf 3020038157) (lf 126457259802696) (lf 3020038157) (lf 3020038157)) (lf 12953460911) (lf 9076798002144061571270) (lf 17114833147)) (node (lf 810731505810817156) (lf 532533) (lf 69825498701915) (lf 3227913)) (node (lf 12819095707) (lf 1614019) (lf 56631426072614) (lf 14228185172)) (node (lf 127005875298467) (lf 15906611405) (lf 140203773485231) (lf 12214362166))) (node (node (node (lf 1695903) (lf 17047347326) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 1008925627905540248) (lf 139105067180253)) (node (lf 6715326495144419672198) (lf 35738356244511) (lf 9371954918371161129118) (lf 3326251)) (node (lf 123708011454623) (lf 8412670172896167502018) (lf 8255299691) (lf 102264782405656)) (node (lf 10994736874783114616866) (lf 123709085556937) (lf 9445818464107209818288) (lf 109963645616186))))))
set_option maxRecDepth 524288 in
private def p2313460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28660f482cc942f105421a4a158d8622d2509c6250c2228460e082a8941f0f742aa49eb8cbe27ac506c9ef1155282607d82cc93d70db44f547118e220eb24f5ca0913d6189430882aa941302d450481a513f5282e2b488b4941327ac3128a078c220aa20fbc1f705d5281629985469407188c30c8a0181f211924ffc0cb13fb12d44fb49fb8a96181c21b49f986da24fa4fbc36d087527d607c82ca93d7197c3ec89eb1132197c43f877710a6198c31286230c320b5c17082df0fee1e6441680f912b20b3416581dd0642020c0c08055023e11c423984ff072611a24f5c0cb13d527ce2b788aa93d7197c4f889eb115527c632f89ef8ade22d24f5c41513d610da4f6c10f03e927ae32f89e986da279e4cd88648e27075416446d9875a1b6438949e5848a067410649e38c021522467c17d119d0ac607c82cc854f0a9c30b82b093c319344ca49df8a92180433b466f85ea0bcc337815d0269273e26389ce93bb0a4c18b82f693b702a424b813493b30604138835093af18dc4eac28d05511c16373872b0e09274e0ad89d18126020a4e7c42308a1273607a808293971b1c0c2852e9393108c224426184c2020a4e3c0d9089d098e13b82630105090e049824301052716299854893870e542b583909383193433b498d8d121a1c2d585b9131926fe2bc857d0a8d26f60b0849d09fd26ee20a8458810f0e7c043839c9373182c21b49b78cb20baa4dac6050d351a3644486c111051a2634486110d1926ae10189aa9367188434549b18c8e0b2a4d7c6b9121126b638783ac93570ca417a49a98c66269e14582aa934b19041654331851a24ba197c32f0662020a4d1c573113d268635b899f89ea18fc35648f1852a23c24cec5730fe5266e2b988b48dbb1b7438b499984fa0a924adc31912b5265e361880e932b138c34d498182aa0bdc17d81591301264e19682ca9323076419482c6931f189c226498d8cc60f024c5c325064e020a4c4c3170595261e0ea82cc930b07640414983840a08a24c0c247010525fe319897d836e0aa24bdc641066a0b2a4bcc3db07b21a0a4bbc65f0d0525d62b9877092e70b643f949718c9a168c33b496f83aa005a4b6c6530cf125ae301867892d30b2c4b3c61905ed25964a9881892c7075414a82cc92c3074c0fa495f86461904355495d844e08a41f1806892b70c6c041495983b225364a6831f12af187c167495583aa0a5416349538ae620a24a8c241129f0564041494d863e0b1a4a5c5730f69252612f8082928f06cc1544945863a0bda4a1c28f055125062dd8684927f105421b493d8c660aaa49dc29112730344155493784ca06ec0fa4935926a09941348828926b1e8413987b4926711dc069811c926312d421d492f8c660aa2496c5810ab520de41b8016925714cc2a549298ebe21a40414927884a02ca460c8310eae23023fec7fd0e92005a492c6b71045248e2b9888892431e1c2b98794923f1f1448ec5730fa9246e23c8919830a047a48bc573114d245606d84770239244e319863911151be639586f89223058409a490f81b6187c155490d86161a6a371c06f075a1b8c39a870e92170b2416681630201242632f8684920f10842324905852203541554903896a24060bb850891ff199431648fd8ade218247dc291051e005a47cc15d015e03fa47bc4e30a1123c614b801691bf108422f48d7897e19e2467c1830105101646f8863080a176c3ab88550bba173446b87e311e20b6c16c8787103209cc47b8327119e020a47bc8ef06a123d620a88f3897e10d2467c27500aa233a473c8c1055d233e42f88e70396157429988ce91cf217c0fa81bb0f4e06940e0885d0a66239a375c06f0dba1baa478c8d70fc60b5c3e248ef82f6060404148ed89721422475c19d03c523a60bf81870105235e46f8863080a176c42f85cd0c82235c35648e78b461522472c22f045a065c10648d791ae233a470c40b0a55235e1918819065a1ffc32987570c8220c429988d70f8a157433b86790396168c3d384bf10ae2384471c2e30f0d238631c828b01b60b3415680f1038a06dc00b48df91be183c31986ad11ae1f1246fc4050bd21a1246ec19b0a8104f60a1813d00c204a409388db800601bc36887350dc51b5600186d38daa1b4a46bc2df05ae206419187e29197109c23448c9898e133c1e04405880a218c46487a70d5218f442f863f0c3e187430788cb11ae1a1246cc07300ea0cda46bc85910aa20c42cc85b30b5616e442e83c10a6615242a381a503560d9c3e288d710ae105434384a3086a02d415748d7898e112422880db08fd232e354840510c6183c42a8831119616ac2dc83c1098a1a1a46ac003075a1b4c398871091971aa430784051195234e0c08352918b0efc26b44058d5219043f186af05fa18743ab88551062234c40c8327064a0c7404187ff04ee0a0c32982eb05da19dc33c81f70246166425185ff118a128420283c091a71aa432088d185b21f8a467c56f10b91b6e00186dd0db52336329867691931aa4307861f0c8223243f148cb8d0a218a464c2d70f8a231e0dd82a8918b175c2cb861b0d51230e3338669078123060d981bf002d22fe3ff880b100a0db421948bd832e082c1dec3bd002d22ee25484dd0a1122e645c82e305b20b7c3f0877d0f76187c30782a90556034406b81b3002d22e63a282d90e99) (q (ReplayFast.packedGroup 6 0x28a24c0c07f130125a6149896891730cfc45c49ab86c2270a4c8c29313551756149899083a300f40e840ed807603b220fc35b083d174e1f585d487f70f941fd44ed87d6174a1bac3e909d901361ab8374807300e4026438f807e0e3a1c6c03f07190ff61f283fc8dcf0cb4373424387e6090a4e9c3f113a5273e31889ce92ff0a3c4bf49058c7224121c0c35f0701016e020805a881f0fb4207441187da1042206c3ed0819040602181008207010c08140ff808603fa475c24511d5178e1f985e283c701140f144ff87e213fa215c36308550dfe1af837e87070d7c1c1438586be0e122f0c3f30bc117961f985e491bb0d9446e454186ca1502280c3f10a0113f61f884fc872b0d841ca439186c20e422f3c3f30bcd0e4e1b083929487092452148e78082239a4dec3f1137923e602188f895670c8c35e8350956314cc2ae4aad897e032c4a8ca250cf1231619186bf06a1230e25f8a4c85f30be403746e78c8219ac35943158dce0c52368c6d100051c3e02781f48e0b024c4a846ff8c9a19d2137c0fb05950976137825d01051bce10282f48dbb19b417a46d380061b4c37944d3875a174c38787350e4d07fe0ff83ad0dba1bfa087c8c3021e1e8449a8673085a134c38288c495070154535812107c200a403548c5885a19cc46282e10ef1231654183528e0b1b1c3da410f8e0a043c13288c49557191c07e82ca952f18943564a95892a12443564a7d87be0f8411648c5918a19cc2168a7d09a529fe2c786ad03b218941644a7d869214841a548f1801a010c002804101c60462462c31706462a5a087caad09461c145558a7f0e9a205c339842d152a134c1708781118a233c0c181d9130a0b3c478810f037a07d2462c4a30e0a2aac53f874d102e19cc2168a95118a29f44c28293052a23c40de805103ea076415f820d023200a41134aab8c822ac253fcab3155529f6339842d09a61c1402a80cb094629fc2388a7c95671c14251832d156329344164aaf81f21182525c80314952ab6461893495571fe4251896c95530f4c1ef85fe8e0b230c3828aa785ae1e7254fc66d0b0e163454f86aa954b015408c4a9f8c3e0bd252ec13505ed1c165468a5d094628ec16b8a9f0fce1d14339842d15060a74132834906a6256c28e851900aa29ac090811f00ca1c12551c4eb09d21b8a550c42f08652a7e4b687da953b141c1cc845695371d8c26d8460953301d4039833c95171afc545446781ee13dc230c4610c3a119a54bc4a312da29344094a95875e0edc26b4a9381ca046a382c0a701c51b9e382806e85f31cac37342f385f218941794a91892a125c17b4a8f9012204c2718806951b0b5c170877c870f0d7c1c34a8b863a0d3a539c415086510be303842f0a9527ce07984629187230c53989f3094629324f9c573094627cc432498585960b2407a898493e7296c1b689f2951303c408c4a8783b20b22541c18509a529e601780e294e7230c2518a4d116929be249849108bd25be190831f0105230e52e82e114de190453c88c30f021ce43c4832312de1ab431282c903b223a41a6496f8a2613e41a8894984e22522461c8c3030a0c8c4ec835104e6097c2c785110a1e29ca2c7c6410d5e1ab41f986250b1e0b240ee85e291871d3440e820f1052230c28981831505230e40b881d0e9a25bc32084a314fe145c2878a8304ea29ac1f088c30d5a01ac014802b02322a1616081f49507190454086af0d5a1774312808301ea0b2a4b7c64100aa01444788a8105960b24078896e95030ccc19a808294ff048408f80b501f229f650b882094f710242964a798d7629e2538c0f9023d29be52e8a7114de29e635f882894df29c4170879514e22974414818514de09c43b8887913160d3253bc4150716116a53ac84b078129ce29683f109f2020c0218041023d29c652e82e10d7628ec13986b114df06141a94a6d8ade1722535c05501311ac616b877c8d5f1ac430c86ae94d315cc23e4a678196285a532c573103123161da88c494c7183c3544a6186460d2a52fc5a30cf92976339842d09a5296e33c8a598c0610ca52bc41508b529562d188a694a70b5c3f94a51804e07d226cc27106a5134e26c83b309a5293e2b7889a949b193433c4a4b8e92020a524c825148f15bc4144a458c8e18b2521c5910415290610281a2947f106c26e8456947b193434d47098e621c2251dc2d70fb928e6072845a8dbf1cc436f4a378c32183c51ac5b90d0528ce2328467084e13fa47dc2650695239e04880230226016a012c15502b2055c519882d004a044c028877710a60b7c16c87d90fee23ec47382ca946705ec0124a318ca628be25c86788e2f1c5c1d648e78c3a183c30f80b311cd28b614682ae929f187422441e7859a0b2c125894e820f0b1c16581e70c1e0ab2012c09102d601243cc877710a621fc01280b50046041c17082db05c603940f787d90fee20b447d8959058e0c84041402593361ddc048805b004a28b41708798945b0a9c3ec44538c720ab4315844e8897112c30a8452945718641644a298a7214ec46a4a27896610d2512c6030869284631b8a109447072c1664a0586da2812485c1d5121526361c5855e84b709ac12d80829193197c43f866110a627ac44688c90c222632510c5330ab5287e06d82aa943b0bf41a8498d931a22d250dc1dd059127ae32f89eb13cd) (ReplayFast.packedGroup 6 0x12bc5c149cd8c8a27325ccc5d712bd2e5e07a811e972b04840ab811c972720342b4880e9723032c4fc420d845e089c2d6820c971f18bc3434a97864619041a6834b152e090a5b2c491152a2d943544b7f96fe19da5c6c8e70559167e327859f0ced2e2e139880e92d712cc4b58a2697130e2c22e4b87851e0a443fe4b858c3a113a5c1c6510cf12e0627284dd0dc52ce626d8b3896ff18042a34a9782ae056c54b4b7d860e2dee18486e296f316341064b77894619e25bac6010ce92dce06d8452952f2a5c1654b718d0e17cc3454a3388c21194519862b02ce2aaa5b6c1bb125d288e13c8a228cab19545b64b6f882a115a5b6c6570dc52dae303855a938f0de44e34b698716156a5b3c663098e1a1a5b2c3250bc52d8e2e686a896c3188c34248bf882a10b445f4b5f81aa03743fe4b5d851e242a5adc1bf03661ff25acc1bf07792ce659c86a8969f0ab42298291051e2d3a5abc62b08992d564648b0c96a707041534b518ade203a5a7c37d06bd2d363ed86530fe92d2e1228b4a8de70a643794b4b833a082a130c27504c12d260dd89d4968f00bc0704b4586ce0ea24c4c29313111c361c6870d0e212d0e224844d168300c41c149cd92de0b2416581e113992cfe14582cc967b106c20e88d496770a5414b835e8c4f184c313844e967317342ad4b3789c61a5a574c43b15d20da43714b3584da0d4a599c4ab0cf1071e15582a705220a3c0e381c90e3d15f62be860c96630c2c56a4b2f896619e2596c419086d2cae26d8a3c8bb317642ff483b850e20ea594c28908321832593c65311ad2c9629a85469647181c2af4b218bae199c3544b1f8e2214dc36a47258c6e071c15445a786161a621d6c5a7075a1c924d2c32313490f961f283e90a0d2c76148875e96370d6c1ab84328ed321bc42087690dc52c66213862c962f19043564aeb8c661a1a470c2fd12de1a6c26d88e08adb0d4c575834c870315b41c04b158c6e22a2589c64105160c8c1644b1190f6005400580130f492c3e26d869a906321a44184ab98cc619843c4800b15712c3631785b30d052b265838ac896172b0c2dc8828961316ec2e08a74960f16cc2df8a7590f229d2564c8a710e216e400a800b15912c160e5855c960719843318ac495731e24330866315712c06270850895ff1ae436288a2924b24944164afd95f622d436088a295f71adc35a889e95f30d8c1b2862c95ef10d41e48436891f1b14361889e8293105c09584ad0292123a57aca15105a1ad44144a158d7228520a4c417090a10d20a3c14702921a6a579c35b06ba1832573c65909ce2b9a4d9c9b30aa92bc60e282a695df16643414aed86021a6a575c32104c52ba620b84a508692b9e187869a95cb19842d7868a9063002c418425b86a60d34190825a95c722745718892958720745614ae3882a2b62570c30706121b5a56fc65906022652562c7c915892b762c385e295b71f9c00a800b00261d7a56cc0c315af12d421a4ad58cb22652569c28b05512b461fc83f701cd0e3e36b870d071d2b3e299855e959b0db44fd4abf8b761a22073c4df09ce1b8a052c41901ce029255ac869157e2ad2565c7a90f6a16e455ec00b15792b26009872a958f1f2434486870b5616e43318ac5802a004c005873495870054009800b0e9d2ade4018ab695831604037872d09d925f6147897c956f2adc55fc6870d12198433185c100152af600980150e3d2aee0d282a8957300540098784956f1a1c34486610cc6170400a80130ff92ad634386890cc2198c2e08831802a20c246dc4db0a1107e60fc88da8117017c1fc808a94531844311844c931f184c4c749ad852608140d881d50346186c16682c901ea0ca4041805504ce07d2077c0d301e203bc08c85d500aa020a4d5c31704ca0d224c0c4250536112c22480a912cf184417b464388c2118c3218392928b09fc14086d491d70f7c1ed845090a70a4c196884f8cd60bd2425c04f0131211e33589449087187c4b3483f89be138c38b86d90dca1b6c41dc5370c1920de31a855481df0a6c21280ef025e02ca419c67d0cee12bc260864f0e2104c609883ba9063004c3ad481786be11423f0c0791301005e3b880168f871d9c3f047a58eea1f0a3c2c7390f091d7e3a287a48e9f1d343a747358e821cd23adc75f106d1cce3b187328e631dbc398472b8ed61caa390c7770e411c7e39e871e8e3b1d5c38e43ef87de26aa1e0c75b07811c1e01b870686c3011c1b043558ea20d523a9c04511d50e561f7839487230fbc1c8439387de0e4a38ac75b0e290e3e1f3838e871b0f9c1c6438f86b20e3a1c6c35907190f063a983c0802b00541e0400b80160f02009c0130781005e42580168fc320fc00b47c3909e005a3c2c785002d1e963f080168e9f205c00b47358f86005a399c83b002d1cc642380168e57210c00b472190a6005a38fc7a5002d1c7641880168e2b20cc00b47078e9e005a1ddc3bb002d0d861b0801686ab0d5400b436386c6005a1d8c3b1002d0d7e1af801686cb0d9400b46fd8e0e1bf21d6c721075901be390806e80071cac001441f8e62107a381c7310e051bde39886f68ddb1cc4376470d8e621c32374c73513591b4639a86d08dc31ccc370441f8e3a107a372c71f083d0eb638a83ac80df1ba403746e18dc201ba36bc6e500dd000e36b800289a70fac26949c386ba))) (q (ReplayFast.packedGroup 6 0x302e332853318061f24146863305f624bc0df871501520aaa601c1ab0a91067e43c83b701020ee46018b0915962b24105819f032e30242cc8c07125e1f22603c1ab1389300e43c83b9075e29b443c8c031816155c2f98223044a08146038ab7103a0b7c17187c90f120a9c06880d70e29301e11287e70ea60b6416b8c071039302e43a856910f1300e601887a981315a443a4c078f92301615389370ae617cc4738b349807200c600c65317e52ffe319894697fb2ecc5e38082821f043c40f41df8c8a077c1644a418cda19ac2f241d783ae29025fdc1a50a912fe62e085b100292fde34283df0d0d213e18e884e97eb104c21a4bf38b3219da547c625151d2fc626d82fd1479038e1b680e297df09cc1a44bed8d7a175c3574b1d851e2c725f5c69b04761a5a5f4c06f0e592f9e0df875e97cb0d4c1a68277131519ee2d1867a870315541ec8380976f06fc15346dd8b1a1b725c0c5ab0d0927ce21489f296bb2ecc16481a3048e0ce2338caf9077a0eec3384a41853214f40d88a40969f16f42d68b1095e718c42638682907f2bcc41f4ae98cd22d72077c00d01dd1c361ac870c935b003c5a740b7801e26b2052c0b70149172e2598a4c8b8b17141da85ca907f0fa441f443988722ba25b2c357176d2b461f48ad096bb0efc5b24aa387d22e0232ec3e91545052632e814881cf0fa4073470d87d21c325a7c01116b92cf61ad8b3c966718d45a7408b82ea022a0f3cba703cd009604880249217003c48549b38ca22cca142c62f1365029614280a4979b099c5e642bf8c3e0afa547c6bd151d2e963208ba49403191c50041c78c6e071a565cb0915951f8603987e0932f191c4cb4bbd8c8e2ef2572c62f15c92c262d88b0895ff16bc583492595fe24925f1c6c3157d2af63d48abc8ac701142b14b87851a2e1a1f7c04707dd0e5602383948727011c1c94be1892214025efc59914092f76299836d0a952f6e05a811c97b3035c5ebc1bf05592f565ca8102804b00940c54bd3871621920d7c36f035e152a5e8c31905f6065c1054b6b96d6116a387c2710e1d2f3e18b829305912f360de870e9797191c507470d89c6137c38642bf8c560afc2344391808e0e425e4c96f1556020a5e3c29303b20ca41644bc58c56117a5e1c2e105b61eea5e0c0c313f9242e008890a8b0b07f42c24bbf885203ec16682cb016607640af8338977b10a407d846882f30fe40bc850c97770fe42854bb98a6626325dbc36b06de23525dac4e3132a180c22b4bb3859a058c1644bb18cd60cb43554baf8d561aa40b384fc975b10945d5862b05592eae0d981bf06c52ea6227844d07b20e0a5d3c043008a0b325d2c1d906660b22485c29512152e8e14a8712974310940538450973f029c1654b239646116a5cec1dd0599283e0578a0e973709e43064b8b831e07425c1c3070ba21a625bbc4b50a112c7e0d981bf0e41251e147894696330bf434d49578cca255a58bc295052e1d3a55bc31706952a3e19285dd0d552986251816b0a110ad627189bb056a2652512c3f307e21aa216ac7f305aa1f5221cc35b06ae10e2507c15d0201282614a81df0599274608d8023023d158e2b1839293930a541b040c1819603043c549b58c9a28ba4cbc2971411255e14682f6858f255c16349438716138c2ad86010d2d241e0aa89d091df091c12581a280ff01fc040833c91c319a431f8b1887c70f8c50748cb8c6e06e44a1481387761ccc1b080430c7e232a3a4ca250ce91b4e35e8a608547193c2cd867681c710dc3038546815712a426f850880bb0b7c3fc82e10efe038c40880ab1012017425a88050c6212dc25484a305461d2415286090a92152c40986d30f3d204e1b3859901c6204431882df0ff21d1c3fd88010b3a203c38886c3128a1a0c1b786230ffe11dc22446d38c621b4a3a4c2df0ff2038c3a48810854702ac40484b5100a12dc25484a301c6204416f87f90e8e1fec40080b50172031c151880f0d86204c462c535163d204e31885490a9616641b386830c4611423a4c1ab0f3e1b4e4cb8ab6859f09c412f896f010603d4167414181e224ca051c0f90c8e11b4483405d85be1fe416b87db05c21dfc401874900ba028c07c864712b2255416582970ffa014447788c481470b7c3fc80ab10120b5c3ed805d01c62044051816b0a12136c54786b90cbe2c5a051c2df0ff201745c580a2825b02d415240a385be1fe40718811132e0d4202ec2df0ff202ac40482d70fb60b843bf88030e921d1c3fd82fd12de0c8c138818100aa204c4628807151e265428489b50a0e180c32b816d07ea116453580e500ba046405a82a5028206a40d780a30da604b2462c0f90232047c05a847308da1ffc4fb880481c70b7c3fc8b8b101e0b7c3fc80ab101212e433c864b0c9a204c35e82d70fb62acc191864102d61ab426d88ec81570b7c3fc82d705c21f6c3bf80e3102206144e480ab118a204c32688030e92203c363835116ee23824e4c47908ea1ffc402840386da12fc52d40e385be1fe4170877f05ae1f6c14e854308061b140c288030e9202ac462835112de0c84071440385c21dfc238847908ea201c3ff8b911009038e02a8121023e0b0405380f903ea00bc0718631099614bc2948409080614041c189c88157200c3a4827104be25bc04180f5172e255408d805103d61ff405582c6895f) (q (ReplayFast.packedGroup 6 0x2c3c234453996b210b423d80f90c8e0e4c29c862b052e0a54149846909b612d46384539885a11ec07c8647059a07540e58b59072626f460c8051023205ac0f38085011a1da429c8c7585be1f123b4c2df0fa514e625a85090a1a136c26f84e707ee11a4209843306ce0e641b680350abe15840e185390ba21da2639c2df0f7931c66398c7115da1ffa639c80d15db19645764c71963614241f2816b0232014438387fd060205ba637c639143d31b6319828b05560aa40868b3f032a316a635c9b5111531a61ac835b1072138c22b416f82f21424283869b0d3a05bc1fb85d10ca9319e37880ec98cb1f9c3d64c63807600fc22e4c6185be1f32615c041185531462dc8ac498330b7c39a4b598c8a30641458ba703ba2cfc16480f901e204342b48c61184a09342f28c5103662d62628c64503ba2cfc08680f905163142630c6130a7a2f5c1b24c5f86ca09346124c5d81a2035c3a74c5b8c660a2c5d38665134e034406b8af898b312d453349f59042138c0ee86451776180c32c845913ea1fe260ccc1918af0b7c2b487d49777138c0ee8645132a1a5c17e85cd059218a4612417582ea2eea5b7c4e316dd0e3e1f3838e98ab00ec01f8a570ec10a0614080ec98a713fc2344a098c8a2822550c36d154227da628c2ad0ad618e423d4c4f8cca1a12269cbeb09a61a5a4dec42901f602cc4de8bbc989b18e415681bf17512d760ee828b0a7a06cc5ae4c4b81aa037457c498781f211b4051839300b224cc08e80d91392261c3984c498ad21e52623c39f010e00e2622c4cf129930de07c846d014627444e4494d8016005461b41e1987607844a64c438d8a096a620c1dd059d30fe0ee82c6987b015408f4c3b830205ec0414027804e2ea261cc0f9131130de0098784986b046c09080f700aa020a619c00b002600543954c31974e2a044c24c2f80ea062a616c4db0d5d30ae02b8082985301444e8811d0e0a00bc0fa4c2783de047a612c3ef0ac92a5e35c865f152d308e44e8569113d30862b788ac983f15bc4524c1d8ad2225260dc827183315a44144c178d6a1a1a60ac4cf1819304e196829305a130460ec808293930a5c4e44c0f8016004c00a8732981b004c00580150f850fee1fd850686f70df41bd83c1002600541af49938526264a1bcc3790895302e00a871c961720a42d58b0a98131ad45864c058726117a54bca9712bd300e0218045058d2ff62c383c097f7226c502889c97f3072c5f2c2fd058d2f462678ac297971c8c1ba45958b2a068a03bc07717f9252603b8948979301dc5fc4b4780ee2f92483c077120d0b3e03b82ce968301dc5e44a3380ee28ca4e6c0771399098603b82608adb01dc2b6425b80ee096a005c0770015004e03b801281df01dc07740b780ee02da00ac077002925be03b896e8e0b01dc3824a8180ee2a02197c077065d262e03b898a930b01dc4c2425d80ee09720f3c07703cd098e03b8262919f01dc46748e980ee23a24adc07712b5020e03b8082944b112422689791681126e24d862c940f00c41d443c78a120f1c28549f581ca21fe14982cc90f70a2c50848798c8e0a4c4fa4871819610d2436c1bf0e29067e236819e90d30e2c22b485597a20bda40ec2c917960b1a3f3c4e313751f26332868a8f5310941b1478989c6240a38ac0d7054d0fce072845c87db0a2c15643af81e20b3203fc64713e901de03f887907da0fcc40e807710f60ebc36085ff05b20b7c3f387c903e20fc63198ad2875f21e46018879103a01dc43d82df0f9221b416c82e30fce1e242b98855135202d406d89fd10d101de40e807705be1f2203bc81d180a0fc443c886d00fe01dc1d7856f0ae621c442a8a0710fe2d1c4b887a903760a9c201886901b6037406a805b00d21c540fa819d0455281e145807f10f20fb41f986bb0bfe28940f88a0687e320745fd887f07e2301616c87e6900712cc373c36d14b50fc61f883f30dce28c44014bfb8a062074339833f00fe21e41f683f30d1e1b342ff8b478ade09a443889710f51207603f887907da0fcc40e82730bfe1af436386c310fe21b44da887a94db02d4497c1a5054d21d60de8029045d16de0dd82a6877311b446f43b78c662b4c5a389a6810318e44d3407f90f201fc1db8b09169e02041dc87e705ae0b643e4881d037630121dcc5990be624ba040c87900fe16dc43883b716122d3c2cc83b901021f2443a892f8cee192c3268a2510fd21d616b87e6810315cc42a856910ea07a40408a0510d218e4569894703c50ee62f9887880ff21e42f9807e833f036c599407f80fe1ea40cf859910f20ee41d78a6d103a09cc2b788710b9215a40f48875125e303431982a90c4a2fea536c87900fe29b4601c56f10e129b63d4859907720ebc2a185c914da1f240d589c5181129b6319833f03d2300c56987e680ff1ea443c807f07720ebc536407f90f215a443a819f076e0ee4564892f00fe302c60187e6981715a443a8599181e3034319828b0556251c15482cd005e302a607c61f0c1e27140d281ab05521f22512c6411449300e16c881c80ff15a443a85990d8609cc03f8633181901fe2998bfb0c4a186432f807f18061f2203fcbff06960aa4155807f037e0b34605c0a70e292fee2998c070f920d2c5fd861f0516289403f4bfb97f60aa2497c599180e1f24146892f0366302a606cc070f91) (ReplayFast.packedGroup 6 0x18dc156810b03de2cfa3e3c6d1051605bc643899b0f8e1914645856b0ad2227c145864503ba28fc59f80e50592321c2b3899b16f6220442c8c6d112207d43828121137b02d44fe499b81b618e408e82ad17b2010c0d98bab06be113a3e3c7c71336191c2b9889f0ae631c43c4888893371f1c0b786d1190e014c2b9889f18e2222427189bb15be172c072880f1166258c62d405381f2014c519896313351f1e0b786d1190e0a2c3e3860f137a2ddc15449bd8c8e26f46518894937b26f4271856f18f222944438bdb10bd31e661784e3193d26f63238c790ade22423e3c39302de1b446438a330f8e2274441885b111e0e2c52b80e5023a258c4de47c782de0e4c5198c8b0da21f1c43d88a718f2328e4568ca1985e218263cc8930a6631e2643c0d101e204723e3c56f0f8e2294449888710be138c5edc36d137624fc0728bda8f8f15bc3e3853318f2138c6438c9f9206215a643cc9f01a2328407a8bb904c2321a650c871167d327e5ca811d04c203c45dc8c87839607d40d28bdd190531e6145888110b20db42a581a513fa31e405a863305591f1e64388908da31f1c3684c9d85be208a577c9a310b51f1e3e38aef192b26d44154aef8f8e2bba499c93301b20d82577c2df136a1f5a3e3c16f0f8e1d3440d8aef13e9206e413881b183a2082646c0d90e9d30762718bf912c9206e413816f0c8e28cc1c9864701f205bc02c811f1036072c5198bbb871215c4567882496f7138c22c860317751f1e0b787c70c8a322c57781dd0c8a30742718bbb15be180c22c80e5187e258c166887f18520a5c3fe4aef83ba191407c8a33132e30fc4b18c2906c11f1e3e3862f0c62183c30b816f191e32543b4853301f228cc16683890396157a3e3cb7b191a191c1ca861902de327427182df0fa61f1c299817700b2142c28483f509460ea42b983670d9e2bbc2a34c9d991a191c6304b7b991a32443238b7a9937010408e4c99937611741c58856991b323464bc2df1239325663084e319270b7c48187ca903721fc40d82c6992315c4647c2df0fa132360b7839314662dea3e3c4e30f8e1f4a645c043008a01e403d8c0310fe0ce2644c891114a321e42e8c2f89c62fe61c58b5897a32b7c3ff4b5987e62fe2519c0f914652bb62638bd0947f0a2c32280f910fa28cc50489c981a2266e06b8360893f127c21540538c8e03e4519887d023a0e4c02989c890fb191c07c811d023602440f348518c8e18ac14984630f7a136c57645398c562724500416f82de2d64458882d0a7230bc3ec828b13362264451887d10a2219423d838b0c72036c15681a5037607043dc88ab0a6628fc5dc855b0a96271411c836b0b3a1ba4642c7270ba530be0b78be585be20b25c4c1b103ea096413380828a73228c32380f908da11cc4b1888d07262e24145890309b62ef42348721163e185429c4b8985be1f6240dc159185e0ce240bc1d903e905be0b788170516206c07c80f1021a2ddc1568639134611ea40dc16f16b2205c4d1881a96ef06cc0df87c290370a2c1c98b890c8e258c40d80d1137b035c3e1481b937a2edc3e1481782de1b4641182df0f9d10e636886f503a105be21c828b02de205c07280f901e2043441084e31036207c31c82ad15af06cc0df874e902f05bc5ac88270872205c41084e317ca11dc40f841516ee02d456b4b7788ee207c02c84e316ee04625f2c8210516206423d838b0c72036c15681c1104a115c567860303962f9434d481796b20a2c323846d08e60b2c40f839310320bf425a8b0f086a10cc05a836d104a070431b82ac82df10e40b780e5008603e4078810d102e11dc63f87e7054e320e0d981bf0eb531fe1538c6d836606fc3994817851611ec31c82ad036606fc39984e3102d05be21c8c6d02de31fc2718477110212d46408a4d112d320631989a7128e034406b873298ff11dc63f890318d531fe31989a7128e034406b89030eb531b621c816f05162e26637847a90e3072c5dc416f85162d64323846d08e6258c5d382cb072605bc26d8469177a18545d583630a73035c156416f85fa14e44438857106a1d74433816f09721a6c445865918da201229cc5390d36193432c88af18da203229cc69b0d3a19641f5887118da1ffc3a387fb0a7121c634e83eb147a21343b988630a7312d40b7443996b214e43df843909b6138c410864701f211b4239881f072611a42098870887314e45ac88270872039407c88211036207c23b8b891031206e4dd8820887314e43df8b59104e10e4410881b103e11dc40c838b17f3115c30186070d362fe42af481b98b2208221cc46d103e2d64413874b103611cc40c8c7f05fa21e43fc865915ce0c3434b85cf096a032c0ba843898ff2d6423983930c8e2c3c438c4b510e131e64da889696f731e45bd4c7d8fa231ee2b787d496f72dec3b44c7989c6318229cc53918f211dc4914c798a7231ec2718c7918c131ee5ac87690a7231e45bdc2df0f8f1cfc3e087c70f8a1f341c581771286173c2e88bb5147e05d41e38b7a902f205c251890098f311b463bc2df0f95205e1b18816937b0a5c4de4b7782d62dda638c573112914e663885389823300c60882c698e311cc3c48c608a7310b423d80f90c8e2d6429c80b518ee0a4c638830118e531de2168b590a7202d423d80f90c8e0b2c17e8c7187262b5c587c4130c06)))) (q (q (ReplayFast.packedGroup 6 0x24565a58713877e19b452e46d19746005a0e4c2df0ef5071618282fd11860714368877d0fea0a3431986651829071646181c5041e0c0417e828b03921c4c6658b5b1996300c1458a1b134e24f430782c9032a245250dc02f03661e941de83bb0cca255c17a897f826a01f410547138efe1e5c519866512ae00bc17a80a9032e1e120e4c28b11860714107830105fa07240ce82a90c6620420e4c1c90efd08163228a1a83930a3415482a70c1e184416582c905ee0bd4053815d16960efc09a41c586020bf40e482050e260c1436887f50f3a0cc4519897f038a31fa102c3050efa1de465f879683930c1418082fd0d1e0cfc65a87130da21e745a481bb040a072415347138516332c66782a9054e067430780d70e261ff2667cccb199b06ec0d981bf0e3d06766658c0305160aa4153860f0c22035c16582c905ee0bd407a819d077604d2665c28b01e224ec30782ca996b0c043bf8779169218dc3c884031241172e2e5868f067e00945dfc2e30f1d172e347833f196a00942e582e30ef5172e171833f0d1e009466588c30b961e5c347833f05b21df45df8cbf0ef205dc1a184b502ee02d410a81429997230c2e5868f067e009418081a51993331c19882e30efd331e17187968f13329c21d45cb8d1e0cfc3c482e3004a172c3cb4aa991861e5a53ec59b0ce9239653e83e1155209244724cc5837e06cc00b4cc3976609840fa4cc185221c7a65fc28b16d91e261718788997b15cc3e24cb98ade1f423c4c025196a1dec319878f05b21df41458bbf096a1e2465c878d05fa191c16580a719771c6c1544cb985162db43bc8633016a0a2c15481c10e361e440bb87890f1a265c0ee87930686050c10cc21913892efe145863314660ab43bf871b0cb20c0434d84e30f1a191c5df4cb78b721a2238dc1b3037e1e121fdc6eb01ce1c6c1fd4cb585be00946564cb3846e1572658c36d14c932b61708780995319943434c4d80be04ea38ac3710875137e32b84df0d3504f631c8714804b04f401287f705b220b25d6c6330e2b251c49d8b1f0e2a1c824e3cb77054d04f6012813d0fda0b64411499b85220344156419f92761f0a09ec13d033e266c31c8c789337067c3df80251476067e012819f05b232a248ac1bf0f491ea631c8bac8de715cc459464381b61ea44cd84250675067e16f813d004a32b465882d9033d158e3d4899a86770ab40e08c4c833f1bcc3188421033e016448a89c701e62c744cd419f8c62036c210844d099e113c64487db0cb21b443a2869b09b6190c5f3819f0706014419d85630fe532c60128caf85be0b643dd4cad85be04f4012846d05b21bca64acadf0f791bce3dd87eb19122b7c3ed433b82422e54049818a827b04f40128c94840b184430b8613040a1bcc17d88ef02be0cea64acca905b23252655c9bd054d32a64da87f4994f02d41534ca585b2207a09ecca5193e0b5c09e4ca585b204f2651c9131943251c49d875b19061c5264fc7bf0c6631e64a3893b10da1d3a596c0bd16590fa61f583e90d39159e2b78567115909463d985690f6904f601287dd0fd21d1464f8c790f76322436887db0cb21a6c26d84e30fd6190c5f3813d0f3a32845b6413d99121b440bb87db0cb21a6c27187eb09b618cc1a187450c862f9c25a81770fca1f7c3a1825104a609543f98563163a1d7c156818d016a04f22b1c05117b207d45bd85730ac5190e068842901e6047402c864298f3009463c4c9f804a327c3ce8c790f762db40dd8ca18e2a2c7264fc0250fba1f7c3a18c790f7605dc25a8c890da21f6c32c869b09c61fac23987e3191a1fbc1b68699068626fc286825315a132362b787f2991318cc1468947127a2f6463fc0d10ebd2f9e0d98be698f30b7c3ee4c5f81a6323262dc2f505f6057c09a4c15927a0bd415480d101ae065c3af4af181ae2bc25edc0f708c12f162d58830930706dc4c141c981a2035c3af41b9837207243984b7b8c3e2f125aec4c718292a4e05a8a32805b00b41c14a3f838a1d6a519c28d1279282e0d2854a91ff0a3447f49f58b62004c005871c92731ec41b687a690371834349855c8da30c1418087da82df2ea4019844e804b1b440b780250f8e2f943ec40258da2009444643a387460e4a029cbdd11550096368882d11461ddc0b789f50fb20a2c0bb84b500a6014402a8059004a219440d850909b624e444c8415071610d452b80b51525014e3688a0b0da227d43ec816f190e228c25a80531132105451980b5086928ce36889f50fb205bc6438b1f054d014e3238052903722c432281dd00ee2cfc5ae881a93eb1b445f249398c8e03e443e8463016a2fd240dc0f10e411f1e14587a9190e266a368c7c710461b440b7881b147e27d240dc7c71036208a3e3c6d1051605bc3e3804100a201543d489390c8a28fc0ee8985167e2ecc03b80f101062d7462f47a980b2014402080db0c720ab40d981c10f522ea249cc7c70da20a2c519860f1272191c307805900a201245bd8c5b19120a2c5ed8c79128e1cc25edc88110b231b44de82ac96f7191c02c856f113e22542718ca11206221a519c7c700aa1b44145816f1466034407881e7023528ce0b787c700b20e4c51980490da22dec5ed8c5b913a220c42d888f11360e2c1b6839e97b701645ed84e30f12221c5fc885697b701443998963021631fa5bdc28b0382) (q (ReplayFast.packedGroup 6 0x332c0ce81b7147d05ce145830105fa2aa40b988cf040a203263fc30518fe322c4b887f499170bf4145817312e208144574c898efe319c4034c7f92e2222a633c28b00fd1a461c5869117f1086610c813a98af111434348f98b1a0bea38cc66113e91b8623488f909410ff6370871907f9312e06e80d50f85310648280dd0f4930e606e80d5002d30c6016838307b608aa1bcc0d906f130ae019835e8007000c63346918d2a156a13fc38b0d2209fa614c2950e692e2e1758bb917062e2a60bc5b915712ea602c80511751210606e80d50f0905ce49f85cb067e2aa40b9868f0c9a0fa444b857310c60e2c3484173927e210446b8811060215bc0b94841927e15bc46b817305fa067466586ef837e21020b9c5cb0d1e0cfc1f486ef02e500fe01f803d0abd304e2d085469817225c07c8796973b19145ce4bc99362191c15482ab128e300c07d802f15f1164e2c981a10a812e6e332828d05ea255c3198b9b05520aac4a38c03005e02a41de4b9b997e2d2c163449f8162127a5c4c00b002a2be25aecc2b07512d6631786330fa102fe64487ba804302fc01046438c72190a03bc29300ed2d3e3208c30968f0a3439243fb8c8e30e21f2c3e507f500861b780209417186c5054a25974e330a19dc639067523163188a2486bb0d744624b29800a30a258ec639189501de5d38076954b003c5c44a7b8c8a31024c3c647130d290635e8b46871f00fc1c748ff8c6623fa511c65f182d077e14a81de94070604552446788e2119a4fac4cb16b927263208c12932719044c943dd8b762d3a016c3dd005926e61458b1c933b01540fa4979997e1dea4b9c04301fa020a49fc8c31165075e3db81bb03ae0a9c06b80d10f49233e667819c8563191c15847e58b76313a37cc0130016302a140c663159507163d38bc913e901861718148809725e41c3402180c206b4025802082930a040a4856912e5052614081c50df21f7c0a48cae8fbf0b643f84149829215bc4b941498292234416c899c82930e5c1c988c310a20b6431985cb0e861f943ef87ef191214cc1b687db0cb22ca434c869b17ba28142e784db034a24fc467847116f62db4156879d016a069c0d685a50292235249fc415173624fa467c2d90fd5214616c87f48df30a04215c2d90ef90a062158c5705010f3602a8120850310ac16f891f08560a043238c61082a0b7c3e987c10e7e07141c58bf90d221f545c186990b9e15bc3e8836d140a10cc1e689c8850310ac16f8281192e1f12140c2df08561f4c3a089b90b960e5c1c986f90502318407c8a01140621444b1861508522be446782cc8df30b7c21589b90b9611c46308281882a0e2c3488a570faa03945118cb884ff14cc1c58415056618341408acf170609fc37886f903a11a46300869116b1288e2998acf14461832467c1d9119e27424e4c0870cb90a0620a82b316b2183452b84eb050110ae4dc85cb0d1e10b419f828b139231fc1f48cbb0c8a077464582c9059a2ecc0788a0b184a09344678339010615a42f28a41077e10ac280862d0c661b2c430847914f532ee42f8cb58ae622b2640c5650712116a63fc5670516172c347842d067e0fa44618c7f0c8a077464582c9059a2ecc0788a0b184a09342b483390bca29041df842b0c5a18cc4594c7f85161db44398845114a224c457836d0c6624fa505c6130c4214f45ec8af8927f105449f8433016a032405d84bd095a0ab44628a0a939326e40e288c3190231fc2e5828b0d1e0cfc1f481730cb21bcc3198bd9139211e402c8c870ae63314198880e95ef16644e249c98c6624ec4a3871c908306cc3d243e9851611c432380f910fa21044b189c882e70a2c2e586f30c662db465a847900b2321c2b98c71082a31541f4869917061a6c2e784e909d6212466287b5055a02d457b81730dc532d6417875510ba21643d384150d322e0c34d85cf02e619741b8c4bd06e210ca0b9c17319691bce37988629903230c2ab828b137207142e5868f067e0e5c1c9884114221bba420c28b08e2191c07c887d1402322c4b180d701a20d8a377c28b05663154640841517f20e2c22d80e510821bbc30086918d22156a377c4eb09d20e2c20a845b07d21a645c185cf0ddd21063078633167e21c445446ef87162f643778cbb05591bbe0d281b317ba2104395809b0dde03b265dc0b501a227e44a3872a996b09541a14c819902225a377c6ef0de21ba417c8369010d31fe2b888fc98e711c45574c4986b20d742ad4a1b882a21a24dccc150f2a281c50d879705be1dec145879516da1de431981c514ba0db44958a05034a084c66482ad136e02d44dc4a1b94363056624879294370b7c3bd81c50f2a286c31b87910806297250dca1b14ba155c1458397072628f426d8bbd1975286e50d8a5d8ae61e1a50dc78d0c9a1e0c39b8bf907161a645c186790b9e12ec32e808706da281e2b78790838b0c140e28a1b038a072416f830118e60bf41498879140e0b243228395058e039463085cb0fa630543e2847900b229740d28c7f080e1f5263fc3a90ae20d9c49587d094bb016416380f51806297260acbf907161a545b54a5d83ea09843ea4a0785fa0c04639887918c2300c2e581cb03aa07740ec8395140e0b7c3e98a5d0f89281e467847900b22e5c090811f0106029c2048a07183129765fc838b0d2a158250dc2df0f75) (ReplayFast.packedGroup 6 0x25840df81b30e6224ec52f8cb892c30a9c06b80d102262584398495d830206ec2db80d7022625743a989369197241431c89470e6206fc45ec0dd054d1c4e44e86c7115906e60dc88cb1a0112961a4840384e622b202bc28b08061c4c406831700ae184430c89d5134e0b2c66c802f014e1cc202bc4030e26203418b805705161dbc4ee82f5094a07640ea88bd0c1e0b2c50780f11a16067245ec9d5134e231c0df80a9117912962018713101a277418b828b179e0b1c40e860f01e234140ce42a1854219942524713996a0a2c14e8cb90552269c0178713120a340a389c7130f26100c145829d196a32e445782a9134e00bc3b78057110e2ffc39880a712b22e6c57186c5180b0d4c1a6832112912e6e3b788e915c51c4e65a828b053a32e468341959842229202bc6471a1209bc67d8647080634241378cd5053a2e6c65c86370c661854308819500ae0a2c3b78ba303b21cc415380290cde32d4406466f8c8e0b2c4b98aab12920d240c38ba304de27743378713026a244410583b3180a332c1174d0988060c5c406829d173632d465c4b9b9736269a67dccd91a152e6e5cd8ad2996b194c0ca88d7110d2e6e4a3802f17361cc20cac08101ba03543988639128d015e2018cfb11620a2c03f82fd0c8e03e414e805708e60e4c684861519722cac234405788061dbc145807f12de060432380f9059a21f408f89d101a2015c3988393032a280430a8ad296ff168c5bf44039a1a221c14e8d0f19722d6465a840310bd2a260688a889a1f209c1718d090f253436413828b0c72343415680db05c61e4a686c1b3037e24143984d0b837e1cc2684c28b1a0f0aa449d8d0597b2340e0d98730933b0a540ea899d169d340615380d70e612b96572837d139e002a5bacb750a9124ce02c846d0c8e03e405189631266047267fc27d0cb2183267ec42901e6119267dc32318cd243e307890e83f30d4c1a5818112b5049e32c82ed136e049c09481f899f318340d78c13883a106c59e8b6518250cee14880d50675253e307894e924b24945754cf787820054005801306be0d8c2244cf58c56104c51c82cc8b4f19642d34cef8d56091c2cb4a7d8c9e29f2676c4e308b9305e3208c16861f0c3c176814d0d3531160db8790905b131c622463592b61b722d9c5b30f290c3667786310c6a209467687bf005e02d40d282e105ae1e043ee80d30e9e06c40cb87a119ea0c344164cef99de20b467687bf005e02d40d28cad01a61d3c16b81970fba33d642989990ff133be523882519da1efc017868f195a034c012874f03621e84677830d92e220aa11ac30d05d608d434c4cf387660efc2e34cf187660efc2e44cef90521b0426586890d0e198c5854ced81aa2b5a1c7c45908ae03ac1c74ceb83aa2a92168c6410d5618941f982d0817b0db44fd80bd019a10c4550493f851624fa674c63918122b4a4efc5a313bd339e226862b0c852f565ea811c9937010c64d4ce58546167c3d84bd785162f5a671c6790ca61e7c52f880a99c3055c0804cdf9256202a66ec6690941336e06d8475024133660ca81990591335e0c18c3b0049335614582c887930f242a34be987d62fa42e9435b86b20d6c22d4cd38ade2222467c8cf05e933466278687098e2c22604c90519992f2631286b284df0a5c1374b9b83d2265a43cc65f181112c62d18c06894b18cc14982f71792283c5cd4431896212942188878999f1854307804708d21d8a665c5730b85330e5848acb0b561ed265dc6b51281013e02781bd006930162408c04997322bc31987d296b3229431b87d2962b2d6458a87d6995f1f343198896838b1e9c2e081c4994317a43544c97977a04ca645c27b04fa1f6a370c42709f61b8263fcc0d0b56227a57fcaff159216ac453433782b20cda5efcbdf1121305e19682c8971707cc04c49398ae624e2463c28b118d26864d0868695532fdc342858715512e262c882490bc52aa61e08aa89707105c21a49a1934218fc5fb8a9509a12aa60098b888e2b12c438a4a3f82c2127427e493f81f626c2488c49d122123e63208ba2919f16445a5487986ba152a0fdc28703f626da433c1a5138920060d982ae8cdb19b447c4747834a24aa1f4c149127d06de2b7879482e71e540a4c56f00ef05243c58173036e01dc16f87cb0c66328203bc88511161d1c3d5864d106a219c347833f05b20b7c3f487cb07d222044448a3d13820a8c25784eb0b421c5c2b986fd11021fa43ae886710ae15a44438b831772200437581cb100a02145a4860f00ed20065c18b8b17720a1c0e84747911625c444246918ae6215a2cdcaeb182e1a22233c57310c50c2600680050f0905ce0a482fd02e60c143f4878b060220141508c76860f15cc3f1405d80ba1ef2150cc030c6628cc4ab8ccb128e035c0988b9b01ea04d213fc8c3115105ce0b981b78d1e0cfc01285cb0f1505ce0b989230ae624fa0b9c1731152230c4424173860a06dc18082fd02e61e2c4028857052621e41028881110e14cc348417382e60c1c184830105fa2aa413f88010ff61d1c3ff88110f7a0db43268a4d165a26cc33b84bb0b361b8c1508085010e201c1c480f908ce304213fc2fd0526230c43187d710f2081444b827f115d0a8620a836d13f203341ae860d0542152a0b9c30502e606de3f488c30fe905ce63f830105fa05cc3c588050f56))) (q (q (ReplayFast.packedGroup 6 0x1c8437089af09f60f7c26845838382275a0c5c00f001a001439e875b0f8612d42bd807900e20104021874f004a062c48184db0b0610d405a81188b07011c0218413082a160c3b14745801e0034002873d0eb61f0c25a857b008e010402187510eea29cc3b18931086602d406584130e8218cc15581190c3e05ac3a24751801e0034002873d0eb61f0c25a8a59001e0034002873d0eb62cbc3e1474591b611a239ec03703fe15ec03c80710082010c06d873d0316046239ec005001a003c2bd80db0c72065423687630f8600dc48782ab0c4a2e1c518877516621c841f484c70c720fa435c89af099e2ff45d747318ec6011c00780050086003439089eb0c7e1ae440984690d5218ac55446e1801e0014006872113d60fa22c1c63f08d115ee01b800f078112ee31f86e087d31ae45754195806e003c0ca83c185b60c220cac00f001a00140ca875b0f860104021811f193605ac05a84b5008e010c50b8a9b0a1106560ca803703ff0b5c3a0419581b6326a0a7c0db16a500de3a2807b032a0b9c0a7864100f200dc19c8c02808b0f042d58770806f1d14022814f0c821ddc02080370e8224dc39e81ff0eea1dc42b789710ed507fe3a2814f0c1e187c43d82a90ed606943a2814f0c8a015c30c860f0ee21b0c57b86848327186430786c3128100de0ca87450086011416382fd029e19043bb865904fa0bb40958129136e191402b86470ec61dc402087510eb200dc13981f50ade15cc0d2876b0eae0a944958bb9138a031c1b5818f0af623520a7c745001e00140068193029e1c841918c02829f065432c81930e62053c3a283e903fe010c02282c7059a18943a08631008e0104170873901461d8c25d811918ae047a25dc2fd001e00140068185132a1f0a1f4c7310e82003c3b48745008601140c98731032a0b1c166862b0c4a185c0a782fd11e2061432c800f000a00343e183e9132a1d8a1f4c68f00f2011c021846909fe124434381ff8d861dc20c9c00f001a00143a78745008a010c166828b1831053e0ca877507d21d343988741029e1d140228043058e0bf419187770ec6194c020800f000a010c00687d30ede046408f80b513c21d9c23a875b082a26cc33c84bb04fa194c3a8875919fe0bac11a81930b06266433b821303fd1dbe0078005001a06143b747d3801e1da21f4c0450e8a010c59f82df0e81053e0ca87750ca61d14023800f000a00343e9875b029e1d3c171873907d21c84597876709ea31ca0a7c745008e011402182cd058e18ac17e8323029e11a23e9c7310e821d14023800f01461da617083088e631d1400289b9174d06563a2807b00f201c452581950086011443f41958e8a010c022807900e201ec52589c90eee003c002800d0c8e1d8c0ca82fd062e1d3c3b487750e621dbe4f087c28e63003c002800d0ede041439883e90eb51dbe007876e8ed318643078777001e0034002874f0ed200943b7c2e306111da620184cb0d0e1b043b84731801e001400684751936036c60c4403801e0014006825780c21d6a0cacc030e89053e595877680af053c44e8769104e015c362840304ad015e4568257029e22743b48827030a1b1c39881951396102c02b87d30ede09cc1a8896f05ae1fc2398c14f113a128c3b48827115a1b1c4578257030a09cc1a887310cf11ece0f582c6832b015c3e9814f113a095c23a8887032a2ab44574195829e227412b80570fa611d44438769104e06143b786c5121a203413e80cb054a053c44e825700ae1f4c16b87f10ede1da4413818518861ecc0d58194921b07e41a6827112b522c633586ab0d5a22c452182f505e60a6c48848b180220a64449c91105ed21ce02c80f90e02256461d485f8c82197c19186b90d59211633289ab132230ea3c9cc3b13551db6221844702411cbe18b829305e9044661d811112b11c062398a7084d70d4c1a6826b12b5053e0a788ac89a71ae44af43158532075460b8025062e255407a810912920d2213bc34d06a609dc4ad430f898e330a0a7c14f0fe2015c16b87d2829f053c12bc79300ae0b843e9414f8ed2209c0a7832311620c5c406865900ae1f4c13e876f12de021417e88730eda0bac11a830f15821a620a7c769104e1dbc0b688b10ae6053a10fc02f023105b613986bd156619044ec8c3b151e2d3a0a7cc1f10be1da441382b304e6015c3e98873108a1db44ff8887130e224c2718175043e20340a7864d115e1b0c55b414f89c605d44ca8b3717d60c540b6814f0a1622ec1e38ced09a60e644df421f80ae1f4c60f8769104e21cc3b6827d146219645738235115e2cdc375806f0d8623ec39787010f6613b412b81ab0af207f410f48cb884211b422642f184fa0bc23b4c0570ed11f7e259867c83731ad44bb40578372209c02b87de894f19442538674914b1964486485580ea01f40c44713851a213a052c1290149129618e866b0d7e267a0dcc0570fe20b6c0dc431b851a28cc198831b13b619b442a41b983720a743c984a519721c4c3988403145e2272201c18508060d4a398c6530c9a203418e88b08e271c4c0dc83470ede1cc44588a4111591cc614e84a51972193431c8b2f110d12963c9893b128e21b439841b9853a12944528b5911961e4c49d81b8894b12943c988cb80ae0b6c3f844a59196221c2528057053a1dbc0c28c3b113a097c25a895d0f66) (ReplayFast.packedGroup 6 0xc8c0b642d591420b542478822868b0d14112831581ea0b1a16ac8831142172c57e429981ea020a124cb2d019a0d7211fc0db1195088e1a6823f02ae024c041419d84e229aa057c19d015e0922098c225069102be4078829033a0b540578299116a199431887930a060c543ea82d705c21fcc3ca831713ba0fec1028131112a005c2718bf9044615c44304131816204c218ac66d0ede0a6c3ca42238c620b5c17087f30f2a0c5c3b383151746171c30e88ea8263004448281310faa27745294131802e04c405482228edf18c4332872f0ede065c56946358b3218d2336c631143d18d655d89c4815f1ea43ca82990cda18d42c6858b077e316c05480af14051ea62c6858b0e5e0a6e16d87f285330a6414d80168f2718c444f848f099632a23bbc1ab0a990b563bb88290492199439787f305aa28cc3ba4777801220a42c682490cca1dc43bb829313ba1dbc3ea87930f522b942e387670e711ea606c87388f2716340048007076617044bf47778b1a002400387f30eee0ecc2e0820b00fa091c09a89570ee91dde2c687710c6229d421187f305aa11440198a2d0eeb0b5c3ea42d581b2037416a87948ee3133c2638a748edf30e43b5c6390555092645a88b30c9a2fca0cec829101e09240ce4005800a30123b4c00510e51d9e002884482230014088426b800a09aa18ac005062909de002827682db00140b64557800a155a3b1c00519ad18d600286348eb3001461541f9800a07e22f1c0050bc51d5e00287a88ea7001454b457b800a15ea3a8c00518751d360028c3483c300140f04745800a2c72338c0050ce11d060028a408e7b001448342cf800a0b3a398c00517551c4e0028b408e0b001459d4541800a1502130c00504c11b760028b328cdf001457c456d800a15b212dc00504b504c6002813086bf00141af4365800a0d921ddc00507750ef600283bc86c700141b143b1800a0ec231ec00512dd171600287048b870014540432f800a0cba28ac00513150fa6002898484bb001412e4243800a090a131c00504c50d3e00289d285e700144ad4083800a020a124c6b9116616642e14225800a25220cec829063a19ac0ce884f05e6187c14d89110d59088e4758a74833b20a418e866b033a1abc356863d09550676414831d033a089454f849d14ea0f7c1ed822313022442111c00510520c74112816104461454337422390520c74112849d09b6227c51f863f11622c2411188b3069e05ac4764225800a0c74335884305ee010435582990faa09245218223069e30ec39c419d90520c74335819d0faa0a3436e822507d20f7c5488a74844b0a3438982250b8a088c101873c844b22cc389828d1112166444f84b30b8a089465387488b8b28442e2419d90520c740ce8a528b871afc44f8245897219f20cec2930cd620a436e89dd0e62083c0ce88b310be1274565419d90521cc433589dd05261b743208673048a1f540ce8725155609bc2e183b302691cf600288e91515091641482450e730b843ca473190a60a4c36e864116962f3a122c0050526305c36e8853169609143c9419d8c820a4c020871319aa1b744c98b4b141e08940ce46e18a7203e44e846c58716311a0a3c4e7028e142235bc62505511926002875f1372190457c4257800a0b8c3c2833f07620eec1de868f004a095c31886488cdf25241a746498a0611d44fa8cf68c8b191c50080f908e2314a168cc2d05a1155e2ab866e8b27155c2c9463d8aae2e220ebc55715b9015e0eb80568bcf320402b45e39416015a2f0cb9d00ad081610280568747155c1d145db9412015a2bdca7b00ad15d62ab8bfa8ad730fc02b41e183c2015a2b4cc2500ad077e0ef80568acb155c5744541939a015a0edc1db00ad14f629e805683bb077402b44ab8c7a015a252c56b00ad100e32280568783155c3a943958aae178a0f1c55703c50e4e2b280568613155c2f041ff8bb6015a0cac55711b9062e2ab854080f7155c1ca40798aae179a038c5570ae9011e2ab8392808b15a402b40438aae1922020c28d108d00de3198684801f18cc4d7400d89562e0a002c03703fe001416c8036800b01c403d8079000a24a40c580370082003c3a683c1030a336a002c18b008e010c21680450ec60014171873908e2118427a84030eed00163a6800f031601143b1857b061201ec03c8071000a010c006819514962e1c252877701861b143088ccf0d6e0bf444946c5831601143b1857b032a00145c3842d001a038415546b7808e010c3078633161e23cc3ba457b8082010c2388918832b01143b1818b006e011c0218b270eea18cc0ca88a509b615ec2388460832b1d8c0078005001a1c8427a8730808b003c002800d032a1d3c03086c50eea18cc007800d000a062c39089eb0d6e1a143438bf7098a0112362c00f001a00140ca874f03161b143ab8005164e12fc5c38a5b06da28443b546c585c61ce4023804108f212fc3b88a5b080e2d120cac73d0e7206543b58637031606140208043023202d420a8037056601ec03c843511ea128c3ba86e10d8a1a3c654833d06991cf616d8036832b062c0208043030a046448d80b513f21d5a0c5c037032a15ec39e874503160b5c3a0875112ea11ea3a8c00f000a00343e1875b08e61d5c1b6876b142218dc30f862b170e28c43ba800f001a00143ad8037008e010c23484db114a)) (q (ReplayFast.packedGroup 6 0x229c44a853314fa24fc2af8cc500e20e5c1c6870b194e00343a4843b07961ba23b3c8b30ecb09cc36947638966338a3a0c1c113351cf60c2811a812b14a404a85248e4b18fc27a8b208d9f133434446cd89ea1aa221cc4cb0d0d08d632c8234817b0f9c05e403d807a10e2364c1590e7906760c0819c8d8f01d43b1437988ee0de2281c5030d911b0628186cc88f7140c23d44818a0612020c4c5030311135628184d489a3140c268447f8a0611fa296c5030d9d103e281840e8823140c208440d8a06103227fc50309fd13f628184fc804714b401145278a4e008a295c52b004514a629480228a4b1494011452f8a5e008a0c1c1830045061e0c3802282fb05f4011417f82fe008a277c4ef0045131626280228a43148401144c38986008a28dc51b004506160c2802288d711ac011447188e2008a237c46f004511e623c80228a3b1474011451f8a3e008a28bc5170045148e29180228817102c01144098812008a203c4070045144e28980228a23144401144f789ee008a27cc4f9004513ce279802289e313c401144f589ea008a200c401004513262648022899b133401143ff87fe008a35dc6bb0045143e28780228d7f1b1c01145198a32008a23ac4750045132e26580228b5f1b0401144438d7e008a1f5c6c30f250f9e43b804507ce14cc437856f10ed0f9e1f383eb0ab50bc617082df0f01099e3078b84832b065447041398d7a1d02098c26704b2020a011c02302721d9a012c75103b227b44ac4023804604c42d784431046009416f87cf03760a2c5a7807300aa33ac4068883053f12fc0d4cca712a104e644f89a310b616bc0118443026221ac41e876502da228c32688c311061dbc3e78679138212bc15184a309821c4402285330fa606a40d7888f06ce15144a2898d054a33e405a8139031e112c1788111135620220d4c0230b5e04c4221886b1346216c46188830ede1f3c151864d0eca14cc49587d3053e06a467c888e8b5f008c22181310fda0b5c3e785b7016a036c06b88830b5e12fc392889b13ee2bba011c78f108a1e3c221813105c20b8c3e78823037616dc569876f0fe2183c44184bf0f5e008c3e180a7108d1ebe09884430f1e0b843e782e310461dbc44184bf03762b4c30a86110c1e1fc41458a110b6e19cc49b87af108f26244b688088f5f07740ec8265014e0b04070834910ea00a467082270aae2de2106c08d04191dbe1078ce88e7b055c0aa89688cdb03c44c945cb8c72036c156444793ca08aa1d7c297075d110e223878f08860b8c411457588062f3a221c443016a1dbc441889f02621ebc336889b0b46038c2e5444398461cf43e781310f5e110c31b889b0b461dbc441889f0aea172a221c73d08861f3a3b7c76f02621ebc2d187668edf1dbc45189c102611dbe3b7873d0f9e18e4223878f0366200442381d51089211e44f8273088e1e3c0fa857311ce2acc422c2db0fd9200614788008edf1cf43e78c4b0edd203631c8c4b05591fc6147800900220a9c154863901c1111e44f8a4f113e15cc098873d0f9e111c06d8883097e02d44fb885a888f1ebc098866d1136168c22343cd83020f32223c73d0f9e227c15381a5088d1ece29980448e831d041a581810a291e4e13981f88edf04c433b867d0ca612fc40488830ed70a343b5472f922a1cba083c28b12b2280c3a8863d020e046239ecc230f5e227c09884b1149d1c6611d85d28d0312fc33d45af851e0a443e142d582f6098a0cfc1ff0d5104c616a81310f9e228431989471276067c4e342d585aa2efc41142d5914204c43e7863317fe0b5444185af033e227c247827306a60d2c42a8159010615bc44d868105220aa40d2889f008a2f742e54681914204c43e78bff0b5e067c16a83b701c22ddc38781e30089067e45081310f9e18cc06b819e8b5f04c43e788a10c66110e15582a705222dda16ac9050f862ddc45e413191420b543b788230e3204c433184c70886226c3d781ab098e198c318889f091e1a0c2c3c599088f271402244439046227c2478b0c826304c43c9443f8cca2adc18b89dd069a097c39e41318e321dbc45082d50f5e04c41b3843f06f6226c0d5889f1256011221fc1310fe2208c3d9848f088e110c21f85870cc218c434245878c6216bc2c3858d0d022ea40028b950ea2089418f81d9049d1ece33083b5104618c442341318f5e208c422880d0fe204c42228111109e0d2411280f50f660462427c445088227d43188765107a21ac17e8323062e18f44518809010a280c13e82c501e20af4316853f0f860064093c1fb024d04c622089f50c62113c06980d90f8614fc14a862d02620c7c31e82c50ea230f2098c95501ea042409844418c56187421e8441109e048402a88538c7a0fa2427c61d0c561d440c0831f07d12116411880d0c622114423c48f18fe1a0a422c823101a18c4409889e904f1d4408f48138d8628d2406c6310c46186433089f5181a1124228810d01a603641d889630fe30b5c3f6471985aa22843b788230e32227a3e9c933008e028a38cc6310d8616ec5f187190d091ea63208bb08edf0b54450889f0c621dbc5118afb0cbe2e044fa479385c21e3a3b7c33f004a0b743c742d585aa32723b3c89b0cdb15bc44f42d585c20b522e5c57310b50b5616a878f113e0b5c3f683fb84e615b41a5831f0ea10d7631e835082db) (ReplayFast.packedGroup 6 0x2d425f843a8ecb08e45f4442f886610ec20b8419019210bc3aec1a70dd11d263108c848e830e5c0b78a2f08e9041e06880f1020d1b4e31b87408d9318c426586828d2309842ff456d98ee080e1018888871b15b455b86c904c50bae17982f4840715bc020c889008201120fcc4c5099a20c20cac159031101064448691111201041758881071a207c1398195194607e43698471030a0d4417e82030a52128c671420389b613d410146d391120e3440f8195194609cc02087ab0f5e22120cac1950fd2194616d878a871b09740cac28b110a01043d581950b4625c433b888d0c96194c402832d0f52233c60b419585d62204145888b12260e3444688c90329182e26d890109e916f632384c50922109c537846901f212020cac88905521a143e185ab03290e36489888b071a207c14582eb11020e5c0238885111201dc3f58105055206944e285990d0a19842de848108a516f63238a6f0d1e188c330846508be114c07e84fe871b0bac4408647072e011c44485bd111a182c4898ad3134e0fec1c684811906029c05684648c17221402089710f5516f614589a501fa098c36942eb8b7a1944145888500821eac446864107160e5c299875d1772072c60b82cd0592201407282fd0b86156c64c845b010a08e4305860305da0bac0a681fd17d119462de86510e920b8c40f47498b7a30bc1c6c8890ada0e34047465191121e2c03b83fb103d16f644287e900821eac3ae85bd039a0b6c3c5865119451b660d6836f0a9519461c585330b46151c33b82a30c06194436c80e908b51c2e43381f48b7b2ee444245b18a661c2c551886887af0c9c28a8225030e0d4a106c63d030e00120b0c12902561ba2047c34b069a05fc1124041808216f404781611111023e40f8889008a16f4145820d0b32248c0dd888904d208bc1718749011e0f5c207878b0516102c5a785b08e9309a43c5856f0bfe221403b85cd0a6622345a78055160a07d22dec7e91112329447d826d037608342cc82f7166916c60a4888c85ef08bc114808d04d705643b3420d8082201410688cd1115083610686330d0a1a24330866310620104444826911c90836106888b0b762222106c0410ec9058613481bb07f615b447d87f10c7a0c7c1064041808222340b0881f05ee2224136826b0e9212e437f426b82c2207c444826d0b3206ec47d826b045e023417942f79116244c3f2888882c30584020c0410cd60bdc35686410b6222e440f45b191f60bde18e832d05ed097616c87e8840728f4446415d84ba17fa020c041040605743d482f7994a1fa2103c0d10b6d080e40f8161911a2d1c054c2e300ed0106054804111f504d60bf8187010502a64458913026a124455a4041815201045f8888c8153058424e80a90b6d04d644586650b6102a6054813482bb1a9c0dd866b051a0bdc24e816105ea081c41882030106019c44485bd02b916c644589130d0a2fdc2d888308fd7222c3e780770fd60b743e589130d0d1fae44586630f861a223e7c0c516191f0e2dc8bc487cf100c1f347af841e07e425c854319c51e3e205802286bb102c291835c8edf102c2ff45bd8b7a16b44184767848e020a3b2c8cd10091d8e31f84f50d591d26135834b030e0bca384c72909d9114e26284cd06b5009e06d863902de048401384528957127427f419f8956067a026c04d0e12126a38bca630d091c4626484c315b50f9e0788b3e824f0f9c093424987ce0922385c3e718251bae1f38cf888630f9c21846e987ce23521fec3e707f91b8e1f38b7c8cab0f9c32a46d987ce2d9236bc3e716791b3e1f38ae08d6f0f9c37143ad87ce0eb233fc3e70db118861f386e88aab0f9c38b44dd87ce1baa17cc3e705f101be1f3806e89370f9c38843e387ce1b5a1e8c3e71065052e1f389c281bf100429740c5818a198c330856f14e903161e880df19a631ec0a581c3036a0ec430c8625093603142b783e314a5126e332849b04fa2d4224dc14b034a0a921f1c1e9059a03c43ca43d18382052a1cac48f0d9d0e360c3863c82970e3463d86630cc2188431785430296004c00a800b06be2b242aa414b89360e54317862107c616fc2aa83d105c2052c0db449b85ae32320a5c19d007718643128852800700ec0a58002872b15bc414856f01be27c40308888871b18bc35b437b8cc61984311802f0016133c228435b9586004c00a800b04ad037e330866306f6188c310862f0ade0d6c2aa85bf0cfe004c00a800b08a20e3450980de86b715bc0e087d505c21984331837b0c420d6c41b81c3036a15bc1ca838d0f290e563308770871b1984331837b0c4618bc22880d3002d0d6e3318661160d09c620483a883cb126424d415d84ba08ba00fc77905c61e82006c4b30ce60034191831d169a19e2006c27102ba0c8c006815d07ce105422a84b3051619044d28ba519aa075407281cb18aa26ec1ad8a270866136c26e80b5003e269c1538611037e079435983490b9a0e540b5855d0aee0ef4286853b01360f1446a42718d7a09cc1a541d78d72003c1a5834d04e6097c1a781d70d5d0036006842d0fd605743fa86b90c66197c4d0415d964e1f6c1468a110fde12d44b5867d016a168c2db879c801b0a2c4d28ba5001a09c4112826512e605740b2804110be225c5088762801b0a2c50883e70eca190466a81cb06961ae43b384b31636))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac4e281af01720dac2ce883f0daa05d41f143d588ea0f521c7c68f058a066c02380a3004a07c41c7818508ea2e5c1ea83bb0a02005c0c287f10d7e1e3c31e43d5830a00940f8819b036206d403887f10d7e18f420583c5950614ba1c7cc2f03350cde0cd80470146049c01281bf038600bc03882c102da0b3c19b87cd185e1f6219bc19b004a070c038816d037a0cdc45587b906f70fec50a84b1116d0d16591876516d50cde0cd8025038601c40de802f0066006402380a303e206940828c2f0ec222443d6853312e2302c49589c50c620fac361837b06d616642ce88070d0609f432c8cff08820a94050816f107e044450e869a859f061423a8120824f009442b82c5059e1c740df81c3024d0b3e01281b50366049e09387c4858b03c406982c0824f066c01281f110ba01c40b68865024e183c30e82cf058205bc162811106910b3e0d280b5005e034c38e81b10f4e25c443183eb13321ffa093c19b00e205b443280470146216401281e9034a2f3c3ff827d075e0b3c093871d17460bf431e82bd025a0f3215ecad508e9049e01281e9179e1ffc13e819b00e205b4432885d105e1d540f88019005e06f43d3897110c618c436182bd05920bf431e8085024d0af6012862b057a05bc0888350859f00944b182c1005e1c72161c959104d0b064ac875102310a160f9802483db034c06c8732816301ac1f080b0815f016423c811e815b22d456a880e804b02b400280af004907961a88b970449062e1de83bb07621c742b98a74815b062c0ec80ad01ea08943a882c1069102b6056818b03b21d4461341e18ea20f3414c811a83170d1401281f500aa04e631e8348815b044405684710d7e11d424781ed069218f402a81f50582046405a88b3112a23d444440ad83da04e40cd838f008e04440f083490c7a0c8419180550a0607d40ea82c1058601c408c80c50c5e062c33780ad0c5a153c2a8828501a611ec2de8644831700c4014884b081a0f541e9828482730e3c0cd811103c209cc5f781390d8618f4190831700aa07d40ea82c1058615bc2fd811914d600a40f2818b020e0b3c3d241e5808e028c19b418b808e11ec31d8671015a2ef432283bf031607921c7c573071e07b60f68344871f11dc3b4811106920c8c28183f1112a222462c87d4866f034c197c7330e3a30bc3904313892213f20f5c38b131a181c22d41e183c207ac0fa802505760d22167ca310ff907ae30f81ed059d078630f81e103d60b3a0f0c0550c7a00941a4419b808a1294430840303ba15d42bd880f03c2225418982050a820b3417e832300aa03c445a81f50cb22b5466286990faa173413e85690a62066c3068365082a00bc444847507990c4e43081e10ace229c44a857b03ba185c315828b052e0a543ea801700a207d40178b91111205bc0888349057a04620f0c1dd056203e4189828b0ace078444487d5114e1b844ff847086270ac407c81e1186d0c460c1817d01050ae62128362856f18c421c42b58c1e0abe35486ad0b860cbc126833684bf18c43178076829f14ac294840708f902c61d984010a56059c280401d936a015c00e88b3029e02c42b988630716263415c8cec829f011445940eb889a263c3078392815f097c3a84057803a0c1402b8c1b003a0c14185805705b6305418883131726138c631845518d219941f580eb0a0e03a4037872d029e222431880af0d161dc42bb84ed166e180c32a83f7071d053e074841508662a741c740eb87d6199425184b5111218c4057868a81d32024284405785b6015a058c4e30c0e02c422b405780ae105400e84e313762dbc15b82b9103602c63008559166d015e16b801d060a0c2c34782b308aa010c33982fd00ae150c074808912261994146895705ea164c31680b1093e20cc39882ae81d31ef4402877f01b6241441140578ce62c5402b87bd100a1dfc0a7880a80af015c044c77b108e1efa02bc28d0cca0cc4519894703821d14442401d907a105400e84e308aa0ad46348c6313761a7407585d1096a10cc283850901120f1432a401d85ae007416c884e803b20f416b82db09c6129442986010c9a196432b88550f2e21343b988631022203402b8b1506da26ec4fc854b0a8e03a400e854c90ab214c32c84a5107a10542b384b5086a2a4c45f4853856a20f2406c64d0cb21e5c49d880c907b138c41e8853147a244a429c83d05ae138c3e58631147a1f5a41ec83d05b20b5c427c7bf05b61dec59889e10f7a1f5c423c3eb0fa9211602287d4907b20f416d89050f162784651483d85b62cc44f0880d104620cc41bcca30f1520ce06d80dd17fe1e12411ca3316b60a9a406c6ef13aa2042404c0890a0d1fc635f818506a11fb606a80dd07611fae24787ea841b09cc10686bf0695083635f820c807306bc01c457583ba15d23f5c20d011d1c4e323863d150e1c4a1aec6bf06b904f609e888d0c7224144a38b1f117a1c8209eca0d13d204f43cc82e3018610ec25184bf096a22dc4f589248f5f1afc59a47a9871614cc1b68a1b14ae2ee42ad808702a208e44df8be88e031c0407c86c703cd1d9e4978b748ebb1b1c041413d827a279a2a6c5a50b3a1d7209ec13d175a22da25ec36d0a8e038c2a68b250c0e14dc00e80bb08661b6c25684bd0aa904f609e888d13de22ac1b687670f72168c0718a6d0a991d9e09e888d0b6e) (q (ReplayFast.packedGroup 6 0x474236881f01461efc065847308e20464323804708d225ac0ad834f1056020c363808d09f6044403382c68223009436386250c2e014415d869f03ea070c3428bf700e216ac56140b3804a03e4028811d08da207c05187bf019611cc08c8647056201fc0f385c50d8e02344c98067948e1fe413e8825054a06940d580350f42019c1bf40a38c8e03e44b18025051617844d88c5d0fa621f440f847108e6011c40c80310e9e02c409c8825100620aa018c87d08e203e421480b3177a057c24e84ab132604da008c1170c820094410803100220a540ea80a3112a065c512405383ea190413a8a250be217f42e186250d5500c6029812f06be00c43ac8111054e1f3209cc63317b104be029812f022e001c14b80f10cda2d3c4bd8055024e0ecc09b813918e20e1209cc0d3124d049e003838302820e1a033c3b507b6019c2234053912a049c3d6811700a604443e6828b16da2d3c44b8055009e1ccc078866d01a204644038a310305013e06b804e80a706c40294127912a15cc42c8045025e22440c58199024e22045ee81a50271049e08b8641025e224444a80450ae6062c1d781990e6607b40934199822e19041d780251042014c0cbcc6d18c1049e03d812683172164012882103aa07a409c888103da31840b6c63907d904e608b802510420acc5028bdd0b4606ac44b8caf0f9a197c4cd83ed02721922027c065009d04e606b8c60825f045c320812f00220a540ea81b50146289444a412f804a208409787330da63182097c0b1024f04443e64117804a208444c810502221f34145887b18de01da088c02505be2082051c05100aa028c3994107852e1754083808301660cac30e82ca820f04bc2ea8082807700ec14b8025103204140838055169e219408887c50da601dc3e987c710b2045c23a80ef17a1044601282df1031041e01d8297004a206447e8105020e01dc4328b4f10ae03c402382df0f8a321c068811902d6060c23d84b511b62ef2083c03b004a206416f89050f8902c606b863717ad02b612c881681470a545a7403b8076218203dc63917ad00ee0128819007631d2029c295133a09d45a7403b918215bc01d828b004a206408282a701b6035c03b871d027a07543208a2480770a2c0128819020a01540f98b4f10ca172c03b4025850a00940cd8127014600ec3b480f90c8e0ac44cb804705820b0c16389630c5611a4017847106460eec27f403b824e028c112803b004a02b416180e501e2041c0888053016a00bc1dd8733082a1f9c51387210f4a1ae41c74053822200ec08380ad058603c401280530382070c39a8c590e65014e05681110076041c16180f101ca066c01281a500f615cc0b6832f037e014c3e688991122216406580b106da0fac167407b815a04840b58025058603c408887590076041c0cd807b00e20ea41fa84b50a19044608380ad033601ec09380a3044a00ec21680250012065c0cc81b5022215cc09c81e1079a0c7c5d2824f06120ed41c38411075104e609380a3044a04442b9803b020e02b416180e502120d2419188b50fce2252088c025036a065c01d8107015a0b0c0728127014608940cd81a500e205b408885ed0272048405a818b14ae1f9c5e9418b91222b3442c41398ea20d1c1274111804a06d40cd83fb00e1014e0888c2f00a504463f38864820f02b4083803b004a061409082c301e210b40d98a78820f00940568185024200bc16180f1033600ec0d28733020e1cac5ee818a820f00ec012802f01e203940cd857114ee1c72056c111024e02b409c80f1058e0c5c16080b5020e0bd2088c03b085a0672056c03b085a067401281b50222049c0518225033601c423c834905fa0c8c18b80ad112904e608881270146089401d842d033600940f88139038607941d3847b058b102c03841f18e66049c01d819b03e2039452b838b031507c639982c705fa0c8c18b87210ffa2b54106801683cb00ac425419d841a15cc23d412783d20092058c4b5149a316444b40a386420c5201dc19b004a07c40f480a30ed215cc03d80b1024e11dc0a0803b075206740f283cd016a1f1c162831705eb00940d287d51332203a162c1810691079631e841107620f4c4a78ba2833b066c3b4807b08ee0ea40a0818508120ffc31e81e50a3a253c5d182c9077a0eec30b8cf68077050423b85710ae61da401281e903e20d9c3ac8705074a0ddc0cb81b1058a00ec19188f880771da40cd8025034a06740c08751007618f412785cd05ea24ac45588911016196459b419d80d6067409c42cf9256337c4cc87d0858b066c0c28b970eda14bc293806b088614040ce83bf0c7a020c184824e824f248c05140b180f600cc017888908ee0de416783cd07520f4c20840a3804a07a40f8819b024e028c16280b1038600bc0158071058205b407c888d110230bc0c287f1024218f41ae8a6a816300940f481f103361d6c0cc81b1036a0ac4038888102da223461781850fe21afc31e840b01620672162c19b052e03c44cb89a511022234617820d1111028e162833701460dec390816d002d0e3e320832302da29fc1a884fd03090dee0cd8025036206d40d9807102da1ee4455837b0fb1028e19b82c50336011c0518127004a06941c7876110721ccc63687cd031a06c40da87ad00e222444b88533112e0fac403827d0cb20f5411a8ae7054a) (ReplayFast.packedGroup 6 0x74437e85548063000c23a803100aa019c04180f502fa046a033c03100a20164001847518f60764033809b0e6a10941d7860f1751026e03e813103b20a540d88201034630c431340678f3600c4028809b0fb231ec3e8800300ce028e4b887d6813707643208ba5075e30a2033c05100b211d431884cb1452112c1c183db0d1500c6001847518f61f4408e8b95024203c40c180310e6a0a546758b4f0f361f644b887d70c62132c514804196e21f52018c00308ea2e540908183010604740788c7b0fa200240188759037a099c225879b178e128c26587bd0fae194c33d4031800611d45ca81210306020c0ec8c7b0fa2004422a80ad03ea1e6c1f782610b8a090c01a80410996144c3eb803112e21f62020c37900e203aa01ac62b0c3a0fa2001cc7b002200d43ec84e30006039422c8adf0c061ef434d829305fa0814617891e806b2474008868f0fa2000c07a80e50e7e1f143ea804504c22ee41c581cb16d611742e684db09ca00c40428055068a07d42bc8866806319042e18bc9169d006607a80f100aa2f3467587348007004422a80310006015400c80670239000e0018019816a00c43e584b5142e0042001c003182200c4008856b058e072c4aa84550032056c0588641169e189414b86b30e6a1734028811d08f615c455887d08033004422a801880630044001895500621cd414b80d3059619043ec8035020e325201ac0550d8e0462018c1770022000c2b582c70396014406c8119023a11dc3e280310c820b2c31280411822023401a8bb90fa100d61be81c30069010632080110716056c35985cd0ac100c600888bb0ad61cfc3e087d90d8e138c4a18c11078e05d42e885cf028a1ada00cc11b0232016423d40038062077400880030f96105425a801908661cfc29987d100820da42b887c4808305dc25a8415086a22ec06480bb0295006601881dd039600444c6891d0075000e01881d50082170c02a89930f7a07740e582fd0f82004408282b301361cd400c80d9023a11dc3e281eb014604a4001853b1319028e4c686090c020bb204dc0310082170c0bb8055010a264c3de83350022077415d81cb05fa1cfc08282b30136034c4938141024604dc3e2849703d6028c27280ed0de20be41a18233015f0ba430282ee81470ecc069868f0faa23b43eb89cf0d6a2d54093404180620aec0ec8025016203bc01881d503b21cd4051805101b20cac3ae811880630044018832906660102018c031004a02bc39a8297075e190405880ef81a6249c0af808306721b1c07740af8022258c2ed864101621f64051832b01060154363811f08ee30bc3e240a38022010664a87d88063004401886411326170c19a82cd0c2e18943158b2908aa0104033c91d08f501060048bcd16520144003845508ee03643e281190b8a07d40e187590fa2114425183130faa338c02287d7071614cc2ad86b516c500c6594805105fa004405887d901b204640ac86c701060ca415e87bc8023004407c8647015e11cc018804703ba2cfc022806705be1f52018c011015e11b4020807f052e00c4068806701460b7c058c7cb00c21f62051c01100fe03e4323811108d202bc23680670d3e044c2b64041802203e432380af08da258c02081130eb5010600880f90c8e044423480af08da028c03f8067004a044c63b828b016204e4020869f0d81044e05184b500ce0b7c008806101f2191c08884690226182c3ec41138c1604f2088c011015e11b431586150852191c07c89630c4619bc5ec82b103ba104c23980a300ce00ec16f87cb096a10cc1b68c7c815f004432380f912c6045c0578a0119fa0d8a057c1170022044415881dd0fa602bc32380f910fa044c03f80a300ce258c0238361025e27ca08bc01102220ac40ee887d0396019c06b8117155e0e2402385710abe14cc647411780fe02bc0088111056207743e981590146019c26d818b1402109c08b84fe831701fc0578011022221f408982b103ba1f4c0518067008e04be26d86470e02045e34f89030ad9044603f801101f20aec5948538815f01fc00880f9023e274402c80550a720ac40ec81dd0222020a051c07f0022191c07c8471014614e415881d903ba02cc0f38083015e04460b38047155d02ce02a8183023d028e008847100fe191c07c89d11652060c15d81e680ff004432380f900fe18ac05184710a72118c4e884f703063042051c01101f215ac16381cb00fe019c05185330abe0e2415f84db1206004407c856b00ce319c3e98c768147028c0088c671922019a051c067002203e42b58c670fa60b1c03f8047057e136c649406781660094008812f08e2019c32380f912c604443a780d9103e028c3df811713fe2062097c0250022191c07c896302221d3c08b806701b2207c02880b5023e04bc594815903b2077404180470306280425a8bf4825f03e403f856b0c56011c5004117804a254a088c011004a191c4cb81cb03ba04442398bbb19f90446012801101461efc03380d3103e265c0ee84291032011c500847113fe02ce0128a4880cf191c07c8963004a019c3a78297132e09bc43e81dd08e6011c0184067804a028c3df874b0c8e03e400c805102320474238847308da206440f806700ea01f40ec81e7182209e412081f5034a070c412836d15420a94596843080cf009460d802501f202cc149862b00a2))) (q (ReplayFast.packedGroup 6 0x168c2cc853306b20d5c424884d0a960e740d582170f8218cc04e84a30a0a06e43e48343027a0c043fd409d82f21674299803f02ee1434284809d06b20d5c6248acf0a9608e410b834302a61a545f4409d8b4a1674299803f01ce0e642a581ad043604fc0a1848d013a1532073c533007e2b3c2ad823901ce174c5f4872709c21882083c5a50b3a0db458d842e81f7196417681fb02c102c65468bc30ef5009e0ed81f48037036c60482a6801b0034083879a801b006c3d5800d01621eda006c00d0f3a0b6c01340f999861a1205ec68902222baa013c6330ef224ec6668633054e0aa406b80fa8037041c3cd894b0f4e006c3db8639004e131c08b402783361e843da86c319861a143448661026d006e013879f0ca628bc00d4027820e1e6c1468c6f0211006e3da894b0f4e02f44a587a7001a1e7400d80270816252c3d3819b0f4203e43db84a30a2229343dc851517d902f605e811682131de400682db0f3903e62658116804f00343ce81070f36252c084819b0f421afc31c800d01b611d40c280f9004605940ee844f004e154c36e41dd884a108408141c78d761c920e1c57f0af9066e00682d90f39049e2d782b6823f29f433a85a10aa9045e006879d0037006c084c2db0ef103ee1478cc080af185c5ab401b8f6a03ec3d68397001a1e7400d8631022e049c3dc805708ea16bc0848cc30d11045e006879d0f9e21e42d7801d0f71006e006879d05ae1e6c06d8639023e1ec43db80fb0f5a00343ce87a30e76045c022853317720e2c0e781cd0ab61d5c22883670a96151c1cf8087137e168400d85b0822f036c31c8397022d047e083879b01b6071a08bc47519cd041e0068aa681f700343ce842108da041c226863901f5041e006879d01b603ee16b879a817b13242618abc81631e8c25f88d70f6a12bc33e8a5b0c9e0f2c1d685431271007e0628b8e801b066c00f81070f36047c05887b90c820c8c66c828b134a077c4d487b7022e1ed4139800d008902c605880e5023e045c083879b199a03ec63240b192961e9c08f81a5022e1cec058828b052e0a543cd871f017a070c3d840b1803e0784347894b022e10b416582cd064207943d6802503ba120402380b083cb252c3d38c2f03b907864a587a70806191c61787ac83bf00bc053871e8337007c10687b483331afc1a6819b0695047e0cc81df003e047c00f863d030e06043bc87b5022e12d40618ad30c6e07820efc01f03be001400f81170f6a1b0c3db810709661e6c56982a70c6e02d40f0c7b1022e15cc4fb87a683bf007c0ef86bf0f69077e002801e8333007c0cc811f036b0a5c56982a70c1e2e7a0ccc01f0332047a0cec2230695066e0bf826283330fc43db82a7016a045c0cd87ad082a06620cdc01f07e21edc5698611022e0a2c30782c915561cbc593879e833323cc08b400d85160acc0068198822f041c08b4199974a03ba0cbc48f056d065611280ec83171af43338b98820f041c00f414b83962ac40ee41458ab6157c11c81d0803f007c16f87a0822f1eac08b879a828318e406d89a68273188c21084250c3a18e41458731055a036c4858744803f1e6c00f81170f5504de2678abc825f07741f341278cbe1ed435a8a23061e1a1208bc639128e045c4d341238d761d8a00fc94b0f361e9c14587a1003e0b8c2168a1100ed007e00f80110e76048c3d4825082470a2c50887b0823f1e6c083c2e1020d045e48280dd0e3d044e54c8194822319841404109898e198c21188c4820f00943bc40f988ea1cf2076c44301d903be35f80ed826a0d42075c62b0c3a10942108ce1059502c62328461093213fa056c5190a360d4204dc293179e207442140678a7e1654316404989e614aa019c03314a1010627884c50a5500c61b3892a803318e431b80768007000c63d8049008200c400c80b28063012403980410262000c0c1805518f6041401880770fb219043e884790f8a006408c87d5008a102c04d8098803301540398ceb0262060c07880190e6a077403280ad01310106001804903060154039804118f6041401880770fb2190400887cb082a1f443ea804504c2102c04c85730f8a0e2c033809b1472046204dc011021a00a45dc89630e6a072c1d7406783060f12024c04118f6041401880770fb219040018b4f0b86189435586ad09f2020c2ee87d4808331ec082803100ee1f6400186bb0fa900c663d87d10006004422a84750062036406987350092026c07a810919d61e6c0208845015a02c45d186410fb225c43eb84cb00ce14ba058c0ad08ea02c413a87d48163026454183c500d6149c1d9869f0a0102b620482c48083026c07a803101b2034c39a81d5002211540418041080614f40ef824d0ad101060018c7b0fa2012401880d901a61cd404d80f519d61e6c14a8b4f0fb2020c4b887d7099618c40ea80b508ea02b45e383e9048207d40d282cf06ce11243118040815b000c63d87d1009200c406c80d30e6a026c07a8ceb0f360a545a787d9010625c43eb84cb03aa11d430d894f06ce1d1c0fa823d0345026e024803101b2034c39a8295000611d463d87d10166047c0f38b4f02fa18643ec8ceb0f3625c43eb82b700cf16bc3ea4049806203640698735052a063463d87d10f820044159804900b2015408587c5169e176c3ec853307162fe42748acf0ab60e7c2e885cf06d6) (q (ReplayFast.packedGroup 6 0x18f432c857301221a6c3c38481008a136c2718aa1008e1e340d28a8508c100e60db892102ea1e0405f877f00a61e6400f879105661e5413986c302ae0214022801f15ce19643c087370f0614cc1a582fd09be1a6c34c85d10b9e2b441f186b70dbe1c0c1b582e500720e820abc273072e18f41a8804501d606240238c2f02ae056c234878c832b1b0c3ca417582e603063cc80538f2a1ad42b980530f0d017e1eb808e803f1e542d7805f0d12052c3cc81d10f02166c3bd8be3001a007c3c881ab0b0d017e2d784cd00be2ae42d58175099603043c584a30ae615bc3c389f70f21052e32f85af029606542d585d712ee184c307859716421aac12384f903b7020c130876e832b052c0ca81c98c1e288a0cac5af0cbe052c0ca86a90bd21a220cac5af09b613d427884f90f1a25342dc81950f1610540e381ff0ae621a43c341c788021a420a5c5730f0e16bc0a580530ef9052e2d784a309961e2c02f85ab038e1e340a587810cbe0b4c0bac0370ef5052e0078a670ef503b633586331975017e26281da80a7281c02f879700a6011407687810002003416f897880bf014c02f832d026d017e029805f026f28c43bf405f8c8201142998293176217342ae81cb0591014e320804502ea1e5c02981c90cd61dfc6008641008a014c0e486670cd22534200864b02ea1e5c33c86770b46003409b84a30a4a1abc2e68a21071612fc02f405382ea1e5c19683230efe1e0432986770b320b7c3bd85c308160cd433c86770946168c006815d0b9a1a9c0dd814b0a56024402941c98d561d8c2e6818b0f1905d6076878103be05d40e441df8cbe01142cc85bb0b5616e4006894d180e1314575877a83170e2c51041758c662422076c65f008a1904191885f0316134c2e680ed129a13ec54a878d10f20e2c510879081db16e40ca800f0ef603043c580ed0cbe2fdc31789fd0f2103b642f818b008a136c27a84f109f21e344a68263080203b43c885b50bfe05d40ef40ed87160c8c29981df05a2076407641df8b9a2da20edc4cd129905ce16f877b03b61e5c12f817305b2251c3be8841134d076e3268a2f03a305cc347833f03a2003417882d90ef61df400c81bb05162d2415680dd01aa21040ea879504d207d42b9805b00ea01cc19c82c71746191c08041d183a21e5c4b88c4483a3076c55c81d10b721e520e8c1730996074434441dd8b5e2c320edc795024e05ca0e8c5af0f29070e31c82a9061a0aaa0cdcabf0019000e171877b05b2000c3dd41958c62133c0dc4191802a002c0098360831f0b8c3c8418d8a7a0d920bcc2e30f1905de16c87be82eb181c434415385060c2c4db41518c8e117a0a6c25b001905161c58b391435050e27c8194827709b4006413789f21a840ae41258b861ab208bc5ab18a1044626788128213090435540e981d22fac1f240e78ea60094067c13d0f320b843ec40bf804a0c5c21f82a10d861e5404fc2e10fa902263eb80890f79027620d860d091621a2045c5330db214cc2a5838b010e2ee41c585330ab608e40d38001071614cc01f855b0a8e0e744df85a50dae050c1fe407f8d921984331835b119101be299803f00c21ea2036c46b11bd017e3c5846b0f1900f62ce85a50c410006084835706d605dc02f825304aa0b64000803d00da0eac0cd839901cd01b6299803f07c61bdc26e87230d6e16744e281a703a22ee42ae85cf06e900f6299803f07c61bdc1b583570a12142c25483990d6e05142ce81a7138900060bb800109522c02000c06f05c60b7c16c805f04a605dc084836f06d60db41ab8533007a156c2ae838b0732143428584b9029a00042ce89c5034a0844057806c8003188424d86f50dda074400081a7019e086201ec06f00be094c0bb810906d60d5c0a8803d07160e6428584e7029a1d2417182df05b216742bf8581138a0bbc0d2806d80fe0044045403d82120d5c1b5805f04a6054403782e305be0b640bb836f0a66150c567809d0b3a27140d3806d024a00f204ec6210dea1c9c0a285d3031a2b9c5da807700fe00443cb877b0efe2104519408b99921dea03fc0bf0fe901be1a0805e80db069c10a81d1007a04ec37a809f0142070c310405f82ee0424299803f0686045c02f8acf177215741cc839b0322142c04581530d2a05d202fc53302ee0d0c08b82d902120dbc1b58357007e02740d28545034e074437b86fd07a201b41f1805f011605e4110839b125a1552036c2fd05c60b7c03682ff00de01fc08880bf8efa02fc3ed409d8a6605dc1a1811705b204241b58357007e27142ce809d0c421bd43938137031e087402f86b70dc6054c38c850b0732156a0cdc1db0a1906460bc83ab0a6600fc0ee86f703362fa434a8693060a142428584870732183456781910289066e29984e1033614242858489090e0e643068191159d077639486cf0ba505e60bc83f903b71214285419b82a60c0c2858399028905d626e8bca82a3083c2a185a312e2129c672874880df0b641c5855b047200fc0a2803d0df61074037814388b60544434410982ee042209fc4330832105c3744117847632ca084c5330a8e04242d2859d0a96085c0d3803f06860b6408b86f50e4e027409b855d0e321b8c34a8174826f08dc0e841178a66151c08485a50b3a188404ec4a9013901fe663807f0fe90446088807f0ef504461988c888213) (ReplayFast.packedGroup 6 0x91c0ed426d8b5616bc27c85110d21099e2d7865f002e067c354860f04da099c134426d8cbe2c345ef81b884d313142668c0e84cf197c2d785ab0e2d09962d785b9099a17fc06f8a3702120d3a087c7bf021e20aa0bbc1770f750136257859f0b46297c4ef8677098206b4300804d0a8d041e08384bc849302d425a8a16827f06ac01282d7054a1814645868107d61fd2066c543019e10b405480cd1032150c21680a912a503361b68543085a02a43a5881503562cb45ee877713f6152c2ce85a5019a09243008537027e121436a869717d61c2211ec23d0105097e0eb835284b714bc5f08022827b15cc00740cf819e04f416b87d884b3011400742558ade003a067c7f7027a1f64067802517c9046e18881210236015414c423b8d7e08ec0cc425381b600640b6425195f61b22126c0db05c6210206bc0d700a204820aec40102b9090e3198ca88483185c4b341fd828618cc342862503f908ee179818704ed08e639b8743004a1d2a050c0a10dc908b600a822c846f18bc2df84cd12ed08ce2628ac2845f1f74171877c845b004c00582e30f0908ae06d8840828b14cc0a240ed831e2092006c0ed0019083e1078cf284532394006415d82ba0032113c2f7001904c6098800c844725f40064221841e0c6a0c9c193001908761078cf08437083c671421999d6003210bc8c700190856668800c842332fc006420b954a0032104c5b70019081e1ee800c840323ec00641fd96da00320fdcb35001907c65a4800c83db2f8c00640b7816e00320f4c93700190196032800c83cf0964006406b841e01aa0f0c20f0b91077e10785c683af099400641d3841e082a0dec22b001906ee116800c836b08a400641b1845e00320abc5ad0019050e2dd800c813f06f4006404f83620032014c269001900660dd800c802f18fc366400f80321e540078017005220a42ba829a805307c400cc0190052218200cc0190faa050c459800f051a013c444863901b62d2415681df0eae00340d288a70e8229544f1404f80321f540a188b3002e12fc37381d28053129400bc0290f2a005c3ea801985be0b5c41480250fe5005e0148795028622cc0ab8639111212fc00c87f305b220a400b804f0dfe22d2027c0290f2a050c45980190fe60b64414801702ae18e444487df00bd00660148795028622cc0ab8639111212fc31b88a7001e0a340128829003222d452d8b4f013e0d9c06b804f0ece295400641578052079a04fc0290f2a003c336832d0c821b4200bc00f051a166419f8a1114aa003449a820715e2260c00b402982ae229c04f88b3020a003c17082e305b61f5441487f30052069466281bb120a00344448a5513c61a02014c317051a275415381b50c1e184430a863901c226245e389dd0052155c5074157801e0b842c187d4813f003c1718829017e0a6a007c1570fe6003c04f81e9004a1ce20e9c567114d055e00782d7013f1f5431c81d2801f003c0eb87d4801f003c2b381570f2a222404f81e9114e0784430800f09490786061836d01c610ec2cc84a3097e22cc247868882af222440781430401027e04f880f146222cc0a182db0f29003e407809f001e22d432c888905b61e540eb87d503f6050e31981e0801f07a402f800f0c4a187c30b809f03d2203c51888b30eea1ae4575856502ad003e44481e9101e050c0eb87d503da1a3c4f586b90c6628440078b6d19e6055a0ebc2d7013d050e02f81e8813f082444481e90fe600943ca81fd013e0b843ea88a7018608440e582150646075c459896b0886050a10ac533101e07a4012879505c21f5406188b50cb207ec1f881a50fd612d40b88aa10aba157c38a85090b9e1c32108c80f111207a43f980250f2a0b843ea8b13116a196410883b703f5084640781e9162622d432c8997112a08044d480a70fd60b1c2718b188413203c44481e90fe600943ca809f05c21f542f08201076e029c4d44201964e22ca04fc1e9004a1e54145809e83fb1fcc0f480250f2a21ec04f414386462e940a1858e83f7235c45941ed946222ca0f4c829101e0b7c3ea81ed116607a431c8b27111107a616f81e90fa907c6171879483a7251c0e941ed85be1f5431981e985c6079e3ca81e190da07820f2c6290bc507864a3893b002d077e0e08a2c83a7241461c8cc5054d074629f81d30412068a0bdc07d02f61d320dbc227001906861af844e832b00443ee4175830a05ce3d7800c82b7080c3e5411389862b0a062c17300a605d40ca81a10efe1244029815b018a044c3cc819f0f29068624b8493077e014c319828d152223fc17d83190342082c0ca87e50f2905d60ca8aea82e70654029863317ee253434285ab0f29031631980530d0a2bac2488493092e1e540b9877f018a32843cc4173851a23fc2c982fa82b718cc02985b30d09014e30c805282af2bac5fb84d080bf110c02f412b88060012089c795018b0b9c34780050d86007c139835302260d2a042cbff120a210438d82a680a71e5400286610d86014c3c5882d0b362a343bd405380a60034332877f000a1df4141865f0f320c2c55c83c3018a1e44325801f0e6e1e0c25a82ed02a607ec095812903fa1ba41b980c90875014e3328ab90cc21e542e086c304da23945f1403982e61e02002c7950ade1e440ba87810d8600e43c5801f017e09cc3bf84b5000a1d4c1a5879905fa)))) (q (q (ReplayFast.packedGroup 6 0x191c07e84f708c501fe1458cd5033a0b2a032c48f00fd013e039813100ca027c0d8400385be000a026c255001e01140078885009e04cc0678835027e0004026888b0d6a15b209fc00f0266033c35d856c809f2214171878b04b2003c09980cf027e097401485330022013c3ad8051013e07d42b981cb131a215a027c641009e0a540ea899d176604c209fc00f0266033c19f82d90fd219b440282470d6a1aec518888a826704cc09f4145801a003a09fc2e3067e091c347813f029214b209fc33f048e1a3444541338ce60cfc123868f0d960b8c0a441278d76033a091c4f5019d03c63128a2a808309cc35f8040819b075c0db40bb8b3a1612024c0f10e55005e0f481d713ca06da006c049002e198c2d784c5019a049c2b9812308fa003405d82f30d121a1c120849d0bea1492006c1270ae60124091847d019a00342d780730816061c12d40bb8246049c00680cf0092007c2b980170cc616bc26280cd15d607b43e7848305c202ea091c5af0ae6005c2628049084e198c27784a1003e2bac0228047178604cc0914049819a06140668017098a16bc344835304c617e4024413384760332064c0cb027d02ee3e0873f0fa2056c3de87cd0f8a196420a836d086e032405d883b0db60dc425e859d0aa90426144828700421b52066c5af002e198c15b85af002e13143e7800d019e042404a80a90199049e00b8663024d049617087be819b1efc40f80cd0335048e3238469177a03f409941098b5e005c262807f8cc62baa00bc56f002d01de0d6854c802f15cc00680cf002e16bc03b835b08a632da03bc00d019e16bc1da85ab0cc201fc04a80770152206408480370f7d04261b685af01961a24251843a80ef207c10187cb05ba01da070c31108e21d3204ac0a91049005e00b82730b5e16ac3448353026a147c2ec405f8a6a16742a44017802e0e542d78273002e010400f85af0ae61be4344856f0946132c0fc8c33018627da020c18506a5005e02285b90016004c00b8ac9028616644e281a503562b1431982a9054e18940cb80e0802f06142d785f706a5003602f865f0b5e003400b8251012a133411b8401146e037c0208265021213d42e681ff062215cc076826d0a661a3c091874b103e1ea4410412396d205e204ac0950cbe005c128800d03b616bc56180150016004c116883106be0d8409184db09ea13e460781250372183c0a286f9143601120a2c40702122d72092c04503b602540068ac3045a004c00a800b06be0d8409184f90a2216bc32f8017024a04245ae86f904a220c427a8145181d04262ee81090bfd04960918511002e13e42d786a30d21048e0ed80950cbe005c1288ac30b5e067c02081230c8218fc56d8269024a052e2b986f8824b16bc41882d3158a07f42b781248247197c2d781db012a2b0c116800d0d52177418885ef0045010600b800d0cbe16bc0204095802e003432f85af09e21314020c529012a0ad40dc4017801a076c32f85af0b7201041198ac309e2005a020c5b9001a076c32f85af05be0b6400186330082005400580130c91010627884c5002f14a404a81c9055d00360ed865f0b5e003427a84f10a1e2c3400b85b902862c2c607822d08f211d437c87c3024a011200bc00d0a1e16bc344400d83b6197c2d7819f001a100420584070a2e2c34020801708e2101409181c90d5217342f585dd0372020c30a815f0942303c0c58c32824b099c61941238cbe1ab4357860f0bd625da020c6410249005e2d7865f001a145c29181230b9a005c02041238b5e197c0068517161a067c20380470802076c0918825158620642998b6909762082091c65f0b5e067c0068407008e145c20081db045a12ec00685af0cbe145c2918041829e17d4128400d83b6197c2d7800d02461ab4357861d0b9a17740e0814b0106010428d831102aa28dc250822c8083197c2d7819f03b614ac02084cd04d208b423c840516d215bc2998c328297197c00685af0d5a1abc0e0864103b6052c2958041099a002c56d822d05a609d45358ac500d607f20a5c65f001a16bc35686af0c1e146c0a541c18c1e16bc0ed8233029717a44bb400d8cbe16bc0ed81c1001a08cc295818302960adc40f414b8296071c19682db045d071e216814b0cbe16bc0cf81db046601cc46c82e10f7e18cc4bb8b0b14d211bc2138047192e3372006c1c100ea197c2d7819f03b6071c171801f08f211c40c184050a5601042668269001a23643208145828a15bc619400d8026005432f832d15b60b4c562828d001a074c62d41c78b5e197c0e341c18cbe16bc0e081c7856e091a0e0c65f0b5e067c0ed842d03ba0b8c00f847908e210140e384a3098a133413480150016004c53383650e6a18cc0378c3315fe07041c041c78cbe16bc0cf81dd05c6007c23c84050b862c3429582af0b8a1a942ff81c70286099c13bc2d90fdd07762e1865f0b5e067c0ed87dd03ba2094119852b055e171435285ff0b320b6c00f8479140a2062119c4c5099a2b0a0eec1db0cbe16bc0ee82370465076e32f85af0bae16ac0ed871684db238c40c426786da022a123c56d103d076e2d585d70b5e13e434884f90b56197c2d78511081606e404186130c1e33ba0e3c5af0cbe005c2b9885904ce13c427c85af0cbe005c0ed8c0f0b72071a0edc5af0cbe13e42d5826d0372184c30785970d56) (q (ReplayFast.packedGroup 6 0xbc2015c1bb036a00ac034411789d613a432e84dd0b420f2408f40e9828e03a208ac1ff035a0952071c0e31165044e238824717b5038e06d888b016a21343b985730ade218c454810706da12b44fd8437083201dc071406387ee018a087c639128e3102059c0b30005035e0008044816702a40598639128e24141268bb704ad02ce0548639067e331c08c80b301ae036c1f6801108ea218c3778c2f025d03fe4a3824c81af331c23b80b3867e1f1c08c40ad800e008c2ff849104ba074a04cc9f9112d004e0098191024606c422f846908e209440b1810f03fe03fa030c1230362033a021c123036201b2017c28b148900563cb88a910c6030c071400b898611d406d86390016005400983630341001e2f480b3005e02c400683df000e0104089402f800e02cc006802f0d7e0184093402f801a0f7c003802f008605a40ba4043801a0f7c00380b300860184128849103ed01861ef8599094605f403040438bee00341ef8007008a02cc2cc84a30ade010c0f0824b03c605f400a806109221254067860f0445010e021802f000e02cc1ef8599094600342fa856f03c200640fa817d00c207dc24884950046033c08a80fc808700bc00380b307be1664251800d0a26061418885f70ae615bc0f0801902fa018426b8251092a092c06781f50c3e183c5c6402f800e02cc1ef800d01ea1afc01781350ade045c0f0824b040100be006816902e5001e02280b307be00341df858b02ae1624003802f016203d4139806b09ae18e406b851b0a2e02b42358445087a20041de8291055a18b40f980430132036206bc0b3005e03d413986bf016215cc003858d0b12055c1ef818b00d60ef414781b3034607442fa81ef01de04d404c802302ce020a017c3df077e16a42b9802f000e0e0c00680d709ae087e06d86390eae05bc5b9411990a220aa017c0b3008200ba06cc2370466020a030c061029100be0bb8009800628ea003c573077e011405983df001a011c00480f5000e00bc06bc47509ad00be06b80f4800f03d402880070a26146c26b80d917aa11545bd85630261002602285f70be6162c1df80b307be1664251800d0012144c0c284d7016218e406e81bf055a187c08c80ce801300240598351045a078c1278051005e07d40b1821e849f002405981e30b32128c00680b1037e1c3c0418119046d08b605985990946003403e8233049600bc08cc6ff02071e5c16d87f4805f001c02881f5005e048408c8471020503d6099842b0f01035e02880d70242036407a420b8fea0b5c3eb417d898605f4388411381ea000c08941f795b605f616c8ac281670034059820d02fa1664251867c82fb331c41541698ade0782087c22d158502ce0b4810f016600941ef800d09861f1c001882b00b22b0c08d85a902ae07dc1174169821e02cc01284a3029200440128599001a01841178168821f00941ef859909460034287851908ea11e40a480450076043c030c0610dfe20aa087c599035a15bc2f480cf140a06e40db8c32816701142b9803b02fa02cc28c8475004a052402285990ade17a41288a05012903d6001810e816705f407a80b30622020c20585f3004502ce07a80b301ca0114008857300760e2c012820b0986295c0a4420b83b203d4130802507be003426b87c70bd2000c127858d158505f607a8045002215cc01d838b09b6143c1f980b3816630420b4ca17016a046a07ac0f502fa0f7c00682650a1e11d4105816884cb03d4163817d03de2e5a105c49709ad07a60d681ff04b5045e2b9856f03c2082447381e881a718c45b340b78c622b1c26784c71606045c34240638b4a12dc031836b079d016618682b301b6065406c8c5f0f7e2c5c0ea80d300b2082c40c82cd0bb606b461780b7021720a4006882a81a7259462f81d501b22c5c159819508aa034c18683970722042c1338403040a06341c981a3008a23bc2c882648217317c0ea80d9162e0c340d68963021628944144267856606546178829001a15bc41581f792e2209205bcc5f03aa036458b830d016e1fe4329827d04160b1c16682fd0c3607dc0d1420b81ea042c10c405983aa11dc02c820b03ea03d45cb85c5058d0596232816504cd09b611f80ce835f183c30b83e9045e020a096c6390f7e04b4329864d0ff20bc43df860f0c2e0b5c09887dd0392081443882c8825b18e43df82a3095e20543a58a2f0cf219dc41484a30982126c36f82f105c211d4098812d0f6601140d786c4825b0d9c1b785450896251409642698d1e0cf2021c68f0085099e34784fe80f31a3c03c42658d1e179212ec68f0a01033e35480ce84b71ab406742558d56033a128c6af019d091e27c80ce8483110c067423f8bbe033a11bc327019d08ce19280ce845f0ccc0674229866a033a113c4fb019d085618e80ce83ff0c8c06741f98bba033a0eec5d7019d076e0ff80ce83a71a9c06741c9865a033a0e3c6bd019d070635a80ce837319a406741b78cce033a0d8c63f019d06b632080ce833f19ac067419d8cbe033a0cdc3b50451065e30e8cf48177196c05d409b862e026a0c5c425067505e631882148263000c09840cd80320332088c6310221057e2e2822680cb131403241558c7208fa03dc0dd00f5053e323826e82670b8c0994149809a207a09fc625038504ce16d87dc82631efc16b819481fb183c30f82ac813f) (ReplayFast.packedGroup 6 0x1fd440880710506080c48980db1002018444b80510b3a0e2c299809d131a288401e81cf19090146011803b0ee62134038891300a1018600581b108da05541dc8227043e0f6426a4051804614cc4e281a51336151c3d2836700a2087c0fa846d03962ee444b4049806a000450a8049009f013c1a582d5069900d6000800b004600d4030807380761f5a030c02505ae00ec3fa403580022854011813d0016003c01a80610e7e1f0403880b70f950186011800b000204f4007803513fe0b5c0ce8a15004a1fa431880610b321a12030cc07004500d63e282d70069013e11b807f01b10126000800b142a0674319803715d62ffc1ef886d009224141de81de8003002c0008023009e00ec415800f000206740e0807300c20522039c001027a206440a874b009e002c0118071896a041a000c13d0016013c011800f0002035c4714001827a002c0118001009d015e431803b8b460912000c045000200ec4684035806a1f8a027c057009e003c08f8002809f015c0058023001e047c3df82f1001e050c57a819d00e21f740ca81ad08aa01cc0a48631009d01ce022874b0f522992038caf5001e050c08f87bf126a06741598071029218c40bc80930d06133c57681dd0ae617fc207807311b2095412881b109f901c60658cb1126101be23f8b4280af015c171805700de1e5c03882d90fea094c001407180de015c00580230292000c00c800f0ae632ac431406f80ae002c011806f000618e40f882d9026e18e40f8801901b605b45a68a2e80df003c0a4800300de29742b9803511a101be00c84b3012d015e00580231056015c04a806f0c72085c099406f824a015e3c0806f0292006c41587bf001e12e400481190cf2194c3fc81c900ae2992037c82b0966003c0378019014d01be41587bf019625aa030c6310d0a034c585404997ee1a140248686809f1a0c57681dd04aa033c1148312805f1e5c44580c3109a1dcc0118863002a01dc566400b805e002c0cc800e805f002c06c82410095004e26480de801700bc1718013005e002c027877d00c21dec31c80ff134d018616f802e801700bc005800280af0a4c03882048017004c23a863901b61d5c5d4844d0242002c18885210a2606dc11f890f019d013e16c802e802705140094033809e1cd2009c02f00ae008c0a4801305c6007c019806e80af004c0a4805700c2115400881b108e2048c4f9807d0dde038c153406180ae1154008802f00c2008a02bc023005e015c379889706da022c12c407d8fea0b5c0bb4057805e008c030803300ad0186007857311a200ce1b68b7e802700bc0a482e30046004c00f800f000600642b988e3097e025a009c023005e00cc04f806108e2048c0078573002601f40fc81db0106011c089409f806611540088149001e15cc25f86e711a101f60c1878e80df003c2b988e2806700cc0a44057801e15cc01ac03b008900ce0198897001e15cc431806f008900ce25f8003003206a2017c02f006a00cc3df80438516070a019c03305e100d607a8033805e11d401981ad00b2046c03a807d03b208bc0d780f107d200d45d480570242144c290825a8067254c3ee802f08ea0b5c3df818b005e2b5c068402f8292042c01788150e96008c25f810712c900be0858095006618e400c80d101ea01ec0b68139015a035409f804308d6027c017874f031a0e8c10c40d18c7211d406d899b0f8e03f43ab82ad175211343128bd50242002c09180e10a4209b2056c07b02da06b44d680d50e9d00ce3df8cad0f7e025423a8009035a016408d807500fa079c0ec822f035e0b2401a8033162d025641480230292025400c84bf014f15cc40c809786da1e2204ac74b0f7e0464414857310321ea40224061824e003a005c4c90015004e04a8471024606c403086230372118c103801301ee057204ac1b703ba018200fc01f0f2d01c60d682930392058c16480e5039607aa019c033089d008e03888250046000a049c66315e501c603887ef00460b5c3e8407180461f4417080250f21008e01188a900e20034453408f8cca090c1108c4e80ff098c469407180e2008c454829d162a24f415480b502ae034406a80a70f22221425a8a1711220b6c3f78647143101c61458291051e1fbc39582db10da1e42026c0ad0a5d008e038804d004620944da81c7114d01c60118825009a1afc453404d809a26d40268023104a01c41a5834d012628c4405828d033e1f8411e82ea80e3008c41282151462202a02ac1ff035a01fa026c023104a023c3398023104a012c06c827f110a18e4482894702ae22f4395404b830e1362024c20f09a1008e0978141009a008c45484bf043609dc19f814101da0a3404a81ad0392058c0088205059203940e581eb122e2172011c2770c660cfc0a0809501da0a2c0d68bd900920504026833f01da004420a8455051618cc5ec8095035a0674114822f010601540b3800d15fa0c440258a8902ae1cac156896303aa043407281f507de09c404b8071004607940e985e682cf0504026833f01da0a2c3198095045e08a4041805500221154453857308f6321c0ab8249055901261658ba3009105060a0818e82c706b40e482ca8283050413b4157837e06cc395412f803204bc31c833f04ee0fb406d80ec828f18e40f8412f825e013400c829e825f22a405988a7023f07040fe41198262))) (q (q (ReplayFast.packedGroup 6 0xac23a8455026218e43218155043e00f45bd85130ed9004600785730056002c1298017001e0034001802300221ecc23a881900b2046c11881d9008a0004011874b102a11d4326838b17f2156c0cb85cf022e021c1b3812d089d00ae00b80f5002e002c0178ce9005500be01a80008057000c3df4017801e01040078573001e002c01580170ef6002c00b820d1785005e35f86390412006411d81fb0096088c06e80d50fda239c1de8069002d00ae007829d041a02c2006c00f000202cc0858041041a00340814027821e082200ec055001e00040058027111605240a181ed03261b0c02284a3004215cc0238481005e00ac440801d11ee1fa40b5814c805729bc015402f8c2a2d82015c16508bd008609d8020804f00040548027001e002c0118935005e00ac018803917821e5a01cc02306da002c0f686c3094607f421d80c30ef500ae0058023005600843eb89bd041100be0058935001e00bc018846700161b0c0fe8cbc8063002c41587bf042203d2017c02b08ce00860a180208057327c4154027804627fc16b80010152003c01382e114b9009e5328025060d00860f686c307d6066c100825f030209ac015401397fe1fa44828be7117a1d7a005c0230016168c4e080008017003c0228027001a0004059810b0016008448980390ae600ec13981050046011c16d87f500f6004c017817f026a061c0ec895900b604040fa818b034a146c0188ba0805f002c03d80270d7e09cc006800106a218f4190831f08160134017825d0a561324222806b171605b2017c001077e087403c8690802704e403d828b0d7e0034235864700da1c4c0c584ef030e1bbc3d2801303aa019c5884021808a009c00080b30216002c139803b0186003411d8811109a1dcc011802f0fea0a2c2b98863004200fc3898098807f008c1b6807501de0bf401185330a8e24ac2d2859d034e084c0b080ae805f008c299842d00021964082800d0506029430684170ae600ba01ec0db0eae2ea201dc001004e02cc0858041003d009e0078055004d00e610186c31115009e013800b007600e402282db02e2244c00080230a6600fc055803d109a222c3fa804310222b9c2b9805110c500f60008171004602ac299803f04e6041414e86c317fe15cc01e89a715a6056c1c6834b00f603545af81a505fa1c741aa8ae700be2b5403180568087043c3b5403d84e61b0c01e4039801600ec00080b3029200e402187dc80730b6c013c00b0076244c00088370072013c3cb8053004a036c3fa84a50eae00740138896809f2ffc042886d120a08ac15c804f06be0a9c00e844f08da31b2029c0010f2e009406d87f50eae007444b815508da113c5d483d9023a135407984910ac615cc0238b7a80730004059800b0076244c63c80388077011401d802305b605c425a80c3142e27f4082842d15b2142420984db0ae61f8c240804702a2216201dc023007601bc005802300e21e5c02980c50c661b0c02286850c3e18d2038c00b004601cc436863317fe24ec3838355077a0eec1d88071029501ce3b9884d00e2119a037c001085a02a401188150e9601c4532403d86a60d2c047815904d201d40c4400b8002008c01e800b0faa0034051400b804600044b8800b007a0b8400f400b801600f400080b302160186020800e807b00f402ac9b5000100f601e87d50f821cfc000802301661f5c3df80450a6601543bd80b102e202fc02e8ae7015632f45e08051985e018c028805780021964011849b0cfe04243068235083e028435b8129189901560828023007a000405987bf0faa011429987c10e7e009404487bb06160a0c2b987c500c6054c2d386d90b0203ea028c5cf017500f600580230356000405982e105ae003c11c803d05e202c4024878300a604ac05f80050d86271402e860f0c8e16642d2859d0cb21a0c3c684a309c630bc074403d808a00f401280230356000401e892b06ae0d9c4e285a50a66017c05982d705c208e410586c307d609cc02e8c8b0cb2266467f80c9016a031c05c8413006e03ec41f863105fa11445308350807b00040598131001201146178a64806b0b8401c400b800225c40114001806a002c000803d001d013e01b89b918dd00f60e38054801700f401a80010016008c0eb800f038e28bc329805d042a0d2a01ec035009e0144000803d00ab00640eb820106a6085406c815f011a0244066858d002d014601a811f001d013e02880550fae0b84000805100aa00f43cb804f001d015601a8001142a067431880d301f10146005802300a2222c3eb80cb12620db4379405180a2000407380b080a300d40008a1504be08040c080d8807b071c459402788da05bc5d4817b024208940138750806f00943f4403584b2008c01b803d006a0004005800f00a200ec02b80550fe9015e01d81c7035a07fc5d1857310c62f04101807b0f4a062c49f847e80ab0b6c028c03b0f2d00de000803d0046003c50a819d006e01542cc8bff04e60d4c1a580d9046602440f1870a807b00d40058023007a01cc258804985c21e5a01ec00f0016000401a803d0ef6067450a8273178607fc08a81e906a2077402487cb0c6204440758ac50922089c2b9806e809300d4011800b007a1dec5e08cbc807b0b8406086b0806b003c00080250046012401a813d008e002c0e3879304e6015c01d8773109a) (ReplayFast.packedGroup 4 0x1e00980070f7e002c00c821110550066001800b1462051c3fc40078016004c0038ce9003d001e00580130032001c3bd40198026008c000800302e2002c67487d7097228c437f88f700ba026c2cc87cd05260c5c0ea8713029e00ca009c01100160074058801300321942013c01d003f003c36180b6803b004400580171116009c3eb4019920a18e4666822305520a9c11580dd05b626e200bc0550005005660e8194800b00140c98794802310b4006c01d000700440068003002a1f2c17082d7006e1e2a00ac0110006003410186bf1111004600884bf002e0034000800b0dfe166400786bf00310046005800d002e008c008801f018600544fb813d10c6123c03281c50031005609e8014803300640eb820102be0d4a00ac4a30022007c061800d0016005c0118029159a003c0a281a50d7e0054100859902be05ca014c863091e02f200bc0171186000200bc011003e0b840a287d680230184006c001000602a40a488c30215001e31c8081044608aa001c00f0ae6004401584750016003c014800d000618e406d8019043e00f43ab844d005a07d400381bd07820112006c00f008a008c0008017103200443ee874b005611d4006864d0a66011c017882107162ee42ad81cd0b9e00c43df818b0c72036c01e8bd4806309ec375402f802e)) (q (ReplayFast.packedGroup 2 0x3400280030002001c1598009002a306c004c007004a0012003c007053a0024003800500160b5c00b87f50042003a003c005000e1efc005801a800f0014005801b004d00160038001002200d4009800b05c20012009c001000626d40244011951a001e008800b0026001c3e582110022001c0018c6b0001) (ReplayFast.packedGroup 0 0x3c2b78005000600044da80b2800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313460 : (runProg 6 (evenMask 217) (s2313460,get4 s2313460 0) p2313460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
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
  intro h14 h28 h30 h44 h56 h58 h59 h60 h64 h84 h92 h94 h116
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2313460 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1050,Z2051,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z332 71),Z4132,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1245 57),(R Z2275 u124 124),Z3198⟩,⟨Z541,Z1557,Z2434,Z3550⟩,⟨Z801,Z1760,(R u37 Z2716 37),Z3945⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4071,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R Z1100 u30 30) u150 150),(R u121 Z2093 121),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z396 1),Z4151,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1296,Z2325,Z3251⟩,⟨(R Z598 u92 92),Z1585,Z2477,Z3756⟩,⟨(R u65 Z856 65),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2770,Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4091,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),Z2150,(R u121 Z3038 121)⟩,⟨(R u14 Z452 14),Z1384,(R u14 Z2349 14),Z3304⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),(R u28 Z1611 28),Z2537,Z3904⟩,⟨(R u84 Z905 84),(R u101 (R Z1904 u69 69) 101),Z2799,Z4020⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z4110 u56 56),(R u14 Z264 14),(R u14 Z264 14)⟩,(R u84 Z1215 84),Z2218,(R u121 Z3136 121)⟩,⟨(R Z488 u78 78),(R u60 (R u28 Z1410 28) 60),Z2386,Z3382⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3923⟩,⟨Z961,(R u101 Z1940 101),Z2853,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1062,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z343 7),(R Z4136 u56 56),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1254 57),(R u37 Z2284 37),(R Z3208 u94 94)⟩,⟨Z573,Z1563,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨(R Z806 u78 78),Z1765,(R u101 Z2732 101),Z3950⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4075 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1124 u94 94),(R u121 Z2106 121),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z418 65),Z4156,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1336 u92 92) u94 94),(R u14 Z2333 14),Z3258⟩,⟨(R u14 Z605 14),Z1590,Z2484,Z3821⟩,⟨Z873,Z1866,Z2780,Z4007⟩⟩,⟨⟨⟨Z141,(R Z4095 u56 56),Z141,Z141⟩,(R u71 Z1171 71),Z2164,(R Z3050 u124 124)⟩,⟨(R u14 Z458 14),(R Z1389 u92 92),Z2366,(R Z3311 u124 124)⟩,⟨(R u7 Z714 7),(R (R Z1653 u92 92) u94 94),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3908⟩,⟨Z910,(R u37 Z1910 37),Z2804,Z4024⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4115,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u84 Z1221 84),Z2222,(R u121 Z3143 121)⟩,⟨Z509,(R (R Z1468 u30 30) u157 157),Z2394,Z3388⟩,⟨Z754,Z1723,(R u116 (R u84 Z2680 84) 116),Z3927⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u37 (R u7 Z1973 7) 37),(R u116 Z2886 116),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1077,Z2061,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1271 121),(R u101 Z2304 101),Z3225⟩,⟨Z579,Z1571,Z2463,Z3665⟩,⟨(R u1 Z825 1),Z1813,(R u101 Z2742 101),Z3954⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4080,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,Z2135,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z431 65),Z4161,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1340 u92 92) u94 94),Z2340,Z3262⟩,⟨Z644,Z1595,Z2488,Z3854⟩,⟨(R u84 Z891 84),(R u101 Z1890 101),Z2788,Z4011⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4101,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1182,Z2168,(R u57 Z3111 57)⟩,⟨Z469,Z1393,(R Z2377 u78 78),Z3319⟩,⟨(R u7 Z723 7),(R Z1657 u92 92),(R u116 Z2570 116),Z3913⟩,⟨(R Z938 u20 20),(R u101 Z1932 101),Z2824,Z4028⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4121,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1225 84),Z2256,Z3155⟩,⟨Z522,(R (R Z1472 u30 30) u157 157),Z2411,Z3427⟩,⟨(R u14 Z771 14),Z1729,(R u116 (R u84 Z2689 84) 116),(R Z3932 u56 56)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u101 (R u71 Z1999 71) 101),(R u116 Z2892 116),Z4045⟩⟩⟩,⟨⟨⟨⟨Z35,Z4067,Z35,Z35⟩,Z1092,(R u57 Z2074 57),(R u121 Z2935 121)⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,(R u121 Z1279 121),(R u101 Z2313 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z593 u92 92),Z1581,Z2473,Z3689⟩,⟨(R u65 Z845 65),Z1819,Z2753,Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4087,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1148 7),(R (R Z2142 u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u14 Z446 14),Z1358,(R u14 Z2345 14),Z3294⟩,⟨(R u14 Z659 14),Z1603,(R u57 Z2499 57),Z3896⟩,⟨Z899,(R u101 Z1896 101),Z2793,Z4016⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4106,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1209 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z481,(R u60 (R u28 Z1401 28) 60),(R Z2381 u78 78),Z3324⟩,⟨(R u71 Z739 71),(R u37 (R u1 Z1672 1) 37),Z2606,Z3919⟩,⟨(R u84 Z948 84),(R u101 Z1936 101),Z2836,Z4033⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4125 u56 56),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1235,Z2267,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z529,(R Z1497 u94 94),Z2418,Z3503⟩,⟨Z778,Z1753,(R u37 Z2703 37),Z3941⟩,⟨Z1025,Z2029,Z2901,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4055,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2052,(R u57 Z2924 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4133,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1248 57),Z2276,Z3205⟩,⟨Z545,Z1559,Z2435,Z3583⟩,⟨Z802,Z1761,(R u37 Z2719 37),Z3946⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4072,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1106,(R u121 Z2096 121),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z398 1),Z4152,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1302 28),Z2329,Z3254⟩,⟨Z599,Z1586,Z2479,Z3757⟩,⟨Z859,(R u116 Z1854 116),Z2771,Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2154,(R u121 Z3039 121)⟩,⟨(R u14 Z453 14),Z1385,Z2356,Z3305⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2541,Z3905⟩,⟨(R u84 Z906 84),Z1905,Z2800,Z4021⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4112,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1217,Z2219,(R u121 Z3137 121)⟩,⟨(R Z491 u78 78),(R u60 (R u28 Z1413 28) 60),Z2388,Z3384⟩,⟨(R u71 Z748 71),(R u101 (R u65 Z1703 65) 101),(R u116 Z2630 116),Z3924⟩,⟨Z969,(R u101 Z1941 101),Z2855,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),Z2057,(R u57 Z2928 57)⟩,⟨⟨(R Z360 u136 136),Z4138,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u121 Z1265 121),(R u37 Z2290 37),(R Z3209 u94 94)⟩,⟨Z574,Z1566,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R Z808 u78 78),Z1773,(R u101 Z2734 101),Z3951⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4077,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1125,Z2112,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z421 65),Z4157,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1337 u92 92) u94 94),Z2335,Z3259⟩,⟨(R u14 Z609 14),Z1591,Z2485,Z3823⟩,⟨Z882,(R u37 Z1885 37),Z2781,Z4008⟩⟩,⟨⟨⟨Z156,(R Z4096 u56 56),Z156,Z156⟩,(R u71 Z1172 71),Z2165,Z3105⟩,⟨(R u14 Z459 14),(R Z1390 u92 92),Z2367,(R Z3312 u124 124)⟩,⟨(R u7 Z716 7),(R (R Z1654 u92 92) u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3909⟩,⟨Z917,(R u37 Z1911 37),Z2805,Z4025⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4118,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1222,Z2250,(R u121 Z3144 121)⟩,⟨Z512,(R (R Z1469 u30 30) u157 157),Z2401,Z3390⟩,⟨Z758,Z1724,(R u116 (R u84 Z2683 84) 116),Z3928⟩,⟨(R u84 Z1002 84),(R u37 (R u7 Z1974 7) 37),Z2888,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1083,Z2064,(R u121 Z2932 121)⟩,⟨⟨(R u71 Z368 71),Z4142,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3226⟩,⟨Z583,Z1572,Z2465,Z3666⟩,⟨(R u1 Z830 1),Z1814,(R u101 Z2745 101),Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4084,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1132 7),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2979 121)⟩,⟨⟨Z436,(R Z4163 u56 56),Z436,Z436⟩,Z1341,Z2341,Z3263⟩,⟨(R (R Z646 u69 69) u78 78),Z1597,(R u57 Z2490 57),Z3866⟩,⟨(R u84 Z892 84),(R u101 Z1891 101),Z2790,Z4012⟩⟩,⟨⟨⟨Z182,Z4102,Z182,Z182⟩,Z1184,Z2169,(R u57 Z3112 57)⟩,⟨Z470,(R u28 Z1395 28),(R Z2378 u78 78),Z3321⟩,⟨(R u7 Z725 7),(R (R Z1658 u92 92) u94 94),(R u116 Z2583 116),Z3914⟩,⟨(R u84 Z944 84),(R u101 Z1933 101),(R Z2829 u56 56),Z4029⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4122,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1226 84),Z2258,Z3158⟩,⟨Z523,(R Z1494 u94 94),Z2412,Z3445⟩,⟨(R u14 Z772 14),Z1732,(R u116 (R u84 Z2692 84) 116),Z3935⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u101 (R u71 Z2000 71) 101),(R u116 Z2896 116),(R Z4046 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1095,(R u57 Z2076 57),(R u121 Z2936 121)⟩,⟨⟨Z387,Z4147,Z387,Z387⟩,(R u121 Z1280 121),(R u101 Z2316 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z595 u92 92),Z1582,Z2474,Z3696⟩,⟨(R u65 Z847 65),Z1822,Z2758,Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4088,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1149 7),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2998 u124 124)⟩,⟨(R u14 Z447 14),Z1378,Z2346,Z3298⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1604,(R u57 Z2503 57),Z3901⟩,⟨(R u84 Z901 84),(R u101 Z1898 101),Z2794,Z4017⟩⟩,⟨⟨⟨Z189,Z4107,Z189,Z189⟩,Z1210,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3123 57)⟩,⟨Z482,(R u60 (R u28 Z1404 28) 60),Z2382,Z3327⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3920⟩,⟨(R u84 Z950 84),(R u101 Z1937 101),Z2837,Z4034⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4129,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1239 57),(R Z2270 u124 124),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z535,(R Z1498 u94 94),Z2420,Z3505⟩,⟨Z790,Z1755,(R u37 Z2710 37),Z3942⟩,⟨Z1028,(R Z2034 u56 56),(R u116 Z2902 116),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,Z2053,(R u57 Z2925 57)⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,(R u57 Z1251 57),(R u37 Z2278 37),(R Z3206 u94 94)⟩,⟨Z546,Z1560,Z2450,Z3610⟩,⟨Z803,Z1762,(R Z2722 u181 181),Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4073,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1109,(R u121 Z2100 121),(R u121 Z2941 121)⟩,⟨⟨(R Z410 u137 137),Z4153,(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2330,Z3255⟩,⟨(R u14 Z600 14),Z1588,Z2482,Z3816⟩,⟨Z864,(R u116 Z1856 116),Z2772,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2156,(R u121 Z3040 121)⟩,⟨Z456,Z1386,Z2358,Z3306⟩,⟨Z705,Z1641,Z2560,Z3906⟩,⟨Z907,(R u37 Z1906 37),Z2801,Z4022⟩⟩,⟨⟨⟨Z285,Z4113,Z285,Z285⟩,(R u84 Z1219 84),Z2220,(R u121 Z3138 121)⟩,⟨Z493,(R u28 (R Z1415 u20 20) 28),Z2389,Z3385⟩,⟨(R u71 Z749 71),(R u101 (R u65 Z1704 65) 101),Z2646,Z3925⟩,⟨(R u84 Z997 84),(R u37 (R u7 Z1962 7) 37),Z2856,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u69 69),Z2058,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u71 Z362 71),Z4139,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1268 121),(R u37 Z2291 37),(R Z3210 u94 94)⟩,⟨Z576,Z1568,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z811,Z1787,(R u101 Z2736 101),Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1126 u94 94),Z2117,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z422 65),(R Z4158 u56 56),(R u65 Z422 65),(R u65 Z422 65)⟩,(R Z1338 u92 92),(R u14 Z2336 14),Z3260⟩,⟨(R Z625 u5 5),Z1592,Z2486,Z3824⟩,⟨Z883,(R u37 (R Z1888 u5 5) 37),Z2783,Z4009⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4099,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1175 71),Z2166,(R u57 Z3106 57)⟩,⟨Z460,(R Z1391 u92 92),Z2369,(R Z3313 u124 124)⟩,⟨(R u7 Z720 7),(R (R Z1655 u92 92) u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3910⟩,⟨Z932,(R u37 Z1913 37),Z2806,Z4026⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4119,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1223,Z2253,(R u121 Z3149 121)⟩,⟨Z514,(R (R Z1470 u30 30) u157 157),Z2408,Z3415⟩,⟨(R u14 Z762 14),Z1726,(R u116 Z2685 116),Z3929⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u101 (R u71 Z1988 71) 101),(R u116 Z2890 116),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4065,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1088,(R u57 Z2067 57),(R u121 Z2933 121)⟩,⟨⟨(R u71 Z369 71),(R Z4143 u56 56),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1276 121),(R u101 Z2310 101),Z3231⟩,⟨Z587,Z1574,Z2468,Z3668⟩,⟨(R u65 Z840 65),Z1817,(R u101 Z2746 101),(R Z3956 u56 56)⟩⟩,⟨⟨⟨Z87,Z4085,Z87,Z87⟩,(R u7 Z1145 7),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2980 121)⟩,⟨⟨Z440,(R Z4164 u56 56),Z440,Z440⟩,(R u28 Z1347 28),(R u14 Z2342 14),Z3292⟩,⟨(R (R Z647 u69 69) u78 78),Z1598,(R u57 Z2493 57),Z3868⟩,⟨(R u84 Z894 84),(R u101 Z1892 101),Z2791,(R Z4013 u56 56)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4104,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1196,Z2170,(R u57 Z3116 57)⟩,⟨Z476,(R u28 Z1397 28),(R Z2379 u78 78),Z3322⟩,⟨(R u71 Z733 71),Z1659,Z2592,Z3915⟩,⟨(R u84 Z945 84),(R u101 Z1934 101),(R Z2830 u56 56),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4123,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1227 84),Z2262,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z525,(R Z1495 u94 94),Z2414,Z3500⟩,⟨(R u14 Z773 14),Z1734,(R (R u116 Z2694 116) u124 124),Z3936⟩,⟨(R (R u84 Z1017 84) u92 92),Z2011,(R u116 Z2897 116),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4069,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1097 u30 30) u150 150),(R u57 Z2080 57),(R u121 Z2937 121)⟩,⟨⟨(R u1 Z392 1),Z4148,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1288,(R u101 Z2317 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z596 u92 92),Z1583,Z2475,Z3701⟩,⟨(R u65 Z849 65),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2760,Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4089,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1158 71),Z2144,(R u121 Z3036 121)⟩,⟨Z450,Z1379,(R u14 Z2347 14),Z3299⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1605,(R u121 Z2529 121),Z3902⟩,⟨(R u84 Z902 84),(R u101 Z1899 101),Z2795,Z4018⟩⟩,⟨⟨⟨Z247,Z4108,Z247,Z247⟩,Z1212,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨Z486,(R u28 Z1406 28),Z2383,Z3328⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3921⟩,⟨(R u84 Z952 84),(R u101 Z1938 101),Z2841,Z4035⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4130,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1242 57),(R Z2273 u124 124),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z538,Z1553,Z2430,Z3506⟩,⟨Z791,Z1758,(R u37 Z2712 37),Z3943⟩,⟨Z1032,(R Z2035 u56 56),(R u116 Z2903 116),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1058,Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z341 7),Z4135,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),(R u37 Z2281 37),(R Z3207 u94 94)⟩,⟨(R (R Z568 u44 44) u140 140),Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨Z804,Z1763,(R u101 Z2729 101),Z3948⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1123 u94 94),(R u121 Z2102 121),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),(R Z4154 u56 56),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1335 u92 92) u94 94),Z2332,Z3257⟩,⟨(R u14 Z602 14),Z1589,Z2483,Z3820⟩,⟨Z871,(R u116 Z1861 116),(R Z2776 u56 56),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4094,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2161,(R u121 Z3041 121)⟩,⟨(R u14 Z457 14),(R Z1388 u92 92),Z2361,Z3310⟩,⟨(R u7 Z713 7),Z1642,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3907⟩,⟨Z908,(R u37 Z1907 37),Z2802,Z4023⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,(R u84 Z1220 84),Z2221,(R u121 Z3142 121)⟩,⟨Z496,Z1447,Z2392,Z3386⟩,⟨(R u71 Z751 71),Z1712,(R u116 (R u84 Z2677 84) 116),Z3926⟩,⟨(R u84 Z999 84),(R u37 (R u7 Z1971 7) 37),Z2858,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4061 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z2059,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z364 71),Z4140,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1270 121),(R Z2299 u173 173),Z3211⟩,⟨Z577,Z1569,Z2462,Z3663⟩,⟨(R u1 Z823 1),Z1788,(R u101 Z2740 101),Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4079,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1128 u94 94),Z2126,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z424 65),Z4160,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1339 u94 94),(R u14 Z2339 14),Z3261⟩,⟨Z637,Z1594,Z2487,Z3825⟩,⟨Z884,(R u101 Z1889 101),Z2784,Z4010⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4100,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1177,Z2167,(R u57 Z3110 57)⟩,⟨Z464,(R Z1392 u92 92),Z2372,(R Z3315 u124 124)⟩,⟨(R u7 Z722 7),(R Z1656 u94 94),(R u116 Z2568 116),Z3912⟩,⟨Z935,(R Z1931 u166 166),Z2817,Z4027⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4120,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1224,Z2254,(R u121 Z3150 121)⟩,⟨Z520,(R (R Z1471 u30 30) u157 157),Z2409,Z3424⟩,⟨Z768,Z1728,(R u116 (R u84 Z2686 84) 116),Z3930⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u101 (R u71 Z1997 71) 101),(R u116 Z2891 116),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4066,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1089,(R u57 Z2070 57),(R u121 Z2934 121)⟩,⟨⟨(R u71 Z370 71),Z4145,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1277 121),(R u101 Z2311 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z590,Z1580,Z2472,Z3670⟩,⟨(R u65 Z843 65),Z1818,Z2748,Z3958⟩⟩,⟨⟨⟨Z88,Z4086,Z88,Z88⟩,(R u7 Z1146 7),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2981 121)⟩,⟨⟨Z444,Z4167,Z444,Z444⟩,Z1353,(R u14 Z2344 14),Z3293⟩,⟨(R (R Z649 u69 69) u78 78),Z1600,(R u57 Z2497 57),Z3895⟩,⟨Z895,(R u101 Z1895 101),Z2792,Z4015⟩⟩,⟨⟨⟨Z185,Z4105,Z185,Z185⟩,(R (R Z1207 u20 20) u56 56),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z480,(R u60 (R u28 Z1398 28) 60),(R Z2380 u78 78),Z3323⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1666 1) 37),Z2594,Z3916⟩,⟨(R u84 Z947 84),(R u101 Z1935 101),Z2834,Z4032⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4124 u56 56),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1228,Z2264,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z526,(R Z1496 u94 94),Z2415,Z3501⟩,⟨(R u14 Z774 14),Z1749,Z2700,Z3938⟩,⟨Z1023,Z2022,(R u116 Z2898 116),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4070,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1098 u30 30) u150 150),Z2086,(R u121 Z2938 121)⟩,⟨⟨(R u1 Z395 1),(R Z4149 u56 56),(R u1 Z395 1),(R u1 Z395 1)⟩,(R u28 Z1290 28),(R u101 Z2320 101),Z3247⟩,⟨(R Z597 u92 92),Z1584,Z2476,Z3703⟩,⟨(R u65 Z854 65),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2762,Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4090,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1161 71),Z2148,(R u121 Z3037 121)⟩,⟨(R u14 Z451 14),Z1381,(R u14 Z2348 14),Z3300⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1606,(R u121 Z2532 121),Z3903⟩,⟨(R u84 Z904 84),(R u101 Z1901 101),Z2796,Z4019⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4109,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u84 Z1213 84),Z2217,(R u121 Z3132 121)⟩,⟨(R Z487 u78 78),(R u60 (R u28 Z1407 28) 60),Z2385,Z3353⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3922⟩,⟨Z958,(R u101 Z1939 101),Z2847,Z4036⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4131,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1244 57),(R Z2274 u124 124),Z3192⟩,⟨Z540,Z1556,Z2432,Z3525⟩,⟨Z794,Z1759,(R u37 Z2714 37),Z3944⟩,⟨(R Z1046 u5 5),Z2048,Z2909,Z4053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313460 ok2313460)
